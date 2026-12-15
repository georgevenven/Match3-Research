"""Finite-precision constructive softmax simulator for CacheControl.

Compares P in {0, 1, 2} context passes over a sequence X = (x_0, ..., x_{n-1})
followed by frozen adaptive reads against the read-only KV cache.

Every attention operation in both context passes and frozen adaptive reads
executes genuine numerically-stable softmax attention over explicit finite-
dimensional bipolar keys/queries with a BOS/sink anchor token:

    s_j = beta * <q, k_j>
    alpha_j = exp(s_j - max_m s_m) / sum_{m} exp(s_m - max_m s_m)
    out = sum_j alpha_j * v_j

There are no Python set/dict membership shortcuts inside the simulated forward
pass. Value payloads are transmitted as bipolar bit vectors {-1, +1}^B so large
finite-grid integers (Q = 2^20, 2^24, ...) suffer zero quantization error even
under simulated IEEE-754 float32 arithmetic.

Supported configurations:
  - context_passes: 0, 1, or 2
  - timing: 'late' | 'early_prefix' | 'early_broadcast'
  - reader_mode: 'sequential' (1 head/step) | 'pipelined' (2 heads/step)
  - state_mode: 'bounded' (a constant number of registers) | 'scratchpad' (up to n items)
  - read_budget: optional cap on adaptive read steps (for accuracy-vs-budget curves)
  - precision: 'float64' | 'float32'
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from .dataset import BenchmarkExample, MatchedPair, SplitBundle
from .grid import (
    GridSpec,
    bipolar_bits,
    f32,
    mod_complement_2,
    mod_complement_3,
)

TIMINGS: Tuple[str, ...] = ("late", "early_prefix", "early_broadcast")
READER_MODES: Tuple[str, ...] = ("sequential", "pipelined")
STATE_MODES: Tuple[str, ...] = ("bounded", "scratchpad")
PRECISIONS: Tuple[str, ...] = ("float64", "float32")


@dataclass(frozen=True)
class ControllerConfig:
    """Configuration for a constructive softmax cache controller."""

    context_passes: int = 2
    timing: str = "late"
    reader_mode: str = "sequential"
    state_mode: str = "bounded"
    beta: float = 8.0
    pos_bits: int = 10  # Length-invariant binary position/uid width (supports n < 1024)
    read_budget: Optional[int] = None  # None = unbounded (run to exact halt)
    precision: str = "float64"

    def validate(self) -> None:
        if self.context_passes not in (0, 1, 2):
            raise ValueError(
                f"context_passes must be 0, 1, or 2, got {self.context_passes}"
            )
        if self.timing not in TIMINGS:
            raise ValueError(f"timing must be in {TIMINGS}, got {self.timing!r}")
        if self.reader_mode not in READER_MODES:
            raise ValueError(
                f"reader_mode must be in {READER_MODES}, got {self.reader_mode!r}"
            )
        if self.state_mode not in STATE_MODES:
            raise ValueError(
                f"state_mode must be in {STATE_MODES}, got {self.state_mode!r}"
            )
        if self.precision not in PRECISIONS:
            raise ValueError(
                f"precision must be in {PRECISIONS}, got {self.precision!r}"
            )
        if not math.isfinite(self.beta) or self.beta <= 0.0:
            raise ValueError(f"beta must be positive, got {self.beta}")
        if self.pos_bits < 4 or self.pos_bits > 20:
            raise ValueError(f"pos_bits must be in [4, 20], got {self.pos_bits}")
        if self.read_budget is not None and self.read_budget < 0:
            raise ValueError(
                f"read_budget must be >= 0 or None, got {self.read_budget}"
            )


@dataclass
class TrafficStats:
    """Dense prefill score budget and frozen slot visits for one example."""

    prefill_passes: int
    prefill_heads_total: int
    prefill_attn_edges: int
    cache_slots: int
    cache_dim: int
    cache_scalars: int
    adaptive_reads: int  # Sequential decode steps
    active_head_reads: int  # Total softmax attention queries against frozen cache
    decode_kv_reads: int  # Sum of slots attended across all active head reads
    total_attn_edges: int  # prefill_attn_edges + decode_kv_reads

    reusable: bool

    def amortized_edges(self, num_queries: int) -> float:
        """Traffic per query when one frozen prefill serves ``num_queries`` late queries."""
        if num_queries <= 0:
            raise ValueError("num_queries must be positive")
        if not self.reusable and num_queries != 1:
            raise ValueError("Early targets require a new prefill for every query.")
        return float(self.prefill_attn_edges) / float(num_queries) + float(
            self.decode_kv_reads
        )


@dataclass
class ExampleTrace:
    """Full execution trace and numerical diagnostics for a single example."""

    pair_id: int
    label: bool
    predicted: bool
    correct: bool
    recovered_witness: Optional[Tuple[int, ...]]
    witness_exact: bool
    halted_by_budget: bool
    traffic: TrafficStats
    max_count_err: float
    min_decision_margin: float


@dataclass
class ControllerEvalSummary:
    """Aggregate scores, traffic statistics, and numerical margins on a split."""

    config: ControllerConfig
    split_name: str
    n: int
    task: str
    arithmetic: str
    duplicates: str
    num_pairs: int
    num_examples: int
    acc: float
    bal_acc: float
    pos_recall: float
    neg_recall: float
    pair_exact_acc: float
    witness_recovery_acc: float
    budget_truncation_rate: float
    mean_reads_all: float
    mean_reads_pos: float
    mean_reads_neg: float
    max_reads_neg: int
    mean_head_reads_all: float
    mean_head_reads_neg: float
    prefill_attn_edges: int
    mean_decode_kv_reads: float
    mean_total_attn_edges: float
    amortized_edges_k10: float | None
    cache_slots: int
    cache_scalars: int
    max_count_err: float
    min_decision_margin: float


# ---------------------------------------------------------------------------
# Low-level genuine softmax attention kernel (float64 / simulated float32)
# ---------------------------------------------------------------------------


def _qfloat(x: float, use_f32: bool) -> float:
    return f32(x) if use_f32 else x


def _make_match_key(bits: Tuple[float, ...], active: bool = True) -> Tuple[float, ...]:
    """Build static frozen key vector for exact bipolar matching + sink coordinate.

    Layout (length B + 2):
      - active slot:   (*bits, 0.0, +1.0)  -> exact match with query (*q, +1, +1) gives B + 1
      - inactive slot: (0..0,  0.0, -1.0)  -> dot product is -1 (gap >= B + 2)
      - sink slot:     (0..0,  +B,  +1.0)  -> dot product is always B + 1 (ties exact match)
    """
    b = len(bits)
    if active:
        return bits + (0.0, 1.0)
    return (0.0,) * b + (0.0, -1.0)


def _make_sink_match_key(num_bits: int) -> Tuple[float, ...]:
    return (0.0,) * num_bits + (float(num_bits), 1.0)


def _make_match_query(bits: Tuple[float, ...]) -> Tuple[float, ...]:
    return bits + (1.0, 1.0)


def _decode_bipolar_int(vec: Sequence[float]) -> int:
    """Recover MSB-first unsigned integer from sign of bipolar readout vector."""
    val = 0
    for comp in vec:
        val = (val << 1) | (1 if comp > 0.0 else 0)
    return val


def _softmax_attend(
    query: Sequence[float],
    keys: Sequence[Sequence[float]],
    values: Optional[Sequence[Sequence[float]]],
    beta: float,
    use_f32: bool,
    max_slot: Optional[int] = None,
) -> Tuple[float, Optional[List[float]], int]:
    """Execute numerically stable softmax attention over keys[0 : limit].

    Slot 0 is always the BOS/sink anchor token.

    Returns:
        (alpha_sink, value_output_or_None, num_slots_attended)
    """
    limit = len(keys) if max_slot is None else min(len(keys), max_slot + 1)
    dim = len(query)
    b_val = _qfloat(beta, use_f32)

    scores: List[float] = [0.0] * limit
    max_s = -1e300
    for j in range(limit):
        kj = keys[j]
        dot = 0.0
        for d_idx in range(dim):
            prod = _qfloat(query[d_idx] * kj[d_idx], use_f32)
            dot = _qfloat(dot + prod, use_f32)
        s = _qfloat(b_val * dot, use_f32)
        scores[j] = s
        if s > max_s:
            max_s = s

    weights: List[float] = [0.0] * limit
    denom = 0.0
    for j in range(limit):
        shifted = _qfloat(scores[j] - max_s, use_f32)
        # Round the library exponential, including representable subnormals.
        w = math.exp(shifted)
        w = _qfloat(w, use_f32)
        weights[j] = w
        denom = _qfloat(denom + w, use_f32)

    inv_denom = _qfloat(1.0 / denom, use_f32)
    alpha_sink = _qfloat(weights[0] * inv_denom, use_f32)

    if values is None:
        return alpha_sink, None, limit

    vdim = len(values[0])
    out = [0.0] * vdim
    for j in range(limit):
        aj = _qfloat(weights[j] * inv_denom, use_f32)
        if aj == 0.0:
            continue
        vj = values[j]
        for k in range(vdim):
            term = _qfloat(aj * vj[k], use_f32)
            out[k] = _qfloat(out[k] + term, use_f32)
    return alpha_sink, out, limit


def _recover_count_from_sink(
    alpha_sink: float, use_f32: bool
) -> Tuple[int, float, float]:
    """Estimate integer match count from sink weight alpha_sink = 1 / (1 + c + eps).

    Returns:
        (rounded_count, abs_rounding_error, decision_margin_from_0.75)
    """
    inv = _qfloat(1.0 / alpha_sink, use_f32)
    raw = _qfloat(inv - 1.0, use_f32)
    c_int = max(0, int(round(raw)))
    err = abs(raw - float(c_int))
    # Distance to the nearest integer measures rounding, not error against an oracle.
    # Binary presence margin around the 0.75 threshold (0 matches -> ~1.0, >=1 -> <=0.5).
    margin = abs(alpha_sink - 0.75)
    return c_int, err, margin


# ---------------------------------------------------------------------------
# Frozen KV Cache built by P in {0, 1, 2} context passes
# ---------------------------------------------------------------------------


@dataclass
class FrozenContextCache:
    """Read-only KV cache frozen after P in {0, 1, 2} context passes."""

    n: int
    modulus: int
    grid_bits: int
    pos_bits: int
    task: str
    distinct_indices: bool
    config: ControllerConfig
    num_slots: int
    cache_dim: int
    prefill_passes: int
    prefill_heads_total: int
    prefill_attn_edges: int
    # Frozen key banks (each has length num_slots, index 0 = sink anchor):
    pos_keys: List[Tuple[float, ...]]
    val_keys: List[Tuple[float, ...]]
    target_flag_keys: Optional[List[Tuple[float, ...]]] = None
    uid_keys: Optional[List[Tuple[float, ...]]] = None
    leader_flag_keys: Optional[List[Tuple[float, ...]]] = None
    hit_flag_keys: Optional[List[Tuple[float, ...]]] = None
    # Frozen value payloads (length num_slots, index 0 = all zeros):
    # Base payload per slot: grid_bits (value u)
    # After P >= 1: adds is_first (1 bit) + mult (pos_bits)
    # After P == 2 (late): adds distinct_count d (pos_bits)
    slot_values: List[Tuple[float, ...]] = field(default_factory=list)
    has_dedup_meta: bool = False
    has_uid_index: bool = False
    has_early_resolution: bool = False
    # Diagnostics accumulated during prefill passes:
    prefill_max_count_err: float = 0.0
    prefill_min_margin: float = 1.0


def build_frozen_cache(
    context: Sequence[int],
    modulus: int,
    grid_bits: int,
    task: str,
    distinct_indices: bool,
    cfg: ControllerConfig,
    grid_spec: Optional[GridSpec] = None,
    early_target: Optional[int] = None,
) -> FrozenContextCache:
    """Execute P in {0, 1, 2} genuine softmax context passes and freeze the KV cache."""
    cfg.validate()
    n = len(context)
    if n == 0:
        raise ValueError("Context must be nonempty.")
    if n >= (1 << cfg.pos_bits):
        raise ValueError(
            f"Sequence length n={n} exceeds pos_bits={cfg.pos_bits} capacity "
            f"({1 << cfg.pos_bits})"
        )
    if cfg.timing in ("early_prefix", "early_broadcast") and early_target is None:
        raise ValueError(f"timing={cfg.timing!r} requires early_target")

    use_f32 = cfg.precision == "float32"
    b = grid_bits
    pb = cfg.pos_bits

    def to_grid(v: int) -> int:
        return grid_spec.to_grid_int(v) if grid_spec is not None else (v % modulus)

    def from_grid(u: int) -> int:
        return grid_spec.from_grid_int(u) if grid_spec is not None else (u % modulus)

    # Slot layout:
    #   - late / early_broadcast: [sink (0), x_0 (1), ..., x_{n-1} (n)] -> L = n + 1
    #   - early_prefix:           [sink (0), target (1), x_0 (2), ..., x_{n-1} (n+1)] -> L = n + 2
    ctx_offset = 2 if cfg.timing == "early_prefix" else 1
    num_slots = n + ctx_offset

    # Static initial key banks (written during token embedding, P = 0).
    pos_keys: List[Tuple[float, ...]] = [_make_sink_match_key(pb)]
    val_keys: List[Tuple[float, ...]] = [_make_sink_match_key(b)]
    target_flag_keys: Optional[List[Tuple[float, ...]]] = (
        [(1.0,)] if cfg.timing == "early_prefix" else None
    )

    # Initial value payload: B bipolar bits of grid integer u_i.
    slot_values: List[Tuple[float, ...]] = [(0.0,) * b]

    if cfg.timing == "early_prefix":
        assert early_target is not None
        u_t = to_grid(early_target)
        t_bits = bipolar_bits(u_t, b)
        pos_keys.append(_make_match_key((0.0,) * pb, active=False))
        val_keys.append(_make_match_key((0.0,) * b, active=False))
        assert target_flag_keys is not None
        target_flag_keys.append((1.0,))
        slot_values.append(t_bits)

    ctx_grid_ints: List[int] = [to_grid(v) for v in context]
    ctx_bits: List[Tuple[float, ...]] = [bipolar_bits(u, b) for u in ctx_grid_ints]
    for i in range(n):
        pos_keys.append(_make_match_key(bipolar_bits(i, pb), active=True))
        val_keys.append(_make_match_key(ctx_bits[i], active=True))
        if target_flag_keys is not None:
            target_flag_keys.append((-1.0,))
        slot_values.append(ctx_bits[i])

    # Charge a dense slots-by-slots budget per prefill head. Some rows
    # are masked or share outputs and are cheaper to simulate serially.
    prefill_heads_total = 0
    prefill_attn_edges = 0
    max_err = 0.0
    min_margin = 1.0

    # Base cache dim: pos_keys (pb+2) + val_keys (b+2) + base_val (b)
    cache_dim = (pb + 2) + (b + 2) + b
    if cfg.timing == "early_prefix":
        cache_dim += 1

    if cfg.context_passes == 0:
        return FrozenContextCache(
            n=n,
            modulus=modulus,
            grid_bits=b,
            pos_bits=pb,
            task=task,
            distinct_indices=distinct_indices,
            config=cfg,
            num_slots=num_slots,
            cache_dim=cache_dim,
            prefill_passes=0,
            prefill_heads_total=0,
            prefill_attn_edges=0,
            pos_keys=pos_keys,
            val_keys=val_keys,
            target_flag_keys=target_flag_keys,
            slot_values=slot_values,
            has_dedup_meta=False,
            has_uid_index=False,
            has_early_resolution=False,
            prefill_max_count_err=0.0,
            prefill_min_margin=1.0,
        )

    # ------------------------------------------------------------------
    # PASS 1: Real softmax self-attention over all context slots
    # ------------------------------------------------------------------
    # Every context slot i computes via genuine softmax heads:
    #   - Head A (causal value match): is_first[i] in {0, 1}
    #   - Head B (bidirectional value match): mult[i] in {1, ..., n}
    # Additionally:
    #   - If early_prefix: Head C reads target t from slot 1 and MLP computes
    #     comp[i] = (-t - x_i) mod M (match3_query) or (t - x_i) mod M (sum3_target).
    #   - If early_broadcast and match3_query: target t is already in slot i's input,
    #     so Head C probes comp[i] against val_keys directly inside Pass 1!
    is_first: List[int] = [0] * n
    mults: List[int] = [0] * n
    comps_grid: List[int] = [0] * n
    leader_flags: Optional[List[int]] = None
    hit_flags: Optional[List[int]] = None

    heads_p1 = 2  # causal is_first + bidirectional mult
    if cfg.timing == "early_prefix":
        heads_p1 += 1  # target broadcast head
    elif cfg.timing == "early_broadcast" and task == "match3_query":
        heads_p1 += 1  # direct complement probe head

    prefill_heads_total += heads_p1
    prefill_attn_edges += heads_p1 * num_slots * num_slots

    if cfg.timing == "early_broadcast" and task == "match3_query":
        leader_flags = [0] * n
        hit_flags = [0] * n

    for i in range(n):
        slot_idx = ctx_offset + i
        q_val = _make_match_query(ctx_bits[i])

        # Head A: causal equality match over slots [0 .. slot_idx - 1]
        a_sink_prev, _, _ = _softmax_attend(
            q_val, val_keys, None, cfg.beta, use_f32, max_slot=slot_idx - 1
        )
        c_prev, err_prev, m_prev = _recover_count_from_sink(a_sink_prev, use_f32)
        max_err = max(max_err, err_prev)
        min_margin = min(min_margin, m_prev)
        is_first[i] = 1 if c_prev == 0 else 0

        # Head B: bidirectional multiplicity count over all slots
        a_sink_all, _, _ = _softmax_attend(
            q_val, val_keys, None, cfg.beta, use_f32, max_slot=None
        )
        c_all, err_all, m_all = _recover_count_from_sink(a_sink_all, use_f32)
        max_err = max(max_err, err_all)
        min_margin = min(min_margin, m_all)
        mults[i] = c_all

        if cfg.timing == "early_prefix":
            # Head C: read target t from slot 1 via 1D flag key
            assert target_flag_keys is not None
            a_sink_t, v_t, _ = _softmax_attend(
                (1.0,), target_flag_keys, slot_values, cfg.beta, use_f32
            )
            _, err_t, m_t = _recover_count_from_sink(a_sink_t, use_f32)
            max_err = max(max_err, err_t)
            min_margin = min(min_margin, m_t)
            assert v_t is not None
            u_t_read = _decode_bipolar_int(v_t)
            t_read = from_grid(u_t_read)
            xi_val = from_grid(ctx_grid_ints[i])
            if task == "match3_query":
                comp_val = mod_complement_2(xi_val, t_read, modulus)
            else:
                comp_val = (t_read - xi_val) % modulus
            comps_grid[i] = to_grid(comp_val)

        elif cfg.timing == "early_broadcast" and task == "match3_query":
            assert early_target is not None
            xi_val = from_grid(ctx_grid_ints[i])
            comp_val = mod_complement_2(xi_val, early_target, modulus)
            comp_g = to_grid(comp_val)
            comps_grid[i] = comp_g
            q_comp = _make_match_query(bipolar_bits(comp_g, b))
            a_sink_c, _, _ = _softmax_attend(
                q_comp, val_keys, None, cfg.beta, use_f32
            )
            c_comp, err_c, m_c = _recover_count_from_sink(a_sink_c, use_f32)
            max_err = max(max_err, err_c)
            min_margin = min(min_margin, m_c)
            needed = 2 if (distinct_indices and comp_val == xi_val) else 1
            hit = 1 if c_comp >= needed else 0
            assert hit_flags is not None and leader_flags is not None
            hit_flags[i] = hit
            leader_flags[i] = (
                1 if (hit == 1 and is_first[i] == 1 and xi_val <= comp_val) else 0
            )

    # Enrich frozen value payloads after Pass 1:
    # payload = (*val_bits [b], is_first_bipolar [1], *mult_bits [pb])
    p1_values: List[Tuple[float, ...]] = [(0.0,) * (b + 1 + pb)]
    if cfg.timing == "early_prefix":
        p1_values.append(slot_values[1] + (-1.0,) + (0.0,) * pb)
    for i in range(n):
        f_bit = 1.0 if is_first[i] == 1 else -1.0
        p1_values.append(ctx_bits[i] + (f_bit,) + bipolar_bits(mults[i], pb))

    cache_dim_p1 = cache_dim + 1 + pb
    leader_flag_keys: Optional[List[Tuple[float, ...]]] = None
    hit_flag_keys: Optional[List[Tuple[float, ...]]] = None
    has_early_res = False

    if cfg.timing == "early_broadcast" and task == "match3_query":
        assert leader_flags is not None and hit_flags is not None
        leader_flag_keys = [(1.0,)] + [(1.0 if f else -1.0,) for f in leader_flags]
        hit_flag_keys = [(1.0,)] + [(1.0 if f else -1.0,) for f in hit_flags]
        cache_dim_p1 += 2
        has_early_res = True

    if cfg.context_passes == 1:
        return FrozenContextCache(
            n=n,
            modulus=modulus,
            grid_bits=b,
            pos_bits=pb,
            task=task,
            distinct_indices=distinct_indices,
            config=cfg,
            num_slots=num_slots,
            cache_dim=cache_dim_p1,
            prefill_passes=1,
            prefill_heads_total=prefill_heads_total,
            prefill_attn_edges=prefill_attn_edges,
            pos_keys=pos_keys,
            val_keys=val_keys,
            target_flag_keys=target_flag_keys,
            leader_flag_keys=leader_flag_keys,
            hit_flag_keys=hit_flag_keys,
            slot_values=p1_values,
            has_dedup_meta=True,
            has_uid_index=False,
            has_early_resolution=has_early_res,
            prefill_max_count_err=max_err,
            prefill_min_margin=min_margin,
        )

    # ------------------------------------------------------------------
    # PASS 2: Real softmax self-attention using Pass-1 representations
    # ------------------------------------------------------------------
    #   - Late (and sum3_target early_prefix):
    #       Head D (causal count over is_first_keys): uid[i] in 0..d-1
    #       Head E (bidirectional count over is_first_keys): distinct count d
    #   - Early prefix (match3_query):
    #       Head D (complement probe using comp[i] from Pass 1): hit[i], leader[i]
    first_flag_keys: List[Tuple[float, ...]] = [(1.0,)]
    if cfg.timing == "early_prefix":
        first_flag_keys.append((-1.0,))
    for i in range(n):
        first_flag_keys.append((1.0 if is_first[i] == 1 else -1.0,))

    uid_keys: Optional[List[Tuple[float, ...]]] = None
    p2_values: List[Tuple[float, ...]] = p1_values
    cache_dim_p2 = cache_dim_p1

    if cfg.timing == "early_prefix" and task == "match3_query":
        heads_p2 = 1
        prefill_heads_total += heads_p2
        prefill_attn_edges += heads_p2 * num_slots * num_slots

        leader_flags = [0] * n
        hit_flags = [0] * n
        for i in range(n):
            xi_val = from_grid(ctx_grid_ints[i])
            comp_g = comps_grid[i]
            comp_val = from_grid(comp_g)
            q_comp = _make_match_query(bipolar_bits(comp_g, b))
            a_sink_c, _, _ = _softmax_attend(
                q_comp, val_keys, None, cfg.beta, use_f32
            )
            c_comp, err_c, m_c = _recover_count_from_sink(a_sink_c, use_f32)
            max_err = max(max_err, err_c)
            min_margin = min(min_margin, m_c)
            needed = 2 if (distinct_indices and comp_val == xi_val) else 1
            hit = 1 if c_comp >= needed else 0
            hit_flags[i] = hit
            leader_flags[i] = (
                1 if (hit == 1 and is_first[i] == 1 and xi_val <= comp_val) else 0
            )

        leader_flag_keys = [(1.0,), (-1.0,)] + [
            (1.0 if f else -1.0,) for f in leader_flags
        ]
        hit_flag_keys = [(1.0,), (-1.0,)] + [(1.0 if f else -1.0,) for f in hit_flags]
        cache_dim_p2 += 2
        has_early_res = True

    elif not has_early_res:
        # Late (both tasks) and early_prefix (sum3_target):
        # Compute contiguous unique index uid[i] in 0..d-1 and distinct count d.
        heads_p2 = 2
        prefill_heads_total += heads_p2
        prefill_attn_edges += heads_p2 * num_slots * num_slots

        uids: List[int] = [-1] * n
        # Bidirectional distinct count d (computed by softmax over first_flag_keys).
        a_sink_d, _, _ = _softmax_attend(
            (1.0,), first_flag_keys, None, cfg.beta, use_f32
        )
        d_count, err_d, m_d = _recover_count_from_sink(a_sink_d, use_f32)
        max_err = max(max_err, err_d)
        min_margin = min(min_margin, m_d)

        for i in range(n):
            slot_idx = ctx_offset + i
            a_sink_u, _, _ = _softmax_attend(
                (1.0,), first_flag_keys, None, cfg.beta, use_f32, max_slot=slot_idx - 1
            )
            u_idx, err_u, m_u = _recover_count_from_sink(a_sink_u, use_f32)
            max_err = max(max_err, err_u)
            min_margin = min(min_margin, m_u)
            if is_first[i] == 1:
                uids[i] = u_idx

        uid_keys = [_make_sink_match_key(pb)]
        if cfg.timing == "early_prefix":
            uid_keys.append(_make_match_key((0.0,) * pb, active=False))
        for i in range(n):
            if is_first[i] == 1:
                uid_keys.append(_make_match_key(bipolar_bits(uids[i], pb), active=True))
            else:
                uid_keys.append(_make_match_key((0.0,) * pb, active=False))

        # Append bipolar encoding of distinct count d to each value payload.
        d_bits = bipolar_bits(d_count, pb)
        p2_values = [(0.0,) * (b + 1 + 2 * pb)]
        if cfg.timing == "early_prefix":
            p2_values.append(p1_values[1] + d_bits)
        for i in range(n):
            p2_values.append(p1_values[ctx_offset + i] + d_bits)
        cache_dim_p2 += (pb + 2) + pb

    return FrozenContextCache(
        n=n,
        modulus=modulus,
        grid_bits=b,
        pos_bits=pb,
        task=task,
        distinct_indices=distinct_indices,
        config=cfg,
        num_slots=num_slots,
        cache_dim=cache_dim_p2,
        prefill_passes=2,
        prefill_heads_total=prefill_heads_total,
        prefill_attn_edges=prefill_attn_edges,
        pos_keys=pos_keys,
        val_keys=val_keys,
        target_flag_keys=target_flag_keys,
        uid_keys=uid_keys,
        leader_flag_keys=leader_flag_keys,
        hit_flag_keys=hit_flag_keys,
        slot_values=p2_values,
        has_dedup_meta=True,
        has_uid_index=(uid_keys is not None),
        has_early_resolution=has_early_res,
        prefill_max_count_err=max_err,
        prefill_min_margin=min_margin,
    )


# ---------------------------------------------------------------------------
# Frozen Adaptive Reader (reads ONLY from FrozenContextCache, never mutates it)
# ---------------------------------------------------------------------------


def _unpack_slot_payload(
    vec: Sequence[float],
    grid_bits: int,
    pos_bits: int,
    has_dedup_meta: bool,
    has_uid_index: bool,
) -> Tuple[int, int, int, int]:
    """Decode (u_grid, is_first, mult, d_count) from bipolar readout vector."""
    u_grid = _decode_bipolar_int(vec[:grid_bits])
    is_f = 1
    mult = 0
    d_cnt = 0
    if has_dedup_meta:
        is_f = 1 if vec[grid_bits] > 0.0 else 0
        mult = _decode_bipolar_int(vec[grid_bits + 1 : grid_bits + 1 + pos_bits])
    if has_uid_index:
        start = grid_bits + 1 + pos_bits
        d_cnt = _decode_bipolar_int(vec[start : start + pos_bits])
    return u_grid, is_f, mult, d_cnt


@dataclass(frozen=True)
class Prediction:
    """Reader output before consulting the evaluation metadata."""

    answer: bool
    witness: Optional[Tuple[int, ...]]
    truncated: bool
    traffic: TrafficStats
    count_rounding_distance: float
    presence_margin: float


def predict(
    cache: FrozenContextCache,
    target: int,
    grid_spec: Optional[GridSpec] = None,
) -> Prediction:
    """Decode without a label, witness list, pair ID or access to the raw context."""
    cfg = cache.config
    use_f32 = cfg.precision == "float32"
    b = cache.grid_bits
    pb = cache.pos_bits
    m = cache.modulus
    budget = cfg.read_budget

    def to_grid(v: int) -> int:
        return grid_spec.to_grid_int(v) if grid_spec is not None else (v % m)

    def from_grid(u: int) -> int:
        return grid_spec.from_grid_int(u) if grid_spec is not None else (u % m)

    adaptive_steps = 0
    active_head_reads = 0
    decode_kv_reads = 0
    max_err = cache.prefill_max_count_err
    min_margin = cache.prefill_min_margin
    halted_by_budget = False
    predicted = False
    recovered: Optional[Tuple[int, ...]] = None

    def can_spend(steps_needed: int = 1) -> bool:
        return budget is None or (adaptive_steps + steps_needed) <= budget

    def issue_head(
        query: Sequence[float],
        keys: Sequence[Sequence[float]],
        values: Optional[Sequence[Sequence[float]]],
    ) -> Tuple[float, Optional[List[float]], int, float, float]:
        nonlocal active_head_reads, decode_kv_reads, max_err, min_margin
        a_sink, out_v, slots_used = _softmax_attend(
            query, keys, values, cfg.beta, use_f32
        )
        active_head_reads += 1
        decode_kv_reads += slots_used
        c_int, err, marg = _recover_count_from_sink(a_sink, use_f32)
        max_err = max(max_err, err)
        min_margin = min(min_margin, marg)
        return a_sink, out_v, c_int, err, marg

    t_active = target % m

    # ------------------------------------------------------------------
    # Case 1: Early-target resolved inside context passes -> R = 1 read!
    # ------------------------------------------------------------------
    if cache.has_early_resolution and cache.task == "match3_query":
        if not can_spend(1):
            halted_by_budget = True
        else:
            adaptive_steps += 1
            assert cache.leader_flag_keys is not None
            a_sink, v_lead, c_lead, _, _ = issue_head(
                (1.0,), cache.leader_flag_keys, cache.slot_values
            )
            predicted = c_lead >= 1
            # Multiple distinct witness types average incompatible payloads.
            # Their existence still decides the query. Only decode a unique leader.
            if c_lead == 1:
                assert v_lead is not None
                u_a, _, _, _ = _unpack_slot_payload(
                    v_lead, b, pb, cache.has_dedup_meta, cache.has_uid_index
                )
                a_val = from_grid(u_a)
                b_val = mod_complement_2(a_val, t_active, m)
                recovered = tuple(sorted((a_val, b_val)))

    # ------------------------------------------------------------------
    # Case 2: match3_query adaptive scan (late P=0,1,2 or early P=0,1)
    # ------------------------------------------------------------------
    elif cache.task == "match3_query":
        use_uid = cache.has_uid_index and cache.uid_keys is not None
        fetch_keys = cache.uid_keys if use_uid else cache.pos_keys
        assert fetch_keys is not None
        loop_limit = cache.n  # Updated to exact d on first uid read when use_uid=True

        if cfg.reader_mode == "sequential":
            idx = 0
            while idx < loop_limit:
                if not can_spend(1):
                    halted_by_budget = True
                    break
                # Read 1: fetch slot idx (by uid if P==2 else by position pos)
                adaptive_steps += 1
                q_idx = _make_match_query(bipolar_bits(idx, pb))
                _, v_slot, c_slot, _, _ = issue_head(
                    q_idx, fetch_keys, cache.slot_values
                )
                if c_slot == 0 or v_slot is None:
                    break
                u_x, is_f, mult_x, d_cnt = _unpack_slot_payload(
                    v_slot, b, pb, cache.has_dedup_meta, cache.has_uid_index
                )
                if use_uid and idx == 0:
                    loop_limit = d_cnt

                # At P=1 (dedup meta known, no uid compaction), skip duplicate probes!
                if cache.has_dedup_meta and not use_uid and is_f == 0:
                    idx += 1
                    continue

                x_val = from_grid(u_x)
                comp_val = mod_complement_2(x_val, t_active, m)

                # If P>=1 and self-complement (comp == x), mult_x resolves it in 0 reads!
                if cache.has_dedup_meta and comp_val == x_val:
                    needed = 2 if cache.distinct_indices else 1
                    if mult_x >= needed:
                        predicted = True
                        recovered = (x_val, x_val)
                        break
                    idx += 1
                    continue

                # Read 2: adaptive content-addressed complement lookup
                if not can_spend(1):
                    halted_by_budget = True
                    break
                adaptive_steps += 1
                q_comp = _make_match_query(bipolar_bits(to_grid(comp_val), b))
                _, _, c_comp, _, _ = issue_head(q_comp, cache.val_keys, None)
                needed = 2 if (cache.distinct_indices and comp_val == x_val) else 1
                if c_comp >= needed:
                    predicted = True
                    recovered = tuple(sorted((x_val, comp_val)))
                    break
                idx += 1

        else:
            # Pipelined 2-head reader: step t simultaneously fetches item t
            # (Head 1) and probes the pending complement from item t-1 (Head 2).
            pending_probe: Optional[Tuple[int, int]] = None  # (x_val, comp_val)
            idx = 0
            while idx < loop_limit or pending_probe is not None:
                if not can_spend(1):
                    halted_by_budget = True
                    break
                adaptive_steps += 1
                next_pending: Optional[Tuple[int, int]] = None

                # Head 1 (fetch next item in parallel with Head 2):
                if idx < loop_limit:
                    q_idx = _make_match_query(bipolar_bits(idx, pb))
                    _, v_slot, c_slot, _, _ = issue_head(
                        q_idx, fetch_keys, cache.slot_values
                    )

                # The two queries are set before either output is inspected.
                # Charge the concurrent fetch even when the pending probe hits.
                # Head 2 (if a complement from the previous step is queued):
                if pending_probe is not None:
                    px_val, pcomp_val = pending_probe
                    q_comp = _make_match_query(bipolar_bits(to_grid(pcomp_val), b))
                    _, _, c_comp, _, _ = issue_head(q_comp, cache.val_keys, None)
                    needed = (
                        2
                        if (cache.distinct_indices and pcomp_val == px_val)
                        else 1
                    )
                    if c_comp >= needed:
                        predicted = True
                        recovered = tuple(sorted((px_val, pcomp_val)))
                        break

                # Consume the already issued fetch if the old probe missed.
                if idx < loop_limit:
                    if c_slot > 0 and v_slot is not None:
                        u_x, is_f, mult_x, d_cnt = _unpack_slot_payload(
                            v_slot, b, pb, cache.has_dedup_meta, cache.has_uid_index
                        )
                        if use_uid and idx == 0:
                            loop_limit = d_cnt
                        if not (cache.has_dedup_meta and not use_uid and is_f == 0):
                            x_val = from_grid(u_x)
                            comp_val = mod_complement_2(x_val, t_active, m)
                            if cache.has_dedup_meta and comp_val == x_val:
                                needed = 2 if cache.distinct_indices else 1
                                if mult_x >= needed:
                                    predicted = True
                                    recovered = (x_val, x_val)
                                    break
                            else:
                                next_pending = (x_val, comp_val)
                    else:
                        loop_limit = idx
                    idx += 1

                pending_probe = next_pending

    # ------------------------------------------------------------------
    # Case 3: sum3_target adaptive scan (x_i + x_j + x_k == t mod M)
    # ------------------------------------------------------------------
    else:
        use_uid = cache.has_uid_index and cache.uid_keys is not None
        fetch_keys = cache.uid_keys if use_uid else cache.pos_keys
        assert fetch_keys is not None

        if cfg.state_mode == "scratchpad":
            # Stage A: read items into decoder scratchpad (O(n) for P=0,1; O(d) for P=2)
            # At P=1, filter by is_first == 1 so only d unique entries enter the scratchpad!
            items: List[Tuple[int, int]] = []  # (value, mult_if_known_else_1)
            loop_limit = cache.n
            idx = 0
            while idx < loop_limit:
                if not can_spend(1):
                    halted_by_budget = True
                    break
                adaptive_steps += 1
                q_idx = _make_match_query(bipolar_bits(idx, pb))
                _, v_slot, c_slot, _, _ = issue_head(
                    q_idx, fetch_keys, cache.slot_values
                )
                if c_slot == 0 or v_slot is None:
                    break
                u_x, is_f, mult_x, d_cnt = _unpack_slot_payload(
                    v_slot, b, pb, cache.has_dedup_meta, cache.has_uid_index
                )
                if use_uid and idx == 0:
                    loop_limit = d_cnt
                if not (cache.has_dedup_meta and not use_uid and is_f == 0):
                    items.append((from_grid(u_x), mult_x if cache.has_dedup_meta else 1))
                idx += 1

            # Stage B: probe all candidate pairs (a, b) from scratchpad against frozen val_keys
            if not halted_by_budget:
                m_items = len(items)
                done = False
                for i_idx in range(m_items):
                    a_val, a_mult = items[i_idx]
                    j_start = i_idx if (not cache.distinct_indices or cache.has_dedup_meta) else (i_idx + 1)
                    for j_idx in range(j_start, m_items):
                        b_val, _ = items[j_idx]
                        if (
                            cache.distinct_indices
                            and cache.has_dedup_meta
                            and i_idx == j_idx
                            and a_mult < 2
                        ):
                            continue
                        if not can_spend(1):
                            halted_by_budget = True
                            done = True
                            break
                        adaptive_steps += 1
                        c_need = mod_complement_3(a_val, b_val, t_active, m)
                        q_c = _make_match_query(bipolar_bits(to_grid(c_need), b))
                        _, _, c_cnt, _, _ = issue_head(q_c, cache.val_keys, None)
                        if cache.distinct_indices:
                            needed = (
                                1
                                + (1 if c_need == a_val else 0)
                                + (1 if c_need == b_val else 0)
                            )
                        else:
                            needed = 1
                        if c_cnt >= needed:
                            predicted = True
                            recovered = tuple(sorted((a_val, b_val, c_need)))
                            done = True
                            break
                    if done:
                        break
        else:
            # Bounded O(1)-register streaming adaptive reader (never buffers X in decoder!)
            loop_limit = cache.n
            done = False
            i_idx = 0
            while i_idx < loop_limit and not done:
                if not can_spend(1):
                    halted_by_budget = True
                    break
                adaptive_steps += 1
                q_i = _make_match_query(bipolar_bits(i_idx, pb))
                _, v_i, c_i, _, _ = issue_head(q_i, fetch_keys, cache.slot_values)
                if c_i == 0 or v_i is None:
                    break
                u_a, is_fa, mult_a, d_cnt = _unpack_slot_payload(
                    v_i, b, pb, cache.has_dedup_meta, cache.has_uid_index
                )
                if use_uid and i_idx == 0:
                    loop_limit = d_cnt
                if cache.has_dedup_meta and not use_uid and is_fa == 0:
                    i_idx += 1
                    continue
                a_val = from_grid(u_a)

                j_start = i_idx if (not cache.distinct_indices or cache.has_dedup_meta) else (i_idx + 1)
                j_idx = j_start
                while j_idx < loop_limit:
                    if (
                        cache.distinct_indices
                        and cache.has_dedup_meta
                        and j_idx == i_idx
                        and mult_a < 2
                    ):
                        j_idx += 1
                        continue
                    if j_idx == i_idx:
                        b_val = a_val
                    else:
                        if not can_spend(1):
                            halted_by_budget = True
                            done = True
                            break
                        adaptive_steps += 1
                        q_j = _make_match_query(bipolar_bits(j_idx, pb))
                        _, v_j, c_j, _, _ = issue_head(
                            q_j, fetch_keys, cache.slot_values
                        )
                        if c_j == 0 or v_j is None:
                            break
                        u_b, is_fb, _, _ = _unpack_slot_payload(
                            v_j, b, pb, cache.has_dedup_meta, cache.has_uid_index
                        )
                        if cache.has_dedup_meta and not use_uid and is_fb == 0:
                            j_idx += 1
                            continue
                        b_val = from_grid(u_b)

                    if not can_spend(1):
                        halted_by_budget = True
                        done = True
                        break
                    adaptive_steps += 1
                    c_need = mod_complement_3(a_val, b_val, t_active, m)
                    q_c = _make_match_query(bipolar_bits(to_grid(c_need), b))
                    _, _, c_cnt, _, _ = issue_head(q_c, cache.val_keys, None)
                    if cache.distinct_indices:
                        needed = (
                            1
                            + (1 if c_need == a_val else 0)
                            + (1 if c_need == b_val else 0)
                        )
                    else:
                        needed = 1
                    if c_cnt >= needed:
                        predicted = True
                        recovered = tuple(sorted((a_val, b_val, c_need)))
                        done = True
                        break
                    j_idx += 1
                i_idx += 1

    traffic = TrafficStats(
        prefill_passes=cache.prefill_passes,
        prefill_heads_total=cache.prefill_heads_total,
        prefill_attn_edges=cache.prefill_attn_edges,
        cache_slots=cache.num_slots,
        cache_dim=cache.cache_dim,
        cache_scalars=cache.num_slots * cache.cache_dim,
        adaptive_reads=adaptive_steps,
        active_head_reads=active_head_reads,
        decode_kv_reads=decode_kv_reads,
        total_attn_edges=cache.prefill_attn_edges + decode_kv_reads,
        reusable=(cfg.timing == "late"),
    )

    return Prediction(predicted, recovered, halted_by_budget, traffic, max_err, min_margin)


def run_adaptive_reads(
    cache: FrozenContextCache,
    target: int,
    label: bool,
    pair_id: int,
    true_witnesses: Tuple[Tuple[int, ...], ...] = (),
    grid_spec: Optional[GridSpec] = None,
) -> ExampleTrace:
    """Evaluate only after the reader has returned its prediction."""
    result = predict(cache, target, grid_spec)
    witness_exact = (result.witness in true_witnesses) if label else result.witness is None
    return ExampleTrace(
        pair_id=pair_id,
        label=label,
        predicted=result.answer,
        correct=(result.answer == label),
        recovered_witness=result.witness,
        witness_exact=witness_exact,
        halted_by_budget=result.truncated,
        traffic=result.traffic,
        max_count_err=result.count_rounding_distance,
        min_decision_margin=result.presence_margin,
    )


def run_controller(
    example: BenchmarkExample,
    cfg: ControllerConfig,
    grid_spec: Optional[GridSpec] = None,
) -> ExampleTrace:
    """Run prefill + frozen adaptive reads on a single BenchmarkExample."""
    early_t = (
        example.target
        if cfg.timing in ("early_prefix", "early_broadcast")
        else None
    )
    cache = build_frozen_cache(
        context=example.context,
        modulus=example.modulus,
        grid_bits=example.grid_bits,
        task=example.task,
        distinct_indices=example.distinct_indices,
        cfg=cfg,
        grid_spec=grid_spec,
        early_target=early_t,
    )
    return run_adaptive_reads(
        cache=cache,
        target=example.target,
        label=example.label,
        pair_id=example.pair_id,
        true_witnesses=example.witnesses,
        grid_spec=grid_spec,
    )


def evaluate_controller(
    bundle: SplitBundle,
    cfg: ControllerConfig,
    max_pairs: Optional[int] = None,
) -> Tuple[ControllerEvalSummary, List[ExampleTrace]]:
    """Evaluate a constructive softmax controller over a matched-pair SplitBundle.

    For ``timing == 'late'``, builds the frozen KV cache ONCE per matched pair X
    and reuses that exact read-only cache for both ``t^+`` and ``t^-``.
    For ``early_prefix`` / ``early_broadcast``, builds one target-conditioned
    cache per example (since target t participates in prefill).
    """
    cfg.validate()
    pairs: Sequence[MatchedPair] = (
        bundle.pairs[:max_pairs] if max_pairs is not None else bundle.pairs
    )
    traces: List[ExampleTrace] = []
    pair_correct = 0

    for p in pairs:
        if cfg.timing == "late":
            cache = build_frozen_cache(
                context=p.context,
                modulus=p.modulus,
                grid_bits=p.grid_bits,
                task=p.task,
                distinct_indices=p.distinct_indices,
                cfg=cfg,
                grid_spec=bundle.grid_spec,
                early_target=None,
            )
            tr_pos = run_adaptive_reads(
                cache=cache,
                target=p.pos_target,
                label=True,
                pair_id=p.pair_id,
                true_witnesses=(p.pos_witness,),
                grid_spec=bundle.grid_spec,
            )
            tr_neg = run_adaptive_reads(
                cache=cache,
                target=p.neg_target,
                label=False,
                pair_id=p.pair_id,
                true_witnesses=(),
                grid_spec=bundle.grid_spec,
            )
        else:
            pos_ex, neg_ex = p.to_examples()
            tr_pos = run_controller(pos_ex, cfg, grid_spec=bundle.grid_spec)
            tr_neg = run_controller(neg_ex, cfg, grid_spec=bundle.grid_spec)

        traces.append(tr_pos)
        traces.append(tr_neg)
        if tr_pos.correct and tr_neg.correct:
            pair_correct += 1

    num_pairs = len(pairs)
    num_ex = len(traces)
    if num_ex == 0:
        raise ValueError("Cannot evaluate controller on an empty split")

    pos_tr = [t for t in traces if t.label]
    neg_tr = [t for t in traces if not t.label]

    pos_rec = sum(1 for t in pos_tr if t.correct) / float(len(pos_tr))
    neg_rec = sum(1 for t in neg_tr if t.correct) / float(len(neg_tr))
    acc = sum(1 for t in traces if t.correct) / float(num_ex)
    bal_acc = 0.5 * (pos_rec + neg_rec)
    pair_exact = pair_correct / float(num_pairs)
    wit_rec = sum(1 for t in pos_tr if t.witness_exact) / float(len(pos_tr))
    trunc_rate = sum(1 for t in traces if t.halted_by_budget) / float(num_ex)

    mean_reads_all = sum(t.traffic.adaptive_reads for t in traces) / float(num_ex)
    mean_reads_pos = sum(t.traffic.adaptive_reads for t in pos_tr) / float(len(pos_tr))
    mean_reads_neg = sum(t.traffic.adaptive_reads for t in neg_tr) / float(len(neg_tr))
    max_reads_neg = max(t.traffic.adaptive_reads for t in neg_tr)

    mean_heads_all = sum(t.traffic.active_head_reads for t in traces) / float(num_ex)
    mean_heads_neg = sum(t.traffic.active_head_reads for t in neg_tr) / float(len(neg_tr))
    prefill_edges = traces[0].traffic.prefill_attn_edges
    mean_decode_kv = sum(t.traffic.decode_kv_reads for t in traces) / float(num_ex)
    mean_total = sum(t.traffic.total_attn_edges for t in traces) / float(num_ex)
    # Only late representations can be reused unchanged for different targets.
    amort_k10 = (sum(t.traffic.amortized_edges(10) for t in traces) / float(num_ex)
                 if cfg.timing == "late" else None)

    summary = ControllerEvalSummary(
        config=cfg,
        split_name=bundle.name,
        n=bundle.config.n,
        task=bundle.config.task,
        arithmetic=bundle.config.arithmetic,
        duplicates=bundle.config.duplicates,
        num_pairs=num_pairs,
        num_examples=num_ex,
        acc=acc,
        bal_acc=bal_acc,
        pos_recall=pos_rec,
        neg_recall=neg_rec,
        pair_exact_acc=pair_exact,
        witness_recovery_acc=wit_rec,
        budget_truncation_rate=trunc_rate,
        mean_reads_all=mean_reads_all,
        mean_reads_pos=mean_reads_pos,
        mean_reads_neg=mean_reads_neg,
        max_reads_neg=max_reads_neg,
        mean_head_reads_all=mean_heads_all,
        mean_head_reads_neg=mean_heads_neg,
        prefill_attn_edges=prefill_edges,
        mean_decode_kv_reads=mean_decode_kv,
        mean_total_attn_edges=mean_total,
        amortized_edges_k10=amort_k10,
        cache_slots=traces[0].traffic.cache_slots,
        cache_scalars=traces[0].traffic.cache_scalars,
        max_count_err=max(t.max_count_err for t in traces),
        min_decision_margin=min(t.min_decision_margin for t in traces),
    )
    return summary, traces


def evaluate_read_budget_curve(
    bundle: SplitBundle,
    base_cfg: ControllerConfig,
    budgets: Sequence[int],
    max_pairs: Optional[int] = None,
) -> List[Dict[str, float]]:
    """Compute accuracy-vs-read-budget curve for a controller configuration."""
    rows: List[Dict[str, float]] = []
    for b_cap in budgets:
        cfg_b = ControllerConfig(
            context_passes=base_cfg.context_passes,
            timing=base_cfg.timing,
            reader_mode=base_cfg.reader_mode,
            state_mode=base_cfg.state_mode,
            beta=base_cfg.beta,
            pos_bits=base_cfg.pos_bits,
            read_budget=b_cap,
            precision=base_cfg.precision,
        )
        summary, _ = evaluate_controller(bundle, cfg_b, max_pairs=max_pairs)
        rows.append(
            {
                "budget": int(b_cap),
                "bal_acc": summary.bal_acc,
                "pos_recall": summary.pos_recall,
                "neg_recall": summary.neg_recall,
                "pair_exact_acc": summary.pair_exact_acc,
                "mean_reads": summary.mean_reads_all,
                "truncation_rate": summary.budget_truncation_rate,
            }
        )
    return rows
