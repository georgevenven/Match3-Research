"""Stdlib-only deterministic benchmark dataset generator and exact oracles
for late 3SUM/Match3 targets.

Tasks supported:
  - ``match3_query`` (arity k = 2 in context + late target t):
        y(X, t) = exists (i, j) such that (x_i + x_j + t) % M == 0.
  - ``sum3_target`` (arity k = 3 in context + late target t):
        y(X, t) = exists (i, j, k) such that (x_i + x_j + x_k) % M == t.

Both ``distinct_indices=True`` (strictly distinct positions) and
``distinct_indices=False`` (index reuse allowed) are supported.

Core anti-leakage design:
  1. Matched pairs ``{(X, t^+), (X, t^-)}`` share the exact same context X
     (identical values, multiplicities, and ordering). Any deterministic X-only classifier
     is mathematically forced to 50.0% accuracy and 0.0% matched-pair accuracy.
  2. Exactly-one canonical witness for ``t^+`` and zero witnesses for ``t^-``,
     verified independently by the exact oracle.
  3. Non-degenerate witnesses by default (distinct witness values) so unary
     shortcuts (2x + t == 0 or 3x == t) cannot solve positives in 1 read.
  4. Residue-matched negative sampling ``t^- == t^+ (mod g)`` where
     ``g = gcd(M_base, 12)``, neutralizing Cauchy-Schwarz parity/subgroup
     convolution leakage on even/composite moduli.
  5. Exact unary-shortcut signature matching between ``t^+`` and ``t^-``:
     ``(t in X, (-t)%M in X, exists x: 2x+t==0, exists x: 3x==t)``.
  6. Cross-split canonical-context disjointness verification across train, val,
     in-distribution test, and held-out length extrapolation test splits.
"""

from __future__ import annotations

import hashlib
import json
import math
import random
from collections import Counter
from dataclasses import asdict, dataclass
from typing import Dict, Iterable, List, Sequence, Tuple

from .grid import GridSpec, make_grid_spec

TASKS: Tuple[str, ...] = ("match3_query", "sum3_target")
ARITHMETIC_REGIMES: Tuple[str, ...] = (
    "dyadic_large",
    "prime_large",
    "dyadic_small",
    "dyadic_lift",
)
DUPLICATE_REGIMES: Tuple[str, ...] = (
    "distinct",
    "dup_sqrt",
    "dup_heavy",
    "dup_skew",
)


@dataclass(frozen=True)
class BenchmarkConfig:
    """Configuration for generating a matched-pair benchmark split."""

    n: int = 32
    task: str = "match3_query"
    arithmetic: str = "dyadic_large"
    duplicates: str = "dup_sqrt"
    grid_bits: int = 20
    small_modulus: int = 64
    distinct_indices: bool = True
    allow_degenerate_witness: bool = False
    match_residues: bool = True
    match_unary_shortcuts: bool = True
    num_pairs: int = 64
    seed: int = 137


@dataclass(frozen=True)
class BenchmarkExample:
    """Single evaluated example (context X, target t, exact label y)."""

    pair_id: int
    context: Tuple[int, ...]
    target: int
    label: bool
    modulus: int
    grid_bits: int
    task: str
    distinct_indices: bool
    witness_count: int
    witnesses: Tuple[Tuple[int, ...], ...]
    distinct_count: int


@dataclass(frozen=True)
class MatchedPair:
    """Matched positive/negative pair sharing the exact same context X."""

    pair_id: int
    context: Tuple[int, ...]
    pos_target: int
    neg_target: int
    pos_witness: Tuple[int, ...]
    modulus: int
    grid_bits: int
    task: str
    distinct_indices: bool
    distinct_count: int

    def to_examples(self) -> Tuple[BenchmarkExample, BenchmarkExample]:
        """Expand into (positive_example, negative_example)."""
        pos = BenchmarkExample(
            pair_id=self.pair_id,
            context=self.context,
            target=self.pos_target,
            label=True,
            modulus=self.modulus,
            grid_bits=self.grid_bits,
            task=self.task,
            distinct_indices=self.distinct_indices,
            witness_count=1,
            witnesses=(self.pos_witness,),
            distinct_count=self.distinct_count,
        )
        neg = BenchmarkExample(
            pair_id=self.pair_id,
            context=self.context,
            target=self.neg_target,
            label=False,
            modulus=self.modulus,
            grid_bits=self.grid_bits,
            task=self.task,
            distinct_indices=self.distinct_indices,
            witness_count=0,
            witnesses=(),
            distinct_count=self.distinct_count,
        )
        return pos, neg


@dataclass(frozen=True)
class SplitBundle:
    """Deterministic split containing matched pairs and flattened examples."""

    name: str
    config: BenchmarkConfig
    grid_spec: GridSpec
    pairs: Tuple[MatchedPair, ...]
    examples: Tuple[BenchmarkExample, ...]
    digest: str


# ---------------------------------------------------------------------------
# Independent exact oracles
# ---------------------------------------------------------------------------


def canonical_witnesses(
    context: Sequence[int],
    target: int,
    modulus: int,
    task: str = "match3_query",
    distinct_indices: bool = True,
) -> Tuple[Tuple[int, ...], ...]:
    """Return all canonical sorted value-multiset witnesses for (context, target).

    Completely independent of the generator. Works for arbitrary integer inputs,
    duplicates, and positive moduli.
    """
    if modulus <= 0:
        raise ValueError(f"modulus must be positive, got {modulus}")
    if task not in TASKS:
        raise ValueError(f"Unknown task {task!r}; expected one of {TASKS}")

    counts: Counter[int] = Counter(int(v) % modulus for v in context)
    uniq = sorted(counts.keys())
    t = int(target) % modulus
    found: set[Tuple[int, ...]] = set()

    if task == "match3_query":
        for a in uniq:
            b = (-a - t) % modulus
            if b < a or b not in counts:
                continue
            if distinct_indices and a == b and counts[a] < 2:
                continue
            found.add((a, b))
    else:  # sum3_target: (a + b + c) % M == t
        d = len(uniq)
        for i in range(d):
            a = uniq[i]
            ca = counts[a]
            for j in range(i, d):
                b = uniq[j]
                if distinct_indices and a == b and ca < 2:
                    continue
                c = (t - a - b) % modulus
                if c < b or c not in counts:
                    continue
                if distinct_indices:
                    needed = 1 + (1 if c == a else 0) + (1 if c == b else 0)
                    if counts[c] < needed:
                        continue
                found.add((a, b, c))

    return tuple(sorted(found))


def oracle_witness_count(
    context: Sequence[int],
    target: int,
    modulus: int,
    task: str = "match3_query",
    distinct_indices: bool = True,
) -> int:
    """Return the exact number of canonical value-multiset witnesses."""
    return len(canonical_witnesses(context, target, modulus, task, distinct_indices))


def oracle_decide(
    context: Sequence[int],
    target: int,
    modulus: int,
    task: str = "match3_query",
    distinct_indices: bool = True,
) -> bool:
    """Return exact Boolean label for (context, target)."""
    return oracle_witness_count(context, target, modulus, task, distinct_indices) > 0


# ---------------------------------------------------------------------------
# Distinct count & multiplicity sampling (stdlib-only)
# ---------------------------------------------------------------------------


def target_distinct_count(n: int, duplicates: str) -> int:
    """Determine distinct value count d for sequence length n and duplicate regime."""
    if n < 3:
        raise ValueError(f"n must be >= 3, got {n}")
    if duplicates not in DUPLICATE_REGIMES:
        raise ValueError(
            f"Unknown duplicate regime {duplicates!r}; expected one of {DUPLICATE_REGIMES}"
        )
    if duplicates == "distinct":
        return n
    if duplicates in ("dup_sqrt", "dup_skew"):
        # Matches sqrt(2 * (2n) * ln 2) scaling used in Match3 small/matched studies.
        d = int(round(math.sqrt(4.0 * float(n) * math.log(2.0))))
        return max(4, min(n, d))
    if duplicates == "dup_heavy":
        return max(4, min(n, n // 4))
    raise AssertionError(f"Unhandled duplicate regime {duplicates!r}")


def _sample_balanced_multiplicities(rng: random.Random, n: int, d: int) -> List[int]:
    """Sample balanced randomized multiplicities summing to n across d values."""
    q, r = divmod(n, d)
    counts = [q + (1 if i < r else 0) for i in range(d)]
    rng.shuffle(counts)
    center = int(round(n / float(d)))
    if d >= 2 and (center >= 3 or (r == 0 and q >= 2)):
        lo_c = max(1, center - 1)
        hi_c = center + 1
        n_swaps = max(1, d // 3) if center >= 3 else 1
        for _ in range(n_swaps):
            src = rng.randrange(d)
            dst = rng.randrange(d)
            if src != dst and counts[src] > lo_c and counts[dst] < hi_c:
                counts[src] -= 1
                counts[dst] += 1
    return counts


def _sample_skew_multiplicities(rng: random.Random, n: int, d: int) -> List[int]:
    """Sample heavy-head skewed multiplicities summing to n (all >= 1)."""
    if d >= n:
        return [1] * n
    counts = [1] * d
    rem = n - d
    # Concentrate ~55% of excess mass onto two heavy values (when d >= 4)
    # and spread the remainder randomly across all d values.
    if d >= 4 and rem >= 4:
        h1 = max(1, int(round(0.35 * rem)))
        h2 = max(1, int(round(0.20 * rem)))
        h1 = min(h1, rem)
        counts[0] += h1
        rem -= h1
        h2 = min(h2, rem)
        counts[1] += h2
        rem -= h2
    for _ in range(rem):
        counts[rng.randrange(d)] += 1
    rng.shuffle(counts)
    return counts


def _sample_distinct_values(rng: random.Random, m: int, d: int) -> List[int]:
    """Sample d distinct values uniformly without replacement from Z_m."""
    if d > m:
        raise ValueError(f"Cannot sample d={d} distinct values from Z_{m}")
    if d * 4 >= m:
        return rng.sample(range(m), d)
    chosen: set[int] = set()
    while len(chosen) < d:
        chosen.add(rng.randrange(m))
    return list(chosen)


def _unary_signature(
    uniq_set: set[int],
    uniq_list: Sequence[int],
    target: int,
    modulus: int,
    task: str,
) -> Tuple[bool, bool, bool, bool]:
    """Compute the 4-bit unary shortcut signature of (context, target).

    Components:
      0. ``target in X``
      1. ``(-target) % M in X``
      2. ``exists x in X: (2*x + target) % M == 0`` (unary self-pair shortcut)
      3. ``exists x in X: (3*x) % M == target`` (unary self-triple shortcut)
    """
    t = target % modulus
    neg_t = (-t) % modulus
    t_in_x = t in uniq_set
    neg_t_in_x = neg_t in uniq_set
    has_self2 = any((2 * u + t) % modulus == 0 for u in uniq_list)
    has_self3 = (
        any((3 * u) % modulus == t for u in uniq_list)
        if task == "sum3_target"
        else False
    )
    return (t_in_x, neg_t_in_x, has_self2, has_self3)


def _sample_context_and_pair(
    rng: random.Random,
    cfg: BenchmarkConfig,
    spec: GridSpec,
    pair_id: int,
    forbidden_contexts: set[Tuple[int, ...]] | None = None,
) -> MatchedPair:
    """Sample one validated matched pair (X, t^+, t^-) on ``spec.base_modulus``
    and lift to ``spec.modulus`` when ``cfg.arithmetic == 'dyadic_lift'``.
    """
    m_base = spec.base_modulus
    d = target_distinct_count(cfg.n, cfg.duplicates)
    if d > m_base:
        raise ValueError(
            f"Distinct count d={d} exceeds base_modulus={m_base} for n={cfg.n}, "
            f"duplicates={cfg.duplicates!r}, arithmetic={cfg.arithmetic!r}"
        )
    if cfg.task == "sum3_target" and d < 3:
        raise ValueError(f"sum3_target requires d >= 3, got d={d}")
    if cfg.task == "match3_query" and d < 2:
        raise ValueError(f"match3_query requires d >= 2, got d={d}")

    g_res = math.gcd(m_base, 12) if cfg.match_residues else 1
    lift = spec.lift_scale if cfg.arithmetic == "dyadic_lift" else 1

    max_context_attempts = 2000
    for _ in range(max_context_attempts):
        uniq = _sample_distinct_values(rng, m_base, d)
        uniq_set = set(uniq)

        if cfg.duplicates == "distinct":
            mults = [1] * d
        elif cfg.duplicates == "dup_skew":
            mults = _sample_skew_multiplicities(rng, cfg.n, d)
        else:
            mults = _sample_balanced_multiplicities(rng, cfg.n, d)

        # Build context X and uniformly shuffle positions so position never leaks.
        x_base: List[int] = []
        for val, cnt in zip(uniq, mults):
            x_base.extend([val] * cnt)
        rng.shuffle(x_base)
        canon_x = tuple(sorted(v * lift for v in x_base))
        if forbidden_contexts is not None and canon_x in forbidden_contexts:
            continue

        # Attempt to pick a unique-witness positive target t^+ and matched negative t^-.
        # Try several candidate witnesses on this context before resampling X.
        pos_found = False
        pos_t_base = -1
        pos_wit_base: Tuple[int, ...] = ()
        pos_sig: Tuple[bool, bool, bool, bool] = (False, False, False, False)

        for _wit_try in range(48):
            if cfg.task == "match3_query":
                if cfg.allow_degenerate_witness:
                    a = rng.choice(uniq)
                    b = rng.choice(uniq)
                    if cfg.distinct_indices and a == b and x_base.count(a) < 2:
                        continue
                else:
                    a, b = rng.sample(uniq, 2)
                t_cand = (-a - b) % m_base
            else:
                if cfg.allow_degenerate_witness:
                    a = rng.choice(uniq)
                    b = rng.choice(uniq)
                    c = rng.choice(uniq)
                else:
                    a, b, c = rng.sample(uniq, 3)
                t_cand = (a + b + c) % m_base

            wits = canonical_witnesses(
                x_base, t_cand, m_base, cfg.task, cfg.distinct_indices
            )
            if len(wits) != 1:
                continue

            sig = _unary_signature(uniq_set, uniq, t_cand, m_base, cfg.task)
            if cfg.match_unary_shortcuts and not cfg.allow_degenerate_witness:
                # Reject unary self-shortcuts on hardened positive targets.
                if sig[2] or sig[3]:
                    continue
                # If 0 in X, (-t) in X would always imply a (0, -t) match3 witness
                # making negative matching impossible; reject such positives.
                if 0 in uniq_set and sig[1] and cfg.task == "match3_query":
                    continue

            pos_found = True
            pos_t_base = t_cand
            pos_wit_base = wits[0]
            pos_sig = sig
            break

        if not pos_found:
            continue

        # Sample matched negative t^- on the exact same context X.
        neg_found = False
        neg_t_base = -1
        residue = pos_t_base % g_res
        num_steps = (m_base - 1 - residue) // g_res + 1
        max_neg_tries = min(256, max(64, num_steps * 2))

        for _neg_try in range(max_neg_tries):
            k_step = rng.randrange(num_steps)
            t_neg = residue + k_step * g_res
            if t_neg == pos_t_base or t_neg >= m_base:
                continue
            if (
                oracle_witness_count(
                    x_base, t_neg, m_base, cfg.task, cfg.distinct_indices
                )
                != 0
            ):
                continue
            if cfg.match_unary_shortcuts:
                sig_neg = _unary_signature(uniq_set, uniq, t_neg, m_base, cfg.task)
                if sig_neg != pos_sig:
                    continue
            neg_found = True
            neg_t_base = t_neg
            break

        if not neg_found:
            continue

        x_final = tuple(v * lift for v in x_base)
        pos_t_final = pos_t_base * lift
        neg_t_final = neg_t_base * lift
        pos_wit_final = tuple(sorted(v * lift for v in pos_wit_base))

        # Final independent verification on the lifted/final modulus.
        assert (
            canonical_witnesses(
                x_final, pos_t_final, spec.modulus, cfg.task, cfg.distinct_indices
            )
            == (pos_wit_final,)
        )
        assert (
            oracle_witness_count(
                x_final, neg_t_final, spec.modulus, cfg.task, cfg.distinct_indices
            )
            == 0
        )

        if forbidden_contexts is not None:
            forbidden_contexts.add(canon_x)

        return MatchedPair(
            pair_id=pair_id,
            context=x_final,
            pos_target=pos_t_final,
            neg_target=neg_t_final,
            pos_witness=pos_wit_final,
            modulus=spec.modulus,
            grid_bits=spec.grid_bits,
            task=cfg.task,
            distinct_indices=cfg.distinct_indices,
            distinct_count=len(set(x_final)),
        )

    raise RuntimeError(
        f"Failed to generate valid matched pair for config={cfg} within "
        f"{max_context_attempts} attempts (base_modulus={m_base}, d={d})."
    )


def _compute_split_digest(pairs: Sequence[MatchedPair]) -> str:
    """Deterministic SHA-256 digest of all contexts, targets, and labels."""
    h = hashlib.sha256()
    for p in pairs:
        row = f"{p.pair_id}|{p.modulus}|{p.task}|{int(p.distinct_indices)}|"
        row += ",".join(str(v) for v in p.context)
        row += f"|+{p.pos_target}|-{p.neg_target}\n"
        h.update(row.encode("ascii"))
    return h.hexdigest()


def generate_matched_split(
    cfg: BenchmarkConfig,
    name: str = "split",
    forbidden_contexts: set[Tuple[int, ...]] | None = None,
) -> SplitBundle:
    """Generate a deterministic, leakage-hardened matched-pair benchmark split."""
    if cfg.task not in TASKS:
        raise ValueError(f"Unknown task {cfg.task!r}; expected one of {TASKS}")
    if cfg.arithmetic not in ARITHMETIC_REGIMES:
        raise ValueError(
            f"Unknown arithmetic regime {cfg.arithmetic!r}; expected one of {ARITHMETIC_REGIMES}"
        )
    if cfg.duplicates not in DUPLICATE_REGIMES:
        raise ValueError(
            f"Unknown duplicate regime {cfg.duplicates!r}; expected one of {DUPLICATE_REGIMES}"
        )
    if cfg.num_pairs < 0:
        raise ValueError(f"num_pairs must be >= 0, got {cfg.num_pairs}")

    spec = make_grid_spec(
        regime=cfg.arithmetic,
        grid_bits=cfg.grid_bits,
        small_modulus=cfg.small_modulus,
    )
    rng = random.Random(cfg.seed)
    pairs_list: List[MatchedPair] = []
    examples_list: List[BenchmarkExample] = []

    for pid in range(cfg.num_pairs):
        pair = _sample_context_and_pair(rng, cfg, spec, pid, forbidden_contexts)
        pairs_list.append(pair)
        pos_ex, neg_ex = pair.to_examples()
        examples_list.append(pos_ex)
        examples_list.append(neg_ex)

    pairs_t = tuple(pairs_list)
    digest = _compute_split_digest(pairs_t)
    return SplitBundle(
        name=name,
        config=cfg,
        grid_spec=spec,
        pairs=pairs_t,
        examples=tuple(examples_list),
        digest=digest,
    )


def generate_benchmark_suite(
    task: str = "match3_query",
    arithmetic: str = "dyadic_large",
    duplicates: str = "dup_sqrt",
    grid_bits: int = 20,
    small_modulus: int = 64,
    distinct_indices: bool = True,
    train_pairs: int = 64,
    val_pairs: int = 32,
    test_id_pairs: int = 32,
    heldout_lengths: Tuple[int, ...] = (64, 128),
    heldout_pairs: int = 32,
    base_seed: int = 137,
) -> Dict[str, SplitBundle]:
    """Build a complete length-extrapolation benchmark suite with cross-split disjointness.

    Default protocol:
      - ``train_len16`` and ``train_len32``: training lengths (16, 32)
      - ``val_len32``: in-distribution validation (n=32)
      - ``test_id_len32``: in-distribution test (n=32)
      - ``test_heldout_len64``, ``test_heldout_len128``: held-out length extrapolation
    All splits share the exact same ``grid_bits`` and ``GridSpec`` and have zero
    overlapping canonical contexts.
    """
    seen_contexts: set[Tuple[int, ...]] = set()
    splits: Dict[str, SplitBundle] = {}

    split_defs: List[Tuple[str, int, int, int]] = [
        ("train_len16", 16, train_pairs, base_seed + 101),
        ("train_len32", 32, train_pairs, base_seed + 202),
        ("val_len32", 32, val_pairs, base_seed + 303),
        ("test_id_len32", 32, test_id_pairs, base_seed + 404),
    ]
    for idx, n_ext in enumerate(heldout_lengths):
        split_defs.append(
            (f"test_heldout_len{n_ext}", n_ext, heldout_pairs, base_seed + 505 + 101 * idx)
        )

    for split_name, n_val, n_pairs, s_seed in split_defs:
        cfg = BenchmarkConfig(
            n=n_val,
            task=task,
            arithmetic=arithmetic,
            duplicates=duplicates,
            grid_bits=grid_bits,
            small_modulus=small_modulus,
            distinct_indices=distinct_indices,
            num_pairs=n_pairs,
            seed=s_seed,
        )
        splits[split_name] = generate_matched_split(
            cfg, name=split_name, forbidden_contexts=seen_contexts
        )

    ok, overlap = verify_cross_split_disjointness(splits)
    if not ok:
        raise AssertionError(f"Cross-split context overlap detected: {overlap}")
    return splits


def verify_cross_split_disjointness(
    splits: Dict[str, SplitBundle],
) -> Tuple[bool, int]:
    """Verify that no canonical context multiset appears in two different splits."""
    seen: Dict[Tuple[int, ...], str] = {}
    overlaps = 0
    for name, bundle in splits.items():
        local_seen: set[Tuple[int, ...]] = set()
        for p in bundle.pairs:
            canon = tuple(sorted(p.context))
            if canon in seen and seen[canon] != name:
                overlaps += 1
            local_seen.add(canon)
        for c in local_seen:
            seen.setdefault(c, name)
    return overlaps == 0, overlaps


# ---------------------------------------------------------------------------
# Deliberately leaky naive baseline generator (for leakage audit ablation)
# ---------------------------------------------------------------------------


def generate_naive_leaky_split(
    n: int = 32,
    task: str = "match3_query",
    arithmetic: str = "dyadic_large",
    duplicates: str = "dup_sqrt",
    grid_bits: int = 20,
    small_modulus: int = 64,
    num_pairs: int = 200,
    seed: int = 999,
    leak_mode: str = "paired_unmatched_target",
) -> Tuple[BenchmarkExample, ...]:
    """Generate a naive dataset exhibiting realistic label-leakage pathologies.

    Modes:
      - ``paired_unmatched_target``: Shares X between positive and negative,
        samples positive targets from random pairs with replacement (allowing
        self-pairs 2x + t == 0 and Cauchy-Schwarz parity convolution bias) and
        samples negative targets uniformly from Z_M without residue or unary
        matching.
      - ``unpaired_planted``: Generates positives by overwriting a random slot
        to plant a witness (causing distinctness/context shift when duplicates
        exist) and negatives independently with no context pairing.
    """
    spec = make_grid_spec(
        regime=arithmetic, grid_bits=grid_bits, small_modulus=small_modulus
    )
    m = spec.base_modulus
    lift = spec.lift_scale if arithmetic == "dyadic_lift" else 1
    d = target_distinct_count(n, duplicates)
    rng = random.Random(seed)
    examples: List[BenchmarkExample] = []

    if leak_mode == "paired_unmatched_target":
        for pid in range(num_pairs):
            uniq = _sample_distinct_values(rng, m, d)
            mults = (
                [1] * d
                if duplicates == "distinct"
                else _sample_balanced_multiplicities(rng, n, d)
            )
            x_base: List[int] = []
            for v, c in zip(uniq, mults):
                x_base.extend([v] * c)
            rng.shuffle(x_base)

            # Naive positive: draw positions WITH replacement (causes self-pair
            # parity bias + Cauchy-Schwarz even-sum bias!).
            if task == "match3_query":
                a = rng.choice(x_base)
                b = rng.choice(x_base)
                t_pos = (-a - b) % m
            else:
                a = rng.choice(x_base)
                b = rng.choice(x_base)
                c = rng.choice(x_base)
                t_pos = (a + b + c) % m

            # Naive negative: uniform in Z_M rejecting witnesses (no residue/unary match).
            t_neg = rng.randrange(m)
            while oracle_decide(x_base, t_neg, m, task, distinct_indices=False):
                t_neg = rng.randrange(m)

            x_fin = tuple(v * lift for v in x_base)
            t_pos_fin = t_pos * lift
            t_neg_fin = t_neg * lift
            w_pos = canonical_witnesses(
                x_fin, t_pos_fin, spec.modulus, task, distinct_indices=False
            )
            examples.append(
                BenchmarkExample(
                    pair_id=pid,
                    context=x_fin,
                    target=t_pos_fin,
                    label=True,
                    modulus=spec.modulus,
                    grid_bits=spec.grid_bits,
                    task=task,
                    distinct_indices=False,
                    witness_count=len(w_pos),
                    witnesses=w_pos,
                    distinct_count=len(set(x_fin)),
                )
            )
            examples.append(
                BenchmarkExample(
                    pair_id=pid,
                    context=x_fin,
                    target=t_neg_fin,
                    label=False,
                    modulus=spec.modulus,
                    grid_bits=spec.grid_bits,
                    task=task,
                    distinct_indices=False,
                    witness_count=0,
                    witnesses=(),
                    distinct_count=len(set(x_fin)),
                )
            )
        return tuple(examples)

    if leak_mode == "unpaired_planted":
        for pid in range(num_pairs):
            # Positive: sample context with d distinct values, pick random target,
            # then overwrite one position to plant a witness (shifts distinct count
            # and breaks balanced multiplicity!).
            uniq_p = _sample_distinct_values(rng, m, d)
            mults_p = (
                [1] * d
                if duplicates == "distinct"
                else _sample_balanced_multiplicities(rng, n, d)
            )
            xp: List[int] = []
            for v, c in zip(uniq_p, mults_p):
                xp.extend([v] * c)
            rng.shuffle(xp)
            tp = rng.randrange(m)
            if task == "match3_query":
                xp[1] = (-xp[0] - tp) % m
            else:
                xp[2] = (tp - xp[0] - xp[1]) % m
            rng.shuffle(xp)
            xp_fin = tuple(v * lift for v in xp)
            tp_fin = tp * lift
            w_pos = canonical_witnesses(
                xp_fin, tp_fin, spec.modulus, task, distinct_indices=True
            )
            examples.append(
                BenchmarkExample(
                    pair_id=pid,
                    context=xp_fin,
                    target=tp_fin,
                    label=True,
                    modulus=spec.modulus,
                    grid_bits=spec.grid_bits,
                    task=task,
                    distinct_indices=True,
                    witness_count=len(w_pos),
                    witnesses=w_pos,
                    distinct_count=len(set(xp_fin)),
                )
            )

            # Negative: independent context untouched + uniform non-witness target.
            uniq_n = _sample_distinct_values(rng, m, d)
            mults_n = (
                [1] * d
                if duplicates == "distinct"
                else _sample_balanced_multiplicities(rng, n, d)
            )
            xn: List[int] = []
            for v, c in zip(uniq_n, mults_n):
                xn.extend([v] * c)
            rng.shuffle(xn)
            tn = rng.randrange(m)
            while oracle_decide(xn, tn, m, task, distinct_indices=True):
                tn = rng.randrange(m)
            xn_fin = tuple(v * lift for v in xn)
            tn_fin = tn * lift
            examples.append(
                BenchmarkExample(
                    pair_id=pid,
                    context=xn_fin,
                    target=tn_fin,
                    label=False,
                    modulus=spec.modulus,
                    grid_bits=spec.grid_bits,
                    task=task,
                    distinct_indices=True,
                    witness_count=0,
                    witnesses=(),
                    distinct_count=len(set(xn_fin)),
                )
            )
        return tuple(examples)

    raise ValueError(f"Unknown leak_mode {leak_mode!r}")


# ---------------------------------------------------------------------------
# Serialization helper (stdlib JSONL, no external deps)
# ---------------------------------------------------------------------------


def serialize_split_jsonl(bundle: SplitBundle) -> str:
    """Serialize a SplitBundle to deterministic JSONL lines (one per example)."""
    lines: List[str] = []
    for ex in bundle.examples:
        rec = {
            "split": bundle.name,
            "pair_id": ex.pair_id,
            "context": list(ex.context),
            "target": ex.target,
            "label": int(ex.label),
            "modulus": ex.modulus,
            "grid_bits": ex.grid_bits,
            "task": ex.task,
            "distinct_indices": ex.distinct_indices,
            "witness_count": ex.witness_count,
            "distinct_count": ex.distinct_count,
        }
        lines.append(json.dumps(rec, separators=(",", ":")))
    return "\n".join(lines) + ("\n" if lines else "")
