"""Exact integer/rational verifier for the first two position-free layers of work/MeanRank.lean.

Verifies the two-layer mean-based rank and multiplicity network from:
  - work/MeanRank.lean         (parallel prefix histograms, local descent, weighted histograms, ranks)
  - work/MeanOps.lean          (read, nearest, sumAt, copy, error < 1/(4*2^L), scaled < 1/4)
  - work/FixedMean.lean        (fixed-grid softmax head with exact tick weight S // c)
  - work/MeanBound.lean        (real-internal softmax with output-floor quantization q_R)
  - work/IntegerHistogram.lean (decode(N+1, z) = (z + N) // (N + 1) distinct count recovery)
  - work/RadixOrder.lean       (pref, digit, radix rank decomposition)

Arithmetic modes mirrored using only Python standard-library exact int / Fraction arithmetic:
  1. Fixed-grid (.fixed / FullHead):
     - Off-key exp values quantize to exact 0 on the 1/S grid (S = 2^(192*L), R = 2^L).
     - Exact grid integer tick weight w_num = S // c (exact with zero remainder iff c is a power of 2).
     - Head output tick T_fixed = w_num * V (value T_fixed / S).
  2. Real-internal with output-floor (.boundary / RealHead):
     - Sound pre-q interval around ideal selected mean mu = V / c:
         u in [mu - delta, mu + delta],  delta = N * 2^L * 2 * 2^(-192*L) = (2 * N * R) / S.
     - All possible floored ticks T = floor(u * S) lie in [T_min, T_max]:
         T_0 = (V * S) // c,  T_min = T_0 - 2 * N * R,  T_max = T_0 + 2 * N * R.
     - Verifies error margins and deterministic integer recovery at BOTH endpoints T_min and T_max
       (implying every tick in [T_min, T_max] recovers identically by monotonicity), and explicitly
       enumerates every tick in [T_min, T_max] on tiny cases.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
import random
import time


def ceil_log2(n: int) -> int:
    """Exact ceil(log2(n)) for n >= 0."""
    return (n - 1).bit_length() if n > 1 else 0


def compute_L(N: int, M: int, max_val: int = 0) -> int:
    """L = max(2, ceil(log2(max(N + 1, M, max_val))))."""
    return max(2, ceil_log2(max(N + 1, M, max_val)))


def radix_A(N: int) -> int:
    """Standard radix base from SparseAlgorithm.radix: floor(sqrt(N)) + 1."""
    return math.isqrt(N) + 1


def min_H(A: int, M: int) -> int:
    """Smallest H >= 1 with A^H >= M."""
    assert A >= 2 and M >= 1
    H = 1
    p = A
    while p < M:
        p *= A
        H += 1
    return H


def pref(A: int, y: int, u: int) -> int:
    """RadixOrder.pref A y u = y // A^u."""
    return y // (A ** u)


def digit(A: int, y: int, u: int) -> int:
    """RadixOrder.digit A y u = (y // A^u) % A."""
    return (y // (A ** u)) % A


def decode_hist(T: int, z: int) -> int:
    """IntegerHistogram.decode T z = (z + T - 1) // T."""
    assert T >= 1 and z >= 0
    return (z + T - 1) // T


def nearest_from_tick(tick: int, scale: int, S: int) -> int:
    """Exact MeanOps.nearest(scale * (tick / S)) = floor(scale * tick / S + 1/2)_+."""
    assert scale >= 1 and S >= 1
    num = 2 * scale * tick + S
    assert num >= 0, f"Unexpected negative shifted tick value: num={num}"
    return num // (2 * S)


def format_ratio_sci(num: int, den: int) -> str:
    """Exact integer-based scientific summary of num / den without float underflow."""
    if num == 0:
        return "0"
    assert num > 0 and den > 0
    # Compute floor(log2(den / num)) = bit slack, plus base-10 exponent via integer scaling.
    # For display only: exact integer bit-length difference and 3 significant digits in base 10.
    # Find k such that 10^k * num >= den (or num >= 10^k * den).
    if num >= den:
        q = num // den
        return f"{q} (exact >= 1)"
    # Compute floor(log10(den / num)):
    # Approximate with bit_length first, then refine exactly.
    est = int((den.bit_length() - num.bit_length()) * 0.3010299956639812)
    if est < 0:
        est = 0
    p10 = 10 ** est
    while num * p10 * 10 < den:
        p10 *= 10
        est += 1
    while est > 0 and num * p10 >= den:
        p10 //= 10
        est -= 1
    # Now num * 10^est < den <= num * 10^(est + 1), so num/den in (10^(-est-1), 10^(-est)].
    # Extract 3 significant digits: floor(num * 10^(est + 3) / den) in [100, 999].
    sig = (num * p10 * 1000) // den
    return f"{sig / 100:.2f}e-{est + 1}"


def format_bit_slack(num: int, den: int) -> str:
    """Exact floor(log2(den / num)) for 0 < num < den."""
    if num == 0:
        return "inf"
    assert 0 < num < den
    q = den // num
    return f">={q.bit_length() - 1} bits"


@dataclass
class MeanTelemetry:
    cases: int = 0
    entries: int = 0
    heads: int = 0
    channels: int = 0
    queries: int = 0
    min_L: int = 10**9
    max_L: int = 0
    min_c: int = 10**9
    max_c: int = 0
    pow2_c_queries: int = 0
    nonpow2_c_queries: int = 0
    pow2_exact_weights: int = 0
    nonpow2_rem_weights: int = 0
    explicit_ticks_checked: int = 0
    hist_cells_checked: int = 0
    # Max error ratios as exact (num, den) pairs (compared via cross-multiplication).
    max_fixed_mean_ratio: tuple[int, int] = (0, 1)      # |y_fixed - mu| / (1/(4R))
    max_boundary_mean_ratio: tuple[int, int] = (0, 1)   # max(|y_lo-mu|, |y_hi-mu|) / (1/(4R))
    max_fixed_scaled_err: tuple[int, int] = (0, 1)      # |c * y_fixed - V| (target < 1/4)
    max_boundary_scaled_err: tuple[int, int] = (0, 1)   # max(|c*y_lo - V|, |c*y_hi - V|) (< 1/4)
    max_hist_rem_ratio: tuple[int, int] = (0, 1)        # (f*(N+1) - raw) / (N+1) (target <= N/(N+1))
    max_hist_rem_gap: int = 10**9                       # min over cells of (N - rem) >= 0

    def _update_max(self, cur: tuple[int, int], num: int, den: int) -> tuple[int, int]:
        c_num, c_den = cur
        if num * c_den > c_num * den:
            g = math.gcd(num, den)
            return (num // g, den // g)
        return cur

    def record_L(self, L: int) -> None:
        if L < self.min_L:
            self.min_L = L
        if L > self.max_L:
            self.max_L = L

    def record_query_c(self, c: int, w_rem: int) -> None:
        self.queries += 1
        if c < self.min_c:
            self.min_c = c
        if c > self.max_c:
            self.max_c = c
        is_pow2 = (c & (c - 1)) == 0
        if is_pow2:
            assert w_rem == 0, f"Power-of-two c={c} must divide S=2^(192L) exactly"
            self.pow2_c_queries += 1
            self.pow2_exact_weights += 1
        else:
            assert w_rem > 0, f"Non-power-of-two c={c} cannot divide S=2^(192L)"
            self.nonpow2_c_queries += 1
            self.nonpow2_rem_weights += 1

    def record_channel_errors(
        self,
        c: int,
        R: int,
        S: int,
        err_fixed_cs: int,
        err_bound_cs: int,
    ) -> None:
        """Record exact |c*T - V*S| errors against 1/(4R) mean bound and 1/4 scaled bound."""
        self.channels += 1
        # Mean error = err_cs / (c * S); ratio to 1/(4*R) is (4 * R * err_cs) / (c * S).
        den_mean = c * S
        num_fixed = 4 * R * err_fixed_cs
        num_bound = 4 * R * err_bound_cs
        assert num_fixed < den_mean, "FixedMean error >= 1/(4*R)"
        assert num_bound < den_mean, "MeanBound error >= 1/(4*R)"
        # Scaled error = err_cs / S; must be < 1/4, i.e. 4 * err_cs < S.
        assert 4 * err_fixed_cs < S, "FixedMean scaled error >= 1/4"
        assert 4 * err_bound_cs < S, "MeanBound scaled error >= 1/4"

        self.max_fixed_mean_ratio = self._update_max(
            self.max_fixed_mean_ratio, num_fixed, den_mean
        )
        self.max_boundary_mean_ratio = self._update_max(
            self.max_boundary_mean_ratio, num_bound, den_mean
        )
        self.max_fixed_scaled_err = self._update_max(
            self.max_fixed_scaled_err, err_fixed_cs, S
        )
        self.max_boundary_scaled_err = self._update_max(
            self.max_boundary_scaled_err, err_bound_cs, S
        )

    def record_hist_cell(self, N: int, raw: int, decoded: int) -> None:
        self.hist_cells_checked += 1
        T = N + 1
        rem = decoded * T - raw
        assert 0 <= rem <= N, f"IntegerHistogram remainder out of range: rem={rem}, N={N}"
        gap = N - rem
        if gap < self.max_hist_rem_gap:
            self.max_hist_rem_gap = gap
        self.max_hist_rem_ratio = self._update_max(self.max_hist_rem_ratio, rem, T)


@dataclass
class HeadTickBundle:
    """Exact grid ticks for a single (query, channel) under fixed and boundary modes."""
    t_fixed: int
    t_min: int
    t_max: int
    c_true: int
    v_sum_true: int


def _build_channel_bundle(
    N: int,
    L: int,
    R: int,
    S: int,
    c: int,
    w_num: int,
    w_rem: int,
    V: int,
    stats: MeanTelemetry | None,
) -> HeadTickBundle:
    """Compute exact fixed-grid tick and sound real-softmax tick interval [T_min, T_max]."""
    assert c >= 1 and 0 <= V <= c * R
    # Fixed-grid output tick: q_R(weight(L, c) * V) = (S // c) * V / S.
    t_fixed = w_num * V
    # Exact |c * t_fixed - V * S| = V * (S % c).
    err_fixed_cs = V * w_rem
    assert abs(c * t_fixed - V * S) == err_fixed_cs
    # FixedMean.lean bound: |y_fixed - mu| <= R^2 / S, i.e. err_fixed_cs <= c * R^2.
    assert err_fixed_cs <= c * R * R

    # Real-internal sound interval before q_R:
    #   u in [V/c - delta, V/c + delta], delta = N * 2^L * 2 * 2^(-192*L) = (2 * N * R) / S.
    # Floored ticks T = floor(u * S) lie in [T_0 - 2*N*R, T_0 + 2*N*R], where T_0 = (V * S) // c.
    delta_ticks = 2 * N * R
    t_0, r_0 = divmod(V * S, c)
    t_min = t_0 - delta_ticks
    t_max = t_0 + delta_ticks

    # Fixed-grid tick always lies inside [t_min, t_max].
    assert t_min <= t_fixed <= t_max, (
        f"Fixed tick outside sound interval: t_min={t_min}, t_fixed={t_fixed}, t_max={t_max}"
    )

    err_lo_cs = abs(c * t_min - V * S)
    err_hi_cs = abs(c * t_max - V * S)
    assert err_lo_cs == delta_ticks * c + r_0
    assert err_hi_cs == delta_ticks * c - r_0
    err_bound_cs = err_lo_cs if err_lo_cs >= err_hi_cs else err_hi_cs

    if stats is not None:
        stats.record_channel_errors(c, R, S, err_fixed_cs, err_bound_cs)

    return HeadTickBundle(
        t_fixed=t_fixed,
        t_min=t_min,
        t_max=t_max,
        c_true=c,
        v_sum_true=V,
    )


def eval_head_indexed(
    L: int,
    queries: list[int],
    keys: list[int],
    value_channels: list[list[int]],
    stats: MeanTelemetry | None = None,
) -> list[list[HeadTickBundle]]:
    """Position-free attention head via exact bucketed reduction (identical to O(N^2) head).

    Returns bundles[p][i] for channel p in 0..P-1 and row i in 0..N-1.
    """
    N = len(queries)
    P = len(value_channels)
    R = 1 << L
    S = 1 << (192 * L)
    assert len(keys) == N
    for ch in value_channels:
        assert len(ch) == N
        for v in ch:
            assert 0 <= v <= R, f"Value {v} exceeds 2^L = {R}"

    if stats is not None:
        stats.heads += 1

    key_counts: dict[int, int] = {}
    key_sums: dict[int, list[int]] = {}
    for j in range(N):
        kj = keys[j]
        key_counts[kj] = key_counts.get(kj, 0) + 1
        acc = key_sums.get(kj)
        if acc is None:
            acc = [0] * P
            key_sums[kj] = acc
        for p in range(P):
            acc[p] += value_channels[p][j]

    q_cache: dict[int, list[HeadTickBundle]] = {}
    out: list[list[HeadTickBundle]] = [[None] * N for _ in range(P)]  # type: ignore[list-item]

    for i in range(N):
        qi = queries[i]
        cached = q_cache.get(qi)
        if cached is None:
            c = key_counts.get(qi, 0)
            assert c >= 1, f"Empty selection for query key {qi}"
            w_num, w_rem = divmod(S, c)
            assert w_num > 0, f"Non-positive tick weight for c={c}, L={L}"
            if stats is not None:
                stats.record_query_c(c, w_rem)
            sums = key_sums[qi]
            cached = [
                _build_channel_bundle(N, L, R, S, c, w_num, w_rem, sums[p], stats)
                for p in range(P)
            ]
            q_cache[qi] = cached
        for p in range(P):
            out[p][i] = cached[p]

    return out


def eval_head_direct_matrix(
    L: int,
    queries: list[int],
    keys: list[int],
    value_channels: list[list[int]],
) -> list[list[HeadTickBundle]]:
    """Literal O(N^2) dot-product attention head mirroring ExactGather Q/K and RealHead enclosure.

    Explicitly computes:
      - Q(L, a) . K(b, True) = -192 * L * (a - b)^2
      - Fixed-grid q_R(exp(logit)) = 1 if a == b else 0
      - Real-softmax rational enclosure [u_lo, u_hi] for 0 < exp(off-key) < 1/S,
        asserting [u_lo, u_hi] is contained in [mu - delta, mu + delta].
    """
    N = len(queries)
    P = len(value_channels)
    R = 1 << L
    S = 1 << (192 * L)
    assert len(keys) == N
    for ch in value_channels:
        assert len(ch) == N
        for v in ch:
            assert 0 <= v <= R

    out: list[list[HeadTickBundle]] = [[None] * N for _ in range(P)]  # type: ignore[list-item]

    for i in range(N):
        a = queries[i]
        q0 = -192 * L * a * a
        q1 = 384 * L * a
        q2 = -192 * L

        c = 0
        off_cnt = 0
        sel_sums = [0] * P
        off_sums = [0] * P

        for j in range(N):
            b = keys[j]
            dot = q0 * 1 + q1 * b + q2 * (b * b)
            expected_score = -192 * L * (a - b) * (a - b)
            assert dot == expected_score
            if dot == 0:
                assert a == b
                c += 1
                for p in range(P):
                    sel_sums[p] += value_channels[p][j]
            else:
                assert a != b and dot <= -192 * L
                off_cnt += 1
                for p in range(P):
                    off_sums[p] += value_channels[p][j]

        assert c >= 1 and c + off_cnt == N
        w_num, w_rem = divmod(S, c)
        assert w_num > 0

        delta = Fraction(2 * N * R, S)
        for p in range(P):
            V = sel_sums[p]
            V_off = off_sums[p]
            mu = Fraction(V, c)
            # Sound exact rational enclosure for real softmax u = (V + sum_{off} e_j v_j) / (c + sum_{off} e_j)
            # given 0 < e_j < 1/S for every off-key j:
            u_lo = Fraction(V * S, c * S + off_cnt)
            u_hi = Fraction(V * S + V_off, c * S)
            assert mu - delta <= u_lo <= mu <= u_hi <= mu + delta, (
                f"Real softmax enclosure escaped sound interval: mu={mu}, u_lo={u_lo}, u_hi={u_hi}"
            )
            # Verify floor(u_lo * S) and floor(u_hi * S) lie in [t_min, t_max].
            bundle = _build_channel_bundle(N, L, R, S, c, w_num, w_rem, V, stats=None)
            t_u_lo = (u_lo.numerator * S) // u_lo.denominator
            t_u_hi = (u_hi.numerator * S) // u_hi.denominator
            assert bundle.t_min <= t_u_lo <= t_u_hi <= bundle.t_max
            out[p][i] = bundle

    return out


def recover_deterministic(
    bundle: HeadTickBundle,
    scale: int,
    S: int,
    stats: MeanTelemetry | None = None,
    explicit_tick_limit: int = 0,
) -> int:
    """Apply nearest(scale * y) to fixed, boundary_lo, and boundary_hi ticks; assert all match.

    By monotonicity of T -> floor(scale * T / S + 1/2), matching at T_min and T_max proves
    deterministic recovery for every tick T in [T_min, T_max]. When T_max - T_min <= explicit_tick_limit,
    also checks every individual integer tick in [T_min, T_max] directly.
    """
    val_fixed = nearest_from_tick(bundle.t_fixed, scale, S)
    val_lo = nearest_from_tick(bundle.t_min, scale, S)
    val_hi = nearest_from_tick(bundle.t_max, scale, S)
    assert val_fixed == val_lo == val_hi, (
        f"Non-deterministic recovery: fixed={val_fixed}, lo={val_lo}, hi={val_hi}, scale={scale}"
    )

    span = bundle.t_max - bundle.t_min
    if explicit_tick_limit > 0 and span <= explicit_tick_limit:
        for t in range(bundle.t_min, bundle.t_max + 1):
            vt = nearest_from_tick(t, scale, S)
            assert vt == val_fixed, f"Tick {t} recovered {vt} != {val_fixed}"
        if stats is not None:
            stats.explicit_ticks_checked += span + 1

    return val_fixed


@dataclass
class MeanRankTrace:
    L: int
    A: int
    H: int
    # Layer 1 outputs: (tok, copies) per row
    layer1_tok: list[int]
    layer1_copies: list[int]
    # Layer 1 full prefix-count reconstruction [i][u][b] and descent path [i][s] (s=0..H)
    layer1_prefix_counts: list[list[list[int]]]
    layer1_descent: list[list[int]]
    # Layer 2 outputs: (tok, r, D) per row
    layer2_tok: list[int]
    layer2_rank: list[int]
    layer2_D: list[int]
    # Layer 2 parent sizes [i][u], raw weighted sums [i][u][b], decoded distinct histograms [i][u][b]
    layer2_parent_sizes: list[list[int]]
    layer2_raw_weighted: list[list[list[int]]]
    layer2_hist: list[list[list[int]]]


def run_mean_rank_two_layers(
    x: list[int],
    L: int,
    A: int,
    H: int,
    stats: MeanTelemetry | None = None,
    use_direct_matrix: bool = False,
    explicit_tick_limit: int = 0,
) -> MeanRankTrace:
    """Execute the first two position-free attention layers of work/MeanRank.lean.

    Layer 1 (MeanRank.first):
      - Parallel attention heads:
          * self-copy head on keys=x, values=x
          * H parallel prefix-histogram heads (u = 0..H-1) on keys=pref(A, x, u+1),
            with A binary value channels 1_{digit(A, x, u) == b}
      - Local row-wise descent from c_0 = N through levels u = H-1 down to 0 to recover
        copies[i] = mult(x, x[i]), also reconstructing all prefix histograms in parallel.

    Layer 2 (MeanRank.second):
      - Input strictly from Layer 1 outputs w[i] = (tok[i], copies[i]).
      - Parallel attention heads:
          * self-copy head on keys=tok, values=tok
          * H parallel shared-score heads (u = 0..H-1) on keys=pref(A, tok, u+1),
            carrying BOTH A unweighted channels (for parent-size descent) AND A normalized
            weighted channels ((N+1) // copies[j]) * 1_{digit(A, tok, u) == b}.
      - Local descent supplies parent sizes c[i][u] = freq(A, tok, i, u+1).
      - Local weighted count reconstruction + IntegerHistogram.decode(N+1, .) yields f[i][u][b].
      - Local aggregation computes rank r[i] and distinct count D[i].
    """
    N = len(x)
    assert N >= 1
    assert L >= 2
    R = 1 << L
    S = 1 << (192 * L)
    assert N + 1 <= R, f"Requires N+1 <= 2^L (got N={N}, L={L})"
    assert A >= 2 and H >= 1
    AH = A ** H
    for xi in x:
        assert 0 <= xi < AH, f"Token {xi} not < A^H = {AH}"
        assert xi <= R, f"Token {xi} exceeds 2^L = {R}"

    if stats is not None:
        stats.cases += 1
        stats.entries += N
        stats.record_L(L)

    eval_head = (
        (lambda L_, q_, k_, v_: eval_head_direct_matrix(L_, q_, k_, v_))
        if use_direct_matrix
        else (lambda L_, q_, k_, v_: eval_head_indexed(L_, q_, k_, v_, stats=stats))
    )

    # ---------------- LAYER 1 (all heads in parallel on input x) ----------------
    l1_copy_bundles = eval_head(L, x, x, [x])[0]
    l1_level_bundles: list[list[list[HeadTickBundle]]] = []
    for u in range(H):
        parent_keys = [pref(A, xi, u + 1) for xi in x]
        digits_u = [digit(A, xi, u) for xi in x]
        channels_u = [[1 if digits_u[j] == b else 0 for j in range(N)] for b in range(A)]
        l1_level_bundles.append(eval_head(L, parent_keys, parent_keys, channels_u))

    # Layer 1 local post-processing (copy + descent + parallel prefix histogram reconstruction)
    l1_tok: list[int] = [0] * N
    l1_copies: list[int] = [0] * N
    l1_descent: list[list[int]] = []
    l1_prefix_counts: list[list[list[int]]] = [[[0] * A for _ in range(H)] for _ in range(N)]

    for i in range(N):
        ti = recover_deterministic(
            l1_copy_bundles[i], scale=1, S=S, stats=stats, explicit_tick_limit=explicit_tick_limit
        )
        l1_tok[i] = ti
        # Descend s = 0..H with separate verification on fixed, boundary_lo, boundary_hi tracks
        c_fixed = N
        c_lo = N
        c_hi = N
        path = [N]
        for s in range(H):
            u = H - 1 - s
            # Reconstruct ALL A digit channels at level u using parent count c_fixed
            row_sum_u = 0
            for b in range(A):
                bnd = l1_level_bundles[u][b][i]
                assert bnd.c_true == c_fixed, (
                    f"L1 parent size mismatch at row {i}, level {u}: desc={c_fixed}, true={bnd.c_true}"
                )
                cnt_ub = recover_deterministic(
                    bnd, scale=c_fixed, S=S, stats=stats, explicit_tick_limit=explicit_tick_limit
                )
                assert cnt_ub == bnd.v_sum_true
                l1_prefix_counts[i][u][b] = cnt_ub
                row_sum_u += cnt_ub
            assert row_sum_u == c_fixed, f"L1 histogram sum {row_sum_u} != parent {c_fixed}"

            bi = digit(A, ti, u)
            bnd_sel = l1_level_bundles[u][bi][i]
            c_fixed = nearest_from_tick(bnd_sel.t_fixed, c_fixed, S)
            c_lo = nearest_from_tick(bnd_sel.t_min, c_lo, S)
            c_hi = nearest_from_tick(bnd_sel.t_max, c_hi, S)
            assert c_fixed == c_lo == c_hi == l1_prefix_counts[i][u][bi]
            assert c_fixed >= 1
            path.append(c_fixed)

        l1_copies[i] = c_fixed
        l1_descent.append(path)

    # ---------------- LAYER 2 (all heads in parallel on Layer 1 outputs) ----------------
    # Strict layer boundary: only l1_tok and l1_copies are read here.
    T_scale = N + 1
    inv_weights = [T_scale // m for m in l1_copies]
    for wv in inv_weights:
        assert 1 <= wv <= R, f"Normalized weight {wv} outside [1, 2^L={R}]"

    l2_copy_bundles = eval_head(L, l1_tok, l1_tok, [l1_tok])[0]
    l2_unw_bundles: list[list[list[HeadTickBundle]]] = []
    l2_w_bundles: list[list[list[HeadTickBundle]]] = []

    for u in range(H):
        parent_keys = [pref(A, ti, u + 1) for ti in l1_tok]
        digits_u = [digit(A, ti, u) for ti in l1_tok]
        # Single shared-score head per level u carrying A unweighted + A weighted channels.
        unw_ch = [[1 if digits_u[j] == b else 0 for j in range(N)] for b in range(A)]
        w_ch = [[inv_weights[j] if digits_u[j] == b else 0 for j in range(N)] for b in range(A)]
        combined = eval_head(L, parent_keys, parent_keys, unw_ch + w_ch)
        l2_unw_bundles.append(combined[:A])
        l2_w_bundles.append(combined[A:])

    # Layer 2 local post-processing (copy + parent descent + weighted histogram decode + rank/D)
    l2_tok: list[int] = [0] * N
    l2_rank: list[int] = [0] * N
    l2_D: list[int] = [0] * N
    l2_parent_sizes: list[list[int]] = [[0] * H for _ in range(N)]
    l2_raw_weighted: list[list[list[int]]] = [[[0] * A for _ in range(H)] for _ in range(N)]
    l2_hist: list[list[list[int]]] = [[[0] * A for _ in range(H)] for _ in range(N)]

    for i in range(N):
        xi_out = recover_deterministic(
            l2_copy_bundles[i], scale=1, S=S, stats=stats, explicit_tick_limit=explicit_tick_limit
        )
        l2_tok[i] = xi_out

        # Descent on Layer 2 unweighted copy to obtain parent sizes c[i][u] = freq(A, tok, i, u+1).
        # Note: for u = H - 1 - s, descend(s) is the parent size at level u.
        c_fixed = N
        c_lo = N
        c_hi = N
        for s in range(H):
            u = H - 1 - s
            l2_parent_sizes[i][u] = c_fixed
            # Reconstruct weighted histogram at level u for all b in 0..A-1 using parent size c_fixed
            for b in range(A):
                wb = l2_w_bundles[u][b][i]
                assert wb.c_true == c_fixed, (
                    f"L2 parent size mismatch at row {i}, level {u}: desc={c_fixed}, true={wb.c_true}"
                )
                raw_fixed = nearest_from_tick(wb.t_fixed, c_fixed, S)
                raw_lo = nearest_from_tick(wb.t_min, c_lo, S)
                raw_hi = nearest_from_tick(wb.t_max, c_hi, S)
                raw_det = recover_deterministic(
                    wb, scale=c_fixed, S=S, stats=stats, explicit_tick_limit=explicit_tick_limit
                )
                assert raw_fixed == raw_lo == raw_hi == raw_det == wb.v_sum_true
                f_ub = decode_hist(T_scale, raw_det)
                if stats is not None:
                    stats.record_hist_cell(N, raw_det, f_ub)
                l2_raw_weighted[i][u][b] = raw_det
                l2_hist[i][u][b] = f_ub

            # Advance Layer 2 descent for the next deeper level (if any)
            bi = digit(A, xi_out, u)
            ub_sel = l2_unw_bundles[u][bi][i]
            assert ub_sel.c_true == c_fixed
            c_det = recover_deterministic(
                ub_sel, scale=c_fixed, S=S, stats=stats, explicit_tick_limit=explicit_tick_limit
            )
            c_fixed = nearest_from_tick(ub_sel.t_fixed, c_fixed, S)
            c_lo = nearest_from_tick(ub_sel.t_min, c_lo, S)
            c_hi = nearest_from_tick(ub_sel.t_max, c_hi, S)
            assert c_fixed == c_lo == c_hi == c_det == ub_sel.v_sum_true

        # MeanRank.second rank and distinct count aggregation
        r_i = 0
        for u in range(H):
            du = digit(A, xi_out, u)
            for b in range(du):
                r_i += l2_hist[i][u][b]
        D_i = sum(l2_hist[i][H - 1][b] for b in range(A))
        l2_rank[i] = r_i
        l2_D[i] = D_i

    return MeanRankTrace(
        L=L,
        A=A,
        H=H,
        layer1_tok=l1_tok,
        layer1_copies=l1_copies,
        layer1_prefix_counts=l1_prefix_counts,
        layer1_descent=l1_descent,
        layer2_tok=l2_tok,
        layer2_rank=l2_rank,
        layer2_D=l2_D,
        layer2_parent_sizes=l2_parent_sizes,
        layer2_raw_weighted=l2_raw_weighted,
        layer2_hist=l2_hist,
    )


def verify_against_counter_and_ranks(
    x: list[int], trace: MeanRankTrace, label: str = ""
) -> tuple[int, int]:
    """Verify Layer 1 and Layer 2 outputs, descent, and histograms against Counter and sorted ranks."""
    N = len(x)
    A, H = trace.A, trace.H
    cnt = Counter(x)
    uniq = sorted(cnt)
    D = len(uniq)
    rank_map = {v: idx for idx, v in enumerate(uniq)}

    # Precompute ground-truth prefix populations and distinct radix histograms
    freq_maps: list[dict[int, int]] = []
    for k in range(H + 1):
        fm: dict[int, int] = {}
        for v, c in cnt.items():
            p = pref(A, v, k)
            fm[p] = fm.get(p, 0) + c
        freq_maps.append(fm)

    # Ground-truth distinct counts per (u, parent_prefix, digit)
    dist_hist_maps: list[dict[tuple[int, int], int]] = []
    mult_hist_maps: list[dict[tuple[int, int], int]] = []
    for u in range(H):
        dm: dict[tuple[int, int], int] = {}
        mm: dict[tuple[int, int], int] = {}
        for v, c in cnt.items():
            key_pb = (pref(A, v, u + 1), digit(A, v, u))
            dm[key_pb] = dm.get(key_pb, 0) + 1
            mm[key_pb] = mm.get(key_pb, 0) + c
        dist_hist_maps.append(dm)
        mult_hist_maps.append(mm)

    for i, xi in enumerate(x):
        assert trace.layer1_tok[i] == xi, f"{label}: L1 tok mismatch at {i}"
        assert trace.layer1_copies[i] == cnt[xi], f"{label}: L1 copies mismatch at {i}"
        assert trace.layer2_tok[i] == xi, f"{label}: L2 tok mismatch at {i}"
        assert trace.layer2_rank[i] == rank_map[xi], f"{label}: L2 rank mismatch at {i}"
        assert trace.layer2_D[i] == D, f"{label}: L2 D mismatch at {i}"

        # Verify descent path s = 0..H matches freq(A, x, i, H - s)
        for s in range(H + 1):
            k = H - s
            exp_freq = freq_maps[k][pref(A, xi, k)]
            assert trace.layer1_descent[i][s] == exp_freq, (
                f"{label}: descent mismatch at i={i}, s={s}"
            )

        # Verify Layer 1 prefix histogram & Layer 2 parent sizes + distinct weighted histogram
        for u in range(H):
            pu1 = pref(A, xi, u + 1)
            assert trace.layer2_parent_sizes[i][u] == freq_maps[u + 1][pu1]
            for b in range(A):
                exp_mult_ub = mult_hist_maps[u].get((pu1, b), 0)
                exp_dist_ub = dist_hist_maps[u].get((pu1, b), 0)
                assert trace.layer1_prefix_counts[i][u][b] == exp_mult_ub, (
                    f"{label}: L1 prefix hist mismatch at i={i}, u={u}, b={b}"
                )
                assert trace.layer2_hist[i][u][b] == exp_dist_ub, (
                    f"{label}: L2 distinct hist mismatch at i={i}, u={u}, b={b}"
                )

    return D, max(cnt.values())


def verify_independent_brute(x: list[int], trace: MeanRankTrace, label: str = "") -> None:
    """Completely independent O(N^2 * H * A) brute-force reference on tiny inputs (no Counter/dicts)."""
    N = len(x)
    A, H = trace.A, trace.H
    uniq_vals: list[int] = []
    for xi in x:
        if xi not in uniq_vals:
            uniq_vals.append(xi)
    D_brute = len(uniq_vals)

    for i in range(N):
        xi = x[i]
        copies_brute = sum(1 for j in range(N) if x[j] == xi)
        rank_brute = sum(1 for v in uniq_vals if v < xi)

        assert trace.layer1_tok[i] == xi, f"{label} brute L1 tok"
        assert trace.layer1_copies[i] == copies_brute, f"{label} brute L1 copies"
        assert trace.layer2_tok[i] == xi, f"{label} brute L2 tok"
        assert trace.layer2_rank[i] == rank_brute, f"{label} brute L2 rank"
        assert trace.layer2_D[i] == D_brute, f"{label} brute L2 D"

        for s in range(H + 1):
            k = H - s
            pk = xi // (A ** k)
            freq_brute = sum(1 for j in range(N) if (x[j] // (A ** k)) == pk)
            assert trace.layer1_descent[i][s] == freq_brute, f"{label} brute descent"

        for u in range(H):
            pu1 = xi // (A ** (u + 1))
            parent_brute = sum(1 for j in range(N) if (x[j] // (A ** (u + 1))) == pu1)
            assert trace.layer2_parent_sizes[i][u] == parent_brute, f"{label} brute parent"
            for b in range(A):
                mult_ub = sum(
                    1
                    for j in range(N)
                    if (x[j] // (A ** (u + 1))) == pu1 and ((x[j] // (A ** u)) % A) == b
                )
                dist_ub = sum(
                    1
                    for v in uniq_vals
                    if (v // (A ** (u + 1))) == pu1 and ((v // (A ** u)) % A) == b
                )
                assert trace.layer1_prefix_counts[i][u][b] == mult_ub, f"{label} brute L1 hist"
                assert trace.layer2_hist[i][u][b] == dist_ub, f"{label} brute L2 hist"


def assert_traces_equal(t1: MeanRankTrace, t2: MeanRankTrace, label: str = "") -> None:
    assert t1 == t2, f"Trace mismatch ({label})"


def build_adversarial_suite() -> list[tuple[str, list[int], int, int, int, int, str]]:
    """Build deterministic adversarial test suite.

    Each entry: (name, x, M, L, A, H, note).
    Covers: N=1, repeats, powers-of-two counts, non-power counts, near radix boundaries,
    M=N^3, M=N^4, nonpower M/N/A, tight L hypotheses (N+1=2^L and max(x)=2^L),
    and worst-case IntegerHistogram decode remainders.
    """
    rng = random.Random(20261213)
    cases: list[tuple[str, list[int], int, int, int, int, str]] = []

    def add(
        name: str,
        x: list[int],
        M: int,
        note: str,
        *,
        L: int | None = None,
        A: int | None = None,
        H: int | None = None,
    ) -> None:
        N = len(x)
        A_val = radix_A(N) if A is None else A
        H_val = min_H(A_val, M) if H is None else H
        L_val = compute_L(N, M, max(x) if x else 0) if L is None else L
        cases.append((name, x, M, L_val, A_val, H_val, note))

    # --- 1. N=1 edge cases (powers, nonpowers, radix boundaries) ---
    add("N1_M1_zero", [0], 1, "N=1 minimal M=1, L=2, A=2, H=1")
    add("N1_M2_top", [1], 2, "N=1, M=2, x=A-1")
    add("N1_M16_top", [15], 16, "N=1, M=2^4, x=A^H-1")
    add("N1_M17_nonpow", [16], 17, "N=1, nonpower M=17, x=16 crosses A^4=16")
    add("N1_M1000_nonpow", [999], 1000, "N=1, nonpower M=1000, A=2, H=10")

    # --- 2. Tight Lean hypothesis boundaries (N+1 = 2^L and max(x) = 2^L) ---
    add("tight_N3_L2_x4", [0, 3, 4], 5, "N+1=4=2^L and max(x)=4=2^L (A=3, H=2)", L=2, A=3, H=2)
    add(
        "tight_N7_L3_x8",
        [0, 1, 2, 3, 7, 8, 8],
        9,
        "N+1=8=2^L and max(x)=8=2^L (A=3, H=3)",
        L=3,
        A=3,
        H=3,
    )
    add(
        "tight_N15_L4_x16",
        [0, 0, 1, 4, 5, 5, 10, 14, 15, 15, 15, 16, 16, 16, 16],
        17,
        "N+1=16=2^L and max(x)=16=2^L with repeats",
        L=4,
        A=5,
        H=2,
    )
    add(
        "tight_N31_L5_x32",
        [0] * 4 + [5, 6, 7, 11, 12, 17, 18, 23, 24, 29, 30] + [31] * 8 + [32] * 8,
        33,
        "N+1=32=2^L and max(x)=32=2^L, mixed pow2 counts",
        L=5,
        A=6,
        H=2,
    )

    # --- 3. Repeats, all-equal, and powers-of-two vs non-power-of-two counts ---
    add("alleq_N4_pow2", [3] * 4, 4, "all-equal N=4 (c=4 pow2)")
    add("alleq_N7_nonpow", [5] * 7, 11, "all-equal N=7 (c=7 nonpow, N+1=8=2^3)")
    add("alleq_N16_pow2", [13] * 16, 17, "all-equal N=16 (c=16 pow2, nonpow M=17)")
    add("alleq_N31_nonpow", [29] * 31, 37, "all-equal N=31 (c=31 prime, N+1=32=2^5)")
    add(
        "pow2_counts_N63",
        [0] * 1 + [1] * 2 + [8] * 4 + [9] * 8 + [63] * 16 + [64] * 32,
        65,
        "counts=[1,2,4,8,16,32] all pow2, N+1=64=2^6, radix boundaries A=8",
        A=8,
        H=3,
    )
    add(
        "pow2_counts_N64_tree",
        [0] * 1 + [1] * 1 + [2] * 2 + [3] * 4 + [4] * 8 + [7] * 16 + [15] * 32,
        16,
        "N=64=2^6, all multiplicities & prefix counts powers of two (A=2, H=4)",
        A=2,
        H=4,
    )
    add(
        "mixed_counts_N48",
        [0] * 1
        + [1] * 2
        + [6] * 3
        + [7] * 4
        + [8] * 5
        + [48] * 7
        + [49] * 8
        + [50] * 9
        + [99] * 9,
        100,
        "counts=[1,2,3,4,5,7,8,9,9], nonpow M=100, A=7 boundaries",
    )
    # High IntegerHistogram remainder stress: (N+1) prime or large remainders mod mult
    x_rem30 = []
    for k in range(10):
        x_rem30.extend([k * 7] * 3)  # N=30, N+1=31 prime, 31 % 3 = 1 -> rem=10
    add("hist_rem_prime31_N30", x_rem30, 71, "N=30 (N+1=31 prime), 10x mult=3, nonpow M=71")
    x_rem31 = [0] * 17 + [1] * 9 + [2] * 5  # all < A=6 -> same u=1 bucket, rem=15+5+2=22/32
    add("hist_rem_high_N31", x_rem31, 29, "N=31 (N+1=32), same bucket mults=[17,9,5], rem=22/32")
    x_rem23 = [0] * 5 + [1] * 5 + [2] * 5 + [3] * 5 + [4] * 3  # N+1=24: 4*(24%5)=16
    add("hist_rem_high_N23", x_rem23, 13, "N=23 (N+1=24), mults=[5,5,5,5,3], rem=16/23")
    x_rem15 = [0] * 3 + [1] * 3 + [2] * 3 + [3] * 3 + [4] * 3  # N+1=16: 5*(16%3)=5
    add("hist_rem_N15_all3", x_rem15, 19, "N=15 (N+1=16), 5x mult=3, nonpow M=19")

    # --- 4. Near radix boundaries (carries across every digit, repeated boundary values) ---
    # A=5, H=4 (A^H = 625): values around 0, 5, 25, 125, 624
    b5 = [
        0, 0, 1, 4, 5, 5, 6, 24, 25, 25, 26, 124, 125, 125, 126,
        249, 250, 499, 500, 623, 624, 624,
    ]
    add("radix_bound_A5_H4", b5, 625, "carries at 5^k +- 1 for k=1..4 with repeats", A=5, H=4)
    # A=3 (nonpower), H=6 (3^6 = 729), nonpower M=700
    b3 = [
        0, 1, 2, 3, 4, 8, 9, 10, 26, 27, 28, 80, 81, 82,
        242, 243, 244, 485, 486, 698, 699, 699, 27, 81,
    ]
    add("radix_bound_A3_nonpowM700", b3, 700, "A=3 carries at 3^k+-1, nonpow M=700", A=3, H=6)
    # A=7 (prime), H=3 (343), nonpower M=300, N=25
    b7 = [0, 6, 7, 8, 48, 49, 50, 97, 98, 99, 293, 294, 295, 298, 299] + [49] * 5 + [299] * 5
    add("radix_bound_A7_nonpowM300", b7, 300, "A=7 prime carries + repeats, nonpow M=300", A=7, H=3)
    # A=10 (decimal), H=5 (100000), nonpower M=99991 (prime)
    b10 = [
        0, 1, 9, 10, 11, 99, 100, 101, 999, 1000, 1001,
        9999, 10000, 10001, 89999, 90000, 99989, 99990,
        999, 999, 10000, 10000, 10000, 99990,
    ]
    add("radix_bound_A10_primeM", b10, 99991, "A=10 carries at 10^k+-1, prime M=99991", A=10, H=5)

    # --- 5. M = N^3 and M = N^4 regimes (both SparseAlgorithm H=6/8 and minimal H) ---
    for N_val in (2, 3, 4, 5, 7, 8, 15, 16, 31, 32, 63, 64, 96, 128):
        A_val = radix_A(N_val)
        for exp_e, H_std in ((3, 6), (4, 8)):
            M_val = N_val ** exp_e
            # Construct adversarial sequence mixing repeats (pow2 & nonpow), radix boundaries, and M-1
            vals: list[int] = [0, M_val - 1]
            # Inject repeat blocks first so all N >= 4 cases exercise repeats
            if N_val >= 4:
                vals.append(M_val - 1)  # 2 copies of M-1 (pow2)
            if N_val >= 7:
                vals.extend([0, 0])  # 3 copies of 0 (nonpow)
            if N_val >= 15:
                vals.extend([M_val - 1, M_val - 1])  # 4 copies of M-1 (pow2)
            if N_val >= 31:
                vals.extend([M_val // 2] * 8)  # 8 copies (pow2)
            if N_val >= 63:
                vals.extend([M_val // 4] * 7)  # 7 copies (nonpow)
            # Fill with radix boundaries A^k - 1, A^k, A^k + 1 within [0, M_val)
            p = A_val
            while p < M_val and len(vals) < N_val:
                for cand in (p - 1, p, p + 1):
                    if 0 <= cand < M_val and len(vals) < N_val:
                        vals.append(cand)
                p *= A_val
            while len(vals) < N_val:
                vals.append(rng.randrange(M_val))
            vals = vals[:N_val]
            rng.shuffle(vals)
            add(
                f"poly_N{N_val}_M_N{exp_e}",
                vals,
                M_val,
                f"M=N^{exp_e}={M_val}, A={A_val}, H={H_std}, radix bounds+repeats",
                A=A_val,
                H=H_std,
            )

    # --- 6. Nonpower M, N, A regimes (medium to large) ---
    for name, N_val, M_val, A_opt in (
        ("nonpow_N9_M1000", 9, 1000, None),
        ("nonpow_N13_M10007", 13, 10007, None),
        ("nonpow_N25_M65537", 25, 65537, None),
        ("nonpow_N37_M100003", 37, 100003, None),
        ("nonpow_N50_M1000003", 50, 1000003, None),
        ("nonpow_N65_M5000000", 65, 5000000, None),
        ("nonpow_N100_M123456789", 100, 123456789, None),
    ):
        A_val = radix_A(N_val) if A_opt is None else A_opt
        H_val = min_H(A_val, M_val)
        vals = [0, 1, M_val - 2, M_val - 1, M_val - 1, 0, 0]
        if N_val >= 13:
            vals.extend([M_val // 3] * 4)
        if N_val >= 25:
            vals.extend([(2 * M_val) // 3] * 3)
        p = A_val
        while p < M_val and len(vals) < N_val:
            for cand in (p - 1, p):
                if 0 <= cand < M_val and len(vals) < N_val:
                    vals.append(cand)
            p *= A_val
        while len(vals) < N_val:
            vals.append(rng.randrange(M_val))
        vals = vals[:N_val]
        rng.shuffle(vals)
        add(
            name,
            vals,
            M_val,
            f"nonpower N={N_val}, M={M_val}, A={A_val}, H={H_val}",
            A=A_val,
            H=H_val,
        )

    return cases


def main() -> None:
    t_start = time.perf_counter()
    stats = MeanTelemetry()

    # =========================================================================
    # 1. Exhaustive tiny sweeps + independent brute reference + all-tick check
    # =========================================================================
    t0 = time.perf_counter()
    ex_cases = 0
    ex_entries = 0
    ex_alltick_cases = 0

    # (a) N=1 across M = 1..9 (including nonpowers and A=2,3)
    for M in (1, 2, 3, 4, 5, 7, 8, 9):
        for x0 in range(M):
            x = [x0]
            A = radix_A(1)  # 2
            H = min_H(A, M)
            L = compute_L(1, M)
            # 4 * N * R <= 64 for L <= 4 -> enumerate every single tick in [T_min, T_max]
            tr = run_mean_rank_two_layers(x, L, A, H, stats=stats, explicit_tick_limit=256)
            verify_against_counter_and_ranks(x, tr, f"ex_N1_M{M}")
            verify_independent_brute(x, tr, f"ex_N1_M{M}")
            ex_cases += 1
            ex_entries += 1
            if 4 * 1 * (1 << L) <= 256:
                ex_alltick_cases += 1

    # (b) Ordered M^N grids for N=2..5
    tiny_grids = [
        (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
        (3, 1), (3, 2), (3, 3), (3, 4), (3, 5),
        (4, 1), (4, 2), (4, 3), (4, 4),
        (5, 2), (5, 3),
    ]
    for N, M in tiny_grids:
        A = radix_A(N)
        H = min_H(A, M)
        L = compute_L(N, M)
        # Enumerate every single tick in [T_min, T_max] when 4*N*R <= 128
        tick_lim = 128 if 4 * N * (1 << L) <= 128 else 0
        for tup in itertools.product(range(M), repeat=N):
            x = list(tup)
            tr = run_mean_rank_two_layers(x, L, A, H, stats=stats, explicit_tick_limit=tick_lim)
            verify_against_counter_and_ranks(x, tr, f"ex_N{N}_M{M}")
            verify_independent_brute(x, tr, f"ex_N{N}_M{M}")
            ex_cases += 1
            ex_entries += N
            if tick_lim > 0:
                ex_alltick_cases += 1

    # (c) Extra alternate-radix tiny sweep (A=2 binary & A=3 ternary on N=3,4)
    alt_radix_cases = 0
    for N, M, A in ((3, 6, 2), (3, 9, 3), (4, 8, 2), (4, 9, 3)):
        H = min_H(A, M)
        L = compute_L(N, M)
        rng_alt = random.Random(1000 + N * 100 + M * 10 + A)
        # Boundary tuples + deterministic random samples
        samples = [
            [0] * N,
            [M - 1] * N,
            [min(M - 1, i * (M // max(1, N - 1))) for i in range(N)],
            [A - 1, A % M, (A - 1), 0][:N],
        ]
        for _ in range(16):
            samples.append([rng_alt.randrange(M) for _ in range(N)])
        for x in samples:
            tr = run_mean_rank_two_layers(x, L, A, H, stats=stats, explicit_tick_limit=128)
            verify_against_counter_and_ranks(x, tr, f"alt_N{N}_M{M}_A{A}")
            verify_independent_brute(x, tr, f"alt_N{N}_M{M}_A{A}")
            alt_radix_cases += 1
            ex_cases += 1
            ex_entries += N
            if 4 * N * (1 << L) <= 128:
                ex_alltick_cases += 1
    t_ex = time.perf_counter() - t0

    # =========================================================================
    # 2. Direct O(N^2) matrix + real-softmax rational enclosure vs indexed check
    # =========================================================================
    t0 = time.perf_counter()
    adv_suite = build_adversarial_suite()
    matrix_cases = 0
    matrix_entries = 0
    for name, x, M, L, A, H, _note in adv_suite:
        if len(x) <= 25:
            tr_idx = run_mean_rank_two_layers(x, L, A, H, stats=None, use_direct_matrix=False)
            tr_mat = run_mean_rank_two_layers(x, L, A, H, stats=None, use_direct_matrix=True)
            assert_traces_equal(tr_idx, tr_mat, f"matrix_vs_indexed:{name}")
            if len(x) <= 16:
                verify_independent_brute(x, tr_mat, f"matrix_brute:{name}")
            matrix_cases += 1
            matrix_entries += len(x)
    t_mat = time.perf_counter() - t0

    # =========================================================================
    # 3. Permutation equivariance (position-free audit)
    # =========================================================================
    t0 = time.perf_counter()
    rng_perm = random.Random(77777)
    perm_trials = 0
    perm_subset = [c for c in adv_suite if 2 <= len(c[1]) <= 32][:12]
    for name, x, M, L, A, H, _note in perm_subset:
        base = run_mean_rank_two_layers(x, L, A, H, stats=None)
        N = len(x)
        for trial in range(3):
            perm = list(range(N))
            rng_perm.shuffle(perm)
            xp = [x[p] for p in perm]
            tp = run_mean_rank_two_layers(xp, L, A, H, stats=None)
            for i in range(N):
                orig = perm[i]
                assert tp.layer1_tok[i] == base.layer1_tok[orig]
                assert tp.layer1_copies[i] == base.layer1_copies[orig]
                assert tp.layer2_tok[i] == base.layer2_tok[orig]
                assert tp.layer2_rank[i] == base.layer2_rank[orig]
                assert tp.layer2_D[i] == base.layer2_D[orig]
                assert tp.layer1_descent[i] == base.layer1_descent[orig]
                assert tp.layer1_prefix_counts[i] == base.layer1_prefix_counts[orig]
                assert tp.layer2_parent_sizes[i] == base.layer2_parent_sizes[orig]
                assert tp.layer2_hist[i] == base.layer2_hist[orig]
            perm_trials += 1
    t_perm = time.perf_counter() - t0

    # =========================================================================
    # 4. Full adversarial suite (indexed + Counter + sorted ranks + hist audit)
    # =========================================================================
    t0 = time.perf_counter()
    adv_lines: list[str] = []
    adv_entries = 0
    adv_brute_checked = 0
    for name, x, M, L, A, H, note in adv_suite:
        tr = run_mean_rank_two_layers(x, L, A, H, stats=stats)
        D, max_mult = verify_against_counter_and_ranks(x, tr, name)
        tag = "counter+ranks"
        if len(x) <= 16:
            verify_independent_brute(x, tr, name)
            tag += "+brute"
            adv_brute_checked += 1
        adv_entries += len(x)
        adv_lines.append(
            f"- {name}: N={len(x)}, M={M}, L={L}, A={A}, H={H}, D={D}, max_mult={max_mult} "
            f"[{tag}] | {note}"
        )
    t_adv = time.perf_counter() - t0
    t_total = time.perf_counter() - t_start

    # =========================================================================
    # Concise summary report
    # =========================================================================
    print("Two-layer position-free MeanRank exact check (work/check_means.py)")
    print("==================================================================")
    print("Status: PASS")
    print(
        f"Elapsed: {t_total:.2f}s "
        f"(exhaustive={t_ex:.2f}s, matrix_equiv={t_mat:.2f}s, perm={t_perm:.2f}s, adversarial={t_adv:.2f}s)"
    )
    print(
        f"Coverage: cases={stats.cases} (exhaustive={ex_cases} incl. alt_radix={alt_radix_cases}, "
        f"adversarial={len(adv_suite)}), entries={stats.entries}, "
        f"heads={stats.heads}, queries={stats.queries}, channels={stats.channels}, "
        f"hist_cells={stats.hist_cells_checked}"
    )
    print(
        f"Grid & tick weights: L in [{stats.min_L}, {stats.max_L}] (S <= 2^{192 * stats.max_L}), "
        f"c in [{stats.min_c}, {stats.max_c}], "
        f"pow2_c={stats.pow2_c_queries} (exact S%c==0: {stats.pow2_exact_weights}), "
        f"nonpow2_c={stats.nonpow2_c_queries} (S%c>0: {stats.nonpow2_rem_weights})"
    )
    f_num, f_den = stats.max_fixed_mean_ratio
    b_num, b_den = stats.max_boundary_mean_ratio
    fs_num, fs_den = stats.max_fixed_scaled_err
    bs_num, bs_den = stats.max_boundary_scaled_err
    hr_num, hr_den = stats.max_hist_rem_ratio
    print(
        "Error margins (exact int/Fraction): "
        f"fixed |y-mu|/(1/4R) <= {format_ratio_sci(f_num, f_den)} ({format_bit_slack(f_num, f_den)} below 1), "
        f"boundary [T_min,T_max] |y-mu|/(1/4R) <= {format_ratio_sci(b_num, b_den)} ({format_bit_slack(b_num, b_den)} below 1)"
    )
    print(
        "Scaled rounding margins (< 1/4 vs 1/2 threshold): "
        f"fixed max |c*y-V| = {format_ratio_sci(fs_num, fs_den)}, "
        f"boundary max |c*y-V| = {format_ratio_sci(bs_num, bs_den)}; "
        f"IntegerHistogram max rem/(N+1) = {hr_num}/{hr_den} (min slack N-rem = {stats.max_hist_rem_gap})"
    )
    print(
        f"Deterministic tick recovery: all endpoints [T_min, T_max] matched fixed-grid across {stats.channels} channels; "
        f"explicit all-tick enumeration checked {stats.explicit_ticks_checked} ticks across {ex_alltick_cases} tiny cases"
    )
    print(
        f"Direct O(N^2) matrix + real-softmax rational enclosure vs indexed: "
        f"{matrix_cases} cases ({matrix_entries} entries) exact match"
    )
    print(
        f"Permutation equivariance (position-free audit): "
        f"{perm_trials} shuffled trials across {len(perm_subset)} cases exact match"
    )
    print("")
    print(
        f"Exhaustive tiny sweeps (independent brute + Counter + sorted ranks): "
        f"{ex_cases} cases, {ex_entries} entries (N=1 M<=9; N=2 M<=6; N=3 M<=5; N=4 M<=4; N=5 M<=3; alt radix A=2,3)"
    )
    print("")
    print(
        f"Adversarial suite ({len(adv_suite)} cases, {adv_brute_checked} also brute-checked, {adv_entries} entries):"
    )
    for line in adv_lines:
        print(line)


if __name__ == "__main__":
    main()
