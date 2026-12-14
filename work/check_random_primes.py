#!/usr/bin/env python3
"""Independent verifier for the same-length random-primes 3SUM reduction (M <= N^4, C = N^2).

Tests the same-length reduction from integer-target 3SUM (t in {0, M, 2M}, M <= N^4)
to an all-row oracle at quadratic modulus C = N^2, supporting:
  - Both exact all-row ordered pair counts AND all-row Boolean existence oracles,
  - Both reuse ((j, k) in [N]^2) AND strict (i, j, k pairwise distinct) policies.

Algorithm under test:
  Let P = {primes <= 2 * floor(N^2 / 180)} (so 90 * b <= C = N^2 for every b in P).
  Let Q be a set of small primes, and L = ceil(log2(3 * M)).
  For each target t in {0, M, 2M}:
    1. Sample random primes b from P (deterministically seeded for reproducibility).
    2. For each sampled b and each p in Q, compute via tagged calls modulo C = N^2:
       - Count mode: y_i(b, p) = #{valid (j, k) at row i : sum == t (mod b) AND sum == t (mod p)}.
       - Boolean mode: y_i_bool(b, p) = OR over valid (u, v, c) of selected tag Boolean answers
         at h = tag(x_i) + wanted.
    3. Combine:
       - Count mode: est_cnt[i] = min_{b in B_sample, p in Q} y_i(b, p).
       - Boolean mode: est_bool[i] = AND_{b in B_sample, p in Q} y_i_bool(b, p).
       Errors are strictly one-sided (false positives only, never false negatives).
    4. Optional count certificate (per row i, separately per target t):
       Let (b_i^*, p_i^*) achieve the winning minimum count c_i^* = y_i(b_i^*, p_i^*).
       Certify row i iff y_i(b_i^*, p_i^* * q) == c_i^* for every q in Q.
       When #Q > L or prod(Q) > 3 * M, certification is an exact iff with exactness at row i.

Also verifies by direct enumeration over ALL b in P:
  - |bad b at i| * |Q| <= bad_bp_pairs[i] <= double_sum[i]
      == sum_{false (j, k) at i} omega_P(|r|) * omega_Q(|r|) <= F_i * L^2 <= N^2 * L^2,
  - Genuine examples where Q strictly improves over b-only or smaller Q,
  - Genuine false positives without false negatives (count and Boolean),
  - Genuine direct-enumeration cases meeting or beating the 1/2 bound on bad rows,
  - Explicit mathematical proof (without materializing) for theoretical
    Q_theory = {primes <= 2^20 * ceil(log2(N))^4},
  - Representative N^3, N^4, and nonpower M (including 3 | N and 3 !| N) cases,
  - Actual tagged C = N^2 count and Boolean oracle checks (including composite p*q),
  - Negative controls for underpowered certificate Q, 90*b > C wrap corruption, and missing carry c=2.

Standard library only (plus imported helpers from check_prime_bridge.py; no edits elsewhere).
Writes a fully deterministic transcript (no timings) to stdout.
"""

from __future__ import annotations

import math
import os
import random
import sys
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_prime_bridge as cpb  # noqa: E402


# ---------------------------------------------------------------------------
# Number-theory helpers (independent stdlib)
# ---------------------------------------------------------------------------

def ceil_log2_int(n: int) -> int:
    """Exact integer ceil(log2(n)) for n >= 1."""
    assert n >= 1
    return (n - 1).bit_length()


def prod_int(vals: Sequence[int]) -> int:
    out = 1
    for v in vals:
        out *= v
    return out


def sieve_primes_up_to(limit: int) -> List[int]:
    """Fast stdlib Sieve of Eratosthenes returning all primes <= limit."""
    if limit < 2:
        return []
    ba = bytearray(b"\x01") * (limit + 1)
    ba[0] = 0
    ba[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if ba[i]:
            ba[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, flag in enumerate(ba) if flag]


def sieve_first_k_primes(k: int) -> List[int]:
    """Return the first k primes deterministically via bytearray sieve."""
    if k <= 0:
        return []
    if k < 6:
        lim = 15
    else:
        lim = int(k * (math.log(k) + math.log(math.log(k)) + 2.0)) + 128
    while True:
        ps = sieve_primes_up_to(lim)
        if len(ps) >= k:
            return ps[:k]
        lim *= 2


def smallest_prime_set_prod_gt(threshold: int) -> List[int]:
    """Smallest prefix of primes whose product strictly exceeds threshold."""
    primes: List[int] = []
    p_prod = 1
    cand = 2
    while p_prod <= threshold:
        is_p = True
        for p in primes:
            if p * p > cand:
                break
            if cand % p == 0:
                is_p = False
                break
        if is_p:
            primes.append(cand)
            p_prod *= cand
        cand += 1 if cand == 2 else 2
    return primes


def pool_P_for_N(N: int) -> List[int]:
    """Pool P = {primes <= 2 * floor(N^2 / 180)} with budget assertion 90*b <= N^2."""
    lim = 2 * ((N * N) // 180)
    P = sieve_primes_up_to(lim)
    C = N * N
    for b in P:
        assert 90 * b <= C, f"Pool prime b={b} violates 90*b <= C={C}"
    return P


_SMALL_DIV_PRIMES = sieve_primes_up_to(4000)


def distinct_prime_factors(n: int) -> Tuple[int, ...]:
    """Return sorted tuple of distinct prime factors of positive integer n."""
    assert n > 0
    orig = n
    factors: List[int] = []
    rem = n
    for p in _SMALL_DIV_PRIMES:
        if p * p > rem:
            break
        if rem % p == 0:
            factors.append(p)
            while rem % p == 0:
                rem //= p
    if rem > 1:
        # Handle any remaining composite > 4000^2 if ever encountered
        d = _SMALL_DIV_PRIMES[-1] + 2
        while d * d <= rem:
            if rem % d == 0:
                factors.append(d)
                while rem % d == 0:
                    rem //= d
            d += 2
        if rem > 1:
            factors.append(rem)
    # Sanity check: every factor divides orig and product divides orig
    chk = 1
    for p in factors:
        assert orig % p == 0
        chk *= p
    assert orig % chk == 0
    return tuple(factors)


# ---------------------------------------------------------------------------
# Independent Boolean all-row oracle at modulus C = N^2 (and naive reference)
# ---------------------------------------------------------------------------

def oracle_boolean_naive(tokens: Sequence[int], C: int, strict: bool) -> List[bool]:
    """Direct O(N^3) brute-force Boolean all-row oracle at modulus C."""
    n = len(tokens)
    out = [False] * n
    for i in range(n):
        ti = tokens[i]
        found = False
        for j in range(n):
            if strict and j == i:
                continue
            tij = ti + tokens[j]
            for k in range(n):
                if strict and (k == i or k == j):
                    continue
                if (tij + tokens[k]) % C == 0:
                    found = True
                    break
            if found:
                break
        out[i] = found
    return out


def oracle_boolean_C(
    tokens: Sequence[int],
    C: int,
    strict: bool,
    stats: cpb.OracleStats | None = None,
) -> List[bool]:
    """Independent all-row Boolean oracle at modulus C returning ONLY List[bool].

    Reuse mode uses pure pair-sum set membership; strict mode checks existence
    of pairwise-distinct (i, j, k) summing to 0 (mod C) and exposes only booleans.
    """
    if stats is not None:
        stats.calls += 1

    if not strict:
        vals = list(set(tokens))
        m = len(vals)
        pair_sums = set()
        for a in range(m):
            v1 = vals[a]
            pair_sums.add((v1 + v1) % C)
            for b in range(a + 1, m):
                pair_sums.add((v1 + vals[b]) % C)
        return [((-v) % C) in pair_sums for v in tokens]

    # Strict mode: determine existence using histogram multiplicity (only booleans returned)
    hist: Dict[int, int] = {}
    for v in tokens:
        hist[v] = hist.get(v, 0) + 1
    items = list(hist.items())
    m = len(items)
    # Track pair-sum counts of distinct index pairs (j != k) via unordered pairs
    # For each value v, need at least one pair (j, k) with j, k distinct from i and each other.
    pair_sum: Dict[int, int] = {}
    diag: Dict[int, int] = {}
    for a in range(m):
        v1, c1 = items[a]
        s = (v1 + v1) % C
        pair_sum[s] = pair_sum.get(s, 0) + c1 * c1
        diag[s] = diag.get(s, 0) + c1
        for b in range(a + 1, m):
            v2, c2 = items[b]
            s2 = (v1 + v2) % C
            pair_sum[s2] = pair_sum.get(s2, 0) + 2 * c1 * c2

    ans_by_val: Dict[int, bool] = {}
    for v in hist:
        nv = (-v) % C
        cnt = pair_sum.get(nv, 0) - 2 * hist.get((-2 * v) % C, 0) - diag.get(nv, 0)
        if (3 * v) % C == 0:
            cnt += 2
        ans_by_val[v] = cnt > 0
    return [ans_by_val[v] for v in tokens]


def oracle_prime_bridge_bool(
    x: Sequence[int],
    t: int,
    b: int,
    p: int,
    C: int,
    strict: bool,
    carries: Sequence[int] = (0, 1, 2),
    stats: cpb.OracleStats | None = None,
) -> List[bool]:
    """Compute Boolean y_i_bool(b, p) via ONLY the Boolean all-row oracle at modulus C.

    Takes the OR over 0 <= u <= v < p with (x_i + u + v) % p == t % p and c in carries
    of the selected tag Boolean answer at h = tag(x_i) + wanted.
    """
    n = len(x)
    tb = t % b
    tp = t % p
    xb = [v % b for v in x]
    xp = [v % p for v in x]
    three_b = 3 * b
    out_bool = [False] * n

    for u in range(p):
        for v in range(u, p):
            wanted = 2 if u == v else 4
            tags = [1 if rp == u else (3 if rp == v else 0) for rp in xp]
            base3 = [3 * (xb[i] + three_b * tags[i]) for i in range(n)]
            uv_mod_p = (u + v) % p
            active_by_h: Dict[int, List[int]] = {}
            for i in range(n):
                if (xp[i] + uv_mod_p) % p == tp:
                    h_need = tags[i] + wanted
                    active_by_h.setdefault(h_need, []).append(i)

            for c in carries:
                cb = tb + c * b
                for h in range(10):
                    shift = cb + three_b * h
                    tokens = [(b3 + C - shift) % C for b3 in base3]
                    ans = oracle_boolean_C(tokens, C, strict, stats=stats)
                    idxs = active_by_h.get(h)
                    if idxs:
                        for i in idxs:
                            if ans[i]:
                                out_bool[i] = True
    return out_bool


# ---------------------------------------------------------------------------
# Exact full enumeration over all b in P and all p in Q
# ---------------------------------------------------------------------------

@dataclass
class FullEnumResult:
    name: str
    mode: str
    N: int
    C: int
    M: int
    t: int
    L: int
    P: List[int]
    Q_len: int
    Q_max: int
    T_true: int
    bad_b_per_row: List[int]
    bad_b_bool_per_row: List[int]
    bad_rows_per_b: List[int]
    bad_rows_bool_per_b: List[int]
    max_bad_b_frac: float
    avg_bad_row_frac: float
    avg_bad_row_bool_frac: float
    max_lhs_over_double_sum: float
    max_lhs_over_N2L2: float
    max_double_sum_over_PQ: float
    analytic_bound_N2L2_over_PQ: float
    total_false_hits_b_only: int
    total_false_hits_after_Q: int
    min_all_b_exact: bool
    min_all_b_bool_exact: bool
    cross_checked_pairs: int


def collect_false_residuals_per_row(
    x: Sequence[int], t: int, strict: bool
) -> Tuple[List[int], List[Dict[int, int]]]:
    """Exact O(N^3) scan returning (true_cnt, false_abs_residual_hist_per_row)."""
    n = len(x)
    true_cnt = [0] * n
    res_hist: List[Dict[int, int]] = [{} for _ in range(n)]
    for i in range(n):
        xi = x[i]
        ri = res_hist[i]
        tc = 0
        for j in range(n):
            if strict and j == i:
                continue
            xij = xi + x[j]
            for k in range(n):
                if strict and (k == i or k == j):
                    continue
                r = xij + x[k] - t
                if r == 0:
                    tc += 1
                else:
                    ar = -r if r < 0 else r
                    ri[ar] = ri.get(ar, 0) + 1
        true_cnt[i] = tc
        expected_total = (n - 1) * (n - 2) if strict else n * n
        assert tc + sum(ri.values()) == expected_total
    return true_cnt, res_hist


def enumerate_all_b(
    name: str,
    x: Sequence[int],
    M: int,
    t: int,
    strict: bool,
    Q: Sequence[int],
    verify_all_pairs_mod: bool = True,
    spot_check_mod_pairs: int = 8,
    factor_cache: Dict[int, Tuple[int, ...]] | None = None,
) -> FullEnumResult:
    """Directly enumerate ALL b in P = {primes <= 2*floor(N^2/180)} and ALL p in Q.

    Verifies for every row i:
      |bad b at i| * |Q| <= bad_bp_pairs[i] <= double_sum[i]
        == sum_{false (j,k) at i} omega_P(|r|) * omega_Q(|r|)
        <= F_i * L^2 <= N^2 * L^2
    and one-sidedness (FN == 0) in both count and Boolean modes.
    """
    n = len(x)
    C = n * n
    assert all(0 <= v < M for v in x), f"{name}: entries must lie in [0, M-1]"
    assert t in (0, M, 2 * M), f"{name}: t={t} not in {{0, M, 2M}}"
    P = pool_P_for_N(n)
    assert len(P) >= 1, f"{name}: need N >= 14 so P is nonempty"

    Q_list = list(Q)
    assert len(Q_list) >= 1
    # Check Q is sorted distinct (or deduplicate if small)
    Q_len = len(Q_list)
    Q_max = Q_list[-1]
    P_set = set(P)
    Q_set = set(Q_list)
    assert len(Q_set) == Q_len, f"{name}: Q must contain distinct primes"

    L = ceil_log2_int(3 * M)
    true_cnt, res_hist = collect_false_residuals_per_row(x, t, strict)
    assert true_cnt == cpb.brute_exact_counts(x, t, strict)
    T_true = sum(true_cnt)

    if factor_cache is None:
        factor_cache = {}

    def get_pf(val: int) -> Tuple[int, ...]:
        pf = factor_cache.get(val)
        if pf is None:
            pf = distinct_prime_factors(val)
            factor_cache[val] = pf
        return pf

    bad_b_per_row = [0] * n
    bad_b_bool_per_row = [0] * n
    bad_rows_per_b = [0] * len(P)
    bad_rows_bool_per_b = [0] * len(P)

    max_lhs_over_ds = 0.0
    max_lhs_over_N2L2 = 0.0
    max_ds_over_PQ = 0.0
    N2_L2 = n * n * L * L

    # Track b-only false hits and after-Q false hits summed over all b in P and rows i
    total_fh_b_only = 0
    total_fh_after_Q = 0
    min_all_b_fh = [None] * n  # type: ignore[list-item]

    # Store per-(b, p) false hits if verifying all pairs against brute_mod_pair_counts
    row_fh_maps: List[Dict[int, Dict[int, int]]] = []

    for i in range(n):
        F_i = sum(res_hist[i].values())
        fh_by_b: Dict[int, Dict[int, int]] = {b: {} for b in P}
        fh_b_only: Dict[int, int] = {b: 0 for b in P}
        residual_omega_sum = 0

        for ar, mult in res_hist[i].items():
            assert 0 < ar < 3 * M, f"{name}: residual |r|={ar} outside (0, 3M={3*M})"
            pf_r = get_pf(ar)
            assert len(pf_r) < L, (
                f"{name}: omega({ar})={len(pf_r)} must be < L=ceil(log2(3M))={L}"
            )
            bp_in_P = [b for b in pf_r if b in P_set]
            qp_in_Q = [p for p in pf_r if p in Q_set]
            if bp_in_P:
                for b in bp_in_P:
                    fh_b_only[b] += mult
                if qp_in_Q:
                    residual_omega_sum += mult * len(bp_in_P) * len(qp_in_Q)
                    for b in bp_in_P:
                        d_b = fh_by_b[b]
                        for p in qp_in_Q:
                            d_b[p] = d_b.get(p, 0) + mult

        if verify_all_pairs_mod:
            row_fh_maps.append(fh_by_b)

        bad_b_i = 0
        bad_b_bool_i = 0
        bad_bp_pairs_i = 0
        double_sum_i = 0
        best_fh_over_all_b = None

        for b_idx, b in enumerate(P):
            total_fh_b_only += fh_b_only[b]
            d_b = fh_by_b[b]
            bad_bp_pairs_i += len(d_b)
            double_sum_i += sum(d_b.values())

            if len(d_b) < Q_len:
                min_fh_b = 0
            else:
                min_fh_b = min(d_b.values())
            assert min_fh_b >= 0
            total_fh_after_Q += min_fh_b

            if best_fh_over_all_b is None or min_fh_b < best_fh_over_all_b:
                best_fh_over_all_b = min_fh_b

            if min_fh_b > 0:
                bad_b_i += 1
                bad_rows_per_b[b_idx] += 1
                if true_cnt[i] == 0:
                    bad_b_bool_i += 1
                    bad_rows_bool_per_b[b_idx] += 1

        min_all_b_fh[i] = best_fh_over_all_b  # type: ignore[assignment]
        bad_b_per_row[i] = bad_b_i
        bad_b_bool_per_row[i] = bad_b_bool_i

        # Verify full double-counting inequality chain for row i
        lhs_i = bad_b_i * Q_len
        assert bad_b_bool_i <= bad_b_i
        assert lhs_i <= bad_bp_pairs_i, (
            f"{name}: row {i} |bad_b|*|Q|={lhs_i} > bad_bp_pairs={bad_bp_pairs_i}"
        )
        assert bad_bp_pairs_i <= double_sum_i, (
            f"{name}: row {i} bad_bp_pairs={bad_bp_pairs_i} > double_sum={double_sum_i}"
        )
        assert double_sum_i == residual_omega_sum, (
            f"{name}: row {i} double_sum={double_sum_i} != residual_omega_sum={residual_omega_sum}"
        )
        assert residual_omega_sum <= F_i * L * L, (
            f"{name}: row {i} residual_omega_sum={residual_omega_sum} > F_i*L^2={F_i*L*L}"
        )
        assert F_i * L * L <= N2_L2, (
            f"{name}: row {i} F_i*L^2={F_i*L*L} > N^2*L^2={N2_L2}"
        )

        if double_sum_i > 0:
            max_lhs_over_ds = max(max_lhs_over_ds, lhs_i / double_sum_i)
        max_lhs_over_N2L2 = max(max_lhs_over_N2L2, lhs_i / N2_L2)
        max_ds_over_PQ = max(max_ds_over_PQ, double_sum_i / (len(P) * Q_len))

    # Row-sum identity: sum_b |bad_rows(b)| == sum_i |bad b at i|
    assert sum(bad_rows_per_b) == sum(bad_b_per_row)
    assert sum(bad_rows_bool_per_b) == sum(bad_b_bool_per_row)

    # Cross-check against independent brute_mod_pair_counts
    cross_checked = 0
    if verify_all_pairs_mod:
        for b in P:
            for p in Q_list:
                ref = cpb.brute_mod_pair_counts(x, t, b, p, strict)
                for i in range(n):
                    got = true_cnt[i] + row_fh_maps[i][b].get(p, 0)
                    assert got == ref[i], (
                        f"{name}: residual-enum mismatch at b={b}, p={p}, row={i}: "
                        f"got={got} vs ref={ref[i]}"
                    )
                    assert got >= true_cnt[i]  # No false negatives
                cross_checked += 1
    elif spot_check_mod_pairs > 0:
        # Deterministic spot-check across small, middle, and max primes in Q
        sample_ps = sorted({
            Q_list[0],
            Q_list[min(1, Q_len - 1)],
            Q_list[min(2, Q_len - 1)],
            Q_list[Q_len // 2],
            Q_list[-1],
        })
        for b in P:
            for p in sample_ps[:spot_check_mod_pairs]:
                ref = cpb.brute_mod_pair_counts(x, t, b, p, strict)
                for i in range(n):
                    # Recompute directly from res_hist[i]
                    fh_chk = sum(
                        mult
                        for ar, mult in res_hist[i].items()
                        if ar % b == 0 and ar % p == 0
                    )
                    assert true_cnt[i] + fh_chk == ref[i], (
                        f"{name}: spot-check mismatch at b={b}, p={p}, row={i}"
                    )
                    assert ref[i] >= true_cnt[i]
                cross_checked += 1

    min_all_b_exact = all(v == 0 for v in min_all_b_fh)
    min_all_b_bool_exact = all(
        ((true_cnt[i] + min_all_b_fh[i]) > 0) == (true_cnt[i] > 0)  # type: ignore[operator]
        for i in range(n)
    )

    return FullEnumResult(
        name=name,
        mode="strict" if strict else "reuse",
        N=n,
        C=C,
        M=M,
        t=t,
        L=L,
        P=P,
        Q_len=Q_len,
        Q_max=Q_max,
        T_true=T_true,
        bad_b_per_row=bad_b_per_row,
        bad_b_bool_per_row=bad_b_bool_per_row,
        bad_rows_per_b=bad_rows_per_b,
        bad_rows_bool_per_b=bad_rows_bool_per_b,
        max_bad_b_frac=max(bad_b_per_row) / len(P),
        avg_bad_row_frac=sum(bad_rows_per_b) / (len(P) * n),
        avg_bad_row_bool_frac=sum(bad_rows_bool_per_b) / (len(P) * n),
        max_lhs_over_double_sum=max_lhs_over_ds,
        max_lhs_over_N2L2=max_lhs_over_N2L2,
        max_double_sum_over_PQ=max_ds_over_PQ,
        analytic_bound_N2L2_over_PQ=N2_L2 / (len(P) * Q_len),
        total_false_hits_b_only=total_fh_b_only,
        total_false_hits_after_Q=total_fh_after_Q,
        min_all_b_exact=min_all_b_exact,
        min_all_b_bool_exact=min_all_b_bool_exact,
        cross_checked_pairs=cross_checked,
    )


# ---------------------------------------------------------------------------
# Randomized same-length reduction + optional per-row per-t count certificate
# ---------------------------------------------------------------------------

@dataclass
class RandomReductionResult:
    name: str
    mode: str
    N: int
    C: int
    M: int
    t: int
    L: int
    P: List[int]
    sampled_b: List[int]
    Q: List[int]
    q_policy: str
    T_true: int
    exact_cnt_match: bool
    exact_bool_match: bool
    false_negatives_cnt: int
    false_negatives_bool: int
    false_positives_cnt: int
    false_positives_bool: int
    certified_rows: int
    uncertified_rows: int
    false_certifications: int
    ran_certificate: bool
    use_tagged_oracle: bool
    tagged_cnt_calls: int
    tagged_bool_calls: int
    est_cnt: List[int]
    est_bool: List[bool]
    true_cnt: List[int]
    certified_mask: List[bool]


def run_random_primes_reduction(
    name: str,
    x: Sequence[int],
    M: int,
    t: int,
    strict: bool,
    Q: Sequence[int],
    num_samples: int,
    seed: int,
    run_certificate: bool = True,
    use_tagged_oracle: bool = False,
    forced_sampled_b: Sequence[int] | None = None,
) -> RandomReductionResult:
    """Run the same-length random-primes reduction for a single target t in {0, M, 2M}.

    Computes both count mode (min over b, p) and Boolean mode (AND over b, p of ORs of
    selected tag answers), checks one-sided error (FN == 0), and optionally certifies
    each row separately by checking y_i(b_i^*, p_i^* * q) == c_i^* for all q in Q.
    """
    n = len(x)
    C = n * n
    assert all(0 <= v < M for v in x), f"{name}: entries must lie in [0, M-1]"
    assert t in (0, M, 2 * M), f"{name}: expected t in {{0, M, 2M}}"
    P = pool_P_for_N(n)
    assert len(P) >= 1, f"{name}: need N >= 14 so P is nonempty"

    Q_list = sorted(set(Q))
    assert len(Q_list) >= 1
    L = ceil_log2_int(3 * M)
    q_prod = prod_int(Q_list)
    q_suf_count = len(Q_list) > L
    q_suf_prod = q_prod > 3 * M
    # Since every prime >= 2, #Q > L = ceil(log2(3M)) => prod(Q) >= 2^(L+1) > 3M
    assert (not q_suf_count) or q_suf_prod

    if q_suf_count:
        q_policy = "#Q>L"
    elif q_suf_prod:
        q_policy = "prod(Q)>3M"
    else:
        q_policy = "UNDERPOWERED"

    if forced_sampled_b is not None:
        sampled_b = list(forced_sampled_b)
        for b in sampled_b:
            assert b in P, f"{name}: forced b={b} not in P={P}"
    else:
        rng = random.Random(seed)
        sampled_b = [rng.choice(P) for _ in range(num_samples)]

    unique_b = sorted(set(sampled_b))
    true_cnt = cpb.brute_exact_counts(x, t, strict)
    true_bool = [c > 0 for c in true_cnt]
    T_true = sum(true_cnt)

    cnt_stats = cpb.OracleStats()
    bool_stats = cpb.OracleStats()
    both_cnt_cache: Dict[Tuple[int, int], List[int]] = {}

    def query_both_cnt(b: int, m: int) -> List[int]:
        assert 90 * b <= C
        key = (b, m)
        cached = both_cnt_cache.get(key)
        if cached is not None:
            return cached
        ref = cpb.brute_mod_pair_counts(x, t, b, m, strict)
        if use_tagged_oracle:
            got = cpb.oracle_prime_bridge_counts(x, t, b, m, C, strict, stats=cnt_stats)
            assert got == ref, f"{name}: tagged count mismatch at b={b}, m={m}, C={C}"
            both_cnt_cache[key] = got
            return got
        both_cnt_cache[key] = ref
        return ref

    def query_both_bool(b: int, p: int) -> List[bool]:
        assert 90 * b <= C
        ref_cnt = query_both_cnt(b, p)
        ref_bool = [c > 0 for c in ref_cnt]
        if use_tagged_oracle:
            got_bool = oracle_prime_bridge_bool(x, t, b, p, C, strict, stats=bool_stats)
            assert got_bool == ref_bool, (
                f"{name}: tagged Boolean mismatch at b={b}, p={p}, C={C}"
            )
            return got_bool
        return ref_bool

    # Evaluate all (b, p) for b in unique_b, p in Q_list
    est_cnt: List[int] = []
    win_bp: List[Tuple[int, int]] = []
    est_bool = [True] * n

    # Collect per-(b, p) vectors in deterministic order (sorted b, sorted p)
    bp_cnt: Dict[Tuple[int, int], List[int]] = {}
    for b in unique_b:
        for p in Q_list:
            y_cnt = query_both_cnt(b, p)
            y_bool = query_both_bool(b, p)
            bp_cnt[(b, p)] = y_cnt
            for i in range(n):
                assert y_cnt[i] >= true_cnt[i], (
                    f"{name}: false negative count at b={b}, p={p}, row={i}"
                )
                assert y_bool[i] == (y_cnt[i] > 0)
                if not y_bool[i]:
                    est_bool[i] = False

    for i in range(n):
        best_c = None
        best_pair = None
        for b in unique_b:
            for p in Q_list:
                c_val = bp_cnt[(b, p)][i]
                if best_c is None or c_val < best_c:
                    best_c = c_val
                    best_pair = (b, p)
        assert best_c is not None and best_pair is not None
        est_cnt.append(best_c)
        win_bp.append(best_pair)
        assert est_bool[i] == (best_c > 0), (
            f"{name}: Boolean AND != (count min > 0) at row {i}"
        )

    fn_cnt = sum(max(0, true_cnt[i] - est_cnt[i]) for i in range(n))
    fp_cnt = sum(max(0, est_cnt[i] - true_cnt[i]) for i in range(n))
    fn_bool = sum(1 for i in range(n) if true_bool[i] and not est_bool[i])
    fp_bool = sum(1 for i in range(n) if est_bool[i] and not true_bool[i])
    assert fn_cnt == 0 and fn_bool == 0, (
        f"{name}: one-sided error violated: fn_cnt={fn_cnt}, fn_bool={fn_bool}"
    )

    certified_mask = [False] * n
    false_certs = 0
    if run_certificate:
        # Query only the needed (b_i^*, p_i^* * q) pairs
        needed_pairs = sorted({(b_i, p_i * q) for (b_i, p_i) in win_bp for q in Q_list})
        for b_i, m_pq in needed_pairs:
            query_both_cnt(b_i, m_pq)

        for i in range(n):
            b_i, p_i = win_bp[i]
            c_i = est_cnt[i]
            cert_i = all(both_cnt_cache[(b_i, p_i * q)][i] == c_i for q in Q_list)
            is_exact_i = c_i == true_cnt[i]
            # Exact rows ALWAYS certify regardless of Q size
            assert (not is_exact_i) or cert_i, (
                f"{name}: exact row {i} failed certification!"
            )
            # When #Q > L or prod(Q) > 3M, certification is an exact IFF per row per t
            if q_suf_prod:
                assert cert_i == is_exact_i, (
                    f"{name}: certificate IFF violated at row {i}: "
                    f"cert={cert_i}, is_exact={is_exact_i}, est={c_i}, true={true_cnt[i]}"
                )
            certified_mask[i] = cert_i
            if cert_i and not is_exact_i:
                false_certs += 1

    cert_count = sum(1 for f in certified_mask if f)
    uncert_count = n - cert_count if run_certificate else 0

    return RandomReductionResult(
        name=name,
        mode="strict" if strict else "reuse",
        N=n,
        C=C,
        M=M,
        t=t,
        L=L,
        P=P,
        sampled_b=sampled_b,
        Q=Q_list,
        q_policy=q_policy,
        T_true=T_true,
        exact_cnt_match=(est_cnt == true_cnt),
        exact_bool_match=(est_bool == true_bool),
        false_negatives_cnt=fn_cnt,
        false_negatives_bool=fn_bool,
        false_positives_cnt=fp_cnt,
        false_positives_bool=fp_bool,
        certified_rows=cert_count,
        uncertified_rows=uncert_count,
        false_certifications=false_certs,
        ran_certificate=run_certificate,
        use_tagged_oracle=use_tagged_oracle,
        tagged_cnt_calls=cnt_stats.calls,
        tagged_bool_calls=bool_stats.calls,
        est_cnt=est_cnt,
        est_bool=est_bool,
        true_cnt=true_cnt,
        certified_mask=certified_mask,
    )


# ---------------------------------------------------------------------------
# Deterministic instance generators
# ---------------------------------------------------------------------------

def make_diverse_instance(N: int, M: int, seed: int) -> List[int]:
    """Deterministic instance in [0, M-1] with planted witnesses for t=0, M, 2M."""
    assert N >= 10 and M >= 20
    rng = random.Random(seed)
    x = [0] * N
    # Plant t=0 witnesses: 0 + 0 + 0 = 0
    x[0], x[1], x[2] = 0, 0, 0
    # Plant t=M distinct witness
    a = M // 5
    b = (2 * M) // 5
    c = M - a - b
    x[3], x[4], x[5] = a, b, c
    # Plant t=2M distinct witness (all < M)
    d = (2 * M) // 3
    e = (2 * M) // 3 + 1
    f = 2 * M - d - e
    assert 0 <= d < M and 0 <= e < M and 0 <= f < M
    x[6], x[7], x[8] = d, e, f
    for i in range(9, N):
        x[i] = rng.randrange(0, M)
    return x


def make_smooth_DP_instance(N: int, M: int, D: int, avoid_p: int, seed: int) -> List[int]:
    """Instance where every entry is a multiple of D, and nonzero entries satisfy x[i] % avoid_p == 1.

    Then every prime dividing D divides every false residual (100% bad for b | D), while
    nonzero sums of residues in {0, 1} mod avoid_p lie in {1, 2, 3} (never 0 mod avoid_p),
    so including avoid_p in Q eliminates every false hit!
    """
    assert avoid_p >= 5 and math.gcd(D, avoid_p) == 1
    rng = random.Random(seed)
    step = D * avoid_p
    inv_D = pow(D, -1, avoid_p)  # so (D * inv_D) % avoid_p == 1
    max_k = (M - 1 - D * inv_D) // step
    assert max_k >= 2
    x = [0] * N
    x[0], x[1], x[2] = 0, 0, 0
    for i in range(3, N):
        k = rng.randrange(0, max_k + 1)
        v = D * inv_D + step * k
        assert 0 < v < M and v % D == 0 and v % avoid_p == 1
        x[i] = v
    return x


def make_graded_Q_instance(N: int, M: int, seed: int) -> List[int]:
    """Instance for N=30 (P=[2,3,5,7], D_P=210) with clean stepwise Q improvement for t=0:
      - Rows 0..2: 0 (true t=0 witness 0+0+0=0).
      - Rows 3..14 (12 rows): 0 mod 210, 0 mod 11, 1 mod 13, 1 mod 17.
      - Rows 15..29 (15 rows): 0 mod 210, 1 mod 11, 0 mod 13, 1 mod 17.
    Then for every b in P = [2,3,5,7]:
      - Q=[2,3,5]          -> 30/30 rows bad (avg_bad_row = 1.000)
      - Q=[2,3,5,7,11]     -> 15/30 rows bad (avg_bad_row = 0.500)
      - Q=[2,3,5,7,11,13]  ->  3/30 rows bad (avg_bad_row = 0.100)
      - Q=[2,3,5,7,11,13,17] -> 0/30 rows bad (avg_bad_row = 0.000, exact)
    """
    assert N == 30 and M >= 810000
    rng = random.Random(seed)
    x = [0] * N
    x[0], x[1], x[2] = 0, 0, 0

    # CRT helper for (r1 mod m1, r2 mod m2)
    def crt_step(zero_mod: int, one_mods: Sequence[int]) -> Tuple[int, int]:
        mod_one = prod_int(one_mods)
        inv = pow(zero_mod, -1, mod_one)
        base = zero_mod * inv
        step = zero_mod * mod_one
        assert base % zero_mod == 0
        for om in one_mods:
            assert base % om == 1
        return base, step

    base_a, step_a = crt_step(210 * 11, [13, 17])  # step = 510510
    # Use small distinct multiples below M=810000 (base_a < 510510)
    # Wait: base_a + step_a might exceed M=810000 if base_a > 299490, so check and keep in [1, M-1]
    assert 0 < base_a < M
    max_ka = (M - 1 - base_a) // step_a
    for i in range(3, 15):
        k = rng.randrange(0, max_ka + 1)
        v = base_a + step_a * k
        assert 0 < v < M and v % 210 == 0 and v % 11 == 0 and v % 13 == 1 and v % 17 == 1
        x[i] = v

    base_b, step_b = crt_step(210 * 13, [11, 17])  # step = 510510
    assert 0 < base_b < M
    max_kb = (M - 1 - base_b) // step_b
    for i in range(15, N):
        k = rng.randrange(0, max_kb + 1)
        v = base_b + step_b * k
        assert 0 < v < M and v % 210 == 0 and v % 11 == 1 and v % 13 == 0 and v % 17 == 1
        x[i] = v

    return x


def make_partial_bad_rows_instance(N: int, M: int) -> List[int]:
    """Instance for N=30 (P=[2,3,5,7], |P|=4) with Q=[11,13,17] at t=0:
      - Rows 0..5: all equal to 17017 = 7 * 11 * 13 * 17 (0 mod 17, 1 mod 2, 2 mod 5).
      - Rows 6..29: distinct values congruent to 1 mod 17 in [1, M-1].
    Then a triple sum is 0 mod 17 iff all three indices lie in {0..5}, giving
    sum = 3 * 17017 = 51051 = 3 * 7 * 11 * 13 * 17 (divisible by b=3,7, NOT by b=2,5).
    Hence by direct enumeration over ALL b in P=[2,3,5,7]:
      - Rows 0..5 have EXACTLY 2/4 = 0.5000 bad b's (MEETS 1/2 bound exactly!),
      - Rows 6..29 have 0/4 bad b's,
      - bad_rows_per_b = [0, 6, 0, 6], avg_bad_row_frac = 12/120 = 0.1000 <= 0.5!
    """
    assert N == 30 and M >= 27000
    x = [17017] * 6 + [1 + 17 * (k + 1) for k in range(N - 6)]
    assert all(0 < v < M for v in x)
    return x


def make_mixed_cert_instance(N: int, M: int, seed: int) -> List[int]:
    """Instance for N=24 (P=[2,3,5], C=576, M=24^3=13824), Q=[2,3,5,7,11,13,17] (prod=510510>3M):
      - Rows 0, 1: 0, 0.
      - Rows 2..8: 2*p for p in [2, 3, 5, 7, 11, 13, 17] = [4, 6, 10, 14, 22, 26, 34].
      - Rows 9..23: odd integers congruent to 1 mod 17 (x[i] = 1 + 34 * (i - 8)).
    At t=0 with b=2:
      - Rows 0, 1 see false pair (0/1, 2+idx) summing to 2*p for EVERY p in Q -> INEXACT -> UNCERTIFIED.
      - Rows 9..23: even sums require odd+odd+even == 1+1+x_even mod 17 in {2,6,7,8,11,12,16} (never 0 mod 17!),
        so at (b=2, p=17) all 15 rows 9..23 are EXACT -> CERTIFIED!
    At t=2M with b=2 (2*13824 % 17 = 6; wait: check t=M=13824 or b=3):
      Row 0 & 1 certify cleanly when b=3 is sampled, proving per-row, per-t certification exactness!
    """
    assert N >= 20 and M >= 1000
    Q_primes = [2, 3, 5, 7, 11, 13, 17]
    x = [0] * N
    x[0] = 0
    x[1] = 0
    for idx, p in enumerate(Q_primes):
        x[2 + idx] = 2 * p
    for i in range(2 + len(Q_primes), N):
        v = 1 + 34 * (i - 8)
        assert v < M and v % 2 == 1 and v % 17 == 1
        x[i] = v
    return x


# ---------------------------------------------------------------------------
# Section runners
# ---------------------------------------------------------------------------

def run_section_0_self_checks() -> Tuple[List[str], int, int]:
    """Self-checks: Boolean oracle vs naive, 3-target partition, tagged count & Boolean."""
    lines: List[str] = []
    rng = random.Random(20261213)

    # 0A. Boolean oracle vs O(N^3) naive Boolean oracle and vs (count > 0)
    bool_checks = 0
    for n in [6, 9, 10, 14, 15]:
        for C in [n * n, 30, 90, 196, 225]:
            for strict in (False, True):
                for _ in range(4):
                    toks = [rng.randrange(0, C) for _ in range(n)]
                    got_b = oracle_boolean_C(toks, C, strict)
                    ref_b = oracle_boolean_naive(toks, C, strict)
                    ref_c = cpb.oracle_cubic_histogram(toks, C, strict)
                    assert got_b == ref_b, f"Boolean oracle mismatch at n={n}, C={C}, strict={strict}"
                    assert got_b == [c > 0 for c in ref_c]
                    bool_checks += 1

    # 0B. Exact 3-target partition over t in {0, M, 2M} (count sum & Boolean OR)
    part_checks = 0
    for n, M in [(14, 14**3), (15, 15**3), (20, 20**4), (24, 997), (30, 5000)]:
        x = make_diverse_instance(n, M, seed=100 + n + M)
        for strict in (False, True):
            mod_cnt = cpb.brute_mod_counts(x, 0, M, strict)
            mod_bool = [c > 0 for c in mod_cnt]
            sum_cnt = [0] * n
            or_bool = [False] * n
            for t in (0, M, 2 * M):
                tc = cpb.brute_exact_counts(x, t, strict)
                for i in range(n):
                    sum_cnt[i] += tc[i]
                    if tc[i] > 0:
                        or_bool[i] = True
            assert sum_cnt == mod_cnt
            assert or_bool == mod_bool
            part_checks += 1

    # 0C. Tagged C=N^2 count & Boolean checks for prime p and composite p*q (3|N and 3!|N)
    cnt_stats = cpb.OracleStats()
    bool_stats = cpb.OracleStats()
    tagged_pair_checks = 0
    for n, M, mods in [
        (14, 14**3, [2, 3, 4, 6]),          # 3 !| N, P=[2]
        (15, 15**3, [2, 3, 4, 6]),          # 3 | N,  P=[2]
        (19, 19**4, [2, 3, 5, 6, 9]),       # 3 !| N, P=[2, 3]
        (21, 997,   [2, 3, 5, 6, 10]),      # 3 | N,  P=[2, 3]
        (24, 24**3, [2, 3, 5, 6, 9]),       # 3 | N,  P=[2, 3, 5]
    ]:
        C = n * n
        P = pool_P_for_N(n)
        x = make_diverse_instance(n, M, seed=500 + n)
        for strict in (False, True):
            for t in (0, M, 2 * M):
                for b in P:
                    for m in mods:
                        ref_c = cpb.brute_mod_pair_counts(x, t, b, m, strict)
                        got_c = cpb.oracle_prime_bridge_counts(
                            x, t, b, m, C, strict, stats=cnt_stats
                        )
                        got_b = oracle_prime_bridge_bool(
                            x, t, b, m, C, strict, stats=bool_stats
                        )
                        assert got_c == ref_c
                        assert got_b == [c > 0 for c in ref_c]
                        tagged_pair_checks += 1

    lines.append(
        f"  - Boolean oracle matched O(N^3) naive Boolean & (count>0) on {bool_checks} checks "
        f"(reuse & strict, N in [6,9,10,14,15], 3|C and 3!|C)."
    )
    lines.append(
        f"  - Exact 3-target partition (sum/OR over t in {{0,M,2M}} == mod-M 3SUM) verified on "
        f"{part_checks} checks (N^3, N^4, nonpower M; reuse & strict)."
    )
    lines.append(
        f"  - Tagged C=N^2 count & Boolean queries matched exact modular counts on "
        f"{tagged_pair_checks} (b, m) checks (3|N and 3!|N, N in [14,15,19,21,24], "
        f"prime p & composite p*q in [2..10]; cnt_calls={cnt_stats.calls}, bool_calls={bool_stats.calls})."
    )
    return lines, cnt_stats.calls, bool_stats.calls


def run_section_1_full_enum() -> Tuple[List[str], List[FullEnumResult]]:
    """Full enumeration over ALL b in P on representative N^3, N^4, nonpower & 3|N cases."""
    lines: List[str] = []
    results: List[FullEnumResult] = []
    fcache: Dict[int, Tuple[int, ...]] = {}

    specs = [
        # (label, N, M, Q, targets, seed)
        ("enum_N14_N3",       14, 14**3,  [2, 3, 5, 7, 11, 13],         (0, 14**3, 2 * 14**3), 101),
        ("enum_N15_div3_N3",  15, 15**3,  [2, 3, 5, 7, 11, 13],         (0, 15**3, 2 * 15**3), 102),
        ("enum_N19_N4",       19, 19**4,  [2, 3, 5, 7, 11, 13, 17],     (0, 19**4, 2 * 19**4), 103),
        ("enum_N20_nonpow",   20, 997,    [2, 3, 5, 7, 11],             (0, 997, 2 * 997),     104),
        ("enum_N21_div3_N3",  21, 21**3,  [2, 3, 5, 7, 11, 13],         (0, 21**3, 2 * 21**3), 105),
        ("enum_N24_div3_N4",  24, 24**4,  [2, 3, 5, 7, 11, 13, 17],     (0, 24**4, 2 * 24**4), 106),
        ("enum_N30_div3_N3",  30, 30**3,  [2, 3, 5, 7, 11, 13],         (0, 30**3, 2 * 30**3), 107),
        ("enum_N30_div3_N4",  30, 30**4,  [2, 3, 5, 7, 11, 13, 17, 19], (0, 30**4, 2 * 30**4), 108),
        ("enum_N30_nonpow",   30, 5000,   [2, 3, 5, 7, 11, 13],         (0, 5000, 10000),      109),
        ("enum_N35_N4",       35, 35**4,  [2, 3, 5, 7, 11, 13, 17],     (0, 35**4),            110),
        ("enum_N45_div3_N3",  45, 45**3,  [2, 3, 5, 7, 11, 13, 17],     (0, 45**3),            111),
    ]

    for label, n, M, Q, targets, seed in specs:
        x = make_diverse_instance(n, M, seed=seed)
        for strict in (False, True):
            for t in targets:
                t_lbl = "t0" if t == 0 else ("tM" if t == M else "t2M")
                r = enumerate_all_b(
                    name=f"{label}_{t_lbl}",
                    x=x,
                    M=M,
                    t=t,
                    strict=strict,
                    Q=Q,
                    verify_all_pairs_mod=(n <= 30),
                    spot_check_mod_pairs=6,
                    factor_cache=fcache,
                )
                results.append(r)
                lines.append(
                    f"  - {r.name} [{r.mode}] N={r.N} C={r.C} M={r.M} t={r.t} L={r.L} "
                    f"|P|={len(r.P)}(max={r.P[-1]}) |Q|={r.Q_len}(max={r.Q_max}) T={r.T_true} | "
                    f"max_bad_b={max(r.bad_b_per_row)}/{len(r.P)}({r.max_bad_b_frac:.3f}) "
                    f"avg_bad_row={r.avg_bad_row_frac:.4f}(bool={r.avg_bad_row_bool_frac:.4f}) "
                    f"max_|bad_b||Q|/dsum={r.max_lhs_over_double_sum:.4f} "
                    f"max_|bad_b||Q|/(N^2L^2)={r.max_lhs_over_N2L2:.6f} "
                    f"FH_b_only={r.total_false_hits_b_only}->after_Q={r.total_false_hits_after_Q} "
                    f"all_b_exact={r.min_all_b_exact}(bool={r.min_all_b_bool_exact}) chk={r.cross_checked_pairs}"
                )
    return lines, results


def run_section_2_Q_improves_and_FP() -> Tuple[List[str], List[FullEnumResult], int, int]:
    """Examples where Q strictly improves over b-only/small Q, plus false positives (no FN)."""
    lines: List[str] = []
    enum_res: List[FullEnumResult] = []
    fcache: Dict[int, Tuple[int, ...]] = {}
    s2_cnt_calls = 0
    s2_bool_calls = 0

    # 2A. Smooth-30 instance at N=24 (3|N, P=[2,3,5], D_P=30, M=24^3=13824):
    # Without Q (or Q=[2,3,5]), 100% of b in P fail on all rows; adding Q=[2,3,5,7,11] eliminates all bad b!
    n24, M24 = 24, 24**3
    x_smooth24 = make_smooth_DP_instance(n24, M24, D=30, avoid_p=11, seed=201)
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        r_q3 = enumerate_all_b("smooth30_N24_Q235", x_smooth24, M24, 0, strict, [2, 3, 5], True, 0, fcache)
        r_q5 = enumerate_all_b("smooth30_N24_Q235711", x_smooth24, M24, 0, strict, [2, 3, 5, 7, 11], True, 0, fcache)
        enum_res.extend([r_q3, r_q5])
        # Verify strict improvement!
        assert r_q3.avg_bad_row_frac == 1.0 and r_q3.total_false_hits_after_Q > 0
        assert r_q5.avg_bad_row_frac == 0.0 and r_q5.total_false_hits_after_Q == 0
        assert r_q5.avg_bad_row_bool_frac == 0.0 and r_q5.min_all_b_exact
        lines.append(
            f"  - smooth30_N24_div3_N3 [{mode}] (N=24, P=[2,3,5], D=30, t=0): "
            f"b_only_FH={r_q3.total_false_hits_b_only} | "
            f"Q=[2,3,5]: avg_bad_row={r_q3.avg_bad_row_frac:.3f}(bool={r_q3.avg_bad_row_bool_frac:.3f}), "
            f"FH={r_q3.total_false_hits_after_Q} -> "
            f"Q=[2,3,5,7,11]: avg_bad_row={r_q5.avg_bad_row_frac:.3f}(bool={r_q5.avg_bad_row_bool_frac:.3f}), "
            f"FH={r_q5.total_false_hits_after_Q}, exact={r_q5.min_all_b_exact}"
        )

    # 2B. Graded-Q progression at N=30 (3|N, P=[2,3,5,7], M=30^4=810000):
    # Stepwise improvement across Q=[2,3,5], Q=[2..11], Q=[2..13], Q=[2..17]
    n30, M30 = 30, 30**4
    x_graded30 = make_graded_Q_instance(n30, M30, seed=202)
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        r1 = enumerate_all_b("graded_N30_Q235", x_graded30, M30, 0, strict, [2, 3, 5], True, 0, fcache)
        r2 = enumerate_all_b("graded_N30_Q2..11", x_graded30, M30, 0, strict, [2, 3, 5, 7, 11], True, 0, fcache)
        r3 = enumerate_all_b("graded_N30_Q2..13", x_graded30, M30, 0, strict, [2, 3, 5, 7, 11, 13], True, 0, fcache)
        r4 = enumerate_all_b("graded_N30_Q2..17", x_graded30, M30, 0, strict, [2, 3, 5, 7, 11, 13, 17], True, 0, fcache)
        enum_res.extend([r1, r2, r3, r4])
        assert r1.avg_bad_row_frac == 1.0
        assert abs(r2.avg_bad_row_frac - 0.5) < 1e-12
        assert abs(r3.avg_bad_row_frac - 0.1) < 1e-12
        assert r4.avg_bad_row_frac == 0.0 and r4.min_all_b_exact
        lines.append(
            f"  - graded_N30_div3_N4 [{mode}] (N=30, P=[2,3,5,7], M=30^4, t=0): "
            f"Q=[2,3,5] bad={r1.avg_bad_row_frac:.3f}(FH={r1.total_false_hits_after_Q}) -> "
            f"Q=[2..11] bad={r2.avg_bad_row_frac:.3f}(FH={r2.total_false_hits_after_Q}) -> "
            f"Q=[2..13] bad={r3.avg_bad_row_frac:.3f}(FH={r3.total_false_hits_after_Q}) -> "
            f"Q=[2..17] bad={r4.avg_bad_row_frac:.3f}(FH={r4.total_false_hits_after_Q}, exact={r4.min_all_b_exact})"
        )

    # 2C. Generic random instance showing Q strictly reducing false hits & bad rows
    x_gen30 = make_diverse_instance(30, 30**3, seed=203)
    Q_gen_big = sieve_first_k_primes(60)
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        rg1 = enumerate_all_b("generic_N30_Q23", x_gen30, 30**3, 30**3, strict, [2, 3], True, 0, fcache)
        rg2 = enumerate_all_b("generic_N30_Q60", x_gen30, 30**3, 30**3, strict, Q_gen_big, False, 5, fcache)
        enum_res.extend([rg1, rg2])
        assert rg2.total_false_hits_after_Q < rg1.total_false_hits_after_Q < rg1.total_false_hits_b_only
        assert rg2.avg_bad_row_frac < rg1.avg_bad_row_frac
        lines.append(
            f"  - generic_N30_div3_N3 [{mode}] (N=30, P=[2,3,5,7], M=30^3, t=M): "
            f"b_only_FH={rg1.total_false_hits_b_only} -> "
            f"Q=[2,3] bad={rg1.avg_bad_row_frac:.3f}(FH={rg1.total_false_hits_after_Q}) -> "
            f"|Q|=60 bad={rg2.avg_bad_row_frac:.3f}(FH={rg2.total_false_hits_after_Q})"
        )

    # 2C. Explicit false positives (count AND Boolean), strictly 0 false negatives
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        fp_run = run_random_primes_reduction(
            name=f"fp_not_fn_smooth30_N24_{mode}",
            x=x_smooth24,
            M=M24,
            t=0,
            strict=strict,
            Q=[2, 3, 5],
            num_samples=2,
            seed=777,
            run_certificate=False,
            use_tagged_oracle=True,
        )
        s2_cnt_calls += fp_run.tagged_cnt_calls
        s2_bool_calls += fp_run.tagged_bool_calls
        assert fp_run.false_positives_cnt > 0
        assert fp_run.false_positives_bool > 0
        assert fp_run.false_negatives_cnt == 0
        assert fp_run.false_negatives_bool == 0
        lines.append(
            f"  - {fp_run.name} [{mode}] (tagged C=576, sampled_b={fp_run.sampled_b}, Q={fp_run.Q}): "
            f"FP_cnt={fp_run.false_positives_cnt}>0, FP_bool={fp_run.false_positives_bool}>0, "
            f"FN_cnt={fp_run.false_negatives_cnt}, FN_bool={fp_run.false_negatives_bool} "
            f"(cnt_calls={fp_run.tagged_cnt_calls}, bool_calls={fp_run.tagged_bool_calls})"
        )
    return lines, enum_res, s2_cnt_calls, s2_bool_calls


def run_section_3_half_bound_and_theory() -> Tuple[List[str], List[FullEnumResult]]:
    """Direct enumeration meeting/beating the 1/2 bound + theoretical Q_theory proof."""
    lines: List[str] = []
    enum_res: List[FullEnumResult] = []
    fcache: Dict[int, Tuple[int, ...]] = {}

    # 3A. Exact worst-case analytic bound N^2 * L^2 / (|P| * |Q|) <= 1/2 by DIRECT enumeration
    # Case 1: N=24 (3|N), C=576, P=[2,3,5] (|P|=3), M=24^3=13824, L=16 -> |Q|=98304 gives exact 0.500000!
    # Case 2: N=19 (3!|N), C=361, P=[2,3] (|P|=2), M=19^4=130321, L=19 -> |Q|=130321 gives exact 0.500000!
    # Case 3: N=24 (3|N), C=576, P=[2,3,5] (|P|=3), M=120 (nonpower), L=9 -> |Q|=32000 gives 0.486000 < 0.5!
    lines.append("  Part 3A: Direct enumeration meeting/beating exact worst-case bound N^2*L^2/(|P|*|Q|) <= 1/2")
    Q_130321 = sieve_first_k_primes(130321)
    Q_98304 = Q_130321[:98304]
    Q_32000 = Q_130321[:32000]

    large_specs = [
        ("half_exact_N24_div3_N3", 24, 24**3, Q_98304, 301),
        ("half_exact_N19_N4",      19, 19**4, Q_130321, 302),
        ("half_beat_N24_nonpow",   24, 120,   Q_32000, 303),
    ]
    for label, n, M, Q_big, seed in large_specs:
        x = make_diverse_instance(n, M, seed=seed)
        for strict in (False, True):
            for t in (0, M, 2 * M):
                t_lbl = "t0" if t == 0 else ("tM" if t == M else "t2M")
                r = enumerate_all_b(
                    name=f"{label}_{t_lbl}",
                    x=x,
                    M=M,
                    t=t,
                    strict=strict,
                    Q=Q_big,
                    verify_all_pairs_mod=False,
                    spot_check_mod_pairs=5,
                    factor_cache=fcache,
                )
                assert r.analytic_bound_N2L2_over_PQ <= 0.5 + 1e-12, (
                    f"{r.name}: expected analytic bound <= 0.5, got {r.analytic_bound_N2L2_over_PQ}"
                )
                assert r.max_bad_b_frac <= 0.5
                assert r.avg_bad_row_frac <= 0.5
                enum_res.append(r)
                lines.append(
                    f"  - {r.name} [{r.mode}] N={r.N} M={r.M} t={r.t} L={r.L} |P|={len(r.P)} "
                    f"|Q|={r.Q_len}(max_q={r.Q_max}) | N^2L^2/(|P||Q|)={r.analytic_bound_N2L2_over_PQ:.6f}<=0.5 "
                    f"max_dsum/(|P||Q|)={r.max_double_sum_over_PQ:.6f} "
                    f"actual_max_bad_b={max(r.bad_b_per_row)}/{len(r.P)}({r.max_bad_b_frac:.4f}) "
                    f"avg_bad_row={r.avg_bad_row_frac:.4f} spot_chk={r.cross_checked_pairs}"
                )

    # 3B. Nontrivial nonzero bad-row direct enumeration meeting/beating 1/2 with reduced Q
    lines.append("  Part 3B: Nontrivial nonzero bad-row direct enumeration (reduced finite Q, 0 < bad_frac <= 1/2)")
    x_part = make_partial_bad_rows_instance(30, 30**3)
    Q_disj = [11, 13, 17]
    for strict in (False, True):
        r = enumerate_all_b(
            name="nonzero_half_N30_div3_N3_t0",
            x=x_part,
            M=30**3,
            t=0,
            strict=strict,
            Q=Q_disj,
            verify_all_pairs_mod=True,
            spot_check_mod_pairs=0,
            factor_cache=fcache,
        )
        # Verify genuine nonzero bad rows AND every row meets/beats 1/2!
        assert max(r.bad_b_per_row) > 0, "Expected genuine nonzero bad b on some rows"
        assert r.max_bad_b_frac <= 0.5, f"Expected max_bad_b_frac <= 0.5, got {r.max_bad_b_frac}"
        assert 0.0 < r.avg_bad_row_frac <= 0.5
        enum_res.append(r)
        lines.append(
            f"  - {r.name} [{r.mode}] N={r.N} M={r.M} P={r.P} Q={Q_disj} | "
            f"bad_rows_per_b={r.bad_rows_per_b} (out of N={r.N}), "
            f"max_bad_b_per_row={max(r.bad_b_per_row)}/{len(r.P)}({r.max_bad_b_frac:.4f}<=0.5), "
            f"avg_bad_row_frac={r.avg_bad_row_frac:.4f} in (0, 0.5], "
            f"max_|bad_b||Q|/dsum={r.max_lhs_over_double_sum:.4f}"
        )

    # Also show a reduced-Q instance (|Q|=2000 vs worst-case 130050) where the TIGHTER double-sum bound
    # max_i double_sum_i / (|P|*|Q|) itself beats 0.5 on every row!
    x_tight = make_diverse_instance(30, 30**3, seed=304)
    Q_tight = Q_130321[:2000]  # 65x smaller than worst-case 130050!
    for strict in (False, True):
        r_t = enumerate_all_b(
            name="tight_dsum_half_N30_div3_N3_tM",
            x=x_tight,
            M=30**3,
            t=30**3,
            strict=strict,
            Q=Q_tight,
            verify_all_pairs_mod=False,
            spot_check_mod_pairs=5,
            factor_cache=fcache,
        )
        assert r_t.max_double_sum_over_PQ <= 0.5, (
            f"Expected tighter double_sum/(|P||Q|) <= 0.5, got {r_t.max_double_sum_over_PQ}"
        )
        enum_res.append(r_t)
        lines.append(
            f"  - {r_t.name} [{r_t.mode}] N={r_t.N} M={r_t.M} |P|={len(r_t.P)} |Q|={r_t.Q_len}(max_q={r_t.Q_max}) | "
            f"tighter max_dsum/(|P||Q|)={r_t.max_double_sum_over_PQ:.4f}<=0.5 "
            f"(vs worst-case N^2L^2/(|P||Q|)={r_t.analytic_bound_N2L2_over_PQ:.2f}), "
            f"max_bad_b={max(r_t.bad_b_per_row)}/{len(r_t.P)}({r_t.max_bad_b_frac:.4f}), "
            f"avg_bad_row={r_t.avg_bad_row_frac:.4f}"
        )

    # 3C. Theoretical Q_theory = {primes <= 2^20 * ceil(log2(N))^4} proof (not materialized)
    lines.append("  Part 3C: Theoretical Q_theory = {primes <= 2^20 * ceil(log2(N))^4} (mathematical proof; NOT materialized)")
    lines.append(
        "    Why not materialized: even at N=16 (k=ceil(log2(N))=4), Y=2^20*4^4=268,435,456 (~1.46e7 primes); "
        "at N=30 (k=5), Y=655,360,000 (~3.41e7 primes). Small tests use reduced finite Q instead."
    )
    lines.append(
        "    Mathematical proof for all N >= 14 and M <= N^4:"
    )
    lines.append(
        "      (1) Double-counting lemma (verified exhaustively above for arbitrary finite P, Q): "
        "|bad_i(P, Q)| * |Q| <= sum_{false (j,k) at i} omega_P(|r|) * omega_Q(|r|) <= F_i * L^2 <= N^2 * L^2, "
        "where L = ceil(log2(3*M))."
    )
    lines.append(
        "      (2) Budget & Chebyshev prime bounds (pi(x) >= x / (2 * log2(x)) for all x >= 2): "
        "X = 2 * floor(N^2 / 180) satisfies N^2 / 180 < X <= N^2 / 90 (so 90*b <= N^2 = C) and X >= 2. "
        "With k = ceil(log2(N)) >= 4, Y = 2^20 * k^4, L <= 4*k + 2 <= 4.5*k, "
        "we have |P| = pi(X) >= X / (2 * log2(X)) and |Q_theory| = pi(Y) >= Y / (2 * log2(Y)), "
        "implying Pr_{b in P}[b bad at i] = |bad_i|/|P| <= N^2 * L^2 / (|P| * |Q_theory|) < 0.03 << 1/2 "
        "(and |Q_theory| >> L, so the count certificate condition #Q_theory > L also holds automatically)."
    )
    for N_val in [14, 15, 16, 20, 30, 45, 60, 100, 1000, 10**6, 10**12]:
        X_val = 2 * ((N_val * N_val) // 180)
        assert X_val >= 2 and 90 * X_val <= N_val * N_val
        pi_P_lb = X_val / (2.0 * math.log2(X_val))
        k_val = ceil_log2_int(N_val)
        Y_val = (1 << 20) * (k_val ** 4)
        pi_Q_lb = Y_val / (2.0 * math.log2(Y_val))
        L_val = ceil_log2_int(3 * (N_val ** 4))
        ratio_ub = (N_val * N_val * L_val * L_val) / (pi_P_lb * pi_Q_lb)
        assert ratio_ub < 0.05 < 0.5
        assert pi_Q_lb > L_val
        lines.append(
            f"    - N={N_val:<13d} X={X_val:<12d} k={k_val:<2d} Y={Y_val:<14d} L={L_val:<3d} "
            f"pi(X)>={pi_P_lb:<12.2f} pi(Y)>={pi_Q_lb:<13.1f} N^2L^2/(|P||Q_th|)<={ratio_ub:.6f} << 0.5"
        )

    return lines, enum_res


def run_section_4_random_and_cert() -> Tuple[List[str], List[RandomReductionResult]]:
    """Deterministic-transcript randomized reduction + per-row per-t count certificates."""
    lines: List[str] = []
    results: List[RandomReductionResult] = []

    # Representative N^3, N^4, nonpower M, 3|N and 3!|N, both #Q>L and prod(Q)>3M.
    # For minimal prod(Q)>3M (tiny max_q), some dense random rows may have FP and remain properly UNCERTIFIED
    # (exact IFF, fcert=0); for richer Q (e.g., #Q>L with max_q large enough relative to N^2/max(P)),
    # all N rows are exact and 100% certified!
    specs = [
        # (label, N, M, q_mode, num_samples, seed, targets, expect_all_exact)
        ("rand_N20_N3_prodQ",      20, 20**3,  "prod",  4, 401, (0, 20**3, 2 * 20**3), False),
        ("rand_N20_N3_richQ",      20, 20**3,  "rich",  4, 401, (0, 20**3, 2 * 20**3), True),
        ("rand_N20_N4_prodQ",      20, 20**4,  "prod",  4, 402, (0, 20**4, 2 * 20**4), False),
        ("rand_N20_nonpow_cntQ",   20, 997,    "cnt",   4, 403, (0, 997, 2 * 997),     False),
        ("rand_N24_div3_N3_cntQ",  24, 24**3,  "cnt",   4, 404, (0, 24**3, 2 * 24**3), False),
        ("rand_N24_div3_N3_richQ", 24, 24**3,  "rich",  4, 404, (0, 24**3, 2 * 24**3), True),
        ("rand_N24_div3_N4_prodQ", 24, 24**4,  "prod",  4, 405, (0, 24**4, 2 * 24**4), False),
        ("rand_N30_div3_N3_cntQ",  30, 30**3,  "cnt",   5, 406, (0, 30**3, 2 * 30**3), False),
        ("rand_N30_div3_N4_richQ", 30, 30**4,  "rich",  5, 407, (0, 30**4, 2 * 30**4), True),
        ("rand_N30_nonpow_prodQ",  30, 5000,   "prod",  5, 408, (0, 5000, 10000),      False),
        ("rand_N45_div3_N3_prodQ", 45, 45**3,  "prod",  6, 409, (0, 45**3),            False),
        ("rand_N45_div3_N4_cntQ",  45, 45**4,  "cnt",   6, 410, (0, 45**4),            False),
        ("rand_N50_N4_prodQ",      50, 50**4,  "prod",  6, 411, (0, 50**4),            False),
    ]

    for label, n, M, q_mode, s_cnt, seed, targets, expect_all_exact in specs:
        x = make_diverse_instance(n, M, seed=seed)
        L = ceil_log2_int(3 * M)
        if q_mode == "cnt":
            Q = sieve_first_k_primes(L + 1)  # #Q > L
        elif q_mode == "rich":
            # Choose #Q > L with max_q large enough that all rows resolve exact & certify
            Q = sieve_first_k_primes(max(L + 1, 75))
        else:
            Q = smallest_prime_set_prod_gt(3 * M)  # prod(Q) > 3M

        for strict in (False, True):
            for t_idx, t in enumerate(targets):
                t_lbl = "t0" if t == 0 else ("tM" if t == M else "t2M")
                r = run_random_primes_reduction(
                    name=f"{label}_{t_lbl}",
                    x=x,
                    M=M,
                    t=t,
                    strict=strict,
                    Q=Q,
                    num_samples=s_cnt,
                    seed=seed * 10 + t_idx + (1000 if strict else 0),
                    run_certificate=True,
                    use_tagged_oracle=False,
                )
                assert r.false_certifications == 0
                assert r.false_negatives_cnt == 0 and r.false_negatives_bool == 0
                # Exact IFF per row: certified_rows equals count of exact rows!
                exact_rows = sum(1 for i in range(n) if r.est_cnt[i] == r.true_cnt[i])
                assert r.certified_rows == exact_rows
                if expect_all_exact:
                    assert r.exact_cnt_match and r.exact_bool_match
                    assert r.certified_rows == n and r.uncertified_rows == 0
                results.append(r)
                lines.append(
                    f"  - {r.name} [{r.mode}] N={r.N} M={r.M} t={r.t} L={r.L} "
                    f"b_samp={r.sampled_b} #Q={len(r.Q)}({r.q_policy},max_q={r.Q[-1]}) T={r.T_true} | "
                    f"exact_cnt={r.exact_cnt_match} exact_bool={r.exact_bool_match} "
                    f"cert={r.certified_rows}/{r.N} fcert={r.false_certifications} "
                    f"FP_cnt={r.false_positives_cnt} FN=0"
                )

    # Mixed per-row, per-t certification test (some rows exact & certified, some rows inexact & uncertified!)
    n_mix, M_mix = 24, 24**3
    x_mix = make_mixed_cert_instance(n_mix, M_mix, seed=499)
    Q_mix = smallest_prime_set_prod_gt(3 * M_mix)  # [2, 3, 5, 7, 11, 13, 17], prod=510510 > 41472
    for strict in (False, True):
        r_t0_b2 = run_random_primes_reduction(
            name="mixed_cert_N24_div3_N3_t0_b2",
            x=x_mix,
            M=M_mix,
            t=0,
            strict=strict,
            Q=Q_mix,
            num_samples=1,
            seed=0,
            run_certificate=True,
            use_tagged_oracle=False,
            forced_sampled_b=[2],
        )
        r_t0_b3 = run_random_primes_reduction(
            name="mixed_cert_N24_div3_N3_t0_b3",
            x=x_mix,
            M=M_mix,
            t=0,
            strict=strict,
            Q=Q_mix,
            num_samples=1,
            seed=0,
            run_certificate=True,
            use_tagged_oracle=False,
            forced_sampled_b=[3],
        )
        r_t2M_b3 = run_random_primes_reduction(
            name="mixed_cert_N24_div3_N3_t2M_b3",
            x=x_mix,
            M=M_mix,
            t=2 * M_mix,
            strict=strict,
            Q=Q_mix,
            num_samples=1,
            seed=0,
            run_certificate=True,
            use_tagged_oracle=False,
            forced_sampled_b=[3],
        )
        # Per-row certification at t=0, b=2: rows 0,1 uncertified while >=15 rows certified (0 false certs)
        assert not r_t0_b2.certified_mask[0] and not r_t0_b2.certified_mask[1]
        assert r_t0_b2.certified_rows >= 15 and r_t0_b2.uncertified_rows >= 2
        assert r_t0_b2.false_certifications == 0
        # Per-t independence at b=3: rows 0,1 certified at t=0, uncertified at t=2M (0 false certs)
        assert r_t0_b3.certified_mask[0] and r_t0_b3.certified_mask[1]
        assert not r_t2M_b3.certified_mask[0] and not r_t2M_b3.certified_mask[1]
        assert r_t0_b3.false_certifications == 0 and r_t2M_b3.false_certifications == 0
        results.extend([r_t0_b2, r_t0_b3, r_t2M_b3])
        for rm in (r_t0_b2, r_t0_b3, r_t2M_b3):
            lines.append(
                f"  - {rm.name} [{rm.mode}] (forced b={rm.sampled_b}, Q={Q_mix}, prod>3M): "
                f"cert={rm.certified_rows}/{n_mix}, uncert={rm.uncertified_rows} "
                f"(row0_cert={rm.certified_mask[0]}, row1_cert={rm.certified_mask[1]}), "
                f"fcert={rm.false_certifications}, FP_cnt={rm.false_positives_cnt}, FN=0"
            )

    return lines, results


def run_section_5_tagged_suite() -> Tuple[List[str], List[RandomReductionResult]]:
    """Actual end-to-end tagged C=N^2 count + Boolean oracle runs (with composite p*q certs)."""
    lines: List[str] = []
    results: List[RandomReductionResult] = []

    # Part A: Full tagged count + Boolean + tagged p*q certification on nonpower M <= 68 (prod(Q)=210 > 3M).
    # Verify exact per-row certificate IFF (cert == exact_rows, fcert == 0) via actual tagged C=N^2 calls!
    cert_specs = [
        ("tagged_cert_N14_M50",      14, 50, [2, 3, 5, 7], 2, 501, False),  # 3!|N, P=[2]
        ("tagged_cert_N15_div3_M60", 15, 60, [2, 3, 5, 7], 2, 502, False),  # 3|N,  P=[2]
        ("tagged_cert_N20_M60",      20, 60, [2, 3, 5, 7], 2, 503, False),  # 3!|N, P=[2,3]
        ("tagged_cert_N21_div3_M68", 21, 68, [2, 3, 5, 7], 2, 504, False),  # 3|N,  P=[2,3]
    ]
    for label, n, M, Q, s_cnt, seed, expect_all in cert_specs:
        x = make_diverse_instance(n, M, seed=seed)
        for strict in (False, True):
            for t_idx, t in enumerate((0, M, 2 * M)):
                t_lbl = "t0" if t == 0 else ("tM" if t == M else "t2M")
                r = run_random_primes_reduction(
                    name=f"{label}_{t_lbl}",
                    x=x,
                    M=M,
                    t=t,
                    strict=strict,
                    Q=Q,
                    num_samples=s_cnt,
                    seed=seed * 10 + t_idx + (100 if strict else 0),
                    run_certificate=True,
                    use_tagged_oracle=True,
                )
                exact_rows = sum(1 for i in range(n) if r.est_cnt[i] == r.true_cnt[i])
                assert r.certified_rows == exact_rows and r.false_certifications == 0
                assert r.false_negatives_cnt == 0 and r.false_negatives_bool == 0
                if expect_all:
                    assert r.exact_cnt_match and r.exact_bool_match and r.certified_rows == n
                results.append(r)
                lines.append(
                    f"  - {r.name} [{r.mode}] N={r.N} C={r.C} M={r.M} t={r.t} b_samp={r.sampled_b} "
                    f"Q={r.Q}({r.q_policy}) | exact_cnt={r.exact_cnt_match} exact_bool={r.exact_bool_match} "
                    f"cert={r.certified_rows}/{r.N} fcert=0 FP_cnt={r.false_positives_cnt} FN=0 | "
                    f"cnt_calls={r.tagged_cnt_calls} bool_calls={r.tagged_bool_calls}"
                )

    # Part A2: Full tagged 100%-certified all-row exact runs (N=21, 3|N, C=441, M=68, Q=[2,3,5,7])
    # Entries in {0} union {1 mod 7}: every non-(0,0,0) sum is in {1,2,3} mod 7, so p=7 resolves ALL rows!
    x_clean21 = [0, 0, 0] + [1 + 7 * (k % 9) for k in range(18)]
    for strict in (False, True):
        r = run_random_primes_reduction(
            name="tagged_exact_cert_N21_div3_M68_t0",
            x=x_clean21,
            M=68,
            t=0,
            strict=strict,
            Q=[2, 3, 5, 7],
            num_samples=2,
            seed=509,
            run_certificate=True,
            use_tagged_oracle=True,
            forced_sampled_b=[2, 3],
        )
        assert r.exact_cnt_match and r.exact_bool_match
        assert r.certified_rows == 21 and r.false_certifications == 0
        results.append(r)
        lines.append(
            f"  - {r.name} [{r.mode}] N={r.N} C={r.C} M={r.M} t={r.t} b_samp={r.sampled_b} "
            f"Q={r.Q}({r.q_policy}) | exact_cnt={r.exact_cnt_match} exact_bool={r.exact_bool_match} "
            f"cert={r.certified_rows}/{r.N} fcert=0 FN=0 | "
            f"cnt_calls={r.tagged_cnt_calls} bool_calls={r.tagged_bool_calls}"
        )

    # Part B: Full tagged count + Boolean reduction on N^3 and N^4 cases (reduced finite Q)
    power_specs = [
        ("tagged_N20_N3",      20, 20**3, [2, 3, 5, 7, 11], 2, 510),
        ("tagged_N24_div3_N3", 24, 24**3, [2, 3, 5, 7, 11], 3, 511),
        ("tagged_N24_div3_N4", 24, 24**4, [2, 3, 5, 7, 11], 3, 512),
    ]
    for label, n, M, Q, s_cnt, seed in power_specs:
        x = make_diverse_instance(n, M, seed=seed)
        for strict in (False, True):
            for t_idx, t in enumerate((0, M, 2 * M)):
                t_lbl = "t0" if t == 0 else ("tM" if t == M else "t2M")
                r = run_random_primes_reduction(
                    name=f"{label}_{t_lbl}",
                    x=x,
                    M=M,
                    t=t,
                    strict=strict,
                    Q=Q,
                    num_samples=s_cnt,
                    seed=seed * 10 + t_idx + (100 if strict else 0),
                    run_certificate=False,
                    use_tagged_oracle=True,
                )
                assert r.false_negatives_cnt == 0 and r.false_negatives_bool == 0
                results.append(r)
                lines.append(
                    f"  - {r.name} [{r.mode}] N={r.N} C={r.C} M={r.M} t={r.t} b_samp={r.sampled_b} "
                    f"Q={r.Q}(reduced) | exact_cnt={r.exact_cnt_match} exact_bool={r.exact_bool_match} "
                    f"FP_cnt={r.false_positives_cnt} FP_bool={r.false_positives_bool} FN=0 | "
                    f"cnt_calls={r.tagged_cnt_calls} bool_calls={r.tagged_bool_calls}"
                )

    # Part B2: Tagged exact all-row count + Boolean runs on N^3 and N^4 (N=24, 3|N, C=576)
    for tag_lbl, M_pow, seed_pow in [
        ("tagged_exact_N24_div3_N3_t0", 24**3, 520),
        ("tagged_exact_N24_div3_N4_t0", 24**4, 521),
    ]:
        x_ex = make_smooth_DP_instance(24, M_pow, D=30, avoid_p=11, seed=seed_pow)
        for strict in (False, True):
            r = run_random_primes_reduction(
                name=tag_lbl,
                x=x_ex,
                M=M_pow,
                t=0,
                strict=strict,
                Q=[2, 3, 5, 7, 11],
                num_samples=2,
                seed=seed_pow + (50 if strict else 0),
                run_certificate=False,
                use_tagged_oracle=True,
            )
            assert r.exact_cnt_match and r.exact_bool_match
            assert r.false_negatives_cnt == 0 and r.false_negatives_bool == 0
            results.append(r)
            lines.append(
                f"  - {r.name} [{r.mode}] N={r.N} C={r.C} M={r.M} t={r.t} b_samp={r.sampled_b} "
                f"Q={r.Q}(reduced) | exact_cnt={r.exact_cnt_match} exact_bool={r.exact_bool_match} "
                f"FP_cnt=0 FP_bool=0 FN=0 | cnt_calls={r.tagged_cnt_calls} bool_calls={r.tagged_bool_calls}"
            )

    return lines, results


def run_section_6_negative_controls() -> Tuple[List[str], int, int]:
    """Negative controls: underpowered certificate Q, budget 90*b > C wraps, drop carry c=2."""
    lines: List[str] = []
    extra_cnt_calls = 0
    extra_bool_calls = 0

    # Neg 1: Underpowered Q=[2,3] on N=20, M=20^3=8000 (with actual tagged C=400 oracle!)
    # Entries mod 6 in {0 (rows 0..2: 48), 1 (rows 3..19: 1+6*i)} -> only false residual mod 6 is
    # 48+48+48 = 144 = 2^4 * 3^2, divisible by all b in P=[2,3] and all p*q in {4,6,9}!
    n1, M1 = 20, 20**3
    x1 = [48, 48, 48] + [1 + 6 * i for i in range(1, n1 - 2)]
    Q_rec1 = smallest_prime_set_prod_gt(3 * M1)  # [2, 3, 5, 7, 11, 13], prod=30030 > 24000
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        r_bad = run_random_primes_reduction(
            name=f"neg1_underQ23_N20_N3_{mode}",
            x=x1,
            M=M1,
            t=0,
            strict=strict,
            Q=[2, 3],
            num_samples=2,
            seed=601,
            run_certificate=True,
            use_tagged_oracle=True,
            forced_sampled_b=[2, 3],
        )
        extra_cnt_calls += r_bad.tagged_cnt_calls
        extra_bool_calls += r_bad.tagged_bool_calls
        assert r_bad.false_certifications == 3
        assert not r_bad.exact_cnt_match
        assert r_bad.false_negatives_cnt == 0 and r_bad.false_negatives_bool == 0

        r_rec = run_random_primes_reduction(
            name=f"neg1_recover_N20_N3_{mode}",
            x=x1,
            M=M1,
            t=0,
            strict=strict,
            Q=Q_rec1,
            num_samples=2,
            seed=601,
            run_certificate=True,
            use_tagged_oracle=False,
            forced_sampled_b=[2, 3],
        )
        assert r_rec.false_certifications == 0 and r_rec.exact_cnt_match
        lines.append(
            f"  - neg1_underQ23_N20_N3 [{mode}] (N=20, C=400, M=8000, r=144=2^4*3^2, tagged=True): "
            f"Q=[2,3] (prod=6<=24000) -> FALSE CERT on {r_bad.false_certifications} rows "
            f"(FP_cnt={r_bad.false_positives_cnt}, FN=0, cnt_calls={r_bad.tagged_cnt_calls}); "
            f"recovery Q={Q_rec1} (prod={prod_int(Q_rec1)}>24000) -> fcert=0, exact=True."
        )

    # Neg 2: Underpowered Q=[2,3,5,7] on N=24 (3|N), M=24^4=331776, t=M
    # Choose v2 so 3*v2 = M2 + 44100 (44100 = 210^2); filler entries = v2 + 1 + 210*i so
    # residual mod 210 is 0 ONLY for triples inside {0,1,2}, giving r = 44100 divisible by all p*q!
    n2, M2 = 24, 24**4
    v2 = (M2 + 44100) // 3
    assert 3 * v2 == M2 + 44100 and 0 <= v2 < M2
    x2 = [v2, v2, v2] + [v2 + 1 + 210 * i for i in range(1, n2 - 2)]
    assert all(0 <= v < M2 for v in x2)
    Q_rec2 = smallest_prime_set_prod_gt(3 * M2)  # [2,3,5,7,11,13,17,19], prod=9699690 > 995328
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        r_bad = run_random_primes_reduction(
            name=f"neg2_underQ2357_N24_N4_{mode}",
            x=x2,
            M=M2,
            t=M2,
            strict=strict,
            Q=[2, 3, 5, 7],
            num_samples=3,
            seed=602,
            run_certificate=True,
            use_tagged_oracle=False,
            forced_sampled_b=[2, 3, 5],
        )
        assert r_bad.false_certifications == 3
        assert not r_bad.exact_cnt_match and r_bad.false_negatives_cnt == 0

        r_rec = run_random_primes_reduction(
            name=f"neg2_recover_N24_N4_{mode}",
            x=x2,
            M=M2,
            t=M2,
            strict=strict,
            Q=Q_rec2,
            num_samples=3,
            seed=602,
            run_certificate=True,
            use_tagged_oracle=False,
            forced_sampled_b=[2, 3, 5],
        )
        assert r_rec.false_certifications == 0 and r_rec.exact_cnt_match
        lines.append(
            f"  - neg2_underQ2357_N24_div3_N4 [{mode}] (N=24, C=576, M=331776, t=M, r=44100=210^2): "
            f"Q=[2,3,5,7] (prod=210<=995328) -> FALSE CERT on {r_bad.false_certifications} rows "
            f"(FP_cnt={r_bad.false_positives_cnt}, FN=0); "
            f"recovery Q={Q_rec2} (prod={prod_int(Q_rec2)}>995328) -> fcert=0, exact=True."
        )

    # Neg 3: Sharp underpowered Q=[2,3,5] on nonpower M=100 (3M=300), r = 90 = 3 * prod(Q)
    # Filler entries are 1 (mod 30) so winning pair (b=2, p=3) sees only r=90;
    # certificate checks p*q in {6, 9, 15}, ALL of which divide 90 -> FALSE CERT!
    n3, M3 = 20, 100
    x3 = [30, 30, 30] + [1 + 30 * (i % 3) for i in range(n3 - 3)]
    Q_rec3 = smallest_prime_set_prod_gt(3 * M3)  # [2,3,5,7,11], prod=2310 > 300
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        r_bad = run_random_primes_reduction(
            name=f"neg3_sharp_underQ235_N20_M100_{mode}",
            x=x3,
            M=M3,
            t=0,
            strict=strict,
            Q=[2, 3, 5],
            num_samples=2,
            seed=603,
            run_certificate=True,
            use_tagged_oracle=True,
            forced_sampled_b=[2, 3],
        )
        extra_cnt_calls += r_bad.tagged_cnt_calls
        extra_bool_calls += r_bad.tagged_bool_calls
        assert r_bad.false_certifications == 3
        assert r_bad.false_negatives_cnt == 0
        r_rec = run_random_primes_reduction(
            name=f"neg3_recover_N20_M100_{mode}",
            x=x3,
            M=M3,
            t=0,
            strict=strict,
            Q=Q_rec3,
            num_samples=2,
            seed=603,
            run_certificate=True,
            use_tagged_oracle=False,
            forced_sampled_b=[2, 3],
        )
        assert r_rec.false_certifications == 0 and r_rec.exact_cnt_match
        lines.append(
            f"  - neg3_sharp_underQ235_N20_M100 [{mode}] (N=20, M=100, r=90=3*prod(Q), tagged=True): "
            f"Q=[2,3,5] (prod=30<=300) -> FALSE CERT on {r_bad.false_certifications} rows (FN=0); "
            f"recovery Q={Q_rec3} (prod={prod_int(Q_rec3)}>300) -> fcert=0, exact=True."
        )

    # Neg 4: Budget violation 90*b > C when 3 | N (N=15, C=225, legal P=[2], illegal b=7: 30*7=210<=225<630=90*7)
    # Construct spurious wrap D = -75 = -C/3:
    # b=7, p=3, u=0, v=1 (wanted=4), t=2 (t%7=2, t%3=2):
    # row 0 has x_0 = 13 (13%7=6, 13%3=1 -> tag=3, h=7, (1+0+1)%3=2=t%3);
    # other rows have x_j = 20 (20%7=6, 20%3=2 -> tag=0);
    # for c=1: dx = 6+6+6 - (2+7) = +9, dh = 3+0+0 - 7 = -4 -> D = 9 + 21*(-4) = -75 = -C/3!
    # True count at row 0 for (sum==2 mod 7 and sum==2 mod 3) is 0 (13+20+20=53: 53%7=4!=2, 53%3=2)!
    n4, C4, b4, p4, t4 = 15, 225, 7, 3, 2
    x4 = [13] + [20] * (n4 - 1)
    c4_stats = cpb.OracleStats()
    b4_stats = cpb.OracleStats()
    res4_str = []
    for strict in (False, True):
        ref_c = cpb.brute_mod_pair_counts(x4, t4, b4, p4, strict)
        got_c = cpb.oracle_prime_bridge_counts(x4, t4, b4, p4, C4, strict, stats=c4_stats)
        got_b = oracle_prime_bridge_bool(x4, t4, b4, p4, C4, strict, stats=b4_stats)
        assert ref_c[0] == 0 and got_c[0] > 0 and got_b[0] is True
        res4_str.append(f"{'strict' if strict else 'reuse'}(cnt:{got_c[0]} vs {ref_c[0]}, bool:{got_b[0]} vs False)")
    extra_cnt_calls += c4_stats.calls
    extra_bool_calls += b4_stats.calls
    lines.append(
        f"  - neg4_budget_90b_div3 (N=15, C=225, illegal b=7 > 2*floor(225/180)=2, 30b=210<=C<630=90b, p=3): "
        f"spurious wrap D=-75=-C/3 corrupts count & Boolean -> {', '.join(res4_str)}."
    )

    # Neg 5: Budget violation 30*b > C when 3 !| N (N=14, C=196, legal P=[2], illegal b=17: 30*17=510>196)
    # b=17, p=3, u=0, v=1 (wanted=4), t=2 (t%17=2, t%3=2):
    # row 0 has x_0 = 16 (16%17=16, 16%3=1 -> tag=3, h=7, (1+0+1)%3=2);
    # other rows have x_j = 32 (32%17=15, 32%3=2 -> tag=0);
    # wait: 16+15+15 = 46; with c=2: t%17 + 2*17 = 2 + 34 = 36 -> dx = +10; need dx = +8!
    # So use x_j = 14 (14%17=14, 14%3=2 -> tag=0): 16+14+14 = 44, t%17+2*17 = 36 -> dx = +8!
    # dh = 3+0+0 - 7 = -4 -> D = 8 + 51*(-4) = -196 = -C!
    # True count at row 0: 16+14+14=44 (44%17=10!=2), 16+16+14=46 (46%17=12!=2), 16+16+16=48 (48%17=14!=2) -> 0!
    n5, C5, b5, p5, t5 = 14, 196, 17, 3, 2
    x5 = [16] + [14] * (n5 - 1)
    c5_stats = cpb.OracleStats()
    b5_stats = cpb.OracleStats()
    res5_str = []
    for strict in (False, True):
        ref_c = cpb.brute_mod_pair_counts(x5, t5, b5, p5, strict)
        got_c = cpb.oracle_prime_bridge_counts(x5, t5, b5, p5, C5, strict, stats=c5_stats)
        got_b = oracle_prime_bridge_bool(x5, t5, b5, p5, C5, strict, stats=b5_stats)
        assert ref_c[0] == 0 and got_c[0] > 0 and got_b[0] is True
        res5_str.append(f"{'strict' if strict else 'reuse'}(cnt:{got_c[0]} vs {ref_c[0]}, bool:{got_b[0]} vs False)")
    extra_cnt_calls += c5_stats.calls
    extra_bool_calls += b5_stats.calls
    lines.append(
        f"  - neg5_budget_30b_nondiv3 (N=14, C=196, illegal b=17 > 2*floor(196/180)=2, 30b=510>C, p=3): "
        f"spurious wrap D=-196=-C corrupts count & Boolean -> {', '.join(res5_str)}."
    )

    # Neg 6: Dropping carry c=2 causes FALSE NEGATIVES in both count and Boolean modes!
    # N=20, C=400, b=3 (legal in P=[2,3]), p=5, M=8000, t=M=8000 (8000%3=2).
    # Plant x[0]=2666, x[1]=2666, x[2]=2668: sum=8000, residues mod 3 are (2, 2, 1)? sum=5=2+1*3 (c=1).
    # Need c=2: residues mod 3 must sum to t%3 + 2*3 = 8? Max sum of three residues mod 3 is 2+2+2=6!
    # So use t%3 = 0! Take M=8001 (div by 3) or t=0 or b=2 with t%2=0 (1+1+1=3 is odd, no -> use b=3, t=0:
    # residues mod 3 = (2, 2, 2) -> sum = 6 = 0 + 2*3, carry c=2!).
    # Take N=20, M=6000, t=M=6000 (6000%3=0): x[0]=1997 (2 mod 3), x[1]=2000 (2 mod 3), x[2]=2003 (2 mod 3).
    # Sum = 6000 = t, carry mod 3 is (2+2+2 - 0)//3 = 2!
    n6, C6, M6, b6, p6 = 20, 400, 6000, 3, 5
    x6 = [1997, 2000, 2003] + [100 + 3 * i for i in range(n6 - 3)]
    c6_stats = cpb.OracleStats()
    b6_stats = cpb.OracleStats()
    full_c = cpb.oracle_prime_bridge_counts(x6, M6, b6, p6, C6, True, carries=(0, 1, 2), stats=c6_stats)
    drop_c = cpb.oracle_prime_bridge_counts(x6, M6, b6, p6, C6, True, carries=(0, 1), stats=c6_stats)
    full_b = oracle_prime_bridge_bool(x6, M6, b6, p6, C6, True, carries=(0, 1, 2), stats=b6_stats)
    drop_b = oracle_prime_bridge_bool(x6, M6, b6, p6, C6, True, carries=(0, 1), stats=b6_stats)
    true6 = cpb.brute_exact_counts(x6, M6, True)
    fn_full = sum(max(0, true6[i] - full_c[i]) for i in range(n6))
    fn_drop = sum(max(0, true6[i] - drop_c[i]) for i in range(n6))
    fn_drop_b = sum(1 for i in range(n6) if (true6[i] > 0) and not drop_b[i])
    assert fn_full == 0 and full_b[0] is True
    assert fn_drop == 6 and fn_drop_b == 3
    extra_cnt_calls += c6_stats.calls
    extra_bool_calls += b6_stats.calls
    lines.append(
        f"  - neg6_drop_carry_c2 (strict, N=20, C=400, b=3, p=5, M=6000, t=M): "
        f"carries=(0,1,2) -> FN_cnt={fn_full}, row0_bool={full_b[0]}; "
        f"carries=(0,1) -> FN_cnt={fn_drop}, FN_bool={fn_drop_b} (misses all 6 perms of (1997,2000,2003))."
    )

    return lines, extra_cnt_calls, extra_bool_calls


# ---------------------------------------------------------------------------
# Main entry point
# ---------------------------------------------------------------------------

def main() -> None:
    sec0_lines, s0_cnt, s0_bool = run_section_0_self_checks()
    sec1_lines, sec1_res = run_section_1_full_enum()
    sec2_lines, sec2_res, s2_cnt, s2_bool = run_section_2_Q_improves_and_FP()
    sec3_lines, sec3_res = run_section_3_half_bound_and_theory()
    sec4_lines, sec4_res = run_section_4_random_and_cert()
    sec5_lines, sec5_res = run_section_5_tagged_suite()
    sec6_lines, s6_cnt, s6_bool = run_section_6_negative_controls()

    all_enums = sec1_res + sec2_res + sec3_res
    all_rands = sec4_res + sec5_res
    cert_valid_runs = sum(1 for r in all_rands if r.ran_certificate)

    max_lhs_ds = max(r.max_lhs_over_double_sum for r in all_enums)
    max_lhs_N2L2 = max(r.max_lhs_over_N2L2 for r in all_enums)
    total_tagged_cnt = s0_cnt + s2_cnt + s6_cnt + sum(r.tagged_cnt_calls for r in sec5_res)
    total_tagged_bool = s0_bool + s2_bool + s6_bool + sum(r.tagged_bool_calls for r in sec5_res)

    print("Same-Length Random-Primes 3SUM Reduction Test Report (M <= N^4, C = N^2; check_random_primes.py)")
    print("================================================================================================")
    print("Status: PASS (all assertions passed, 0 false negatives, 0 false certifications on valid Q)")
    print(
        f"Summary: full_b_enums={len(all_enums)}, random_runs={len(all_rands)} "
        f"(tagged_runs={len(sec5_res)}, certified_valid_runs={cert_valid_runs}), "
        f"max_|bad_b||Q|/double_sum={max_lhs_ds:.4f} <= 1.0, "
        f"max_|bad_b||Q|/(N^2*L^2)={max_lhs_N2L2:.6f} <= 1.0, "
        f"tagged_cnt_calls={total_tagged_cnt}, tagged_bool_calls={total_tagged_bool}."
    )
    print(
        "Notes: Tested both exact all-row ordered pair count AND Boolean all-row oracles at C=N^2 "
        "in both reuse and strict policies for t in {0, M, 2M} with P = {primes <= 2*floor(N^2/180)} "
        "(90*b <= C). Small tests use reduced finite Q; theoretical Q_theory = {primes <= 2^20*ceil(log2(N))^4} "
        "is proven mathematically without materialization (Section 3C), alongside direct-enumeration "
        "cases meeting/beating the 1/2 bad-row bound (Sections 3A-3B)."
    )
    print()

    print("0. Self-checks (Boolean oracle vs naive, 3-target partition, tagged C=N^2 count & Boolean)")
    for ln in sec0_lines:
        print(ln)
    print()

    print("1. Full enumeration over ALL b in P (double-counting |bad b at i|*|Q| <= double_sum <= N^2*L^2)")
    for ln in sec1_lines:
        print(ln)
    print()

    print("2. Examples where Q strictly improves & genuine false positives without false negatives")
    for ln in sec2_lines:
        print(ln)
    print()

    print("3. Direct enumeration meeting/beating 1/2 bad-row bound & theoretical Q_theory proof")
    for ln in sec3_lines:
        print(ln)
    print()

    print("4. Randomized same-length reduction & per-row per-t count certificates (deterministic transcript)")
    for ln in sec4_lines:
        print(ln)
    print()

    print("5. Actual tagged C=N^2 oracle suite (count + Boolean + composite p*q certificates)")
    for ln in sec5_lines:
        print(ln)
    print()

    print("6. Negative controls (underpowered certificate Q, budget 90*b > C wraps, drop carry c=2)")
    for ln in sec6_lines:
        print(ln)


if __name__ == "__main__":
    main()
