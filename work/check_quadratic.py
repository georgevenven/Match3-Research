#!/usr/bin/env python3
"""Deterministic exact masked count reduction verifier (N^3, N^4 -> N^2).

Tests the exact masked count reduction from integer-target 3SUM (t in {0, M, 2M})
with modulus M in {N^3, N^4, ...} down to quadratic oracle modulus C = N^2
(budget b <= N^2 / 90, i.e., 90 * b <= C) in both reuse and strict policies:

  For each integer target t in {0, M, 2M}:
    Start with active row set S = {0, ..., N - 1}.
    Repeat while S is nonempty:
      1. Greedy modulus b <= N^2 / 90 on active set S:
         Start from b = 1; repeatedly update b <- b * p with p in pool P
         (while 90 * b * max(P) <= C) minimizing
             sum_{i in S} hits(r, x, t, b * p, i),
         breaking ties by smallest p.
         Verify greedy shrinkage on S:
             |P| * F_S(b_child) <= floor(log2(3 * M)) * F_S(b_parent).
      2. For each active row i in S, pick p_i in Q minimizing both(r, x, t, b, p, i)
         (breaking ties by smallest p).
      3. Certification: row i is certified iff imposing p_i * q (instead of p_i)
         keeps the count unchanged for EVERY q in Q:
             both(r, x, t, b, p_i * q, i) == both(r, x, t, b, p_i, i)  for all q in Q.
         Whenever prod(Q) > 3 * M (in particular whenever #Q > floor(log2(3 * M))),
         verify certification is an EXACT IFF with exactAt(r, x, t, i).
      4. Discard only certified rows; keep unresolved rows S_rem for retry with
         recalculated greedy b.
         Verify retry bound:
             |S_rem| * #Q <= floor(log2(3 * M)) * F_S(b),
         where F_S(b) is #false_triples_on_active arising from b.

Uses standard library only plus imported check_prime_bridge.py (no edits to it).
Prints a fully deterministic report (no timings) to stdout.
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
# Helpers
# ---------------------------------------------------------------------------

def prod_int(vals: Sequence[int]) -> int:
    out = 1
    for v in vals:
        out *= v
    return out


def smallest_prime_set_prod_gt(threshold: int) -> List[int]:
    """Return smallest prefix of primes whose product strictly exceeds threshold."""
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


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------

@dataclass
class GreedyStageRecord:
    stage: int
    b_parent: int
    F_parent: int
    chosen_p: int
    b_child: int
    F_child: int
    pool_size: int
    bound_rhs: int
    shrink_ratio: float


@dataclass
class RoundRecord:
    round_idx: int
    active_count: int
    b_chain: List[int]
    b_final: int
    greedy_stages: List[GreedyStageRecord]
    F_active_init: int
    F_active_b: int
    certified_count: int
    remaining_count: int
    false_cert_count: int
    retry_lhs: int
    retry_rhs: int
    retry_ratio: float
    distinct_pq_queries: int


@dataclass
class QuadraticRunResult:
    name: str
    mode: str
    N: int
    C: int
    M: int
    t: int
    pool_P: List[int]
    Q: List[int]
    q_policy: str
    q_prod: int
    fl2: int
    use_tagged_oracle: bool
    rounds: List[RoundRecord]
    converged: bool
    T_true: int
    exact_match: bool
    false_negatives: int
    false_hits_after: int
    false_certifications: int
    tagged_oracle_calls: int
    final_cnt: List[int]
    true_cnt: List[int]


# ---------------------------------------------------------------------------
# Core exact masked count reduction (N^3, N^4 -> N^2)
# ---------------------------------------------------------------------------

def run_quadratic_masked_reduction(
    name: str,
    x: Sequence[int],
    M: int,
    t: int,
    strict: bool,
    pool_P: Sequence[int],
    Q: Sequence[int],
    use_tagged_oracle: bool = False,
    expect_exact: bool = True,
    max_rounds: int = 30,
) -> QuadraticRunResult:
    """Run the iterative exact masked count reduction for a single target t in {0, M, 2M}."""
    n = len(x)
    C = n * n
    assert n >= 10, f"Need N >= 10 so C = N^2 >= 90 (got N={n}, C={C})"
    assert 90 <= C
    assert M >= 1 and all(0 <= v < M for v in x), f"Entries must lie in [0, M-1] for M={M}"
    assert t in (0, M, 2 * M), f"Expected t in {{0, M, 2M}}, got {t}"

    pool_list = sorted(set(pool_P))
    Q_list = sorted(set(Q))
    assert len(Q_list) >= 1

    fl2 = cpb.floor_log2_int(3 * M)
    q_prod = prod_int(Q_list)
    q_suf_count = len(Q_list) > fl2
    q_suf_prod = q_prod > 3 * M
    # #Q > floor(log2(3M)) mathematically implies prod(Q) > 3M since every prime >= 2.
    assert (not q_suf_count) or q_suf_prod

    if q_suf_count:
        q_policy = "#Q>floor(log2(3M))"
    elif q_suf_prod:
        q_policy = "prod(Q)>3M"
    else:
        q_policy = "INSUFFICIENT(neg)"

    true_cnt = cpb.brute_exact_counts(x, t, strict)
    T_true = sum(true_cnt)
    stats = cpb.OracleStats()

    # Exact oracle query wrappers (histogram O(N^2), or verified tagged C=N^2 oracle)
    def query_hits(b: int) -> List[int]:
        assert 90 * b <= C, f"{name}: budget violated 90*b={90*b} > C={C}"
        exact_h = cpb.brute_mod_counts(x, t, b, strict)
        if use_tagged_oracle:
            tag_h = cpb.oracle_hash_counts(x, t, b, C, strict, stats=stats)
            assert tag_h == exact_h, f"{name}: tagged hits mismatch at b={b}, C={C}"
            return tag_h
        return exact_h

    def query_both(b: int, m: int, cache: Dict[int, List[int]]) -> List[int]:
        assert 90 * b <= C, f"{name}: budget violated 90*b={90*b} > C={C}"
        cached = cache.get(m)
        if cached is not None:
            return cached
        exact_b = cpb.brute_mod_pair_counts(x, t, b, m, strict)
        if use_tagged_oracle:
            tag_b = cpb.oracle_prime_bridge_counts(x, t, b, m, C, strict, stats=stats)
            assert tag_b == exact_b, (
                f"{name}: tagged both mismatch at b={b}, m={m}, C={C}: {tag_b} vs {exact_b}"
            )
            cache[m] = tag_b
            return tag_b
        cache[m] = exact_b
        return exact_b

    active: List[int] = list(range(n))
    resolved_cnt: Dict[int, int] = {}
    last_chosen_cnt: Dict[int, int] = {}
    rounds: List[RoundRecord] = []
    total_false_certs = 0
    converged = True
    max_p = max(pool_list) if pool_list else 0

    for round_idx in range(1, max_rounds + 1):
        if not active:
            break

        # 1. Greedy modulus b <= N^2 / 90 from b = 1 on current active set S
        b = 1
        hits_b = query_hits(b)
        F_active = sum(hits_b[i] - true_cnt[i] for i in active)
        assert F_active >= 0
        F_active_init = F_active
        b_chain = [1]
        greedy_stages: List[GreedyStageRecord] = []

        stage_idx = 0
        while pool_list and 90 * b * max_p <= C:
            best_p = None
            best_score = None
            best_hits = None
            for p in pool_list:
                b_cand = b * p
                assert 90 * b_cand <= C
                cand_hits = query_hits(b_cand)
                score = sum(cand_hits[i] for i in active)
                if best_score is None or score < best_score:
                    best_score = score
                    best_p = p
                    best_hits = cand_hits

            assert best_p is not None and best_hits is not None
            b_new = b * best_p
            F_new = sum(best_hits[i] - true_cnt[i] for i in active)
            assert F_new >= 0

            lhs_g = len(pool_list) * F_new
            rhs_g = fl2 * F_active
            assert lhs_g <= rhs_g, (
                f"{name}: greedy shrinkage violated round {round_idx} stage {stage_idx+1}: "
                f"|P|*F_child={lhs_g} > floor(log2(3M))*F_parent={rhs_g}"
            )
            ratio_g = (lhs_g / rhs_g) if rhs_g > 0 else 0.0
            stage_idx += 1
            greedy_stages.append(
                GreedyStageRecord(
                    stage=stage_idx,
                    b_parent=b,
                    F_parent=F_active,
                    chosen_p=best_p,
                    b_child=b_new,
                    F_child=F_new,
                    pool_size=len(pool_list),
                    bound_rhs=rhs_g,
                    shrink_ratio=ratio_g,
                )
            )
            b = b_new
            F_active = F_new
            hits_b = best_hits
            b_chain.append(b)

        assert 90 * b <= C
        F_active_b = F_active

        # 2. For each active row i in S, find p_i in Q minimizing both(b, p)[i]
        both_cache: Dict[int, List[int]] = {}
        both_by_p: Dict[int, List[int]] = {p: query_both(b, p, both_cache) for p in Q_list}

        chosen_p: Dict[int, int] = {}
        chosen_cnt: Dict[int, int] = {}
        for i in active:
            best_p_i = Q_list[0]
            best_c_i = both_by_p[best_p_i][i]
            for p in Q_list[1:]:
                c_val = both_by_p[p][i]
                if c_val < best_c_i:
                    best_c_i = c_val
                    best_p_i = p
            assert best_c_i >= true_cnt[i], (
                f"{name}: false negative at round {round_idx}, row {i}: {best_c_i} < {true_cnt[i]}"
            )
            chosen_p[i] = best_p_i
            chosen_cnt[i] = best_c_i
            last_chosen_cnt[i] = best_c_i

        # 3. Certification: check both(b, p_i * q)[i] == both(b, p_i)[i] for EVERY q in Q
        used_p = sorted(set(chosen_p.values()))
        pq_moduli = sorted({p * q for p in used_p for q in Q_list})
        for m_pq in pq_moduli:
            query_both(b, m_pq, both_cache)

        certified_rows: List[int] = []
        remaining_rows: List[int] = []
        round_false_certs = 0

        for i in active:
            p_i = chosen_p[i]
            c_i = chosen_cnt[i]
            certified = all(both_cache[p_i * q][i] == c_i for q in Q_list)
            is_exact_i = (c_i == true_cnt[i])

            # Truly exact counts are ALWAYS preserved by adding any extra prime factor q.
            assert (not is_exact_i) or certified, (
                f"{name}: truly exact row {i} failed certification at round {round_idx}"
            )
            # When prod(Q) > 3M (including #Q > floor(log2(3M))), certification is EXACT IFF.
            if q_suf_prod:
                assert certified == is_exact_i, (
                    f"{name}: certification IFF failed at round {round_idx}, row {i}: "
                    f"certified={certified}, is_exact={is_exact_i}, c_i={c_i}, true={true_cnt[i]}"
                )

            if certified:
                if not is_exact_i:
                    round_false_certs += 1
                resolved_cnt[i] = c_i
                certified_rows.append(i)
            else:
                remaining_rows.append(i)

        total_false_certs += round_false_certs

        # 4. Retry bound: |remaining| * #Q <= floor(log2(3M)) * #false_triples_on_active(b)
        retry_lhs = len(remaining_rows) * len(Q_list)
        retry_rhs = fl2 * F_active_b
        assert retry_lhs <= retry_rhs, (
            f"{name}: retry bound violated at round {round_idx}: "
            f"|rem|*#Q={retry_lhs} > floor(log2(3M))*F_active={retry_rhs}"
        )
        retry_ratio = (retry_lhs / retry_rhs) if retry_rhs > 0 else 0.0

        rounds.append(
            RoundRecord(
                round_idx=round_idx,
                active_count=len(active),
                b_chain=b_chain,
                b_final=b,
                greedy_stages=greedy_stages,
                F_active_init=F_active_init,
                F_active_b=F_active_b,
                certified_count=len(certified_rows),
                remaining_count=len(remaining_rows),
                false_cert_count=round_false_certs,
                retry_lhs=retry_lhs,
                retry_rhs=retry_rhs,
                retry_ratio=retry_ratio,
                distinct_pq_queries=len(pq_moduli),
            )
        )

        if len(remaining_rows) == len(active):
            converged = False
            active = remaining_rows
            break
        active = remaining_rows
    else:
        if active:
            converged = False

    final_cnt = [
        resolved_cnt[i] if i in resolved_cnt else last_chosen_cnt[i] for i in range(n)
    ]
    false_negatives = sum(max(0, true_cnt[i] - final_cnt[i]) for i in range(n))
    false_hits_after = sum(max(0, final_cnt[i] - true_cnt[i]) for i in range(n))
    exact_match = converged and (final_cnt == true_cnt)

    assert false_negatives == 0, f"{name}: unexpected false negatives={false_negatives}"
    if expect_exact:
        assert converged, f"{name}: did not converge ({len(active)} rows unresolved)"
        assert exact_match, (
            f"{name}: expected exact match, got false_hits_after={false_hits_after}, "
            f"false_certs={total_false_certs}"
        )
        assert total_false_certs == 0

    return QuadraticRunResult(
        name=name,
        mode="strict" if strict else "reuse",
        N=n,
        C=C,
        M=M,
        t=t,
        pool_P=pool_list,
        Q=Q_list,
        q_policy=q_policy,
        q_prod=q_prod,
        fl2=fl2,
        use_tagged_oracle=use_tagged_oracle,
        rounds=rounds,
        converged=converged,
        T_true=T_true,
        exact_match=exact_match,
        false_negatives=false_negatives,
        false_hits_after=false_hits_after,
        false_certifications=total_false_certs,
        tagged_oracle_calls=stats.calls,
        final_cnt=final_cnt,
        true_cnt=true_cnt,
    )


def run_all_three_targets(
    base_name: str,
    x: Sequence[int],
    M: int,
    strict: bool,
    pool_P: Sequence[int],
    Q: Sequence[int],
    use_tagged_oracle: bool = False,
) -> List[QuadraticRunResult]:
    """Run reduction for t = 0, M, 2M and verify their sum matches mod-M 3SUM counts."""
    out: List[QuadraticRunResult] = []
    for t_label, t_val in (("t0", 0), ("tM", M), ("t2M", 2 * M)):
        r = run_quadratic_masked_reduction(
            name=f"{base_name}_{t_label}",
            x=x,
            M=M,
            t=t_val,
            strict=strict,
            pool_P=pool_P,
            Q=Q,
            use_tagged_oracle=use_tagged_oracle,
            expect_exact=True,
        )
        out.append(r)

    n = len(x)
    summed = [out[0].final_cnt[i] + out[1].final_cnt[i] + out[2].final_cnt[i] for i in range(n)]
    mod_m = cpb.brute_mod_counts(x, 0, M, strict)
    assert summed == mod_m, f"{base_name}: 3-target sum != mod-M 3SUM count"
    return out


def format_run_line(r: QuadraticRunResult) -> str:
    round_summaries = []
    for rd in r.rounds:
        b_path = "->".join(str(v) for v in rd.b_chain)
        round_summaries.append(
            f"R{rd.round_idx}(|S|={rd.active_count},b:{b_path},F={rd.F_active_b},"
            f"cert={rd.certified_count},rem={rd.remaining_count},"
            f"rem*#Q={rd.retry_lhs}<={rd.retry_rhs})"
        )
    max_g = max(
        (s.shrink_ratio for rd in r.rounds for s in rd.greedy_stages),
        default=0.0,
    )
    max_r = max((rd.retry_ratio for rd in r.rounds), default=0.0)
    tag_info = f" tagged_calls={r.tagged_oracle_calls}" if r.use_tagged_oracle else ""
    return (
        f"  - {r.name} [{r.mode}] N={r.N} C={r.C} M={r.M} t={r.t} P={r.pool_P} "
        f"#Q={len(r.Q)}({r.q_policy},max_q={max(r.Q)}) fl2={r.fl2} T={r.T_true} "
        f"| rounds={len(r.rounds)} [{'; '.join(round_summaries)}] "
        f"| exact={r.exact_match} fcert={r.false_certifications} FN={r.false_negatives} "
        f"FH={r.false_hits_after} max_g={max_g:.3f} max_retry={max_r:.3f}{tag_info}"
    )


# ---------------------------------------------------------------------------
# Section 0: Self-checks
# ---------------------------------------------------------------------------

def run_self_checks() -> List[str]:
    rng = random.Random(20261213)
    tagged_checks = 0
    for n, b_vals in ((10, [1]), (14, [1, 2]), (18, [1, 2, 3]), (20, [1, 2, 4])):
        C = n * n
        M = n ** 3
        x = [rng.randrange(M) for _ in range(n)]
        x[0], x[1], x[2] = 0, M // 3, M - (M // 3)
        for strict in (False, True):
            for t in (0, M, 2 * M):
                for b in b_vals:
                    assert 90 * b <= C
                    h_tag = cpb.oracle_hash_counts(x, t, b, C, strict)
                    h_ref = cpb.brute_mod_counts(x, t, b, strict)
                    assert h_tag == h_ref
                    tagged_checks += 1
                    # Verify both prime p and composite p*q (including prime squares p^2)
                    for m in (2, 3, 4, 6, 9, 10):
                        b_tag = cpb.oracle_prime_bridge_counts(x, t, b, m, C, strict)
                        b_ref = cpb.brute_mod_pair_counts(x, t, b, m, strict)
                        assert b_tag == b_ref
                        tagged_checks += 1

    return [
        "0. Self-checks (C=N^2 tagged queries via imported check_prime_bridge.py for b, p, and p*q)",
        f"  - Verified {tagged_checks} tagged C=N^2 oracle queries against exact modular histogram counts "
        f"(reuse & strict, N in [10, 14, 18, 20], 3|C and 3!|C, t in {{0, M, 2M}}, prime & composite p*q in [2,3,4,6,9,10]).",
    ]


# ---------------------------------------------------------------------------
# Section 1: Exact N^3, N^4 -> N^2 Suite (both policies, t=0, M, 2M)
# ---------------------------------------------------------------------------

def run_exact_reduction_suite() -> Tuple[List[str], List[QuadraticRunResult]]:
    lines = [
        "1. Exact masked count reduction N^3, N^4 -> N^2 (both policies, all t in {0, M, 2M}, #Q>floor(log2(3M)) and prod(Q)>3M)"
    ]
    results: List[QuadraticRunResult] = []
    rng = random.Random(27182818)

    # 1A. N=30, C=900 (3|C, b<=10), M=N^3=27000, #Q > floor(log2(3M)) = 16 -> #Q = 17
    N30 = 30
    M30_3 = N30 ** 3  # 27000
    Q30_3 = cpb.first_primes(cpb.floor_log2_int(3 * M30_3) + 1)  # 17 primes
    x30_3 = [rng.randrange(M30_3) for _ in range(N30)]
    x30_3[0], x30_3[1], x30_3[2] = 0, 0, 0                          # t = 0 exact triple
    x30_3[3], x30_3[4], x30_3[5] = 5000, 9000, M30_3 - 14000        # t = M exact triple
    x30_3[6], x30_3[7], x30_3[8] = M30_3 - 1, M30_3 - 1, 2          # t = 2M wrap triple
    for strict in (False, True):
        rs = run_all_three_targets(
            "N30_N3_cntQ", x30_3, M30_3, strict, pool_P=[2, 3], Q=Q30_3
        )
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    # 1B. N=30, C=900 (3|C, b<=10), M=N^4=810000, #Q > floor(log2(3M)) = 21 -> #Q = 22
    M30_4 = N30 ** 4  # 810000
    Q30_4 = cpb.first_primes(cpb.floor_log2_int(3 * M30_4) + 1)  # 22 primes
    x30_4 = [rng.randrange(M30_4) for _ in range(N30)]
    x30_4[0], x30_4[1], x30_4[2] = 0, 0, 0
    x30_4[3], x30_4[4], x30_4[5] = 123456, 234567, M30_4 - 123456 - 234567
    x30_4[6], x30_4[7], x30_4[8] = M30_4 - 1, M30_4 - 10, 11
    for strict in (False, True):
        rs = run_all_three_targets(
            "N30_N4_cntQ", x30_4, M30_4, strict, pool_P=[2, 3], Q=Q30_4
        )
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    # 1C. N=50, C=2500 (3!|C, b<=27, P=[2,3,5] with >=2 full stages), M=N^4=6250000, #Q=25 > 24
    N50 = 50
    M50_4 = N50 ** 4  # 6250000
    Q50_4 = cpb.first_primes(cpb.floor_log2_int(3 * M50_4) + 1)  # 25 primes
    x50_4 = [rng.randrange(M50_4) for _ in range(N50)]
    x50_4[0], x50_4[1], x50_4[2] = 0, 0, 0
    x50_4[3], x50_4[4], x50_4[5] = 1000003, 2000003, M50_4 - 3000006
    x50_4[6], x50_4[7], x50_4[8] = M50_4 - 5, M50_4 - 7, 12
    for strict in (False, True):
        rs = run_all_three_targets(
            "N50_N4_P3_cntQ", x50_4, M50_4, strict, pool_P=[2, 3, 5], Q=Q50_4
        )
        for r in rs:
            assert len(r.rounds[0].greedy_stages) >= 2
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    # 1D. Compact prod(Q) > 3M tests on N^3 and N^4: N=20 (C=400, 3!|C, b<=4) and min N=10 (C=100, b=1)
    N20 = 20
    M20_3 = N20 ** 3  # 8000
    Q20_3 = smallest_prime_set_prod_gt(3 * M20_3)  # [2,3,5,7,11,13], prod=30030 > 24000
    # Witnesses at all 3 targets: (0,0,0)=0, (0,2000,6000)=8000, (4000,6000,6000)=16000
    x20_3 = [0, 0, 0, 2000, 4000, 6000, 6000] + [1 + 4 * (k * 17 + 3) for k in range(13)]
    for strict in (False, True):
        rs = run_all_three_targets(
            "N20_N3_prodQ", x20_3, M20_3, strict, pool_P=[2], Q=Q20_3
        )
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    M20_4 = N20 ** 4  # 160000
    Q20_4 = smallest_prime_set_prod_gt(3 * M20_4)  # [2,3,5,7,11,13,17], prod=510510 > 480000
    # Witnesses at all 3 targets: (0,0,0)=0, (0,40000,120000)=160000, (80000,120000,120000)=320000
    x20_4 = [0, 0, 0, 40000, 80000, 120000, 120000] + [1 + 4 * (k * 137 + 5) for k in range(13)]
    for strict in (False, True):
        rs = run_all_three_targets(
            "N20_N4_prodQ", x20_4, M20_4, strict, pool_P=[2], Q=Q20_4
        )
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    N10 = 10
    M10_3 = N10 ** 3  # 1000, C=100 (minimum N for 90*1 <= N^2, b=1)
    Q10_3 = cpb.first_primes(14)  # 14 primes > floor(log2(3000))=11
    x10_3 = [0, 0, 0, 200, 300, 500, 999, 998, 3, 417]
    for strict in (False, True):
        rs = run_all_three_targets(
            "N10_minN_N3_cntQ", x10_3, M10_3, strict, pool_P=[2], Q=Q10_3
        )
        for r in rs:
            assert r.rounds[0].b_final == 1
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    return lines, results


# ---------------------------------------------------------------------------
# Section 2: Deterministic Examples Requiring Retries (recalculated greedy b)
# ---------------------------------------------------------------------------

def run_retry_suite() -> Tuple[List[str], List[QuadraticRunResult]]:
    lines = [
        "2. Deterministic retry examples (unresolved rows retried with recalculated greedy b; small Q with prod(Q) > 3M)"
    ]
    results: List[QuadraticRunResult] = []

    # Retry-1 (N^3 -> N^2, 2 rounds, b1=4 -> b2=9):
    # N=30, C=900 (b<=10), M=30^3=27000, P=[2,3], Q=[2,3,5,7,11,13,17] (prod=510510 > 81000=3M).
    # Group A (25 rows): all == 1 (mod 12), i.e., 1 (mod 4) and 1 (mod 3).
    #   - Round 1 (all 30 rows): mod 3 has >= 25^3 hits; mod 2 beats mod 3, then b=4 kills ALL Group A rows
    #     (sums of three residues in {0,1} mod 4 are 0 mod 4 iff (0,0,0)). So Round 1 picks b1=1->2->4 and
    #     certifies/discards all 25 Group A rows!
    # Group B (5 rows): [0, 0, 0, 1540, 2652], all == 0 (mod 4).
    #   - 1540 = 4 * 5 * 7 * 11 (1 mod 3), 2652 = 4 * 3 * 13 * 17 (0 mod 3, 6 mod 9).
    #   - For rows 0, 1, 2 (x_i = 0), surviving b1=4: sums 0+0+1540=1540 and 0+0+2652=2652 cover EVERY
    #     prime in Q = [2,3,5,7,11,13,17], so rows 0, 1, 2 CANNOT be certified in Round 1!
    #   - Round 2 (remaining rows {0, 1, 2}): every element in x is in {0, 1} mod 3, so for x_i=0,
    #     mod 3 only hits j,k in {0,1,2,4} (16 pairs) whereas mod 2 hits all Group A^2 (>600 pairs).
    #     Greedy recalculates b2 = 1->3->9, killing 1540 (1 mod 3) and 2652 (6 mod 9) -> F=0, all resolved!
    N30 = 30
    M30_3 = N30 ** 3  # 27000
    Q30_3 = smallest_prime_set_prod_gt(3 * M30_3)  # [2,3,5,7,11,13,17]
    group_a_n3 = [1 + 12 * (k + 1) for k in range(25)]  # 13, 25, ..., 301 (all == 1 mod 12, < 27000)
    x_retry_n3 = [0, 0, 0, 1540, 2652] + group_a_n3
    for strict in (False, True):
        rs = run_all_three_targets(
            "retry2_N30_N3", x_retry_n3, M30_3, strict, pool_P=[2, 3], Q=Q30_3
        )
        r0 = rs[0]  # t = 0 requires 2 rounds with b1=4, b2=9
        assert len(r0.rounds) == 2
        assert r0.rounds[0].b_final == 4 and r0.rounds[0].remaining_count >= 3
        assert r0.rounds[1].b_final == 9 and r0.rounds[1].remaining_count == 0
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    # Retry-2 (N^4 -> N^2, 2 rounds, b1=4 -> b2=9):
    # N=30, C=900, M=30^4=810000, P=[2,3], Q=[2,3,5,7,11,13,17,19] (prod=9699690 > 2430000=3M).
    # Same mechanism with 50388 = 4 * 3 * 13 * 17 * 19 (0 mod 4, 0 mod 3, 6 mod 9).
    M30_4 = N30 ** 4  # 810000
    Q30_4 = smallest_prime_set_prod_gt(3 * M30_4)  # [2,3,5,7,11,13,17,19]
    x_retry_n4 = [0, 0, 0, 1540, 50388] + [1 + 12 * (k + 1) for k in range(25)]
    for strict in (False, True):
        rs = run_all_three_targets(
            "retry2_N30_N4", x_retry_n4, M30_4, strict, pool_P=[2, 3], Q=Q30_4
        )
        r0 = rs[0]
        assert len(r0.rounds) == 2
        assert r0.rounds[0].b_final == 4 and r0.rounds[0].remaining_count >= 3
        assert r0.rounds[1].b_final == 9 and r0.rounds[1].remaining_count == 0
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    # Retry-3 (t = M nonzero wrap target requiring 2 rounds on N^3 -> N^2):
    # N=30, C=900, M=27000 (0 mod 4, 0 mod 9), t=M=27000.
    # Anchor x0=x1=x2=9000 (3*9000 = 27000 = M, exact triple; 9000 == 0 mod 4, 0 mod 9).
    # Add x3 = 9000 + 1540 = 10540 (0 mod 4, 1 mod 3), x4 = 9000 + 2652 = 11652 (0 mod 4, 6 mod 9).
    # Group A (25 rows): 9001 + 12*(k+1) (all == 1 mod 12).
    # Residuals from (9000, 9000, x3) and (9000, 9000, x4) relative to t=M=27000 are +1540 and +2652!
    x_retry_tM = [9000, 9000, 9000, 10540, 11652] + [9001 + 12 * (k + 1) for k in range(25)]
    for strict in (False, True):
        rM = run_quadratic_masked_reduction(
            name="retry2_N30_N3_tM",
            x=x_retry_tM,
            M=M30_3,
            t=M30_3,
            strict=strict,
            pool_P=[2, 3],
            Q=Q30_3,
        )
        assert len(rM.rounds) == 2
        assert rM.rounds[0].b_final == 4 and rM.rounds[0].remaining_count >= 3
        assert rM.rounds[1].b_final == 9 and rM.rounds[1].remaining_count == 0
        assert rM.T_true == (6 if strict else 27)
        results.append(rM)
        lines.append(format_run_line(rM))

    # Retry-4 (Multi-round retry with P=[2,3,5], N=39, C=1521, b<=16, M=N^3=59319):
    # Q = [2,3,5,7,11,13,17] (prod=510510 > 177957 = 3M).
    # Tier 1 (29 rows): 25 mod 60 (1 mod 4, 1 mod 3, 0 mod 5)
    # Tier 2 (5 rows): [0, 0, 0, 1540, 2652] (all 0 mod 4; 1540=4*5*7*11, 2652=4*3*13*17)
    # Tier 3 (5 rows): [36, 36, 36, 13788, 15840] (all 0 mod 36; 36==1 mod 5; 72+13788=36*5*7*11, 72+15840=36*2*13*17)
    # Forces 2 rounds in reuse (b1=4 -> b2=15) and 3 rounds in strict (b1=6 -> b2=4 -> b3=15)!
    N39 = 39
    M39_3 = N39 ** 3  # 59319
    Q39_3 = smallest_prime_set_prod_gt(3 * M39_3)  # [2,3,5,7,11,13,17]
    tier1_39 = [25 + 60 * (k + 1) for k in range(29)]
    tier2_39 = [0, 0, 0, 1540, 2652]
    tier3_39 = [36, 36, 36, 13788, 15840]
    x_retry3 = tier3_39 + tier2_39 + tier1_39
    assert len(x_retry3) == N39 and all(0 <= v < M39_3 for v in x_retry3)
    for strict in (False, True):
        r3 = run_quadratic_masked_reduction(
            name="retry_multi_N39_N3_P3_t0",
            x=x_retry3,
            M=M39_3,
            t=0,
            strict=strict,
            pool_P=[2, 3, 5],
            Q=Q39_3,
        )
        if strict:
            assert len(r3.rounds) == 3
            assert [rd.b_final for rd in r3.rounds] == [6, 4, 15]
        else:
            assert len(r3.rounds) == 2
            assert [rd.b_final for rd in r3.rounds] == [4, 15]
        results.append(r3)
        lines.append(format_run_line(r3))

    return lines, results


# ---------------------------------------------------------------------------
# Section 3: Small Tagged-Oracle Suite on C = N^2 via imported check_prime_bridge.py
# ---------------------------------------------------------------------------

def run_tagged_suite() -> Tuple[List[str], List[QuadraticRunResult]]:
    lines = [
        "3. Small tagged-oracle verification suite on C=N^2 (all queries executed via check_prime_bridge.py)"
    ]
    results: List[QuadraticRunResult] = []
    rng = random.Random(16180339)

    # T1. N=20, C=400 (3!|C, b<=4, P=[2]), M=60, Q=[2,3,5,7] (prod=210 > 180=3M), all t=0,M,2M
    # Exact witnesses at all 3 targets: (0,0,0)=0, (0,20,40)=60, (40,40,40)=120.
    x_t1 = [0, 0, 0, 20, 40, 40, 40] + [1 + 4 * (k % 13) for k in range(13)]
    for strict in (False, True):
        rs = run_all_three_targets(
            "tagged_N20_C400", x_t1, 60, strict, pool_P=[2], Q=[2, 3, 5, 7], use_tagged_oracle=True
        )
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    # T2. N=21, C=441 (3|C, b<=4, P=[2]), M=68, Q=[2,3,5,7] (prod=210 > 204=3M), all t=0,M,2M
    # Exact witnesses: (0,0,0)=0, (0,24,44)=68.
    x_t2 = [0, 0, 0, 24, 44] + [1 + 4 * (k % 16) for k in range(16)]
    for strict in (False, True):
        rs = run_all_three_targets(
            "tagged_N21_C441_div3", x_t2, 68, strict, pool_P=[2], Q=[2, 3, 5, 7], use_tagged_oracle=True
        )
        results.extend(rs)
        lines.extend(format_run_line(r) for r in rs)

    # T3. Full end-to-end TAGGED 2-round retry on C=N^2!
    # N=30, C=900 (3|C, b<=10), P=[2,3], M=65, t=0, Q=[2,3,5,7] (prod=210 > 195=3M).
    # Group A (25 rows): values == 1 (mod 12) in [1, 13, 25, 37, 49, 61].
    # Group B (5 rows): [0, 0, 0, 28, 60] (all 0 mod 4; 28=4*7 [1 mod 3], 60=4*3*5 [6 mod 9]).
    # Round 1 picks b1=4 (discards all 27 rows outside {0,1,2}, leaves rows 0,1,2 unresolved).
    # Round 2 recalculates greedy b2=9 on remaining rows {0,1,2} (kills 28 and 60 -> F=0, all certified!).
    vals_a = [1, 13, 25, 37, 49, 61]
    x_t3 = [0, 0, 0, 28, 60] + [vals_a[k % len(vals_a)] for k in range(25)]
    for strict in (False, True):
        r_t3 = run_quadratic_masked_reduction(
            name="tagged_retry2_N30_C900_t0",
            x=x_t3,
            M=65,
            t=0,
            strict=strict,
            pool_P=[2, 3],
            Q=[2, 3, 5, 7],
            use_tagged_oracle=True,
        )
        assert len(r_t3.rounds) == 2
        assert r_t3.rounds[0].b_final == 4 and r_t3.rounds[0].remaining_count == 3
        assert r_t3.rounds[1].b_final == 9 and r_t3.rounds[1].remaining_count == 0
        results.append(r_t3)
        lines.append(format_run_line(r_t3))

    return lines, results


# ---------------------------------------------------------------------------
# Section 4: Negative Controls (test-prime set Q too small + budget check)
# ---------------------------------------------------------------------------

def run_negative_controls() -> List[str]:
    lines = ["4. Negative controls (test-prime set Q too small causing false certification, plus recovery & budget check)"]

    # Neg-1: Q=[2, 3] (prod=6 << 3M=24000) on N=20, C=400, M=N^3=8000, t=0.
    # x_0=x_1=x_2=48 (0 mod 4, 3*48 = 144 = 2^4 * 3^2), rest == 1 (mod 4).
    # After greedy b=4, surviving false triples all have residual d = 144.
    # Both p=2 and p=3 divide 144, AND for p_i=2 both 2*2=4 and 2*3=6 divide 144 -> FALSE CERTIFICATION!
    x_neg1 = [48, 48, 48] + [1 + 4 * k for k in range(17)]
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        r_bad = run_quadratic_masked_reduction(
            name="neg1_smallQ23_N20_N3",
            x=x_neg1,
            M=20 ** 3,
            t=0,
            strict=strict,
            pool_P=[2],
            Q=[2, 3],
            use_tagged_oracle=True,  # Small Q=[2,3] -> also verified end-to-end via tagged C=N^2 oracle!
            expect_exact=False,
        )
        expected_fh = 6 if strict else 27
        assert (
            r_bad.converged
            and not r_bad.exact_match
            and r_bad.false_certifications == 3
            and r_bad.false_hits_after == expected_fh
            and r_bad.false_negatives == 0
        )
        # Recovery with prod(Q) > 3M
        Q_rec = smallest_prime_set_prod_gt(3 * (20 ** 3))
        r_rec = run_quadratic_masked_reduction(
            name="neg1_recovered_N20_N3",
            x=x_neg1,
            M=20 ** 3,
            t=0,
            strict=strict,
            pool_P=[2],
            Q=Q_rec,
            expect_exact=True,
        )
        assert r_rec.exact_match and r_rec.false_certifications == 0 and r_rec.false_hits_after == 0
        lines.append(
            f"  - neg1_smallQ23_N20_N3 [{mode}] (N=20, C=400, M=8000, d=144=2^4*3^2, tagged=True): "
            f"Q=[2,3] (prod=6<24000) -> FALSE CERTIFICATION on {r_bad.false_certifications} rows "
            f"(exact=False, FH={r_bad.false_hits_after}, FN=0, calls={r_bad.tagged_oracle_calls}); "
            f"recovery with Q={Q_rec} (prod={r_rec.q_prod}>24000) -> exact=True, fcert=0, FH=0."
        )

    # Neg-2: Larger insufficient Q=[2,3,5,7] (prod=210 < 3M=480000) on N=20, C=400, M=N^4=160000, t=0.
    # x_0=x_1=x_2=140 (0 mod 4, 3*140 = 420 = 2^2 * 3 * 5 * 7).
    # For p_i=2, all p_i*q in {4, 6, 10, 14} divide 420 -> FALSE CERTIFICATION!
    x_neg2 = [140, 140, 140] + [1 + 4 * k for k in range(17)]
    for strict in (False, True):
        mode = "strict" if strict else "reuse"
        r_bad2 = run_quadratic_masked_reduction(
            name="neg2_smallQ2357_N20_N4",
            x=x_neg2,
            M=20 ** 4,
            t=0,
            strict=strict,
            pool_P=[2],
            Q=[2, 3, 5, 7],
            expect_exact=False,
        )
        expected_fh = 6 if strict else 27
        assert (
            r_bad2.converged
            and not r_bad2.exact_match
            and r_bad2.false_certifications == 3
            and r_bad2.false_hits_after == expected_fh
            and r_bad2.false_negatives == 0
        )
        Q_rec2 = smallest_prime_set_prod_gt(3 * (20 ** 4))
        r_rec2 = run_quadratic_masked_reduction(
            name="neg2_recovered_N20_N4",
            x=x_neg2,
            M=20 ** 4,
            t=0,
            strict=strict,
            pool_P=[2],
            Q=Q_rec2,
            expect_exact=True,
        )
        assert r_rec2.exact_match and r_rec2.false_certifications == 0 and r_rec2.false_hits_after == 0
        lines.append(
            f"  - neg2_smallQ2357_N20_N4 [{mode}] (N=20, C=400, M=160000, d=420=2^2*3*5*7): "
            f"Q=[2,3,5,7] (prod=210<480000) -> FALSE CERTIFICATION on {r_bad2.false_certifications} rows "
            f"(exact=False, FH={r_bad2.false_hits_after}, FN=0); "
            f"recovery with Q={Q_rec2} (prod={r_rec2.q_prod}>480000) -> exact=True, fcert=0, FH=0."
        )

    # Neg-3: Exceeding quadratic budget 90*b <= N^2 corrupts tagged oracle (N=12, C=144, b=3: 30*b=90<=144 but 90*b=270>144)
    # Choose D = -48 = -C/3: b=3, y_sum = 3*3*3 = 27 (x_i%3=0, tag=3, h=7; x_j,x_k%3=0, tag=0) ->
    # A = t%3 + 3*c + 9*7 = t%3 + 3*c + 63; want 27 - A = -48 -> A = 75 -> t%3=0, c=4? No, c in {0,1,2}!
    # With c=2, t%3=0, h=7 -> A = 0 + 6 + 63 = 69, y_sum - A = 27 - 69 = -42.
    # For D = -48 = -C/3: need y_sum = 21 -> x_i%3=0, x_j%3=0, x_k%3=0 with tag_i=2? Tags are in {0,1,3}!
    # Try tag_i=1 (y_i=9), tag_j=tag_k=0 (y=0), x_i%3=2, x_j%3=2, x_k%3=2 -> y_sum = 15, h=5? Wait:
    # A = t%3 + 3*c + 9*h. With h=7 (tag_i=3, wanted=4 -> y_i=27), y_sum = 27 + (x_i%3+x_j%3+x_k%3).
    # Want (27 + r_sum) - (t%3 + 3*c + 63) = -48 -> r_sum - t%3 - 3*c = -12 -> impossible since r_sum>=0, t%3+3*c<=8.
    # Instead use h=8? No, max h=7. Use b=4, N=12, C=144 (30*4=120<=144, 90*4=360>144):
    # tag_i=3, h=7 -> y_i = 3*4*3 = 36, A = t%4 + 4*c + 12*7 = t%4 + 4*c + 84.
    # D = 36 - (t%4 + 4*c + 84) = -48 - t%4 - 4*c! Set t%4=0, c=0 -> D = -48 = -C/3 -> 3*D = -144 == 0 mod 144!
    # Pick p=3, u=0, v=1 -> x_i%3=1 (tag=3), x_j%3=2 (tag=0), (x_i+u+v)%3=2=t%3.
    # x_i%4=0 & x_i%3=1 -> x_i=4; x_j%4=0 & x_j%3=2 -> x_j=8; t%4=0 & t%3=2 -> t=8!
    C_viol = 144
    b_viol = 4
    x_viol = [4] + [8] * 11
    t_viol = 8
    loc_v_r = cpb.oracle_prime_bridge_counts(x_viol, t_viol, b_viol, 3, C_viol, strict=False)
    ref_v_r = cpb.brute_mod_pair_counts(x_viol, t_viol, b_viol, 3, strict=False)
    loc_v_s = cpb.oracle_prime_bridge_counts(x_viol, t_viol, b_viol, 3, C_viol, strict=True)
    ref_v_s = cpb.brute_mod_pair_counts(x_viol, t_viol, b_viol, 3, strict=True)
    assert loc_v_r != ref_v_r and loc_v_s != ref_v_s
    lines.append(
        f"  - neg3_budget_90b_gt_N2 (N=12, C=144, b=4: 30*b=120<=C but 90*b=360>C, p=3): "
        f"spurious wrap D=-48=-C/3 corrupts tagged oracle -> "
        f"reuse(oracle[0]={loc_v_r[0]} vs brute[0]={ref_v_r[0]}), "
        f"strict(oracle[0]={loc_v_s[0]} vs brute[0]={ref_v_s[0]})."
    )

    return lines


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    sec0 = run_self_checks()
    sec1, res1 = run_exact_reduction_suite()
    sec2, res2 = run_retry_suite()
    sec3, res3 = run_tagged_suite()
    sec4 = run_negative_controls()

    all_res = res1 + res2 + res3
    total_rounds = sum(len(r.rounds) for r in all_res)
    total_greedy_stages = sum(len(rd.greedy_stages) for r in all_res for rd in r.rounds)
    retry_runs = sum(1 for r in all_res if len(r.rounds) >= 2)
    max_rounds_seen = max((len(r.rounds) for r in all_res), default=0)
    max_greedy_ratio = max(
        (s.shrink_ratio for r in all_res for rd in r.rounds for s in rd.greedy_stages),
        default=0.0,
    )
    max_retry_ratio = max(
        (rd.retry_ratio for r in all_res for rd in r.rounds),
        default=0.0,
    )
    total_tagged_calls = sum(r.tagged_oracle_calls for r in all_res)

    header = [
        "Deterministic Exact Masked Count Reduction Test Report (N^3, N^4 -> N^2; check_quadratic.py)",
        "============================================================================================",
        "Status: PASS (all assertions passed, 0 mismatches, 0 false certifications on valid Q, 0 false negatives)",
        (
            f"Summary: valid_runs={len(all_res)} (retry_runs={retry_runs}, max_rounds={max_rounds_seen}, "
            f"tagged_runs={len(res3)}), total_rounds={total_rounds}, total_greedy_stages={total_greedy_stages}, "
            f"max_greedy_shrink_ratio={max_greedy_ratio:.4f} <= 1.0, "
            f"max_retry_bound_ratio={max_retry_ratio:.4f} <= 1.0, "
            f"tagged_suite_oracle_calls={total_tagged_calls}."
        ),
        (
            "Notes: Every valid run enforced b <= N^2/90, verified greedy shrinkage on active set S, "
            "verified exact IFF certification via p*q for all q in Q, verified retry bound "
            "|remaining|*#Q <= floor(log2(3M))*#false_triples_on_active(b), checked both reuse and strict policies, "
            "and verified tagged C=N^2 queries on the small suite via imported check_prime_bridge.py."
        ),
        "",
    ]

    report = "\n".join(header + sec0 + [""] + sec1 + [""] + sec2 + [""] + sec3 + [""] + sec4) + "\n"
    sys.stdout.write(report)


if __name__ == "__main__":
    main()
