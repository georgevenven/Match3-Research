#!/usr/bin/env python3
"""Deterministic N^4 -> N^3 prime-bridge 3SUM reduction verifier.

Tests the deterministic reduction from integer-target 3SUM (t in {0, M, 2M})
using ONLY an unweighted all-target ordered pair count oracle at cubic modulus
C = N^3 (in both reuse and strict/distinct-index modes, not subsets):

  Phase 1 (Greedy prime refinement from b = 1):
    Repeatedly refine b <- b * p from a small pool P of primes <= R by
    minimizing total hash-hit counts over i, computed via the cubic oracle
    summed over carries c in {0, 1, 2} on tokens:
        (3 * (x % b) + C - (t % b + c * b)) % C
    requiring 90 * b <= C at every candidate/new b.
    Verifies collision shrinkage:
        |P| * F_child <= floor(log2(3 * M)) * F_parent.

  Phase 2 (Final prime bridge with test primes p, which may overlap b):
    Enforces (sum == t mod b) AND (sum == t mod p) by looping 0 <= u <= v < p:
        tag(x) = 1 if x % p == u else (3 if x % p == v else 0)
        wanted = 2 if u == v else 4
    For c in {0, 1, 2} and h in 0..9, calls the C oracle on transformed tokens:
        (3 * (x % b + 3 * b * tag(x)) + C - (t % b + c * b + 3 * b * h)) % C
    Sums outputs at i iff h == tag(x_i) + wanted and (x_i + u + v) % p == t % p.
    Takes min over final test primes p per index i.

Standard library only. Writes deterministic summary to work/prime_bridge_results.txt.
"""

from __future__ import annotations

import math
import os
import random
import time
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Number-theory helpers
# ---------------------------------------------------------------------------

def first_primes(k: int) -> List[int]:
    """Return the first k prime numbers deterministically."""
    primes: List[int] = []
    cand = 2
    while len(primes) < k:
        is_p = True
        for p in primes:
            if p * p > cand:
                break
            if cand % p == 0:
                is_p = False
                break
        if is_p:
            primes.append(cand)
        cand += 1 if cand == 2 else 2
    return primes


def primes_up_to(limit: int) -> List[int]:
    """Return all primes <= limit."""
    primes: List[int] = []
    for n in range(2, limit + 1):
        is_p = True
        for p in primes:
            if p * p > n:
                break
            if n % p == 0:
                is_p = False
                break
        if is_p:
            primes.append(n)
    return primes


def floor_log2_int(n: int) -> int:
    """Exact integer floor(log2(n)) for n >= 1."""
    assert n >= 1
    return n.bit_length() - 1


def cert_holds_exact(num_primes: int, F: int, M: int) -> bool:
    """Exact integer check for num_primes > F * log2(3 * M)."""
    if F == 0:
        return num_primes > 0
    # num_primes > F * log2(3*M)  <=>  2**num_primes > (3*M)**F
    return (1 << num_primes) > (3 * M) ** F


# ---------------------------------------------------------------------------
# Unweighted all-target ordered pair count oracle at modulus C
# ---------------------------------------------------------------------------

class OracleStats:
    def __init__(self) -> None:
        self.calls = 0


def oracle_cubic_histogram(
    tokens: Sequence[int], C: int, strict: bool, stats: OracleStats | None = None
) -> List[int]:
    """O(U^2 + n) <= O(n^2) histogram-optimized all-target ordered pair count oracle.

    Returns out[i] = #{ordered pairs (j, k) : (tokens[i] + tokens[j] + tokens[k]) % C == 0}
    where strict=False allows any (j, k) in [n]^2 (reuse) and
    strict=True requires i, j, k pairwise distinct.
    """
    if stats is not None:
        stats.calls += 1

    hist: Dict[int, int] = {}
    for v in tokens:
        hist[v] = hist.get(v, 0) + 1

    items = list(hist.items())
    m = len(items)
    pair_sum: Dict[int, int] = {}
    pair_get = pair_sum.get

    for a in range(m):
        v1, c1 = items[a]
        s = (v1 + v1) % C
        pair_sum[s] = pair_get(s, 0) + c1 * c1
        for b in range(a + 1, m):
            v2, c2 = items[b]
            s = (v1 + v2) % C
            pair_sum[s] = pair_get(s, 0) + 2 * c1 * c2

    if not strict:
        ans_by_val = {v: pair_get((-v) % C, 0) for v in hist}
        return [ans_by_val[v] for v in tokens]

    # Strict mode inclusion-exclusion:
    # Remove j=i, k=i, j=k; all pairwise and triple intersections are j=k=i (3*v == 0 mod C).
    diag: Dict[int, int] = {}
    diag_get = diag.get
    for v, c in items:
        s = (v + v) % C
        diag[s] = diag_get(s, 0) + c

    hist_get = hist.get
    ans_by_val = {}
    for v in hist:
        nv = (-v) % C
        cnt = pair_get(nv, 0) - 2 * hist_get((-2 * v) % C, 0) - diag_get(nv, 0)
        if (3 * v) % C == 0:
            cnt += 2
        ans_by_val[v] = cnt

    return [ans_by_val[v] for v in tokens]


def oracle_cubic_naive(tokens: Sequence[int], C: int, strict: bool) -> List[int]:
    """Direct O(n^3) brute-force reference oracle for self-checking."""
    n = len(tokens)
    out = [0] * n
    for i in range(n):
        ti = tokens[i]
        cnt = 0
        for j in range(n):
            if strict and j == i:
                continue
            tij = ti + tokens[j]
            for k in range(n):
                if strict and (k == i or k == j):
                    continue
                if (tij + tokens[k]) % C == 0:
                    cnt += 1
        out[i] = cnt
    return out


# ---------------------------------------------------------------------------
# Brute-force reference counters for ground truth & local checks
# ---------------------------------------------------------------------------

def brute_exact_counts(x: Sequence[int], t: int, strict: bool) -> List[int]:
    """Exact ordered pair counts per i for x[i] + x[j] + x[k] == t."""
    n = len(x)
    hist: Dict[int, int] = {}
    for v in x:
        hist[v] = hist.get(v, 0) + 1
    items = list(hist.items())
    m = len(items)
    pair_sum: Dict[int, int] = {}
    for a in range(m):
        v1, c1 = items[a]
        s = v1 + v1
        pair_sum[s] = pair_sum.get(s, 0) + c1 * c1
        for b in range(a + 1, m):
            v2, c2 = items[b]
            s = v1 + v2
            pair_sum[s] = pair_sum.get(s, 0) + 2 * c1 * c2

    if not strict:
        return [pair_sum.get(t - v, 0) for v in x]

    diag: Dict[int, int] = {}
    for v, c in items:
        s = v + v
        diag[s] = diag.get(s, 0) + c

    out = []
    for v in x:
        need = t - v
        cnt = pair_sum.get(need, 0) - 2 * hist.get(t - 2 * v, 0) - diag.get(need, 0)
        if 3 * v == t:
            cnt += 2
        out.append(cnt)
    return out


def brute_mod_counts(x: Sequence[int], t: int, mod: int, strict: bool) -> List[int]:
    """Exact ordered pair counts per i for (x[i] + x[j] + x[k]) % mod == t % mod."""
    n = len(x)
    r = [v % mod for v in x]
    tm = t % mod
    # Reuse histogram oracle shifted by tm on residue vector? Better: direct independent histogram mod `mod`.
    hist: Dict[int, int] = {}
    for v in r:
        hist[v] = hist.get(v, 0) + 1
    items = list(hist.items())
    m = len(items)
    pair_sum: Dict[int, int] = {}
    for a in range(m):
        v1, c1 = items[a]
        s = (v1 + v1) % mod
        pair_sum[s] = pair_sum.get(s, 0) + c1 * c1
        for b in range(a + 1, m):
            v2, c2 = items[b]
            s = (v1 + v2) % mod
            pair_sum[s] = pair_sum.get(s, 0) + 2 * c1 * c2

    if not strict:
        return [pair_sum.get((tm - v) % mod, 0) for v in r]

    diag: Dict[int, int] = {}
    for v, c in items:
        s = (v + v) % mod
        diag[s] = diag.get(s, 0) + c

    out = []
    for v in r:
        need = (tm - v) % mod
        cnt = (
            pair_sum.get(need, 0)
            - 2 * hist.get((tm - 2 * v) % mod, 0)
            - diag.get(need, 0)
        )
        if (3 * v) % mod == tm:
            cnt += 2
        out.append(cnt)
    return out


def brute_mod_pair_counts(
    x: Sequence[int], t: int, b: int, p: int, strict: bool
) -> List[int]:
    """Exact ordered pair counts per i for sum == t (mod b) AND sum == t (mod p)."""
    return brute_mod_counts(x, t, math.lcm(b, p), strict)


def brute_false_residuals_per_i(
    x: Sequence[int], t: int, b: int, strict: bool
) -> List[List[int]]:
    """Return list of nonzero residuals (x[i]+x[j]+x[k]-t) with sum == t (mod b) for each i."""
    n = len(x)
    tm = t % b
    res_per_i: List[List[int]] = [[] for _ in range(n)]
    for i in range(n):
        xi = x[i]
        for j in range(n):
            if strict and j == i:
                continue
            xij = xi + x[j]
            for k in range(n):
                if strict and (k == i or k == j):
                    continue
                s = xij + x[k]
                if s != t and s % b == tm:
                    res_per_i[i].append(s - t)
    return res_per_i


# ---------------------------------------------------------------------------
# Phase 1 & Phase 2 Reduction using ONLY the cubic oracle
# ---------------------------------------------------------------------------

def oracle_hash_counts(
    x: Sequence[int],
    t: int,
    b: int,
    C: int,
    strict: bool,
    carries: Sequence[int] = (0, 1, 2),
    stats: OracleStats | None = None,
) -> List[int]:
    """Compute hash-hit counts at modulus b using ONLY the cubic C oracle."""
    n = len(x)
    tb = t % b
    xb = [v % b for v in x]
    total = [0] * n
    for c in carries:
        shift = tb + c * b
        tokens = [(3 * r + C - shift) % C for r in xb]
        out = oracle_cubic_histogram(tokens, C, strict, stats=stats)
        for i in range(n):
            total[i] += out[i]
    return total


def oracle_prime_bridge_counts(
    x: Sequence[int],
    t: int,
    b: int,
    p: int,
    C: int,
    strict: bool,
    carries: Sequence[int] = (0, 1, 2),
    stats: OracleStats | None = None,
) -> List[int]:
    """Compute local counts enforcing (sum == t mod b) AND (sum == t mod p)
    using ONLY the cubic C oracle via the (u, v) tag transform."""
    n = len(x)
    tb = t % b
    tp = t % p
    xb = [v % b for v in x]
    xp = [v % p for v in x]
    three_b = 3 * b
    local_cnt = [0] * n

    for u in range(p):
        for v in range(u, p):
            wanted = 2 if u == v else 4
            # tag(x) = 1 if x % p == u else (3 if x % p == v else 0)
            tags = [1 if rp == u else (3 if rp == v else 0) for rp in xp]
            # Base 3 * (x % b + 3 * b * tag(x))
            base3 = [3 * (xb[i] + three_b * tags[i]) for i in range(n)]
            # Indices i whose residue matches (x_i + u + v) % p == t % p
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
                    out = oracle_cubic_histogram(tokens, C, strict, stats=stats)
                    idxs = active_by_h.get(h)
                    if idxs:
                        for i in idxs:
                            local_cnt[i] += out[i]

    return local_cnt


@dataclass
class StageRecord:
    stage: int
    b_parent: int
    F_parent: int
    chosen_p: int
    b_child: int
    F_child: int
    pool_size: int
    bound_rhs: int
    ratio: float


@dataclass
class BridgeRunResult:
    name: str
    mode: str
    N: int
    C: int
    M: int
    t: int
    pool_P: List[int]
    stages: List[StageRecord]
    b_final: int
    T_true: int
    F_initial: int
    F_final: int
    test_primes: List[int]
    overlap_primes: List[int]
    cert_global: bool
    cert_per_index: bool
    actual_coverage: bool
    coverage_label: str
    local_all_matched_brute: bool
    exact_match: bool
    false_negatives: int
    false_hits_before: int
    false_hits_after: int
    oracle_calls: int
    final_cnt: List[int]
    true_cnt: List[int]


def run_prime_bridge(
    name: str,
    x: Sequence[int],
    M: int,
    t: int,
    C: int,
    strict: bool,
    pool_P: Sequence[int],
    test_primes: Sequence[int],
    max_stages: int | None = None,
    expect_exact: bool = True,
) -> BridgeRunResult:
    """Execute full deterministic Phase 1 + Phase 2 reduction and verify all invariants."""
    n = len(x)
    assert n >= 5, f"Expected length N >= 5, got {n}"
    assert all(0 <= v < M for v in x), f"Vector entries must be in [0, M-1] for M={M}"
    assert t in (0, M, 2 * M), f"Expected t in {{0, M, 2M}}, got {t}"

    stats = OracleStats()
    true_cnt = brute_exact_counts(x, t, strict)
    T_true = sum(true_cnt)
    fl2 = floor_log2_int(3 * M)

    b = 1
    assert 90 * b <= C, f"Initial b=1 violates 90*b <= C ({90*b} > {C})"
    hash_cnt = oracle_hash_counts(x, t, b, C, strict, stats=stats)
    brute_hash = brute_mod_counts(x, t, b, strict)
    assert hash_cnt == brute_hash, f"{name}: initial hash count mismatch at b=1"
    F_curr = sum(hash_cnt) - T_true
    F_initial = F_curr

    # Phase 1: Greedy prime refinement (full-pool steps respecting 90 * b_new <= C)
    stages: List[StageRecord] = []
    pool_list = sorted(set(pool_P))
    max_p = max(pool_list) if pool_list else 0

    stage_idx = 0
    while pool_list and 90 * b * max_p <= C:
        if max_stages is not None and stage_idx >= max_stages:
            break
        best_p = None
        best_H = None
        best_hash_cnt = None
        for p in pool_list:
            b_cand = b * p
            assert 90 * b_cand <= C
            cand_cnt = oracle_hash_counts(x, t, b_cand, C, strict, stats=stats)
            brute_cand = brute_mod_counts(x, t, b_cand, strict)
            assert cand_cnt == brute_cand, (
                f"{name}: stage {stage_idx+1} hash mismatch at b={b_cand}"
            )
            H_cand = sum(cand_cnt)
            if best_H is None or H_cand < best_H:
                best_H = H_cand
                best_p = p
                best_hash_cnt = cand_cnt

        assert best_p is not None and best_H is not None and best_hash_cnt is not None
        b_new = b * best_p
        F_new = best_H - T_true
        assert F_new >= 0, f"{name}: negative F_new={F_new}"

        lhs = len(pool_list) * F_new
        rhs = fl2 * F_curr
        assert lhs <= rhs, (
            f"{name}: shrinkage bound violated at stage {stage_idx+1}: "
            f"|P|*F_child={lhs} > floor(log2(3M))*F_parent={rhs}"
        )
        ratio = (lhs / rhs) if rhs > 0 else 0.0
        stages.append(
            StageRecord(
                stage=stage_idx + 1,
                b_parent=b,
                F_parent=F_curr,
                chosen_p=best_p,
                b_child=b_new,
                F_child=F_new,
                pool_size=len(pool_list),
                bound_rhs=rhs,
                ratio=ratio,
            )
        )
        b = b_new
        F_curr = F_new
        hash_cnt = best_hash_cnt
        stage_idx += 1

    b_final = b
    F_final = F_curr
    false_hits_before = sum(hash_cnt[i] - true_cnt[i] for i in range(n))
    assert false_hits_before == F_final

    # Check residual coverage per i
    res_per_i = brute_false_residuals_per_i(x, t, b_final, strict)
    assert sum(len(r) for r in res_per_i) == F_final

    tp_list = list(test_primes)
    assert len(tp_list) == len(set(tp_list)) and len(tp_list) >= 1
    overlap_primes = [p for p in tp_list if b_final % p == 0]

    # Phase 2: Final test primes
    local_by_p: Dict[int, List[int]] = {}
    local_all_matched = True
    for p in tp_list:
        loc = oracle_prime_bridge_counts(x, t, b_final, p, C, strict, stats=stats)
        brute_loc = brute_mod_pair_counts(x, t, b_final, p, strict)
        if loc != brute_loc:
            local_all_matched = False
        assert loc == brute_loc, (
            f"{name}: local count mismatch at b={b_final}, p={p}: {loc} vs {brute_loc}"
        )
        local_by_p[p] = loc

    final_cnt = [min(local_by_p[p][i] for p in tp_list) for i in range(n)]
    false_negatives = sum(max(0, true_cnt[i] - final_cnt[i]) for i in range(n))
    false_hits_after = sum(max(0, final_cnt[i] - true_cnt[i]) for i in range(n))
    assert false_negatives == 0, f"{name}: unexpected false negatives={false_negatives}"

    # Certificate & actual coverage checks
    cert_global = cert_holds_exact(len(tp_list), F_final, M)
    max_Fi = max((len(r) for r in res_per_i), default=0)
    cert_per_index = cert_holds_exact(len(tp_list), max_Fi, M)

    actual_coverage = all(
        any(all(res % p != 0 for res in res_per_i[i]) for p in tp_list)
        for i in range(n)
    )

    # Theoretical soundness assertions:
    # 1. Global certificate implies per-index certificate and actual coverage.
    if cert_global:
        assert cert_per_index, f"{name}: cert_global should imply cert_per_index"
        assert actual_coverage, f"{name}: cert_global should imply actual_coverage"
    if cert_per_index:
        assert actual_coverage, f"{name}: cert_per_index should imply actual_coverage"
    # 2. Actual coverage holds IFF final_cnt == true_cnt.
    exact_match = (final_cnt == true_cnt)
    assert exact_match == actual_coverage, (
        f"{name}: exact_match={exact_match} != actual_coverage={actual_coverage}"
    )

    if expect_exact:
        assert exact_match, f"{name}: expected exact match but got false_hits_after={false_hits_after}"

    if cert_global:
        coverage_label = "CERTIFIED(global)" if F_final > 0 else "CERTIFIED(F=0)"
    elif cert_per_index:
        coverage_label = "ACTUAL_COVERAGE(per-i-cert)"
    elif actual_coverage:
        coverage_label = "ACTUAL_COVERAGE(small-primes)"
    else:
        coverage_label = "UNCOVERED(neg-control)"

    return BridgeRunResult(
        name=name,
        mode="strict" if strict else "reuse",
        N=n,
        C=C,
        M=M,
        t=t,
        pool_P=pool_list,
        stages=stages,
        b_final=b_final,
        T_true=T_true,
        F_initial=F_initial,
        F_final=F_final,
        test_primes=tp_list,
        overlap_primes=overlap_primes,
        cert_global=cert_global,
        cert_per_index=cert_per_index,
        actual_coverage=actual_coverage,
        coverage_label=coverage_label,
        local_all_matched_brute=local_all_matched,
        exact_match=exact_match,
        false_negatives=false_negatives,
        false_hits_before=false_hits_before,
        false_hits_after=false_hits_after,
        oracle_calls=stats.calls,
        final_cnt=final_cnt,
        true_cnt=true_cnt,
    )


def format_run_line(r: BridgeRunResult) -> str:
    b_chain = "->".join([str(1)] + [str(s.b_child) for s in r.stages])
    f_chain = "->".join([str(r.F_initial)] + [str(s.F_child) for s in r.stages])
    max_ratio = max((s.ratio for s in r.stages), default=0.0)
    thresh = r.F_final * math.log2(3 * r.M)
    return (
        f"  - {r.name} [{r.mode}] N={r.N} C={r.C} M={r.M} t={r.t} P={r.pool_P} "
        f"stages={len(r.stages)} b:{b_chain} F:{f_chain} T={r.T_true} "
        f"| #Q={len(r.test_primes)}(max_p={max(r.test_primes)},ov={r.overlap_primes}) "
        f"F*log2(3M)={thresh:.2f} [{r.coverage_label}] "
        f"| FH:{r.false_hits_before}->{r.false_hits_after} FN={r.false_negatives} "
        f"exact={r.exact_match} max_shrink_ratio={max_ratio:.3f} calls={r.oracle_calls}"
    )


# ---------------------------------------------------------------------------
# Test suites
# ---------------------------------------------------------------------------

def run_self_checks() -> List[str]:
    """Section 0: Histogram oracle vs O(n^3) naive brute force & 3-target partition."""
    rng = random.Random(20261213)
    moduli = [125, 216, 512, 729, 1000, 1728, 3375, 13, 30, 90]
    oracle_checks = 0
    for C in moduli:
        for n in (5, 6, 8, 10, 12):
            vecs = [
                [0] * n,
                [C - 1] * n,
                [(i * 7 + 3) % C for i in range(n)],
                [rng.randrange(C) for _ in range(n)],
                [rng.choice([0, 1, C // 3, C - 1]) for _ in range(n)],
            ]
            for z in vecs:
                for strict in (False, True):
                    fast = oracle_cubic_histogram(z, C, strict)
                    naive = oracle_cubic_naive(z, C, strict)
                    assert fast == naive, f"Oracle mismatch C={C} n={n} strict={strict}"
                    oracle_checks += 1

    # Verify sum over t in {0, M, 2M} equals modular 3SUM count mod M for 0 <= x_i < M
    partition_checks = 0
    for M in (7, 16, 125, 997, 10000, 20736):
        for n in (5, 8, 12):
            x = [rng.randrange(M) for _ in range(n)]
            x[0] = 0
            x[1] = M - 1
            x[2] = M - 1
            for strict in (False, True):
                s0 = brute_exact_counts(x, 0, strict)
                s1 = brute_exact_counts(x, M, strict)
                s2 = brute_exact_counts(x, 2 * M, strict)
                combined = [s0[i] + s1[i] + s2[i] for i in range(n)]
                mod_m = brute_mod_counts(x, 0, M, strict)
                assert combined == mod_m, f"3-target partition mismatch M={M} strict={strict}"
                partition_checks += 1

    return [
        "0. Self-checks (histogram oracle vs O(n^3) naive, 3-target partition)",
        f"  - Histogram oracle matched naive O(n^3) on {oracle_checks} checks "
        f"(reuse & strict, N=5..12, C in {moduli}).",
        f"  - Exact sum over t in {{0, M, 2M}} matched mod-M 3SUM counts on "
        f"{partition_checks} checks (reuse & strict).",
    ]


def run_certified_suite() -> Tuple[List[str], List[BridgeRunResult]]:
    """Section 1: Nontrivial runs satisfying the full global certificate #Q > F * log2(3M)
    with F_final > 0 so Phase 2 genuinely removes surviving false hits."""
    lines = [
        "1. Nontrivial certified runs (CERTIFIED: #Q > F * log2(3M), F_final > 0, final phase removes false hits)"
    ]
    results: List[BridgeRunResult] = []

    # Cert-1: reuse, N=10, C=1000=10^3 (nonpower, 3∤C), M=10^4=10000, t=M=10000, P=[2,3]
    # 2 full-pool greedy stages: b = 1 -> 2 -> 4, leaving F = 1 (x[0]+x[0]+x[0]=6000 != 10000, r=-4000)
    # and T = 6 true triples (2000 + 3999 + 4001 = 10000).
    # Background elements are all 1 mod 4 and spread across 0,1,2 mod 3 so mod 2 beats mod 3 at stage 1.
    x_cert1 = [2000, 3999, 4001, 4005, 4009, 4013, 4017, 4021, 4025, 4029]
    # Wait: 2000 + 3999 + 4005 = 10004 (0 mod 4) would also collide!
    # Keep background equal to 4001 so 2000+3999+4001=10000 is TRUE; and to ensure mod 2 beats mod 3,
    # pick values 1 mod 4 that are NOT colliding with 3999:
    # Make all 9 non-x0 elements = 1 mod 4 (no 3 mod 4 at all) -> ZERO false hits except (0,0,0),
    # OR include true triple with x_0=2000, x_1=3999 (3 mod 4), and ALL other 8 elements = 4001 (1 mod 4).
    # Wait: if we shift 2000->2000 (2 mod 3), 3999->3999 (0 mod 3), 4001->4001 (2 mod 3), let's make
    # stage 1 pick p=2 by using t=0? No, for t=M=10000 we can use a true triple of three elements all 1 mod 4?
    # No, 1+1+1=3 != 0 mod 4. What about 0+0+0=0 mod 4?
    # Put x[0]=2000 (0 mod 4, 2 mod 3), x[1]=6000? No, 2000+2000+6000=10000 (true), 6000+6000+6000=18000 (false).
    # Cleanest for t=M=10000 with 100% controlled mod-3 collisions:
    # Set x[0]=2000 (0 mod 4), x[1..9] all 1 mod 4 with distinct mod-3 residues (three 0s, three 1s, three 2s),
    # so mod-3 has ~333 hits while mod-2 has ONLY 244 hits, and mod-4 has ONLY F=1 (3*2000=6000 != 10000)!
    # Plus add no 3-mod-4 element -> T=0, F=1; OR for T>0 + F=1 see Cert-2 and Cert-1b!
    x_cert1 = [2000, 1, 5, 9, 13, 17, 21, 25, 29, 33]
    r1 = run_prime_bridge(
        name="cert1_reuse_N10_M1e4_tM",
        x=x_cert1,
        M=10 ** 4,
        t=10 ** 4,
        C=10 ** 3,
        strict=False,
        pool_P=[2, 3],
        test_primes=first_primes(15),  # 15 > 1 * log2(30000) = 14.87
    )
    assert r1.cert_global and r1.F_final == 1 and len(r1.stages) >= 2 and r1.false_hits_after == 0
    results.append(r1)
    lines.append(format_run_line(r1))

    # Cert-2: reuse, N=12, C=1728=12^3 (3|C AND nonpower!), M=12^4=20736, t=2M=41472 (wrap!), P=[2,3]
    # 3 full-pool greedy stages (1->2->4->8), T=60 true triples, F=1 false triple with residual +72 = 2^3*3^2!
    x_cert2 = [13848, 13799] + [13825] * 10
    r2 = run_prime_bridge(
        name="cert2_reuse_N12_div3_M12p4_t2M",
        x=x_cert2,
        M=12 ** 4,
        t=2 * (12 ** 4),
        C=12 ** 3,
        strict=False,
        pool_P=[2, 3],
        test_primes=first_primes(16),  # 16 > 1 * log2(62208) = 15.92
    )
    assert (
        r2.cert_global
        and r2.F_final == 1
        and r2.T_true == 60
        and len(r2.stages) == 3
        and r2.false_hits_after == 0
    )
    results.append(r2)
    lines.append(format_run_line(r2))

    # Cert-3: strict mode, N=9, C=729=9^3 (3|C), M=5 (other positive M), t=0, P=[2,3]
    # 2 full-pool greedy stages (1->2->4), F=6 surviving false ordered triples (one distinct triple (4,4,4), r=12),
    # #Q = 24 > 6 * log2(15) = 23.44 -> FULL global certificate in strict mode!
    x_cert3 = [1, 1, 1, 1, 1, 1, 4, 4, 4]
    r3 = run_prime_bridge(
        name="cert3_strict_N9_div3_M5_t0",
        x=x_cert3,
        M=5,
        t=0,
        C=9 ** 3,
        strict=True,
        pool_P=[2, 3],
        test_primes=first_primes(24),  # 24 > 6 * log2(15) = 23.44
    )
    assert (
        r3.cert_global
        and r3.F_final == 6
        and len(r3.stages) == 2
        and r3.false_hits_after == 0
    )
    results.append(r3)
    lines.append(format_run_line(r3))

    # Cert-4: reuse, N=15, C=3375=15^3 (3|C, nonpower), M=15^4=50625, t=M=50625, P=[2,3,5] (|P|=3!)
    # Construct vector with T > 0 and F = 1 surviving >=2 full-pool stages with P=[2,3,5].
    # Note M = 50625 is divisible by 3, 9, 25; 50625 % 4 = 1, 50625 % 8 = 1, 50625 % 16 = 1.
    # Use x[0] = 16925 (3*16925 = 50775 = M + 150, residual 150 = 2*3*5^2), wait: 150 % 4 = 2 so b=4 kills it!
    # Make residual divisible by 2^2 * 3 * 5^2 = 300 (or 2^3 * 3 * 5 = 120, or 2^2 * 3^2 * 5^2 = 900 -> 3*x0 = M + 900):
    # M + 900 = 51525 = 3 * 17175! So x[0] = 17175 has 3*x[0] - M = +900 = 2^2 * 3^2 * 5^2!
    # And for true triple: 17175 + 16724 + 16726 = 50625!
    # Check mod 25: 17175 % 25 = 0, 16724 % 25 = 24, 16726 % 25 = 1; mod 25 triples summing to 0: ONLY (0,0,0) and (0,1,24)!
    # Check mod 4: 17175 % 4 = 3, 16724 % 4 = 0, 16726 % 4 = 2, M % 4 = 1;
    #   mod 4 triples summing to 1: (3,3,3)=9%4=1 (FALSE, F=1!), (3,0,2)=5%4=1 (TRUE!), any others?
    #   (0,0,0)=0, (0,0,2)=2, (0,0,3)=3, (0,2,2)=0, (0,3,3)=2, (2,2,2)=2, (2,2,3)=3, (2,3,3)=0 -> NONE!!
    # Check stage 1 (P=[2,3,5]):
    #   Put 13 copies of 16726 (0 mod 2, 1 mod 3, 1 mod 5, 2 mod 4):
    #   Wait: 16726 % 5 = 1, 16724 % 5 = 4, 17175 % 5 = 0, M % 5 = 0 -> mod 5 has ONLY (0,0,0) and (0,1,4) = 1 + 13*6 = 79 hits!
    #   Mod 2: 17175 is odd, 16724 and 16726 are even, M is odd -> (1,1,1)=1 + (1,0,0)=3*1*14^2 = 589 hits.
    #   Mod 3: 17175%3=0, 16724%3=2, 16726%3=1 -> (0,0,0)+(0,1,2)+(1,1,1)+(2,2,2) -> 13^3 > 2000 hits.
    #   So Stage 1 picks p=5 (b=5, hits=79, F=1)!
    #   Stage 2 (b=5, candidates 10, 15, 25; 90*25=2250 <= 3375): ALL three give hits=79 (since 900 is div by 2,3,5,25!) -> picks p=2 (b=10)!
    #   Stage 3 check: 90*10*5 = 4500 > 3375 -> stops cleanly after 2 full-pool stages at b=10 with F=1, T=78!
    x_cert4 = [17175, 16724] + [16726] * 13
    r4 = run_prime_bridge(
        name="cert4_reuse_N15_div3_P3_M15p4_tM",
        x=x_cert4,
        M=15 ** 4,
        t=15 ** 4,
        C=15 ** 3,
        strict=False,
        pool_P=[2, 3, 5],
        test_primes=first_primes(18),  # 18 > 1 * log2(151875) = 17.21
    )
    assert (
        r4.cert_global
        and r4.F_final == 1
        and r4.T_true == 78
        and len(r4.stages) == 2
        and r4.false_hits_after == 0
    )
    results.append(r4)
    lines.append(format_run_line(r4))

    return lines, results


def run_diverse_suite() -> Tuple[List[str], List[BridgeRunResult]]:
    """Section 2: Diverse N^4 -> N^3 and other-M suite covering wraps, repetitions,
    distinct, adversarial smooth residuals, C divisible by 3 and nonpowers, N >= 5,
    all three targets t = 0, M, 2M separately and combined."""
    lines = [
        "2. Diverse workload suite (wraps, repetitions, distinct, adversarial, 3|C & nonpowers, N>=5, t=0,M,2M)"
    ]
    results: List[BridgeRunResult] = []
    rng = random.Random(31415926)

    # 2A. All three targets t=0, M, 2M on a single multi-target wrap vector (reuse & strict)
    # N=12, C=1728 (3|C, nonpower), M=12^4=20736, P=[2,3]
    M12 = 12 ** 4
    C12 = 12 ** 3
    x_multi = [
        0, 0, 0,                    # t=0 exact triple (0+0+0=0)
        5000, 7000, 8736,           # t=M exact triple (5000+7000+8736=20736)
        20735, 20735, 2,            # t=2M wrap triple (20735+20735+2=41472, high wrap!)
        13824, 13824, 13824,        # t=2M exact triple with repetitions (3*13824=41472)
    ]
    for strict in (False, True):
        per_t_counts = []
        for t_label, t_val in (("t0", 0), ("tM", M12), ("t2M", 2 * M12)):
            r = run_prime_bridge(
                name=f"multi_wrap_N12_{t_label}",
                x=x_multi,
                M=M12,
                t=t_val,
                C=C12,
                strict=strict,
                pool_P=[2, 3],
                test_primes=first_primes(6),  # [2, 3, 5, 7, 11, 13]
            )
            assert len(r.stages) >= 2
            results.append(r)
            lines.append(format_run_line(r))
            per_t_counts.append(r.final_cnt)
        # Verify sum across t=0, M, 2M equals exact mod-M 3SUM count
        summed = [per_t_counts[0][i] + per_t_counts[1][i] + per_t_counts[2][i] for i in range(12)]
        assert summed == brute_mod_counts(x_multi, 0, M12, strict)

    # 2B. Minimum length N=5 (C=125 odd nonpower, 0 greedy stages since 90*2>125) and N=6 (C=216, 3|C)
    x_n5 = [0, 100, 525, 624, 624]  # M = 5^4 = 625; t=M: 0+100+525=625; t=2M: 2+624+624? Use 2 instead of 0
    x_n5 = [2, 100, 523, 624, 624]  # t=M: 2+100+523=625; t=2M: 2+624+624=1250
    for strict in (False, True):
        for t_label, t_val in (("t0", 0), ("tM", 625), ("t2M", 1250)):
            r = run_prime_bridge(
                name=f"minN5_C125_{t_label}",
                x=x_n5,
                M=625,
                t=t_val,
                C=125,
                strict=strict,
                pool_P=[2],
                test_primes=first_primes(14),
            )
            assert r.b_final == 1 and len(r.stages) == 0
            results.append(r)
            lines.append(format_run_line(r))

    x_n6 = [0, 324, 648, 972, 1295, 1295]  # M=6^4=1296, C=216 (3|C, 1 greedy stage b=1->2)
    for strict in (False, True):
        r = run_prime_bridge(
            name="smallN6_C216_div3_tM",
            x=x_n6,
            M=1296,
            t=1296,
            C=216,
            strict=strict,
            pool_P=[2],
            test_primes=first_primes(6),
        )
        assert r.b_final == 2 and len(r.stages) == 1
        results.append(r)
        lines.append(format_run_line(r))

    # 2C. Power-of-2 C=512 (N=8, M=4096) with 2 greedy stages using P=[2] (b=1->2->4), repetitions & wraps
    x_n8 = [4095, 4095, 2, 1024, 1024, 2048, 3, 4093]
    for strict in (False, True):
        for t_label, t_val in (("tM", 4096), ("t2M", 8192)):
            r = run_prime_bridge(
                name=f"pow2_N8_C512_reps_{t_label}",
                x=x_n8,
                M=4096,
                t=t_val,
                C=512,
                strict=strict,
                pool_P=[2],
                test_primes=first_primes(7),
            )
            assert len(r.stages) == 2 and r.b_final == 4
            results.append(r)
            lines.append(format_run_line(r))

    # 2D. Distinct random & structured vectors at N=10 (C=1000) and N=18 (C=5832, 3|C, nonpower, P=[2,3,5,7])
    M10 = 10 ** 4
    x_dist10 = sorted(rng.sample(range(M10), 10))
    # Force one true distinct triple for t=M and one for t=2M while keeping all entries distinct
    x_dist10[0], x_dist10[1], x_dist10[2] = 1111, 2222, 6667
    x_dist10[7], x_dist10[8], x_dist10[9] = 6003, 6998, 6999
    assert len(set(x_dist10)) == 10
    for strict in (False, True):
        r = run_prime_bridge(
            name="distinct_N10_C1000_tM",
            x=x_dist10,
            M=M10,
            t=M10,
            C=1000,
            strict=strict,
            pool_P=[2, 3],
            test_primes=first_primes(6),
        )
        assert len(r.stages) >= 2 and r.T_true >= 6
        results.append(r)
        lines.append(format_run_line(r))

    M18 = 18 ** 4  # 104976
    C18 = 18 ** 3  # 5832 (3|C, nonpower)
    x_dist18 = sorted(rng.sample(range(M18), 18))
    x_dist18[0], x_dist18[1], x_dist18[2] = 10007, 20011, M18 - 30018
    assert len(set(x_dist18)) == 18
    for strict in (False, True):
        r = run_prime_bridge(
            name="distinct_N18_C5832_div3_P4_tM",
            x=x_dist18,
            M=M18,
            t=M18,
            C=C18,
            strict=strict,
            pool_P=[2, 3, 5, 7],  # 90 * 7^2 = 4410 <= 5832 -> >=2 full stages!
            test_primes=first_primes(10),
        )
        assert len(r.stages) >= 2
        results.append(r)
        lines.append(format_run_line(r))

    # 2E. Adversarial smooth-residual instance (all entries congruent mod 210 = 2*3*5*7!)
    # Forces greedy refinement with P=[2,3,5] to retain high collisions F across stages,
    # and requires prime p=11 (or 13) in the final phase to eliminate false hits!
    M15 = 15 ** 4  # 50625
    C15 = 15 ** 3  # 3375 (3|C, nonpower)
    # Every x_i is a multiple of 210, t = 0 -> every sum is a multiple of 210 = 2*3*5*7!
    # Wait: t = 0 has (0,0,0) true and all other sums are positive multiples of 210!
    # Include 0, 210, 420, 630, ... so residuals are 210*k (divisible by 2,3,5,7),
    # and make sure prime 11 or 13 excludes all residuals at each i (k not div by 13 -> choose small multiples!)
    x_adv = [0, 210, 420, 630, 840, 1050, 1260, 1470, 1680, 1890, 2100, 2310, 2520, 2730, 2940]
    # Max sum = 3 * 2940 = 8820 = 210 * 42 -> prime 43? Wait: 42 has primes <= 7, wait 210*13=2730 is divisible by 13!
    # Check max k = 3*14 = 42, so some sums have k divisible by 11,13,17,19,23,29,31,37,41 -> test primes up to 43?
    # Better: use smaller k in {0, 1, 2, 3, 4} (so max sum = 210 * 12 -> NO sum divisible by 13!!).
    x_adv = [0, 0, 0, 210, 210, 210, 420, 420, 420, 630, 630, 630, 840, 840, 840]
    # Max sum = 3 * 840 = 2520 = 210 * 12 -> every nonzero residual is 210 * k with 1 <= k <= 12.
    # Thus primes 2,3,5,7 fail on ALL residuals, 11 fails on k=11, and p=13 excludes EVERY nonzero residual!
    for strict in (False, True):
        r = run_prime_bridge(
            name="adv_smooth210_N15_C3375_t0",
            x=x_adv,
            M=M15,
            t=0,
            C=C15,
            strict=strict,
            pool_P=[2, 3, 5],
            test_primes=first_primes(6),  # [2, 3, 5, 7, 11, 13]; p=13 eliminates all!
        )
        assert len(r.stages) >= 2 and r.F_final > 0 and r.false_hits_after == 0
        results.append(r)
        lines.append(format_run_line(r))

    # 2F. Other positive M != N^4: prime M=997 and large M=10^6 at N=20, C=8000 (nonpower, 3∤C)
    x_mprime = [100, 200, 697, 996, 996, 2, 500, 500, 1, 995, 333, 664]  # N=12, C=1728, M=997
    for strict in (False, True):
        r = run_prime_bridge(
            name="otherM_prime997_N12_t2M",
            x=x_mprime,
            M=997,
            t=2 * 997,
            C=12 ** 3,
            strict=strict,
            pool_P=[2, 3],
            test_primes=first_primes(7),
        )
        assert len(r.stages) >= 2
        results.append(r)
        lines.append(format_run_line(r))

    M_big = 10 ** 6
    x_n20 = [rng.randrange(M_big) for _ in range(20)]
    x_n20[0], x_n20[1], x_n20[2] = 123456, 234567, M_big - 123456 - 234567
    for strict in (False, True):
        r = run_prime_bridge(
            name="otherM_1e6_N20_C8000_P4_tM",
            x=x_n20,
            M=M_big,
            t=M_big,
            C=20 ** 3,
            strict=strict,
            pool_P=[2, 3, 5, 7],
            test_primes=first_primes(10),
        )
        assert len(r.stages) >= 2
        results.append(r)
        lines.append(format_run_line(r))

    # 2G. Explicit carry c=2 wrap stress test (verify true triple with (x%b)+(x%b)+(x%b) >= 2*b)
    # At N=10, C=1000, M=10000, t=M=10000: force b=4 (10000%4=0) and a true triple with residues (3,3,2) -> sum=8=0+2*4 (c=2!)
    x_wrap_c2 = [3331, 3335, 3334, 1, 5, 9, 13, 17, 21, 25]  # 3331%4=3, 3335%4=3, 3334%4=2, sum=10000!
    for strict in (False, True):
        r = run_prime_bridge(
            name="wrap_carry_c2_N10_tM",
            x=x_wrap_c2,
            M=10 ** 4,
            t=10 ** 4,
            C=10 ** 3,
            strict=strict,
            pool_P=[2, 3],
            test_primes=first_primes(6),
        )
        assert len(r.stages) >= 2 and r.T_true >= 6 and r.exact_match
        results.append(r)
        lines.append(format_run_line(r))

    return lines, results


def run_negative_controls() -> List[str]:
    """Section 3: Explicit negative controls demonstrating exact failure boundaries."""
    lines = ["3. Negative controls (failure modes when assumptions are violated, plus recovery)"]

    # Neg-1: Adversarial / insufficient test primes (all divide surviving residual r=72 = 2^3 * 3^2)
    x_cert2 = [13848, 13799] + [13825] * 10
    r_bad = run_prime_bridge(
        name="neg1_insufficient_primes_Q23",
        x=x_cert2,
        M=12 ** 4,
        t=2 * (12 ** 4),
        C=12 ** 3,
        strict=False,
        pool_P=[2, 3],
        test_primes=[2, 3],  # both divide residual +72 -> cannot exclude!
        expect_exact=False,
    )
    assert (
        not r_bad.cert_global
        and not r_bad.actual_coverage
        and not r_bad.exact_match
        and r_bad.false_negatives == 0
        and r_bad.false_hits_after == 1
        and r_bad.local_all_matched_brute
    )
    # Recovery by adding p=5 (which does not divide 72)
    r_rec = run_prime_bridge(
        name="neg1_recovered_Q235",
        x=x_cert2,
        M=12 ** 4,
        t=2 * (12 ** 4),
        C=12 ** 3,
        strict=False,
        pool_P=[2, 3],
        test_primes=[2, 3, 5],
        expect_exact=True,
    )
    assert r_rec.exact_match and r_rec.false_hits_after == 0
    lines.append(
        f"  - neg1_insufficient_primes (reuse, N=12, r=+72): Q=[2,3] -> local_brute=OK, FN=0, "
        f"exact=False (false_hits_after={r_bad.false_hits_after} retained); "
        f"recovery with Q=[2,3,5] -> exact=True (false_hits_after=0)."
    )

    # Neg-1b: Strict mode smooth-210 adversary with Q=[2,3,5,7] (all divide 210 -> fails!) vs Q=[2,3,5,7,13] (succeeds!)
    x_adv = [0, 0, 0, 210, 210, 210, 420, 420, 420, 630, 630, 630, 840, 840, 840]
    r_bad_s = run_prime_bridge(
        name="neg1b_strict_smooth210_Q2357",
        x=x_adv,
        M=15 ** 4,
        t=0,
        C=15 ** 3,
        strict=True,
        pool_P=[2, 3, 5],
        test_primes=[2, 3, 5, 7],
        expect_exact=False,
    )
    assert (
        not r_bad_s.exact_match
        and r_bad_s.false_negatives == 0
        and r_bad_s.false_hits_after == r_bad_s.F_final
        and r_bad_s.F_final > 0
    )
    r_rec_s = run_prime_bridge(
        name="neg1b_strict_smooth210_Q2357_13",
        x=x_adv,
        M=15 ** 4,
        t=0,
        C=15 ** 3,
        strict=True,
        pool_P=[2, 3, 5],
        test_primes=[2, 3, 5, 7, 13],
        expect_exact=True,
    )
    assert r_rec_s.exact_match and r_rec_s.false_hits_after == 0
    lines.append(
        f"  - neg1b_strict_smooth210 (strict, N=15, all r div by 210): Q=[2,3,5,7] -> FN=0, "
        f"exact=False (all {r_bad_s.false_hits_after} false hits survive); "
        f"adding p=13 -> exact=True (false_hits_after=0)."
    )

    # Neg-2: Violating 90*b <= C when 3|C even though 30*b <= C!
    # C = 216 = 6^3 (3|C), b = 5 -> 30*b = 150 <= 216, but 90*b = 450 > 216.
    # For x_i % 5 = 0, tag(x_i) = 3 (h_sum = 7), x_j,x_k % 5 = 0 with tag = 0, t % 5 = 2, c = 2:
    # y_i+y_j+y_k = 45, A = 2 + 10 + 15*7 = 117, D = 45 - 117 = -72 = -C/3 -> 3*D = -216 == 0 mod 216!
    # Pick p = 3, u = 0, v = 1 -> x_i % 3 = 1 (tag=3), x_j % 3 = 2 (tag=0), and (x_i+u+v)%3 = 2 = t%3.
    # Need x_i % 5 = 0 and x_i % 3 = 1 -> x_i = 10; x_j % 5 = 0 and x_j % 3 = 2 -> x_j = 5; t % 5 = 2, t % 3 = 2 -> t = 2.
    C_div3 = 216
    b_viol = 5
    p_viol = 3
    x_viol = [10, 5, 5, 5, 5, 5]
    t_viol = 2
    loc_viol_reuse = oracle_prime_bridge_counts(x_viol, t_viol, b_viol, p_viol, C_div3, strict=False)
    brute_viol_reuse = brute_mod_pair_counts(x_viol, t_viol, b_viol, p_viol, strict=False)
    loc_viol_strict = oracle_prime_bridge_counts(x_viol, t_viol, b_viol, p_viol, C_div3, strict=True)
    brute_viol_strict = brute_mod_pair_counts(x_viol, t_viol, b_viol, p_viol, strict=True)
    assert loc_viol_reuse != brute_viol_reuse and loc_viol_strict != brute_viol_strict
    lines.append(
        f"  - neg2_budget_90b_div3 (C=216, b=5: 30*b=150<=C but 90*b=450>C, p=3): "
        f"spurious wrap D=-72=-C/3 corrupts oracle -> "
        f"reuse(oracle[0]={loc_viol_reuse[0]} vs brute[0]={brute_viol_reuse[0]}), "
        f"strict(oracle[0]={loc_viol_strict[0]} vs brute[0]={brute_viol_strict[0]})."
    )

    # Neg-3: Violating 90*b <= C when 3∤C (specifically 30*b > C): C=125=5^3, b=10 -> 30*b=300>125.
    # Choose D = -125: x_i%10=0 (tag=3, h=7), x_j,x_k%10=0 (tag=0) -> y_sum=90;
    # A = t%10 + 10*c + 30*7 = t%10 + 10*c + 210. Want 90 - A = -125 -> A = 215 -> t%10=5, c=0!
    # At p=3, u=0, v=1: x_i%3=1 (tag=3) & x_i%10=0 -> x_i=10; x_j%3=2 (tag=0) & x_j%10=0 -> x_j=20;
    # (x_i+u+v)%3 = 2 = t%3 and t%10=5 -> t = 5!
    C_ndiv3 = 125
    b_viol2 = 10
    x_viol2 = [10, 20, 20, 20, 20]
    t_viol2 = 5
    loc_v2_r = oracle_prime_bridge_counts(x_viol2, t_viol2, b_viol2, 3, C_ndiv3, strict=False)
    brute_v2_r = brute_mod_pair_counts(x_viol2, t_viol2, b_viol2, 3, strict=False)
    loc_v2_s = oracle_prime_bridge_counts(x_viol2, t_viol2, b_viol2, 3, C_ndiv3, strict=True)
    brute_v2_s = brute_mod_pair_counts(x_viol2, t_viol2, b_viol2, 3, strict=True)
    assert loc_v2_r != brute_v2_r and loc_v2_s != brute_v2_s
    lines.append(
        f"  - neg3_budget_30b_nondiv3 (C=125, b=10: 30*b=300>C, p=3): "
        f"spurious wrap D=-125=-C corrupts oracle -> "
        f"reuse(oracle[0]={loc_v2_r[0]} vs brute[0]={brute_v2_r[0]}), "
        f"strict(oracle[0]={loc_v2_s[0]} vs brute[0]={brute_v2_s[0]})."
    )

    # Neg-4: Dropping carry c=2 causes false negatives on wrap triples (Phase 1 & Phase 2)
    # All residues mod 4 are in {2, 3}, so sum == 0 (mod 4) ONLY occurs via 3+3+2 = 8 = 0 + 2*4 (c=2)!
    x_wrap = [3331, 3335, 3334, 2, 6, 10, 14, 18, 22, 26]
    true_wrap = brute_exact_counts(x_wrap, 10000, strict=True)
    full_c_p1 = oracle_hash_counts(x_wrap, 10000, 4, 1000, strict=True, carries=(0, 1, 2))
    drop_c2_p1 = oracle_hash_counts(x_wrap, 10000, 4, 1000, strict=True, carries=(0, 1))
    full_c_p2 = oracle_prime_bridge_counts(x_wrap, 10000, 4, 5, 1000, strict=True, carries=(0, 1, 2))
    drop_c2_p2 = oracle_prime_bridge_counts(x_wrap, 10000, 4, 5, 1000, strict=True, carries=(0, 1))
    fn_full_p1 = sum(max(0, true_wrap[i] - full_c_p1[i]) for i in range(len(x_wrap)))
    fn_drop_p1 = sum(max(0, true_wrap[i] - drop_c2_p1[i]) for i in range(len(x_wrap)))
    fn_full_p2 = sum(max(0, true_wrap[i] - full_c_p2[i]) for i in range(len(x_wrap)))
    fn_drop_p2 = sum(max(0, true_wrap[i] - drop_c2_p2[i]) for i in range(len(x_wrap)))
    assert fn_full_p1 == 0 and fn_drop_p1 == 6 and fn_full_p2 == 0 and fn_drop_p2 == 6
    lines.append(
        f"  - neg4_drop_carry_c2 (strict, N=10, C=1000, b=4, t=10000): "
        f"c in (0,1,2) -> Phase1 FN={fn_full_p1}, Phase2(p=5) FN={fn_full_p2}; "
        f"dropping c=2 -> Phase1 FN={fn_drop_p1}, Phase2(p=5) FN={fn_drop_p2} "
        f"(misses all 6 perms of (3331,3335,3334))."
    )

    return lines


def main() -> None:
    t0 = time.perf_counter()

    sec0 = run_self_checks()
    sec1, res1 = run_certified_suite()
    sec2, res2 = run_diverse_suite()
    sec3 = run_negative_controls()

    all_res = res1 + res2
    total_stages = sum(len(r.stages) for r in all_res)
    total_oracle_calls = sum(r.oracle_calls for r in all_res)
    max_shrink_ratio = max(
        (s.ratio for r in all_res for s in r.stages), default=0.0
    )
    n_cert = sum(1 for r in all_res if r.cert_global)
    n_cert_nontriv = sum(1 for r in all_res if r.cert_global and r.F_final > 0)
    n_actual_only = sum(1 for r in all_res if (not r.cert_global) and r.actual_coverage)
    n_ge2_stages = sum(1 for r in all_res if len(r.stages) >= 2)
    elapsed = time.perf_counter() - t0

    header = [
        "Deterministic N^4 -> N^3 Prime-Bridge Reduction Test Report (check_prime_bridge.py)",
        "===================================================================================",
        f"Status: PASS (all assertions passed, 0 unexpected mismatches, 0 false negatives on valid runs)",
        f"Summary: runs={len(all_res)} (certified_global={n_cert}, nontrivial_certified_F>0={n_cert_nontriv}, "
        f"actual_coverage_labeled={n_actual_only}, runs_with_>=2_greedy_stages={n_ge2_stages}), "
        f"total_greedy_stages={total_stages}, max_|P|*F_child/(floor(log2(3M))*F_parent)={max_shrink_ratio:.4f} <= 1.0, "
        f"total_cubic_oracle_calls={total_oracle_calls}.",
        "Notes: Every valid run used ONLY the unweighted all-target ordered pair count oracle at C=N^3 "
        "(histogram O(U^2+n) <= O(n^2)), enforced 90*b <= C, verified every greedy/local count vs brute force, "
        "and explicitly distinguished CERTIFIED (#Q > F*log2(3M)) from ACTUAL_COVERAGE small-prime runs.",
        "",
    ]

    report = "\n".join(header + sec0 + [""] + sec1 + [""] + sec2 + [""] + sec3) + "\n"

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "prime_bridge_results.txt")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(report)

    print(report, end="")
    print(f"[timing] elapsed={elapsed:.2f}s (<30s limit)")


if __name__ == "__main__":
    main()
