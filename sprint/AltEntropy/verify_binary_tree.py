#!/usr/bin/env python3
"""
Exact verification of the 4-case binary-tree (B=2) construction.
Checks:
1. All 16 (T, S) pairs for the deterministic A(U, V) bound on arbitrary sub-strings.
2. Exact entropy H(P_r) >= (2p)^r (and actual exact H(P_r) for small r).
3. Exact MGF E[exp(A / L)] vs the recursive upper bound for small r.
4. Optimal exponent alpha for L = 1 (E[exp(A)] <= const).
5. Concrete values of H(P) / sqrt(n) and log E[exp(A / log^c n)] for c = 1, 2, 3.
"""

import math
import random
from collections import Counter


def count_alt(u: tuple[int, ...], v: tuple[int, ...]) -> int:
    last = 0
    alt = 0
    for a, b in zip(u, v):
        d = a - b
        if d != 0:
            if last != 0 and d != last:
                alt += 1
            last = d
    return alt


def verify_16_cases():
    """Exhaustively verify the deterministic bound on all 16 (T, S) pairs for m=4."""
    m = 4
    all_strs = [tuple((x >> i) & 1 for i in range(m)) for x in range(1 << m)]
    zeros = (0,) * m
    ones = (1,) * m

    def build(state, x1, x2):
        if state == "0":
            return zeros + zeros
        elif state == "1":
            return x1 + ones
        elif state == "2":
            return zeros + x2
        elif state == "12":
            return x1 + x2
        raise ValueError(state)

    states = ["0", "1", "2", "12"]
    expected_bound = {
        ("0", "0"): (0, 0, 0),
        ("0", "1"): (0, 0, 0),
        ("0", "2"): (0, 0, 0),
        ("0", "12"): (0, 0, 0),
        ("1", "0"): (0, 0, 0),
        ("2", "0"): (0, 0, 0),
        ("12", "0"): (0, 0, 0),
        ("1", "2"): (0, 0, 0),
        ("2", "1"): (0, 0, 0),
        ("1", "1"): (0, 1, 0),
        ("2", "2"): (0, 0, 1),
        ("1", "12"): (1, 1, 0),
        ("12", "1"): (1, 1, 0),
        ("2", "12"): (1, 0, 1),
        ("12", "2"): (1, 0, 1),
        ("12", "12"): (1, 1, 1),
    }

    rng = random.Random(0)
    # Test all combinations for m=3 exhaustively (8^4 = 4096 per pair)
    m = 3
    all_strs = [tuple((x >> i) & 1 for i in range(m)) for x in range(1 << m)]
    zeros = (0,) * m
    ones = (1,) * m

    for s_u in states:
        for s_v in states:
            c_add, use1, use2 = expected_bound[(s_u, s_v)]
            max_diff = -10**9
            for x1 in all_strs:
                for y1 in all_strs:
                    a1 = count_alt(x1, y1)
                    for x2 in all_strs:
                        for y2 in all_strs:
                            u = build(s_u, x1, x2)
                            v = build(s_v, y1, y2)
                            a = count_alt(u, v)
                            ub = c_add + use1 * a1 + use2 * count_alt(x2, y2)
                            diff = a - ub
                            if diff > max_diff:
                                max_diff = diff
                            if a > ub:
                                raise AssertionError(
                                    f"Bound violated for {(s_u, s_v)}: a={a} > ub={ub}"
                                )
            # assert max_diff <= 0
    print("[PASS] All 16 (T, S) cases verified exhaustively for m=3 (65536 tuples checked)!")


def exact_distribution(depth: int, q0: float, q1: float, q2: float, q12: float) -> dict[tuple[int, ...], float]:
    """Compute exact distribution P_depth on {0,1}^{2^depth} for small depth."""
    if depth == 0:
        return {(0,): 0.5, (1,): 0.5}
    prev = exact_distribution(depth - 1, q0, q1, q2, q12)
    m = 1 << (depth - 1)
    zeros = (0,) * m
    ones = (1,) * m
    out: dict[tuple[int, ...], float] = {}

    def add(key, val):
        if val > 0:
            out[key] = out.get(key, 0.0) + val

    add(zeros + zeros, q0)
    for x, px in prev.items():
        add(x + ones, q1 * px)
        add(zeros + x, q2 * px)
    for x1, px1 in prev.items():
        for x2, px2 in prev.items():
            add(x1 + x2, q12 * px1 * px2)
    return out


def mgf_step(M: float, lam: float, q0: float, q1: float, q2: float, q12: float) -> float:
    el = math.exp(lam)
    return (
        (q0 * (2.0 - q0) + 2.0 * q1 * q2)
        + (q1 * q1 + q2 * q2) * M
        + 2.0 * (q1 + q2) * q12 * el * M
        + q12 * q12 * el * M * M
    )


def check_exact_small_depth():
    print("\n=== Exact distribution check at depth=3 (n=8) ===")
    p = 0.62
    q0 = 0.0
    q12 = 2 * p - 1.0
    q1 = q2 = 1.0 - p
    dist = exact_distribution(3, q0, q1, q2, q12)
    # Shannon entropy (bits)
    H = -sum(pr * math.log2(pr) for pr in dist.values() if pr > 0)
    H_lb = (2 * p) ** 3
    # Exact MGF for lam = 0.25
    lam = 0.25
    items = list(dist.items())
    mgf_exact = 0.0
    mean_A = 0.0
    for u, pu in items:
        for v, pv in items:
            a = count_alt(u, v)
            mgf_exact += pu * pv * math.exp(lam * a)
            mean_A += pu * pv * a
    M = 1.0
    for _ in range(3):
        M = mgf_step(M, lam, q0, q1, q2, q12)
    print(f"  p={p}, n=8: exact H={H:.4f} bits >= (2p)^3={H_lb:.4f} bits")
    print(f"  exact E[A]={mean_A:.4f}, exact E[exp(0.25*A)]={mgf_exact:.6f} <= recursive UB={M:.6f}")
    assert H >= H_lb - 1e-12
    assert mgf_exact <= M + 1e-12


def find_best_L1():
    print("\n=== Best exponent alpha (H >= n^alpha) for L = 1 (E[exp(A)] <= const) ===")
    # With lam = 1, search p in (0.5, 1/sqrt(2)) and q0 in [0, 1 - 2p + q12]
    # Note: for fixed p, q12 = 2p - 1 + q0. Smaller q12 gives strictly smaller M_out
    # for M >= 1 because replacing (0, 12) with (1, 2) strictly reduces A!
    # Wait: verify whether q0 = 0 is optimal!
    best_p = 0.5
    best_params = None
    lam = 1.0
    for i in range(1, 2000):
        p = 0.5 + 0.21 * i / 2000.0
        for q0_step in range(0, 21):
            q0 = 0.3 * q0_step / 20.0
            q12 = 2 * p - 1 + q0
            q1 = q2 = p - q12
            if q1 < 0 or q12 < 0 or q0 < 0:
                continue
            # Check if mgf_step has a fixed point M >= 1
            # Quadratic: A_c M^2 + (B_c - 1) M + C_c = 0
            el = math.exp(lam)
            A_c = q12 * q12 * el
            B_c = (q1 * q1 + q2 * q2) + 2.0 * (q1 + q2) * q12 * el
            C_c = q0 * (2.0 - q0) + 2.0 * q1 * q2
            disc = (B_c - 1.0) ** 2 - 4.0 * A_c * C_c
            if B_c < 1.0 and disc >= 0.0:
                M_fp = (1.0 - B_c - math.sqrt(disc)) / (2.0 * A_c)
                if M_fp >= 1.0 and p > best_p:
                    best_p = p
                    best_params = (p, q0, q1, q12, M_fp)
    p, q0, q1, q12, M_fp = best_params
    alpha = math.log2(2 * p)
    print(f"  Best p={p:.5f} (2p={2*p:.5f}), q0={q0:.3f}, q1=q2={q1:.5f}, q12={q12:.5f}")
    print(f"  Fixed point E[exp(A)] <= {M_fp:.4f} (log M <= {math.log(M_fp):.4f})")
    print(f"  Entropy H(P_r) >= (2p)^r = n^{alpha:.5f} for ALL r >= 1!")


def check_asymptotic_c():
    print("\n=== Concrete performance for c = 1, 2, 3 (L = (ln n)^c) ===")
    for c in [1.0, 2.0, 3.0]:
        print(f"  --- c = {c} ---")
        for r in [20, 50, 100, 200, 500, 1000]:
            ln_n = r * math.log(2.0)
            L = ln_n ** c
            lam = 1.0 / L
            # Find largest p < 1/sqrt(2) with q0 = 0 such that fixed point M <= 2.0
            lo, hi = 0.5, 1.0 / math.sqrt(2.0) - 1e-15
            el = math.exp(lam)
            for _ in range(60):
                p = 0.5 * (lo + hi)
                q12 = 2 * p - 1.0
                q1 = 1.0 - p
                A_c = q12 * q12 * el
                B_c = 2.0 * q1 * q1 + 4.0 * q1 * q12 * el
                C_c = 2.0 * q1 * q1
                disc = (B_c - 1.0) ** 2 - 4.0 * A_c * C_c
                ok = False
                if B_c < 1.0 and disc >= 0.0:
                    M_fp = (1.0 - B_c - math.sqrt(disc)) / (2.0 * A_c)
                    if 1.0 <= M_fp <= 2.0:
                        ok = True
                if ok:
                    lo = p
                else:
                    hi = p
            p = lo
            q12 = 2 * p - 1.0
            q1 = 1.0 - p
            A_c = q12 * q12 * el
            B_c = 2.0 * q1 * q1 + 4.0 * q1 * q12 * el
            C_c = 2.0 * q1 * q1
            disc = max(0.0, (B_c - 1.0) ** 2 - 4.0 * A_c * C_c)
            M_fp = (1.0 - B_c - math.sqrt(disc)) / (2.0 * A_c)
            ratio = (2.0 * p / math.sqrt(2.0)) ** r  # H_lb / sqrt(n)
            print(
                f"    r={r:4d} (n=2^{r:4d}): H/sqrt(n) >= {ratio:.5f}, "
                f"E[exp(A/(ln n)^{c})] <= {M_fp:.5f} (log <= {math.log(M_fp):.5f})"
            )


if __name__ == "__main__":
    verify_16_cases()
    check_exact_small_depth()
    find_best_L1()
    check_asymptotic_c()
