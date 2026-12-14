#!/usr/bin/env python3
"""
Exact and Monte Carlo verification of the recursive alternating-block
counterexample for the AltEntropy conjecture.
"""

import math
import random
from collections import Counter


def count_alt(u: list[int], v: list[int]) -> int:
    """Number of sign changes in u_i - v_i after removing zeros."""
    last = 0
    alt = 0
    for a, b in zip(u, v):
        d = a - b
        if d != 0:
            if last != 0 and d != last:
                alt += 1
            last = d
    return alt


def sample_recursive(depth: int, B: int, d: int, rng: random.Random) -> list[int]:
    """
    Sample from P_depth on {0,1}^{B^depth}.
    Base case depth=0: uniform single bit.
    Recursive step: pick d distinct blocks T in [B], fill blocks strictly between
    consecutive elements of T with alternating all-0 and all-1 blocks, and fill
    each block in T with an i.i.d. sample from P_{depth-1}.
    """
    if depth == 0:
        return [rng.randint(0, 1)]
    sub_len = B ** (depth - 1)
    T = sorted(rng.sample(range(B), d))
    out = []
    t_idx = 0
    parity = 0  # 0 before T[0], 1 between T[0] and T[1], etc.
    for b in range(B):
        if t_idx < d and b == T[t_idx]:
            out.extend(sample_recursive(depth - 1, B, d, rng))
            t_idx += 1
            parity ^= 1
        else:
            out.extend([parity] * sub_len)
    return out


def check_deterministic_bound(B: int, d: int, sub_len: int = 8, trials: int = 5000):
    """
    Verify the exact worst-case deterministic bound:
    A(U, V) <= C(d) + sum_{b in T cap S} A(U_b, V_b)
    where U_b, V_b are arbitrary sub-strings in {0,1}^{sub_len}.
    """
    rng = random.Random(42)
    max_excess = -10**9
    max_excess_by_k = {}
    for _ in range(trials):
        T = sorted(rng.sample(range(B), d))
        S = sorted(rng.sample(range(B), d))
        Tset, Sset = set(T), set(S)
        C = Tset & Sset
        u_blocks = {}
        v_blocks = {}
        for b in T:
            u_blocks[b] = [rng.randint(0, 1) for _ in range(sub_len)]
        for b in S:
            v_blocks[b] = [rng.randint(0, 1) for _ in range(sub_len)]

        u = []
        v = []
        p_u = 0
        p_v = 0
        for b in range(B):
            if b in Tset:
                u.extend(u_blocks[b])
                p_u ^= 1
            else:
                u.extend([p_u] * sub_len)
            if b in Sset:
                v.extend(v_blocks[b])
                p_v ^= 1
            else:
                v.extend([p_v] * sub_len)

        a_tot = count_alt(u, v)
        a_col = sum(count_alt(u_blocks[b], v_blocks[b]) for b in C)
        excess = a_tot - a_col
        k = len(C)
        if excess > max_excess:
            max_excess = excess
        if k not in max_excess_by_k or excess > max_excess_by_k[k]:
            max_excess_by_k[k] = excess

    return max_excess, max_excess_by_k


def exact_mgf_recursion(depth: int, B: int, d: int, lam: float, c_const: int) -> float:
    """
    Exact upper bound on E[exp(lam * A)] using the exact hypergeometric
    distribution of K = |T cap S| and the deterministic bound A <= c_const + sum_{b in C} A_b.
    """
    # Compute hypergeometric PMF of K = |T cap S|
    denom = math.comb(B, d)
    pmf = []
    for k in range(d + 1):
        if d - k <= B - d:
            pmf.append(math.comb(d, k) * math.comb(B - d, d - k) / denom)
        else:
            pmf.append(0.0)

    M = 1.0  # depth 0: 1-bit string always has A = 0
    for _ in range(depth):
        val = sum(p * (M ** k) for k, p in enumerate(pmf))
        M = math.exp(lam * c_const) * val
    return M


def main():
    print("=== 1. Checking deterministic excess A(U,V) - sum_{b in T cap S} A(U_b, V_b) ===")
    for d in [1, 2, 3, 4, 5, 6]:
        B = max(2 * d + 2, d * d + 1)
        mx, by_k = check_deterministic_bound(B, d, sub_len=12, trials=4000)
        print(f"  d={d}, B={B}: max_excess={mx}, by_k={dict(sorted(by_k.items()))}")

    print("\n=== 2. Empirical vs exact bound for d=2, B=18 (L=1, lam=1.0) ===")
    B, d, depth = 18, 2, 3  # n = 18^3 = 5832, H >= 2^3 = 8 (plus tree entropy!)
    rng = random.Random(123)
    N_trials = 5000
    alts = []
    for _ in range(N_trials):
        u = sample_recursive(depth, B, d, rng)
        v = sample_recursive(depth, B, d, rng)
        alts.append(count_alt(u, v))
    emp_mgf = sum(math.exp(a) for a in alts) / N_trials
    exact_ub = exact_mgf_recursion(depth, B, d, lam=1.0, c_const=1)
    print(f"  n={B**depth}, depth={depth}, H_lower={d**depth}")
    print(f"  Empirical E[A]={sum(alts)/N_trials:.3f}, max(A)={max(alts)}")
    print(f"  Empirical E[exp(A)]={emp_mgf:.4f}, Exact recursive UB={exact_ub:.4f}")
    print(f"  A histogram: {dict(sorted(Counter(alts).items()))}")

    print("\n=== 3. Checking d=2, B=18 up to depth=100 (n = 18^100) ===")
    exact_100 = exact_mgf_recursion(100, 18, 2, lam=1.0, c_const=1)
    print(f"  Exact UB on E[exp(A)] at depth=100: {exact_100:.6f} (fixed point <= e^2={math.e**2:.4f})")

    print("\n=== 4. Asymptotic check for c=3 (L = log^3 n) and c=2 (L = log^2 n) ===")
    for exp_n in [20, 40, 80, 160, 320]:
        ln_n = exp_n * math.log(10)
        for c in [2.0, 2.5, 3.0]:
            L = ln_n ** c
            # Search best integer d and B = ceil(d^2 / (1-delta)) with fixed point M <= 2
            best_ratio = 0.0
            best_params = None
            for d_try in range(2, min(int(L) + 1, 200)):
                # Deterministic excess is <= 2*d_try (check tighter: <= d_try + K? Let's use safe 2*d_try or exact)
                c_const = 2 * d_try
                # Binary search smallest B > d_try^2 such that depth=r has M <= 2.0
                # First estimate r
                lo, hi = d_try * d_try + 1, max(d_try * d_try + 10, int(10 * d_try * d_try))
                while True:
                    r_est = max(1, int(ln_n / math.log(hi)))
                    # Quick check via Hoeffding/Binomial bound:
                    # need exp(c_const/L) * (1 + (d/B)*(M-1))^d <= M for M=2
                    M = 2.0
                    lhs = math.exp(c_const / L) * ((1.0 + (d_try / hi) * (M - 1.0)) ** d_try)
                    if lhs <= M:
                        break
                    hi *= 2
                while lo < hi:
                    mid = (lo + hi) // 2
                    M = 2.0
                    lhs = math.exp(c_const / L) * ((1.0 + (d_try / mid) * (M - 1.0)) ** d_try)
                    if lhs <= M:
                        hi = mid
                    else:
                        lo = mid + 1
                B_opt = lo
                r = int(ln_n / math.log(B_opt))
                # Ratio H / sqrt(n) where n_actual = B_opt^r and H >= d_try^r
                log_H_over_sqrtn = r * (math.log(d_try) - 0.5 * math.log(B_opt))
                ratio = math.exp(log_H_over_sqrtn)
                if ratio > best_ratio:
                    best_ratio = ratio
                    best_params = (d_try, B_opt, r)
            print(f"  n~10^{exp_n}, c={c}: best H/sqrt(n) >= {best_ratio:.5f} with (d, B, r)={best_params}")


if __name__ == "__main__":
    main()
