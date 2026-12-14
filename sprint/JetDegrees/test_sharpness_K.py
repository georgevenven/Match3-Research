#!/usr/bin/env python3
"""
Test two crucial sharpness questions:
1) For D=2, v=2, R=8..17: what is the EXACT global minimum K (and its factorization!)
   when a in {0, 1, 2, 3, 4}^2 (or {0..5}^2)?
   Does K stay a PURE POWER OF 2 all the way to R=17?! And what is log2(K) vs R?!
2) For D=4, v=4, a in {0, 1}^4 (80 vars): up to what R is exact global min K == 1?!
"""
import itertools, math
from fractions import Fraction
from test_l1_growth import build_int_matrix, solve_exact_int_hnf

def factor_small(n):
    facs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs

print("=== Test 1: D=2, v=2, a in {0..4}^2 (25 exponents, 75 vars), R=7..19 ===")
a_list2 = list(itertools.product(range(5), repeat=2))
for R in range(7, 20):
    meta, cols, rhs = build_int_matrix(2, 2, R, a_list2, 2)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    print(f"  R={R:2d}: K={K} = {factor_small(K) if K else None}, ker_dim={len(ker)}", flush=True)

print("\n=== Test 2: D=4, v=4, a in {0,1}^4 (16 exponents, 80 vars), R=12..30 ===")
a_list4 = list(itertools.product(range(2), repeat=4))
for R in [12, 16, 20, 24, 28, 32, 36, 40, 43, 44]:
    meta, cols, rhs = build_int_matrix(4, 4, R, a_list4, 4)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    print(f"  R={R:2d}: K={K} = {factor_small(K) if K else None}, ker_dim={len(ker)}", flush=True)
