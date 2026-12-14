#!/usr/bin/env python3
"""
1) Find the SHORTEST integer solution (A=1, K=1) for D=2, v=2, R=7 (with a in {0,1,2}^2)
   using Kannan embedding + LLL!
2) Check exact GLOBAL min K for D=3, v=3, R=10..19 with a in {0,1,2}^3 (or {0,1}^3)!
"""
import itertools, math
from fractions import Fraction
from test_global_int import build_int_matrix, solve_exact_int_hnf

def lll_int_float(basis, delta=0.99):
    """Fast LLL on integer vectors using float Gram-Schmidt (exact integer updates!)."""
    if not basis:
        return []
    B = [list(v) for v in basis]
    n = len(B)
    m = len(B[0])
    
    def compute_gs():
        Bstar = []
        mu = [[0.0] * n for _ in range(n)]
        Bnorm = [0.0] * n
        for i in range(n):
            v = [float(x) for x in B[i]]
            for j in range(i):
                if Bnorm[j] > 1e-30:
                    mu[i][j] = sum(v[k] * Bstar[j][k] for k in range(m)) / Bnorm[j]
                    c = mu[i][j]
                    v = [v[k] - c * Bstar[j][k] for k in range(m)]
            Bstar.append(v)
            Bnorm[i] = sum(x * x for x in v)
        return Bstar, mu, Bnorm
    
    Bstar, mu, Bnorm = compute_gs()
    k = 1
    steps = 0
    while k < n and steps < 50000:
        steps += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = int(round(mu[k][j]))
                if q != 0:
                    B[k] = [B[k][i] - q * B[j][i] for i in range(m)]
                    # Update mu[k]
                    Bstar, mu, Bnorm = compute_gs()
        if Bnorm[k] >= (delta - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, Bnorm = compute_gs()
            k = max(k - 1, 1)
    return B

# 1) D=2, v=2, R=7, a in {0,1,2}^2
a_list = list(itertools.product(range(3), repeat=2))
meta, cols, rhs = build_int_matrix(2, 2, 7, a_list, 2)
K, y_int, ker = solve_exact_int_hnf(cols, rhs)
print(f"D=2, v=2, R=7: K={K}, ker_dim={len(ker)}, raw_l1={sum(abs(x) for x in y_int)}")

# Kannan embedding: append coordinate W to y_int, and 0 to ker vectors!
W = 100
emb = [v + [0] for v in ker] + [y_int + [W]]
emb_red = lll_int_float(emb, delta=0.99)
best_y = None
for v in emb_red:
    if abs(v[-1]) == W:
        cand = v[:-1] if v[-1] == W else [-x for x in v[:-1]]
        l1 = sum(abs(x) for x in cand)
        if best_y is None or l1 < sum(abs(x) for x in best_y):
            best_y = cand
print(f"  LLL Kannan reduced l1(y) = {sum(abs(x) for x in best_y)}")
for j, val in enumerate(best_y):
    if val != 0:
        print(f"    u={meta[j][0]}, a={meta[j][1]}: {val}")

# Verify best_y!
for eq in range(len(rhs)):
    s = sum(cols[j][eq] * best_y[j] for j in range(len(best_y)))
    assert s == rhs[eq], f"Verification failed at eq={eq}: {s} != {rhs[eq]}"
print("  EXACT VERIFICATION PASSED!")

# 2) Also check D=2, v=2, R=6, 5, 4 with LLL!
for R in [4, 5, 6]:
    meta, cols, rhs = build_int_matrix(2, 2, R, a_list, 2)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    W = 50
    emb = [v + [0] for v in ker] + [y_int + [W]]
    emb_red = lll_int_float(emb, delta=0.99)
    best_l1 = sum(abs(x) for x in y_int)
    for v in emb_red:
        if abs(v[-1]) == W:
            cand = v[:-1] if v[-1] == W else [-x for x in v[:-1]]
            best_l1 = min(best_l1, sum(abs(x) for x in cand))
    print(f"D=2, v=2, R={R}: K={K}, min_l1_found={best_l1}")

# 3) Check D=3, v=3, R=10, 12, 15, 19 with a in {0,1}^3 (8 exponents -> 32 vars) and {0,1,2}^3?
print("\n=== D=3, v=3, a in {0,1}^3 (32 vars) ===")
a_list3 = list(itertools.product(range(2), repeat=3))
for R in [8, 10, 12, 14, 16, 18, 19]:
    meta, cols, rhs = build_int_matrix(3, 3, R, a_list3, 3)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    print(f"  D=3, v=3, R={R} (a in 0..1, 32 vars): exact global min K = {K}, ker_dim = {len(ker)}")
