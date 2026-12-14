#!/usr/bin/env python3
"""
Fast LLL (incremental GS update!) on even-symmetric D=2, v=2 up to R=19!
"""
import itertools, math
from fractions import Fraction
from test_l1_growth import exp_poly_int_scaled, solve_exact_int_hnf

def fast_lll(basis, delta=0.95):
    """Fast LLL with O(nm) GS updates instead of O(n^2 m) full recompute."""
    if not basis:
        return []
    B = [list(v) for v in basis]
    n = len(B)
    m = len(B[0])
    
    Bstar = [[0.0] * m for _ in range(n)]
    mu = [[0.0] * n for _ in range(n)]
    Bnorm = [0.0] * n
    
    def update_gs_row(i):
        v = [float(x) for x in B[i]]
        for j in range(i):
            if Bnorm[j] > 1e-30:
                dot = sum(v[l] * Bstar[j][l] for l in range(m))
                mu[i][j] = dot / Bnorm[j]
                c = mu[i][j]
                for l in range(m):
                    v[l] -= c * Bstar[j][l]
            else:
                mu[i][j] = 0.0
        Bstar[i] = v
        Bnorm[i] = sum(x * x for x in v)
    
    for i in range(n):
        update_gs_row(i)
    
    k = 1
    steps = 0
    while k < n and steps < 50000:
        steps += 1
        changed = False
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = int(round(mu[k][j]))
                if q != 0:
                    Bk = B[k]
                    Bj = B[j]
                    for l in range(m):
                        Bk[l] -= q * Bj[l]
                    for l in range(j):
                        mu[k][l] -= q * mu[j][l]
                    mu[k][j] -= q
                    changed = True
        if changed:
            update_gs_row(k)
        if Bnorm[k] >= (delta - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            update_gs_row(k - 1)
            update_gs_row(k)
            k = max(k - 1, 1)
    return B

def build_even_D2(R_even, a1_max, a2_max):
    even_rs = list(range(0, R_even + 1, 2))
    fact = [math.factorial(k) for k in range(R_even + 1)]
    meta = []
    cols = []
    Neqs = len(even_rs) + 2
    for a2 in range(a2_max + 1):
        E0 = exp_poly_int_scaled((0, a2), R_even)
        for u in [0, 2]:
            meta.append((u, 0, a2, 1))
            col = [0] * Neqs
            for idx, r in enumerate(even_rs):
                if r >= u:
                    col[idx] = (fact[r] // fact[r - u]) * E0[r - u]
            col[len(even_rs) + (0 if u == 0 else 1)] = 1
            cols.append(col)
        for a1 in range(1, a1_max + 1):
            Ep = exp_poly_int_scaled((a1, a2), R_even)
            for u in [0, 1, 2]:
                meta.append((u, a1, a2, 2))
                col = [0] * Neqs
                for idx, r in enumerate(even_rs):
                    if r >= u:
                        col[idx] = 2 * (fact[r] // fact[r - u]) * Ep[r - u]
                if u == 0:
                    col[len(even_rs) + 0] = 2
                elif u == 2:
                    col[len(even_rs) + 1] = 2
                cols.append(col)
    rhs = [0] * Neqs
    rhs[len(even_rs) + 1] = 1
    return meta, cols, rhs

print("=== EVEN-SYMMETRIC D=2, v=2 (a1 in -2..2, a2 in 0..4, 40 vars) ===")
for R_even in [6, 8, 10, 12, 14, 16, 18]:
    R = R_even + 1
    meta, cols, rhs = build_even_D2(R_even, 2, 4)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    if K is None:
        print(f"  R={R:2d}: UNSOLVABLE")
        continue
    # First LLL-reduce ker once!
    ker_red = fast_lll(ker, delta=0.95)
    best_y = y_int
    best_l1 = sum(abs(y_int[j]) * meta[j][3] for j in range(len(meta)))
    for W in [10, 10**4, 10**8]:
        emb = [v + [0] for v in ker_red] + [best_y + [W]]
        emb_red = fast_lll(emb, delta=0.95)
        for v in emb_red:
            if abs(v[-1]) == W:
                cand = v[:-1] if v[-1] == W else [-x for x in v[:-1]]
                l1 = sum(abs(cand[j]) * meta[j][3] for j in range(len(meta)))
                if l1 < best_l1:
                    best_l1 = l1
                    best_y = cand
    for eq in range(len(rhs)):
        assert sum(cols[j][eq] * best_y[j] for j in range(len(best_y))) == K * rhs[eq]
    print(f"  R={R:2d}: K={K:2d}, ker_dim={len(ker):2d}, l1={best_l1}, log2(l1)={math.log2(best_l1):.2f}, l1/K={best_l1/K:.1f}", flush=True)
