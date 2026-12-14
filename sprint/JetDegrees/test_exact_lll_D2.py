#!/usr/bin/env python3
"""
Exact high-precision LLL (using Python's built-in decimal.Decimal with 100 digits!)
on EVEN-SYMMETRIC D=2, v=2 at R = 7, 9, 11, 13, 15, 17!
Let's see the TRUE shortest integer vector (with K=2 for R=9..17)!!
Also print det(ker)^{1/dim} and check if l1 stays TINY all the way to R=17!
"""
import math
from decimal import Decimal, getcontext
from test_l1_growth import exp_poly_int_scaled, solve_exact_int_hnf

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

getcontext().prec = 120

def decimal_lll(basis, delta=Decimal('0.95'), max_steps=10000):
    if not basis:
        return []
    B = [list(v) for v in basis]
    n = len(B)
    m = len(B[0])
    
    Bstar = [[Decimal(0)] * m for _ in range(n)]
    mu = [[Decimal(0)] * n for _ in range(n)]
    Bnorm = [Decimal(0)] * n
    
    def update_gs_row(i):
        v = [Decimal(x) for x in B[i]]
        for j in range(i):
            if Bnorm[j] > 0:
                dot = sum(v[l] * Bstar[j][l] for l in range(m))
                mu[i][j] = dot / Bnorm[j]
                c = mu[i][j]
                for l in range(m):
                    v[l] -= c * Bstar[j][l]
            else:
                mu[i][j] = Decimal(0)
        Bstar[i] = v
        Bnorm[i] = sum(x * x for x in v)
    
    for i in range(n):
        update_gs_row(i)
    
    k = 1
    steps = 0
    half = Decimal('0.5')
    while k < n and steps < max_steps:
        steps += 1
        changed = False
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = int(mu[k][j].to_integral_value())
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
        if Bnorm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            update_gs_row(k - 1)
            update_gs_row(k)
            k = max(k - 1, 1)
    return B, Bnorm

# Use smaller grid first so 120-digit Decimal LLL is super fast (24 vars: a1 in -2..2, a2 in 0..2 -> 3*(2+6)=24 vars!)
print("=== HIGH-PRECISION LLL: EVEN D=2, v=2, a1 in -2..2, a2 in 0..2 (24 vars) ===")
for R_even in [6, 8, 10, 12, 14, 16]:
    R = R_even + 1
    meta, cols, rhs = build_even_D2(R_even, 2, 2)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    if K is None:
        print(f"  R={R:2d}: UNSOLVABLE", flush=True)
        continue
    ker_red, Bnorm = decimal_lll(ker, delta=Decimal('0.90'), max_steps=6000)
    log2_det = sum(math.log2(float(x)) for x in Bnorm if x > 0) / 2.0
    root_det = 2.0 ** (log2_det / len(ker)) if ker else 0
    # Babai nearest plane on y_int modulo ker_red using Decimal!
    # Also Kannan embedding with W = max(10, int(root_det * 10))
    W = max(10, int(min(root_det * 10, 10**15)))
    emb = [v + [0] for v in ker_red] + [y_int + [W]]
    emb_red, _ = decimal_lll(emb, delta=Decimal('0.90'), max_steps=6000)
    best_y = y_int
    best_l1 = sum(abs(y_int[j]) * meta[j][3] for j in range(len(meta)))
    for v in emb_red:
        if abs(v[-1]) == W:
            cand = v[:-1] if v[-1] == W else [-x for x in v[:-1]]
            l1 = sum(abs(cand[j]) * meta[j][3] for j in range(len(meta)))
            if l1 < best_l1:
                best_l1 = l1
                best_y = cand
    for eq in range(len(rhs)):
        assert sum(cols[j][eq] * best_y[j] for j in range(len(best_y))) == K * rhs[eq]
    print(f"  R={R:2d}: K={K:2d}, dim={len(ker):2d}, det^(1/d)={root_det:8.2f}, l1={best_l1}, log2(l1)={math.log2(best_l1):.2f}", flush=True)
