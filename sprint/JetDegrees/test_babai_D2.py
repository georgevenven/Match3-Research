#!/usr/bin/env python3
"""
Compute exact Babai nearest plane of y_int modulo LLL-reduced ker_red!
Also print the MAX Gram-Schmidt norm ||b*_i|| of ker_red (which upper bounds covering radius!).
"""
import math
from decimal import Decimal, getcontext
from test_l1_growth import solve_exact_int_hnf
from test_exact_lll_D2 import build_even_D2, decimal_lll

getcontext().prec = 150

def babai_nearest_plane(target, basis):
    """Exact Decimal Babai nearest plane reduction of target modulo basis."""
    n = len(basis)
    m = len(target)
    # Compute GS of basis
    Bstar = [[Decimal(0)] * m for _ in range(n)]
    Bnorm = [Decimal(0)] * n
    for i in range(n):
        v = [Decimal(x) for x in basis[i]]
        for j in range(i):
            if Bnorm[j] > 0:
                c = sum(v[l] * Bstar[j][l] for l in range(m)) / Bnorm[j]
                for l in range(m):
                    v[l] -= c * Bstar[j][l]
        Bstar[i] = v
        Bnorm[i] = sum(x * x for x in v)
    
    w = list(target)
    for i in range(n - 1, -1, -1):
        if Bnorm[i] > 0:
            c = sum(Decimal(w[l]) * Bstar[i][l] for l in range(m)) / Bnorm[i]
            q = int(c.to_integral_value())
            if q != 0:
                bi = basis[i]
                w = [w[l] - q * bi[l] for l in range(m)]
    max_gs = math.sqrt(max(float(x) for x in Bnorm))
    return w, max_gs

print("=== BABAI NEAREST PLANE ON EVEN D=2, v=2 (24 vars: a1 in -2..2, a2 in 0..2) ===")
for R_even in [6, 8, 10, 12, 14, 16]:
    R = R_even + 1
    meta, cols, rhs = build_even_D2(R_even, 2, 2)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    ker_red, Bnorm = decimal_lll(ker, delta=Decimal('0.98'), max_steps=20000)
    y_red, max_gs = babai_nearest_plane(y_int, ker_red)
    for eq in range(len(rhs)):
        assert sum(cols[j][eq] * y_red[j] for j in range(len(y_red))) == K * rhs[eq]
    l1 = sum(abs(y_red[j]) * meta[j][3] for j in range(len(meta)))
    print(f"  R={R:2d}: K={K:2d}, dim={len(ker):2d}, max_GS={max_gs:10.2f}, Babai_l1={l1}, log2(l1)={math.log2(l1):.2f}", flush=True)
