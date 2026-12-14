#!/usr/bin/env python3
"""
Test BOTH:
1) Check if the huge max_GS at R=15, 17 for D=2, v=2 collapses when we slightly enlarge
   the grid (e.g. a1 in -3..3, a2 in 0..3 -> 36 vars, or -4..4 x 0..4)!
2) Extract the dual polynomial F(x) (from the shortest vector of Lambda_0^*, i.e.,
   the dual of the longest GS vector!) at R=15 and evaluate Psi_F(a1, a2) outside the grid!
"""
import math
from decimal import Decimal, getcontext
from fractions import Fraction
from test_l1_growth import solve_exact_int_hnf
from test_exact_lll_D2 import build_even_D2, decimal_lll
from test_babai_D2 import babai_nearest_plane

getcontext().prec = 150

# Compare R=13 and R=15 across grid sizes!
for (a1_max, a2_max) in [(2, 2), (3, 2), (2, 3), (3, 3)]:
    print(f"\n=== Grid: a1 in -{a1_max}..{a1_max}, a2 in 0..{a2_max} ===", flush=True)
    for R_even in [10, 12, 14]:
        R = R_even + 1
        meta, cols, rhs = build_even_D2(R_even, a1_max, a2_max)
        K, y_int, ker = solve_exact_int_hnf(cols, rhs)
        ker_red, Bnorm = decimal_lll(ker, delta=Decimal('0.90'), max_steps=10000)
        y_red, max_gs = babai_nearest_plane(y_int, ker_red)
        l1 = sum(abs(y_red[j]) * meta[j][3] for j in range(len(meta)))
        print(f"  R={R:2d} (nvars={len(meta):2d}, dim={len(ker):2d}): K={K}, max_GS={max_gs:12.2f}, Babai_l1={l1}, log2(l1)={math.log2(l1):.2f}", flush=True)
