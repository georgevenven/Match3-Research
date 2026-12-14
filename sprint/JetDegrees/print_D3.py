#!/usr/bin/env python3
"""Print the exact tiny integer solutions for D=3, v=3 at R=8, 10, 12!"""
import itertools
from test_l1_growth import build_int_matrix, solve_exact_int_hnf, lll_int_float

a_list3 = list(itertools.product(range(2), repeat=3))
for R in [8, 10, 12]:
    meta, cols, rhs = build_int_matrix(3, 3, R, a_list3, 3)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    best_y = y_int
    best_l1 = sum(abs(x) for x in y_int)
    for W in [10, 1000]:
        emb = [v + [0] for v in ker] + [best_y + [W]]
        emb_red = lll_int_float(emb, delta=0.99)
        for v in emb_red:
            if abs(v[-1]) == W:
                cand = v[:-1] if v[-1] == W else [-x for x in v[:-1]]
                l1 = sum(abs(x) for x in cand)
                if l1 < best_l1:
                    best_l1 = l1
                    best_y = cand
    print(f"\n=== D=3, v=3, R={R}: K={K}, l1={best_l1} ===")
    by_a = {}
    for j, val in enumerate(best_y):
        if val != 0:
            u, a = meta[j]
            by_a.setdefault(a, {})[u] = val
    for a in sorted(by_a):
        poly_str = " + ".join(f"{c}*t^{u}" for u, c in sorted(by_a[a].items()))
        print(f"  exp({a[0]}t + {a[1]}t^2 + {a[2]}t^3): {poly_str}")
