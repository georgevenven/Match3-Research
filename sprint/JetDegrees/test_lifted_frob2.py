#!/usr/bin/env python3
"""
Check min degree d of P(x) == x (mod p) with P^(r)(x) in p^e Z_(p) for all r >= 1
for p=2, e=1..6 and p=3, e=1..4!
AND test our explicit candidate:
  What is P_{p, e}(x) = sum_{n=0}^d a_n x^n / n! ?
"""
import math
from fractions import Fraction
from test_lifted_frob import vp_frac

def min_deg_exact(p, e, d_start, d_max):
    # Note: a polynomial of degree d has P^(r)(x) in p^e Z_(p) for all x in Z_(p)
    # iff it holds for x = 0, 1, ..., d (Wait: by Mahler's basis binom(x, j) for j<=d,
    # a poly of degree <= d takes values in p^e Z_(p) on ALL of Z_(p) iff it does on {0, ..., d}!!).
    # THAT'S AN EXACT THEOREM (Mahler / finite differences)!!
    for d in range(d_start, d_max + 1):
        xs = list(range(d + 1))
        rows = []
        b = []
        for x in xs:
            rows.append([Fraction(x**n, math.factorial(n)) for n in range(d + 1)])
            b.append(Fraction(x))
            for r in range(1, d + 1):
                row = [Fraction(0)] * r + [Fraction(x**(n - r), math.factorial(n - r) * (p ** (e - 1))) for n in range(r, d + 1)]
                rows.append(row)
                b.append(Fraction(0))
        Nrows = len(rows)
        basis = []
        for col_idx in range(d + 1):
            v = [rows[i][col_idx] for i in range(Nrows)]
            for pidx, bvec in basis:
                if v[pidx] != 0:
                    fac = v[pidx]
                    v = [v[j] - fac * bvec[j] for j in range(Nrows)]
            min_val = min(vp_frac(z, p) for z in v)
            if min_val >= 10**8:
                continue
            scale = Fraction(1, p**min_val) if min_val > 0 else Fraction(p**(-min_val), 1)
            v = [z * scale for z in v]
            pidx = next(j for j in range(Nrows) if vp_frac(v[j], p) == 0)
            inv = Fraction(1) / v[pidx]
            v = [z * inv for z in v]
            new_basis = []
            for opidx, obvec in basis:
                if obvec[pidx] != 0:
                    fac = obvec[pidx]
                    obvec = [obvec[j] - fac * v[j] for j in range(Nrows)]
                new_basis.append((opidx, obvec))
            new_basis.append((pidx, v))
            basis = new_basis
        w = [Fraction(0)] * Nrows
        for pidx, bvec in basis:
            if b[pidx] != 0:
                for j in range(Nrows):
                    w[j] += b[pidx] * bvec[j]
        if all(vp_frac(w[j] - b[j], p) >= 1 for j in range(Nrows)):
            return d
    return None

print("=== Exact min degree d(p, e) (verified on ALL Z_(p) via {0..d}!) ===")
for p in [2, 3, 5]:
    res = []
    d_prev = p
    e_max = 6 if p == 2 else (4 if p == 3 else 2)
    for e in range(1, e_max + 1):
        d = min_deg_exact(p, e, d_prev, 26)
        res.append(f"e={e}:{d}")
        if d is not None:
            d_prev = d
    print(f"  p={p}: " + ", ".join(res), flush=True)
