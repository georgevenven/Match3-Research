#!/usr/bin/env python3
"""Print the exact polynomial P(x) with P(x) == x (mod p) and P^(r)(x) in p^e Z_(p) for r >= 1!"""
import math
from fractions import Fraction
from test_lifted_frob import vp_frac

def find_P(p, e, d):
    xs = list(range(min(p ** (e + 1), 32)))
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
        comb = [Fraction(0)] * (d + 1)
        comb[col_idx] = Fraction(1)
        for pidx, bvec, bcomb in basis:
            if v[pidx] != 0:
                fac = v[pidx]
                v = [v[j] - fac * bvec[j] for j in range(Nrows)]
                comb = [comb[k] - fac * bcomb[k] for k in range(d + 1)]
        min_val = min(vp_frac(z, p) for z in v)
        if min_val >= 10**8:
            continue
        scale = Fraction(1, p**min_val) if min_val > 0 else Fraction(p**(-min_val), 1)
        v = [z * scale for z in v]
        comb = [z * scale for z in comb]
        pidx = next(j for j in range(Nrows) if vp_frac(v[j], p) == 0)
        inv = Fraction(1) / v[pidx]
        v = [z * inv for z in v]
        comb = [z * inv for z in comb]
        new_basis = []
        for opidx, obvec, obcomb in basis:
            if obvec[pidx] != 0:
                fac = obvec[pidx]
                obvec = [obvec[j] - fac * v[j] for j in range(Nrows)]
                obcomb = [obcomb[k] - fac * comb[k] for k in range(d + 1)]
            new_basis.append((opidx, obvec, obcomb))
        new_basis.append((pidx, v, comb))
        basis = new_basis
    w = [Fraction(0)] * Nrows
    a = [Fraction(0)] * (d + 1)
    for pidx, bvec, bcomb in basis:
        if b[pidx] != 0:
            for j in range(Nrows):
                w[j] += b[pidx] * bvec[j]
            for k in range(d + 1):
                a[k] += b[pidx] * bcomb[k]
    ok = all(vp_frac(w[j] - b[j], p) >= 1 for j in range(Nrows))
    if not ok:
        return None
    # P(x) = sum a[n] x^n / n!
    return [a[n] / math.factorial(n) for n in range(d + 1)]

for (p, e, d) in [(2, 2, 4), (2, 3, 6), (2, 4, 8), (2, 4, 10), (3, 2, 9), (3, 3, 15)]:
    coeffs = find_P(p, e, d)
    print(f"p={p}, e={e}, d={d}: found={coeffs is not None}")
    if coeffs:
        # reduce coeffs mod p^{e+3} in Z_(p)? Note coeffs can have negative vp!
        for n, c in enumerate(coeffs):
            if c != 0:
                print(f"  x^{n}: vp={vp_frac(c, p)}, c*n! vp={vp_frac(c*math.factorial(n), p)}")
