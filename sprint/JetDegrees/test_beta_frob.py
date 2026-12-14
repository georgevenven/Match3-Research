#!/usr/bin/env python3
"""
Test the explicit closed-form polynomial:
  I_{p, k}(x) = integral_0^x t^{p^2 - 1} (1 - t^{p(p-1)})^k dt
  P_{p, k}(x) = I_{p, k}(x) / I_{p, k}(1)
for p = 2, 3, 5 and k = 0..8!
Compute the EXACT minimum p-adic valuation of P_{p, k}^{(r)}(x) over all r >= 1 and all x in Z_(p)
(exact via testing x = 0..deg(P)!) AND check P_{p, k}(x) == x (mod p)!
"""
import math
from fractions import Fraction

def vp_int(n, p):
    if n == 0: return 10**9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def vp_frac(q, p):
    if q == 0: return 10**9
    return vp_int(abs(q.numerator), p) - vp_int(q.denominator, p)

def test_explicit_P(p, k):
    # I_{p, k}(x) = sum_{j=0}^k (-1)^j comb(k, j) x^{p^2 + j*p*(p-1)} / (p^2 + j*p*(p-1))
    terms = []
    val1 = Fraction(0)
    for j in range(k + 1):
        deg = p * p + j * p * (p - 1)
        c = Fraction((-1) ** j * math.comb(k, j), deg)
        terms.append((deg, c))
        val1 += c
    # Normalize by val1
    terms = [(deg, c / val1) for (deg, c) in terms]
    max_deg = terms[-1][0]
    
    # Check P(x) == x (mod p) for x = 0..max_deg
    ok_modp = True
    for x in range(max_deg + 1):
        val = sum(c * (x ** deg) for deg, c in terms)
        if vp_frac(val - x, p) < 1:
            ok_modp = False
            break
    
    # Compute min vp of P^{(r)}(x) over r = 1..max_deg and x = 0..max_deg
    # Note: P^{(r)}(x) = sum c * (deg! / (deg-r)!) * x^{deg-r}
    min_e = 10**9
    worst = None
    cur_terms = list(terms)
    for r in range(1, max_deg + 1):
        cur_terms = [(deg - 1, c * deg) for deg, c in cur_terms if deg > 0]
        # Check on x = 0..max_deg - r (Mahler!)
        for x in range(max_deg - r + 1):
            val = sum(c * (x ** deg) for deg, c in cur_terms)
            v = vp_frac(val, p)
            if v < min_e:
                min_e = v
                worst = (r, x)
    print(f"  p={p}, k={k} (deg={max_deg:3d}): P==x(mod p)={ok_modp}, vp(1/I(1))={-vp_frac(val1, p):2d}, EXACT min_e = {min_e} (worst r,x={worst})")

for p in [2, 3, 5]:
    print(f"=== Prime p = {p} ===")
    kmax = 8 if p == 2 else (5 if p == 3 else 3)
    for k in range(kmax + 1):
        test_explicit_P(p, k)
