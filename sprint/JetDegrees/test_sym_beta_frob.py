#!/usr/bin/env python3
"""
Test the SYMMETRIC Beta-Frobenius polynomial:
  J_{p, k}(x) = integral_0^x t^{p - 1 + k*p*(p-1)} (1 - t^{p*(p-1)})^k dt
  P_{p, k}(x) = J_{p, k}(x) / J_{p, k}(1)
Degree = p + 2*k*p*(p-1)!
Verify:
  1) P_{p, k}(x) == x (mod p) for ALL x in Z_(p)
  2) P_{p, k}^{(r)}(x) in p^{k+1} Z_(p) for ALL r >= 1 and ALL x in Z_(p)!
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

def test_symmetric_J(p, k):
    terms = []
    val1 = Fraction(0)
    for j in range(k + 1):
        deg = p + (k + j) * p * (p - 1)
        c = Fraction((-1) ** j * math.comb(k, j), deg)
        terms.append((deg, c))
        val1 += c
    terms = [(deg, c / val1) for (deg, c) in terms]
    max_deg = terms[-1][0]
    
    # Check P(x) == x (mod p) on x = 0..max_deg (wait: since P^(r) is p^{k+1}-integral,
    # checking x = 0..p-1 suffices once min_e >= 1, but let's check x = 0..min(max_deg, 40)!)
    ok_modp = True
    min_modp = 10**9
    for x in range(min(max_deg + 1, 50)):
        val = sum(c * (x ** deg) for deg, c in terms)
        v = vp_frac(val - x, p)
        if v < min_modp:
            min_modp = v
        if v < 1:
            ok_modp = False
            break
    
    # Check min vp of P^{(r)}(x) over r = 1..max_deg and x = 0..min(max_deg-r, 30)
    # Better: check ALL x in 0..p^2 (or 0..max_deg if small)
    min_e = 10**9
    worst = None
    cur_terms = list(terms)
    for r in range(1, max_deg + 1):
        cur_terms = [(deg - 1, c * deg) for deg, c in cur_terms if deg > 0]
        # Check on x = 0..min(max_deg - r, 25)
        xlim = max_deg - r + 1 if max_deg <= 60 else min(max_deg - r + 1, 25)
        for x in range(xlim):
            val = sum(c * (x ** deg) for deg, c in cur_terms)
            v = vp_frac(val, p)
            if v < min_e:
                min_e = v
                worst = (r, x)
    print(f"  p={p}, k={k} (deg={max_deg:3d}): P==x(mod p)={ok_modp} (min_v={min_modp}), vp(1/J(1))={-vp_frac(val1, p):2d}, min_e={min_e} (target k+1={k+1}, worst={worst})", flush=True)

for p in [2, 3, 5]:
    print(f"=== Prime p = {p} ===")
    kmax = 6 if p == 2 else (4 if p == 3 else 3)
    for k in range(kmax + 1):
        test_symmetric_J(p, k)
