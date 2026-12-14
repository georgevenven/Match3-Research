#!/usr/bin/env python3
"""
1) Test minimum degree d of polynomial P(x) in Q[x] such that for ALL x in Z_(p):
     P(x) == x (mod p),  and  P^{(r)}(x) in p^e Z_(p) for all r >= 1.
   (Wait: by Taylor at 0, P(x) = sum_{n=0}^d a_n x^n / n! where a_n = P^{(n)}(0).
   So P^{(r)}(x) in p^e Z_(p) for all x in Z_(p) and r >= 1 is a linear condition on a_0..a_d!)
2) Test R_v(p, D) for p=2, D=5, v=5 (predicted: 2*32 + 16 + 8 + 4 = 92?!).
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

def min_deg_lifted_frob(p, e, d_max):
    """
    Find smallest d such that there exists P(x) = sum_{n=0}^d a_n x^n / n! with:
      P(x) == x (mod p) for x = 0..p^e-1 (or 0..d)
      P^{(r)}(x) == 0 (mod p^e) for r = 1..d, x = 0..p^e-1.
    Equivalently, rescale: let b_n = a_n / p^e (for n >= 1) and b_0 = a_0 / p, wait:
    Actually let's work directly with colspace over Z_(p):
    We want P in Q[x]_{<=d} such that:
      vector v_0(x) = P(x) - x in p Z_(p)  (i.e. (P(x) - x)/p in Z_(p), or P(x) == x mod p)
      vector v_r(x) = P^{(r)}(x) / p^{e-1} in p Z_(p)  (so P^{(r)}(x) in p^e Z_(p)!!).
    YES! Put target b: b[(0, x)] = x, b[(r, x)] = 0 for r >= 1,
    and matrix row (0, x) has entries x^n / n!,
    and matrix row (r, x) (r >= 1) has entries (1 / p^{e-1}) * x^{n-r} / (n-r)!
    Then M * a == b (mod p Z_(p)) iff P(x) == x (mod p) AND P^{(r)}(x) == 0 (mod p^e)!!
    """
    xs = list(range(min(p ** (e + 1), 27)))
    for d in range(1, d_max + 1):
        rows = []
        b = []
        for x in xs:
            # r = 0
            rows.append([Fraction(x**n, math.factorial(n)) for n in range(d + 1)])
            b.append(Fraction(x))
            # r = 1..d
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

for (p, e, dmax) in [(2, 1, 5), (2, 2, 10), (2, 3, 18), (3, 1, 6), (3, 2, 12), (3, 3, 30)]:
    d = min_deg_lifted_frob(p, e, dmax)
    print(f"p={p}, e={e}: min deg of P(x) == x (mod p) with P^(r) == 0 (mod p^e) is d = {d} (p^e = {p**e})", flush=True)
