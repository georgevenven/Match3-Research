#!/usr/bin/env python3
"""
Reduce lambda_k modulo p^{v_p(k!) + 1} to see the EXACT clean operator!
Also test p=2, D=2,3,4 for v=1,2,3,4,5 and p=3, D=2,3 for v=1,2,3!
Wait: we can even do the linear algebra DIRECTLY in Z / p^M Z or exact Fractions,
Wait: let's first print the cleaned lambdas for p=2,3!
"""
import itertools, math
from fractions import Fraction

def vp_int(n, p):
    if n == 0: return 10**9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def vp_fact(k, p):
    v = 0
    pk = p
    while pk <= k:
        v += k // pk
        pk *= p
    return v

def vp(q, p):
    if q == 0: return 10**9
    return vp_int(abs(q.numerator), p) - vp_int(q.denominator, p)

def mod_pe(q, p, e):
    """Reduce q in Z_(p) modulo p^e."""
    if e <= 0:
        return 0
    mod = p ** e
    num = q.numerator % mod
    den = q.denominator % mod
    return (num * pow(den, -1, mod)) % mod

def exp_poly_coeffs(a_tuple, R):
    D = len(a_tuple)
    c = [Fraction(0)] * (R + 1)
    c[0] = Fraction(1)
    for n in range(1, R + 1):
        s = Fraction(0)
        for j in range(1, min(D, n) + 1):
            if a_tuple[j - 1] != 0:
                s += j * a_tuple[j - 1] * c[n - j]
        c[n] = s / n
    return c

def find_clean_lambda(p, D, v_target, R, a_list, d_P):
    """
    Note: for every k, [t^k](t^u exp(g)) has p-denominator at most p^{vp_fact(k - u, p)} <= p^{vp_fact(k, p)}.
    Wait: let's rescale column k by p^{vp_fact(k, p)} so ALL entries are in Z_(p)!
    Wait: can lambda_k have negative p-valuation? No, if u=k and a=0, [t^k](t^k e^0) = 1,
    so lambda_k itself must be in Z_(p) if d_P >= k!
    Even if d_P < k, let's check if we test u up to min(d_P, R), or u up to R!
    WAIT A SECOND!
    In our problem, individual P_i(t) can have arbitrary degree (or deg <= R)!
    Let's test BOTH d_P = v_target AND d_P = R!!
    """
    rows = []
    b = []
    for a in a_list:
        c = exp_poly_coeffs(a, R)
        for u in range(d_P + 1):
            row = [Fraction(0)] * u + c[:R + 1 - u]
            rows.append(row)
            b.append(1 if u == v_target else 0)
    Nrows = len(rows)
    
    # Build basis of saturated colspace
    basis = []
    for r in range(R + 1):
        v = [rows[i][r] for i in range(Nrows)]
        comb = [Fraction(0)] * (R + 1)
        comb[r] = Fraction(1)
        for pidx, bvec, bcomb in basis:
            if v[pidx] != 0:
                fac = v[pidx]
                v = [v[j] - fac * bvec[j] for j in range(Nrows)]
                comb = [comb[k] - fac * bcomb[k] for k in range(R + 1)]
        min_val = min(vp(x, p) for x in v)
        if min_val >= 10**8:
            continue
        scale = Fraction(1, p**min_val) if min_val > 0 else Fraction(p**(-min_val), 1)
        v = [x * scale for x in v]
        comb = [x * scale for x in comb]
        pidx = next(j for j in range(Nrows) if vp(v[j], p) == 0)
        inv = Fraction(1, 1) / v[pidx]
        v = [x * inv for x in v]
        comb = [x * inv for x in comb]
        new_basis = []
        for opidx, obvec, obcomb in basis:
            if obvec[pidx] != 0:
                fac = obvec[pidx]
                obvec = [obvec[j] - fac * v[j] for j in range(Nrows)]
                obcomb = [obcomb[k] - fac * comb[k] for k in range(R + 1)]
            new_basis.append((opidx, obvec, obcomb))
        new_basis.append((pidx, v, comb))
        basis = new_basis

    w = [Fraction(0)] * Nrows
    lam = [Fraction(0)] * (R + 1)
    for pidx, bvec, bcomb in basis:
        if b[pidx] != 0:
            for j in range(Nrows):
                w[j] += b[pidx] * bvec[j]
            for k in range(R + 1):
                lam[k] += b[pidx] * bcomb[k]
    ok = all(vp(w[j] - b[j], p) >= 1 for j in range(Nrows))
    if not ok:
        return False, None
    # Clean lambda_k mod p^{vp_fact(k, p) + 1}
    clean = []
    for k in range(R + 1):
        if vp(lam[k], p) < 0:
            clean.append((k, f"NEG_VP({lam[k]})"))
        else:
            e = vp_fact(k, p) + 1
            val = mod_pe(lam[k], p, e)
            if val != 0:
                # represent symmetrically in (-p^e/2, p^e/2]
                mod = p ** e
                if val > mod // 2:
                    val -= mod
                # write in terms of p^v * c
                vpk = vp_int(abs(val), p)
                clean.append((k, f"{val} (p^{vpk} * {val // p**vpk}, max_e={e})"))
    return True, clean

for (p, D, v, R, arange, dP_mode) in [
    (2, 2, 2, 8, 4, 'v'),
    (2, 2, 2, 8, 4, 'R'),
    (3, 2, 2, 18, 3, 'v'),
    (3, 2, 2, 18, 3, 'R'),
    (2, 2, 3, 10, 4, 'v'),
    (2, 2, 3, 10, 4, 'R'),
    (2, 2, 3, 12, 4, 'R'),
]:
    a_list = list(itertools.product(range(arange), repeat=D))
    d_P = v if dP_mode == 'v' else R
    ok, clean = find_clean_lambda(p, D, v, R, a_list, d_P)
    print(f"p={p}, D={D}, v={v}, R={R}, a in 0..{arange-1}, d_P={d_P}: ok={ok}")
    if ok:
        for item in clean:
            print("  ", item)
