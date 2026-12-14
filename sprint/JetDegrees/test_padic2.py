#!/usr/bin/env python3
"""
Check p=2,3,5 with D=2,3 and v=2,3 up to larger R, AND check larger a_vals (mod p^2)!
Also extract the exact linear functional lambda (the differential/jet operator!) when obstructed,
AND extract the explicit vanishing example when NOT obstructed!
"""
import itertools
from fractions import Fraction

def vp(q, p):
    if q == 0:
        return 10**9
    num, den = abs(q.numerator), q.denominator
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v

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

def solve_padic(p, D, v_target, R, a_list, d_P):
    """
    Returns (obstructed, lambda_vec_or_None).
    Uses exact p-adic saturation tracking column combinations so we get lambda explicitly!
    """
    rows = []
    b = []
    meta = []
    for a in a_list:
        c = exp_poly_coeffs(a, R)
        for u in range(d_P + 1):
            row = [Fraction(0)] * u + c[:R + 1 - u]
            rows.append(row)
            b.append(1 if u == v_target else 0)
            meta.append((u, a))
    Nrows = len(rows)
    
    # basis entries: (pivot_idx, vec, comb) where vec = M @ comb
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
    return ok, lam if ok else None

# Test 1: p=2, D=2, v=2 with a in {0,1,2,3}^2 (mod 4!)
print("=== Test 1: p=2, D=2, v=2, a in {0,1,2,3}^2 ===")
a_list = list(itertools.product(range(4), repeat=2))
for R in range(4, 15):
    ok, lam = solve_padic(2, 2, 2, R, a_list, 2)
    print(f"  R={R}: obstructed={ok}")
    if ok:
        print("   lambda:", [(k, str(lam[k])) for k in range(len(lam)) if lam[k] != 0])
        break

# Test 2: p=3, D=2, v=2 with a in {0,1,2}^2 and then {0..8}^2 (Wait: 9^2=81 is fast!)
print("\n=== Test 2: p=3, D=2, v=2, a in {0,1,2}^2 ===")
a_list = list(itertools.product(range(3), repeat=2))
for R in [16, 17, 18, 19, 20]:
    ok, lam = solve_padic(3, 2, 2, R, a_list, 2)
    print(f"  R={R}: obstructed={ok}")
    if ok:
        print("   lambda:", [(k, str(lam[k])) for k in range(len(lam)) if lam[k] != 0])
        break

# Test 2b: verify that lambda on a in {0..8}^2 (mod 9)!!
print("\n=== Test 2b: p=3, D=2, v=2, a in {0..5}^2 at R=18..20 ===")
a_list = list(itertools.product(range(6), repeat=2))
for R in [17, 18, 19, 20, 21]:
    ok, lam = solve_padic(3, 2, 2, R, a_list, 2)
    print(f"  R={R}: obstructed={ok}")
    if ok:
        print("   lambda:", [(k, str(lam[k])) for k in range(len(lam)) if lam[k] != 0])
        break

# Test 3: p=2, D=2, v=3 with a in {0,1,2,3}^2
print("\n=== Test 3: p=2, D=2, v=3, a in {0,1,2,3}^2 ===")
a_list = list(itertools.product(range(4), repeat=2))
for R in range(8, 22):
    ok, lam = solve_padic(2, 2, 3, R, a_list, 3)
    print(f"  R={R}: obstructed={ok}")
    if ok:
        print("   lambda:", [(k, str(lam[k])) for k in range(len(lam)) if lam[k] != 0])
        break
