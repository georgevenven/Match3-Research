#!/usr/bin/env python3
"""
Test if the single-prime obstruction F(x) for ANY (p, D, v) lies in the span of
  F_m(x) = (x - x^p)^m / m!
for m <= M_max!
Compute Psi_{F_m}(a_1, ..., a_D) = exp(sum_{j=2}^D a_j d_x^j) F_m(a_1)
and check what minimal M_max gives a Z_(p)-combination (with coeff of F_v equal to 1,
and all other coeffs divisible by p^e so that all derivatives in a_1 vanish mod p!)
that vanishes mod p on Z_(p)^D!
Wait: even simpler — since F_m^{(u)}(a_1) == delta_{u, m} (mod p) for ALL u,
if F(x) = F_v(x) + sum_{m != v} c_m F_m(x) with c_m in p * Z_(p) (Wait: actually c_m can be
p^{e_m} * u_m with e_m >= 1!), let's check what minimal M_max works!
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

def vp_frac(q, p):
    if q == 0: return 10**9
    return vp_int(abs(q.numerator), p) - vp_int(q.denominator, p)

def poly_mul(a, b):
    c = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0: continue
        for j, bj in enumerate(b):
            if bj != 0:
                c[i + j] += ai * bj
    return c

def poly_pow(a, m):
    res = [Fraction(1)]
    base = list(a)
    while m > 0:
        if m & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        m >>= 1
    return res

def poly_deriv(a, k=1):
    res = list(a)
    for _ in range(k):
        if len(res) <= 1:
            return [Fraction(0)]
        res = [res[i] * i for i in range(1, len(res))]
    return res

def poly_eval(a, x):
    s = Fraction(0)
    xp = Fraction(1)
    for c in a:
        s += c * xp
        xp *= x
    return s

def eval_psi_Fm(p, D, m, a_tuple):
    """Evaluate Psi_{F_m}(a_1, ..., a_D) = sum_{n_2..n_D} prod(a_j^{n_j}/n_j!) F_m^{(sum j n_j)}(a_1)."""
    # Build F_m(x) = (x - x^p)^m / m!
    Q = [Fraction(0)] * (p + 1)
    Q[1] = Fraction(1)
    Q[p] = Fraction(-1)
    Fm = poly_pow(Q, m)
    fm_den = math.factorial(m)
    Fm = [c / fm_den for c in Fm]
    deg = len(Fm) - 1
    
    # Precompute derivatives F_m^{(N)}(a_1) for N = 0..deg
    a1 = a_tuple[0]
    derivs = []
    cur = Fm
    for N in range(deg + 1):
        derivs.append(poly_eval(cur, a1))
        cur = poly_deriv(cur, 1)
    
    # Enumerate all (n_2, ..., n_D) with sum j n_j <= deg
    # Wait: even better, compute coefficients of exp(sum_{j=2}^D a_j t^j) up to t^deg!
    # Because sum_{n_2..n_D} prod(a_j^{n_j}/n_j!) * derivs[sum j n_j]
    #   = sum_{N=0}^{deg} ([t^N] exp(sum_{j=2}^D a_j t^j)) * derivs[N]!!
    c = [Fraction(0)] * (deg + 1)
    c[0] = Fraction(1)
    for N in range(1, deg + 1):
        s = Fraction(0)
        for j in range(2, min(D, N) + 1):
            aj = a_tuple[j - 1]
            if aj != 0:
                s += j * aj * c[N - j]
        c[N] = s / N
    return sum(c[N] * derivs[N] for N in range(deg + 1))

# Verify our closed-form theorem for D=2, v=2 AND D=3, v=2 at p=2, 3, 5!
for p in [2, 3, 5]:
    for D in [2, 3]:
        ok = True
        for a in itertools.product(range(p), repeat=D):
            val = eval_psi_Fm(p, D, 2, a) - math.factorial(p) * eval_psi_Fm(p, D, 2 * p, a)
            if vp_frac(val, p) < 1:
                ok = False
                print(f"FAIL at p={p}, D={D}, a={a}: val={val}")
                break
        print(f"Closed form F_2 - p! F_{{2p}} at p={p}, D={D}: ALL in p*Z_(p)? {ok}")

# Now test if F_3 + sum_{m} c_m F_m works for p=3, D=3, v=3 up to m = 21 (deg = 63)!
print("\n=== Testing F_m-basis for p=3, D=3, v=3 (a in {0,1,2}^3, u=0..3) ===")
p, D, v_target = 3, 3, 3
a_list = list(itertools.product(range(p), repeat=D))
# Build columns for m = 1..25 (each column is [d_{a1}^u Psi_{F_m}(a) for a in a_list, u in 0..3])
# Wait: d_{a1}^u Psi_{F_m} is just replacing Fm by Fm^{(u)}!
def eval_psi_Fm_derivs(p, D, m, a_list, max_u):
    Q = [Fraction(0)] * (p + 1)
    Q[1] = Fraction(1)
    Q[p] = Fraction(-1)
    Fm = poly_pow(Q, m)
    fm_den = math.factorial(m)
    Fm = [c / fm_den for c in Fm]
    deg = len(Fm) - 1
    # Precompute all derivatives of Fm as polynomials
    F_derivs = [Fm]
    for _ in range(deg):
        F_derivs.append(poly_deriv(F_derivs[-1], 1))
    col = []
    for a in a_list:
        a1 = a[0]
        # exp(sum_{j>=2} a_j t^j) coeffs up to deg
        c = [Fraction(0)] * (deg + 1)
        c[0] = Fraction(1)
        for N in range(1, deg + 1):
            s = Fraction(0)
            for j in range(2, min(D, N) + 1):
                aj = a[j - 1]
                if aj != 0:
                    s += j * aj * c[N - j]
            c[N] = s / N
        vals_a1 = [poly_eval(F_derivs[k], a1) for k in range(deg + 1)]
        for u in range(max_u + 1):
            val = sum(c[N] * vals_a1[N + u] for N in range(deg + 1 - u))
            col.append(val)
    return col

b = []
for a in a_list:
    for u in range(v_target + 1):
        b.append(Fraction(1) if u == v_target else Fraction(0))

Nrows = len(b)
basis = []
for m in range(1, 25):
    col = eval_psi_Fm_derivs(p, D, m, a_list, v_target)
    v = list(col)
    comb = [Fraction(0)] * 25
    comb[m] = Fraction(1)
    for pidx, bvec, bcomb in basis:
        if v[pidx] != 0:
            fac = v[pidx]
            v = [v[j] - fac * bvec[j] for j in range(Nrows)]
            comb = [comb[k] - fac * bcomb[k] for k in range(25)]
    min_val = min(vp_frac(x, p) for x in v)
    if min_val < 10**8:
        scale = Fraction(1, p**min_val) if min_val > 0 else Fraction(p**(-min_val), 1)
        v = [x * scale for x in v]
        comb = [x * scale for x in comb]
        pidx = next(j for j in range(Nrows) if vp_frac(v[j], p) == 0)
        inv = Fraction(1) / v[pidx]
        v = [x * inv for x in v]
        comb = [x * inv for x in comb]
        new_basis = []
        for opidx, obvec, obcomb in basis:
            if obvec[pidx] != 0:
                fac = obvec[pidx]
                obvec = [obvec[j] - fac * v[j] for j in range(Nrows)]
                obcomb = [obcomb[k] - fac * comb[k] for k in range(25)]
            new_basis.append((opidx, obvec, obcomb))
        new_basis.append((pidx, v, comb))
        basis = new_basis
    
    w = [Fraction(0)] * Nrows
    lam = [Fraction(0)] * 25
    for pidx, bvec, bcomb in basis:
        if b[pidx] != 0:
            for j in range(Nrows):
                w[j] += b[pidx] * bvec[j]
            for k in range(25):
                lam[k] += b[pidx] * bcomb[k]
    if all(vp_frac(w[j] - b[j], p) >= 1 for j in range(Nrows)):
        print(f"FOUND in F_m basis at M_max = {m} (deg = {m * p})!!")
        for k in range(1, m + 1):
            if lam[k] != 0:
                print(f"  m={k:2d}: vp={vp_frac(lam[k], p)}, val={lam[k]}")
        break
else:
    print("Not found up to M_max = 24!")
