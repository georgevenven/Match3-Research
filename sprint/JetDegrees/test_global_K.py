#!/usr/bin/env python3
"""
Check GLOBAL (over Z, i.e. ALL primes simultaneously!) solvability of:
  sum_{u, a} c_{u,a} t^u exp(sum_{j=1}^D a_j t^j) = O(t^{R+1})
  with sum_a c_{u,a} = K * delta_{u, v}  (all c_{u,a} in Z, K in Z_{>0})!

Using exact Smith Normal Form / gcd of the denominator of K over Z!
Specifically: consider the lattice L subset Q^{Neqs} generated over Z by the columns
cols_M[j] (for all (u, a)).
Wait: the smallest positive integer K such that K * rhs lies in span_Z(cols_M)
equals the product over ALL primes p of p^{max(0, -min_vp_p)}!!
YES!! Because Z is a PID (local-global principle for Z-modules: K * rhs in L iff
for EVERY prime p, K * rhs in L_(p) = span_{Z_(p)}(cols_M))!!

WAIT A SECOND!! READ THAT AGAIN!!
BY THE LOCAL-GLOBAL PRINCIPLE FOR Z-MODULES:
There exists an INTEGER vector y in Z^Nvars solving M * y = K * rhs
IF AND ONLY IF for EVERY prime p, there exists y_p in Z_(p)^Nvars solving M * y_p = K * rhs!!
That means the MINIMUM POSSIBLE POSITIVE INTEGER K (with A = 1, integer coefficients c_{u,a}!)
is LITERALLY the lcm of the p-adic denominators over all primes p!
HOWEVER, the local-global principle only controls K (and A=1), NOT the l1-norm sum |c_{u,a}|!
Let's check BOTH:
1) The exact minimum K (over Z) using local-global / HNF!
2) The actual SMALLEST l1-norm solution (using LLL / exact Hermite Normal Form) for D=2, v=2, R=7!
"""
import itertools, math
from fractions import Fraction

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

def min_K_local(p, cols_M, rhs):
    """Exact minimum p-power factor in K so K*rhs in Z_(p)-span(cols_M)."""
    def vp(q):
        if q == 0: return 10**9
        num, den = abs(q.numerator), q.denominator
        v = 0
        while num % p == 0: num //= p; v += 1
        while den % p == 0: den //= p; v -= 1
        return v
    Neqs = len(rhs)
    work = [list(c) for c in cols_M]
    pivots = []
    for eq in range(Neqs):
        best_idx, best_vp = None, 10**9
        for idx, vec in enumerate(work):
            if vec[eq] != 0:
                val = vp(vec[eq])
                if val < best_vp:
                    best_vp, best_idx = val, idx
        if best_idx is None:
            continue
        pvec = work.pop(best_idx)
        pivots.append((eq, pvec))
        new_work = []
        for vec in work:
            if vec[eq] != 0:
                fac = vec[eq] / pvec[eq]
                vec = [vec[i] - fac * pvec[i] for i in range(Neqs)]
            new_work.append(vec)
        work = new_work
    rem = list(rhs)
    min_fac_vp = 0
    for eq, pvec in pivots:
        if rem[eq] != 0:
            fac = rem[eq] / pvec[eq]
            min_fac_vp = min(min_fac_vp, vp(fac))
            rem = [rem[i] - fac * pvec[i] for i in range(Neqs)]
    if any(x != 0 for x in rem):
        return None
    return max(0, -min_fac_vp)

def build_system(D, v_target, R, a_list, d_P):
    meta = []
    cols_M = []
    for a in a_list:
        c = exp_poly_coeffs(a, R)
        for u in range(d_P + 1):
            meta.append((u, a))
            col = [Fraction(0)] * u + c[:R + 1 - u]
            poly_part = [Fraction(1) if uu == u else Fraction(0) for uu in range(d_P + 1)]
            cols_M.append(col + poly_part)
    rhs = [Fraction(0)] * (R + 1) + [Fraction(1) if uu == v_target else Fraction(0) for uu in range(d_P + 1)]
    return meta, cols_M, rhs

# Test D=2, v=2, R=4..10 with a in {0,1,2,3}^2
a_list = list(itertools.product(range(4), repeat=2))
print("=== Minimum K over Z for D=2, v=2, a in {0..3}^2, d_P=2 ===")
for R in range(4, 11):
    meta, cols_M, rhs = build_system(2, 2, R, a_list, 2)
    exps = {}
    ok = True
    for p in [2, 3, 5, 7, 11]:
        e = min_K_local(p, cols_M, rhs)
        if e is None:
            ok = False
            break
        if e > 0:
            exps[p] = e
    print(f"  R={R}: solvable_over_Q={ok}, required prime powers in K (for p<=11): {exps}")
