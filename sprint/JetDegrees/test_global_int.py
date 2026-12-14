#!/usr/bin/env python3
"""
Compute an EXACT integer solution (A=1, K=1!) for:
  sum_{u,a} c_{u,a} t^u exp(sum_{j=1}^D a_j t^j) = O(t^{R+1}),
  sum_a c_{u,a} = delta_{u, v}  for u = 0..d_P,
and reduce its l1 norm using LLL!
First check whether ALL primes (not just p<=11) have min_K_local == 0 for D=2, v=2, R=7!
"""
import itertools, math
from fractions import Fraction

def exp_poly_int_scaled(a_tuple, R):
    """Return [r! * [t^r] exp(sum a_j t^j) for r=0..R] as EXACT INTEGERS!"""
    # Using Bell-type recurrence:
    # Let E_n = n! * c_n.
    # n * c_n = sum_{j=1}^D j * a_j * c_{n-j}
    # => E_n = (n-1)! * sum_{j=1}^D j * a_j * E_{n-j} / (n-j)!
    #        = sum_{j=1}^D j * a_j * (n-1)!/(n-j)! * E_{n-j}
    D = len(a_tuple)
    E = [0] * (R + 1)
    E[0] = 1
    for n in range(1, R + 1):
        s = 0
        fall = 1 # (n-1)! / (n-j)!
        for j in range(1, min(D, n) + 1):
            aj = a_tuple[j - 1]
            if aj != 0:
                s += j * aj * fall * E[n - j]
            fall *= (n - j)
        E[n] = s
    return E

def build_int_matrix(D, v_target, R, a_list, d_P):
    """
    Build integer matrix M of size (R + 1 + d_P + 1) x Nvars,
    where row r (0..R) is r! * [t^r](t^u exp(g_a)) = (r!/(r-u)!) * E[r-u],
    and row R+1+uu is delta_{uu, u}.
    RHS has 0 in rows 0..R and delta_{uu, v_target} in rows R+1..R+1+d_P.
    """
    meta = []
    cols = []
    fact = [math.factorial(k) for k in range(R + 1)]
    for a in a_list:
        E = exp_poly_int_scaled(a, R)
        for u in range(d_P + 1):
            meta.append((u, a))
            col = [0] * (R + 1 + d_P + 1)
            for r in range(u, R + 1):
                col[r] = (fact[r] // fact[r - u]) * E[r - u]
            col[R + 1 + u] = 1
            cols.append(col)
    rhs = [0] * (R + 1 + d_P + 1)
    rhs[R + 1 + v_target] = 1
    return meta, cols, rhs

def solve_exact_int_hnf(cols, rhs):
    """
    Use exact integer column-HNF (via Euclidean algorithm on rows!) to determine:
    1) Smallest K > 0 such that K * rhs in Z-span(cols)
    2) An explicit integer solution y to M * y = K * rhs
    3) A Z-basis of ker_Z(M) (the nullspace lattice!)
    """
    Neqs = len(rhs)
    Nvars = len(cols)
    # Work with augmented columns (vec, comb) where vec = M @ comb
    # For speed, only keep active cols; do integer Euclidean reduction row by row.
    vecs = [list(c) for c in cols]
    combs = [[1 if i == j else 0 for i in range(Nvars)] for j in range(Nvars)]
    
    pivots = [] # (eq, pvec, pcomb)
    active = list(range(Nvars))
    
    for eq in range(Neqs):
        # Repeat Euclidean reduction among active cols with vec[eq] != 0 until at most 1 nonzero!
        while True:
            nz = [idx for idx in active if vecs[idx][eq] != 0]
            if len(nz) <= 1:
                break
            # Pick smallest abs(vecs[idx][eq])
            pidx = min(nz, key=lambda idx: abs(vecs[idx][eq]))
            pval = vecs[pidx][eq]
            pvec = vecs[pidx]
            pcomb = combs[pidx]
            for idx in nz:
                if idx == pidx:
                    continue
                q = vecs[idx][eq] // pval
                if vecs[idx][eq] * pval < 0 and vecs[idx][eq] % pval != 0:
                    q += 1 # round toward zero or floor; floor is fine, |rem| < |pval|
                # Actually Python's // gives rem in [0, pval) if pval>0, (pval, 0] if pval<0, always |rem| < |pval|!
                q = vecs[idx][eq] // pval
                v = vecs[idx]
                c = combs[idx]
                for i in range(eq, Neqs):
                    v[i] -= q * pvec[i]
                for i in range(Nvars):
                    c[i] -= q * pcomb[i]
        nz = [idx for idx in active if vecs[idx][eq] != 0]
        if len(nz) == 1:
            pidx = nz[0]
            active.remove(pidx)
            # Ensure positive pivot
            if vecs[pidx][eq] < 0:
                vecs[pidx] = [-x for x in vecs[pidx]]
                combs[pidx] = [-x for x in combs[pidx]]
            pivots.append((eq, vecs[pidx], combs[pidx]))
    
    # Now remaining `active` cols have vec == 0, so combs[idx] for idx in active is a Z-basis of ker_Z(M)!
    ker_basis = [combs[idx] for idx in active]
    
    # Solve M * y = K * rhs over Q using pivots!
    rem = [Fraction(x) for x in rhs]
    y_q = [Fraction(0)] * Nvars
    for eq, pvec, pcomb in pivots:
        if rem[eq] != 0:
            fac = rem[eq] / pvec[eq]
            for i in range(eq, Neqs):
                rem[i] -= fac * pvec[i]
            for i in range(Nvars):
                y_q[i] += fac * pcomb[i]
    if any(x != 0 for x in rem):
        return None, None, ker_basis
    
    #Wait: is the denominator of y_q the EXACT minimum K?
    # YES! Because pivots form a Z-basis of M(Z^Nvars) in triangular form!
    # Wait: check! In triangular Z-basis, rhs in M(Z^Nvars) iff every fac is an integer!
    # Wait: K * rhs in M(Z^Nvars) iff K * fac is an integer for EVERY pivot!
    # Let's track the lcm of denominators of fac!
    rem2 = [Fraction(x) for x in rhs]
    K = 1
    for eq, pvec, pcomb in pivots:
        if rem2[eq] != 0:
            fac = rem2[eq] / pvec[eq]
            K = math.lcm(K, fac.denominator)
            for i in range(eq, Neqs):
                rem2[i] -= fac * pvec[i]
    y_int = [int(x * K) for x in y_q]
    return K, y_int, ker_basis

def lll_reduce(basis, delta=0.75):
    """Simple exact-Fraction LLL reduction on a list of integer vectors."""
    if not basis:
        return []
    B = [list(v) for v in basis]
    n = len(B)
    m = len(B[0])
    
    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))
    
    # Gram-Schmidt using floats for speed? Wait: vectors might have huge entries, use Fractions!
    def gs(B):
        Bstar = []
        mu = [[Fraction(0)] * n for _ in range(n)]
        Bnorm = [Fraction(0)] * n
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = dot(v, Bstar[j]) / Bnorm[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(m)]
            Bstar.append(v)
            Bnorm[i] = dot(v, v)
        return Bstar, mu, Bnorm
    
    Bstar, mu, Bnorm = gs(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                B[k] = [B[k][i] - q * B[j][i] for i in range(m)]
                Bstar, mu, Bnorm = gs(B)
        if Bnorm[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, Bnorm = gs(B)
            k = max(k - 1, 1)
    return B

def babai_reduce(y, ker_basis):
    """Reduce y modulo ker_basis using Babai nearest plane + greedy coordinate descent on l1 norm."""
    if not ker_basis:
        return y
    v = list(y)
    # First greedy 2-norm / 1-norm reduction
    for _ in range(5):
        improved = False
        for b in ker_basis:
            # Find integer q minimizing l1(v - q*b) or l2(v - q*b)
            bb = sum(x * x for x in b)
            if bb == 0: continue
            vb = sum(x * y for x, y in zip(v, b))
            q = round(vb / bb)
            if q != 0:
                cand = [v[i] - q * b[i] for i in range(len(v))]
                if sum(abs(x) for x in cand) < sum(abs(x) for x in v):
                    v = cand
                    improved = True
        if not improved:
            break
    return v

# Test D=2, v=2, R=7 with a in {0,1,2}^2 (just 9 exponents, 27 vars!)
for rng in [3, 4]:
    a_list = list(itertools.product(range(rng), repeat=2))
    meta, cols, rhs = build_int_matrix(2, 2, 7, a_list, 2)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    print(f"D=2, v=2, R=7, a in 0..{rng-1} ({len(meta)} vars): exact GLOBAL min K = {K}, ker dim = {len(ker)}")
    if K is not None and rng == 3:
        # Reduce y_int using LLL on ker!
        print(f"  raw l1(y) = {sum(abs(x) for x in y_int)}")
        ker_lll = lll_reduce(ker)
        y_red = babai_reduce(y_int, ker_lll)
        # Also try Kannan embedding to find short vector in y_int + ker!
        print(f"  reduced l1(y) = {sum(abs(x) for x in y_red)}")
        for j, val in enumerate(y_red):
            if val != 0:
                print(f"    {meta[j]}: {val}")
