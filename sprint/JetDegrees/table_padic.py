#!/usr/bin/env python3
"""
Fast exact p-adic obstruction finder using modular arithmetic mod p^E (with E large enough,
verified by checking no overflow of precision, or exact integers with common p-power denominator).
Wait: in Z_(p), every entry of column r is in p^{-vp(r!)} Z_(p).
Actually, if we multiply column r by p^{vp(r!)}, ALL entries are in Z_(p)!
Wait: if we work in Z / p^E Z where E > max_valuation_needed, Gaussian elimination over Z / p^E Z
(picking pivot with minimal vp) is EXACT as long as we never hit a pivot of valuation >= E!
Let's check! And we can verify any found lambda in exact arithmetic!
"""
import itertools

def vp_int(n, p):
    if n == 0:
        return 10**9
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

def exp_poly_mod_pE(a_tuple, R, p, E):
    """
    Compute c[n] * p^{vp_fact(n, p)} mod p^E for n = 0..R,
    where c[n] = [t^n] exp(sum_{j=1}^D a_j t^j).
    Actually simpler: compute n! * c[n] mod p^E? No, n! loses p-adic precision as n grows!
    Better: keep each c[n] as (val, unit_mod_pE) where c[n] = p^{val} * unit,
    OR simply represent c[n] * p^S mod p^{E+S} where S = vp_fact(R, p)!
    Since c[n] = (1/n) sum j a_j c[n-j], dividing by n reduces precision by vp_int(n, p).
    Total precision lost from n=1..R is AT MOST vp_fact(R, p)!!
    WAIT: even better! Since c[n] * p^{vp_fact(n, p)} is ALWAYS in Z_(p),
    if we track c[n] * p^{S} mod p^{E + 2*S} (with S = vp_fact(R, p)), we lose at most S digits of precision,
    so we keep >= E + S exact digits!!
    """
    D = len(a_tuple)
    S = vp_fact(R, p)
    W = E + 2 * S
    mod = p ** W
    # store x[n] = c[n] * p^S mod p^W
    x = [0] * (R + 1)
    x[0] = pow(p, S, mod)
    for n in range(1, R + 1):
        s = 0
        for j in range(1, min(D, n) + 1):
            aj = a_tuple[j - 1]
            if aj != 0:
                s = (s + j * aj * x[n - j]) % mod
        vn = vp_int(n, p)
        un = n // (p ** vn)
        # s must be divisible by p^vn (in exact arithmetic, x[n] is multiple of p^{S - vp_fact(n, p)} >= 1)
        assert s % (p ** vn) == 0
        s //= (p ** vn)
        # Note: after dividing by p^vn, precision is mod p^{W - vn}; multiply by un^{-1} mod p^W
        inv_un = pow(un, -1, mod)
        x[n] = (s * inv_un) % mod
    # Now x[n] is exact mod p^{W - S} = p^{E + S}, and c[n] = x[n] / p^S.
    # Return x[n] mod p^{E + S} (with shift S)
    mod_out = p ** (E + S)
    return [val % mod_out for val in x], S

def find_min_R(p, D, v_target, R_max, a_list, d_P_max=None, E=20):
    """
    Incrementally add columns r = 0, 1, ..., R_max and check when b mod p enters
    the saturated Z_(p)-column space!
    """
    if d_P_max is None:
        d_P_max = v_target
    S = vp_fact(R_max, p)
    # Wait: E needs to be larger than max p-adic lift in saturation.
    # Let's use E = max(25, 2*S + 10)
    E = max(E, 2 * S + 15)
    mod = p ** (E + S)
    
    # Precompute rows: each row is (u, c_scaled) where entry at col r is c_scaled[r - u] if r >= u else 0
    row_data = []
    b = []
    for a in a_list:
        cs, _ = exp_poly_mod_pE(a, R_max, p, E)
        for u in range(d_P_max + 1):
            row_data.append((u, cs))
            b.append(1 if u == v_target else 0)
    Nrows = len(row_data)
    
    # basis: list of (pidx, vec) where vec is mod p^E (representing Z_(p) vector), vec[pidx] == 1
    # Wait: keep full precision mod p^{E_work} where E_work = E + S!
    # Actually we only need to track precision of each basis vector; track `prec` = remaining precision.
    # Simpler: work mod p^M where M = E + S, and assert min_val < E // 2!
    M = E + S
    modM = p ** M
    basis = [] # (pidx, vec) with vec[pidx] == 1 mod p^M
    
    for r in range(R_max + 1):
        # Column r (scaled by p^S initially, wait: scaling a column by p^S doesn't change Q-colspace!)
        v = [cs[r - u] if r >= u else 0 for (u, cs) in row_data]
        # Reduce against existing basis
        for pidx, bvec in basis:
            fac = v[pidx]
            if fac != 0:
                v = [(v[j] - fac * bvec[j]) % modM for j in range(Nrows)]
        # Find min vp
        min_val = min(vp_int(x, p) for x in v)
        if min_val < M:
            assert min_val < M - 10, f"Precision warning at r={r}: min_val={min_val}, M={M}"
            p_pow = p ** min_val
            v = [x // p_pow for x in v]
            # Wait: after dividing by p^min_val, valid mod p^{M - min_val}, that's still >> 10
            pidx = next(j for j in range(Nrows) if v[j] % p != 0)
            inv = pow(v[pidx], -1, modM)
            v = [(x * inv) % modM for x in v]
            # Eliminate pidx from existing basis
            new_basis = []
            for opidx, obvec in basis:
                fac = obvec[pidx]
                if fac != 0:
                    obvec = [(obvec[j] - fac * v[j]) % modM for j in range(Nrows)]
                new_basis.append((opidx, obvec))
            new_basis.append((pidx, v))
            basis = new_basis
        
        if r >= v_target:
            # Check if b mod p is in span_{F_p}(basis mod p)
            w = [0] * Nrows
            for pidx, bvec in basis:
                if b[pidx] != 0:
                    for j in range(Nrows):
                        w[j] = (w[j] + bvec[j]) % p
            if all(w[j] == b[j] % p for j in range(Nrows)):
                return r
    return None

print("=== Table of R_v(p, D) ===")
for p in [2, 3, 5]:
    print(f"\nPrime p = {p}:")
    for D in [1, 2, 3, 4]:
        if p == 5 and D >= 4:
            continue
        if p == 3 and D >= 4:
            a_list = list(itertools.product(range(p), repeat=D))
        elif p == 5 and D == 3:
            a_list = list(itertools.product(range(p), repeat=D))
        elif p == 2:
            # use {0,1,2,3} for D<=3, {0,1} for D=4 to test!
            rng = 4 if D <= 3 else 2
            a_list = list(itertools.product(range(rng), repeat=D))
        else:
            a_list = list(itertools.product(range(p), repeat=D))
        
        R_max = 32 if p == 2 else (40 if p == 3 else 55)
        results = []
        for v in range(1, 6):
            if p == 5 and D == 3 and v > 3:
                continue
            r = find_min_R(p, D, v, R_max, a_list, d_P_max=v)
            results.append(f"v={v}:{r}")
        print(f"  D={D} (|a|={len(a_list)}): " + ", ".join(results))
