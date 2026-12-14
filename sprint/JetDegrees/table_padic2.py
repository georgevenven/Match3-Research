#!/usr/bin/env python3
"""
Compute R_v(p, D) for:
  - p=3, D=3, v=3 (up to R=90)
  - p=2, D=4, v=4 (up to R=80)
  - p=2, D=3, v=1..6 (up to R=50)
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
    D = len(a_tuple)
    S = vp_fact(R, p)
    W = E + 2 * S
    mod = p ** W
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
        assert s % (p ** vn) == 0
        s //= (p ** vn)
        inv_un = pow(un, -1, mod)
        x[n] = (s * inv_un) % mod
    mod_out = p ** (E + S)
    return [val % mod_out for val in x], S

def find_min_R_fast(p, D, v_target, R_max, a_list, d_P_max=None):
    if d_P_max is None:
        d_P_max = v_target
    S = vp_fact(R_max, p)
    E = 2 * S + 20
    M = E + S
    modM = p ** M
    
    row_data = []
    b = []
    for a in a_list:
        cs, _ = exp_poly_mod_pE(a, R_max, p, E)
        for u in range(d_P_max + 1):
            row_data.append((u, cs))
            b.append(1 if u == v_target else 0)
    Nrows = len(row_data)
    
    basis = []
    for r in range(R_max + 1):
        v = [cs[r - u] if r >= u else 0 for (u, cs) in row_data]
        for pidx, bvec in basis:
            fac = v[pidx]
            if fac != 0:
                v = [(v[j] - fac * bvec[j]) % modM for j in range(Nrows)]
        min_val = min(vp_int(x, p) for x in v)
        if min_val < M:
            assert min_val < M - 10, f"Precision hit at r={r}: min_val={min_val}, M={M}"
            p_pow = p ** min_val
            v = [x // p_pow for x in v]
            pidx = next(j for j in range(Nrows) if v[j] % p != 0)
            inv = pow(v[pidx], -1, modM)
            v = [(x * inv) % modM for x in v]
            new_basis = []
            for opidx, obvec in basis:
                fac = obvec[pidx]
                if fac != 0:
                    obvec = [(obvec[j] - fac * v[j]) % modM for j in range(Nrows)]
                new_basis.append((opidx, obvec))
            new_basis.append((pidx, v))
            basis = new_basis
        if r >= v_target:
            w = [0] * Nrows
            for pidx, bvec in basis:
                if b[pidx] != 0:
                    for j in range(Nrows):
                        w[j] = (w[j] + bvec[j]) % p
            if all(w[j] == b[j] % p for j in range(Nrows)):
                return r
    return None

# 1) p=3, D=3, v=3 with a in {0,1,2}^3 (27 terms -> 108 rows)
a_list = list(itertools.product(range(3), repeat=3))
r = find_min_R_fast(3, 3, 3, 95, a_list, d_P_max=3)
print(f"p=3, D=3, v=3 (a in 0..2): min R = {r}", flush=True)

# 2) p=2, D=4, v=4 with a in {0,1}^4 (16 terms -> 80 rows) and then {0,1,2}^4 (81 terms)
a_list = list(itertools.product(range(2), repeat=4))
r = find_min_R_fast(2, 4, 4, 70, a_list, d_P_max=4)
print(f"p=2, D=4, v=4 (a in 0..1): min R = {r}", flush=True)

a_list = list(itertools.product(range(3), repeat=4))
r = find_min_R_fast(2, 4, 4, 70, a_list, d_P_max=4)
print(f"p=2, D=4, v=4 (a in 0..2): min R = {r}", flush=True)

# 3) p=2, D=3, v=3..6 with a in {0,1,2}^3
a_list = list(itertools.product(range(3), repeat=3))
for v in range(1, 7):
    r = find_min_R_fast(2, 3, v, 50, a_list, d_P_max=v)
    print(f"p=2, D=3, v={v} (a in 0..2): min R = {r}", flush=True)
