#!/usr/bin/env python3
"""Clean standalone script to measure LLL-reduced l1 norm growth with R."""
import itertools, math
from fractions import Fraction

def exp_poly_int_scaled(a_tuple, R):
    D = len(a_tuple)
    E = [0] * (R + 1)
    E[0] = 1
    for n in range(1, R + 1):
        s = 0
        fall = 1
        for j in range(1, min(D, n) + 1):
            aj = a_tuple[j - 1]
            if aj != 0:
                s += j * aj * fall * E[n - j]
            fall *= (n - j)
        E[n] = s
    return E

def build_int_matrix(D, v_target, R, a_list, d_P):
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
    Neqs = len(rhs)
    Nvars = len(cols)
    vecs = [list(c) for c in cols]
    combs = [[1 if i == j else 0 for i in range(Nvars)] for j in range(Nvars)]
    pivots = []
    active = list(range(Nvars))
    for eq in range(Neqs):
        while True:
            nz = [idx for idx in active if vecs[idx][eq] != 0]
            if len(nz) <= 1:
                break
            pidx = min(nz, key=lambda idx: abs(vecs[idx][eq]))
            pval = vecs[pidx][eq]
            pvec = vecs[pidx]
            pcomb = combs[pidx]
            for idx in nz:
                if idx == pidx:
                    continue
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
            if vecs[pidx][eq] < 0:
                vecs[pidx] = [-x for x in vecs[pidx]]
                combs[pidx] = [-x for x in combs[pidx]]
            pivots.append((eq, vecs[pidx], combs[pidx]))
    ker_basis = [combs[idx] for idx in active]
    rem = [Fraction(x) for x in rhs]
    y_q = [Fraction(0)] * Nvars
    K = 1
    for eq, pvec, pcomb in pivots:
        if rem[eq] != 0:
            fac = rem[eq] / pvec[eq]
            K = math.lcm(K, fac.denominator)
            for i in range(eq, Neqs):
                rem[i] -= fac * pvec[i]
            for i in range(Nvars):
                y_q[i] += fac * pcomb[i]
    if any(x != 0 for x in rem):
        return None, None, ker_basis
    y_int = [int(x * K) for x in y_q]
    return K, y_int, ker_basis

def lll_int_float(basis, delta=0.95):
    if not basis:
        return []
    B = [list(v) for v in basis]
    n = len(B)
    m = len(B[0])
    def compute_gs():
        Bstar = []
        mu = [[0.0] * n for _ in range(n)]
        Bnorm = [0.0] * n
        for i in range(n):
            v = [float(x) for x in B[i]]
            for j in range(i):
                if Bnorm[j] > 1e-30:
                    mu[i][j] = sum(v[k] * Bstar[j][k] for k in range(m)) / Bnorm[j]
                    c = mu[i][j]
                    v = [v[k] - c * Bstar[j][k] for k in range(m)]
            Bstar.append(v)
            Bnorm[i] = sum(x * x for x in v)
        return Bstar, mu, Bnorm
    Bstar, mu, Bnorm = compute_gs()
    k = 1
    steps = 0
    while k < n and steps < 20000:
        steps += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = int(round(mu[k][j]))
                if q != 0:
                    B[k] = [B[k][i] - q * B[j][i] for i in range(m)]
                    Bstar, mu, Bnorm = compute_gs()
        if Bnorm[k] >= (delta - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, Bnorm = compute_gs()
            k = max(k - 1, 1)
    return B

def find_short_sol(D, v_target, R, a_list, d_P):
    meta, cols, rhs = build_int_matrix(D, v_target, R, a_list, d_P)
    K, y_int, ker = solve_exact_int_hnf(cols, rhs)
    if K is None:
        return None, None, None
    best_y = y_int
    best_l1 = sum(abs(x) for x in y_int)
    for W in [10, 10**4, 10**8]:
        emb = [v + [0] for v in ker] + [best_y + [W]]
        emb_red = lll_int_float(emb, delta=0.95)
        for v in emb_red:
            if abs(v[-1]) == W:
                cand = v[:-1] if v[-1] == W else [-x for x in v[:-1]]
                l1 = sum(abs(x) for x in cand)
                if l1 < best_l1:
                    best_l1 = l1
                    best_y = cand
    for eq in range(len(rhs)):
        s = sum(cols[j][eq] * best_y[j] for j in range(len(best_y)))
        assert s == K * rhs[eq]
    return K, best_l1, best_y

if __name__ == "__main__":
    print("=== D=3, v=3, a in {0,1}^3 (32 vars) ===")
    a_list3 = list(itertools.product(range(2), repeat=3))
    for R in [8, 10, 12, 14, 16, 18, 19]:
        K, l1, y = find_short_sol(3, 3, R, a_list3, 3)
        print(f"  R={R:2d}: K={K}, l1={l1}, log2(l1)={math.log2(l1):.2f}", flush=True)

    print("\n=== D=2, v=2, a in {0,1,2,3}^2 (48 vars) ===")
    a_list2 = list(itertools.product(range(4), repeat=2))
    for R in [4, 6, 7, 8, 10, 12, 14, 16, 17, 18]:
        K, l1, y = find_short_sol(2, 2, R, a_list2, 2)
        if K is None:
            print(f"  R={R:2d}: UNSOLVABLE", flush=True)
        else:
            print(f"  R={R:2d}: K={K}, l1={l1}, log2(l1)={math.log2(l1):.2f}, log2(l1/K)={math.log2(l1/K):.2f}", flush=True)
