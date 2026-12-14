#!/usr/bin/env python3
"""
TEST THE 2-VARIABLE BASIS:
  B_{j, k}(t) = (2 cosh t - 2)^j * (e^{t^2} - 1)^k   for 0 <= j, k <= M, (j,k) != (0,0).
Solve the EXACT square system:
  t^2 = sum_{(j,k) != (0,0)} c_{j,k} B_{j,k}(t) + O(t^{2*N + 2})
where N = (M+1)^2 - 1 (so R = 2*N + 1 = 2*(M+1)^2 - 1 !!).
Check:
  1) Is the system invertible?
  2) What is the EXACT common denominator A of {c_{j,k}} (and its largest prime factor)?!
  3) What is the EXACT l1 norm of S(t) = t^2 - sum c_{j,k} B_{j,k}(t)?!
"""
import math
from fractions import Fraction

def series_mul(a, b, max_deg):
    c = [Fraction(0)] * (max_deg + 1)
    for i, ai in enumerate(a):
        if ai == 0: continue
        for j in range(min(len(b), max_deg + 1 - i)):
            if b[j] != 0:
                c[i + j] += ai * b[j]
    return c

def series_pow(a, k, max_deg):
    res = [Fraction(0)] * (max_deg + 1)
    res[0] = Fraction(1)
    base = list(a)
    while k > 0:
        if k & 1:
            res = series_mul(res, base, max_deg)
        base = series_mul(base, base, max_deg)
        k >>= 1
    return res

def solve_linear_exact(A_mat, b_vec):
    n = len(b_vec)
    aug = [list(A_mat[i]) + [b_vec[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col] / pv
                for c in range(col, n + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[i][n] / aug[i][i] for i in range(n)]

def max_prime_factor(n):
    d = 2
    best = 1
    while d * d <= n:
        while n % d == 0:
            best = max(best, d)
            n //= d
        d += 1
    if n > 1:
        best = max(best, n)
    return best

for M in [1, 2, 3, 4]:
    # Work in u = t^2!
    # 2 cosh(t) - 2 = sum_{m>=1} 2 * u^m / (2m)!
    # e^{t^2} - 1   = sum_{m>=1} u^m / m!
    pairs = [(j, k) for j in range(M + 1) for k in range(M + 1) if (j, k) != (0, 0)]
    N = len(pairs) # number of even jets u^1 .. u^N, so vanishes through t^{2N+1}!
    R = 2 * N + 1
    
    x_ser = [Fraction(0)] + [Fraction(2, math.factorial(2 * m)) for m in range(1, N + 1)]
    y_ser = [Fraction(0)] + [Fraction(1, math.factorial(m)) for m in range(1, N + 1)]
    
    x_pows = [series_pow(x_ser, j, N) for j in range(M + 1)]
    y_pows = [series_pow(y_ser, k, N) for k in range(M + 1)]
    
    cols = []
    for (j, k) in pairs:
        prod = series_mul(x_pows[j], y_pows[k], N)
        cols.append(prod[1:N + 1]) # coeffs of u^1 .. u^N
    
    # Build N x N matrix
    A_mat = [[cols[c][r] for c in range(N)] for r in range(N)]
    b_vec = [Fraction(1) if r == 0 else Fraction(0) for r in range(N)] # u^1 = t^2!
    
    sol = solve_linear_exact(A_mat, b_vec)
    if sol is None:
        print(f"M={M}, N={N}, R={R}: SINGULAR!")
        continue
    
    # Compute common denominator A, max prime factor of A, and upper bound on l1 norm!
    A_den = 1
    for c in sol:
        A_den = math.lcm(A_den, c.denominator)
    l1_bound = sum(abs(float(sol[idx])) * (4 ** pairs[idx][0]) * (2 ** pairs[idx][1]) for idx in range(N))
    # Also exact expanded l1 norm in terms of e^{a1 t + a2 t^2}!
    exp_coeffs = {}
    for idx, (j, k) in enumerate(pairs):
        c = sol[idx]
        if c == 0: continue
        # (e^t + e^{-t} - 2)^j = (e^{t/2} - e^{-t/2})^{2j} = sum_{r=0}^{2j} (-1)^r binom(2j, r) e^{(j-r) t}
        # (e^{t^2} - 1)^k = sum_{s=0}^k (-1)^{k-s} binom(k, s) e^{s t^2}
        for r in range(2 * j + 1):
            a1 = j - r
            w1 = ((-1) ** r) * math.comb(2 * j, r)
            for s in range(k + 1):
                a2 = s
                w2 = ((-1) ** (k - s)) * math.comb(k, s)
                exp_coeffs[(a1, a2)] = exp_coeffs.get((a1, a2), Fraction(0)) - c * w1 * w2
    exact_l1 = 1.0 + sum(abs(float(v)) for v in exp_coeffs.values())
    exact_den = 1
    for v in exp_coeffs.values():
        exact_den = math.lcm(exact_den, v.denominator)
    
    print(f"M={M}: N={N:2d}, R={R:2d} | log2(A_exact)={math.log2(exact_den):7.2f}, max_p(A)={max_prime_factor(exact_den):5d} | log2(exact_l1)={math.log2(exact_l1):7.2f}", flush=True)
