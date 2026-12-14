"""Adversarial stress tests for:
1) Conditioning of M_tilde and Eval for adversarial curves phi(t) (including Taylor/Pade mimics of e^t)
   and adversarial exponent spacing (geometric, quadratic, ultra-tight, clustered).
2) Direct numerical check of rational_depth.md Sections 1-3 inequalities and edge cases.
"""

from decimal import Decimal, getcontext
import math

getcontext().prec = 180

def mat_inv_inf_norm(A):
    n = len(A)
    M = [[A[i][j] for j in range(n)] + [Decimal(1) if i == j else Decimal(0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) == 0:
            return None
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        for j in range(2 * n):
            M[col][j] /= div
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(2 * n):
                    M[r][j] -= fac * M[col][j]
    inv = [row[n:] for row in M]
    return max(sum(abs(x) for x in row) for row in inv)

def build_taylor_matrix(lams, phi_c):
    m = len(lams)
    n = 2 * m
    M = [[Decimal(0)] * n for _ in range(n)]
    for j, lam in enumerate(lams):
        pow_fac = [Decimal(1)]
        for r in range(1, n):
            pow_fac.append(pow_fac[-1] * lam / Decimal(r))
        for r in range(n):
            M[r][j] = pow_fac[r]
            s = Decimal(0)
            for l in range(r + 1):
                s += pow_fac[r - l] * phi_c[l]
            M[r][m + j] = s
    return M

def build_eval_matrix(lams, phi_fn, t_pts, t0):
    m = len(lams)
    n = 2 * m
    M = [[Decimal(0)] * n for _ in range(n)]
    for r, t in enumerate(t_pts):
        pt = phi_fn(t)
        dt = t - t0
        for j, lam in enumerate(lams):
            e = (lam * dt).exp()
            M[r][j] = e
            M[r][m + j] = pt * e
    return M

def phi_taylor_exp_trunc(t0, K, deg):
    """phi(t) = sum_{k=0}^deg (-(t-t0))^k / k! -- degree-deg polynomial mimicking e^{-(t-t0)}!"""
    c = [Decimal(0)] * K
    fac = Decimal(1)
    for k in range(min(deg + 1, K)):
        if k > 0:
            fac *= k
        c[k] = (Decimal(-1) ** k) / fac
    return c

def phi_taylor_near_pole(t0, K, eps):
    """phi(t) = 1 / (t - (t0 - eps)) = (1/eps) / (1 + (t-t0)/eps)."""
    return [((-1) ** l) / (eps ** (l + 1)) for l in range(K)]

def phi_taylor_sqrt(t0, K):
    c = [t0.sqrt()]
    for l in range(1, K):
        c.append(c[-1] * (Decimal('0.5') - (l - 1)) / (Decimal(l) * t0))
    return c

t0 = Decimal('1.5')

print("=== TEST 1: Adversarial polynomial phi(t) mimicking e^{-(t-t0)} of degree d=6 ===")
print("With lam = [0, -1, -2, ...]: phi(t)*e^0 - e^{-t} vanishes to order d+1=7!")
for m in [2, 4, 6, 8, 10, 12]:
    lams = [Decimal(-j) for j in range(m)]
    phi_c = phi_taylor_exp_trunc(t0, 2 * m, deg=6)
    Mt = build_taylor_matrix(lams, phi_c)
    inv_t = mat_inv_inf_norm(Mt)
    if inv_t is None:
        print(f"m={m:2d}: SINGULAR! (because 2m <= deg+1!)")
    else:
        lt = float(inv_t.ln())
        print(f"m={m:2d}: log||M_til^-1|| = {lt:10.3f}, /m = {lt/m:7.3f}, /m^2 = {lt/(m*m):7.3f}")

print("\n=== TEST 2: Near pole phi(t) = 1/(t - (t0 - 1e-2)) with unit spacing ===")
for m in [2, 4, 6, 8, 10, 12]:
    lams = [Decimal(-j) for j in range(m)]
    phi_c = phi_taylor_near_pole(t0, 2 * m, Decimal('0.01'))
    Mt = build_taylor_matrix(lams, phi_c)
    inv_t = mat_inv_inf_norm(Mt)
    lt = float(inv_t.ln())
    print(f"m={m:2d}: log||M_til^-1|| = {lt:10.3f}, /m = {lt/m:7.3f}, /m^2 = {lt/(m*m):7.3f}")

print("\n=== TEST 3: Geometric exponents lam_j = -2^j + 1 (phi = sqrt(t)) ===")
for m in [2, 4, 6, 8, 10, 12]:
    lams = [Decimal(-(2**j - 1)) for j in range(m)]
    phi_c = phi_taylor_sqrt(t0, 2 * m)
    Mt = build_taylor_matrix(lams, phi_c)
    inv_t = mat_inv_inf_norm(Mt)
    lt = float(inv_t.ln())
    print(f"m={m:2d}: log||M_til^-1|| = {lt:10.3f}, /m = {lt/m:7.3f}, /m^2 = {lt/(m*m):7.3f}")

print("\n=== TEST 4: Ultra-tight spacing lam_j = -j * 1e-5 (phi = sqrt(t)) ===")
for m in [2, 4, 6, 8, 10, 12]:
    lams = [Decimal(-j) * Decimal('1e-5') for j in range(m)]
    phi_c = phi_taylor_sqrt(t0, 2 * m)
    Mt = build_taylor_matrix(lams, phi_c)
    inv_t = mat_inv_inf_norm(Mt)
    lt = float(inv_t.ln())
    print(f"m={m:2d}: log||M_til^-1|| = {lt:10.3f}, /m = {lt/m:7.3f}, /m^2 = {lt/(m*m):7.3f}")

print("\n=== TEST 5: Two-cluster exponents: half at -j*1e-4, half at -1 - j*1e-4 (phi = sqrt(t)) ===")
for m in [4, 6, 8, 10, 12]:
    h = m // 2
    lams = [Decimal(-j) * Decimal('1e-4') for j in range(h)] + [Decimal(-1) - Decimal(j) * Decimal('1e-4') for j in range(m - h)]
    phi_c = phi_taylor_sqrt(t0, 2 * m)
    Mt = build_taylor_matrix(lams, phi_c)
    inv_t = mat_inv_inf_norm(Mt)
    lt = float(inv_t.ln())
    print(f"m={m:2d}: log||M_til^-1|| = {lt:10.3f}, /m = {lt/m:7.3f}, /m^2 = {lt/(m*m):7.3f}")

print("\n=== TEST 6: Compare log|det(M_til)| vs log||M_til^-1|| (showing Cramer cancellation!) ===")
def mat_log_abs_det(A):
    n = len(A)
    M = [[A[i][j] for j in range(n)] for i in range(n)]
    logdet = Decimal(0)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) == 0:
            return None
        M[col], M[piv] = M[piv], M[col]
        logdet += abs(M[col][col]).ln()
        div = M[col][col]
        for r in range(col + 1, n):
            if M[r][col] != 0:
                fac = M[r][col] / div
                for j in range(col, n):
                    M[r][j] -= fac * M[col][j]
    return float(logdet)

for m in [2, 4, 6, 8, 10, 12]:
    lams = [Decimal(-j) * Decimal('1e-3') for j in range(m)]
    phi_c = phi_taylor_sqrt(t0, 2 * m)
    Mt = build_taylor_matrix(lams, phi_c)
    ld = mat_log_abs_det(Mt)
    li = float(mat_inv_inf_norm(Mt).ln())
    print(f"m={m:2d}: -log|det| = {-ld:10.2f} (-log|det|/m^2 = {-ld/(m*m):6.3f}) | log||inv|| = {li:8.2f} (log||inv||/m = {li/m:6.3f})")
