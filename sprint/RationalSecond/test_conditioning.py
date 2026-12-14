"""Test conditioning of the 2m x 2m derivative matrix M and Taylor-scaled matrix M_tilde,
and sup-norm conditioning on I = [1, 9/8], for various algebraic curves phi(t) and exponents lambda_j.
Uses arbitrary-precision Decimal arithmetic."""

from decimal import Decimal, getcontext
import math

getcontext().prec = 120

def mat_inv_inf_norm(A):
    """Exact/high-precision Gauss-Jordan inversion returning max row sum of |A^{-1}|."""
    n = len(A)
    M = [[A[i][j] for j in range(n)] + [Decimal(1) if i == j else Decimal(0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        # Partial pivoting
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

def phi_taylor_sqrt(t0, K):
    """Taylor coefficients c_l = phi^(l)(t0)/l! for phi(t) = sqrt(t)."""
    # sqrt(t0 + s) = sqrt(t0) * sum binom(1/2, l) (s/t0)^l
    c = [t0.sqrt()]
    for l in range(1, K):
        c.append(c[-1] * (Decimal('0.5') - (l - 1)) / (Decimal(l) * t0))
    return c

def phi_taylor_inv(t0, K):
    """Taylor coefficients c_l = phi^(l)(t0)/l! for phi(t) = 1/t."""
    return [((-1) ** l) / (t0 ** (l + 1)) for l in range(K)]

def phi_taylor_cubic(t0, K):
    """Taylor coefficients for phi(t) = (t^2 + 1)^(1/3), P(t, y) = y^3 - t^2 - 1."""
    # Use recurrence: 3(t^2+1) phi' = 2t phi
    # Let u(s) = phi(t0 + s), 3(t0^2+1 + 2t0 s + s^2) u' = 2(t0 + s) u
    # Match s^n: 3(t0^2+1)(n+1) c_{n+1} + 6 t0 n c_n + 3(n-1) c_{n-1} = 2 t0 c_n + 2 c_{n-1}
    c = [(t0 * t0 + 1) ** (Decimal(1) / Decimal(3))]
    a0 = 3 * (t0 * t0 + 1)
    for n in range(K - 1):
        rhs = 2 * t0 * c[n] - 6 * t0 * n * c[n]
        if n >= 1:
            rhs += (2 - 3 * (n - 1)) * c[n - 1]
        c.append(rhs / (a0 * (n + 1)))
    return c

def build_taylor_matrix(lams, phi_c):
    """Build 2m x 2m Taylor-coefficient matrix: row r is coeff of (t-t0)^r."""
    m = len(lams)
    n = 2 * m
    # Precompute lam^k / k!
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

def build_deriv_matrix(lams, phi_c):
    """Build 2m x 2m derivative matrix M (row r = r! * row r of Taylor matrix)."""
    M = build_taylor_matrix(lams, phi_c)
    fac = Decimal(1)
    for r in range(len(M)):
        if r > 0:
            fac *= r
        for j in range(len(M)):
            M[r][j] *= fac
    return M

def build_eval_matrix(lams, phi_fn, t_pts, t0):
    """Build 2m x 2m evaluation matrix of e^{lam_j(t-t0)} and phi(t) e^{lam_j(t-t0)}."""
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

t0 = Decimal('1.5')

print("=== Testing log(||M_tilde^{-1}||_inf) vs m for phi(t) = sqrt(t) ===")
for name, lam_fn in [
    ("unit spacing: -j", lambda m: [Decimal(-j) for j in range(m)]),
    ("tight spacing: -j/100", lambda m: [Decimal(-j) / Decimal(100) for j in range(m)]),
    ("wide spacing: -10*j", lambda m: [Decimal(-10 * j) for j in range(m)]),
    ("growing range: -m*j", lambda m: [Decimal(-m * j) for j in range(m)]),
    ("harmonic cluster: -1/(j+1)", lambda m: [Decimal(0)] + [-Decimal(1) / Decimal(j + 1) for j in range(1, m)]),
    ("near-zero + far: -j/100 & -100", lambda m: [Decimal(-j) / Decimal(100) for j in range(m - 1)] + [Decimal(-100)]),
]:
    print(f"\nRegime: {name}")
    print(f"{'m':>3} | {'log||M_til^-1||':>16} | {'/m':>8} | {'/m^2':>8} | {'log||M^-1||':>14} | {'log||Eval^-1||':>15}")
    for m in [2, 4, 6, 8, 10, 12]:
        lams = lam_fn(m)
        phi_c = phi_taylor_sqrt(t0, 2 * m)
        Mt = build_taylor_matrix(lams, phi_c)
        Md = build_deriv_matrix(lams, phi_c)
        inv_t = mat_inv_inf_norm(Mt)
        inv_d = mat_inv_inf_norm(Md)
        # Eval points in [1.4375, 1.5625] (width 1/8)
        t_pts = [Decimal('1.4375') + Decimal(k) * Decimal('0.125') / Decimal(2 * m - 1) for k in range(2 * m)]
        Me = build_eval_matrix(lams, lambda t: t.sqrt(), t_pts, t0)
        inv_e = mat_inv_inf_norm(Me)
        lt = float(inv_t.ln())
        ld = float(inv_d.ln())
        le = float(inv_e.ln())
        print(f"{m:3d} | {lt:16.3f} | {lt/m:8.3f} | {lt/(m*m):8.3f} | {ld:14.3f} | {le:15.3f}")

print("\n=== Testing cubic curve y^3 - t^2 - 1 = 0 ===")
for name, lam_fn in [
    ("unit spacing: -j", lambda m: [Decimal(-j) for j in range(m)]),
    ("tight spacing: -j/100", lambda m: [Decimal(-j) / Decimal(100) for j in range(m)]),
    ("growing range: -m*j", lambda m: [Decimal(-m * j) for j in range(m)]),
]:
    print(f"\nRegime: {name}")
    print(f"{'m':>3} | {'log||M_til^-1||':>16} | {'/m':>8} | {'/m^2':>8}")
    for m in [2, 4, 6, 8, 10, 12]:
        lams = lam_fn(m)
        phi_c = phi_taylor_cubic(t0, 2 * m)
        Mt = build_taylor_matrix(lams, phi_c)
        inv_t = mat_inv_inf_norm(Mt)
        lt = float(inv_t.ln())
        print(f"{m:3d} | {lt:16.3f} | {lt/m:8.3f} | {lt/(m*m):8.3f}")
