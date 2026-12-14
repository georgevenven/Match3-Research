"""Compute the EXACT ||A_m^{-1}||_inf (and ||A_m^{-1}||_F) for the pure scalar case
with various adversarial exponent configurations and algebraic branches phi(t)!
Checks whether log ||A_m^{-1}|| scales linearly in m or quadratically in m!
"""
from decimal import Decimal, getcontext
import math

getcontext().prec = 140


def inv_dec(mat):
    n = len(mat)
    a = [[Decimal(mat[r][c]) for c in range(n)] + [Decimal(1 if r == c else 0) for c in range(n)] for r in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        if a[piv][col] == 0:
            raise ZeroDivisionError("Singular")
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
        pv = a[col][col]
        a[col] = [x / pv for x in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                a[r] = [a[r][c] - fac * a[col][c] for c in range(2 * n)]
    return [row[n:] for row in a]


def phi_derivs_sqrt(t0, max_order):
    res = []
    base = Decimal(1) + t0
    val = base.sqrt()
    for l in range(max_order + 1):
        res.append(val)
        val = val * (Decimal(1) / Decimal(2) - Decimal(l)) / base
    return res


def phi_derivs_linear(t0, max_order):
    res = [Decimal(0)] * (max_order + 1)
    res[0] = t0
    if max_order >= 1:
        res[1] = Decimal(1)
    return res


def phi_derivs_cubic(t0, max_order):
    # phi(t) = (1 + t)^(1/3)
    res = []
    base = Decimal(1) + t0
    # Compute base^(1/3) by Newton
    val = Decimal(1)
    for _ in range(30):
        val = (Decimal(2) * val + base / (val * val)) / Decimal(3)
    for l in range(max_order + 1):
        res.append(val)
        val = val * (Decimal(1) / Decimal(3) - Decimal(l)) / base
    return res


def build_A(lambdas, phi_d):
    m = len(lambdas)
    u = 2 * m
    A = [[Decimal(0)] * u for _ in range(u)]
    for j, lam in enumerate(lambdas):
        lam = Decimal(lam)
        p_lam = Decimal(1)
        for l in range(u):
            A[l][2 * j] = p_lam
            s = Decimal(0)
            for r in range(l + 1):
                c = Decimal(math.comb(l, r))
                lam_pow = Decimal(1) if (l == r) else (lam ** (l - r))
                s += c * lam_pow * phi_d[r]
            A[l][2 * j + 1] = s
            p_lam *= lam
    return A


def check_inverse_scaling(name, lam_fn, phi_fn, t0=Decimal("1.5")):
    print(f"\n=== {name} ===")
    print(f"{'m':>2} | {'log||A^-1||_inf':>15} | {'log||row1(A^-1)||':>17} | {'log||A^-1||/m':>13} | {'log||row1||/m':>13} | {'log||A^-1||/m^2':>15}")
    for m in range(1, 9):
        lambdas = [Decimal(x) for x in lam_fn(m)]
        u = 2 * m
        phi_d = phi_fn(t0, u)
        A = build_A(lambdas, phi_d)
        Ainv = inv_dec(A)
        norm_inf = max(sum(abs(x) for x in row) for row in Ainv)
        # Row 1 corresponds to the coefficient of phi(t) * e^(lam_1(t-t0)) = phi(t) (which is -B_1!)
        row1_norm = sum(abs(x) for x in Ainv[1])
        lnorm = float(norm_inf.ln())
        lrow1 = float(row1_norm.ln())
        print(f"{m:2d} | {lnorm:15.2f} | {lrow1:17.2f} | {lnorm/m:13.2f} | {lrow1/m:13.2f} | {lnorm/(m*m):15.3f}")


if __name__ == "__main__":
    check_inverse_scaling(
        "phi=sqrt(1+t), lam_j = -j (spaced by 1)",
        lambda m: [-j for j in range(m)],
        phi_derivs_sqrt,
    )
    check_inverse_scaling(
        "phi=sqrt(1+t), lam_j = -j/100 (tight eps=1e-2)",
        lambda m: [Decimal(-j) / Decimal(100) for j in range(m)],
        phi_derivs_sqrt,
    )
    check_inverse_scaling(
        "phi=t, lam_j = -j/100 (Hermite-Pade of log)",
        lambda m: [Decimal(-j) / Decimal(100) for j in range(m)],
        phi_derivs_linear,
    )
    check_inverse_scaling(
        "phi=sqrt(1+t), lam_j = -j/10000 (eps=1e-4)",
        lambda m: [Decimal(-j) / Decimal(10000) for j in range(m)],
        phi_derivs_sqrt,
    )
    check_inverse_scaling(
        "phi=sqrt(1+t), two clusters: 0,-e,-2e,... and -50,-50-e,...",
        lambda m: [Decimal(-j) / Decimal(100) for j in range((m + 1) // 2)]
                  + [Decimal(-50) - Decimal(j) / Decimal(100) for j in range(m // 2)],
        phi_derivs_sqrt,
    )
    check_inverse_scaling(
        "phi=(1+t)^(1/3), geometric lam_j = -(2^j - 1)/1000",
        lambda m: [Decimal(-(2**j - 1)) / Decimal(1000) for j in range(m)],
        phi_derivs_cubic,
    )
    check_inverse_scaling(
        "phi=sqrt(1+t), lam_j = -100*j (wide spacing)",
        lambda m: [-100 * j for j in range(m)],
        phi_derivs_sqrt,
    )
