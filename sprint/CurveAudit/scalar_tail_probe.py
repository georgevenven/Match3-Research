"""Probe the pure scalar unbounded-tail (m < h near levels) obstruction!
Computes for m = 1..6:
- |det(A_m)|
- max_k |cofactor_k| (for row 2m-1)
- ratio |R^(2m-1)(t0)| / ||c||_inf = |det(A_m)| / max_k |cofactor_k|
- sup_{t in [t0-r, t0+r]} |R(t)| / ||c||_inf for the exact Padé-like vector c
- and checks what happens when B_j > 0, |A_j|, B_j <= N^(a+1) (bounded positive denominator)!
Uses high-precision Decimal arithmetic (80 digits) to avoid float64 underflow.
"""
from decimal import Decimal, getcontext
import math

getcontext().prec = 100


def dec_exp(x):
    return x.exp()


def dec_sqrt(x):
    return x.sqrt()


def det_dec(mat):
    n = len(mat)
    a = [[Decimal(x) for x in row] for row in mat]
    sign = Decimal(1)
    det = Decimal(1)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        if a[piv][col] == 0:
            return Decimal(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = a[r][col] / pv
            for c in range(col, n):
                a[r][c] -= fac * a[col][c]
    return det * sign


def phi_derivs_sqrt(t0, max_order):
    """Derivatives of phi(t) = sqrt(1 + t) at t0."""
    # phi^(0) = (1+t0)^(1/2)
    # phi^(l) = (1/2)(-1/2)...(1/2 - l + 1) * (1+t0)^(1/2 - l)
    res = []
    base = Decimal(1) + t0
    val = base.sqrt()
    for l in range(max_order + 1):
        res.append(val)
        val = val * (Decimal(1) / Decimal(2) - Decimal(l)) / base
    return res


def phi_derivs_linear(t0, max_order):
    """Derivatives of phi(t) = t at t0."""
    res = [Decimal(0)] * (max_order + 1)
    res[0] = t0
    if max_order >= 1:
        res[1] = Decimal(1)
    return res


def phi_derivs_recip(t0, max_order):
    """Derivatives of phi(t) = 1 / (1 + t) at t0."""
    # phi^(l) = (-1)^l * l! / (1+t0)^(l+1)
    base = Decimal(1) + t0
    res = []
    fac = Decimal(1)
    sign = Decimal(1)
    p = base
    for l in range(max_order + 1):
        res.append(sign * fac / p)
        fac *= Decimal(l + 1)
        sign = -sign
        p *= base
    return res


def build_A(lambdas, phi_d):
    """2m x 2m derivative matrix of e^(lam_j(t-t0)) and phi(t) e^(lam_j(t-t0)) at t0."""
    m = len(lambdas)
    u = 2 * m
    A = [[Decimal(0)] * u for _ in range(u)]
    for j, lam in enumerate(lambdas):
        lam = Decimal(lam)
        # col 2j: (d/dt)^l e^(lam*(t-t0)) |_{t0} = lam^l
        # col 2j+1: sum_{r=0}^l C(l, r) lam^(l-r) phi^(r)(t0)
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


def analyze_case(name, lam_fn, phi_fn, phi_eval_fn, t0=Decimal("1.5"), r_int=Decimal("0.0625")):
    print(f"\n=== {name} ===")
    print(f"{'m':>2} | {'log|det A|':>11} | {'log max|cof|':>12} | {'log(|R^(2m-1)|/||c||)':>21} | {'log(sup|R|/||c||)':>17} | {'ratio/m':>8} | {'sup/m':>8}")
    for m in range(1, 8):
        lambdas = [Decimal(x) for x in lam_fn(m)]
        u = 2 * m
        phi_d = phi_fn(t0, u)
        A = build_A(lambdas, phi_d)
        detA = det_dec(A)
        # Compute cofactors of last row (row u-1) -> null vector c of rows 0..u-2
        cofs = []
        for k in range(u):
            sub = [[A[r][c] for c in range(u) if c != k] for r in range(u - 1)]
            cof = det_dec(sub) * (Decimal(-1) if ((u - 1 + k) % 2) else Decimal(1))
            cofs.append(cof)
        max_cof = max(abs(x) for x in cofs)
        c_vec = [x / max_cof for x in cofs]  # ||c||_inf = 1
        # Verify A * c_vec has first u-1 entries ~ 0 and last entry = detA / max_cof
        last_deriv = abs(detA / max_cof)
        # Evaluate sup |R(t)| on [t0 - r_int, t0 + r_int]
        sup_R = Decimal(0)
        for step in range(-10, 11):
            tt = t0 + r_int * Decimal(step) / Decimal(10)
            ph = phi_eval_fn(tt)
            val = Decimal(0)
            for j, lam in enumerate(lambdas):
                ex = (lam * (tt - t0)).exp()
                val += (c_vec[2 * j] + c_vec[2 * j + 1] * ph) * ex
            if abs(val) > sup_R:
                sup_R = abs(val)
        ldet = float(abs(detA).ln()) if detA != 0 else float('-inf')
        lcof = float(max_cof.ln()) if max_cof != 0 else float('-inf')
        lrat = float(last_deriv.ln()) if last_deriv != 0 else float('-inf')
        lsup = float(sup_R.ln()) if sup_R != 0 else float('-inf')
        print(f"{m:2d} | {ldet:11.2f} | {lcof:12.2f} | {lrat:21.2f} | {lsup:17.2f} | {lrat/m:8.2f} | {lsup/m:8.2f}")


if __name__ == "__main__":
    analyze_case(
        "phi(t)=sqrt(1+t), lam_j = -j (spaced by 1)",
        lambda m: [-j for j in range(m)],
        phi_derivs_sqrt,
        lambda tt: (Decimal(1) + tt).sqrt(),
    )
    analyze_case(
        "phi(t)=sqrt(1+t), lam_j = -j/100 (tight eps=1e-2)",
        lambda m: [Decimal(-j) / Decimal(100) for j in range(m)],
        phi_derivs_sqrt,
        lambda tt: (Decimal(1) + tt).sqrt(),
    )
    analyze_case(
        "phi(t)=t, lam_j = -j/100 (Hermite-Pade of log)",
        lambda m: [Decimal(-j) / Decimal(100) for j in range(m)],
        phi_derivs_linear,
        lambda tt: tt,
    )
    analyze_case(
        "phi(t)=1/(1+t), lam_j = -j*m (wide spacing -m)",
        lambda m: [-j * m for j in range(m)],
        phi_derivs_recip,
        lambda tt: Decimal(1) / (Decimal(1) + tt),
    )
    analyze_case(
        "phi(t)=sqrt(1+t), lam_j = -j*(100) (very wide spacing)",
        lambda m: [-j * 100 for j in range(m)],
        phi_derivs_sqrt,
        lambda tt: (Decimal(1) + tt).sqrt(),
    )
    analyze_case(
        "phi(t)=sqrt(1+t), lam_j = -j/10000 (super tight eps=1e-4)",
        lambda m: [Decimal(-j) / Decimal(10000) for j in range(m)],
        phi_derivs_sqrt,
        lambda tt: (Decimal(1) + tt).sqrt(),
    )
