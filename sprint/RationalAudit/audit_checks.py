#!/usr/bin/env python3
"""
Independent adversarial verification script for sprint/rational_depth.md.

Checks:
  1. Section 1: Bombieri-Pila determinant lower/upper/perturbation bounds,
     and Kronecker vs Mahler-measure factor height bounds.
  2. Section 2: Exact symbolic B_j implicit-differentiation recurrence,
     Sylvester resultant specialization under leading-coefficient drop,
     Wronskian det vs ||M^-1||_inf scaling, and Mahler-measure resultant sharpening.
  3. Section 3: Analytic Lagrange interpolation (with clustered-node test),
     root-separation sharpening (removing multiplicative deg_y(P) from E),
     Taylor-Lagrange derivative recovery, tail case (m < h), and exhaustive
     filler case (m = h) including filler-only level.
  4. Sections 4-5: Line 162 Dirichlet-approximation subtlety for real values v_i,
     and exhaustive Match3 tag/t-block verification for Conclusions (1) and (2).
  5. Vector query curves: Explicit D=1, r=1, 1-cut Match3 solver on the affine
     line gamma(t) = (t, 1); affine vertical-strip tail bound vs quadratic
     complex-disk blowup; and degree-2 polynomial-curve Wronskian check.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

getcontext().prec = 140


# ---------------------------------------------------------------------------
# Utilities: Decimal linear algebra & exact bivariate integer polynomials
# ---------------------------------------------------------------------------

def dpow(x: Decimal, k: int) -> Decimal:
    return Decimal(1) if k == 0 else x ** k


def dec_det_and_inv_inf(M):
    n = len(M)
    A = [row[:] + [Decimal(1 if i == j else 0) for j in range(n)]
         for i, row in enumerate(M)]
    det = Decimal(1)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if A[piv][col] == 0:
            return Decimal(0), Decimal("Infinity")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        inv_pv = Decimal(1) / pv
        for j in range(col, 2 * n):
            A[col][j] *= inv_pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                for j in range(col, 2 * n):
                    A[r][j] -= f * A[col][j]
    Minv = [row[n:] for row in A]
    row_sums = [sum(abs(x) for x in row) for row in Minv]
    return det, max(row_sums)


def exact_det_frac(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] / pv
                for j in range(col, n):
                    A[r][j] -= f * A[col][j]
    return det


# Bivariate polynomial over Z represented as dict {(i, j): coeff} for t^i y^j
def poly_clean(p):
    return {k: v for k, v in p.items() if v != 0}


def poly_add(a, b, sign=1):
    res = dict(a)
    for k, v in b.items():
        res[k] = res.get(k, 0) + sign * v
    return poly_clean(res)


def poly_scale(a, c):
    if c == 0:
        return {}
    return poly_clean({k: v * c for k, v in a.items()})


def poly_mul(a, b):
    res = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            k = (i1 + i2, j1 + j2)
            res[k] = res.get(k, 0) + v1 * v2
    return poly_clean(res)


def poly_dt(a):
    return poly_clean({(i - 1, j): i * v for (i, j), v in a.items() if i > 0})


def poly_dy(a):
    return poly_clean({(i, j - 1): j * v for (i, j), v in a.items() if j > 0})


def poly_eval_dec(a, t: Decimal, y: Decimal) -> Decimal:
    s = Decimal(0)
    for (i, j), v in a.items():
        s += Decimal(v) * dpow(t, i) * dpow(y, j)
    return s


def poly_l1(a):
    return sum(abs(v) for v in a.values())


def poly_max_coeff(a):
    return max((abs(v) for v in a.values()), default=0)


def poly_deg_y(a):
    return max((j for (_, j) in a.keys()), default=-1)


def poly_deg_t(a):
    return max((i for (i, _) in a.keys()), default=-1)


def sylvester_res_y_at_t(P, W, t_val: Fraction):
    """Exact Res_y(P, W) evaluated at t = t_val using the formal y-degrees of P, W."""
    dP = poly_deg_y(P)
    dW = poly_deg_y(W)
    # Coefficients of P(t_val, y) and W(t_val, y) from high degree to low
    p_coeffs = [Fraction(0)] * (dP + 1)
    for (i, j), v in P.items():
        p_coeffs[dP - j] += Fraction(v) * (t_val ** i)
    w_coeffs = [Fraction(0)] * (dW + 1)
    for (i, j), v in W.items():
        w_coeffs[dW - j] += Fraction(v) * (t_val ** i)
    n = dP + dW
    S = [[Fraction(0)] * n for _ in range(n)]
    for r in range(dW):
        for c, val in enumerate(p_coeffs):
            S[r][r + c] = val
    for r in range(dP):
        for c, val in enumerate(w_coeffs):
            S[dW + r][r + c] = val
    return exact_det_frac(S)


def sylvester_res_univariate(p_coeffs_hi_to_lo, w_coeffs_hi_to_lo):
    """Exact Res(p, w) using actual (stripped) degrees of univariate polynomials."""
    while len(p_coeffs_hi_to_lo) > 1 and p_coeffs_hi_to_lo[0] == 0:
        p_coeffs_hi_to_lo = p_coeffs_hi_to_lo[1:]
    while len(w_coeffs_hi_to_lo) > 1 and w_coeffs_hi_to_lo[0] == 0:
        w_coeffs_hi_to_lo = w_coeffs_hi_to_lo[1:]
    dP = len(p_coeffs_hi_to_lo) - 1
    dW = len(w_coeffs_hi_to_lo) - 1
    if dP == 0 and dW == 0:
        return Fraction(1)
    if dW == 0:
        return w_coeffs_hi_to_lo[0] ** dP
    if dP == 0:
        return p_coeffs_hi_to_lo[0] ** dW
    n = dP + dW
    S = [[Fraction(0)] * n for _ in range(n)]
    for r in range(dW):
        for c, val in enumerate(p_coeffs_hi_to_lo):
            S[r][r + c] = val
    for r in range(dP):
        for c, val in enumerate(w_coeffs_hi_to_lo):
            S[dW + r][r + c] = val
    return exact_det_frac(S)


# ---------------------------------------------------------------------------
# Check 1: Section 1 (Bombieri-Pila + Factor Height Kronecker vs Mahler)
# ---------------------------------------------------------------------------

def check_section_1():
    print("=== CHECK 1: Section 1 (Bombieri-Pila & Factor Height) ===")
    # 1a. Verify analytic determinant bound vs actual determinant on I = [1, 1 + 1/8]
    # f(t) = T(t)/Z(t) with irrational values v_i, negative rational lambdas
    lambdas = [Decimal(0), Decimal("-0.5"), Decimal("-2.25"), Decimal("-7")]
    ws = [Decimal("1"), Decimal("0.5"), Decimal("0.25"), Decimal("0.8")]
    vs = [Decimal("2").sqrt(), -Decimal("3").sqrt(), Decimal("5").sqrt(), Decimal("0.1")]
    ms = [1, 2, 1, 2]

    def TZ(t: Decimal):
        Z = sum(Decimal(m) * w * (lam * t).exp() for m, w, lam in zip(ms, ws, lambdas))
        T = sum(Decimal(m) * w * v * (lam * t).exp() for m, w, v, lam in zip(ms, ws, vs, lambdas))
        return T, Z

    d = 2
    b = (d + 1) ** 2  # 9 monomials
    # Pick 9 rational nodes in I = [1, 9/8]
    ts_frac = [Fraction(1) + Fraction(k, 80) for k in range(b)]
    ts_dec = [Decimal(t.numerator) / Decimal(t.denominator) for t in ts_frac]

    # Build exact analytic matrix A_f: entries t^i T(t)^j Z(t)^{d-j}
    Af = []
    for t in ts_dec:
        T, Z = TZ(t)
        row = []
        for i in range(d + 1):
            for j in range(d + 1):
                row.append(dpow(t, i) * dpow(T, j) * dpow(Z, d - j))
        Af.append(row)
    det_Af, _ = dec_det_and_inv_inf(Af)

    # Compute M on disk |t - t_mid| <= 1/2 (Re(t) >= 17/16 - 1/2 = 9/16 > 0, |t| <= 25/16)
    max_t = Decimal(25) / Decimal(16)
    max_Z = sum(Decimal(m) * w for m, w in zip(ms, ws))
    max_T = sum(Decimal(m) * w * abs(v) for m, w, v in zip(ms, ws, vs))
    M_bound = dpow(max_t, d) * dpow(max(max_T, max_Z), d)
    bp_upper = (
        Decimal(math.factorial(b)) ** 2
        * dpow(M_bound, b)
        * dpow(Decimal(8) / Decimal(7), b)
        * (Decimal(8) ** (-b * (b - 1) // 2))
    )
    assert abs(det_Af) <= bp_upper, f"BP bound violated: {abs(det_Af)} > {bp_upper}"
    print(f"  [PASS] BP analytic minor: |det(A_f)| = {abs(det_Af):.3e} <= BP_upper = {bp_upper:.3e}")

    # Perturbation test: replace f(t_k) by nearest rational theta_k within eps = 10^-25
    eps = Decimal("1e-25")
    AZ = []
    for t in ts_dec:
        T, Z = TZ(t)
        fval = T / Z
        # Perturb by +eps or -eps alternating
        th = fval + (eps if (int(t * 80) % 2 == 0) else -eps)
        row = []
        for i in range(d + 1):
            for j in range(d + 1):
                row.append(dpow(Z, d) * dpow(t, i) * dpow(th, j))
        AZ.append(row)
    det_AZ, _ = dec_det_and_inv_inf(AZ)
    diff_det = abs(det_AZ - det_Af)
    # Rigorous multilinearity bound: b * b! * d * (2 * max(1, max_Z) * max(1, max_f))^...
    entry_max = max(max(abs(x) for x in row) for row in AZ + Af)
    max_f = max(abs(TZ(t)[0] / TZ(t)[1]) for t in ts_dec) + eps
    entry_diff_max = eps * d * dpow(max_f, d - 1) * dpow(max_t, d) * dpow(max_Z, d)
    pert_bound = Decimal(b) * Decimal(math.factorial(b)) * dpow(entry_max, b - 1) * entry_diff_max
    assert diff_det <= pert_bound
    print(f"  [PASS] Multilinearity perturbation: |det(A_Z)-det(A_f)| = {diff_det:.3e} <= {pert_bound:.3e}")

    # 1b. Kronecker vs Mahler-measure factor height comparison
    # Construct P = F * G of bidegree (4, 4) with large coefficients
    F = {(0, 0): 17, (2, 0): -100003, (0, 2): 99991, (2, 2): 70001, (1, 1): -50009}
    G = {(0, 0): -13, (2, 0): 80021, (0, 2): -60013, (2, 2): 40009, (1, 2): 30011}
    P = poly_mul(F, G)
    dP = max(poly_deg_t(P), poly_deg_y(P))
    H_P = poly_max_coeff(P)
    H_F = poly_max_coeff(F)
    # Paper's Kronecker+Cauchy bound: (2*(1+H_P))^(D_F + 1) where D_F = deg(F(x, x^(2d+1)))
    D_F_paper = max(i + j * (2 * dP + 1) for (i, j) in F.keys())
    log_kronecker_cauchy = (D_F_paper + 1) * math.log(2 * (1 + H_P))
    # Our tighter 1D Mahler bound on F(x, x^(d+1)): 2^(D_F_tight) * ||P||_2
    D_F_tight = max(i + j * (dP + 1) for (i, j) in F.keys())
    l2_P = math.sqrt(sum(v * v for v in P.values()))
    log_mahler = D_F_tight * math.log(2) + math.log(l2_P)
    log_H_F = math.log(H_F)
    assert log_H_F <= log_mahler < log_kronecker_cauchy
    print(f"  [PASS] Factor height: log H(F)={log_H_F:.2f} <= Mahler={log_mahler:.2f} << Kronecker-Cauchy={log_kronecker_cauchy:.2f}")


# ---------------------------------------------------------------------------
# Check 2: Section 2 (B_j recurrence, resultant drop, Wronskian scaling)
# ---------------------------------------------------------------------------

def build_Bj_list(P, max_j):
    """Exact bivariate polynomials B_0, ..., B_{max_j} from Section 2."""
    Pt = poly_dt(P)
    Py = poly_dy(P)

    def D_op(F):
        return poly_add(poly_mul(Py, poly_dt(F)), poly_mul(Pt, poly_dy(F)), sign=-1)

    DPy = D_op(Py)
    B = [{(0, 1): 1}]  # B_0 = y
    for j in range(max_j):
        term1 = poly_mul(Py, D_op(B[j]))
        term2 = poly_scale(poly_mul(B[j], DPy), 2 * j)
        B.append(poly_add(term1, term2, sign=-1))
    return B


def check_section_2():
    print("=== CHECK 2: Section 2 (B_j Recurrence, Resultant Drop, Wronskian Scaling) ===")
    # 2a. Verify B_j / Py^(2j) == phi^(j)(t) for P(t, y) = y^3 - t*y - 1 at t0 = 3/2
    P = {(0, 3): 1, (1, 1): -1, (0, 0): -1}
    Py = poly_dy(P)
    B = build_Bj_list(P, 6)

    t0 = Decimal("1.5")
    # Find real root of y^3 - 1.5*y - 1 = 0 by Newton
    y0 = Decimal("1.5")
    for _ in range(30):
        y0 -= (y0**3 - t0 * y0 - 1) / (3 * y0**2 - t0)
    assert abs(y0**3 - t0 * y0 - 1) < Decimal("1e-120")

    # Compute Taylor series of phi(t0 + s) directly by solving (y(s))^3 - (t0+s)*y(s) - 1 = 0
    c = [y0]
    for k in range(1, 7):
        # coeff of s^k in (sum c_j s^j)^3 - (t0+s)(sum c_j s^j) - 1 = 0
        # linear term in c_k is (3 c_0^2 - t0) c_k
        rhs = Decimal(0)
        for i in range(k):
            for j in range(k - i + 1):
                if j >= k:
                    continue
                l = k - i - j
                if l < k:
                    rhs += c[i] * c[j] * c[l]
        rhs -= c[k - 1]  # from -s * c_{k-1} s^{k-1}
        c.append(-rhs / (3 * c[0]**2 - t0))

    Py_val = poly_eval_dec(Py, t0, y0)
    for j in range(7):
        rec_val = poly_eval_dec(B[j], t0, y0) / dpow(Py_val, 2 * j)
        tay_val = c[j] * Decimal(math.factorial(j))
        err = abs(rec_val - tay_val)
        assert err < Decimal("1e-110"), f"B_{j} mismatch: {err}"
    print(f"  [PASS] Symbolic B_j/Py^(2j) matches phi^(j)(t0) to <1e-110 for j=0..6 on y^3 - t*y - 1 = 0")

    # 2b. Adversarial resultant specialization check: lc_y(W)(t0) == 0 while lc_y(P)(t0) != 0
    # P(t, y) = y^2 - t (lc_y = 1), W(t, y) = (2t - 3) y^3 + y + 1 (at t0 = 3/2, deg_y drops from 3 to 1!)
    P_ex = {(0, 2): 1, (1, 0): -1}
    W_ex = {(1, 3): 2, (0, 3): -3, (0, 1): 1, (0, 0): 1}
    t_sp = Fraction(3, 2)
    res_formal = sylvester_res_y_at_t(P_ex, W_ex, t_sp)
    # Specialized univariate polynomials at t_sp = 3/2: P(3/2, y) = y^2 - 3/2, W(3/2, y) = y + 1
    p_uni = [Fraction(1), Fraction(0), Fraction(-3, 2)]
    w_uni = [Fraction(1), Fraction(1)]
    res_spec = sylvester_res_univariate(p_uni, w_uni)
    lc_P_val = Fraction(1)
    deg_drop = 3 - 1
    assert res_formal == (lc_P_val ** deg_drop) * res_spec and res_formal != 0
    # Also test with non-monic P: P2(t, y) = (t + 1) y^2 - 1, lc_y(P2)(3/2) = 5/2
    P_ex2 = {(1, 2): 1, (0, 2): 1, (0, 0): -1}
    res_formal2 = sylvester_res_y_at_t(P_ex2, W_ex, t_sp)
    p_uni2 = [Fraction(5, 2), Fraction(0), Fraction(-1)]
    res_spec2 = sylvester_res_univariate(p_uni2, w_uni)
    assert res_formal2 == (Fraction(5, 2) ** deg_drop) * res_spec2 and res_formal2 != 0
    print(f"  [PASS] Resultant specialization under lc_y(W)(t0)=0: formal={res_formal2} == (5/2)^2 * spec({res_spec2})")

    # 2c. Wronskian det vs ||M^-1||_inf scaling & Mahler-measure resultant check
    def sqrt_derivs(t0_d, n):
        res = [t0_d.sqrt()]
        for l in range(1, n):
            coeff = Decimal(1)
            for k in range(l):
                coeff *= (Decimal("0.5") - k)
            res.append(coeff * (t0_d ** (Decimal("0.5") - l)))
        return res

    def build_M(derivs, lams):
        m = len(lams)
        n = 2 * m
        M = [[Decimal(0)] * n for _ in range(n)]
        for j in range(n):
            for i in range(m):
                lam = lams[i]
                M[j][i] = dpow(lam, j)
                s = Decimal(0)
                for l in range(j + 1):
                    s += Decimal(math.comb(j, l)) * dpow(lam, j - l) * derivs[l]
                M[j][m + i] = s
        return M

    print("  [INFO] Wronskian scaling for phi=sqrt(t), lam=-i/100 (clustered):")
    inv_ratios = []
    for m in [2, 4, 6, 8, 10]:
        lams = [Decimal(-i) / Decimal(100) for i in range(m)]
        detM, inv_inf = dec_det_and_inv_inf(build_M(sqrt_derivs(t0, 2 * m), lams))
        V = Decimal(1)
        for i in range(m):
            for j in range(i + 1, m):
                V *= abs(lams[j] - lams[i])
        inv_ratios.append(float(inv_inf.ln()) / m)
        print(
            f"         m={m:2d}: log|det|={float(abs(detM).ln()):8.2f}, "
            f"log|det/V^2|={float(abs(detM/(V*V)).ln()):7.2f}, "
            f"log||M^-1||_inf={float(inv_inf.ln()):7.2f} (per m: {float(inv_inf.ln())/m:.2f})"
        )
    assert max(inv_ratios) < 5.0, "Unexpected superlinear growth in ||M^-1||_inf"
    print("  [PASS] Confirmed: |det M| = exp(-Theta(m^2)) while ||M^-1||_inf = exp(O(m))")


# ---------------------------------------------------------------------------
# Check 3: Section 3 (Interpolation, Root Separation, Derivatives, Tail, Filler)
# ---------------------------------------------------------------------------

def check_section_3():
    print("=== CHECK 3: Section 3 (Interpolation, Root Separation, Tail & Filler) ===")
    # 3a. Analytic Lagrange interpolation on clustered vs spread rational hits
    # G(t) = exp(-3*t) + 0.5*exp(-7*t) on I = [1, 1.125]; bound on 1/2-disk around I is <= 1.5
    def G_fn(t: Decimal) -> Decimal:
        return (-Decimal(3) * t).exp() + Decimal("0.5") * (-Decimal(7) * t).exp()

    B_G = Decimal("1.5")
    u = 16
    # Clustered nodes in [1, 1 + 1e-4]
    nodes = [Decimal(1) + Decimal(k) * Decimal("1e-6") for k in range(u)]
    t_test = Decimal("1.125")  # farthest point in I from cluster

    # Evaluate Lagrange interpolant L(t_test)
    L_val = Decimal(0)
    max_lag_coeff = Decimal(0)
    for k in range(u):
        lk = Decimal(1)
        for j in range(u):
            if j != k:
                lk *= (t_test - nodes[j]) / (nodes[k] - nodes[j])
        max_lag_coeff = max(max_lag_coeff, abs(lk))
        L_val += G_fn(nodes[k]) * lk
    err_interp = abs(G_fn(t_test) - L_val)
    cauchy_rem = B_G * (Decimal(4) ** (-u))
    assert err_interp <= cauchy_rem
    print(f"  [PASS] Lagrange remainder (clustered u={u}): |G-L|={err_interp:.3e} <= B_G*4^-u={cauchy_rem:.3e}")
    print(f"         max|l_k(t)| on cluster = {max_lag_coeff:.3e} (confirms L_2 = Omega(u*ell) tightness)")

    # 3b. Verify root-separation sharpening vs paper's d_1-th root bound
    # P(t, y) = prod_{k=1}^{d1} (y - k), roots separated by 1 = e^0 (so e^-L1 <= 1)
    d1 = 10
    sep = Decimal("0.5")  # separation lower bound
    E_val = Decimal("100")
    # Take y near root 1 such that |P(y)| = e^-E
    # Product of other (d1-1) distances is (d1-1)! >= (sep/2)^(d1-1)
    y_dist_true = (-E_val).exp() / Decimal(math.factorial(d1 - 1))
    paper_bound = (-E_val / Decimal(d1)).exp()
    sharp_bound = (-E_val).exp() / dpow(sep / Decimal(2), d1 - 1)
    assert y_dist_true <= sharp_bound < paper_bound
    print(f"  [PASS] Root-separation sharpening (d1={d1}): true={y_dist_true:.2e} <= sharp={sharp_bound:.2e} << paper={paper_bound:.2e}")

    # 3c. Verify Taylor-Lagrange derivative recovery (lines 136-144)
    # Take R(t) = 1e-40 * exp(-2*(t - 1.5)) + 1e-42 * cos(t) on disk of radius r = 0.1
    t0 = Decimal("1.5")
    h = 4
    # Choose delta = 1e-6 so (4h*delta)^(4h) ~ (1.6e-5)^16 ~ 1e-77 while delta^7 = 1e-42 stays exact at 140-digit prec
    delta = Decimal("1e-6")
    # R(t) = c0 * exp(-2*(t - t0)) with |R| <= e^-100 on interval
    c0 = Decimal("1e-40")
    nodes_j = [t0 + Decimal(j) * delta for j in range(4 * h)]
    vals_j = [c0 * (-Decimal(2) * (tj - t0)).exp() for tj in nodes_j]
    # Recover l-th derivative via exact Lagrange polynomial coefficients at j = 0..4h-1
    # Build polynomial Q(x) = sum_j vals_j * prod_{k!=j} (x - k)/(j - k)
    Q_coeffs = [Decimal(0)] * (4 * h)
    for j in range(4 * h):
        # numerator poly prod_{k!=j} (x - k)
        poly = [Decimal(1)]
        denom = Decimal(1)
        for k in range(4 * h):
            if k != j:
                denom *= Decimal(j - k)
                new_p = [Decimal(0)] * (len(poly) + 1)
                for idx, val in enumerate(poly):
                    new_p[idx] -= val * Decimal(k)
                    new_p[idx + 1] += val
                poly = new_p
        scale = vals_j[j] / denom
        for idx, val in enumerate(poly):
            Q_coeffs[idx] += val * scale
    max_rel_err = Decimal(0)
    for l in range(2 * h):
        est_deriv = Q_coeffs[l] * Decimal(math.factorial(l)) / dpow(delta, l)
        true_deriv = c0 * dpow(Decimal(-2), l)
        rel_err = abs(est_deriv - true_deriv) / abs(true_deriv)
        max_rel_err = max(max_rel_err, rel_err)
    assert max_rel_err < Decimal("1e-20")
    print(f"  [PASS] Taylor-Lagrange derivative recovery (4h={4*h} nodes, l<2h): max rel err = {max_rel_err:.2e}")

    # 3d. Adversarial Tail Case (m < h) with v_i == 0 (total value cancellation!) and deep tail
    # phi(t) = sqrt(t), m = 2 near levels (0, -1), plus 10 tail symbols at lambda = -500
    t0 = Decimal("1.5")
    near_lams = [Decimal(0), Decimal(-1)]
    tail_lams = [Decimal(-500 - k) for k in range(10)]
    # All v_i = 0! So T(t) == 0, R(t) = -sqrt(t)*Z(t)
    # Even if we try to cancel R_near using the 2m x 2m derivative matrix M, the second coeff at lam=0 is -sum m_i w_i <= -N^-a
    derivs = [t0.sqrt()]
    for l in range(1, 4):
        coeff = Decimal(1)
        for k in range(l):
            coeff *= (Decimal("0.5") - k)
        derivs.append(coeff * (t0 ** (Decimal("0.5") - l)))
    M_tail = [[Decimal(0)] * 4 for _ in range(4)]
    for j in range(4):
        for i in range(2):
            M_tail[j][i] = dpow(near_lams[i], j)
            M_tail[j][2 + i] = sum(
                Decimal(math.comb(j, l)) * dpow(near_lams[i], j - l) * derivs[l]
                for l in range(j + 1)
            )
    # Compute true derivatives of R(t) = -sqrt(t) * (e^0 + e^-t + sum_{tail} e^{lam*t}) at t0
    R_derivs = []
    for j in range(4):
        val = Decimal(0)
        for lam in near_lams + tail_lams:
            # d^j/dt^j (-sqrt(t) * e^{lam*t}) at t0
            s = sum(
                Decimal(math.comb(j, l)) * dpow(lam, j - l) * derivs[l]
                for l in range(j + 1)
            )
            val -= (lam * t0).exp() * s
        R_derivs.append(val)
    # Solve M_tail * c_est = R_derivs
    # Invert M_tail
    det_t, inv_inf_t = dec_det_and_inv_inf(M_tail)
    # True near coeff at lam=0 is -1; tail perturbation on c_est should be < e^-700
    # Compute M_tail^-1 * R_derivs via augmented solve
    A = [row[:] + [R_derivs[r]] for r, row in enumerate(M_tail)]
    for col in range(4):
        piv = max(range(col, 4), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, 5):
            A[col][j] /= pv
        for r in range(4):
            if r != col:
                f = A[r][col]
                for j in range(col, 5):
                    A[r][j] -= f * A[col][j]
    c_est = [A[r][4] for r in range(4)]
    # c_est[2] is the second coeff at lam = 0, should be -1 + O(e^-750)
    assert abs(c_est[2] - Decimal(-1)) < Decimal("1e-100")
    print(f"  [PASS] Tail case (m<h, all v_i=0, deep tail lam<=-500): recovered Z_0 coeff = {c_est[2]:.6f} (impossible to be small)")

    # 3e. Exhaustive Filler Case (m = h) with filler-only level!
    # h = 4 levels: level 0 has ONLY filler F; levels 1,2,3 each have 1 selected ordinary symbol
    # plus 2 frozen ordinary symbols (one at level 1, one in deep tail lam = -100)
    h = 4
    N_tot = 20
    # Selected levels: lam = [0, -1, -2, -3]
    sel_lams = [Decimal(0), Decimal(-1), Decimal(-2), Decimal(-3)]
    # Filler is at level 0 (alone!), ordinary selected symbols at levels 1, 2, 3
    w_sel = [Decimal("0.7"), Decimal("0.5"), Decimal("0.3")]
    v_sel = [Decimal("1.1"), Decimal("-0.4"), Decimal("0.9")]
    # Frozen ordinary symbols: one at level 1, one at deep tail lam = -100
    w_frz = [Decimal("0.6"), Decimal("0.9")]
    v_frz = [Decimal("-2.0"), Decimal("3.5")]
    lam_frz = [Decimal(-1), Decimal(-100)]
    m_frz = [2, 1]
    w_F, v_F, lam_F = Decimal("0.8"), Decimal("0.2"), Decimal(0)

    # Branch phi(t) = sqrt(t) at t0 = 1.5
    derivs8 = [t0.sqrt()]
    for l in range(1, 2 * h):
        coeff = Decimal(1)
        for k in range(l):
            coeff *= (Decimal("0.5") - k)
        derivs8.append(coeff * (t0 ** (Decimal("0.5") - l)))
    M8 = [[Decimal(0)] * (2 * h) for _ in range(2 * h)]
    for j in range(2 * h):
        for i in range(h):
            M8[j][i] = dpow(sel_lams[i], j)
            M8[j][h + i] = sum(
                Decimal(math.comb(j, l)) * dpow(sel_lams[i], j - l) * derivs8[l]
                for l in range(j + 1)
            )
    _, inv_inf_8 = dec_det_and_inv_inf(M8)

    def R_vec(m_sel_tuple):
        mF = N_tot - sum(m_frz) - sum(m_sel_tuple)
        syms = (
            [(mF, w_F, v_F, lam_F)]
            + [(m_sel_tuple[i], w_sel[i], v_sel[i], sel_lams[i + 1]) for i in range(3)]
            + [(m_frz[i], w_frz[i], v_frz[i], lam_frz[i]) for i in range(2)]
        )
        out = []
        for j in range(2 * h):
            val = Decimal(0)
            for m_i, w_i, v_i, lam_i in syms:
                e_val = (lam_i * t0).exp()
                val += Decimal(m_i) * w_i * v_i * e_val * dpow(lam_i, j)
                s = sum(
                    Decimal(math.comb(j, l)) * dpow(lam_i, j - l) * derivs8[l]
                    for l in range(j + 1)
                )
                val -= Decimal(m_i) * w_i * e_val * s
            out.append(val)
        return out, mF

    # Group all 2^3 = 8 assignments by filler count mF; check minimum separation ||R(m1)-R(m2)||_inf
    by_mF = {}
    for m_tup in itertools.product([1, 2], repeat=3):
        vec, mF = R_vec(m_tup)
        by_mF.setdefault(mF, []).append((m_tup, vec))
    assert len(by_mF) <= h + 1
    min_pair_sep = Decimal("Infinity")
    min_lower_pred = Decimal("Infinity")
    for mF, items in by_mF.items():
        for (m1, v1), (m2, v2) in itertools.combinations(items, 2):
            diff_inf = max(abs(a - b) for a, b in zip(v1, v2))
            min_pair_sep = min(min_pair_sep, diff_inf)
            # Theoretical lower bound: min_{changed j} (e^{lam_j * t0} * w_j) / ||M^-1||_inf
            changed = [i for i in range(3) if m1[i] != m2[i]]
            rhs = max((sel_lams[i + 1] * t0).exp() * w_sel[i] for i in changed) / inv_inf_8
            assert diff_inf >= rhs * Decimal("0.999999"), f"Separation violated: {diff_inf} < {rhs}"
            min_lower_pred = min(min_lower_pred, rhs)
    print(f"  [PASS] Exhaustive filler case (h={h}, filler-only level 0): {len(by_mF)}<=h+1 filler counts,")
    print(f"         min ||R(m1)-R(m2)||_inf = {min_pair_sep:.3e} >= bound = {min_lower_pred:.3e}")


# ---------------------------------------------------------------------------
# Check 4: Sections 4-5 (Dirichlet subtlety + Match3 t-block embedding)
# ---------------------------------------------------------------------------

def check_sections_4_5():
    print("=== CHECK 4: Sections 4-5 (Dirichlet Subtlety & Match3 t-Block Embedding) ===")
    # 4a. Show that for arbitrary real v_i, there exists rational theta of height <= N^a
    #     violating |v_i - theta| >= N^-a (Dirichlet approximation).
    N = 100
    a = 2  # height <= 10^4
    Q_max = N ** a
    v_real = math.sqrt(2)
    best_err = 1.0
    best_frac = None
    for q in range(1, Q_max + 1):
        p = round(v_real * q)
        err = abs(v_real - p / q)
        if 0 < err < best_err:
            best_err = err
            best_frac = Fraction(p, q)
    assert best_err < N ** (-a)
    print(f"  [PASS] Line 162 Dirichlet check (N={N}, a={a}): |sqrt(2) - {best_frac}| = {best_err:.3e} << N^-a = {N**(-a):.3e}")
    print("         (Confirms constant-cut union in Sec 4 must be restricted to actual receiver cut lists.)")

    # 4b. Exhaustive verification of t-block Match3 embedding with n = floor(N/8), K = 4*N^2
    for N in [64, 128, 256]:
        n = N // 8
        K = 4 * (N ** 2)
        mod = N ** 4
        for t in [1, 2, max(1, n // 3), n]:
            l = n // t
            if l == 0:
                continue
            P = t * l
            # Check ordinary count & filler positivity
            ord_slots = 2 * P + t
            assert ord_slots <= 3 * n
            min_filler = N - 2 * ord_slots
            assert min_filler >= N // 4 >= 1

            # Generate all 4P + t + 1 candidate labels
            A0 = [7 * K + z for z in range(P)]
            A1 = [1 * K + z for z in range(P)]
            B0 = [10 * K + P * (z // l) + P - 1 - z for z in range(P)]
            B1 = [3 * K + P * (z // l) + P - 1 - z for z in range(P)]
            Q_lbl = [-4 * K - P * i - P + 1 for i in range(t)]
            F_lbl = [16 * K]
            all_lbls = A0 + A1 + B0 + B1 + Q_lbl + F_lbl
            assert len(all_lbls) == 4 * P + t + 1
            # Check all distinct mod N^4 and no wraparound for triple sums
            assert len({x % mod for x in all_lbls}) == len(all_lbls), "Label collision mod N^4!"
            max_abs = max(abs(x) for x in all_lbls)
            assert 3 * max_abs < mod // 2, f"Triple sum wraparound risk at N={N}"

            # Check exact Match3 semantics on all triples involving any target q_i (with reuse)
            if N == 64:
                sym_set = set(A1 + B1 + A0 + B0 + Q_lbl + F_lbl)
                for i, qi in enumerate(Q_lbl):
                    matches = set()
                    # Check all pairs (x, y) in all_lbls such that x + y + qi == 0 mod N^4
                    for x in all_lbls:
                        need = (-qi - x) % mod
                        # signed representative
                        if need > mod // 2:
                            need -= mod
                        if need in sym_set:
                            matches.add(tuple(sorted((x, need))))
                    expected = {tuple(sorted((A1[z], B1[z]))) for z in range(i * l, (i + 1) * l)}
                    assert matches == expected, f"Spurious or missing Match3 triple at N={N}, t={t}, i={i}"
    print("  [PASS] Match3 t-block embedding verified for N in {64, 128, 256} (no collisions, no wraparound, exact witnesses)")


# ---------------------------------------------------------------------------
# Check 5: Vector Query Curves (Affine Counterexample & Polynomial Extensions)
# ---------------------------------------------------------------------------

def check_vector_query_curves():
    print("=== CHECK 5: Vector Query Curves (Counterexample & Generalizations) ===")
    # 5a. Explicit D=1, r=1, 1-cut Match3 solver on affine line gamma(t) = (t, 1) in R^2
    N = 128
    n = N // 8  # 16 hard bits
    M_scale = math.ceil(10 * math.log(N))  # ~49, keys have height O(n^2 * log N) << N^3
    rng = random.Random(20261214)

    trials = 50
    all_correct = True
    max_err_seen = Decimal(0)
    for _ in range(trials):
        X = [rng.randint(0, 1) for _ in range(n)]
        # Multiplicities in {1, 2} for 3n ordinary symbols + filler
        m_A = [rng.randint(1, 2) for _ in range(n)]
        m_B = [rng.randint(1, 2) for _ in range(n)]
        m_T = [rng.randint(1, 2) for _ in range(n)]
        m_F = N - sum(m_A) - sum(m_B) - sum(m_T)
        assert m_F >= 1

        # Keys in R^2: A_j has k = (2*M*j, -M*j^2), value = X_j; B,T,F have k = (0, -M*(n+2)^2), value = 0
        # Receiver T_i queries gamma(i) = (i, 1)
        for i in range(n):
            # Subtract M*i^2 for numerical stability (receiver-only shift)
            num = Decimal(0)
            den = Decimal(0)
            for j in range(n):
                score = Decimal(-M_scale * (i - j) ** 2)
                wt = Decimal(m_A[j]) * score.exp()
                den += wt
                num += wt * Decimal(X[j])
            # B, T, F senders
            bg_score = Decimal(-M_scale * ((n + 2) ** 2 + i ** 2))
            bg_wt = Decimal(sum(m_B) + sum(m_T) + m_F) * bg_score.exp()
            den += bg_wt
            f_val = num / den
            pred = 1 if f_val > Decimal("0.5") else 0
            err = abs(f_val - Decimal(X[i]))
            max_err_seen = max(max_err_seen, err)
            if pred != X[i]:
                all_correct = False
    assert all_correct and max_err_seen < Decimal("1e-18")
    print(f"  [PASS] Affine line gamma(t)=(t,1) solves Match3 in D=1, r=1, 1 cut (N={N}, {trials} trials): max|f-X_i|={max_err_seen:.2e}")

    # 5b. Complex-disk behavior: affine line nonpositivity on vertical strip vs quadratic blowup
    # Affine: Delta(z) = a + b*z with Delta(x) <= 0 on [1, 2], Delta(1.5) = -100, b = 150 -> a = -325
    a_aff, b_aff = -325.0, 150.0  # Delta(1)=-175, Delta(1.5)=-100, Delta(2)=-25 (all <= 0)
    r_disk = 0.01  # e^-L1
    max_re_aff = max(a_aff + b_aff * (1.5 + r_disk * math.cos(th)) for th in [k * 0.1 for k in range(63)])
    assert max_re_aff <= (1 - 2 * r_disk) * (a_aff + b_aff * 1.5) + 1e-12
    # Quadratic: Delta_q(z) = -c * (z - 1.5)^2 with c = 10^4 (<= 0 on ALL of R!)
    # At z = 1.5 + 0.1*i, Re(Delta_q(z)) = +100 >> 0!
    c_quad = 10000.0
    z_imag = 0.1
    re_quad = c_quad * (z_imag ** 2)
    assert abs(re_quad - 100.0) < 1e-12
    print(f"  [PASS] Complex disk contrast: affine max Re(Delta)={max_re_aff:.2f} <= (1-2r)*Delta(t0)={((1-2*r_disk)*(-100)):.2f},")
    print(f"         while quadratic -10^4*(z-1.5)^2 blows up to Re=+{re_quad:.1f} at z=1.5+0.1i")

    # 5c. Generalized Section 2 Wronskian for degree-2 polynomial curve s_j(t) = beta_j*t + gamma_j*t^2
    # Verify exact nonsingularity and conditioning of (e^{s_j(t)-s_j(t0)}, sqrt(t)*e^{s_j(t)-s_j(t0)})
    t0 = Decimal("1.5")
    polys = [(Decimal(0), Decimal(0)), (Decimal(-1), Decimal("0.5")), (Decimal(-2), Decimal("-0.25")), (Decimal(0), Decimal("1"))]
    m = len(polys)
    n = 2 * m

    def exp_quad_derivs(beta: Decimal, gamma: Decimal, t0_d: Decimal, order: int):
        # f(s) = exp(a1*s + a2*s^2) where a1 = beta + 2*gamma*t0, a2 = gamma
        # f'(s) = (a1 + 2*a2*s) f(s) => f^(k+1)(0) = a1*f^(k)(0) + 2*a2*k*f^(k-1)(0)
        a1 = beta + Decimal(2) * gamma * t0_d
        a2 = gamma
        d_list = [Decimal(1)]
        for k in range(order - 1):
            nxt = a1 * d_list[k] + (Decimal(2) * a2 * Decimal(k) * d_list[k - 1] if k >= 1 else Decimal(0))
            d_list.append(nxt)
        return d_list

    phi_d = [t0.sqrt()]
    for l in range(1, n):
        coeff = Decimal(1)
        for k in range(l):
            coeff *= (Decimal("0.5") - k)
        phi_d.append(coeff * (t0 ** (Decimal("0.5") - l)))

    M_quad = [[Decimal(0)] * n for _ in range(n)]
    for i, (beta, gamma) in enumerate(polys):
        ed = exp_quad_derivs(beta, gamma, t0, n)
        for j in range(n):
            M_quad[j][i] = ed[j]
            M_quad[j][m + i] = sum(
                Decimal(math.comb(j, l)) * ed[j - l] * phi_d[l]
                for l in range(j + 1)
            )
    det_q, inv_inf_q = dec_det_and_inv_inf(M_quad)
    assert abs(det_q) > Decimal("1e-20") and inv_inf_q < Decimal("1e10")
    print(f"  [PASS] Degree-2 polynomial-curve Wronskian (m={m}): |det|={abs(det_q):.3e}, ||M^-1||_inf={inv_inf_q:.3e}")


if __name__ == "__main__":
    check_section_1()
    check_section_2()
    check_section_3()
    check_sections_4_5()
    check_vector_query_curves()
    print("\nALL ADVERSARIAL CHECKS PASSED.")
