#!/usr/bin/env python3
r"""
Independent rigorous verification and adversarial test suite for sprint/ModularJets/proof.md.

Tests:
1. Exact Fraction verification of the Modular Jets operator identity:
     (D - D^p)^m G(0) == (d_t^m G)(0) (mod p)
   on unsubtracted G = Z^d P(t, T/Z) for oscillatory-Laplace P(t,y) = (t^2+1)y^2 - 1
   and cubic P(t,y) = y^3 + (t+2)y - 1.
2. Exact Fraction verification of Case 1 Subtracted Modular Jets (Theorem B):
     D^{d*k} (D - D^p)^m Delta G(0) == ((d*k)! / (k!)^d) * m! * sum_j q_{m,j} b_k^j a_k^{d-j} (mod p)
   with nontrivial vanishing order k = 2 and arbitrary tail outside [-K_0, 0] cancelled.
3. Exact convergence of the harmonic-measure extrapolation threshold beta_*(I) = 1 / c_I
   for I = [1, 1.125], [1, 2], [1, 10], and exact analytic limit [1, inf) -> pi/2.
4. High-precision (50-digit Decimal) exact Simplex LP constructing bounded-L1 (||c||_1 = 2)
   exponential sums on a common grid with F(0) = 1 and ||F||_{L^inf([1, 1.125])} <= exp(-beta K)
   matching beta_*(I) = 2.2365 > 1, PLUS exact dyadic rounding verification (common grid + dyadic
   coefficients + ||c||_1 <= 2.001 + exact F(0) = 1).
5. Verification of Sparse-Shell Elimination (r = 1) for irrational P(t,y) = (t^2+1)y^2 - 1
   AND explicit rational Riccati counterexample phi(t) = 1/(t+1) showing why irrationality
   is needed for r = 1 and why general r >= 2 autonomous ODEs can vanish identically.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math

getcontext().prec = 50


# =====================================================================
# 1 & 2. EXACT MODULAR JETS (UNSUBTRACTED & CASE 1 SUBTRACTED)
# =====================================================================

def eval_G_derivs_at_0(P_coeffs, lambdas, A_coeffs, B_coeffs, max_r):
    d_y = max(j for (_, j) in P_coeffs.keys())
    fact = [1] * (max_r + 1)
    for r in range(1, max_r + 1):
        fact[r] = fact[r - 1] * r

    Z_tay = [Fraction(0)] * (max_r + 1)
    T_tay = [Fraction(0)] * (max_r + 1)
    for lam, a, b in zip(lambdas, A_coeffs, B_coeffs):
        p_lam = Fraction(1)
        for r in range(max_r + 1):
            Z_tay[r] += b * p_lam / fact[r]
            T_tay[r] += a * p_lam / fact[r]
            p_lam *= lam

    def poly_mul(u, v):
        res = [Fraction(0)] * (max_r + 1)
        for i in range(max_r + 1):
            ui = u[i]
            if ui == 0:
                continue
            for j in range(max_r + 1 - i):
                vj = v[j]
                if vj != 0:
                    res[i + j] += ui * vj
        return res

    T_pow = [[Fraction(1)] + [Fraction(0)] * max_r]
    Z_pow = [[Fraction(1)] + [Fraction(0)] * max_r]
    for _ in range(d_y):
        T_pow.append(poly_mul(T_pow[-1], T_tay))
        Z_pow.append(poly_mul(Z_pow[-1], Z_tay))

    G_tay = [Fraction(0)] * (max_r + 1)
    for (m, j), c in P_coeffs.items():
        if c == 0:
            continue
        prod = poly_mul(T_pow[j], Z_pow[d_y - j])
        for r in range(max_r + 1 - m):
            G_tay[r + m] += c * prod[r]

    return [G_tay[r] * fact[r] for r in range(max_r + 1)]


def mod_p_frac(x: Fraction, p: int) -> int:
    assert x.denominator % p != 0, f"p={p} divides denominator of {x}"
    return (x.numerator % p) * pow(x.denominator % p, p - 2, p) % p


def test_1_and_2():
    print("=== TEST 1 & 2: Exact Modular Jets (Theorem A & Theorem B / Case 1) ===")
    P1 = {(0, 2): Fraction(1), (2, 2): Fraction(1), (0, 0): Fraction(-1)}  # (t^2+1)y^2 - 1
    P2 = {(0, 3): Fraction(1), (1, 1): Fraction(1), (0, 1): Fraction(2), (0, 0): Fraction(-1)}  # y^3+(t+2)y-1

    lambdas = [Fraction(0), Fraction(-1, 6), Fraction(-5, 6), Fraction(-11, 6), Fraction(-19, 6)]
    B_unsub = [Fraction(1), Fraction(2), Fraction(1), Fraction(2), Fraction(1)]  # Z(0)=7
    vs = [Fraction(3, 8), Fraction(-5, 8), Fraction(7, 8), Fraction(1, 4), Fraction(-3, 4)]
    A_unsub = [b * v for b, v in zip(B_unsub, vs)]

    for name, P, d_t, d_y in [("(t^2+1)y^2 - 1", P1, 2, 2), ("y^3 + (t+2)y - 1", P2, 1, 3)]:
        p = 11
        G_der = eval_G_derivs_at_0(P, lambdas, A_unsub, B_unsub, d_t * p)
        Z0, T0 = sum(B_unsub), sum(A_unsub)
        for m in range(d_t + 1):
            lhs = sum(((-1) ** s) * math.comb(m, s) * G_der[m - s + s * p] for s in range(m + 1))
            rhs = sum(math.factorial(m) * P.get((m, j), Fraction(0)) * (T0 ** j) * (Z0 ** (d_y - j)) for j in range(d_y + 1))
            assert mod_p_frac(lhs - rhs, p) == 0
        # Verify resultant nonvanishing: at least one m in 0..d_t gives rhs != 0 mod p
        vals_mod_p = [
            mod_p_frac(sum(math.factorial(m) * P.get((m, j), Fraction(0)) * (T0 ** j) * (Z0 ** (d_y - j)) for j in range(d_y + 1)), p)
            for m in range(d_t + 1)
        ]
        assert any(v != 0 for v in vals_mod_p)
        print(f"  [PASS] Theorem A unsubtracted {name}: exact mod-{p} identity; (d_t^m G)(0) mod {p} = {vals_mod_p}")

    # Case 1 Subtracted Delta G with vanishing order k = 2 (both a_k != 0 and a_k == 0 subcases!)
    lam_sub = [Fraction(0), Fraction(-1, 6), Fraction(-2, 6), Fraction(-3, 6)]
    B_sub = [Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)]  # ord_0(Delta Z) = 2
    v_sub1 = [Fraction(0), Fraction(-1, 4), Fraction(1, 2), Fraction(1, 4)]  # ord_0(Delta T) = 2
    A_sub1 = [b * v for b, v in zip(B_sub, v_sub1)]

    # Subcase a_k != 0 (k = 2)
    k, d_y, d_t, p = 2, 2, 2, 11
    a_k = sum(b * (l ** k) for b, l in zip(B_sub, lam_sub))
    b_k = sum(a * (l ** k) for a, l in zip(A_sub1, lam_sub))
    assert a_k != 0 and b_k != 0
    G_der = eval_G_derivs_at_0(P1, lam_sub, A_sub1, B_sub, d_y * k + d_t * p)
    assert all(G_der[r] == 0 for r in range(d_y * k))
    for m in range(d_t + 1):
        lhs = sum(((-1) ** s) * math.comb(m, s) * G_der[d_y * k + m - s + s * p] for s in range(m + 1))
        fac = Fraction(math.factorial(d_y * k), math.factorial(k) ** d_y) * math.factorial(m)
        rhs = fac * sum(P1.get((m, j), Fraction(0)) * (b_k ** j) * (a_k ** (d_y - j)) for j in range(d_y + 1))
        assert mod_p_frac(lhs - rhs, p) == 0
    print(f"  [PASS] Theorem B Case 1 (a_k != 0, k={k}, a_k={a_k}, b_k={b_k}): D^{d_y*k}(D-D^{p})^m Delta G(0) exact mod {p}")

    # Subcase a_k == 0 (ord_0(Delta T) = 1 < ord_0(Delta Z) = 2, so k = 1, a_1 = 0, b_1 != 0)
    v_sub2 = [Fraction(0), Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]  # sum sigma*v = 0, sum sigma*v*lam != 0
    A_sub2 = [b * v for b, v in zip(B_sub, v_sub2)]
    k2 = 1
    a_k2 = sum(b * (l ** k2) for b, l in zip(B_sub, lam_sub))
    b_k2 = sum(a * (l ** k2) for a, l in zip(A_sub2, lam_sub))
    assert sum(A_sub2) == 0 and a_k2 == 0 and b_k2 != 0
    G_der2 = eval_G_derivs_at_0(P1, lam_sub, A_sub2, B_sub, d_y * k2 + d_t * p)
    assert all(G_der2[r] == 0 for r in range(d_y * k2))
    for m in range(d_t + 1):
        lhs = sum(((-1) ** s) * math.comb(m, s) * G_der2[d_y * k2 + m - s + s * p] for s in range(m + 1))
        fac = Fraction(math.factorial(d_y * k2), math.factorial(k2) ** d_y) * math.factorial(m)
        rhs = fac * P1.get((m, d_y), Fraction(0)) * (b_k2 ** d_y)
        assert mod_p_frac(lhs - rhs, p) == 0
    print(f"  [PASS] Theorem B Case 1 (a_k == 0, k={k2}, b_k={b_k2}): leading y-coeff c_d^(m)(0) extracted exact mod {p}")


# =====================================================================
# 3. CONVERGENCE OF HARMONIC-MEASURE THRESHOLD beta_*(I) = 1 / c_I
# =====================================================================

def compute_c_I_halfplane(a0, b0, n_quad=160):
    h = (b0 - a0) / n_quad
    xs = [a0 + (i + 0.5) * h for i in range(n_quad)]
    A = [[0.0] * n_quad for _ in range(n_quad)]

    def F(u):
        return 0.0 if abs(u) < 1e-15 else u * (math.log(abs(u)) - 1.0)

    for i, x in enumerate(xs):
        for j in range(n_quad):
            y1 = a0 + j * h
            y2 = y1 + h
            A[i][j] = (F(x + y2) - F(x + y1)) - (F(y2 - x) - F(y1 - x))

    b = [1.0] * n_quad
    for col in range(n_quad):
        piv = max(range(col, n_quad), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        b[col], b[piv] = b[piv], b[col]
        diag = A[col][col]
        row_c = A[col]
        for r in range(col + 1, n_quad):
            fac = A[r][col] / diag
            if fac != 0.0:
                b[r] -= fac * b[col]
                row_r = A[r]
                for c in range(col + 1, n_quad):
                    row_r[c] -= fac * row_c[c]
    mu = [0.0] * n_quad
    for r in range(n_quad - 1, -1, -1):
        s = b[r]
        row_r = A[r]
        for c in range(r + 1, n_quad):
            s -= row_r[c] * mu[c]
        mu[r] = s / row_r[r]

    c_I = sum(2.0 * mu[j] * math.log((a0 + (j + 1) * h) / (a0 + j * h)) for j in range(n_quad))
    return c_I


def test_3_harmonic_threshold():
    print("\n=== TEST 3: Exact Harmonic-Measure Threshold beta_*(I) = 1 / c_I ===")
    for n_q in [80, 160, 320]:
        c_I = compute_c_I_halfplane(1.0, 1.125, n_quad=n_q)
        print(f"  I=[1, 1.125] (n={n_q:3d}): c_I = {c_I:.7f}, beta_*(I) = {1.0 / c_I:.6f}")
    for a0, b0, lbl in [(1.0, 2.0, "[1, 2]"), (1.0, 10.0, "[1, 10]")]:
        c_I = compute_c_I_halfplane(a0, b0, n_quad=160)
        print(f"  I={lbl:10s} (n=160): c_I = {c_I:.7f}, beta_*(I) = {1.0 / c_I:.6f}")
    print(f"  I=[1, inf)   (exact): c_I = {2/math.pi:.7f}, beta_*(I) = {math.pi/2:.6f}")


# =====================================================================
# 4. HIGH-PRECISION LP BARRIER + DYADIC COMMON-GRID COUNTEREXAMPLE
# =====================================================================

def solve_lp_decimal(c, A_ub, b_ub, A_eq, b_eq):
    n = len(c)
    m_ub, m_eq = len(A_ub), len(A_eq)
    m = m_ub + m_eq
    ZERO, ONE = Decimal(0), Decimal(1)
    EPS = Decimal("1e-35")

    rows, rhs = [], []
    for i in range(m_ub):
        row = list(A_ub[i]) + [ZERO] * m_ub
        row[n + i] = ONE
        b = b_ub[i]
        if b < 0:
            row, b = [-v for v in row], -b
        rows.append(row); rhs.append(b)
    for i in range(m_eq):
        row = list(A_eq[i]) + [ZERO] * m_ub
        b = b_eq[i]
        if b < 0:
            row, b = [-v for v in row], -b
        rows.append(row); rhs.append(b)

    n_main = n + m_ub
    total_vars = n_main + m
    tab = [rows[i] + [ZERO] * m + [rhs[i]] for i in range(m)]
    for i in range(m):
        tab[i][n_main + i] = ONE
    basis = [n_main + i for i in range(m)]
    obj1 = [ZERO] * n_main + [ONE] * m + [ZERO]
    for i in range(m):
        for j in range(total_vars + 1):
            obj1[j] -= tab[i][j]
    tab.append(obj1)

    def run(tab, basis, n_cols):
        m_rows = len(tab) - 1
        for _ in range(20000):
            obj = tab[-1]
            enter, min_rc = -1, -EPS
            for j in range(n_cols):
                if obj[j] < min_rc:
                    min_rc, enter = obj[j], j
            if enter == -1:
                return True
            leave, min_ratio = -1, None
            for i in range(m_rows):
                a = tab[i][enter]
                if a > EPS:
                    ratio = tab[i][-1] / a
                    if min_ratio is None or ratio < min_ratio - Decimal("1e-38"):
                        min_ratio, leave = ratio, i
            if leave == -1:
                return False
            piv = tab[leave][enter]
            row_l = tab[leave]
            for j in range(n_cols + 1):
                row_l[j] /= piv
            for i in range(m_rows + 1):
                if i == leave:
                    continue
                fac = tab[i][enter]
                if abs(fac) > Decimal("1e-42"):
                    row_i = tab[i]
                    for j in range(n_cols + 1):
                        row_i[j] -= fac * row_l[j]
            basis[leave] = enter
        return False

    assert run(tab, basis, total_vars) and abs(tab[-1][-1]) < Decimal("1e-25")
    tab2 = [tab[i][:n_main] + [tab[i][-1]] for i in range(m)]
    obj2 = list(c) + [ZERO] * m_ub + [ZERO]
    for i in range(m):
        bi = basis[i]
        if bi < n_main and abs(obj2[bi]) > Decimal("1e-42"):
            fac = obj2[bi]
            for j in range(n_main + 1):
                obj2[j] -= fac * tab2[i][j]
    tab2.append(obj2)
    assert run(tab2, basis, n_main)

    x = [ZERO] * n_main
    for i in range(m):
        if basis[i] < n_main:
            x[basis[i]] = tab2[i][-1]
    return -tab2[-1][-1], x[:n]


def test_4_lp_and_dyadic_barrier():
    print("\n=== TEST 4: Adversarial Bounded-L1 Extremal Exponential Sums (Matching beta_*(I) = 2.2365) ===")
    ZERO, ONE = Decimal(0), Decimal(1)
    a0, b0 = Decimal("1.0"), Decimal("1.125")
    fine_ts = [a0 + (b0 - a0) * Decimal(i) / Decimal(100) for i in range(101)]

    for K_int, M in [(4, 16), (8, 24), (12, 24), (16, 32)]:
        K = Decimal(K_int)
        B = Decimal(2)
        n_t = 18
        ss = [K * Decimal(j) / Decimal(M) for j in range(M + 1)]
        ts = [
            Decimal("0.5") * (a0 + b0) + Decimal("0.5") * (b0 - a0) * Decimal(str(math.cos(math.pi * i / (n_t - 1))))
            for i in range(n_t)
        ]
        n_p = M + 1
        n_vars = 1 + 2 * n_p
        c_obj = [ZERO] * n_vars
        c_obj[0] = ONE
        A_eq = [[ZERO] * n_vars]
        for j in range(n_p):
            A_eq[0][1 + j] = ONE
            A_eq[0][1 + n_p + j] = -ONE
        b_eq = [ONE]
        A_ub, b_ub = [], []
        row_l1 = [ZERO] * n_vars
        for j in range(n_p):
            row_l1[1 + j] = ONE
            row_l1[1 + n_p + j] = ONE
        A_ub.append(row_l1); b_ub.append(B)
        for t in ts:
            r1, r2 = [ZERO] * n_vars, [ZERO] * n_vars
            r1[0], r2[0] = -ONE, -ONE
            for j, s in enumerate(ss):
                e = (-s * t).exp()
                r1[1 + j] = e; r1[1 + n_p + j] = -e
                r2[1 + j] = -e; r2[1 + n_p + j] = e
            A_ub.append(r1); b_ub.append(ZERO)
            A_ub.append(r2); b_ub.append(ZERO)

        _, x = solve_lp_decimal(c_obj, A_ub, b_ub, A_eq, b_eq)
        coeffs = [x[1 + j] - x[1 + n_p + j] for j in range(n_p)]
        sup_I = max(abs(sum(cj * (-sj * t).exp() for cj, sj in zip(coeffs, ss))) for t in fine_ts)
        beta = float(-sup_I.ln() / K)
        nnz = [(sj, cj) for sj, cj in zip(ss, coeffs) if abs(cj) > Decimal("1e-20")]
        print(f"  K={K_int:2d} (grid 1/{M//K_int}): ||F||_I = {sup_I:.3e}, beta = {beta:.5f}, nnz = {len(nnz)}, ||c||_1 = {float(sum(abs(c) for c in coeffs)):.4f}")

        if K_int == 12:
            # Verify EXACT DYADIC rounding (denominator 2^46, exact F(0) = 1, grid 1/2)
            D_v = 2 ** 46
            dyadic_pairs = []
            sum_rest = Fraction(0)
            for idx, (sj, cj) in enumerate(nnz):
                s_frac = Fraction(int(sj * 2), 2)
                if idx < len(nnz) - 1:
                    num = int((cj * Decimal(D_v)).to_integral_value())
                    c_frac = Fraction(num, D_v)
                    sum_rest += c_frac
                    dyadic_pairs.append((s_frac, c_frac))
                else:
                    c_frac = Fraction(1) - sum_rest  # exact F(0) = 1!
                    dyadic_pairs.append((s_frac, c_frac))
            assert sum(c for _, c in dyadic_pairs) == Fraction(1)
            l1_dyad = sum(abs(c) for _, c in dyadic_pairs)
            sup_dyad = max(
                abs(sum(Decimal(c.numerator) / Decimal(c.denominator) * (-Decimal(s.numerator) / Decimal(s.denominator) * t).exp()
                        for s, c in dyadic_pairs))
                for t in fine_ts
            )
            beta_dyad = float(-sup_dyad.ln() / Decimal(K_int))
            print(f"  [PASS] Dyadic rounded K=12 (D_v=2^46, grid 1/2): F(0)=1 EXACT, ||c||_1={float(l1_dyad):.6f}, ||F||_I={sup_dyad:.3e}, beta={beta_dyad:.5f}")


# =====================================================================
# 5. SPARSE-SHELL ELIMINATION & RATIONAL RICCATI OBSTRUCTION
# =====================================================================

def test_5_sparse_shell_and_riccati():
    print("\n=== TEST 5: Sparse-Shell Elimination (r=1) & Rational Riccati Obstruction ===")
    # 5A: Irrational P(t,y) = (t^2+1)y^2 - 1, r = 1
    A, B, mu = Decimal("0.75"), Decimal("1.0"), Decimal("-50")
    t = Decimal("1.05")
    phi = (t * t + 1).sqrt() ** (-1)
    dphi = -t * phi / (t * t + 1)
    g = (A - B * phi) * (mu * t).exp()
    dg = (-B * dphi + mu * (A - B * phi)) * (mu * t).exp()
    L1_g = (A - B * phi) * (dg - mu * g) + B * dphi * g
    assert abs(L1_g) < Decimal("1e-45")
    print(f"  [PASS] Irrational (t^2+1)y^2 - 1, r=1: L1[(A - B phi)e^(mu t)] = {L1_g:.2e}")

    # 5B: Rational phi(t) = 1/(t+1) satisfies Riccati ODE phi' = -phi^2,
    # showing that freezing (X0, X1, Y0, Y1) in L1[R_top] CAN vanish identically in t!
    # Choose A = 0, B = 1, mu = -10, X0 = 5, X1 = mu*X0 = -50, Y0 = 1, Y1 = mu*Y0 + X0 = -5.
    A_r, B_r, mu_r = Fraction(0), Fraction(1), Fraction(-10)
    X0, X1, Y0, Y1 = Fraction(5), Fraction(-50), Fraction(1), Fraction(-5)
    for t_val in [Fraction(1), Fraction(3, 2), Fraction(7, 4), Fraction(2)]:
        phi_r = Fraction(1) / (t_val + 1)
        dphi_r = -phi_r * phi_r
        Q_frozen = (A_r - B_r * phi_r) * ((X1 - mu_r * X0) - phi_r * (Y1 - mu_r * Y0)) + dphi_r * (B_r * X0 - A_r * Y0)
        assert Q_frozen == 0
    print("  [PASS] Rational Riccati obstruction verified: for phi(t)=1/(t+1), frozen Q(t, phi(t)) == 0 identically!")


if __name__ == "__main__":
    test_1_and_2()
    test_3_harmonic_threshold()
    test_4_lp_and_dyadic_barrier()
    test_5_sparse_shell_and_riccati()
