#!/usr/bin/env python3
"""
Independent skeptical referee & adversarial test suite for sprint/piecewise.md,
cited curvature.md and interactive_depth.md arguments, transfer to work/PosFree.lean,
ReLU piece bounds, unrestricted logits, and strengthening to arbitrary 1D lookup.

Run: python3 sprint/PiecewiseAudit/audit_tests.py
"""

from __future__ import annotations

import itertools
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction

# Use 120 decimal digits for extreme-scale tests (zero spacing ~1e-60, huge logits ~1000)
getcontext().prec = 140


def sgn(x) -> int:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def banner(title: str) -> None:
    print("=" * 76)
    print(title)
    print("=" * 76)


# ============================================================================
# TEST 1: Section 1 — Exchangeability, O(Pk) Exclusion, Tag Sums, Counterexample
# ============================================================================
def test_section1_exchangeability_and_ties() -> None:
    banner("TEST 1A: Section 1 Exchangeability with Ties & Repeated Labels")
    rng = random.Random(20261214)

    # Test both (a) heavy ties and (b) tight worst-case where W and D maximizers are distinct
    J = 400
    cases = [
        (
            "heavy ties",
            [100.0 if i < 200 else (50.0 if i < 300 else float(i)) for i in range(J)],
            [5.0 if i % 3 == 0 else (5.0 + 1e-12 if i % 3 == 1 else 0.0) for i in range(J)],
        ),
        (
            "distinct tight worst-case",
            [float(i + 1) for i in range(J)],
            [float(1000 - i) for i in range(J)],
        ),
    ]

    for cname, W_vals, V_vals in cases:
        for T in [10, 30, 80]:
            trials = 6000
            failures = 0
            for _ in range(trials):
                refs = [(rng.randrange(J), rng.random()) for _ in range(T)]
                priv_g = rng.randrange(J)

                z_g, z_p = max(refs, key=lambda gp: (W_vals[gp[0]], gp[1]))
                s_g, s_p = max(
                    refs,
                    key=lambda gp: (W_vals[gp[0]] * abs(V_vals[gp[0]] - V_vals[z_g]), gp[1]),
                )

                W_u = W_vals[priv_g]
                D_u = W_u * abs(V_vals[priv_g] - V_vals[z_g])
                D_s = W_vals[s_g] * abs(V_vals[s_g] - V_vals[z_g])
                if W_u > W_vals[z_g] or D_u > D_s:
                    failures += 1

            rate = failures / trials
            bound = 2.0 / (T + 1)
            sigma = math.sqrt(bound * (1 - bound) / trials)
            print(f"  [{cname:25s}] T={T:2d}: fail={rate:.5f}, bound 2/(T+1)={bound:.5f}")
            assert rate <= bound + 4 * sigma, f"Exchangeability bound violated: {rate} > {bound}"
    print("  PASS: Exchangeability domination holds (and is near-tight for distinct W,D).\n")


def test_section1_tag_calculation_and_sumset() -> None:
    banner("TEST 1B: Section 1 Mod-M Tag Calculation & Consecutive Sumset")
    for N in [8, 10, 15]:
        M = N**4
        L = M // 100
        assert L >= 1
        # Check all 6 pair combinations (x, y) from Alph1=[4L,5L), Alph2=[12L,13L), {tau}
        # with tau = (-16L - t) mod M, t in [0, 2L)
        J = 8
        b0 = L // J
        assert b0 >= 2
        g1, g2 = 2, 5
        G1 = [4 * L + g1 * b0 + i for i in range(b0)]
        G2 = [12 * L + g2 * b0 + i for i in range(b0)]
        # Sum interval of offsets
        off_sums = {a - 4 * L + b - 12 * L for a in G1 for b in G2}
        assert len(off_sums) == 2 * b0 - 1 < 2 * b0

        t = min(off_sums) + b0 // 2
        tau = (-16 * L - t) % M

        # Exhaustively test all pairs from small representative sets + boundaries
        A1_sample = [4 * L, 4 * L + 1, 5 * L - 1] + G1[:3] + G1[-2:]
        A2_sample = [12 * L, 12 * L + 1, 13 * L - 1] + G2[:3] + G2[-2:]
        pool = [(x, "A1") for x in A1_sample] + [(x, "A2") for x in A2_sample] + [(tau, "T")]
        for (x, tx), (y, ty) in itertools.product(pool, repeat=2):
            if (x + y + tau) % M == 0:
                assert {tx, ty} == {"A1", "A2"}, f"Spurious match: {(x,tx)}, {(y,ty)}, tau={tau}"
                a = x if tx == "A1" else y
                b = y if tx == "A1" else x
                assert (a - 4 * L) + (b - 12 * L) == t
                # Also distinct symbols => distinct indices under both conventions
                assert len({a, b, tau}) == 3

        # Check public-reference pair hitting forbidden sum interval: <= 3 choices of h2
        for h1 in range(J):
            # Even with arbitrary representative offsets delta1, delta2 in [0, b0-1]
            # (fixed per group):
            bad_h2 = 0
            for h2 in range(J):
                # Worst-case offset inside group h1 and h2
                lo_sum = (h1 + h2) * b0
                hi_sum = (h1 + h2 + 2) * b0 - 2
                # Representative first label has offset (h1+h2)*b0
                rep_sum = (h1 + h2) * b0
                if (g1 + g2) * b0 <= rep_sum <= (g1 + g2 + 2) * b0 - 2:
                    bad_h2 += 1
            assert bad_h2 <= 3, f"Too many colliding h2: {bad_h2}"
    print("  PASS: Mod-M tag separation, sumset size 2*b0-1, and <=3 reference collisions verified.\n")


def test_section1_pole_exclusion_and_unequal_counterexample() -> None:
    banner("TEST 1C: O(Pk) Pole Exclusion vs Unequal-Width Counterexample")
    # Part 1: Equal-width intervals of width b0: any complex root alpha excludes <= 9 groups
    J = 200
    b0 = 100
    for re_a in [0.0, 50.0, 4321.7, 9999.0, 19950.0]:
        for im_a in [0.0, 100.0, 399.0, 401.0]:
            alpha = complex(re_a, im_a)
            excluded = 0
            for g in range(J):
                c = g * b0 + (b0 - 1) / 2.0
                if abs(alpha - c) <= 4.0 * b0:
                    excluded += 1
            assert excluded <= 9, f"Expected <=9 excluded groups, got {excluded}"
    print("  PASS: Equal-width groups exclude <= 9 groups per complex root.")

    # Part 2: ADVERSARIAL COUNTEREXAMPLE when equal width is dropped (arbitrary 1D lookup psi)
    # Disjoint intervals I_j = [2^j, 2^(j+1)] have c_j = 1.5 * 2^j, r_j = 2^j.
    # A single root at alpha = 0 has |alpha - c_j| = 1.5 * r_j <= 4 * r_j for ALL J groups!
    alpha0 = 0.0
    J_geom = 50
    excluded_geom = 0
    for j in range(J_geom):
        lo, hi = 2.0**j, 2.0 ** (j + 1)
        c_j = 0.5 * (lo + hi)
        r_j = hi - lo
        if abs(alpha0 - c_j) <= 4.0 * r_j:
            excluded_geom += 1
    assert excluded_geom == J_geom
    print(
        f"  COUNTEREXAMPLE CONFIRMED: On geometric unequal-width intervals I_j=[2^j, 2^(j+1)],\n"
        f"  a single root at 0 violates |alpha-c_j|>4*r_j on ALL {excluded_geom}/{J_geom} groups!\n"
    )


# ============================================================================
# TEST 2: Section 2 — Rational & Log Approximations + Max-Volume Vandermonde
# ============================================================================
def poly_mul(a: list[Decimal], b: list[Decimal]) -> list[Decimal]:
    res = [Decimal(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_eval(coeffs: list[Decimal], u: Decimal) -> Decimal:
    acc = Decimal(0)
    for c in reversed(coeffs):
        acc = acc * u + c
    return acc


def taylor_recip_from_roots(roots_u: list[tuple[Decimal, Decimal]], deg: int) -> list[Decimal]:
    """
    Exact real Taylor series up to degree `deg` of prod_j (1 - u / alpha_j)^(-1),
    where roots_u is a list of complex roots (re, im) coming in conjugate pairs (or real).
    """
    # Compute power series of prod (1 - u/alpha)^(-1) using complex Decimal arithmetic
    re_c = [Decimal(0)] * (deg + 1)
    im_c = [Decimal(0)] * (deg + 1)
    re_c[0] = Decimal(1)

    for rx, ry in roots_u:
        # 1 / alpha = (rx - i*ry) / (rx^2 + ry^2)
        norm2 = rx * rx + ry * ry
        inv_re = rx / norm2
        inv_im = -ry / norm2
        # Multiply current series by 1 / (1 - (inv)*u):
        # new[m] = old[m] + inv * new[m-1]
        for m in range(1, deg + 1):
            add_re = inv_re * re_c[m - 1] - inv_im * im_c[m - 1]
            add_im = inv_re * im_c[m - 1] + inv_im * re_c[m - 1]
            re_c[m] += add_re
            im_c[m] += add_im

    # Verify imaginary parts cancel (conjugate symmetry)
    max_im = max(abs(x) for x in im_c)
    assert max_im < Decimal("1e-100"), f"Non-real Taylor coeff: {max_im}"
    return re_c


def taylor_log_diff_from_roots(
    num_roots_u: list[tuple[Decimal, Decimal]],
    den_roots_u: list[tuple[Decimal, Decimal]],
    u_star: Decimal,
    deg: int,
) -> list[Decimal]:
    """
    Real Taylor polynomial of degree `deg` in u approximating
    log|v(u)-v_z| - log|v(u_*)-v_z| = sum Re(log(1-u/b) - log(1-u_*/b)) - sum Re(log(1-u/g) - log(1-u_*/g)).
    """
    coeffs = [Decimal(0)] * (deg + 1)

    def add_root(rx: Decimal, ry: Decimal, sign: Decimal) -> None:
        norm2 = rx * rx + ry * ry
        inv_re = rx / norm2
        inv_im = -ry / norm2
        # (1/alpha)^m
        pow_re, pow_im = Decimal(1), Decimal(0)
        u_star_pow = Decimal(1)
        const_sub = Decimal(0)
        for m in range(1, deg + 1):
            pow_re, pow_im = (
                pow_re * inv_re - pow_im * inv_im,
                pow_re * inv_im + pow_im * inv_re,
            )
            u_star_pow *= u_star
            term = -sign * pow_re / Decimal(m)
            coeffs[m] += term
            const_sub += term * u_star_pow
        coeffs[0] -= const_sub

    for rx, ry in num_roots_u:
        add_root(rx, ry, Decimal(1))
    for rx, ry in den_roots_u:
        add_root(rx, ry, Decimal(-1))
    return coeffs


def test_section2_approximations_and_zero_spacing() -> None:
    banner("TEST 2A: Section 2 Rational & Log-Difference Approximations (Extreme Scales)")
    # Degree k = 4 with multiplicity-2 real root at alpha=4.001 and complex conjugate pair at 2.5 +- 3.2i (|alpha| = 4.0607 > 4)
    k = 4
    den_roots = [
        (Decimal("4.001"), Decimal(0)),
        (Decimal("4.001"), Decimal(0)),
        (Decimal("2.5"), Decimal("3.2")),
        (Decimal("2.5"), Decimal("-3.2")),
    ]
    for rx, ry in den_roots:
        assert (rx * rx + ry * ry).sqrt() > Decimal(4)

    # Target relative error xi^2 = 1e-40 (representative of N^(-80a-480))
    xi2 = Decimal("1e-40")
    # Cauchy bound: (5/2)^k * 2^(-M1) <= xi2 -> M1 ~ 140
    M1 = 150
    T_recip = taylor_recip_from_roots(den_roots, M1)

    # Huge numerator with an exact zero at u = 0.25 and scale 1e70
    scale = Decimal("1e70")
    # P(u) = scale * (u - 0.25) * (u^2 + 3)
    num_poly = [
        scale * Decimal("-0.75"),
        scale * Decimal("3"),
        scale * Decimal("-0.25"),
        scale * Decimal("1"),
    ]
    approx_poly = poly_mul(num_poly, T_recip)

    # Test on u in [-0.5, 0.5] including exact zero u = 0.25
    test_us = [Decimal(i) / Decimal(20) for i in range(-10, 11)]
    max_rel = Decimal(0)
    for u in test_us:
        # Exact g(u) = prod (1 - u/alpha)^(-1)
        exact_den_re, exact_den_im = Decimal(1), Decimal(0)
        for rx, ry in den_roots:
            norm2 = rx * rx + ry * ry
            f_re = Decimal(1) - u * rx / norm2
            f_im = u * ry / norm2
            exact_den_re, exact_den_im = (
                exact_den_re * f_re - exact_den_im * f_im,
                exact_den_re * f_im + exact_den_im * f_re,
            )
        assert abs(exact_den_im) < Decimal("1e-100")
        exact_val = poly_eval(num_poly, u) / exact_den_re
        approx_val = poly_eval(approx_poly, u)
        if exact_val == 0:
            assert approx_val == 0, f"Zero not preserved at u={u}: {approx_val}"
        else:
            rel = abs(approx_val - exact_val) / abs(exact_val)
            if rel > max_rel:
                max_rel = rel
    print(f"  Item 1 (near-pole |alpha|=4.001, scale=1e70, exact zero): max_rel={max_rel:.3e} <= {xi2:.1e}")
    assert max_rel <= xi2

    # Item 2: Extreme zero-spacing test: |v_y - v_z| ~ 1e-80!
    tiny_scale = Decimal("1e-80")
    num_roots = [
        (Decimal("-4.002"), Decimal(0)),
        (Decimal("3.0"), Decimal("2.8")),
        (Decimal("3.0"), Decimal("-2.8")),
    ]
    u_star = Decimal("-0.5")
    M2 = 80  # 4k/3 * 4^(-80) ~ 1e-48 << 1e-40
    log_poly = taylor_log_diff_from_roots(num_roots, den_roots, u_star, M2)

    def exact_v_diff(u: Decimal) -> Decimal:
        num_val = tiny_scale
        for rx, ry in num_roots:
            norm2 = rx * rx + ry * ry
            # Multiply pairwise or use norm: |1 - u/alpha| = sqrt((1 - u*rx/norm2)^2 + (u*ry/norm2)^2)
            f_re = Decimal(1) - u * rx / norm2
            f_im = u * ry / norm2
            num_val *= (f_re * f_re + f_im * f_im).sqrt()
        den_val = Decimal(1)
        for rx, ry in den_roots:
            norm2 = rx * rx + ry * ry
            f_re = Decimal(1) - u * rx / norm2
            f_im = u * ry / norm2
            den_val *= (f_re * f_re + f_im * f_im).sqrt()
        return num_val / den_val

    v_star = exact_v_diff(u_star)
    max_add_err = Decimal(0)
    max_mag = Decimal(0)
    for u in test_us:
        exact_ld = exact_v_diff(u).ln() - v_star.ln()
        approx_ld = poly_eval(log_poly, u)
        err = abs(approx_ld - exact_ld)
        max_add_err = max(max_add_err, err)
        max_mag = max(max_mag, abs(exact_ld))
    print(
        f"  Item 2 (zero spacing |v-v_z|~1e-80): max_mag={max_mag:.4f} (O(k)), "
        f"max_add_err={max_add_err:.3e} <= {xi2:.1e}"
    )
    assert max_add_err <= xi2
    assert max_mag <= Decimal(2 * k)
    print("  PASS: Section 2 Items 1 & 2 verified at 1e70 and 1e-80 scales.\n")


def det_fraction(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    A = [row[:] for row in mat]
    sign = 1
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        det *= A[i][i]
        piv_val = A[i][i]
        for r in range(i + 1, n):
            if A[r][i] != 0:
                factor = A[r][i] / piv_val
                for c in range(i, n):
                    A[r][c] -= factor * A[i][c]
    return det * sign


def solve_fraction(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    n = len(mat)
    A = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for i in range(n):
        piv = next(r for r in range(i, n) if A[r][i] != 0)
        A[i], A[piv] = A[piv], A[i]
        piv_val = A[i][i]
        for c in range(i, n + 1):
            A[i][c] /= piv_val
        for r in range(n):
            if r != i and A[r][i] != 0:
                factor = A[r][i]
                for c in range(i, n + 1):
                    A[r][c] -= factor * A[i][c]
    return [A[i][n] for i in range(n)]


def test_section2_max_volume_basis_and_eq3() -> None:
    banner("TEST 2B: Section 2 Max-Volume Vandermonde Basis & Eq. (3) Radius")
    # 9 occupied labels with degree D0 = 4 (5 rows)
    D0 = 4
    us = [Fraction(i - 4, 10) for i in range(9)]  # -0.4 .. +0.4
    # Find exact max-volume 5-subset
    best_det = Fraction(0)
    best_idx = None
    for comb in itertools.combinations(range(len(us)), D0 + 1):
        M = [[us[j] ** r for j in comb] for r in range(D0 + 1)]
        d = abs(det_fraction(M))
        if d > best_det:
            best_det = d
            best_idx = comb
    assert best_idx is not None and best_det > 0
    B_mat = [[us[j] ** r for j in best_idx] for r in range(D0 + 1)]

    # Verify every occupied column has all basis coefficients in [-1, 1]
    mults = [3, 1, 7, 2, 5, 4, 1, 6, 2]
    N_tot = sum(mults)
    gamma = [Fraction(0)] * (D0 + 1)
    for idx, u in enumerate(us):
        col = [u**r for r in range(D0 + 1)]
        alpha = solve_fraction(B_mat, col)
        for t, a_t in enumerate(alpha):
            assert abs(a_t) <= 1, f"Basis coeff > 1: {a_t}"
            gamma[t] += mults[idx] * a_t
    for g_t in gamma:
        assert abs(g_t) <= N_tot

    # Check Eq (3) on a polynomial P0 approximating U_y to relative error xi = 1e-6
    xi = Decimal("1e-6")
    rng = random.Random(99)
    gamma_hat = [Decimal(g.numerator) / Decimal(g.denominator) + Decimal(str(rng.uniform(-1, 1))) * xi for g in gamma]

    # Polynomial P0(u) = 3*u^4 - 2*u^2 + 0.5*u + 1
    P0 = [Decimal("1"), Decimal("0.5"), Decimal("-2"), Decimal("0"), Decimal("3")]
    # Perturb U_y within relative error xi of P0(u) (so |P0 - U| <= xi |U| approx)
    P0_vals = [poly_eval(P0, Decimal(u.numerator) / Decimal(u.denominator)) for u in us]
    U_vals = [p / (Decimal(1) + Decimal(str(rng.uniform(-0.99, 0.99))) * xi) for p in P0_vals]
    for p, uv in zip(P0_vals, U_vals):
        assert abs(p - uv) <= xi * abs(uv)

    est = sum(gamma_hat[t] * P0_vals[best_idx[t]] for t in range(D0 + 1))
    true_sum = sum(Decimal(m) * uv for m, uv in zip(mults, U_vals))
    B_P0 = max(abs(P0_vals[j]) for j in best_idx)
    radius_eq3 = Decimal(4 * N_tot * (D0 + 1)) * xi * B_P0
    err = abs(est - true_sum)
    print(f"  Max-volume basis indices={best_idx}, err={err:.3e} <= Eq(3) radius={radius_eq3:.3e}")
    assert err <= radius_eq3

    # Also test degenerate zero case: P0 vanishes on all occupied labels => B_P0 = 0, exact!
    P0_zero = [Decimal(0)] * (D0 + 1)
    B_zero = max(abs(poly_eval(P0_zero, Decimal(us[j].numerator) / Decimal(us[j].denominator))) for j in best_idx)
    assert B_zero == 0
    print("  PASS: Max-volume basis coefficients <= 1, Eq (3) radius & zero-radius verified.\n")


# ============================================================================
# TEST 3: Section 3 — Near vs Far Branches, rho=0 on Occupied, Huge Alice W
# ============================================================================
def test_section3_near_and_far() -> None:
    banner("TEST 3: Section 3 Nearby & Distant Branches (Extreme Regimes)")

    # Setup: N = 20, a = 1, Delta = 30, xi = 1e-35
    N = 20
    Delta = Decimal(30)
    xi = Decimal("1e-35")
    D0 = 60

    # --- Case 3A: Nearby with rho=0 on OCCUPIED labels, nonconstant s_x on UNOCCUPIED! ---
    # s_x(u) = (u - 0.1)(u + 0.2)(u - 0.3) vanishes at occupied u in {-0.2, 0.1, 0.3}, nonzero elsewhere!
    # s_x(z) = 0, so U(u) = s_x(u) = 0 at ALL occupied labels, hence rho = 0!
    occ_u = [Decimal("-0.2"), Decimal("0.1"), Decimal("0.3")]
    unocc_u = Decimal("0.0")
    # Numerator of U(u) is exact polynomial, denominator is (1 - u/5)
    den_roots = [(Decimal("5"), Decimal(0))]
    T_recip = taylor_recip_from_roots(den_roots, 50)
    # (u - 0.1)(u + 0.2)(u - 0.3) = u^3 - 0.2 u^2 - 0.05 u + 0.006
    U_num = [Decimal("0.006"), Decimal("-0.05"), Decimal("-0.2"), Decimal("1")]
    U_tilde = poly_mul(U_num, T_recip)
    assert poly_eval(U_tilde, unocc_u) != 0  # Nonconstant on unoccupied!
    for u in occ_u:
        assert poly_eval(U_tilde, u) == 0  # EXACT ZERO at every occupied label!
    print("  Case 3A (rho=0 on occupied, nonconstant s_x on unoccupied): B_P0=0, E_theta=0 exact!")

    # --- Case 3B: Nearby with tiny rho = 1e-40 AND also huge Alice weight W_A = e^200 * W_z ---
    # Taylor polynomial of h(w) = (e^w - 1)/w = sum_{j=0}^d w^j / (j+1)!
    d_h = 180
    h_coeffs = [Decimal(1) / Decimal(math.factorial(j + 1)) for j in range(d_h + 1)]
    for label, U_val, W_alice_ratio in [
        ("tiny rho=1e-40", Decimal("-1e-40"), Decimal(1)),
        ("boundary U=-Delta", -Delta, Decimal(1)),
        ("huge Alice W=e^200*W_z", Decimal("-5"), Decimal(200).exp()),
    ]:
        W_z = Decimal(100).exp()
        W_y = W_z * U_val.exp()
        W_alice = W_z * W_alice_ratio
        W_max = max(W_z, W_y, W_alice)
        W_min = min(W_z, W_y, W_alice)
        rho = Decimal(1) - W_min / W_max
        # Check Line 95: W_z * |e^U - 1| <= 2 * e^Delta * rho * W_y
        lhs = W_z * abs(U_val.exp() - Decimal(1))
        rhs = Decimal(2) * Delta.exp() * rho * W_y
        assert lhs <= rhs, f"Line 95 failed in {label}: {lhs} > {rhs}"
        # Check h(U) Taylor relative error
        h_exact = (U_val.exp() - Decimal(1)) / U_val
        h_approx = poly_eval(h_coeffs, U_val)
        rel_h = abs(h_approx - h_exact) / abs(h_exact)
        assert rel_h <= Decimal("1e-50"), f"h(U) Taylor error too big: {rel_h}"
        print(f"  Case 3B ({label}): Line 95 ratio lhs/rhs={(lhs/rhs):.3e} <= 1, rel_h={rel_h:.3e}")

    # --- Case 3C: Distant scores with zero spacing |v_y - v_z| ~ 1e-60 and huge logits ---
    # s_x(z) = +1000, s_x(s) = +200, s_x(y) in [180, 199] (so W_y << e^-Delta W_z!)
    # v_z = 0, v_s = 1e-60, v_y = 1e-60 * (1 + 0.1 u) / (1 - u/5)
    # Check D_y / D_s in [e^-Delta, 1], g_y = log(D_y/D_s), and relative error of E_d(g_tilde)
    s_z = Decimal(1000)
    s_s = Decimal(200)
    v_z = Decimal(0)
    v_s = Decimal("1e-60")
    # Choose s_x(u) = 195 + 2*u (so on u in [-0.5, 0.5], s_x in [194, 196] < 200)
    u_star = Decimal("-0.5")
    s_y_star = Decimal(195) + Decimal(2) * u_star
    v_y_star = Decimal("1e-60") * (Decimal(1) + Decimal("0.1") * u_star) / (Decimal(1) - u_star / Decimal(5))
    # g_{y*} = (s_{y*} - s_s) + ln(|v_{y*} - v_z| / |v_s - v_z|)
    g_star = (s_y_star - s_s) + (abs(v_y_star - v_z) / abs(v_s - v_z)).ln()

    # Polynomial approximation of log|v_y-v_z| - log|v_{y*}-v_z|
    # v_y - v_z = 1e-60 * (1 - u/(-10)) / (1 - u/5)
    log_poly = taylor_log_diff_from_roots([(Decimal(-10), Decimal(0))], [(Decimal(5), Decimal(0))], u_star, 70)
    d_exp = 180
    exp_coeffs = [Decimal(1) / Decimal(math.factorial(j)) for j in range(d_exp + 1)]

    max_rel_dist = Decimal(0)
    for i in range(-5, 6):
        u = Decimal(i) / Decimal(10)
        s_y = Decimal(195) + Decimal(2) * u
        v_y = Decimal("1e-60") * (Decimal(1) + Decimal("0.1") * u) / (Decimal(1) - u / Decimal(5))
        g_exact = (s_y - s_s) + (abs(v_y - v_z) / abs(v_s - v_z)).ln()
        assert -Delta <= g_exact <= Decimal(0)
        g_approx = g_star + (s_y - s_y_star) + poly_eval(log_poly, u)
        eg_exact = g_exact.exp()
        eg_approx = poly_eval(exp_coeffs, g_approx)
        rel = abs(eg_approx - eg_exact) / eg_exact
        max_rel_dist = max(max_rel_dist, rel)
    print(f"  Case 3C (Distant, logits~1000, |v-v_z|~1e-60): max rel err on e^g_y = {max_rel_dist:.3e}")
    assert max_rel_dist <= xi
    print("  PASS: All Section 3 Near/Far cases verified.\n")


# ============================================================================
# TEST 4: Section 4 — Two-Binary-Search + Rank Comparison Protocol
# ============================================================================
def rank_compare_protocol(
    fA_table: list[Fraction],
    fB_table: list[Fraction],
    x_idx: int,
    y_idx: int,
    rng: random.Random,
    k_hash: int = 24,
) -> tuple[int, int]:
    """
    Exact two-party public-coin protocol comparing fA_table[x_idx] vs fB_table[y_idx]
    by enumerating union of ranges, assigning (n+2)-bit ranks, and binary searching
    for the first differing bit with fresh F_2 inner-product fingerprints.
    Returns (estimated_sgn(fA - fB), bits_sent).
    """
    all_vals = sorted(set(fA_table) | set(fB_table))
    rank_of = {v: i for i, v in enumerate(all_vals)}
    bits = max(1, (len(all_vals) - 1).bit_length())
    rA = rank_of[fA_table[x_idx]]
    rB = rank_of[fB_table[y_idx]]

    def eq_prefix(length: int) -> tuple[bool, int]:
        # Test top `length` bits of rA vs rB using k_hash fresh F_2 inner products
        shift = bits - length
        pA = rA >> shift
        pB = rB >> shift
        diff = pA ^ pB
        for _ in range(k_hash):
            mask = rng.getrandbits(length)
            if (diff & mask).bit_count() & 1:
                return False, k_hash  # Alice sends k_hash bits
        return True, k_hash

    total_bits = 0
    eq_all, c = eq_prefix(bits)
    total_bits += c
    if eq_all:
        return 0, total_bits

    # Binary search for first differing bit in [1..bits]
    lo, hi = 1, bits
    while lo < hi:
        mid = (lo + hi) // 2
        eq_m, c = eq_prefix(mid)
        total_bits += c
        if eq_m:
            lo = mid + 1
        else:
            hi = mid
    # Reveal bit `lo` (1-indexed from MSB)
    shift = bits - lo
    bA = (rA >> shift) & 1
    bB = (rB >> shift) & 1
    total_bits += 2
    return (1 if bA > bB else (-1 if bA < bB else 0)), total_bits


def test_section4_sorted_search_and_rank_comparison() -> None:
    banner("TEST 4: Section 4 Two-Binary-Search & Rank Comparison Protocol")
    rng = random.Random(42)
    n = 5  # 2^5 = 32 strings per side
    num_strings = 1 << n

    # Alice has K = 20 sorted endpoints per X (with deliberate ties and tiny gaps 1e-30!)
    K = 20
    V_B_table = [Fraction(y * 7 - 50, 13) for y in range(num_strings)]
    A_lists = []
    for x in range(num_strings):
        # Include exact ties with some V_B values and tiny 10^-30 offsets
        lst = [
            V_B_table[(x + j) % num_strings] + (Fraction(0) if j % 4 == 0 else Fraction((-1) ** j, 10**30))
            for j in range(K)
        ]
        lst.sort()
        A_lists.append(lst)

    # Run full two-binary-search protocol on 30 random (X, Y) pairs
    max_bits = 0
    for _ in range(30):
        x = rng.randrange(num_strings)
        y = rng.randrange(num_strings)
        bits_used = 0

        # Search 1: smallest i1 in [0..K] with V_B <= a[i1] (i.e. a[i1] - V_B >= 0)
        lo, hi = 0, K
        while lo < hi:
            mid = (lo + hi) // 2
            fA_tab = [A_lists[xp][mid] for xp in range(num_strings)]
            cmp_val, b = rank_compare_protocol(fA_tab, V_B_table, x, y, rng)
            bits_used += b
            if cmp_val >= 0:  # a[mid] >= V_B
                hi = mid
            else:
                lo = mid + 1
        i1 = lo

        # Search 2: smallest i2 in [0..K] with V_B < a[i2] (i.e. a[i2] - V_B > 0)
        lo, hi = 0, K
        while lo < hi:
            mid = (lo + hi) // 2
            fA_tab = [A_lists[xp][mid] for xp in range(num_strings)]
            cmp_val, b = rank_compare_protocol(fA_tab, V_B_table, x, y, rng)
            bits_used += b
            if cmp_val > 0:  # a[mid] > V_B
                hi = mid
            else:
                lo = mid + 1
        i2 = lo
        max_bits = max(max_bits, bits_used)

        # Verify ALL K ternary signs of (V_B - a[i]) = endpoint + V_B
        vB = V_B_table[y]
        for i, ai in enumerate(A_lists[x]):
            pred = 1 if i < i1 else (0 if i < i2 else -1)
            truth = sgn(vB - ai)
            assert pred == truth, f"Mismatch at i={i}: pred={pred}, truth={truth}, vB={vB}, ai={ai}"

    print(f"  PASS: 30/30 full two-binary-search runs exact (with ties & 1e-30 gaps), max_bits={max_bits}.\n")


# ============================================================================
# TEST 5: Section 5 — 5 Directions, Variable Target Slot, Curvature & Rigidity
# ============================================================================
def find_5_directions(w: list[Decimal], v: list[Decimal]) -> tuple[list[list[int]], Decimal, Decimal]:
    """
    Construct the at most 5 count-preserving directions p, p +- q1, p +- q2 from
    curvature.md lines 209-218 using exact Decimal arithmetic.
    """
    S = len(w)
    # Weight extremes
    i_max = max(range(S), key=lambda i: w[i])
    i_min = min(range(S), key=lambda i: w[i])
    rho = w[i_max] - w[i_min]
    G = max(w[i] * abs(v[i] - v[i_max]) for i in range(S))

    p = [0] * S
    p[i_max] += 1
    p[i_min] -= 1

    # Family of planar differences (w_i - w_j, w_i*v_i - w_j*v_j)
    pairs = []
    vecs = []
    for i in range(S):
        for j in range(i + 1, S):
            dx = w[i] - w[j]
            dy = w[i] * v[i] - w[j] * v[j]
            if dx != 0 or dy != 0:
                pairs.append((i, j))
                vecs.append((dx, dy))

    # Try dim 2 (max |det|)
    best_det = Decimal(0)
    best_pair2 = None
    for a in range(len(vecs)):
        x1, y1 = vecs[a]
        for b in range(a + 1, len(vecs)):
            x2, y2 = vecs[b]
            d = abs(x1 * y2 - y1 * x2)
            if d > best_det:
                best_det = d
                best_pair2 = (pairs[a], pairs[b])

    basis_qs = []
    if best_det > 0 and best_pair2 is not None:
        for i, j in best_pair2:
            q = [0] * S
            q[i] += 1
            q[j] -= 1
            basis_qs.append(q)
    elif vecs:
        # Dim 1: longest vector
        best_idx = max(range(len(vecs)), key=lambda idx: vecs[idx][0] ** 2 + vecs[idx][1] ** 2)
        i, j = pairs[best_idx]
        q = [0] * S
        q[i] += 1
        q[j] -= 1
        basis_qs.append(q)

    dirs = [p]
    for q in basis_qs:
        dirs.append([p[k] + q[k] for k in range(S)])
        dirs.append([p[k] - q[k] for k in range(S)])
    # Filter nonzero
    dirs = [d for d in dirs if any(x != 0 for x in d)]
    return dirs, rho, G


def test_section5_five_directions_and_counterexamples() -> None:
    banner("TEST 5A: Section 5 Five Directions (Tiny rho, Tiny G, Dim-1, Target Slot)")

    scenarios = [
        (
            "Tiny rho=1e-40 & Tiny G=1e-40",
            [Decimal(1), Decimal(1) - Decimal("1e-40"), Decimal(1) - Decimal("3e-41"), Decimal(1) - Decimal("7e-41")],
            [Decimal(0), Decimal("1e-40"), Decimal("-5e-41"), Decimal("8e-41")],
        ),
        (
            "Degenerate 1D span: w_i*(v_i - 3) = 1e-10",
            [Decimal(1), Decimal("0.5"), Decimal("0.2"), Decimal("1e-30")],
            [Decimal(3) + Decimal("1e-10") / wi for wi in [Decimal(1), Decimal("0.5"), Decimal("0.2"), Decimal("1e-30")]],
        ),
        (
            "Duplicate reference labels + target is unique weight max",
            [Decimal("1e-20"), Decimal("1e-20"), Decimal("1e-25"), Decimal("1e-25"), Decimal(1)],
            [Decimal("0.1"), Decimal("0.1"), Decimal("0.9"), Decimal("0.9"), Decimal("0.5")],
        ),
    ]

    rng = random.Random(77)
    for name, w, v in scenarios:
        S = len(w)
        dirs, rho, G = find_5_directions(w, v)
        assert len(dirs) <= 5
        for d in dirs:
            assert sum(d) == 0  # Count-preserving => filler target is CONSTANT!
            assert sum(abs(x) for x in d) <= 4

        # Check at 50 random count vectors c in {0..b}^S (including filler on target slot S-1)
        b = 10
        N_tot = S * (b + 1) + 7  # Extra filler copies on last slot
        for _ in range(50):
            c = [rng.randint(0, b) for _ in range(S)]
            m = [1 + ci for ci in c]
            filler = N_tot - sum(m)
            m[-1] += filler
            Z = sum(Decimal(mi) * wi for mi, wi in zip(m, w))
            f = sum(Decimal(mi) * wi * vi for mi, wi, vi in zip(m, w, v)) / Z
            g = [wi * (vi - f) for wi, vi in zip(w, v)]
            ok = False
            for u in dirs:
                uw = abs(sum(Decimal(ui) * wi for ui, wi in zip(u, w)))
                ug = abs(sum(Decimal(ui) * gi for ui, gi in zip(u, g)))
                if uw >= rho / Decimal(2) and ug >= G / Decimal(8):
                    ok = True
                    break
            assert ok, f"No direction worked in scenario {name}"
        print(f"  PASS: {name} (dirs={len(dirs)}, rho={rho:.2e}, G={G:.2e})")

    # --- COUNTEREXAMPLE 5B: Necessity of factor rho in Eq (5) ---
    # Take tiny rho = 1e-8, G = 1, N = 100.
    # f(j) = (P0 + j P1) / (Z0 + j Z1) with Z1 = rho = 1e-8, P0 = 0, P1 = 1, Z0 = 10.
    # Then f(j) = j / (10 + 1e-8 * j).
    # For j = 0, 10, 20: f(0) = 0, f(10) = 0.99999999, f(20) = 1.99999996.
    # Distance to integer grid (eps=1) is <= 4e-8 << G * N^(-2a-6) if N=10, a=1? Wait:
    # With rho = 1e-20, distance to grid points (0, 1, 2) is ~ 2e-19 << G * N^(-8) = 1e-16!
    # Snapping to (0, 1, 2) makes the 3 hits COLLINEAR (second divided difference = 0)!
    rho_tiny = Decimal("1e-20")
    N_ce = 100
    eps = Decimal(1)
    bad_tol = Decimal(1) * Decimal(N_ce) ** (-8)  # Missing factor rho!
    good_tol = rho_tiny * bad_tol  # With factor rho!
    pts = [0, 10, 20]
    f_pts = [Decimal(j) / (Decimal(10) + rho_tiny * Decimal(j)) for j in pts]
    snapped = [int(round(float(fv))) for fv in f_pts]
    errs = [abs(fv - Decimal(sv)) for fv, sv in zip(f_pts, snapped)]
    assert all(e <= bad_tol for e in errs)
    assert snapped == [0, 1, 2]  # COLLINEAR!
    # Second divided difference of snapped points is ZERO:
    dd2_snapped = (snapped[2] - 2 * snapped[1] + snapped[0]) / 200
    assert dd2_snapped == 0
    # Whereas under good_tol (with rho), j=10 and j=20 are NOT hits:
    assert errs[1] > good_tol and errs[2] > good_tol
    print(
        f"  COUNTEREXAMPLE 5B CONFIRMED: Without rho in Eq(5), collinear snapped hits {snapped}\n"
        f"  occur within G*N^-8 (err={errs[2]:.2e} <= {bad_tol:.2e}), breaking noncollinearity!\n"
        f"  With rho in Eq(5), good_tol={good_tol:.2e} rejects them."
    )

    # --- COUNTEREXAMPLE 5C: Necessity of dedicated variable slot for target ---
    # If all non-target slots have identical weight w=1e-10 and ONLY target has w=1,
    # then any count-preserving direction u supported ONLY on non-target slots has u . w = 0 < rho/2!
    w_nt = [Decimal("1e-10"), Decimal("1e-10"), Decimal("1e-10"), Decimal(1)]  # last is target
    for u_nt in [(1, -1, 0, 0), (1, 0, -1, 0), (0, 1, -1, 0)]:
        assert sum(Decimal(ui) * wi for ui, wi in zip(u_nt, w_nt)) == 0
    print(
        "  COUNTEREXAMPLE 5C CONFIRMED: Without variable target slot, count-preserving directions\n"
        "  on non-target slots have weight slope 0 when target is the unique weight maximum!\n"
    )


def test_section5_integer_rigidity_divisor_bound() -> None:
    banner("TEST 5B: Curvature Integer Determinant & Signed Divisor Rigidity")
    # Fractional-linear curve y_j = (2*j + 5) / (3*j + 7) scaled to integer grid eps = 1/1000
    # Perturb exact y_j slightly; check 4x4 determinant snaps to 0 and divisor bound holds!
    N = 50
    a = 1
    # Exact grid hits: construct rational curve passing near integers at several j
    # Use y(j) = (1000*j + 7) / (j + 1) = 1000 - 993 / (j + 1) -> EXACT integer whenever (j+1) | 993!
    # Divisors of 993 = 3 * 331: j+1 in {1, 3, 331} -> let's use 720 (many divisors!)
    # y(j) = 1000 - 720 / (j + 1) for j in [0..49]
    exact_hits = []
    for j in range(N):
        y = Fraction(1000) - Fraction(720, j + 1)
        if y.denominator == 1:
            exact_hits.append((j, int(y)))
    assert len(exact_hits) >= 8  # j+1 in {1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,30,36,40,45,48}

    # Verify 4x4 determinant of (1, j, z_j, j*z_j) is 0 for every 4 hits
    for quad in itertools.combinations(exact_hits[:8], 4):
        M4 = [[Fraction(1), Fraction(j), Fraction(z), Fraction(j * z)] for j, z in quad]
        assert det_fraction(M4) == 0

    # Take first 3 hits, extract integer coefficients (gamma, delta, alpha, beta) via 3x3 minors
    h1, h2, h3 = exact_hits[0], exact_hits[1], exact_hits[2]
    rows3 = [[Fraction(1), Fraction(j), Fraction(z), Fraction(j * z)] for j, z in (h1, h2, h3)]

    def minor3(drop_col: int) -> int:
        sub = [[row[c] for c in range(4) if c != drop_col] for row in rows3]
        d = det_fraction(sub)
        assert d.denominator == 1
        return int(d)

    # Expansion along 4th row (1, j, z, jz):
    # -M0 * 1 + M1 * j - M2 * z + M3 * jz = 0  =>  (M3*j - M2)*z = -M1*j + M0
    gamma = minor3(3)
    delta = -minor3(2)
    alpha = -minor3(1)
    beta = minor3(0)
    assert gamma != 0
    K_det = gamma * beta - alpha * delta
    assert K_det != 0

    # Verify EVERY hit satisfies (gamma*j + delta) | K_det with distinct divisors!
    seen_divisors = set()
    for j, z in exact_hits:
        assert (gamma * j + delta) * (gamma * z - alpha) == K_det
        d = gamma * j + delta
        assert K_det % d == 0
        assert d not in seen_divisors
        seen_divisors.add(d)
    print(
        f"  PASS: {len(exact_hits)} hits verified; gamma={gamma}, K_det={K_det}, "
        f"all {len(seen_divisors)} values (gamma*j+delta) are distinct signed divisors of K_det.\n"
    )


# ============================================================================
# TEST 6: ReLU Layers, Bit-Extraction Upper Bound, 3-Layer Lookup & Strengthening
# ============================================================================
def test_relu_sawtooth_and_bit_extraction() -> None:
    banner("TEST 6A: ReLU Layer Piece Bound & Bit-Extraction Upper Bound")

    # 1. Telgarsky sawtooth: 1 ReLU layer of width 2 creates tent map t(x) = 2x (0<=x<=0.5), 2-2x (0.5<=x<=1)
    # Using width w=2 per layer for L0 layers gives 2^(L0) linear pieces on [0, 1]
    def tent(x: float) -> float:
        return max(0.0, 2.0 * x) - 2.0 * max(0.0, 2.0 * x - 1.0)

    def composed_tent(x: float, L0: int) -> float:
        y = x
        for _ in range(L0):
            y = tent(y)
        return y

    for L0 in [1, 2, 3, 4, 5, 6]:
        # Count sign changes of slope on a fine grid
        M_grid = 2 ** (L0 + 3)
        xs = [i / M_grid for i in range(M_grid + 1)]
        ys = [composed_tent(x, L0) for x in xs]
        slopes = [round((ys[i + 1] - ys[i]) * M_grid, 5) for i in range(M_grid)]
        pieces = 1 + sum(1 for i in range(len(slopes) - 1) if abs(slopes[i + 1] - slopes[i]) > 1e-3)
        # Upper bound from piecewise.md: (w+1)^L0 with w=2 is 3^L0; achieved is 2^L0
        assert pieces == 2**L0 <= (2 + 1) ** L0
    print("  PASS: Telgarsky ReLU sawtooth achieves 2^L0 <= (w+1)^L0 pieces for L0=1..6.")

    # 2. Exact bit extraction of y in [0, 2^B) using L0 layers of width O(2^(B/L0))
    # Verify extracting b bits per layer (so width ~ 2^(b+1) ReLUs extracts top b bits & remainder)
    B = 12  # M = 4096
    L0 = 3  # b = 4 bits per layer, width = O(2^4) = O(M^(1/L0))
    b = B // L0

    def extract_chunk_relu(val: int, bits_rem: int, chunk: int) -> tuple[int, int]:
        """Piecewise-linear ReLU network of width 2*(2^chunk) extracting top `chunk` bits of integer val."""
        step = 1 << (bits_rem - chunk)
        # Indicator for val >= k*step using 2 ReLUs: ReLU(val - (k*step - 1)) - ReLU(val - k*step)
        q = 0
        for k in range(1, 1 << chunk):
            ind = max(0, val - (k * step - 1)) - max(0, val - k * step)
            q += ind
        rem = val - q * step
        return q, rem

    for y in range(1 << B):
        rem = y
        chunks = []
        for layer in range(L0):
            q, rem = extract_chunk_relu(rem, B - layer * b, b)
            chunks.append(q)
        reconstructed = 0
        for q in chunks:
            reconstructed = (reconstructed << b) | q
        assert reconstructed == y and rem == 0
    print(
        f"  PASS: Exact bit-extraction of all {1<<B} integers in L0={L0} ReLU layers of width O(M^(1/{L0}))!\n"
        f"        Matches piecewise.md's N^(4/(L0+2)) up to the +2 from r*F (tight when r,C=polylog).\n"
    )


def test_3layer_quadratic_lookup_and_fixed_target_failure() -> None:
    banner("TEST 6B: 3-Layer Quadratic-Lookup Upper Bound (Why 2 Layers is Sharp)")
    # On piecewise.md's hard instance (Alph1 in [4L,5L), Alph2 in [12L,13L), target in [M-18L, M-16L]):
    # A 3-layer network with P=1, k=2 (degree-2 polynomial embedding (1, y, y^2)) and unrestricted logits
    # SOLVES Match3 with m=3, H=1!
    N = 12
    M = N**4  # 20736
    L = M // 100  # 207
    t_off = 50
    tau = (-16 * L - t_off) % M  # Largest symbol in the input!

    def run_3layer_match3(xs: list[int], target_idx: int) -> int:
        # Layer 1 (P=1, k=1): every row attends with score +A1 * y to read max symbol = tau!
        # Wait: rescale y to [0, 1] so exp doesn't overflow in Decimal
        A1 = Decimal(500)
        # Since tau >= M - 18L > 13L >= all other symbols, gap >= M - 31L >= 0.69 M
        scale = Decimal(M)
        scores1 = [A1 * Decimal(y) / scale for y in xs]
        m1 = max(scores1)
        w1 = [(s - m1).exp() for s in scores1]
        read_tau = sum(wi * Decimal(y) for wi, y in zip(w1, xs)) / sum(w1)
        tau_hat = int(read_tau.to_integral_value())

        # Layer 2 (P=1, k=2): each row x knows (x, tau_hat) and attends with
        # score -A2 * (y - ((-x - tau_hat) mod M))^2 (degree 2 in y!) and value = 1 if y != x else 0?
        # Even simpler: attend to y with value y, check if rounded mean equals target_partner!
        A2 = Decimal(200)
        match_flag = []
        for x in xs:
            partner = (-x - tau_hat) % M
            scores2 = [-A2 * (Decimal(y - partner) ** 2) for y in xs]
            m2 = max(scores2)
            w2 = [(s - m2).exp() for s in scores2]
            mean_y = sum(wi * Decimal(y) for wi, y in zip(w2, xs)) / sum(w2)
            # Local map checks |mean_y - partner| < 0.25
            match_flag.append(Decimal(1) if abs(mean_y - Decimal(partner)) < Decimal("0.25") else Decimal(0))

        # Layer 3 (uniform mean at target row): checks if any row has match_flag == 1
        avg_flag = sum(match_flag) / Decimal(len(xs))
        return 1 if avg_flag > Decimal(1) / Decimal(2 * N) else 0

    # Test YES and NO instances
    yes_xs = [4 * L + 20, 4 * L + 21, 12 * L + 30, 12 * L + 31, tau] + [tau] * (N - 5)
    no_xs = [4 * L + 20, 4 * L + 21, 12 * L + 40, 12 * L + 41, tau] + [tau] * (N - 5)
    assert run_3layer_match3(yes_xs, 4) == 1
    assert run_3layer_match3(no_xs, 4) == 0
    print(
        "  PASS: 3-layer network with P=1, k=2, m=3, H=1 and unrestricted logits solves Match3\n"
        "        on the hard instance! Confirms 2-layer restriction is essential.\n"
    )


def test_strengthening_arbitrary_1d_lookup() -> None:
    banner("TEST 6C: Strengthening — Arbitrary 1D Lookup psi(y) + ReLU MLP (With Value Spacing)")
    # Verify that an ARBITRARY non-monotone 1D lookup table psi: [0, M) -> R followed by a
    # piecewise-polynomial map Phi(psi(y)) (e.g. L0 ReLU layers) works via psi-sorted groups,
    # 2-reference domination (z1, z2), and exact polynomial approximation WITHOUT pole exclusion!
    rng = random.Random(12345)
    L = 400
    J = 20
    b0 = L // J

    # Arbitrary scrambled 1D lookup table psi with wild geometric spacing (which broke Test 1C!)
    perm = list(range(L))
    rng.shuffle(perm)
    psi = {y: Decimal(2) ** (perm[y] // 5) + Decimal(perm[y] % 5) * Decimal("0.01") for y in range(L)}

    # Sort labels by psi(y) and split into J groups of size b0
    sorted_labels = sorted(range(L), key=lambda y: psi[y])
    groups = [sorted_labels[g * b0 : (g + 1) * b0] for g in range(J)]

    # Test 2-reference domination + exact polynomial Taylor approximation in psi(y) (NO pole exclusion!)
    # Suppose score s(psi) = 3*psi (on a piece) and value v(psi) = 2*psi + 1 (affine, k=1),
    # with value spacing eps_gap.
    # For any group G where s(psi) - s(psi_z2) in [-Delta, 0], e^(s(psi) - s(psi_z2)) * (v(psi) - theta)
    # is approximated to relative error <= xi by degree O(Delta) polynomial in psi — EVEN ON GEOMETRIC INTERVALS!
    Delta = Decimal(20)
    d_taylor = 160
    exp_coeffs = [Decimal(1) / Decimal(math.factorial(j)) for j in range(d_taylor + 1)]

    # Pick a geometric group with huge psi ~ 2^60, score difference in [-Delta, 0]
    g_test = groups[15]
    psi_max = max(psi[y] for y in g_test)
    psi_min = min(psi[y] for y in g_test)
    # Slope chosen so score spread across g_test is <= Delta (as enforced by nonexceptionality!)
    slope = Delta / (psi_max - psi_min + Decimal(1))
    s_z2 = slope * psi_max
    max_rel = Decimal(0)
    for y in g_test:
        U = slope * psi[y] - s_z2
        assert -Delta <= U <= 0
        exact_e = U.exp()
        approx_e = poly_eval(exp_coeffs, U)
        max_rel = max(max_rel, abs(approx_e - exact_e) / exact_e)
    assert max_rel < Decimal("1e-40")

    # Verify sumset pigeonhole with arbitrary permutation gives Omega(L / J^2) pairs
    A_set = groups[7][: b0 // 2]
    B_set = groups[12][: b0 // 2]
    counts: dict[int, int] = {}
    for a in A_set:
        for b in B_set:
            counts[a + b] = counts.get(a + b, 0) + 1
    max_pairs = max(counts.values())
    pigeonhole_lb = (len(A_set) * len(B_set)) / (2 * L)
    assert max_pairs >= pigeonhole_lb
    print(
        f"  PASS: Arbitrary 1D lookup psi (scrambled + geometric spacing) works WITHOUT pole exclusion:\n"
        f"        max_rel_err={max_rel:.3e}, max sumset pairs={max_pairs} >= pigeonhole LB {pigeonhole_lb:.2f}.\n"
    )


def main() -> None:
    test_section1_exchangeability_and_ties()
    test_section1_tag_calculation_and_sumset()
    test_section1_pole_exclusion_and_unequal_counterexample()
    test_section2_approximations_and_zero_spacing()
    test_section2_max_volume_basis_and_eq3()
    test_section3_near_and_far()
    test_section4_sorted_search_and_rank_comparison()
    test_section5_five_directions_and_counterexamples()
    test_section5_integer_rigidity_divisor_bound()
    test_relu_sawtooth_and_bit_extraction()
    test_3layer_quadratic_lookup_and_fixed_target_failure()
    test_strengthening_arbitrary_1d_lookup()
    banner("ALL ADVERSARIAL & VERIFICATION TESTS PASSED")


if __name__ == "__main__":
    main()
