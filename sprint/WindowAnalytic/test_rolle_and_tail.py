#!/usr/bin/env python3
"""
High-precision verification and adversarial testing of Sections 3 & 4 of sprint/window.md:
- Generalized Rolle step for prod_{j: lambda_j < H, j != i} (d_t - (H - lambda_j))
- Sharpened Q-scaled Rolle operator prod (Q^{-1} d_t - (j_H - j_j)) (immune to huge/tiny Q)
- Counterexample 3: Rolle cannot kill terms with 0 < H - lambda_i << h ell
- Counterexample 4: Skipping Rolle before shifting by lambda_ref blows up exp(b * gamma)
- Section 4 terminal scaled tail approximation with huge exact prefix and +- e^{-L}/2 shifts
"""

import math
import mpmath as mp

mp.mp.dps = 120


def poly_mul_linear(coeffs, a, b):
    """Multiply polynomial (coeffs[k] = coeff of t^k) by (a * d/dt + b)."""
    # Actually applies operator (a * d/dt + b) to polynomial coeffs
    n = len(coeffs)
    out = [mp.mpf(0)] * n
    for k in range(n):
        out[k] += b * coeffs[k]
        if k + 1 < n:
            out[k] += a * (k + 1) * coeffs[k + 1]
    return out


def lagrange_coeffs(nodes, vals):
    """Exact polynomial coefficients of Lagrange interpolant through (nodes, vals)."""
    u = len(nodes)
    # Represent polynomial in monomial basis [c_0, c_1, ..., c_{u-1}]
    total = [mp.mpf(0)] * u
    for k in range(u):
        # Build prod_{r != k} (t - nodes[r]) / (nodes[k] - nodes[r])
        poly = [mp.mpf(1)]
        denom = mp.mpf(1)
        for r in range(u):
            if r == k:
                continue
            denom *= (nodes[k] - nodes[r])
            # multiply poly by (t - nodes[r])
            new_poly = [mp.mpf(0)] * (len(poly) + 1)
            for idx, c in enumerate(poly):
                new_poly[idx] -= c * nodes[r]
                new_poly[idx + 1] += c
            poly = new_poly
        scale = vals[k] / denom
        for idx in range(u):
            total[idx] += scale * poly[idx]
    return total


def eval_poly(coeffs, t):
    acc = mp.mpf(0)
    for c in reversed(coeffs):
        acc = acc * t + c
    return acc


def test_rolle_step_and_sharpened_operator():
    print("=== 1. Section 3 Rolle step & Q-normalized sharpening ===")
    # Setup: h = 6 (5 positive exponents), Q = 0.25, H = Q * 100 = 25.
    # Keys in suffix: j_pos = [0, 80, 85, 90, 95] (lambda_j < H = 25),
    # j_H = 100 (H = 25), j_neg = [105, 110, 120] (lambda_j >= H).
    # Notice i = 0 has H - lambda_0 = 25 (large > B), while others have H - lambda_j <= 5.
    Q = mp.mpf("0.25")
    j_pos = [0, 80, 85, 90, 95]
    j_H = 100
    j_neg = [100, 105, 110, 120]
    j_all = j_pos + j_neg
    H = Q * j_H
    exps = [H - Q * j for j in j_all]  # positive for j_pos, <= 0 for j_neg

    # Integer coefficients d_all with d_0 = 1 (nonzero at i=0!)
    d_all = [1, -3, 2, -5, 4, 7, -6, 3, -2]

    def S(t):
        return sum(d * mp.exp(e * t) for d, e in zip(d_all, exps))

    # Interpolate S at u = 10 separated nodes in [1, 2]
    u = 10
    nodes = [mp.mpf(1) + mp.mpf(k) / mp.mpf(u - 1) for k in range(u)]
    vals = [S(t) for t in nodes]
    E_coeffs = lagrange_coeffs(nodes, vals)

    # Apply D_op = prod_{j in j_pos[1:]} (d_t - (H - Q*j))
    r_list = [H - Q * j for j in j_pos[1:]]  # 4 factors
    DE_coeffs = list(E_coeffs)
    for r in r_list:
        DE_coeffs = poly_mul_linear(DE_coeffs, mp.mpf(1), -r)

    # Analytical action of D_op on S(t): annihilates j_pos[1:], multiplies each surviving exp(e*t) by prod(e - r)
    def DS(t):
        total = mp.mpf(0)
        for d, e in zip(d_all, exps):
            factor = mp.mpf(1)
            for r in r_list:
                factor *= (e - r)
            total += d * factor * mp.exp(e * t)
        return total

    # Check that D_op(S - E) has at least u - len(r_list) = 6 zeros in (1, 2) via sign changes!
    grid = [mp.mpf(1) + mp.mpf(k) / mp.mpf(400) for k in range(401)]
    diff_vals = [DS(t) - eval_poly(DE_coeffs, t) for t in grid]
    sign_changes = sum(
        1 for k in range(len(grid) - 1) if diff_vals[k] * diff_vals[k + 1] <= 0
    )
    print(f"  Number of sign changes of D_op(S - E) in [1,2]: {sign_changes} (guaranteed >= {u - len(r_list)})")
    assert sign_changes >= u - len(r_list)

    # Verify i=0 term dominates nonpositive terms in DS(t) for all t in [1, 2]
    t_star = mp.mpf("1.5")
    e0 = exps[0]
    term0 = abs(d_all[0] * mp.fprod([e0 - r for r in r_list]) * mp.exp(e0 * t_star))
    nonpos_sum = sum(
        abs(d * mp.fprod([e - r for r in r_list]) * mp.exp(e * t_star))
        for d, e in zip(d_all[len(j_pos):], exps[len(j_pos):])
    )
    print(f"  At t* = 1.5: |i=0 term| = {mp.nstr(term0, 6)} >> |nonpos sum| = {mp.nstr(nonpos_sum, 6)}")
    assert term0 > nonpos_sum * mp.mpf("1e10")

    # Test sharpened Q-normalized operator for HUGE Q = 10^30 and TINY Q = 10^-6:
    # Operator: prod_{j in j_pos[1:]} (Q^{-1} d_t - (j_H - j))
    # On term k: multiplies d_k exp((H - lambda_k) t) by prod_{j != i} (j - j_k) — COMPLETELY INDEPENDENT OF Q!
    for Q_test in [mp.mpf("1e-6"), mp.mpf("1"), mp.mpf("1e30")]:
        # Factor on i=0 term: prod_{j in j_pos[1:]} (j - j_0)
        fac_i = mp.fprod([mp.mpf(j - j_pos[0]) for j in j_pos[1:]])
        # Max factor on nonpos terms: prod_{j in j_pos[1:]} |j - j_k|
        fac_neg_max = max(abs(mp.fprod([mp.mpf(j - jk) for j in j_pos[1:]])) for jk in j_neg)
        assert abs(fac_i) >= 1  # Always >= 1 because distinct integers!
        # Compare unscaled operator factor Q^(h-2) * fac_i vs Q-scaled fac_i:
        unscaled_fac_i = abs(fac_i) * (Q_test ** len(r_list))
        unscaled_fac_neg = fac_neg_max * (Q_test ** len(r_list))
        print(
            f"  Q={mp.nstr(Q_test, 3)}: unscaled (|fac_i|={mp.nstr(unscaled_fac_i, 4)}, |fac_neg|={mp.nstr(unscaled_fac_neg, 4)}) "
            f"vs Q-scaled (|fac_i|={mp.nstr(abs(fac_i), 4)}, |fac_neg|={mp.nstr(fac_neg_max, 4)} — Q-independent!)"
        )


def test_counterexample_rolle_needs_B():
    print("\n=== 2. Counterexample 3: Rolle fails for small positive exponents (0 < H - lambda_i << h ell) ===")
    # Take S(t) = (exp(Q t) - 1)^m = sum_{k=0}^m (-1)^{m-k} binom(m, k) exp(k Q t)
    # Here H = m Q (wait: the highest exponent is m Q, so lambda_i = (m - k) Q, H - lambda_i = k Q <= m Q).
    # Choose m = 8, Q = 1e-4, so all positive exponents H - lambda_i = k Q <= 8e-4 << 1.
    # Every integer coefficient has |d_k| >= 1 (in fact |d_m| = 1 at the largest positive exponent k = m!).
    # Yet |S(t)| = |exp(Q t) - 1|^m <= (2.001e-4)^8 ~ 2.57e-30 on ALL of [1, 2]!
    m = 8
    Q = mp.mpf("1e-4")
    max_S = max(abs((mp.exp(Q * t) - 1) ** m) for t in [mp.mpf(1) + mp.mpf(k) / 10 for k in range(11)])
    # Check what D_op = prod_{k=1}^{m-1} (d_t - k Q) gives on the k=m term:
    # factor = prod_{k=1}^{m-1} ((m - k) Q) = (m-1)! Q^{m-1} = 5040 * 1e-28 ~ 5.04e-25!
    # Meanwhile the k=0 (nonpositive!) term gets factor = prod_{k=1}^{m-1} (-k Q) = (-1)^{m-1} (m-1)! Q^{m-1} = same size!
    fac_top = mp.factorial(m - 1) * (Q ** (m - 1)) * mp.exp(m * Q * mp.mpf("1.5"))
    fac_zero = mp.factorial(m - 1) * (Q ** (m - 1))
    print(f"  S(t) = (e^(Qt) - 1)^{m}, Q={Q}: |d_top| = 1, max|S(t)| on [1,2] = {mp.nstr(max_S, 5)}")
    print(f"  After D_op: |top term| = {mp.nstr(fac_top, 5)} vs |nonpos term| = {mp.nstr(fac_zero, 5)} (ratio = {mp.nstr(fac_top / fac_zero, 6)} ~ 1!)")
    assert max_S < mp.mpf("1e-29")
    assert fac_top / fac_zero < mp.mpf("1.002")  # No contradiction possible when H - lambda_i is small!


def test_counterexample_skip_rolle_before_shift():
    print("\n=== 3. Counterexample 4: Skipping Rolle before shifting explodes exp(b * gamma) ===")
    # Suppose H - lambda_first = 1000 * K (a very early frequency in the suffix),
    # while b' = H + 2K, A0 = h ell^3, gamma = A0 / (100 K).
    # With Rolle: lambda_ref >= H - B => b = b' - lambda_ref <= 3K => b * gamma <= 0.03 A0 << c u gamma.
    # Without Rolle: lambda_ref = lambda_first => b = b' - lambda_first = 1002 K => b * gamma = 10.02 A0!
    # Even worse, if H - lambda_first = N^{2a} (polynomial!), b * gamma = N^{2a} A0 / (100 K) >> u * gamma!
    K = mp.mpf(1000)
    h = mp.mpf(100)
    ell = mp.mpf(10)
    A0 = h * ell ** 3
    u = K * ell ** 2
    gamma = A0 / (100 * K)
    c = mp.mpf(16) / mp.mpf(89)
    # With Rolle:
    b_good = 3 * K
    exp_good = b_good * gamma - c * u * gamma
    # Without Rolle (e.g. H - lambda_first = 1000 * K):
    b_bad = 1002 * K
    exp_bad = b_bad * gamma - c * u * gamma
    print(f"  With Rolle (b=3K):       b*gamma - c*u*gamma = {mp.nstr(exp_good, 6)} (strongly negative -> decays!)")
    print(f"  Without Rolle (b=1002K): b*gamma - c*u*gamma = +{mp.nstr(exp_bad, 6)} (POSITIVE -> explodes!)")
    assert exp_good < 0 and exp_bad > 0


def test_terminal_scaled_tail_and_shifts():
    print("\n=== 4. Section 4 terminal scaled tail with huge exact prefix & +- e^{-L}/2 shifts ===")
    # Construct a read with an ENORMOUS exact prefix Pi(t) ~ e^{2000} (from lambda_prefix = 0, H = 1000),
    # h - 1 = 4 positive-exponent suffix terms, and nonpositive-exponent tail R(t).
    L = mp.mpf("40")
    tol = mp.exp(-L)
    H = mp.mpf("1000")

    # Prefix terms (lambda < H, exact & public):
    prefix = [(mp.mpf("3"), mp.mpf("0")), (mp.mpf("-5"), mp.mpf("100"))]
    # Positive-exponent suffix terms (exact additive statistics):
    pos_suffix = [(mp.mpf("2"), mp.mpf("950")), (mp.mpf("-1"), mp.mpf("990"))]
    # Nonpositive-exponent suffix terms (lambda >= H, so nu = lambda - H >= 0):
    # Include both near-anchor terms (nu <= cutoff) and far terms (nu > cutoff)
    cutoff = mp.mpf("60")  # > L + ln(2N)
    neg_suffix = [
        (mp.mpf("7"), H + mp.mpf("0")),
        (mp.mpf("-4"), H + mp.mpf("1.5")),
        (mp.mpf("9"), H + mp.mpf("12.0")),
        (mp.mpf("-3"), H + mp.mpf("45.0")),
        (mp.mpf("1000"), H + mp.mpf("70.0")),   # dropped (nu > cutoff)
        (mp.mpf("-999"), H + mp.mpf("500.0")),  # dropped (nu > cutoff)
    ]

    # Degree d' of Taylor approximation for e^{-nu t} on [1, 2], nu <= cutoff = 60:
    # Need (2 * 60)^{d'+1} / (d'+1)! * 100 < e^{-40}/16
    # Try d' = 400: (120)^401 / 401! ~ (120 * e / 401)^401 ~ (0.813)^401 ~ 10^-36 << e^{-40} ~ 4.2e-18!
    d_prime = 400
    # Compute Taylor moments M_m = sum_{0 <= nu <= cutoff} c_i (-nu)^m / m!
    moments = []
    for m in range(d_prime + 1):
        Mm = mp.mpf(0)
        fact_m = mp.factorial(m)
        for c_i, lam_i in neg_suffix:
            nu = lam_i - H
            if nu <= cutoff:
                Mm += c_i * ((-nu) ** m) / fact_m
        moments.append(Mm)

    def S_true(t):
        val = mp.mpf(0)
        for c_i, lam_i in prefix + pos_suffix + neg_suffix:
            val += c_i * mp.exp((H - lam_i) * t)
        return val

    def S_approx(t):
        # Exact prefix + exact positive suffix + Taylor approx of nonpositive suffix
        val = mp.mpf(0)
        for c_i, lam_i in prefix + pos_suffix:
            val += c_i * mp.exp((H - lam_i) * t)
        # Horner evaluation of Taylor polynomial
        taylor = mp.mpf(0)
        for Mm in reversed(moments):
            taylor = taylor * t + Mm
        return val + taylor

    # Compute directly at 950 digits so 1e869 + 1e-28 has zero cancellation loss!
    with mp.workdps(950):
        # Recompute moments at high precision
        hi_moments = []
        for m in range(d_prime + 1):
            Mm = mp.mpf(0)
            fact_m = mp.factorial(m)
            for c_i, lam_i in neg_suffix:
                nu = lam_i - H
                if nu <= cutoff:
                    Mm += c_i * ((-nu) ** m) / fact_m
            hi_moments.append(Mm)

        max_abs_err = mp.mpf(0)
        max_tail_err = mp.mpf(0)
        for k in range(21):
            t = mp.mpf(1) + mp.mpf(k) / mp.mpf(20)
            s_tr = sum(c_i * mp.exp((H - lam_i) * t) for c_i, lam_i in prefix + pos_suffix + neg_suffix)
            r_tr = sum(c_i * mp.exp((H - lam_i) * t) for c_i, lam_i in neg_suffix)
            taylor = mp.mpf(0)
            for Mm in reversed(hi_moments):
                taylor = taylor * t + Mm
            s_ap = sum(c_i * mp.exp((H - lam_i) * t) for c_i, lam_i in prefix + pos_suffix) + taylor
            err = abs(s_tr - s_ap)
            t_err = abs(r_tr - taylor)
            assert abs(err - t_err) < mp.mpf("1e-50")
            max_abs_err = max(max_abs_err, err)
            max_tail_err = max(max_tail_err, t_err)

    print(f"  Prefix magnitude at t=2: |Pi(2)| ~ {mp.nstr(abs(3 * mp.exp(2000)), 5)} (enormous!)")
    print(f"  At 950-digit precision, max |S_true - S_approx| = {mp.nstr(max_abs_err, 5)} == tail err {mp.nstr(max_tail_err, 5)} < e^(-L)/8 = {mp.nstr(tol / 8, 5)}")
    assert max_abs_err > 0 and max_abs_err < tol / 8

    # Verify shifted classification soundness at boundary & interior values (including exact tie at +- e^{-L}/2)
    for delta_mult in ["-1.0", "-0.500001", "-0.5", "-0.3", "0.0", "0.3", "0.5", "0.500001", "1.0"]:
        # Suppose S_approx(t) = delta_mult * e^{-L}, and true error is anywhere in [-e^{-L}/8, +e^{-L}/8]
        s_app = mp.mpf(delta_mult) * tol
        for err_sign in [-1, 1]:
            s_tr = s_app + err_sign * (tol / 8)
            # Rule: if s_app > tol/2 -> "+", if s_app < -tol/2 -> "-", else ambiguous (and ties at +-tol/2 can go either way!)
            if s_app >= tol / 2:
                assert s_tr > 0  # Even at exact tie s_app == +tol/2, s_tr >= 3/8 tol > 0!
            if s_app <= -tol / 2:
                assert s_tr < 0  # Even at exact tie s_app == -tol/2, s_tr <= -3/8 tol < 0!
            if abs(s_app) <= tol / 2:
                assert abs(s_tr) <= mp.mpf("0.625") * tol < tol  # Guaranteed near node!

    print("  Shifted classification (+- e^{-L}/2) verified exact even under arbitrary tie-breaking at boundary.")


if __name__ == "__main__":
    test_rolle_step_and_sharpened_operator()
    test_counterexample_rolle_needs_B()
    test_counterexample_skip_rolle_before_shift()
    test_terminal_scaled_tail_and_shifts()
    print("\nALL ROLLE & TAIL TESTS PASSED.")
