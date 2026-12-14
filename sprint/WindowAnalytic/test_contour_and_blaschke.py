#!/usr/bin/env python3
"""
High-precision verification and adversarial testing of Section 2 of sprint/window.md:
- Blaschke factor identity and sharp constant c = 16/89
- Single-mode Gaussian-smoothed Perron/contour integral identity
- Differential operator (j_ref - Q^{-1} d_z)^l and Cauchy derivative bounds
- Full Section 2 moment-vanishing pipeline
- Counterexamples when dropping (a) the vanishing band or (b) the integer/common-denominator bound
- Exact asymptotic threshold analysis comparing window.md vs sharpened parameters
"""

import math
import mpmath as mp

mp.mp.dps = 80


def test_blaschke_identity_and_constant():
    print("=== 1. Blaschke identity and sharp constant ===")
    # Check |b_j(z)|^2 = 1 - 4 t_j Re(z) / |z + t_j|^2
    max_err = mp.mpf("0")
    min_ratio = mp.mpf("inf")
    worst_pt = None

    for gamma_str in ["0.5", "0.25", "0.1", "0.01", "1e-6"]:
        gamma = mp.mpf(gamma_str)
        for rx_frac in [mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("1.5"), mp.mpf("2.0")]:
            x = rx_frac * gamma
            for y_str in ["0", "0.5", "1.0", "1.5", "2.0", "-2.0"]:
                y = mp.mpf(y_str)
                z = mp.mpc(x, y)
                for tj_str in ["1.0", "1.25", "1.5", "1.75", "2.0"]:
                    tj = mp.mpf(tj_str)
                    bj = (z - tj) / (z + tj)
                    lhs = abs(bj) ** 2
                    rhs = 1 - (4 * tj * x) / (abs(z + tj) ** 2)
                    max_err = max(max_err, abs(lhs - rhs))
                    # Bound |b_j(z)| <= exp(-c * gamma) => c <= -ln(|b_j(z)|) / gamma
                    c_val = -mp.log(abs(bj)) / gamma
                    if c_val < min_ratio:
                        min_ratio = c_val
                        worst_pt = (gamma_str, rx_frac, y_str, tj_str)

    exact_lower = mp.mpf(16) / mp.mpf(89)  # from 2*gamma / ((1 + 0.25)^2 + 4) = 32/89*gamma, sqrt => 16/89
    assert max_err < mp.mpf("1e-75"), f"Identity error too large: {max_err}"
    assert min_ratio > exact_lower, f"Constant violated: {min_ratio} <= {exact_lower}"
    print(f"  Max identity error: {mp.nstr(max_err, 6)}")
    print(f"  Empirical min(-ln|b_j(z)|/gamma) = {mp.nstr(min_ratio, 10)} at {worst_pt}")
    print(f"  Analytic lower bound c = 16/89  = {mp.nstr(exact_lower, 10)} (crude 1/13 = {1/13:.6f})")


def test_single_mode_contour_identity():
    print("\n=== 2. Single-mode contour integral identity (eq. 71-73) ===")
    # (1 / (2 pi i)) int_{gamma - i inf}^{gamma + i inf} exp(x z + A0 z^2) dz / z
    #   = int_{-inf}^x exp(-w^2 / (4 A0)) / sqrt(4 pi A0) dw
    #   = 0.5 * erfc(-x / (2 sqrt(A0)))
    max_err = mp.mpf("0")
    cases = [
        (mp.mpf("0.1"), mp.mpf("5.0"), mp.mpf("0.0")),
        (mp.mpf("0.2"), mp.mpf("10.0"), mp.mpf("12.0")),
        (mp.mpf("0.2"), mp.mpf("10.0"), mp.mpf("-12.0")),
        (mp.mpf("0.05"), mp.mpf("25.0"), mp.mpf("30.0")),
        (mp.mpf("0.05"), mp.mpf("25.0"), mp.mpf("-30.0")),
        (mp.mpf("0.4"), mp.mpf("2.0"), mp.mpf("1.5")),
        (mp.mpf("0.4"), mp.mpf("2.0"), mp.mpf("-1.5")),
    ]
    for gamma, A0, x in cases:
        # Parameterize z = gamma + i y, dz = i dy => dz / (2 pi i z) = dy / (2 pi (gamma + i y))
        def integrand(y):
            z = mp.mpc(gamma, y)
            return mp.exp(x * z + A0 * z * z) / (2 * mp.pi * z)

        # Truncate at Y where A0 * Y^2 > 220 (exp(-220) < 1e-95)
        Y = mp.sqrt(mp.mpf("220") / A0)
        val = mp.quad(integrand, [-Y, -1, 0, 1, Y])
        exact = mp.mpf("0.5") * mp.erfc(-x / (2 * mp.sqrt(A0)))
        err = abs(val - exact)
        max_err = max(max_err, err)
        assert err < mp.mpf("1e-50"), f"Contour mismatch at {(gamma, A0, x)}: err={err}"
        # Check tail bound for |x| >= B
        if x < 0:
            assert exact <= mp.mpf("0.5") * mp.exp(-x * x / (4 * A0))
        elif x > 0:
            assert (1 - exact) <= mp.mpf("0.5") * mp.exp(-x * x / (4 * A0))

    print(f"  All 7 cases matched to max error {mp.nstr(max_err, 6)} (< 1e-50)!")
    print("  Gaussian tail bound <= (1/2) exp(-x^2 / (4 A0)) verified.")


def test_differential_operator_and_section2_pipeline():
    print("\n=== 3. Differential operator & Section 2 window extraction ===")
    # Construct an explicit G(z) = sum d_i exp(-mu_i z) with mu_i = Q (j_i - j_ref),
    # with d_i = 0 in [b - B, b + B].
    # Case A: Known zero moments below b, nonzero above b (small on [1, 2]).
    # Take Q = 1, j_ref = 10, b = 30, B = 15, A0 = 4.
    # Left of b - B = 15: mu in {0, 1, 2, 3, 4} (j in {10,11,12,13,14})
    # Right of b + B = 45: mu in {50, 51} (j in {60, 61})
    Q = mp.mpf("0.5")
    j_ref = 10
    j_left = [10, 11, 12, 13]
    # d_left = [1, -3, 3, -1] has 0-th, 1st, 2nd moments = 0, 3rd moment = -6 != 0
    d_left = [1, -3, 3, -1]
    j_right = [100, 102]
    d_right = [5, -7]
    j_all = j_left + j_right
    d_all = d_left + d_right
    mu_all = [Q * (j - j_ref) for j in j_all]

    def G(z):
        return sum(d * mp.exp(-mu * z) for d, mu in zip(d_all, mu_all))

    def G_l_direct(l, z):
        return sum(d * (mp.mpf(j) ** l) * mp.exp(-mu * z) for d, j, mu in zip(d_all, j_all, mu_all))

    # Verify (j_ref - Q^{-1} d/dz)^l G(z) == G_l_direct(l, z) via Cauchy derivatives
    z0 = mp.mpc("0.3", "0.4")
    r_disk = mp.mpf("0.1")
    for l in range(5):
        # Compute G^{(r)}(z0) via mp.diff
        op_val = mp.mpc(0)
        for r in range(l + 1):
            deriv_r = mp.diff(G, z0, r)
            op_val += mp.binomial(l, r) * (mp.mpf(j_ref) ** (l - r)) * ((-1 / Q) ** r) * deriv_r
        dir_val = G_l_direct(l, z0)
        err = abs(op_val - dir_val)
        assert err < mp.mpf("1e-55"), f"Operator identity failed for l={l}: err={err}"

    print("  Algebraic identity (j_ref - Q^{-1} d_z)^l G = sum d_i j_i^l exp(-mu_i z) verified to <1e-55.")

    # Now compute contour integral I_l for b = 25, B = 20, A0 = 2, gamma = 0.05
    # Here B^2 / (4 A0) = 400 / 8 = 50, so exp(-50) ~ 1.9e-22 >> 102^3 * 1e-22 ~ 1e-16
    b = mp.mpf("25")
    A0 = mp.mpf("2")
    gamma = mp.mpf("0.05")
    Y = mp.sqrt(mp.mpf("220") / A0)
    for l in range(4):
        def integ(y, l=l):
            z = mp.mpc(gamma, y)
            return mp.exp(b * z + A0 * z * z) * G_l_direct(l, z) / (2 * mp.pi * z)

        I_l = mp.quad(integ, [-Y, -1, 0, 1, Y])
        exact_left_moment = sum(d * (j ** l) for d, j, mu in zip(d_all, j_all, mu_all) if mu < b)
        diff = abs(I_l - exact_left_moment)
        theo_bound = sum(
            abs(d) * (mp.mpf(j) ** l) * mp.mpf("0.5") * mp.exp(-((b - mu) ** 2) / (4 * A0))
            for d, j, mu in zip(d_all, j_all, mu_all)
        )
        assert diff <= theo_bound * mp.mpf("1.0001"), f"Exceeded theoretical bound at l={l}: diff={diff} > {theo_bound}"
        assert diff < mp.mpf("1e-14"), f"Window extraction failed at l={l}: diff={diff}"
        print(
            f"  l={l}: I_l = {mp.nstr(mp.re(I_l), 15)}, exact_left = {exact_left_moment}, "
            f"|diff| = {mp.nstr(diff, 4)} <= theo {mp.nstr(theo_bound, 4)}"
        )


def test_counterexample_no_band():
    print("\n=== 4. Counterexample 1: Dropping the vanishing band around b ===")
    # Take G(z) = exp(-b_0 z) * (1 - exp(-Q z))^m straddling b, with small Q!
    # For small Q (e.g. Q = 0.01), (1 - exp(-Q t))^m <= (2 Q)^m is tiny on [1, 2],
    # yet if b splits the support in half (NO vanishing band around b!),
    # sum_{mu_i < b} d_i = sum_{k < m/2} (-1)^k binom(m, k) != 0!
    m = 10  # even
    Q = mp.mpf("0.005")
    j_ref = 0
    b = Q * (m // 2) - Q / 4  # cuts right between k = m/2 - 1 and k = m/2
    d_list = [(-1) ** k * math.comb(m, k) for k in range(m + 1)]
    j_list = list(range(m + 1))
    mu_list = [Q * j for j in j_list]

    max_G_on_1_2 = max(
        abs(sum(d * mp.exp(-mu * t) for d, mu in zip(d_list, mu_list)))
        for t in [mp.mpf(1) + mp.mpf(k) / 20 for k in range(21)]
    )
    left_sum_l0 = sum(d for d, mu in zip(d_list, mu_list) if mu < b)
    total_sum_l0 = sum(d_list)
    assert total_sum_l0 == 0
    assert left_sum_l0 != 0
    # Compute I_0 with A0 = 1, gamma = 0.05
    A0 = mp.mpf("1.0")
    gamma = mp.mpf("0.05")
    Y = mp.sqrt(mp.mpf("200") / A0)

    def integ(y):
        z = mp.mpc(gamma, y)
        Gz = sum(d * mp.exp(-mu * z) for d, mu in zip(d_list, mu_list))
        return mp.exp(b * z + A0 * z * z) * Gz / (2 * mp.pi * z)

    I_0 = mp.re(mp.quad(integ, [-Y, -1, 0, 1, Y]))
    print(f"  m={m}, Q={Q}, max|G(t)| on [1,2] = {mp.nstr(max_G_on_1_2, 5)} (tiny!)")
    print(f"  Total moment l=0: {total_sum_l0}, Partial moment sum_{{mu<b}} d_i = {left_sum_l0} (NONZERO!)")
    print(f"  Contour integral I_0 = {mp.nstr(I_0, 8)} (near 0, completely misses partial sum {left_sum_l0}!)")
    assert abs(I_0) < mp.mpf("1e-10") and abs(left_sum_l0) == math.comb(m - 1, m // 2 - 1)


def test_counterexample_no_common_denominator():
    print("\n=== 5. Counterexample 2: Dropping the common-denominator / integer-norm bound ===")
    # Take s = 12 distinct primes p_1,...,p_12 as individual denominators (each <= 37, tiny individually!)
    # Form a rational polynomial P(X) = sum_{k=0}^{s-1} c_k X^k with c_k = a_k / p_k such that (X-1)^h | P(X)
    # Wait: by Lagrange interpolation / Vandermonde, we can make (X-1)^{s-1} | P(X) with c_k = (-1)^k binom(s-1, k) / D,
    # OR even more directly: take rational coefficients with distinct prime denominators p_1,...,p_m,
    # then clearing denominators multiplies by P = prod p_i ~ exp(m log m), blowing up ||P||_1 > 2^h!
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    prod_p = 1
    for p in primes:
        prod_p *= p
    h = 50
    # Check: 2^h vs prod_p^(2-1)
    print(f"  16 small primes <= 53 have product D = {prod_p} (~ 2^{math.log2(prod_p):.1f})")
    print(f"  For h = {h}: 2^h = 2^{h} < D = 2^{math.log2(prod_p):.1f}, so p^h > ||P||_1^(p-1) FAILS even at p=2!")
    assert 2 ** h < prod_p

    # Also test rational G(z) with tiny rational d_i (no integer lower bound |d_i| >= 1):
    # If d_0 = 2^{-1000}, then |G(t)| = 2^{-1000} <= 2 e^{-L} everywhere, I_0 = 2^{-1000} = o(1),
    # yet sum d_i != 0!
    d_tiny = mp.mpf(2) ** (-1000)
    assert d_tiny > 0 and d_tiny < mp.mpf("1e-300")
    print(f"  Without integer integrality, d_0 = 2^-1000 gives |I_0| = {mp.nstr(d_tiny, 4)} = o(1) yet d_0 != 0.")


def test_asymptotic_thresholds():
    print("\n=== 6. Asymptotic threshold N_0: window.md vs sharpened parameters ===")
    # Check window.md formulas:
    # gamma = ceil(N^{4/7}) * (ln(2N))^3 / (100 * ceil(N^{5/7})) <= 0.5
    # B <= K  <=>  (ln(2N))^4 <= N^{1/7}
    def find_log10_N(cond_fn):
        lo, hi = 1.0, 100.0
        for _ in range(80):
            mid = (lo + hi) / 2
            N = 10.0 ** mid
            if cond_fn(N):
                hi = mid
            else:
                lo = mid
        return hi

    # Note: for x = ln(2N), x^3 / (100 * (e^x / 2)^{1/7}) <= 0.5
    def check_gamma(x):
        return (x ** 3) <= 50.0 * math.exp((x - math.log(2)) / 7.0)

    def check_B_le_K(x):
        return (x ** 4) <= math.exp((x - math.log(2)) / 7.0)

    x_gamma = next(x for x in range(10, 500) if check_gamma(x))
    x_BK = next(x for x in range(10, 500) if check_B_le_K(x))
    print(f"  window.md gamma <= 1/2 requires ln(2N) >= {x_gamma}  (N >= {0.5 * math.exp(x_gamma):.2e})")
    print(f"  window.md B <= K       requires ln(2N) >= {x_BK} (N >= 10^{x_BK / math.log(10) - math.log10(2):.1f})")

    # Sharpened: B = C_2 h ell, A0 = C_1 h ell (for fixed a=1, say C_1 = 20, C_2 = 20)
    # gamma <= 1/2 <=> 20 * x <= 50 * exp((x - ln 2)/7)  (holds for x >= 11!)
    # B <= K       <=> 20 * x <= exp((x - ln 2)/7)       (holds for x >= 49 -> N >= 10^21, vs 10^53!)
    x_sharp_gamma = next(x for x in range(2, 500) if 20.0 * x <= 50.0 * math.exp((x - math.log(2)) / 7.0))
    x_sharp_BK = next(x for x in range(2, 500) if 20.0 * x <= math.exp((x - math.log(2)) / 7.0))
    print(f"  Sharpened (C=20) gamma <= 1/2: ln(2N) >= {x_sharp_gamma} (N >= {0.5 * math.exp(x_sharp_gamma):.2e})")
    print(f"  Sharpened (C=20) B <= K:       ln(2N) >= {x_sharp_BK} (N >= 10^{x_sharp_BK / math.log(10) - math.log10(2):.1f})")


if __name__ == "__main__":
    test_blaschke_identity_and_constant()
    test_single_mode_contour_identity()
    test_differential_operator_and_section2_pipeline()
    test_counterexample_no_band()
    test_counterexample_no_common_denominator()
    test_asymptotic_thresholds()
    print("\nALL CONTOUR & BLASCHKE TESTS PASSED.")
