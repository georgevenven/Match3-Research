#!/usr/bin/env python3
"""
Reproducible verification suite 2 for sprint/WindowCurve/:
Sinc-Power Window W_m(z), Contour Deformation, Case A/B Moment Recovery,
Monodromy Hankel-Pade Lower Bound, and Uncut H(z) Tunnel Defeat.

All calculations use pure Python 3 stdlib (cmath, math) with trapezoidal quadrature
along vertical Bromwich lines Re(z) = gamma.
"""

import cmath
import math


def sinc_power(z, B, m):
    """W_m(z) = (sinh(B*z/m) / (B*z/m))^m, entire of exponential type B."""
    w = B * z / m
    if abs(w) < 1e-12:
        val = 1.0 + (w * w) / 6.0 + (w ** 4) / 120.0
    else:
        val = cmath.sinh(w) / w
    return val ** m


def bromwich_integral(integrand, gamma, y_max, n_steps):
    """
    Compute (1 / (2*pi*i)) * int_{gamma - i*y_max}^{gamma + i*y_max} integrand(z) dz
    = (1 / (2*pi)) * int_{-y_max}^{y_max} integrand(gamma + i*y) dy
    using composite midpoint rule.
    """
    dy = (2.0 * y_max) / n_steps
    total = 0.0j
    for k in range(n_steps):
        y = -y_max + (k + 0.5) * dy
        total += integrand(gamma + 1j * y)
    return (total * dy) / (2.0 * math.pi)


def test_1_sinc_power_compact_support_and_damping():
    print("[Test 1] Sinc-power kernel W_m(z): exact compact support [-B, B] & linear singularity damping")
    B = 4.0
    m = 10
    gamma = 0.25

    # (a) Check step integral (1/(2pi i)) int e^{x z} W_m(z) dz / z
    # Must equal 1 for x > B and 0 for x < -B (up to quadrature truncation).
    for x, expected in [(6.0, 1.0), (4.5, 1.0), (-4.5, 0.0), (-6.0, 0.0)]:
        val = bromwich_integral(lambda z: cmath.exp(x * z) * sinc_power(z, B, m) / z,
                                gamma, y_max=60.0, n_steps=4000)
        assert abs(val - expected) < 1e-9, f"Step failed at x={x}: got {val}, expected {expected}"

    # (b) Check density integral (1/(2pi i)) int e^{x z} W_m(z) dz (NO 1/z!)
    # Must equal 0 for BOTH x > B and x < -B!
    for x in [6.0, 4.5, -4.5, -6.0]:
        val = bromwich_integral(lambda z: cmath.exp(x * z) * sinc_power(z, B, m),
                                gamma, y_max=60.0, n_steps=4000)
        assert abs(val) < 1e-9, f"Density failed at x={x}: got {val}, expected 0"

    # (c) Compare imaginary-axis damping at z = i*rho between W_m and Gaussian e^{A_0 z^2}
    # For B = 1000, h = 20, rho = 0.15:
    # Sinc-power with m = 25: |W_m(i*rho)| <= (m/(B*rho))^m = (25/150)^25 = 6^{-25} ~ 3.5e-20.
    # Gaussian with A_0 = B^2/(4*25) = 10000 (tail error e^{-25}) vs A_0 = B = 1000:
    # At A_0 = B = 1000, Gaussian e^{-A_0 rho^2} = e^{-22.5} ~ 1.7e-10, MUCH worse than 3.5e-20!
    B2, m2, rho = 1000.0, 25, 0.15
    w_val = abs(sinc_power(1j * rho, B2, m2))
    w_ub = (m2 / (B2 * rho)) ** m2
    g_val = math.exp(-B2 * rho * rho)
    assert w_val <= w_ub + 1e-30
    assert w_val < 1e-8 * g_val
    print(f"  Compact support verified to <1e-9; at rho={rho}, |W_m(i*rho)|={w_val:.2e} << exp(-B*rho^2)={g_val:.2e}.")


def test_2_case_a_zero_free_disk_moment_recovery():
    print("[Test 2] Case A (zero-free disk |z| <= rho_1): exact moment recovery despite branch points & huge tail")
    # Curve 1: phi(z) = sqrt(z + 1) (branch point at z = -1, left of 0, outside rho_1)
    # Pick B = 24.0, b0 = 32.0, m = 6, gamma = 0.1 => B * 1.0 / m = 4.0 => W_6(-1) * e^{-29.5} ~ 1.5e-8!
    B = 24.0
    b0 = 32.0
    m = 6
    gamma = 0.1

    # Construct head modes (mu < b0 - B = 8) and tail modes (mu > b0 + B = 56)
    head_mu = [0.0, 1.0, 2.5]
    head_dT = [3, -5, 2]
    head_dZ = [1, 4, -2]
    tail_mu = [60.0, 72.0]
    tail_dT = [100, -250]   # HUGE tail coefficients to stress-test cancellation!
    tail_dZ = [-80, 190]

    def eval_TZ(z):
        T = sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dT + tail_dT, head_mu + tail_mu))
        Z = sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dZ + tail_dZ, head_mu + tail_mu))
        return T, Z

    # Test Curve 1: phi(z) = sqrt(z + 1), analytic on |z| < 1
    def phi1(z):
        return cmath.sqrt(z + 1.0)

    # Order l = 0: residue at z = 0 is sum_{head} (dT - phi(0) dZ)
    val0 = bromwich_integral(
        lambda z: cmath.exp(b0 * z) * sinc_power(z, B, m) * (eval_TZ(z)[0] - phi1(z) * eval_TZ(z)[1]) / z,
        gamma, y_max=40.0, n_steps=20000
    )
    expected0 = sum(dT - 1.0 * dZ for dT, dZ in zip(head_dT, head_dZ))
    assert abs(val0 - expected0) < 1e-6, f"Curve 1 l=0 mismatch: {val0} vs {expected0}"

    # Order l = 1: apply (-d/dz) to G(z) = T(z) - phi1(z) Z(z)
    # (-d/dz)(T - phi Z) = sum dT*mu*e^{-mu z} - (-phi'(z) Z(z) + phi(z) sum dZ*mu*e^{-mu z})
    # Residue at z=0: sum_{head} dT*mu - (phi(0) sum_{head} dZ*mu - phi'(0) sum_{head} dZ)
    def G1_deriv1(z):
        dT_neg = sum(d * mu * cmath.exp(-mu * z) for d, mu in zip(head_dT + tail_dT, head_mu + tail_mu))
        dZ_neg = sum(d * mu * cmath.exp(-mu * z) for d, mu in zip(head_dZ + tail_dZ, head_mu + tail_mu))
        _, Z = eval_TZ(z)
        p = cmath.sqrt(z + 1.0)
        dp = 0.5 / p
        return dT_neg - p * dZ_neg + dp * Z

    val1 = bromwich_integral(
        lambda z: cmath.exp(b0 * z) * sinc_power(z, B, m) * G1_deriv1(z) / z,
        gamma, y_max=40.0, n_steps=20000
    )
    expected1 = (sum(d * mu for d, mu in zip(head_dT, head_mu))
                 - 1.0 * sum(d * mu for d, mu in zip(head_dZ, head_mu))
                 + 0.5 * sum(head_dZ))
    assert abs(val1 - expected1) < 1e-5, f"Curve 1 l=1 mismatch: {val1} vs {expected1}"

    # Test Curve 2: phi2(z) = i * sqrt(1/2 - z) (branch point at +0.5 > gamma, cut going RIGHT!)
    # Pick B2 = 36.0, b02 = 42.0, m2 = 6, gamma2 = 0.1 => B2 * 0.5 / m2 = 3.0 => (1/(2*3))^6 = 2.1e-5!
    # Tail modes at mu > b02 + B2 = 78.0:
    B2, b02, m2, gamma2 = 36.0, 42.0, 6, 0.1
    tail_mu2 = [84.0, 96.0]
    tail_dT2 = [50, -30]
    tail_dZ2 = [40, -25]

    def eval_TZ2(z):
        T = sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dT + tail_dT2, head_mu + tail_mu2))
        Z = sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dZ + tail_dZ2, head_mu + tail_mu2))
        return T, Z

    def phi2(z):
        return 1j * cmath.sqrt(0.5 - z)

    val2 = bromwich_integral(
        lambda z: cmath.exp(b02 * z) * sinc_power(z, B2, m2) * (eval_TZ2(z)[0] - phi2(z) * eval_TZ2(z)[1]) / z,
        gamma2, y_max=40.0, n_steps=25000
    )
    expected2 = sum(dT - phi2(0.0) * dZ for dT, dZ in zip(head_dT, head_dZ))
    # Tail error at alpha = +0.5 is <= exp(-(135 - 130)*0.5) * (m2/(B2*0.5))^m2 ~ e^{-2.5} * 2.5e-5 ~ 2e-6!
    assert abs(val2 - expected2) < 1e-4, f"Curve 2 (branch point at +1/2) mismatch: {val2} vs {expected2}"
    print(f"  Curve 1 (sqrt(z+1)): l=0 err={abs(val0-expected0):.2e}, l=1 err={abs(val1-expected1):.2e}.")
    print(f"  Curve 2 (sqrt(z-1/2), right cut): l=0 err={abs(val2-expected2):.2e} (tail killed across +1/2!).")


def test_3_case_b_subcase_i_trivial_monodromy():
    print("[Test 3] Case B(i) (trivial monodromy, phi(z)=sqrt(z^2 + eps^2)): Delta_T killed, exact branch-cut match & monodromy trap")
    eps = 0.2
    B = 8.0
    b0 = 15.0
    m = 10
    gamma = 0.3  # gamma > eps = 0.2

    head_mu = [0.0, 1.5, 3.0]
    head_dT = [7, -4, 9]
    head_dZ = [2, -3, 5]
    tail_mu = [25.0, 35.0]
    tail_dT = [500, -400]
    tail_dZ = [-300, 250]

    def eval_TZ(z):
        T = sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dT + tail_dT, head_mu + tail_mu))
        Z = sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dZ + tail_dZ, head_mu + tail_mu))
        return T, Z

    def eval_Z_head(z):
        return sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dZ, head_mu))

    def phi(z):
        # Principal branch on Re(z) > 0: sqrt(z^2 + eps^2) = z * sqrt(1 + eps^2/z^2)
        return z * cmath.sqrt(1.0 + (eps / z) ** 2)

    # Full Bromwich integral J(b0) with NO 1/z factor:
    J_brom = bromwich_integral(
        lambda z: cmath.exp(b0 * z) * sinc_power(z, B, m) * (eval_TZ(z)[0] - phi(z) * eval_TZ(z)[1]),
        gamma, y_max=60.0, n_steps=6000
    )

    # Exact branch-cut integral on [-i*eps, +i*eps]:
    # As z approaches i*y from the right (Re z -> 0+), z = i*y + 0+, sqrt(z^2 + eps^2) = +sqrt(eps^2 - y^2).
    # From the left (Re z -> 0-), sqrt(z^2 + eps^2) = -sqrt(eps^2 - y^2).
    # Deforming Bromwich line left wraps clockwise around [-i*eps, +i*eps]:
    # (1/(2pi i)) oint (-phi(z)) e^{b z} W_m(z) Z_head(z) dz
    # On right side going up (z = i*y, dz = i dy): (-sqrt(eps^2-y^2)) * i dy
    # On left side going down (z = i*y, dz = -i dy): (+sqrt(eps^2-y^2)) * (-i dy)
    # Wait: contour goes UP on right side (from -i eps to +i eps) and DOWN on left side => COUNTERCLOCKWISE!
    # Sum = (-2 i sqrt(eps^2 - y^2)) / (2 pi i) = -(1/pi) int_{-eps}^{eps} e^{i b y} W_m(i y) sqrt(eps^2 - y^2) Z_head(i y) dy
    # Use smooth substitution y = eps * sin(theta), theta in [-pi/2, pi/2]:
    # sqrt(eps^2 - y^2) dy = eps^2 * cos^2(theta) dtheta (eliminates endpoint sqrt singularity!)
    n_quad = 2000
    dth = math.pi / n_quad
    J_cut = 0.0j
    for k in range(n_quad):
        th = -0.5 * math.pi + (k + 0.5) * dth
        y = eps * math.sin(th)
        z = 1j * y
        J_cut += cmath.exp(b0 * z) * sinc_power(z, B, m) * (eps * eps * (math.cos(th) ** 2)) * eval_Z_head(z)
    J_cut = -(J_cut * dth) / math.pi

    assert abs(J_brom - J_cut) < 1e-10, f"Branch-cut mismatch: J_brom={J_brom}, J_cut={J_cut}"

    # Verify the Monodromy Hankel-Pade Lower Bound numerically:
    # Take any polynomial P_M(z) of degree M = 4 normalized to max_{|z|=2*eps} |P_M(z)| = 1,
    # compute its polynomial part A_M(z) of phi(z) * P_M(z) (at infinity: Laurent expansion),
    # and verify that on the root-avoiding circle C_{r*} around +i*eps,
    # max_{z in C_{r*}} |U(z) / P_M(z)^2| cannot be tiny because phi(z) switches sign around +i*eps!
    # Even simpler: check directly for the [2/2] Pade denominator P_2(z) of phi(z) at infinity!
    # phi(z) = z + eps^2/(2z) - eps^4/(8z^3) + eps^6/(16z^5) - ...
    # Choose P_2(z) = z^2 + eps^2/4 so phi(z)*P_2(z) = z^3 + (3/4) eps^2 z + O(z^{-3})!
    # Normalize P_2 on |z| = 2*eps:
    scale = max(abs((2 * eps * cmath.exp(1j * t)) ** 2 + 0.25 * eps * eps) for t in [k * 0.1 for k in range(63)])
    def P_M(z):
        return (z * z + 0.25 * eps * eps) / scale
    def A_M(z):
        return (z ** 3 + 0.75 * eps * eps * z) / scale
    # Roots of P_M are at +- i * eps / 2; circle |z - i*eps| = 0.25*eps avoids BOTH roots and -i*eps!
    r_star = 0.25 * eps
    # Compute U(z) = A_M(z)^2 - (z^2 + eps^2) * P_M(z)^2 (the exact polynomial U(z)!)
    # Check max_{|z| = 3*eps} |U(z)| vs max_{z in C_{r*}} |U(z)|:
    max_U_outer = max(abs(A_M(z) ** 2 - (z * z + eps * eps) * P_M(z) ** 2)
                      for z in [3 * eps * cmath.exp(1j * 2 * math.pi * k / 200) for k in range(200)])
    # On C_{r*} around +i*eps, compute min |P_M(z)| and max |A_M(z)/P_M(z) - phi_branch(z)|:
    pts_C = [1j * eps + r_star * cmath.exp(1j * 2 * math.pi * k / 200) for k in range(200)]
    min_PM_C = min(abs(P_M(z)) for z in pts_C)
    # Since A_M/P_M is single-valued on C_{r*} while the two branches +-sqrt(z^2+eps^2) swap around +i*eps,
    # at some point of C_{r*} BOTH |A_M/P_M - phi_+| and |A_M/P_M - phi_-| are >= |phi_+ - phi_-|/2!
    # Wait: by continuity, as z traverses C_{r*}, the branch nearest to A_M/P_M must jump =>
    # at the jump point, |A_M/P_M - phi_+| == |A_M/P_M - phi_-| >= |phi_+ - phi_-|/2!
    min_branch_sep = min(2.0 * abs(cmath.sqrt(z * z + eps * eps)) for z in pts_C)
    max_prod_err = max(abs(A_M(z) / P_M(z) - cmath.sqrt(z * z + eps * eps)) *
                       abs(A_M(z) / P_M(z) + cmath.sqrt(z * z + eps * eps)) for z in pts_C)
    # By Max Modulus Principle, max_U_outer >= max_{C_{r*}} |U(z)| >= min_PM_C^2 * (min_branch_sep/2)^2!
    lb_monodromy = (min_PM_C ** 2) * ((min_branch_sep / 2.0) ** 2)
    assert max_U_outer >= lb_monodromy * 0.99, f"Monodromy bound failed: {max_U_outer} < {lb_monodromy}"
    print(f"  J_brom == J_cut verified to err={abs(J_brom-J_cut):.2e} (Delta_T & tail killed).")
    print(f"  Monodromy trap verified: max|U| on |z|=3eps is {max_U_outer:.3e} >= monodromy LB {lb_monodromy:.3e}.")


def test_4_case_b_subcase_ii_nontrivial_monodromy():
    print("[Test 4] Case B(ii) (nontrivial monodromy, phi(z)=sqrt(z)): Hankel cut & triangular moment extraction")
    B = 8.0
    b0 = 15.0
    m = 10
    gamma = 0.3

    head_mu = [0.0, 1.0, 2.5]
    head_dT = [9, -11, 4]
    head_dZ = [2, -5, 4]
    tail_mu = [26.0, 40.0]
    tail_dT = [200, -150]
    tail_dZ = [-120, 90]

    def eval_TZ(z):
        T = sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dT + tail_dT, head_mu + tail_mu))
        Z = sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dZ + tail_dZ, head_mu + tail_mu))
        return T, Z

    def eval_Z_head(z):
        return sum(d * cmath.exp(-mu * z) for d, mu in zip(head_dZ, head_mu))

    # Full Bromwich integral with NO 1/z:
    J_brom = bromwich_integral(
        lambda z: cmath.exp(b0 * z) * sinc_power(z, B, m) * (eval_TZ(z)[0] - cmath.sqrt(z) * eval_TZ(z)[1]),
        gamma, y_max=60.0, n_steps=6000
    )

    # Exact Hankel integral along negative real axis z = -t (t >= 0):
    # Top edge (-t + i0): sqrt(z) = +i sqrt(t); bottom edge (-t - i0): sqrt(z) = -i sqrt(t).
    # Integral of (-sqrt(z)) along (-infty -> 0 bottom, then 0 -> -infty top):
    # Bottom (z = -t, dz = -dt, t: infty -> 0 => +dt, t: 0 -> infty): -(-i sqrt(t)) = +i sqrt(t)
    # Top (z = -t, dz = -dt, t: 0 -> infty): -(+i sqrt(t)) * (-1) = +i sqrt(t)
    # Wait: check sign! (1/(2pi i)) * int_0^infty (+2 i sqrt(t)) e^{-b t} W_m(-t) Z_head(-t) dt
    # = +(1/pi) int_0^infty e^{-b t} W_m(-t) sqrt(t) Z_head(-t) dt!
    # (Remember for e^{x z} sqrt(z): L^{-1}[sqrt(z)] = -1/(2 sqrt(pi)) x^{-3/2}, so with -sqrt(z) it's POSITIVE!)
    # Use change of variable t = u^2 (eliminates sqrt(t) singularity at t=0!): dt = 2u du, sqrt(t) dt = 2 u^2 du
    u_max = 3.5  # t_max = 12.25; e^{-(b0 - B/2 - 2.5)*t} <= e^{-8.5 * 12.25} < 1e-45
    n_q = 4000
    du = u_max / n_q
    J_hankel = 0.0
    for k in range(n_q):
        u = (k + 0.5) * du
        t = u * u
        val = math.exp(-b0 * t) * sinc_power(-t, B, m).real * (2.0 * u * u) * eval_Z_head(-t).real
        J_hankel += val
    J_hankel = (J_hankel * du) / math.pi

    assert abs(J_brom.real - J_hankel) < 1e-8 and abs(J_brom.imag) < 1e-8, (
        f"Hankel mismatch: J_brom={J_brom}, J_hankel={J_hankel}"
    )

    # Verify asymptotic triangular extraction of M_0^Z, M_1^Z from J_hankel(b) at large b!
    # At large b, J_hankel(b) = (1/pi) sum_{k>=0} c_k * Gamma(k + 3/2) / b^{k + 3/2}
    # where c_0 = M_0^Z = 2 - 5 + 4 = 1, c_1 = M_1^Z = 0 - 5 + 10 = 5!
    # (Since W_m(-t) = 1 + (B^2/(6 m)) t^2 + O(t^4) has NO linear t^1 term!)
    def J_hankel_at(b):
        um = 1.5
        nq = 2000
        d = um / nq
        tot = 0.0
        for k in range(nq):
            u = (k + 0.5) * d
            t = u * u
            tot += math.exp(-b * t) * sinc_power(-t, B, m).real * (2.0 * u * u) * eval_Z_head(-t).real
        return (tot * d) / math.pi

    b_big = 200.0
    val_big = J_hankel_at(b_big)
    gamma_3_2 = 0.5 * math.sqrt(math.pi)
    gamma_5_2 = 1.5 * gamma_3_2
    M0_est = val_big * math.pi * (b_big ** 1.5) / gamma_3_2
    M0_exact = sum(head_dZ)  # = 1
    assert abs(M0_est - M0_exact) < 0.05
    # Subtract leading term to extract M_1^Z = sum d_i mu_i = 5.0
    rem = val_big - (M0_exact * gamma_3_2 / (math.pi * (b_big ** 1.5)))
    M1_est = rem * math.pi * (b_big ** 2.5) / gamma_5_2
    M1_exact = sum(d * mu for d, mu in zip(head_dZ, head_mu))  # = 5.0
    assert abs(M1_est - M1_exact) < 0.25
    print(f"  J_brom == J_hankel verified to err={abs(J_brom-J_hankel):.2e}; "
          f"asymptotic extraction at b={b_big}: M0={M0_est:.4f} (exact {M0_exact}), M1={M1_est:.4f} (exact {M1_exact}).")


def test_5_uncut_blaschke_defeats_tunnel():
    print("[Test 5] Uncut right-half-plane Blaschke interpolation on H(z) defeats Branch-Cut Tunnel")
    # Tunnel curve: P(z, y) = y^2 - ((z - 1/2)^2 + rho_0^2) with rho_0 = 1e-4.
    # Horizontal right-going slits from 1/2 +- i*rho_0 form a tunnel of height 2*rho_0 and length 0.5 around [1, 2].
    # Harmonic measure through tunnel decays like exp(-pi * 0.5 / (2*rho_0)) = exp(-7854) ~ 0!
    rho_0 = 1e-4
    log_tunnel_hm = -math.pi * 0.5 / (2.0 * rho_0)

    # By contrast, H(z) = Delta_T(z)^2 - ((z - 1/2)^2 + rho_0^2) * Delta_Z(z)^2 is ENTIRE!
    # Uncut Blaschke product prod_{j=1}^u |(z - t_j)/(z + t_j)| at z = gamma + i*y (gamma = 0.05, |y| <= 1)
    # with u = 200 nodes in [1, 2]:
    u = 200
    nodes = [1.0 + j / (u - 1) for j in range(u)]
    gamma = 0.05
    max_log_B = -math.inf
    for y in [-1.0, -0.5, 0.0, 0.5, 1.0]:
        z = gamma + 1j * y
        log_B = sum(math.log(abs((z - t) / (z + t))) for t in nodes)
        max_log_B = max(max_log_B, log_B)
    # Theoretical bound: log |B(z)| <= -c * u * gamma with c >= 0.1
    assert max_log_B < -0.1 * u * gamma
    print(f"  Tunnel slit harmonic measure: exp({log_tunnel_hm:.1f}) (dead); "
          f"Uncut H(z) Blaschke on Re z={gamma}: exp({max_log_B:.2f}) <= exp(-{0.1*u*gamma:.2f}) (alive!).")


if __name__ == "__main__":
    test_1_sinc_power_compact_support_and_damping()
    test_2_case_a_zero_free_disk_moment_recovery()
    test_3_case_b_subcase_i_trivial_monodromy()
    test_4_case_b_subcase_ii_nontrivial_monodromy()
    test_5_uncut_blaschke_defeats_tunnel()
    print("ALL TESTS IN test_sinc_window_and_monodromy.py PASSED.")
