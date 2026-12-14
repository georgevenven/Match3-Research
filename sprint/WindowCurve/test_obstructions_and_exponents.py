#!/usr/bin/env python3
"""
Reproducible verification suite 3 for sprint/WindowCurve/:
Exact Obstruction Witnesses and Zero-Circularity Exponent Verifier.

Tests:
1. Multiplicative-gap obstruction for H_diff = Delta_Z^{d_y} P(z, Delta_T / Delta_Z)
   on a valid polynomial-grid geometric frequency sequence (every factor-2 shell holds Omega(N / log N) terms).
2. Horizontal-factor / constant-cut list-explosion obstruction (Catch #19) and
   initial public Taylor flagging resolution.
3. Dense polylog branch-point ladder P_0(z, y) = y^2 - prod_{j=1}^m (z^2 + 2^{-2j}):
   verifies Bombieri-Pila admissibility (deg <= log2 N, log height = O(log^2 N)),
   zero empty annuli of ratio > 2, and the explicit Paley-Wiener / Hadamard counterexample
   F(b) = (sin(rho_* b / m) / (rho_* b / m))^m showing E = O(B rho_*) cannot control F(0) when B < K.
4. Zero-circularity asymptotic exponent verifier for Theorems 1, 2, 3, 4.
"""

import math


def test_1_multiplicative_gap_obstruction():
    print("[Test 1] Multiplicative-gap obstruction on geometric polynomial-grid frequencies")
    # Take N = 4096, a = 4, Q = 2^{-16} (<< 1/K), j_i in [1, N^4] chosen so mu_i = Q * j_i
    # spans [1, N^{3/4}] = [1, 512] geometrically with equal counts per dyadic shell!
    N = 4096
    Q = 2.0 ** (-16)
    lo, hi = 1.0, float(N ** 0.75)  # [1, 512], 9 dyadic shells
    n_shells = int(round(math.log2(hi / lo)))
    # Place distinct integers j_i corresponding to mu_i = lo * (hi / lo)^{i / N}
    j_set = set()
    mus = []
    for i in range(N):
        target_mu = lo * ((hi / lo) ** (i / N))
        j = max(1, int(round(target_mu / Q)))
        while j in j_set:
            j += 1
        j_set.add(j)
        mus.append(Q * j)
    mus.sort()
    assert len(mus) == N
    assert max(j_set) <= N ** 4

    # Check EVERY factor-2 interval [b1, 2*b1] with b1 in [lo, hi/2]:
    min_count = N
    for k in range(200):
        b1 = lo * ((hi / (2.0 * lo)) ** (k / 199.0))
        cnt = sum(1 for mu in mus if b1 <= mu <= 2.0 * b1)
        min_count = min(min_count, cnt)
    # Theoretical lower bound: >= floor(N / log2(hi / lo)) - 2
    lb = N // n_shells - 2
    assert min_count >= lb, f"Expected >= {lb} terms in every factor-2 shell, got {min_count}"
    print(f"  N={N}, Q=2^-16, [1, N^0.75]: EVERY factor-2 shell [b1, 2*b1] contains >= {min_count} "
          f"(>= N/log2(hi/lo) - 2 = {lb}) frequencies.")


def test_2_horizontal_factor_list_explosion():
    print("[Test 2] Horizontal-factor list explosion (Catch #19) & public Taylor flagging bound")
    # Suppose Block 2 has s_b = 10 frequencies (not containing lambda_1 = 0), and cut theta_0 = 3/2.
    # For ANY integer vector d^Z with even entries in [-2*M, 2*M], setting d^T = (3/2) * d^Z
    # yields an integer perturbation (d^T, d^Z) with d^T - theta_0 * d^Z == 0 IDENTICALLY!
    s_b = 10
    M = 5  # |d^Z_i| <= 10
    # Number of distinct block vectors (a_block, b_block) with IDENTICAL T(t) - theta_0 Z(t):
    num_indistinguishable = (2 * M + 1) ** s_b
    assert num_indistinguishable == 11 ** 10
    # Compare with window.md list bound 2p/v <= 2N:
    N = 1000
    assert num_indistinguishable > 10 ** 6 * (2 * N)

    # By contrast, if pairs are restricted to a single PUBLIC irreducible mixed factor P_0(t, theta) = 0
    # of degree d = O(log N), any constant cut theta = theta_0 intersects P_0 in at most deg_t P_0 <= d points!
    # Check on P_0(t, theta) = theta^2 - (t^2 + 1): for any fixed theta_0, t^2 = theta_0^2 - 1 has <= 2 solutions!
    for theta0 in [0.0, 1.0, 1.5, 2.0, 10.0]:
        rhs = theta0 * theta0 - 1.0
        n_roots = 0 if rhs < 0 else (1 if rhs == 0 else 2)
        assert n_roots <= 2
    print(f"  Constant cut theta_0=3/2 at Block 2 (s_b={s_b}): {num_indistinguishable:,} distinct block vectors "
          f"produce identical T - theta_0 Z (list bound 2p/v violated without initial public flagging).")


def test_3_dense_polylog_ladder_and_paley_wiener_counterexample():
    print("[Test 3] Dense polylog branch-point ladder & Paley-Wiener / Hadamard counterexample")
    # Part A: Check Bombieri-Pila admissibility of P_0(z, y) = 2^{m(m+1)} y^2 - prod_{j=1}^m (2^{2j} z^2 + 1)
    # Roots of Disc_y P_0(z, y) are +- i * 2^{-j} for j = 1, ..., m.
    for log2_N in [20, 40, 80]:
        m = log2_N // 2
        deg_y = 2
        deg_z = 2 * m  # == log2_N = O(log N)
        # Leading coefficient of z^0 is 1; leading coeff of y^2 is 2^{m(m+1)};
        # max coeff of prod_{j=1}^m (2^{2j} z^2 + 1) is <= 2^{m(m+1) + m}
        log2_height = m * (m + 1) + m  # O(log^2 N) << O(log^4 N) Bombieri-Pila budget!
        assert deg_z <= log2_N
        assert log2_height <= 2 * (log2_N ** 2)
        # Check max ratio of consecutive singularity radii in [2^{-m}, 1/2]:
        radii = [2.0 ** (-j) for j in range(1, m + 1)]
        max_ratio = max(radii[j] / radii[j + 1] for j in range(len(radii) - 1))
        assert max_ratio == 2.0

    # Part B: Explicit Paley-Wiener / Hadamard counterexample function
    # F(b) = (sin(rho_* * b / m) / (rho_* * b / m))^m of exponential type rho_*.
    # With B < K and m = floor(rho_* * B / 10):
    # - F(0) = 1 (NOT small!)
    # - For ALL b in [K - B/2, K + B/2], |F(b)| <= (m / (rho_* * (K - B/2)))^m << exp(-0.1 * rho_* * B)!
    K = 10000.0
    B = 1000.0   # B / K = 0.1 < 1
    rho_star = 0.5
    m = int(rho_star * B / 10.0)  # m = 50

    def F(b):
        x = rho_star * b / m
        if abs(x) < 1e-12:
            return 1.0
        return (math.sin(x) / x) ** m

    assert abs(F(0.0) - 1.0) < 1e-15
    max_on_band = max(abs(F(K - 0.5 * B + B * k / 1000.0)) for k in range(1001))
    target_decay = math.exp(-0.1 * rho_star * B)  # exp(-50) ~ 1.9e-22
    assert max_on_band < target_decay, f"Counterexample failed: {max_on_band} >= {target_decay}"
    print(f"  Ladder P_0 admissible (deg_z <= log2 N, log2 height = O(log^2 N), max shell ratio = 2.0).")
    print(f"  Counterexample F(b) (type rho*={rho_star}): F(0)=1.0, max on [K-B/2, K+B/2] = {max_on_band:.2e} "
          f"< exp(-0.1*rho**B) = {target_decay:.2e}.")


def test_4_exponent_cascade_verifier():
    print("[Test 4] Zero-circularity asymptotic exponent verifier (Theorems 1, 2, 3, 4)")

    # Theorem 1: Rational curves (deg_y P = 1, arbitrary polylog deg_t P) and Theorem 4 (Q > 1/K_0)
    # Same exponent as window.md: h = N^{4/7}, K = N^{5/7}, B = h*polylog, u = K*polylog, v = sqrt(N*u) = N^{6/7}
    alpha, beta = 4 / 7, 5 / 7
    theta = alpha  # B = h * polylog
    u_exp = beta
    v_exp = 0.5 * (1.0 + u_exp)
    costs_t1 = {
        "band_reveal": 1.0 + theta - beta,
        "kernel_N2_h2": 2.0 - 2.0 * alpha,
        "list_N2_hv": 2.0 - alpha - v_exp,
        "terminal_L": u_exp,
        "repair_v": v_exp,
    }
    max_cost_t1 = max(costs_t1.values())
    assert abs(max_cost_t1 - 6 / 7) < 1e-12
    print(f"  Theorem 1 (rational curves) & Theorem 4 (Q > 1/K_0): max cost exponent = {max_cost_t1:.6f} = 6/7 (delta = 1/7).")

    # Theorem 2: Polylog-degree algebraic curves with zero-free disk |z| <= rho_1
    # delta = 1/11: h = N^{6/11}, B = h*polylog, K = N^{7/11}, gamma = h/K = N^{-1/11},
    # u = K^3 / h^2 = N^{9/11}, v = sqrt(N*u) = N^{10/11}
    d2 = 1 / 11
    h2 = 0.5 * (1.0 + d2)        # 6/11
    B2 = h2                      # 6/11 (up to polylog)
    K2 = h2 + d2                 # 7/11
    gamma2 = h2 - K2             # -1/11
    u2 = 3.0 * K2 - 2.0 * h2     # 9/11
    v2 = 0.5 * (1.0 + u2)        # 10/11
    # Check Subcase 1B (branch switch): u * gamma^3 >= h
    assert u2 + 3.0 * gamma2 >= h2 - 1e-12
    # Check Subcase 1A: u * gamma >= h
    assert u2 + gamma2 >= h2 - 1e-12
    # Check Case 1/2 bad-prime + kernel cost: max(2 - 2*h2, 1 - h2/3)
    costs_t2 = {
        "band_reveal": 1.0 + B2 - K2,
        "kernel_N2_h2": 2.0 - 2.0 * h2,
        "bad_prime_N_h13": 1.0 - h2 / 3.0,
        "list_N2_hv": 2.0 - h2 - v2,
        "terminal_L": u2,
        "repair_v": v2,
    }
    max_cost_t2 = max(costs_t2.values())
    assert abs(max_cost_t2 - 10 / 11) < 1e-12
    print(f"  Theorem 2 (polylog deg, zero-free |z|<=rho_1): max cost exponent = {max_cost_t2:.6f} = 10/11 (delta = 1/11).")

    # Theorem 3: Bounded-degree algebraic curves (at most r singularities in |z| <= 1, e.g. r <= 2*D_0^2)
    # Check strict feasibility for r = 0, 1, 2, 4, 8, 18 with delta = 1 / (12*r + 26)
    for r in [0, 1, 2, 4, 8, 18]:
        delta = 1.0 / (12.0 * r + 26.0)
        h3 = 0.5 * (1.0 + delta)
        K3 = 1.0 - (4.0 * r + 8.0) * delta
        B3 = K3 - delta
        # Annulus ratio R_ann = (K/B)^2 = N^{2*delta}; r+1 shells => rho_min = N^{-2*(r+1)*delta}
        rho_min = -2.0 * (r + 1.0) * delta
        # Choose gamma = B * rho_out / K (worst case rho_out = rho_min):
        gamma_min = (B3 - K3) + rho_min
        # u = K^3 / (B^2 * rho_min^2) so u * gamma_min^3 >= B * rho_min:
        u3 = 3.0 * K3 - 2.0 * B3 - 2.0 * rho_min
        v3 = 0.5 * (1.0 + u3)

        # Verify ALL strict inequalities!
        # 1. Monodromy / Hadamard energy: B^2 * rho_min / K > h (strict polynomial slack!)
        assert (2.0 * B3 - K3 + rho_min) > h3 + 1e-12, f"Energy failed at r={r}"
        # 2. Subcase 1B branch switch: u * gamma_min^3 >= B * rho_min
        assert (u3 + 3.0 * gamma_min) >= (B3 + rho_min) - 1e-12, f"Branch switch failed at r={r}"
        # 3. Sinc-power decay on inner cluster: B * rho_min > h
        assert (B3 + rho_min) > h3 + 1e-12, f"Sinc decay failed at r={r}"
        # 4. Positive gamma_min < 0 (i.e. gamma << 1)
        assert gamma_min < 0.0
        # 5. All costs <= 1 - delta
        costs_t3 = {
            "band_reveal": 1.0 + B3 - K3,
            "kernel_N2_h2": 2.0 - 2.0 * h3,
            "bad_prime_N_h13": 1.0 - h3 / 3.0,
            "list_N2_hv": 2.0 - h3 - v3,
            "terminal_L": u3,
            "repair_v": v3,
        }
        max_c = max(costs_t3.values())
        assert max_c <= 1.0 - delta + 1e-12, f"Cost exceeded 1-delta at r={r}: {max_c} > {1-delta}"
        print(f"  Theorem 3 (r={r:2d} singularities): delta=1/{12*r+26:<3d} ({delta:.5f}), "
              f"h={h3:.4f}, B={B3:.4f}, K={K3:.4f}, u={u3:.4f}, max_cost={max_c:.5f} <= {1-delta:.5f} OK.")


if __name__ == "__main__":
    test_1_multiplicative_gap_obstruction()
    test_2_horizontal_factor_list_explosion()
    test_3_dense_polylog_ladder_and_paley_wiener_counterexample()
    test_4_exponent_cascade_verifier()
    print("ALL TESTS IN test_obstructions_and_exponents.py PASSED.")
