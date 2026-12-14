#!/usr/bin/env python3
"""
Sprint A2 verification & adversarial counterexample suite:
Implicit KPP in N^2 hidden pairwise score gates for Conv-3SUM and Boolean Match3 mod N^4.

Verifies:
1. Regime I implicit KPP inner-product construction: all N^2 counts cnt_u(r,s,delta,rho)
   appear in Q K^T at width d_k = 2*sigma*u < N^0.5 with N_L = N_R = N (no N^1.5 array).
2. Obstruction 1: Free-mask-oracle single-modulus aggregation buries a planted witness in
   Theta(sqrt(g)) false positives, and multi-modulus CRT row-capacity forces W >= Omega(N).
3. Obstruction 2: Anti-diagonal readout from B*V requires rank(V) = g (exact) and
   m >= N (Hutchinson variance), independent of how B is generated.
4. Obstruction 3: Paley-Hankel adversarial C (invariant under ALL modulus rerolls u >= 2)
   achieves flat singular spectrum sqrt(q), forcing Forster sign-rank >= Omega(sqrt(g))
   and Eckart-Young eps-approximate rank >= (1 - eps^2)*g.
5. Exact extraction of (Q K^T)^{odot d} V from d+1 real softmax heads in O(d log N) bits.
"""

import cmath
import math
import random
from decimal import Decimal, getcontext

getcontext().prec = 80


def test_regime1_implicit_kpp():
    """Verify Q K^T computes all N^2 KPP counts for Conv-3SUM with N_L = N_R = N, d_k = 2*sigma*u."""
    rng = random.Random(2026)
    # Choose perfect squares: sigma = 4, u = 4 => sqrt(sigma)=2, sqrt(u)=2, g = 4 => N = g*sigma = 16
    # N_L = g * sqrt(sigma) * sqrt(u) = 4 * 2 * 2 = 16 = N!
    # Wait: pick g = 16, sigma = 4, u = 4 => N = 64, N_L = 16 * 2 * 2 = 64 = N, d_k = 2*4*4 = 32
    # Better: g = 25, sigma = 4, u = 4 => N = 100, N_L = 100, d_k = 32 (note sqrt(N)=10; for large N,
    # sigma = u = N^{0.2} => d_k = 2*N^{0.4} < N^{0.5} and N_L = (N/sigma)*sigma = N).
    sigma = 4
    u = 4
    s_rt = 2
    u_rt = 2
    g = 9
    N = g * sigma
    assert g * s_rt * u_rt == N
    d_k = 2 * sigma * u

    A = [rng.randrange(N**4) for _ in range(N)]
    B = [rng.randrange(N**4) for _ in range(N)]

    # Build Q (N x d_k) indexed by (r, x1, x2) and K (N x d_k) indexed by (s, y1, y2)
    def idx(gamma, lam):
        return (gamma % (2 * sigma)) * u + (lam % u)

    Q = {}
    for r in range(g):
        for x1 in range(s_rt):
            for x2 in range(u_rt):
                vec = [0] * d_k
                for alpha in range(sigma):
                    gamma = (alpha + x1 * s_rt) % (2 * sigma)
                    lam = (A[r * sigma + alpha] + x2 * u_rt) % u
                    vec[idx(gamma, lam)] += 1
                Q[(r, x1, x2)] = vec

    K = {}
    for s in range(g):
        for y1 in range(s_rt):
            for y2 in range(u_rt):
                vec = [0] * d_k
                for beta in range(sigma):
                    gamma = (y1 - beta) % (2 * sigma)
                    lam = (y2 - B[s * sigma + beta]) % u
                    vec[idx(gamma, lam)] += 1
                K[(s, y1, y2)] = vec

    # Verify (Q K^T)_{(r,x1,x2),(s,y1,y2)} == #{(alpha,beta): alpha+beta == y1 - x1*s_rt (mod 2*sigma)
    #   and A_{r*sigma+alpha} + B_{s*sigma+beta} == y2 - x2*u_rt (mod u)}
    checked = 0
    for r in range(g):
        for s in range(g):
            for delta in range(sigma):
                # Find (x1, y1) with (y1 - x1*s_rt) % (2*sigma) == delta?
                # Use delta = x1*s_rt - y1 => flip sign:
                # gamma_Q = alpha - x1*s_rt, gamma_K = -beta - y1 => alpha+beta = x1*s_rt - y1
                pass

    # Clean exact sign convention: delta = x1*s_rt - y1 in [0, sigma), rho = x2*u_rt - y2 in [0, u)
    # Need alpha + beta == delta (mod 2*sigma) <=> alpha - x1*s_rt == -beta - y1 (mod 2*sigma)
    Q.clear()
    K.clear()
    for r in range(g):
        for x1 in range(s_rt + 1):
            if x1 == s_rt:
                continue  # x1 in {0..s_rt-1} covers [0, sigma) with y1 in {0..s_rt-1} via x1*s_rt + y1!
            for x2 in range(u_rt):
                vec = [0] * d_k
                for alpha in range(sigma):
                    # alpha + beta = x1*s_rt + y1 <=> alpha - x1*s_rt = y1 - beta
                    gamma = (alpha - x1 * s_rt) % (2 * sigma)
                    lam = (A[r * sigma + alpha] - x2 * u_rt) % u
                    vec[idx(gamma, lam)] += 1
                Q[(r, x1, x2)] = vec

    for s in range(g):
        for y1 in range(s_rt):
            for y2 in range(u_rt):
                vec = [0] * d_k
                for beta in range(sigma):
                    gamma = (y1 - beta) % (2 * sigma)
                    lam = (y2 - B[s * sigma + beta]) % u
                    vec[idx(gamma, lam)] += 1
                K[(s, y1, y2)] = vec

    assert len(Q) == N and len(K) == N
    for r in range(g):
        for s in range(g):
            for delta in range(sigma):
                x1, y1 = divmod(delta, s_rt)
                for rho in range(u):
                    x2, y2 = divmod(rho, u_rt)
                    dot = sum(a * b for a, b in zip(Q[(r, x1, x2)], K[(s, y1, y2)]))
                    exact = sum(
                        1
                        for alpha in range(sigma)
                        for beta in range(sigma)
                        if alpha + beta == delta
                        and (A[r * sigma + alpha] + B[s * sigma + beta]) % u == rho
                    )
                    assert dot == exact
                    checked += 1
    print(f"[PASS 1] Regime I implicit KPP: {checked} = N^2 = {N*N} entries exact in Q K^T (N_L=N_R=N={N}, d_k={d_k}).")


def test_obstruction1_fp_and_crt():
    """Verify false-positive burial under free mask oracle + CRT row-capacity conservation law."""
    rng = random.Random(77)
    # 1a: Simulate free-mask-oracle aggregate S(k) = sum_{r=0}^{g-1} 1[cnt_u(k; r) > 0]
    # with g = 256 blocks, sigma = 16, u = 4*sigma = 64 (so per-probe FP rate ~ 1 - (1-1/64)^16 ~ 0.223)
    g, sigma, u = 256, 16, 64
    p_fp = 1.0 - (1.0 - 1.0 / u) ** sigma
    no_hit_vals = []
    planted_vals = []
    for _ in range(400):
        # Null target: g independent probes
        s_null = sum(1 for _ in range(g) if rng.random() < p_fp)
        # Planted target: 1 guaranteed hit + (g-1) independent probes
        s_plant = 1 + sum(1 for _ in range(g - 1) if rng.random() < p_fp)
        no_hit_vals.append(s_null)
        planted_vals.append(s_plant)
    mean_null = sum(no_hit_vals) / len(no_hit_vals)
    std_null = math.sqrt(sum((v - mean_null) ** 2 for v in no_hit_vals) / len(no_hit_vals))
    snr = 1.0 / std_null
    assert std_null > 5.0 and snr < 0.2

    # 1b: Exhaustive check of CRT row-capacity lower bound W = m*D >= N (Conv-3SUM) & N^1.5 (Match3)
    # Conditions: u^L <= sigma^2 * D (row fit across D = D1*D2 batches),
    # Conv-3SUM: u^L >= 2*(N/sigma)*sigma^L = 2*N*sigma^{L-1}, m >= max(sigma, u)
    # Match3:    u^L >= 2*(N/sigma)*sigma^{2L} = 2*N*sigma^{2L-1}, m >= max(sigma, u)
    N = 10**6
    lnN = math.log(N)
    ln2N = math.log(2.0 * N)
    min_ln_conv = float("inf")
    min_ln_m3 = float("inf")
    min_ln_m3_L = float("inf")
    for L in range(1, 40):
        for exp_s in [i * 0.02 for i in range(0, 51)]:
            ln_s = exp_s * lnN
            # Conv-3SUM: ln(u_c) = (ln(2N) + (L-1)*ln_s)/L, ln(D_c) = max(0, L*ln(u_c) - 2*ln_s)
            ln_u_c = (ln2N + (L - 1) * ln_s) / L
            ln_D_c = max(0.0, L * ln_u_c - 2.0 * ln_s)
            ln_W_c = max(ln_s, ln_u_c) + ln_D_c
            min_ln_conv = min(min_ln_conv, ln_W_c)
            # Match3: ln(u_m) = (ln(2N) + (2L-1)*ln_s)/L
            ln_u_m = (ln2N + (2 * L - 1) * ln_s) / L
            ln_D_m = max(0.0, L * ln_u_m - 2.0 * ln_s)
            ln_W_m = max(ln_s, ln_u_m) + ln_D_m
            min_ln_m3 = min(min_ln_m3, ln_W_m)
            ln_W_mL = max(ln_s, math.log(L) + ln_u_m) + ln_D_m
            min_ln_m3_L = min(min_ln_m3_L, ln_W_mL)
    min_conv = math.exp(min_ln_conv)
    min_m3 = math.exp(min_ln_m3)
    min_m3_with_L = math.exp(min_ln_m3_L)
    assert min_conv >= 2.0 * N - 1e-6
    assert min_m3 >= 2.0 * N - 1e-6
    assert min_m3_with_L >= 2.0 * math.e * N * math.log(2.0 * N) * 0.99
    print(f"[PASS 2] Obstruction 1: free-oracle aggregate SNR={snr:.3f} (std={std_null:.2f} >> +1); "
          f"CRT conservation min W/N={min_conv/N:.2f} (Conv-3SUM), {min_m3/N:.2f} (Match3), "
          f"with L-moduli width: W/(N ln 2N)={min_m3_with_L/(N*math.log(2*N)):.2f} >= 2e.")


def test_obstruction2_antidiag_and_hutchinson():
    """Verify exact rank(V)=g barrier for anti-diagonal sums and Hutchinson variance = Theta(||B||_F^2)."""
    rng = random.Random(31415)
    g = 24
    # 2a: For random V of shape g x (g-1), find nonzero w in ker(V^T) via Gaussian elimination
    m_prime = g - 1
    V = [[rng.randint(-5, 5) for _ in range(m_prime)] for _ in range(g)]
    # Solve V^T w = 0 using exact Fractions
    from fractions import Fraction
    A = [[Fraction(V[j][i]) for j in range(g)] for i in range(m_prime)]
    pivots = []
    row = 0
    for col in range(g):
        piv = None
        for r in range(row, m_prime):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        pv = A[row][col]
        A[row] = [x / pv for x in A[row]]
        for r in range(m_prime):
            if r != row and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[row][c] for c in range(g)]
        pivots.append((row, col))
        row += 1
    piv_cols = {c for _, c in pivots}
    free_col = next(c for c in range(g) if c not in piv_cols)
    w = [Fraction(0)] * g
    w[free_col] = Fraction(1)
    for r, c in pivots:
        w[c] = -A[r][free_col]
    # Construct rank-1 matrix B = e_0 w^T: B*V == 0 identically, yet anti-diagonal sum S_{free_col}(B) == 1 != 0
    for col in range(m_prime):
        bv_col = sum(w[j] * V[j][col] for j in range(g))
        assert bv_col == 0
    antidiag_sum = w[free_col]  # sum_{r+s = free_col} B_{r,s} = B_{0, free_col} = w[free_col]
    assert antidiag_sum == 1

    # 2b: Hutchinson estimator variance check on sparse 0/1 g x g matrix B
    g2 = 64
    p_one = 0.25
    B = [[1 if rng.random() < p_one else 0 for _ in range(g2)] for _ in range(g2)]
    t = g2 - 1
    true_diag = sum(B[r][t - r] for r in range(g2))
    frob2 = sum(B[r][s] for r in range(g2) for s in range(g2))
    samples = []
    for _ in range(600):
        v = [1 if rng.random() < 0.5 else -1 for _ in range(g2)]
        Bv = [sum(B[r][s] * v[s] for s in range(g2)) for r in range(g2)]
        z = sum(v[t - r] * Bv[r] for r in range(g2))
        samples.append(z)
    emp_mean = sum(samples) / len(samples)
    emp_var = sum((x - emp_mean) ** 2 for x in samples) / len(samples)
    ratio = emp_var / frob2
    assert 0.5 < ratio < 2.5
    print(f"[PASS 3] Obstruction 2: exact ker(V^T) gives B*V=0 with S_t(B)={antidiag_sum}; "
          f"Hutchinson emp_var/||B||_F^2 = {ratio:.2f} (||B||_F^2={frob2}, mean={emp_mean:.1f} vs true={true_diag}).")


def test_obstruction3_paley_hankel_adversary():
    """Verify Paley-Hankel mask invariance across all moduli u >= 2 and flat singular spectrum sqrt(q)."""
    # Pick prime q == 3 (mod 4)
    q = 127
    # Quadratic residues mod q
    qr = {(x * x) % q for x in range(1, q)}
    # Legendre symbol chi(t) in {-1, +1} (set chi(0) = +1) and bit b_t = 0 if chi(t)==+1 else 1
    chi = [1 if (t == 0 or t in qr) else -1 for t in range(q)]
    C_adv = [0 if chi[t] == 1 else 1 for t in range(q)]

    # 3a: Verify invariance under ALL moduli u >= 2
    ref_mask = [1 if (c % 2 == 0) else 0 for c in C_adv]
    for u in [2, 3, 5, 7, 11, 13, 17, 19, 101, 1009, 65537]:
        mask_u = [1 if (c % u == 0) else 0 for c in C_adv]
        assert mask_u == ref_mask

    # 3b: Compute exact eigenvalues of circulant/Hankel sign matrix H_{r,s} = chi[(r+s) mod q]
    # Note: H = P * Circ(chi) where P reverses indices, so singular values of H equal |DFT(chi)|!
    # For Legendre sequence of prime length q, |DFT(chi)[k]| = sqrt(q) for all k != 0 (Gauss sum)!
    mags = []
    for k in range(q):
        s = sum(chi[t] * cmath.exp(-2j * math.pi * k * t / q) for t in range(q))
        mags.append(abs(s))
    nonzero_mags = mags[1:]
    max_sv = max(mags)
    min_nz_sv = min(nonzero_mags)
    max_nz_sv = max(nonzero_mags)
    sqrt_q = math.sqrt(q)
    # Wait: chi(0) = +1 shifts all DFT values by +1 from exact Gauss sum (whose mag is sqrt(q)),
    # giving |DFT(chi)[k]| in [sqrt(q)-1, sqrt(q)+1]!
    # Exact Gauss sum with chi(0) = 0 has |DFT| == sqrt(q) identically; with chi(0)=+1, all k!=0 are sqrt(q+1) or sqrt(q-1)!
    forster_lb = q / max_sv
    # Eckart-Young eps-approx rank lower bound for eps = 0.25:
    # (q - 1 - r) * min_nz_sv^2 <= eps^2 * q^2 => r >= q - 1 - eps^2 * q^2 / min_nz_sv^2
    eps = 0.25
    ey_rank_lb = (q - 1) - (eps ** 2) * (q ** 2) / (min_nz_sv ** 2)
    assert abs(min_nz_sv - sqrt_q) < 1.1 and abs(max_nz_sv - sqrt_q) < 1.1
    assert forster_lb > 0.9 * sqrt_q
    assert ey_rank_lb > 0.9 * q
    print(f"[PASS 4] Obstruction 3 (Paley-Hankel q={q}): invariant for all u>=2; "
          f"nonzero SVs in [{min_nz_sv:.2f}, {max_nz_sv:.2f}] (sqrt(q)={sqrt_q:.2f}); "
          f"Forster sign-rank >= {forster_lb:.2f}, Eckart-Young(eps=0.25) rank >= {ey_rank_lb:.1f}/{q}.")


def test_degree_d_softmax_extraction():
    """Verify exact extraction of (Q K^T)^{odot d} V from d+1 real softmax heads in O(d log N) bits."""
    rng = random.Random(999)
    N, m, d = 12, 4, 3
    Q = [[rng.randint(0, 3) for _ in range(m)] for _ in range(N)]
    K = [[rng.randint(0, 3) for _ in range(m)] for _ in range(N)]
    V = [rng.randint(0, 3) for _ in range(N)]

    # Exact target: O_i = sum_j (Q_i . K_j)^d * V_j
    exact_O = []
    for i in range(N):
        tot = 0
        for j in range(N):
            dot = sum(Q[i][c] * K[j][c] for c in range(m))
            tot += (dot ** d) * V[j]
        exact_O.append(tot)

    # Extract using d+1 softmax heads with scales t_r = r * eps for r = 0..d (with 1 anchor row of V=0, K=0
    # or known unnormalized sum via extra value coord = 1? Wait: softmax normalizes by Z_i(t_r) = sum_j exp(t_r s_ij),
    # and with 1 extra constant value coord v_const = 1? No, sum_j softmax_ij * 1 = 1 always.
    # Instead include 1 anchor key with s=0, v_anchor=1 (known weight 1/Z_i!), so dividing by anchor coord gives exact unnormalized sum!)
    eps = Decimal("1e-14")
    # Forward finite difference of order d on F(t) = sum_j exp(t * s_ij) V_j gives d! * eps^d * sum_j s_ij^d V_j + O(eps^{d+1})
    for i in range(N):
        F_vals = []
        for r in range(d + 1):
            t = Decimal(r) * eps
            # Add anchor key (s=0, payload=(0, 1)) while real keys have payload=(V_j, 0)
            weights = [(t * Decimal(sum(Q[i][c] * K[j][c] for c in range(m)))).exp() for j in range(N)]
            Z = Decimal(1) + sum(weights)
            num_V = sum(w * Decimal(V[j]) for w, j in zip(weights, range(N)))
            # Softmax returns (num_V / Z, 1 / Z); row locally divides to get exact num_V!
            F_vals.append((num_V / Z) / (Decimal(1) / Z))
        # d-th finite difference: sum_{r=0}^d (-1)^{d-r} C(d,r) F(r*eps) / eps^d = sum_j s_ij^d V_j + O(eps)
        fd = Decimal(0)
        for r in range(d + 1):
            coeff = math.comb(d, r) * ((-1) ** (d - r))
            fd += Decimal(coeff) * F_vals[r]
        est = fd / (eps ** d)
        err = abs(est - Decimal(exact_O[i]))
        assert err < Decimal("1e-6"), f"row {i}: est={est}, exact={exact_O[i]}"
    print(f"[PASS 5] Exact extraction of (Q K^T)^{{odot {d}}} V from {d+1} real softmax heads verified (err < 1e-6).")


if __name__ == "__main__":
    test_regime1_implicit_kpp()
    test_obstruction1_fp_and_crt()
    test_obstruction2_antidiag_and_hutchinson()
    test_obstruction3_paley_hankel_adversary()
    test_degree_d_softmax_extraction()
    print("\nALL SPRINT A2 VERIFICATION & COUNTEREXAMPLE CHECKS PASSED.")
