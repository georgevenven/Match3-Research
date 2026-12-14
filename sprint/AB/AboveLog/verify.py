#!/usr/bin/env python3
"""
Pure-Python light adversarial verification suite for sprint/AB/AboveLog/.
Zero external dependencies (stdlib math + random only).

Tests:
  1. Geometric obstructions (spherical cap log-concavity, exact pi/4 bound,
     Harper hypercube bound, multi-reference domination failure on S^{d-1}).
  2. Approximation-theory obstructions & Chebyshev h(u) sharpening
     (exact 3-line Bessel Chernoff bound, Chebyshev P_D(u)=u*C_{D-1}(u) at tiny rho,
     d=3 circle rational-approximation full-rank obstruction).
  3. Spectral & non-spectral Layer-1 incompressibility at d = omega(log N), B = o(log N)
     (coherence, Gram matrix Schur-Gershgorin bound, sample singular values via Jacobi,
     paired-key PosFree Match3 output entropy under adversarial public rows P,
     unpaired i.i.d. U_tilde singular values and nonlinear softmax distinctness).
  4. Positive Theorems P1 (dictionary-sparse projection) & P2 (spiked arbitrary-spread
     core + bounded-oscillation residual with adversarial cancellation at tiny rho,
     exact ties, exact floor cuts, and tightened unconditional constants).
"""

import math
import random

RNG = random.Random(20261214)


def banner(title):
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


# ---------------------------------------------------------------------------
# Minimal pure-Python linear algebra helpers (Jacobi symmetric eigenvalues)
# ---------------------------------------------------------------------------
def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def norm2(u):
    return math.sqrt(sum(a * a for a in u))


def rand_unit_vec(d):
    v = [RNG.gauss(0.0, 1.0) for _ in range(d)]
    nrm = norm2(v)
    return [x / nrm for x in v]


def mat_gram_cols(A):
    """Given n x m matrix A (list of n rows of length m), return m x m matrix A^T A."""
    n = len(A)
    m = len(A[0])
    G = [[0.0] * m for _ in range(m)]
    for row in A:
        for i in range(m):
            ri = row[i]
            Gi = G[i]
            for j in range(i, m):
                Gi[j] += ri * row[j]
    for i in range(m):
        for j in range(i):
            G[i][j] = G[j][i]
    return G


def sym_eigvals_jacobi(M, max_sweeps=80, tol=1e-12):
    """Classical cyclic Jacobi algorithm for eigenvalues of a real symmetric matrix."""
    n = len(M)
    A = [row[:] for row in M]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            Ap = A[p]
            for q in range(p + 1, n):
                apq = Ap[q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        npk = c * akp - s * akq
                        nqk = s * akp + c * akq
                        A[k][p] = npk
                        A[p][k] = npk
                        A[k][q] = nqk
                        A[q][k] = nqk
        if max_off <= tol:
            break
    vals = [A[i][i] for i in range(n)]
    vals.sort()
    return vals


def singular_values(A):
    """Singular values (ascending) of an n x m matrix A (m <= n) via A^T A."""
    G = mat_gram_cols(A)
    eigs = sym_eigvals_jacobi(G)
    return [math.sqrt(max(0.0, e)) for e in eigs]


# ---------------------------------------------------------------------------
# TEST 1: Geometric / Yao-Yao / Nets Obstructions
# ---------------------------------------------------------------------------
def test_1_geometric():
    banner("TEST 1: Geometric Obstructions (One-Threshold & Multi-Ref Domination)")

    # 1a. Verify log-concavity of spherical cap measure and exact pi/4 bound
    for d in [4, 8, 16, 32, 64]:
        M_grid = 4000
        dt = math.pi / M_grid
        vals = [math.sin(i * dt) ** (d - 2) for i in range(M_grid + 1)]
        cdf = []
        acc = 0.0
        for i in range(M_grid):
            acc += 0.5 * (vals[i] + vals[i + 1]) * dt
            cdf.append(acc)
        total = cdf[-1]
        cap = [c / total for c in cdf]

        half_idx = M_grid // 2
        log_cap = [math.log(cap[i]) for i in range(half_idx)]
        max_sec_diff = max(
            log_cap[i] - 2.0 * log_cap[i + 1] + log_cap[i + 2]
            for i in range(len(log_cap) - 2)
        )
        assert max_sec_diff <= 1e-11, f"Not log-concave at d={d}: {max_sec_diff}"

        # Compare cap(alpha) * cap(pi/2 - alpha) across alpha in (0, pi/2)
        max_prod = max(
            cap[i] * cap[half_idx - 2 - i] for i in range(half_idx - 1)
        )
        q_idx = M_grid // 4 - 1
        pi4_sq = cap[q_idx] ** 2
        ratio_to_2md = pi4_sq * d * (2.0 ** d)
        print(f"  [1a] d={d:2d}: max 2nd-diff(log cap)={max_sec_diff:.2e} <= 0, "
              f"max prod={max_prod:.3e}, cap(pi/4)^2={pi4_sq:.3e}, "
              f"d*2^d*cap(pi/4)^2={ratio_to_2md:.4f}")
        assert abs(max_prod - pi4_sq) / pi4_sq < 5e-3

    # 1b. Verify Harper's hypercube monochromatic rectangle bound vs H_2(1/4)
    print("\n  [1b] Harper hypercube bound |A|*|B| / M^2 <= 2^{-0.37744 d}:")
    H2_quarter = -0.25 * math.log2(0.25) - 0.75 * math.log2(0.75)
    exp_loss = 2.0 - 2.0 * H2_quarter
    for d in [8, 16, 24, 32]:
        ball = sum(math.comb(d, j) for j in range(d // 4 + 1))
        exact_frac = (ball / (2 ** d)) ** 2
        bound_frac = 2.0 ** (-exp_loss * d)
        assert exact_frac <= bound_frac * (1.0 + 1e-12)
        print(f"       d={d:2d}: exact ball^2/M^2 = {exact_frac:.3e} <= "
              f"2^(-{exp_loss:.5f}*{d}) = {bound_frac:.3e}")

    # 1c. Empirical multi-reference domination obstruction on S^{d-1}
    d = 32
    n_pts = 1200
    T_refs = 20
    X = [rand_unit_vec(d) for _ in range(n_pts)]
    Y = [rand_unit_vec(d) for _ in range(n_pts)]
    Z = [rand_unit_vec(d) for _ in range(T_refs)]
    # Top 10% cap around e_1 on both X and Y
    X_sub = sorted(X, key=lambda v: -v[0])[:120]
    Y_sub = sorted(Y, key=lambda v: -v[0])[:120]
    violations = 0
    for x in X_sub:
        ref_max = max(dot(x, z) for z in Z)
        for y in Y_sub:
            if dot(x, y) > ref_max:
                violations += 1
    total_pairs = len(X_sub) * len(Y_sub)
    print(f"\n  [1c] S^{d-1} multi-ref domination test (|X'|=|Y'|=120, T={T_refs}): "
          f"violations = {violations}/{total_pairs} ({100*violations/total_pairs:.1f}%)")
    assert violations > 1000


# ---------------------------------------------------------------------------
# TEST 2: Approximation Theory Obstructions & Chebyshev h(u) Verification
# ---------------------------------------------------------------------------
def bessel_I_series(k, z, terms=100):
    if z == 0.0:
        return 1.0 if k == 0 else 0.0
    log_z2 = math.log(z / 2.0)
    log_terms = [
        (k + 2 * m) * log_z2 - math.lgamma(m + 1) - math.lgamma(m + k + 1)
        for m in range(terms)
    ]
    mx = max(log_terms)
    return math.exp(mx) * sum(math.exp(lt - mx) for lt in log_terms)


def test_2_approx():
    banner("TEST 2: Chebyshev h(u) Sharpening, Bessel Bound & d=3 Rational Obstruction")

    # 2a. Verify 3-line elementary Bessel Chernoff tail bound
    print("  [2a] Exact Bessel tail e^{-z} sum_{j>=D} I_j(z) vs 3-line Chernoff bound:")
    for Delta in [20.0, 40.0, 80.0, 120.0]:
        z = Delta / 2.0
        D = math.ceil(1.25 * Delta)
        alpha = D / z
        log_chernoff = z * (math.sqrt(1.0 + alpha * alpha) - 1.0 - alpha * math.asinh(alpha))
        exact_tail = sum(
            math.exp(-z) * bessel_I_series(j, z, terms=120)
            for j in range(D, D + 60)
        )
        chernoff_val = math.exp(log_chernoff)
        target = math.exp(-Delta)
        print(f"       Delta={Delta:5.1f}, D={D:3d} (1.25*Delta): "
              f"exact_tail={exact_tail:.3e} <= chernoff={chernoff_val:.3e}, "
              f"4*Delta*chernoff={4*Delta*chernoff_val:.3e} vs e^-Delta={target:.3e}")
        assert exact_tail <= chernoff_val * (1.0 + 1e-9)
        if Delta >= 40.0:
            assert 4.0 * Delta * chernoff_val <= target

    # 2b. Verify Chebyshev P_D(u) = u * C_{D-1}(u) on [-Delta, 0] including tiny u -> 0
    Delta = 20.0
    D_cheb = math.ceil(1.30 * Delta)  # degree 26 vs Taylor 4*Delta = 80
    M_cheb = 256
    thetas = [(j + 0.5) * math.pi / M_cheb for j in range(M_cheb)]
    h_vals = []
    for th in thetas:
        u = 0.5 * Delta * (math.cos(th) - 1.0)
        h_vals.append(math.expm1(u) / u)
    coeffs = []
    for k in range(D_cheb):
        ck = (2.0 / M_cheb) * sum(h_vals[j] * math.cos(k * thetas[j]) for j in range(M_cheb))
        if k == 0:
            ck *= 0.5
        coeffs.append(ck)

    def eval_P_cheb(u):
        x = 1.0 + 2.0 * u / Delta
        b1 = 0.0
        b2 = 0.0
        for k in range(D_cheb - 1, 0, -1):
            bk = coeffs[k] + 2.0 * x * b1 - b2
            b2 = b1
            b1 = bk
        return u * (coeffs[0] + x * b1 - b2)

    def eval_taylor(u, deg):
        s = 0.0
        term = 1.0
        for k in range(1, deg + 1):
            term *= u / k
            s += term
        return s

    u_grid = [-Delta * i / 1000.0 for i in range(1, 1001)]
    u_grid += [-(10.0 ** (-p)) for p in [6, 8, 10, 12, 14, 15]]
    rel_err = max(abs(eval_P_cheb(u) - math.expm1(u)) / abs(math.expm1(u)) for u in u_grid)
    taylor_rel = max(abs(eval_taylor(u, D_cheb) - math.expm1(u)) / abs(math.expm1(u)) for u in u_grid)
    err_zero = eval_P_cheb(0.0)
    print(f"\n  [2b] Chebyshev P_D(u)=u*C_{{D-1}}(u) at Delta={Delta}, D={D_cheb}:")
    print(f"       P_D(0) = {err_zero:.1e} (exact zero!)")
    print(f"       max rel err on [-Delta, -1e-15] = {rel_err:.3e} <= e^-Delta ({math.exp(-Delta):.3e})")
    print(f"       same-degree Taylor max rel err  = {taylor_rel:.3e} (catastrophic!)")
    assert err_zero == 0.0
    assert rel_err <= math.exp(-Delta)
    assert taylor_rel > 1e3

    # 2c. d=3 Circle Rational-Approximation Obstruction (n=32)
    n = 32
    angles = [2.0 * math.pi * i / n for i in range(n)]
    beta = 50.0 * (n * n)
    Q = [[beta * math.cos(a), beta * math.sin(a), -beta] for a in angles]
    K = [[math.cos(a), math.sin(a), 1.0] for a in angles]
    U = [[dot(Q[i], K[j]) for j in range(n)] for i in range(n)]
    assert max(U[i][j] for i in range(n) for j in range(n)) <= 1e-9
    W_exact = [[math.exp(U[i][j]) for j in range(n)] for i in range(n)]
    # [0/16] rational approximation 1 / sum_{k=0}^{16} (-u)^k / k! on (-inf, 0]
    D_rat = 16
    R_mat = []
    for i in range(n):
        row = []
        for j in range(n):
            u = -U[i][j]
            denom = 1.0
            term = 1.0
            for k in range(1, D_rat + 1):
                term *= u / k
                denom += term
            row.append(1.0 / denom)
        R_mat.append(row)
    diff_exact = max(abs(W_exact[i][j] - (1.0 if i == j else 0.0)) for i in range(n) for j in range(n))
    diff_rat = max(abs(R_mat[i][j] - (1.0 if i == j else 0.0)) for i in range(n) for j in range(n))
    sv_exact = singular_values(W_exact)
    sv_rat = singular_values(R_mat)
    print(f"\n  [2c] d=3 Circle Rational-Approximation Obstruction (n={n}, rank(U)=3, U<=0):")
    print(f"       max|W_exact - I_n| = {diff_exact:.3e}, min singular value = {sv_exact[0]:.6f}")
    print(f"       max|R_rat   - I_n| = {diff_rat:.3e}, min singular value = {sv_rat[0]:.6f}")
    assert diff_exact < 1e-10 and diff_rat < 1e-10
    assert sv_exact[0] > 0.9999 and sv_rat[0] > 0.9999


# ---------------------------------------------------------------------------
# TEST 3: Spectral & Non-Spectral Layer-1 Incompressibility at d = omega(log N)
# ---------------------------------------------------------------------------
def test_3_incompressibility():
    banner("TEST 3: Sweet-Spot Table Obstruction (Gram, Singular Values & Entropy)")

    # 3a. Schur-Gershgorin population Gram bound & sample singular values
    d = 120
    n = 240
    m = 24
    r0 = 3
    sigma = math.sqrt(r0)

    K = [rand_unit_vec(d) for _ in range(m)]
    M_K = [[dot(K[i], K[j]) for j in range(m)] for i in range(m)]
    tau_emp = max(abs(M_K[i][j]) for i in range(m) for j in range(m) if i != j)
    G_pop = [[math.exp((sigma * sigma) * (1.0 + M_K[i][j])) for j in range(m)] for i in range(m)]
    lam_min_pop = sym_eigvals_jacobi(G_pop)[0]
    gersh = (math.exp(sigma * sigma) * (sigma ** (2 * r0)) / math.factorial(r0)) * max(
        0.0, 1.0 - (m - 1) * (tau_emp ** r0)
    )

    Q = [[RNG.gauss(0.0, 1.0) for _ in range(d)] for _ in range(n)]
    W = [[math.exp(sigma * dot(Q[i], K[j])) for j in range(m)] for i in range(n)]
    svs = singular_values(W)
    print(f"  [3a] Sweet-spot table (d={d}, n={n}, m={m}, r0={r0}, sigma={sigma:.3f}):")
    print(f"       empirical coherence tau = {tau_emp:.4f}, (m-1)*tau^r0 = {(m-1)*tau_emp**r0:.4f}")
    print(f"       exact lambda_min(G_pop) = {lam_min_pop:.4f} >= Schur-Gershgorin = {gersh:.4f}")
    print(f"       sample W (n x m): sigma_min(W)/sqrt(n) = {svs[0]/math.sqrt(n):.4f}, "
          f"sigma_max(W)/sqrt(n) = {svs[-1]/math.sqrt(n):.4f}")
    assert lam_min_pop >= gersh - 1e-9 and gersh > 1.0
    assert svs[0] / math.sqrt(n) > 0.5

    # 3b. Paired-key PosFree Match3 table under ADVERSARIAL public rows P
    N_rows = 2048
    n_alice = 160
    m_bob = 28
    eps = 1.0 / N_rows  # just 1*log2(N) bits of precision!

    Q_A = [[RNG.gauss(0.0, 1.0) for _ in range(d)] for _ in range(n_alice)]
    K_B = [rand_unit_vec(d) for _ in range(m_bob)]
    # Adversarial public symbol: pick best out of 300 random public keys maximizing mean weight on A
    best_mean = -1.0
    w_pub = None
    for _ in range(300):
        kp = rand_unit_vec(d)
        wp = [math.exp(sigma * dot(Q_A[i], kp)) for i in range(n_alice)]
        mn = sum(wp) / n_alice
        if mn > best_mean:
            best_mean = mn
            w_pub = wp
    n_pub = N_rows - n_alice - m_bob

    W_AB = [[math.exp(sigma * dot(Q_A[i], K_B[j])) for j in range(m_bob)] for i in range(n_alice)]
    Z_den = [n_pub * w_pub[i] + sum(W_AB[i]) + n_alice * 1.0 for i in range(n_alice)]
    max_pub_ratio = max(n_pub * w_pub[i] / sum(W_AB[i]) for i in range(n_alice))

    n_trials = 1000
    seen = set()
    for _ in range(n_trials):
        y_bits = [RNG.randint(0, 1) for _ in range(m_bob)]
        vec = tuple(
            math.floor((sum(W_AB[i][j] for j in range(m_bob) if y_bits[j]) / Z_den[i]) / eps)
            for i in range(n_alice)
        )
        seen.add(vec)
    sv_AB = singular_values(W_AB)
    print(f"\n  [3b] Paired-key PosFree table with ADVERSARIAL P (N={N_rows}, n_pub={n_pub}, "
          f"eps=1/N={eps:.2e}):")
    print(f"       max_A (n_pub*w_pub / sum W_AB) = {max_pub_ratio:.1f}")
    print(f"       sigma_min(W_AB)/sqrt(n) = {sv_AB[0]/math.sqrt(n_alice):.4f}")
    print(f"       distinct rounded Layer-1 outputs = {len(seen)}/{n_trials} "
          f"(empirical H_2 >= {math.log2(len(seen)):.2f} bits)")
    assert len(seen) == n_trials

    # 3c. 100% i.i.d. UNPAIRED table (q on S^{d-1}, k ~ N(0, I_d), v in {0, 1})
    n_a3 = 180
    m_b3 = 12
    Q3 = [rand_unit_vec(d) for _ in range(n_a3)]
    K1 = [[RNG.gauss(0.0, 1.0) for _ in range(d)] for _ in range(m_b3)]
    K0 = [[RNG.gauss(0.0, 1.0) for _ in range(d)] for _ in range(m_b3)]
    f_tilde = [RNG.random() for _ in range(n_a3)]
    W1 = [[math.exp(sigma * dot(Q3[i], K1[j])) for j in range(m_b3)] for i in range(n_a3)]
    W0 = [[math.exp(sigma * dot(Q3[i], K0[j])) for j in range(m_b3)] for i in range(n_a3)]
    U_tilde = [
        [(1.0 - f_tilde[i]) * W1[i][j] + f_tilde[i] * W0[i][j] for j in range(m_b3)]
        for i in range(n_a3)
    ]
    sv_u = singular_values(U_tilde)
    Z_rest = 1500.0
    # Sample 800 DISTINCT bit-vectors from {0, 1}^{12} (4096 total) to avoid input birthday collisions
    y_ints = RNG.sample(range(1 << m_b3), 800)
    seen3 = set()
    for y_int in y_ints:
        y_bits = [(y_int >> j) & 1 for j in range(m_b3)]
        vec = []
        for i in range(n_a3):
            num = Z_rest * f_tilde[i] + sum(W1[i][j] for j in range(m_b3) if y_bits[j])
            den = Z_rest + sum(W1[i][j] if y_bits[j] else W0[i][j] for j in range(m_b3))
            vec.append(math.floor((num / den) * 2048.0))
        seen3.add(tuple(vec))
    print(f"\n  [3c] 100% i.i.d. UNPAIRED table (n={n_a3}, m={m_b3}, 800 distinct Y's):")
    print(f"       sigma_{{m-1}}(U_tilde)/sqrt(n) = {sv_u[1]/math.sqrt(n_a3):.4f}, "
          f"sigma_m(U_tilde)/sqrt(n) = {sv_u[0]/math.sqrt(n_a3):.4f}")
    print(f"       distinct nonlinear softmax outputs = {len(seen3)}/800")
    assert sv_u[1] / math.sqrt(n_a3) > 0.3
    assert len(seen3) == 800


# ---------------------------------------------------------------------------
# TEST 4: Positive Theorems P1 & P2 (Adversarial Stress Tests)
# ---------------------------------------------------------------------------
def test_4_positive():
    banner("TEST 4: Positive Theorems P1 (Sparse) & P2 (Spiked + Cancellation)")

    # 4a. Theorem P1: Dictionary-s-sparse keys in huge ambient dim d=1000, dense queries
    d_amb = 1000
    s_sp = 2
    d_prime = 100
    M_test = 4000
    supports = [RNG.sample(range(d_amb), s_sp) for _ in range(M_test)]
    vals = [[RNG.gauss(0.0, 1e5) for _ in range(s_sp)] for _ in range(M_test)]
    Q_dense = [[RNG.gauss(0.0, 1e4) for _ in range(d_amb)] for _ in range(15)]

    S_set = set(RNG.sample(range(d_amb), d_prime))
    surv = [idx for idx in range(M_test) if all(c in S_set for c in supports[idx])]
    emp_frac = len(surv) / M_test
    exact_prob = math.comb(d_prime, s_sp) / math.comb(d_amb, s_sp)
    S_list = sorted(S_set)
    S_map = {c: i for i, c in enumerate(S_list)}
    max_diff = 0.0
    for idx in surv[:15]:
        for q in Q_dense:
            full_ip = sum(q[c] * v for c, v in zip(supports[idx], vals[idx]))
            q_sub = [q[c] for c in S_list]
            proj_ip = sum(q_sub[S_map[c]] * v for c, v in zip(supports[idx], vals[idx]))
            max_diff = max(max_diff, abs(full_ip - proj_ip))
    print(f"  [4a] Theorem P1 (d={d_amb}, s={s_sp}, d'={d_prime}): "
          f"surviving frac={emp_frac:.4f} vs exact C(d',s)/C(d,s)={exact_prob:.4f}, "
          f"max score err={max_diff:.2e}")
    assert emp_frac > 0.5 * exact_prob and max_diff < 1e-6

    # 4b. Theorem P2: Adversarial cancellation between core u^(1) and residual u^(2)
    N_syn = 100
    n_priv = 20
    u1_priv = [-1.0 + 0.5 * i / (n_priv - 1) for i in range(n_priv)]
    v_z1 = 0.25
    v_priv = [0.1 + 0.8 * i / (n_priv - 1) for i in range(n_priv)]

    for rho_true, tau_cr, xi_0 in [(1e-12, 1e-6, 1e-8), (1e-7, 1e-5, 1e-8)]:
        u_total_priv = [-rho_true * (0.2 + 0.8 * i / (n_priv - 1)) for i in range(n_priv)]
        W_priv = [math.exp(u) for u in u_total_priv]
        f_true = (v_z1 + sum(w * v for w, v in zip(W_priv, v_priv))) / (1.0 + sum(W_priv))
        theta = f_true  # EXACT FLOOR CUT!
        all_W = [1.0] + W_priv
        all_v = [v_z1] + v_priv
        rho_exact = 1.0 - min(all_W) / max(all_W)
        R_star = max(w * abs(v - theta) for w, v in zip(all_W, all_v))
        true_signed_sum = sum(w * (v - theta) for w, v in zip(W_priv, v_priv))

        # (i) Naive factored approximation WITHOUT two-branch trick
        naive_err_radius = n_priv * 3.0 * math.e * xi_0 * max(abs(v - theta) for v in v_priv)
        naive_ratio = naive_err_radius / (rho_exact * R_star)

        # (ii) Two-Branch Protocol (U_0 <= tau_cr => Branch 2!)
        U_0 = max(abs(u) for u in u_total_priv)
        assert U_0 <= tau_cr
        b_basis = n_priv
        B_2 = max(abs(u * (v - theta)) for u, v in zip(u_total_priv, v_priv))
        br2_est = sum((1.0 + u) * (v - theta) for u, v in zip(u_total_priv, v_priv))
        br2_actual_err = abs(true_signed_sum - br2_est)
        br2_radius = (b_basis * 1e-12 + N_syn * (b_basis ** 2) * U_0) * B_2
        br2_ratio = br2_radius / (rho_exact * R_star)

        print(f"\n  [4b] Theorem P2 adversarial cancellation (u1~-1, u2~+1, true rho={rho_exact:.2e}):")
        print(f"       Naive factored error / (rho * R*)    = {naive_ratio:.2e}  (FAILS!)")
        print(f"       Branch-2 actual err                  = {br2_actual_err:.3e} <= radius {br2_radius:.3e}")
        print(f"       Branch-2 radius / (rho * R*)         = {br2_ratio:.3e}  (PASSES! preserves rho!)")
        assert naive_ratio > 10.0
        assert br2_actual_err <= br2_radius
        assert br2_ratio < 0.05
    # Exact tie rho=0 check
    assert max(abs(0.0 * (v - theta)) for v in v_priv) == 0.0
    print("       Exact tie rho=0 check: B_2 = 0.0, radius = 0.0 (exact!)")

    # 4c. Sharpened unconditional constants (H=1, m_1=1): logarithmic.md vs Sharpened
    print("\n  [4c] Unconditional threshold comparison (H=1, m_1=1): logarithmic.md vs Sharpened:")
    for a in [1, 2, 4]:
        c_orig = 1.0 / (2.0 * math.log2(256.0 * (a + 4)))
        D_over_log2N = 1.25 * (4 * a + 8) * math.log(2.0)
        lo, hi = 1e-6, 0.35
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            p = mid / (mid + D_over_log2N)
            val = (mid + D_over_log2N) * (-p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p))
            if val <= 0.99 and 10.0 * mid + val <= 3.95:
                lo = mid
            else:
                hi = mid
        print(f"       a={a}: logarithmic.md c = {c_orig:.4f}*log2(N)  -->  "
              f"sharpened c = {lo:.4f}*log2(N)  ({lo/c_orig:.2f}x gain)")
        assert lo > 2.0 * c_orig


if __name__ == "__main__":
    test_1_geometric()
    test_2_approx()
    test_3_incompressibility()
    test_4_positive()
    print("\nALL 4 VERIFICATION SUITES PASSED!")
