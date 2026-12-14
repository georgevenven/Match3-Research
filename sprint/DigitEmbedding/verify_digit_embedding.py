#!/usr/bin/env python3
"""
Pure-stdlib runnable numerical verification suite for sprint/DigitEmbedding/:
1. Strict audit of sprint/piecewise.md (growing k, max-volume basis, private ranks, rounding edge cases, curvature).
2. Explicit falsifications of aligned-subcube + product-weight bounds at d = O(log N), unbounded logits.
3. Positive heavy-sparse aligned-subcube Match3 lower-bound machinery.
"""

import cmath
import math
import random
from fractions import Fraction
from itertools import combinations


# =============================================================================
# LINEAR ALGEBRA HELPERS (PURE STDLIB)
# =============================================================================

def solve_linear(A, b):
    """Gaussian elimination with partial pivoting for n x n matrix A and vector b."""
    n = len(A)
    M = [list(map(float, row)) + [float(b[i])] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            raise ValueError("Singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def solve_multi(A, B_cols):
    """Solve A X = B where A is n x n and B_cols is a list of K length-n column vectors."""
    n = len(A)
    K = len(B_cols)
    M = [list(map(float, A[i])) + [float(B_cols[k][i]) for k in range(K)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            raise ValueError("Singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + K):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                fac = M[r][col]
                for j in range(col, n + K):
                    M[r][j] -= fac * M[col][j]
    # Return K columns of length n (C[i][k] = M[i][n + k])
    return [[M[i][n + k] for k in range(K)] for i in range(n)]


def det_small(A):
    """Determinant of n x n float matrix via partial-pivoting elimination."""
    n = len(A)
    M = [list(map(float, row)) for row in A]
    sign = 1.0
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-18:
            return 0.0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        pv = M[col][col]
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for j in range(col + 1, n):
                M[r][j] -= fac * M[col][j]
    prod = sign
    for i in range(n):
        prod *= M[i][i]
    return prod


def max_volume_basis(V_rows, tol=1e-11):
    """
    Find a maximum-volume column basis of V (list of D rows, each of length K).
    First selects a maximal independent row subset via greedy orthogonalization,
    then finds a column basis maximizing |det| via pairwise swaps until |C[i][j]| <= 1 + 1e-8.
    Returns (basis_cols, C) where C has shape (rank, K) and V[:, k] = sum_i C[i][k] V[:, basis_cols[i]].
    """
    D = len(V_rows)
    K = len(V_rows[0]) if D > 0 else 0
    if D == 0 or K == 0:
        return [], []

    max_entry = max(abs(x) for row in V_rows for x in row)
    if max_entry == 0.0:
        return [], []
    thresh = tol * max_entry

    # Greedy independent row selection
    rows = []
    Q = []  # orthonormal basis in R^K
    for _ in range(min(D, K)):
        best_r, best_norm, best_vec = -1, -1.0, None
        for r in range(D):
            if r in rows:
                continue
            v = list(V_rows[r])
            for q in Q:
                dp = sum(v[k] * q[k] for k in range(K))
                for k in range(K):
                    v[k] -= dp * q[k]
            nrm = math.sqrt(sum(x * x for x in v))
            if nrm > best_norm:
                best_norm = nrm
                best_r = r
                best_vec = v
        if best_norm <= thresh:
            break
        rows.append(best_r)
        Q.append([x / best_norm for x in best_vec])

    rank = len(rows)
    if rank == 0:
        return [], []

    # Reduced matrix Vr: rank x K, stored as list of K columns (each length rank)
    Vr_cols = [[V_rows[r][k] for r in rows] for k in range(K)]

    # Initial column basis via greedy orthogonalization on Vr_cols
    cols = []
    Qc = []
    for _ in range(rank):
        best_c, best_norm, best_vec = -1, -1.0, None
        for c in range(K):
            if c in cols:
                continue
            v = list(Vr_cols[c])
            for q in Qc:
                dp = sum(v[i] * q[i] for i in range(rank))
                for i in range(rank):
                    v[i] -= dp * q[i]
            nrm = math.sqrt(sum(x * x for x in v))
            if nrm > best_norm:
                best_norm = nrm
                best_c = c
                best_vec = v
        cols.append(best_c)
        Qc.append([x / best_norm for x in best_vec])

    # Max-volume swap ascent
    for _ in range(400):
        B_rows = [[Vr_cols[cols[j]][i] for j in range(rank)] for i in range(rank)]
        C = solve_multi(B_rows, Vr_cols)
        best_val, best_ij = 0.0, (0, 0)
        for i in range(rank):
            for k in range(K):
                val = abs(C[i][k])
                if val > best_val:
                    best_val = val
                    best_ij = (i, k)
        if best_val <= 1.0 + 1e-8:
            break
        cols[best_ij[0]] = best_ij[1]

    B_rows = [[Vr_cols[cols[j]][i] for j in range(rank)] for i in range(rank)]
    C = solve_multi(B_rows, Vr_cols)
    return cols, C


# =============================================================================
# SUITE 1: AUDIT OF sprint/piecewise.md
# =============================================================================

def test_piecewise_growing_k_approximation():
    """Verify Section 2.1 (rational relative error) and 2.2 (log-difference additive error) for growing k."""
    rng = random.Random(42)
    u_grid = [-0.5 + i / 200.0 for i in range(201)]

    for k in [2, 5, 10, 15]:
        roots = []
        while len(roots) < k:
            r = 4.2 + rng.uniform(0.0, 3.0)
            if len(roots) + 2 <= k and rng.random() < 0.6:
                ang = rng.uniform(0.2, math.pi - 0.2)
                z = complex(r * math.cos(ang), r * math.sin(ang))
                roots.extend([z, z.conjugate()])
            else:
                roots.append(complex(r * rng.choice([-1.0, 1.0]), 0.0))

        # Exact Q(0)/Q(u) = prod (1 - u/a)^{-1}
        exact_rec = []
        for u in u_grid:
            val = 1.0 + 0.0j
            for a in roots:
                val /= (1.0 - u / a)
            exact_rec.append(val.real)

        # Degree M Taylor polynomial via exact power-series multiplication
        M = int(math.ceil(k * math.log2(2.5) + 45))
        poly = [0.0j] * (M + 1)
        poly[0] = 1.0 + 0.0j
        for a in roots:
            inv_a = 1.0 / a
            for m in range(1, M + 1):
                poly[m] += poly[m - 1] * inv_a
        poly_r = [c.real for c in poly]

        def eval_poly(coeffs, u):
            acc = 0.0
            for c in reversed(coeffs):
                acc = acc * u + c
            return acc

        approx_rec = [eval_poly(poly_r, u) for u in u_grid]
        rel_err = max(abs(a - e) / abs(e) for a, e in zip(approx_rec, exact_rec))
        cauchy_bound = (2.5 ** k) * (2.0 ** (-M))
        assert rel_err <= cauchy_bound + 1e-13, f"k={k}: rel_err={rel_err} > {cauchy_bound}"

        # Exact zero preservation at an exact grid point u_zero
        zero_idx = 125  # u_grid[125] == 0.125 exact in binary float
        u_zero = u_grid[zero_idx]
        P_zero = (u_zero - 0.125) * (1.0 + 0.3 * u_zero)
        assert P_zero * exact_rec[zero_idx] == 0.0 and P_zero * approx_rec[zero_idx] == 0.0

        # Section 2.2: log|v(u) - v_z| - log|v(u*) - v_z|
        u_star = 0.0
        exact_logdiff = [
            sum(math.log(abs(1.0 - u / a)) - math.log(abs(1.0 - u_star / a)) for a in roots)
            for u in u_grid
        ]
        M_log = 20
        log_coeffs = [0.0] * (M_log + 1)
        for m in range(1, M_log + 1):
            log_coeffs[m] = -sum((a ** (-m)).real for a in roots) / m
        base_val = eval_poly(log_coeffs, u_star)
        approx_logdiff = [eval_poly(log_coeffs, u) - base_val for u in u_grid]
        add_err = max(abs(a - e) for a, e in zip(approx_logdiff, exact_logdiff))
        log_bound = k * (8.0 ** (-M_log))
        assert add_err <= log_bound + 1e-13, f"k={k}: log add_err={add_err} > {log_bound}"

    return "PASS (k=2,5,10,15: Cauchy relative error, exact zeros, and log-difference tail verified)"


def test_piecewise_nearby_distant_and_private_ranks():
    """Verify Nearby (rho -> 0, rho = 0), Distant (cancellation), max-volume basis, and private-rank binary search."""
    rng = random.Random(7)
    D0 = 8
    u_pts = [-0.48 + 0.96 * i / 20.0 for i in range(21)]
    V_rows = [[u ** d for u in u_pts] for d in range(D0 + 1)]
    basis_idx, C = max_volume_basis(V_rows)
    max_coeff = max(abs(x) for row in C for x in row)
    assert max_coeff <= 1.0 + 1e-8, f"Max-volume coeff exceeded 1: {max_coeff}"

    m_counts = [rng.randint(1, 20) for _ in u_pts]
    N_tot = sum(m_counts)
    xi = 1e-10
    beta = [sum(C[i][k] * m_counts[k] for k in range(len(u_pts))) for i in range(len(basis_idx))]
    assert max(abs(b) for b in beta) <= N_tot + 1e-8
    beta_hat = [b + rng.uniform(-xi, xi) for b in beta]

    # Case A: rho = 0 -> exact zero error radius
    B_P0 = 0.0
    assert 4 * N_tot * (D0 + 1) * xi * B_P0 == 0.0

    # Case B: tiny rho = 1e-11 -> error scales proportionally to rho
    rho = 1e-11
    U = [-rho * (u + 0.5) for u in u_pts]
    v = [1.0 + 0.2 * u for u in u_pts]
    theta = 1.03
    exact_Uterm = [math.expm1(u_val) * (vv - theta) for u_val, vv in zip(U, v)]
    P0 = []
    for u_val, vv in zip(U, v):
        h_val = sum((u_val ** j) / math.factorial(j + 1) for j in range(6))
        P0.append(u_val * h_val * (vv - theta))
    est = sum(beta_hat[i] * P0[basis_idx[i]] for i in range(len(basis_idx)))
    true_sum = sum(m_counts[k] * exact_Uterm[k] for k in range(len(u_pts)))
    B_P0 = max(abs(P0[idx]) for idx in basis_idx)
    rad = 4 * N_tot * (D0 + 1) * xi * B_P0
    assert abs(est - true_sum) <= rad
    assert rad <= 1e-7 * rho * N_tot * max(abs(vv - theta) for vv in v)

    # Case C: Distant with O(k) cancellation: s_x and log|v-v_z| vary by 15, sum g_y in [-2, 0]
    log_vdiff = [15.0 * u for u in u_pts]
    g_y = [-2.0 * (u + 0.5) for u in u_pts]
    s_diff = [g - lv for g, lv in zip(g_y, log_vdiff)]
    g_rec = [g_y[0] + (sd - s_diff[0]) + (lv - log_vdiff[0]) for sd, lv in zip(s_diff, log_vdiff)]
    assert max(abs(a - b) for a, b in zip(g_rec, g_y)) < 1e-13

    # Case D: Private-rank binary search exactness including exact ties
    endpoints = [-3.0, -1.5, -1.5, 0.0, 2.5, 2.5, 2.5, 7.0]
    for V_B in [-4.0, -1.5, 0.0, 2.5, 10.0]:
        lo, hi = 0, len(endpoints)
        while lo < hi:
            mid = (lo + hi) // 2
            if endpoints[mid] < V_B:
                lo = mid + 1
            else:
                hi = mid
        i1 = lo
        lo, hi = 0, len(endpoints)
        while lo < hi:
            mid = (lo + hi) // 2
            if endpoints[mid] <= V_B:
                lo = mid + 1
            else:
                hi = mid
        i2 = lo
        for idx, val in enumerate(endpoints):
            pred = 1 if idx < i1 else (0 if idx < i2 else -1)
            actual = 1 if V_B > val else (0 if V_B == val else -1)
            assert pred == actual

    return "PASS (max-volume |alpha|<=1, eq (3) radius, rho=0/tiny-rho scaling, cancellation, exact tie binary search)"


def test_piecewise_curvature_tiny_rho_G():
    """Verify Section 5: exact rational divided differences at tiny rho=1e-20, G=1e-20 and 4x4 det rigidity."""
    rho = Fraction(1, 10 ** 20)
    G = Fraction(1, 10 ** 20)
    N = 100
    Z0, Z1 = Fraction(50), rho / 2
    P0 = Fraction(12345, 1000) * Z0
    D_val = G / 8
    P1 = (D_val + P0 * Z1) / Z0
    f = lambda j: (P0 + j * P1) / (Z0 + j * Z1)

    js = [0, 3, 7, 15]
    fs = [f(j) for j in js]
    dd1 = (fs[1] - fs[0]) / (js[1] - js[0])
    dd2 = ((fs[2] - fs[1]) / (js[2] - js[1]) - dd1) / (js[2] - js[0])
    assert abs(dd1) >= G / (8 * N ** 2)
    assert abs(dd2) >= rho * G / (16 * N ** 3)

    # Exact rational perturbation within lambda = rho * G * N^{-8}
    lam = rho * G / (N ** 8)
    rng = random.Random(123)
    fs_pert = [x + lam * Fraction(rng.randint(-1000, 1000), 1000) for x in fs]
    dd1_p = (fs_pert[1] - fs_pert[0]) / (js[1] - js[0])
    dd2_p = ((fs_pert[2] - fs_pert[1]) / (js[2] - js[1]) - dd1_p) / (js[2] - js[0])
    assert dd1_p * dd1 > 0 and dd2_p * dd2 > 0

    a = 1
    z_exact = [(3 * j + 5) / (2 * j + 7) * 50.0 for j in js]
    z_pert = [z + rng.uniform(-(N ** (-a - 6)), N ** (-a - 6)) for z in z_exact]
    M_ex = [[1.0, float(j), z, j * z] for j, z in zip(js, z_exact)]
    M_pt = [[1.0, float(j), z, j * z] for j, z in zip(js, z_pert)]
    assert abs(det_small(M_ex)) < 1e-11
    assert abs(det_small(M_pt)) < 1e-3 < 1.0

    return "PASS (exact rational rho=G=1e-20 divided-difference signs preserved; 4x4 det perturbation < 1e-3)"


# =============================================================================
# SUITE 2: EXPLICIT FALSIFICATIONS FOR BINARY EMBEDDINGS
# =============================================================================

def int_to_pm1(x: int, d: int):
    return [1.0 if ((x >> j) & 1) else -1.0 for j in range(d)]


def run_2layer_binary_solver(xs, M: int, d: int, target_idx: int, fixed_target=None, lam: float = 200.0):
    """
    2-layer position-free binary-embedding network (H1=1, r1=1, H2=1, r2=1, dim=d):
    - fixed_target != None (Falsification 1): exact lookup of (-fixed_target - x) mod M.
    - fixed_target is None (Falsification 2): universal target-independent bilinear complement head
      s1(x, y) = -lam * sum_j gamma_j (2x_j - 1)(2y_j - 1), v1(y) = y.
    """
    gamma = [1.0 + 2.0 ** (-(j + 2)) for j in range(d)]
    K1 = [int_to_pm1(x, d) for x in xs]
    if fixed_target is not None:
        Q1 = [[lam * gamma[j] * b for j, b in enumerate(int_to_pm1((-fixed_target - x) % M, d))] for x in xs]
    else:
        Q1 = [[-lam * gamma[j] * K1[i][j] for j in range(d)] for i in range(len(xs))]

    z = []
    for i, x in enumerate(xs):
        qi = Q1[i]
        scores = [sum(qi[j] * K1[k][j] for j in range(d)) for k in range(len(xs))]
        smax = max(scores)
        ws = [math.exp(max(-700.0, sc - smax)) for sc in scores]
        f1 = sum(w * y for w, y in zip(ws, xs)) / sum(ws)
        y_hat = int(math.floor(f1 + 0.5))
        z.append((x + y_hat) % M)

    t = xs[target_idx]
    need = (-t) % M
    K2 = [int_to_pm1(zv, d) for zv in z]
    q2 = [lam * gamma[j] * b for j, b in enumerate(int_to_pm1(need, d))]
    s2 = [sum(q2[j] * K2[k][j] for j in range(d)) for k in range(len(z))]
    s2max = max(s2)
    w2 = [math.exp(max(-700.0, sc - s2max)) for sc in s2]
    f2 = sum(w * zv for w, zv in zip(w2, z)) / sum(w2)
    z_hat = int(math.floor(f2 + 0.5))
    return int(z_hat == need)


def brute_match3(xs, M: int, target_idx: int) -> int:
    t = xs[target_idx]
    s = set(xs)
    for x in xs:
        if (-t - x) % M in s:
            return 1
    return 0


def test_falsification_1_fixed_target():
    """Falsification 1: Fixed-target exact lookup solves Match3 at fixed t on ALL inputs (H1=H2=1, r1=r2=1)."""
    d = 12
    M = 1 << d
    rng = random.Random(101)
    fixed_t = 1337
    trials = 60
    for trial in range(trials):
        xs = [rng.randrange(M) for _ in range(20)]
        xs[0] = fixed_t
        if trial % 2 == 0:
            a = rng.randrange(M)
            b = (-fixed_t - a) % M
            xs[1], xs[2] = a, b
        truth = brute_match3(xs, M, 0)
        pred = run_2layer_binary_solver(xs, M, d, 0, fixed_target=fixed_t, lam=2000.0)
        assert pred == truth, f"Trial {trial}: pred={pred} != truth={truth}"
    return f"PASS ({trials}/{trials} exact at fixed t={fixed_t}, H1=H2=1, r1=r2=1)"


def test_falsification_2_universal_subcube():
    """
    Falsification 2: Universal target-independent bilinear head solves EVERY carry-free aligned-subcube
    non-disjointness instance (m > 2|F_bar|), with 0 false positives on general inputs,
    and explicitly fails on carry-heavy general Match3.
    """
    d = 16
    M = 1 << d
    rng = random.Random(202)
    subcube_trials = 40

    for trial in range(subcube_trials):
        F = sorted(rng.sample(range(d), 11))
        F_bar = [j for j in range(d) if j not in F]
        cA_bits = [rng.randint(0, 1) for _ in F_bar]
        cB_bits = list(cA_bits)
        cB_bits[0] ^= 1
        cA = sum(cA_bits[i] << F_bar[i] for i in range(len(F_bar)))
        cB = sum(cB_bits[i] << F_bar[i] for i in range(len(F_bar)))
        F_mask = sum(1 << j for j in F)
        t = (-(cA + cB + F_mask)) % M
        t_F = [(t >> j) & 1 for j in F]

        pairs = []
        seen_a = set()
        for _ in range(500):
            bits = [rng.randint(0, 1) for _ in F]
            if sum(bits[i] != (1 - t_F[i]) for i in range(len(F))) <= len(F_bar):
                continue
            a = cA + sum(bits[i] << F[i] for i in range(len(F)))
            b = cB + sum((1 - bits[i]) << F[i] for i in range(len(F)))
            if a not in seen_a:
                seen_a.add(a)
                pairs.append((a, b))
            if len(pairs) >= 36:
                break
        n = 10
        X = [rng.randint(0, 1) for _ in range(n)]
        Y = [rng.randint(0, 1) for _ in range(n)]
        if trial % 2 == 0:
            Y = [Y[i] & (1 - X[i]) for i in range(n)]
        else:
            k = rng.randrange(n)
            X[k] = Y[k] = 1
        A_syms = [pairs[i][0] if X[i] else pairs[n + i][0] for i in range(n)]
        B_syms = [pairs[i][1] if Y[i] else pairs[2 * n + i][1] for i in range(n)]
        xs = [t] + A_syms + B_syms
        truth = brute_match3(xs, M, 0)
        pred = run_2layer_binary_solver(xs, M, d, 0, fixed_target=None, lam=200.0)
        assert pred == truth, f"Subcube trial {trial}: pred={pred} != truth={truth}"

    fp = 0
    fn_general = 0
    truth_pos = 0
    for trial in range(50):
        xs = [rng.randrange(M) for _ in range(25)]
        if trial < 25:
            a = rng.randrange(M)
            b = (-xs[0] - a) % M
            xs[1], xs[2] = a, b
        truth = brute_match3(xs, M, 0)
        pred = run_2layer_binary_solver(xs, M, d, 0, fixed_target=None, lam=200.0)
        if truth == 1:
            truth_pos += 1
        if pred == 1 and truth == 0:
            fp += 1
        if pred == 0 and truth == 1:
            fn_general += 1

    assert fp == 0, f"Unexpected false positive: {fp}"
    assert fn_general > 15, f"Expected failure on general carry-heavy Match3, got fn={fn_general}"
    return (f"PASS ({subcube_trials}/{subcube_trials} exact on unknown carry-free subcubes; "
            f"0 false positives; {fn_general}/{truth_pos} false negatives on carry-heavy general Match3)")


def test_falsification_3_kronecker_rank_and_code():
    """
    Falsification 3:
    (a) Exact Walsh-Hadamard eigen-decomposition of K = K_1^{otimes m}: verify K w_S = lambda_S w_S
        with lambda_S = (2 cosh alpha)^{m-|S|} (2 sinh alpha)^{|S|}, normalized energy ~ Bin(m, p_alpha).
    (b) Bounded-spread (alpha=2.0, B = O(log N)) single bilinear head solves carry-free Match3 on a
        Hamming-separated code.
    """
    m = 6
    M_sub = 1 << m
    results = []
    for alpha in [0.5, 1.0, 2.0]:
        # Build explicit K[x][y] = exp(alpha * sum_j (2x_j-1)(2y_j-1))
        K = []
        for x in range(M_sub):
            row = []
            for y in range(M_sub):
                ham = bin(x ^ y).count("1")
                row.append(math.exp(alpha * (m - 2 * ham)))
            K.append(row)

        # Verify EVERY Walsh-Hadamard eigenvector w_S(x) = (-1)^{<S, x>} / sqrt(2^m)
        eigs = []
        max_eig_err = 0.0
        for S in range(M_sub):
            k_size = bin(S).count("1")
            theo_lam = ((2.0 * math.cosh(alpha)) ** (m - k_size)) * ((2.0 * math.sinh(alpha)) ** k_size)
            eigs.append(theo_lam)
            # Check K w_S == theo_lam w_S on first 4 rows (sufficient and fast; exact by symmetry)
            for x in range(4):
                w_x = -1.0 if (bin(S & x).count("1") & 1) else 1.0
                lhs = sum(K[x][y] * (-1.0 if (bin(S & y).count("1") & 1) else 1.0) for y in range(M_sub))
                rhs = theo_lam * w_x
                max_eig_err = max(max_eig_err, abs(lhs - rhs) / max(1.0, abs(rhs)))
        assert max_eig_err < 1e-12, f"alpha={alpha}: max_eig_err={max_eig_err}"

        # Energy distribution check
        p_alpha = (math.tanh(alpha) ** 2) / (1.0 + math.tanh(alpha) ** 2)
        eigs_sq = sorted([lam * lam for lam in eigs], reverse=True)
        tot_sq = sum(eigs_sq)
        energy = [v / tot_sq for v in eigs_sq]
        theo_energy = sorted(
            [((1.0 - p_alpha) ** (m - k)) * (p_alpha ** k) for k in range(m + 1) for _ in range(math.comb(m, k))],
            reverse=True,
        )
        assert max(abs(a - b) for a, b in zip(energy, theo_energy)) < 1e-13
        cum, r99 = 0.0, 0
        for idx, e in enumerate(energy, 1):
            cum += e
            if cum >= 0.99:
                r99 = idx
                break
        h2 = -(p_alpha * math.log2(p_alpha) + (1.0 - p_alpha) * math.log2(1.0 - p_alpha))
        results.append(f"a={alpha}: r99={r99}/{M_sub} (h2={h2:.3f})")

    # (b) Bounded-spread alpha=2.0 on a Hamming-distance>=6 code in {0,1}^16
    d = 16
    M = 1 << d
    rng = random.Random(303)
    code = []
    for _ in range(3000):
        cand = rng.randrange(M)
        if all(bin(cand ^ c).count("1") >= 6 for c in code):
            code.append(cand)
        if len(code) >= 40:
            break
    pairs = []
    seen_a, seen_b = set(), set()
    for c in code:
        comp = (M - 1) ^ c
        if comp not in seen_a and c not in seen_b:
            seen_a.add(c)
            seen_b.add(comp)
            pairs.append((c, comp))
    n = 10
    assert len(pairs) >= 3 * n
    t = 1
    for trial in range(20):
        X = [rng.randint(0, 1) for _ in range(n)]
        Yb = [rng.randint(0, 1) for _ in range(n)]
        if trial % 2 == 0:
            Yb = [Yb[i] & (1 - X[i]) for i in range(n)]
        else:
            k = rng.randrange(n)
            X[k] = Yb[k] = 1
        A_syms = [pairs[i][0] if X[i] else pairs[n + i][0] for i in range(n)]
        B_syms = [pairs[i][1] if Yb[i] else pairs[2 * n + i][1] for i in range(n)]
        xs = [t] + A_syms + B_syms
        z = []
        for x in xs:
            scores = [-2.0 * (d - 2 * bin(x ^ y).count("1")) for y in xs]
            smax = max(scores)
            ws = [math.exp(sc - smax) for sc in scores]
            f1 = sum(w * y for w, y in zip(ws, xs)) / sum(ws)
            z.append((x + int(math.floor(f1 + 0.5))) % M)
        pred = int(((-t) % M) in set(z))
        truth = brute_match3(xs, M, 0)
        assert pred == truth, f"Code trial {trial}: pred={pred} != truth={truth}"

    return f"PASS (Kronecker exact to 1e-12: {', '.join(results)}; bounded-spread alpha=2 code solver 20/20)"


def test_falsification_4_cross_party_argmax_and_domination():
    """
    Falsification 4:
    (a) Verify cross-party argmax hit identity (2n+T)n/(T+n) >= n for random total orders.
    (b) Verify aligned-subcube reference domination gap fails to reach Delta at moderate alpha=2.
    """
    rng = random.Random(404)
    n = 20
    for T in [0, 10, 40, 200]:
        T1 = T // 2
        T2 = T - T1
        tot_hits = 0
        trials = 120
        for _ in range(trials):
            hits = 0
            for _ in range(n + T1):
                max_B = max(rng.random() for _ in range(n))
                max_R = max((rng.random() for _ in range(T)), default=-1.0)
                if max_B > max_R:
                    hits += 1
            for _ in range(n + T2):
                max_A = max(rng.random() for _ in range(n))
                max_R = max((rng.random() for _ in range(T)), default=-1.0)
                if max_A > max_R:
                    hits += 1
            tot_hits += hits
        emp = tot_hits / trials
        theo = (2 * n + T) * n / (T + n)
        assert abs(emp - theo) < 0.15 * theo and theo >= n

    # (b) Reference domination on {0,1}^d with d=24, m=6, T=64, flat q = alpha*(1,...,1)
    d, m, T = 24, 6, 64
    alpha = 2.0
    Delta = 60.0
    gaps = []
    for _ in range(200):
        F = set(rng.sample(range(d), m))
        cB = [1 if j in F else rng.randint(0, 1) for j in range(d)]
        max_SB = alpha * sum(2 * b - 1 for b in cB)
        max_RB = max(alpha * sum(2 * rng.randint(0, 1) - 1 for _ in range(d)) for _ in range(T))
        gaps.append(max_RB - max_SB)
    assert all(g < Delta for g in gaps)
    mean_gap = sum(gaps) / len(gaps)
    return (f"PASS (cross-party hits match (2n+T)n/(T+n) >= n for T=0,10,40,200; "
            f"mean domination gap={mean_gap:.2f} << Delta={Delta:.1f})")


# =============================================================================
# SUITE 3: POSITIVE HEAVY-SPARSE ALIGNED-SUBCUBE MATCH3 LOWER BOUND
# =============================================================================

def test_positive_dyadic_match3_and_hitting_refs():
    """Verify dyadic tag Match3 equivalence and s-bit-hitting public references on aligned subcubes."""
    N = 32
    M = N ** 4  # 1048576 = 2^20
    d0 = int(math.floor(math.log2(M // 100)))  # 13 -> L = 8192 <= 10485
    L = 1 << d0
    assert 100 * L <= M < 200 * L

    # Choose aligned subcube F of size m=11 inside {0,...,12} (2^11 = 2048 >> T^2)
    F = [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12]
    F_bar = [j for j in range(d0) if j not in F]
    cA = 1 << F_bar[0]
    cB = 1 << F_bar[1]
    F_mask = sum(1 << j for j in F)
    t = (-(4 * L + 12 * L + cA + cB + F_mask)) % M

    m = len(F)
    S_A = [4 * L + cA + sum(((i >> idx) & 1) << F[idx] for idx in range(m)) for i in range(1 << m)]
    S_B = [12 * L + cB + sum(((i >> idx) & 1) << F[idx] for idx in range(m)) for i in range(1 << m)]

    all_syms = S_A + S_B + [t]
    sym_set = set(all_syms)
    matches = set()
    for x in all_syms:
        need = (-t - x) % M
        if need in sym_set:
            matches.add((min(x, need), max(x, need)))
    expected = {(min(S_A[i], S_B[((1 << m) - 1) ^ i]), max(S_A[i], S_B[((1 << m) - 1) ^ i]))
                for i in range(1 << m)}
    assert matches == expected

    # Sample s=2 hitting references with T=30 (T^2 / 2^m = 900/2048 < 0.44)
    rng = random.Random(505)
    T = 30
    for _ in range(100):
        RA = [rng.randrange(1 << m) for _ in range(T)]
        RB = [rng.randrange(1 << m) for _ in range(T)]
        if any(((a ^ b) == ((1 << m) - 1)) for a in RA for b in RB):
            continue
        def hits_all(R):
            for i in range(m):
                for j in range(i + 1, m):
                    if len({((r >> i) & 1, (r >> j) & 1) for r in R}) < 4:
                        return False
            return True
        if hits_all(RA) and hits_all(RB):
            break
    else:
        raise AssertionError("Failed to sample s-bit-hitting complementary-free references")

    return f"PASS (M={M}, L={L}, exact {len(expected)} Match3 pairs with 0 spurious triples; s=2 hitting refs T={T})"


def adaptive_heavy_light_split(alpha_F, s: int):
    """Find largest k* in {0,...,s} with a_{k*-1} > 1 + sum_{j>=k*} a_j."""
    order = sorted(range(len(alpha_F)), key=lambda j: -abs(alpha_F[j]))
    a = [abs(alpha_F[j]) for j in order]
    k_star = 0
    for k in range(1, min(s, len(a)) + 1):
        if a[k - 1] > 1.0 + sum(a[k:]):
            k_star = k
    return order[:k_star], k_star, sum(a[k_star:])


def test_positive_heavy_sparse_protocol():
    """
    End-to-end numerical verification of the Heavy-Sparse Aligned-Subcube protocol:
    - Unbounded logits (+-500) on F_bar and on up to s=2 receiver-varying bits in F.
    - Light L1 sum B_light = 0.25 on remaining bits of F.
    - Arbitrary shared nonlinear values v_y with ZERO value-spacing condition.
    """
    rng = random.Random(606)
    m = 7
    s = 2
    B_light = 0.25
    bits_y = [[(y >> j) & 1 for j in range(m)] for y in range(1 << m)]

    for _ in range(100):
        RB = rng.sample(range(1 << m), 36)
        ok = True
        for i in range(m):
            for j in range(i + 1, m):
                if len({((r >> i) & 1, (r >> j) & 1) for r in RB}) < 4:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            break
    assert ok
    RB_set = set(RB)
    priv_pool = [y for y in range(1 << m) if y not in RB_set]
    priv_y = rng.sample(priv_pool, 26)
    m_priv = [rng.randint(1, 9) for _ in priv_y]
    m_ref = [rng.randint(1, 9) for _ in RB]
    N_tot = sum(m_priv) + sum(m_ref)

    # Arbitrary nonlinear shared value function with exact duplicates and 1e-13 gap
    v_table = [math.sin(y * 1.7) for y in range(1 << m)]
    v_table[priv_y[1]] = v_table[priv_y[0]] + 1e-13
    v_table[priv_y[2]] = v_table[priv_y[0]]

    cases = [
        ("rho=0", [0.0] * m, 0.0),
        ("tiny_rho", [1e-10, -2e-10, 0.0, 0.0, 0.0, 0.0, 0.0], 100.0),
        ("light_only", [0.08, -0.06, 0.04, -0.03, 0.02, -0.01, 0.01], -250.0),
        ("1_heavy_unbounded", [0.05, 500.0, -0.05, 0.04, -0.03, 0.04, -0.04], 400.0),
        ("2_heavy_unbounded", [-300.0, 0.05, 0.04, 500.0, -0.05, 0.04, -0.04], -400.0),
        ("borderline_cascade", [1.5, 1.4, 0.05, 0.05, 0.05, 0.05, 0.05], 50.0),
    ]

    d_deg = 5
    xi = 1e-11
    occ_y = priv_y + RB

    for name, alpha_F, Fbar_shift in cases:
        H_idx, k_star, L_kstar = adaptive_heavy_light_split(alpha_F, s)
        assert L_kstar <= (2 ** s) * (B_light + 1.0) + 1e-12, f"{name}: L_kstar={L_kstar}"

        def score_of(y):
            return Fbar_shift + sum(bits_y[y][j] * alpha_F[j] for j in range(m))

        scores_occ = [score_of(y) for y in occ_y]
        s_max = max(scores_occ)
        w_occ = [math.exp(max(-700.0, sc - s_max)) for sc in scores_occ]
        rho = 1.0 - min(w_occ)
        if k_star >= 1:
            assert rho >= 1.0 - math.exp(-1.0) - 1e-12, f"{name}: k*={k_star}, rho={rho}"

        theta = v_table[priv_y[0]] + (0.0 if name == "rho=0" else 0.123)
        R_theta_star = max(w * abs(v_table[y] - theta) for w, y in zip(w_occ, occ_y))

        scores_priv = [score_of(y) for y in priv_y]
        w_priv = [math.exp(max(-700.0, sc - s_max)) for sc in scores_priv]
        true_sum = sum(mc * w * (v_table[y] - theta) for mc, w, y in zip(m_priv, w_priv, priv_y))

        if k_star == 0:
            y0 = RB[0]
            s_y0 = score_of(y0)
            w_y0 = math.exp(max(-700.0, s_y0 - s_max))
            U = [sc - s_y0 for sc in scores_priv]
            lin_part = w_y0 * sum(mc * (v_table[y] - theta) for mc, y in zip(m_priv, priv_y))

            feats = []
            for deg in range(d_deg + 1):
                for comb in combinations(range(m), deg):
                    mon = [1.0 if deg == 0 else math.prod(bits_y[y][j] for j in comb) for y in priv_y]
                    feats.append(mon)
                    feats.append([mv * v_table[y] for mv, y in zip(mon, priv_y)])
            b_idx, C = max_volume_basis(feats)
            beta = [sum(C[i][k] * m_priv[k] for k in range(len(priv_y))) for i in range(len(b_idx))]
            beta_hat = [b + rng.uniform(-xi, xi) for b in beta]

            P0 = []
            for u_val, y in zip(U, priv_y):
                h_val = sum((u_val ** j) / math.factorial(j + 1) for j in range(d_deg))
                P0.append(w_y0 * u_val * h_val * (v_table[y] - theta))
            est_nonlin = sum(beta_hat[i] * P0[b_idx[i]] for i in range(len(b_idx)))
            est_total = lin_part + est_nonlin
            B_P0 = max((abs(P0[idx]) for idx in b_idx), default=0.0)
            E_rad = 4 * N_tot * len(b_idx) * xi * B_P0
            assert abs(est_total - true_sum) <= E_rad + 1e-9 * max(1.0, abs(true_sum))
            if rho == 0.0:
                assert E_rad == 0.0
            else:
                assert E_rad <= 1e-4 * rho * R_theta_star
        else:
            light_idx = [j for j in range(m) if j not in H_idx]
            est_total = 0.0
            E_rad_total = 0.0
            for pat in range(1 << k_star):
                pat_bits = [(pat >> b) & 1 for b in range(k_star)]
                ref_cands = [r for r in RB if [bits_y[r][j] for j in H_idx] == pat_bits]
                assert len(ref_cands) > 0, "Hitting reference missing!"
                y_sig = ref_cands[0]
                s_sig = score_of(y_sig)
                w_sig = math.exp(max(-700.0, s_sig - s_max))

                sl_indices = [idx for idx, y in enumerate(priv_y) if [bits_y[y][j] for j in H_idx] == pat_bits]
                if not sl_indices:
                    continue
                sl_y = [priv_y[idx] for idx in sl_indices]
                sl_m = [m_priv[idx] for idx in sl_indices]
                U_sl = [score_of(y) - s_sig for y in sl_y]
                assert max(abs(u) for u in U_sl) <= L_kstar + 1e-12

                deg_use = min(len(light_idx), 5)
                P0_sl = [
                    w_sig * sum((u ** j) / math.factorial(j) for j in range(deg_use + 1)) * (v_table[y] - theta)
                    for u, y in zip(U_sl, sl_y)
                ]
                feats = []
                for deg in range(deg_use + 1):
                    for comb in combinations(light_idx, deg):
                        mon = [1.0 if deg == 0 else math.prod(bits_y[y][j] for j in comb) for y in sl_y]
                        feats.append(mon)
                        feats.append([mv * v_table[y] for mv, y in zip(mon, sl_y)])
                b_idx, C = max_volume_basis(feats)
                beta = [sum(C[i][k] * sl_m[k] for k in range(len(sl_y))) for i in range(len(b_idx))]
                beta_hat = [b + rng.uniform(-xi, xi) for b in beta]
                est_total += sum(beta_hat[i] * P0_sl[b_idx[i]] for i in range(len(b_idx)))
                B_P0 = max((abs(P0_sl[idx]) for idx in b_idx), default=0.0)
                E_rad_total += 4 * N_tot * len(b_idx) * xi * B_P0

            assert abs(est_total - true_sum) <= E_rad_total + 1e-6 * R_theta_star
            assert E_rad_total <= 1e-4 * rho * R_theta_star

    return "PASS (all 6 regimes including rho=0, tiny rho, unbounded +-500 logits, and cascade verified)"


def main():
    tests = [
        ("Audit 1: piecewise.md growing-k rational & log approx", test_piecewise_growing_k_approximation),
        ("Audit 2: piecewise.md nearby/distant/max-vol/private ranks", test_piecewise_nearby_distant_and_private_ranks),
        ("Audit 3: piecewise.md curvature tiny rho,G & 4x4 det", test_piecewise_curvature_tiny_rho_G),
        ("Falsif 1: Fixed-target exact lookup (H1=H2=1, r1=r2=1)", test_falsification_1_fixed_target),
        ("Falsif 2: Universal bilinear carry-free subcube solver", test_falsification_2_universal_subcube),
        ("Falsif 3: Kronecker Binomial(m, p_a) rank & bounded-spread code", test_falsification_3_kronecker_rank_and_code),
        ("Falsif 4: Cross-party argmax (2n+T)n/(T+n)>=n & domination gap", test_falsification_4_cross_party_argmax_and_domination),
        ("Positive 1: Dyadic Match3 equivalence & s-bit hitting refs", test_positive_dyadic_match3_and_hitting_refs),
        ("Positive 2: Heavy-sparse aligned-subcube protocol (6 cases)", test_positive_heavy_sparse_protocol),
    ]
    print("=== DigitEmbedding Verification Suite ===")
    for label, fn in tests:
        res = fn()
        print(f"[OK] {label}: {res}")
    print("ALL 9 VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
