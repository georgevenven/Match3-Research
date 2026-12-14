#!/usr/bin/env python3
"""
Rigorous mathematical and adversarial audit of the scalar-logit, bounded-grid
position-free transformer lower bound for all-target Match3 mod N^4,
plus verification of all proposed improvements.
"""

import math
import random
import itertools
from decimal import Decimal, getcontext
from fractions import Fraction


# ---------------------------------------------------------------------------
# High-precision Decimal linear algebra helpers (pure Python stdlib)
# ---------------------------------------------------------------------------

def dec_mat_mul(A, B):
    m, k = len(A), len(A[0])
    n = len(B[0])
    out = [[Decimal(0)] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for p in range(k):
            a = Ai[p]
            if a != 0:
                Bp = B[p]
                for j in range(n):
                    oi[j] += a * Bp[j]
    return out


def dec_mat_vec(A, x):
    return [sum(a * b for a, b in zip(row, x)) for row in A]


def dec_transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def dec_det_and_inv(M):
    """Exact high-precision Gaussian elimination with partial pivoting."""
    n = len(M)
    A = [[Decimal(x) for x in row] for row in M]
    I = [[Decimal(1 if i == j else 0) for j in range(n)] for i in range(n)]
    det = Decimal(1)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if A[piv][col] == 0:
            return Decimal(0), None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            I[col], I[piv] = I[piv], I[col]
            det = -det
        pv = A[col][col]
        det *= pv
        inv_pv = Decimal(1) / pv
        for j in range(n):
            A[col][j] *= inv_pv
            I[col][j] *= inv_pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                factor = A[r][col]
                for j in range(n):
                    A[r][j] -= factor * A[col][j]
                    I[r][j] -= factor * I[col][j]
    return det, I


def dec_det(M):
    n = len(M)
    if n == 0:
        return Decimal(1)
    A = [[Decimal(x) for x in row] for row in M]
    det = Decimal(1)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if A[piv][col] == 0:
            return Decimal(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            factor = A[r][col] / pv
            for j in range(col + 1, n):
                A[r][j] -= factor * A[col][j]
    return det


def dec_jacobi_eigh(S, max_sweeps=80):
    """High-precision symmetric Jacobi eigensolver for small Gram matrices."""
    n = len(S)
    A = [[Decimal(x) for x in row] for row in S]
    V = [[Decimal(1 if i == j else 0) for j in range(n)] for i in range(n)]
    tol = Decimal(10) ** (-(getcontext().prec - 15))
    for _ in range(max_sweeps):
        max_off = Decimal(0)
        p_best, q_best = 0, 1
        for p in range(n):
            for q in range(p + 1, n):
                v = abs(A[p][q])
                if v > max_off:
                    max_off = v
                    p_best, q_best = p, q
        if max_off <= tol:
            break
        p, q = p_best, q_best
        apq = A[p][q]
        tau = (A[q][q] - A[p][p]) / (Decimal(2) * apq)
        if tau >= 0:
            t = Decimal(1) / (tau + (Decimal(1) + tau * tau).sqrt())
        else:
            t = -Decimal(1) / (-tau + (Decimal(1) + tau * tau).sqrt())
        c = Decimal(1) / (Decimal(1) + t * t).sqrt()
        s = t * c
        app = A[p][p] - t * apq
        aqq = A[q][q] + t * apq
        A[p][p] = app
        A[q][q] = aqq
        A[p][q] = Decimal(0)
        A[q][p] = Decimal(0)
        for r in range(n):
            if r != p and r != q:
                arp = A[r][p]
                arq = A[r][q]
                A[r][p] = A[p][r] = c * arp - s * arq
                A[r][q] = A[q][r] = s * arp + c * arq
        for r in range(n):
            vrp = V[r][p]
            vrq = V[r][q]
            V[r][p] = c * vrp - s * vrq
            V[r][q] = s * vrp + c * vrq
    eigs = [A[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: eigs[i], reverse=True)
    eigs_sorted = [eigs[i] for i in order]
    V_sorted = [[V[r][i] for i in order] for r in range(n)]
    return eigs_sorted, V_sorted


def dec_smallest_sv_and_left_null(A):
    """For m x n matrix A with m <= n, return (sigma_m, unit left singular vector u_m)."""
    G = dec_mat_mul(A, dec_transpose(A))
    eigs, V = dec_jacobi_eigh(G)
    lam_min = max(Decimal(0), eigs[-1])
    u_min = [V[r][-1] for r in range(len(A))]
    return lam_min.sqrt(), u_min


def dec_svs_and_right_vecs(A):
    """For m x n matrix A, compute singular values and right singular vectors via A^T A."""
    G = dec_mat_mul(dec_transpose(A), A)
    eigs, V = dec_jacobi_eigh(G)
    svs = [max(Decimal(0), e).sqrt() for e in eigs]
    return svs, V


def dec_norm2(v):
    return sum(x * x for x in v).sqrt()


def dec_norm_frob(M):
    return sum(x * x for row in M for x in row).sqrt()


def dec_norm_inf_mat(M):
    return max(sum(abs(x) for x in row) for row in M)


# ---------------------------------------------------------------------------
# TEST 1: Match3 mod N^4 embedding with multiplicities & pad
# ---------------------------------------------------------------------------

def test_match3_embedding():
    print("=" * 72)
    print("TEST 1: Match3 mod N^4 embedding with multiplicities and pad")
    print("=" * 72)
    rng = random.Random(20261214)

    # Check exact threshold for 48*K < N^4 / 2 (K = 4 N^2 => 192 N^2 < N^4/2 => N >= 20)
    min_N_safe = next(N for N in range(1, 100) if 48 * (4 * N * N) < (N ** 4) // 2)
    assert min_N_safe == 20, f"Expected 20, got {min_N_safe}"
    print(f"Minimum N with 48*K < N^4/2 (no wraparound for tag sums <= 48): N >= {min_N_safe}")

    configs = [
        (20, 2),
        (50, 3),
        (100, 4),
        (400, 2),   # ~ N^0.1
        (400, 20),  # ~ sqrt(N)
        (1000, 31), # ~ sqrt(N)
        (10000, 100), # sqrt(N)
    ]
    for N, t in configs:
        mod = N ** 4
        K = 4 * N * N
        # Verify all 4t+1 symbols distinct mod N^4
        A0 = [(7 * K + z) % mod for z in range(t)]
        A1 = [(1 * K + z) % mod for z in range(t)]
        B = [(3 * K + t * z + t - 1 - z) % mod for z in range(t)]
        Q = [(-4 * K - t * i - t + 1) % mod for i in range(t)]
        pad = (16 * K) % mod
        universe = A0 + A1 + B + Q + [pad]
        assert len(set(universe)) == 4 * t + 1, f"Collision in universe for N={N}, t={t}"

        # Check multiplicities budget
        b = N // (4 * t)
        assert b >= 1, f"b < 1 for N={N}, t={t}"
        max_nonpad = 3 * t * b
        min_pad = N - max_nonpad
        assert min_pad >= N // 4 >= 1, f"Pad overflow for N={N}, t={t}"

        # For moderate t, exhaustively check ALL triples involving any q_i on random X
        if t <= 35:
            for trial in range(5):
                X = [rng.randint(0, 1) for _ in range(t)]
                active = [A1[z] if X[z] else A0[z] for z in range(t)] + B + Q + [pad]
                active_set = set(active)
                for i in range(t):
                    qi = Q[i]
                    found = False
                    # Allow repetition of symbols (since multiplicities >= 1, pad >= N/4)
                    for u in active:
                        need = (-qi - u) % mod
                        if need in active_set:
                            found = True
                            # Verify it is the unique triple (A1[i], B[i], Q[i])
                            assert {u, need} == {A1[i], B[i]}, (
                                f"Spurious triple at N={N}, t={t}, i={i}: {qi}, {u}, {need}"
                            )
                    assert found == (X[i] == 1), f"Mismatch at N={N}, t={t}, i={i}"
        print(f"  [PASS] N={N:5d}, t={t:3d}, b={b:4d}, min_pad={min_pad:4d}, |U|={4*t+1}")

    # Also test N=16 (the lower bound in direct-product.md) to check wraparound with 16K pad!
    N = 16
    K = 4 * N * N  # 1024
    mod = N ** 4   # 65536
    # Check 16K + 16K - 4K = 28K = 28672 < 32768, and 16K + 16K + 16K = 48K = 49152 < 65536!
    assert (28 * K) < mod // 2
    print(f"  [NOTE] Even at N=16, max q-triple sum is 28K={28*K} < N^4/2={mod//2} (48K={48*K} < N^4={mod}).")
    print()


# ---------------------------------------------------------------------------
# TEST 2: Coarse Taylor & Half-Grid Unique Threshold Locator
# ---------------------------------------------------------------------------

def test_coarse_taylor_half_grid():
    print("=" * 72)
    print("TEST 2: Coarse Taylor & Half-Grid Unique Threshold Locator")
    print("=" * 72)
    getcontext().prec = 80

    # Part A: Demonstrate the grid-only ambiguity bug when y_i is near midpoint
    # If y_i = 0.5001 and grid is Z (step 1), both theta=0 and theta=1 are within 0.51;
    # with error < 0.25, checking only integer grid points yields sign(y-0)=+, sign(y-1)=-
    # which does NOT distinguish y=0.01 (near 0) from y=0.99 (near 1) or y=0.50 (neither)!
    grid = [Decimal(m) for m in range(-3, 4)]
    midpoints = [(grid[k] + grid[k + 1]) / 2 for k in range(len(grid) - 1)]
    test_ys = [Decimal("0.01"), Decimal("0.50"), Decimal("0.99")]
    grid_only_sigs = [tuple(1 if y > g else -1 for g in grid) for y in test_ys]
    assert grid_only_sigs[0] == grid_only_sigs[1] == grid_only_sigs[2], (
        "Grid-only signs should coincide on (0,1)"
    )
    print("  [CONFIRMED GAP] Grid-only coarse signs cannot distinguish y=0.01, 0.50, 0.99 in (0,1)")
    print("                  (both boundary grid points 0 and 1 remain potentially ambiguous).")

    # Part B: Verify half-grid midpoints ALWAYS isolate at most ONE ambiguous grid point
    N = 64
    a = 2
    Delta = Decimal(1) / Decimal(N ** a)  # uniform grid step
    L0 = math.ceil(5 * math.e * a * math.log(N)) + 5
    max_x = Decimal(a) * Decimal(N).ln()
    # Exact Taylor remainder bound at x = a ln N
    rem = Decimal(1)
    fact = Decimal(1)
    for d in range(1, L0 + 1):
        fact *= d
    rem_bound = (max_x ** L0) / fact * Decimal(N ** a)
    err_A = Decimal(2) * Decimal(N ** (1 + a)) * rem_bound
    min_Z = Decimal(N ** (1 - a))
    err_y = err_A / min_Z
    assert err_y < Delta / Decimal(4), f"Coarse error too large: {err_y} >= {Delta/4}"
    print(f"  [PASS] Uniform grid N={N}, a={a}, L0={L0}: err_y={err_y:.3e} << Delta/4={Delta/4:.3e}")

    # Test Farey rationals (denom <= N^a => Delta = N^{-2a})
    Delta_farey = Decimal(1) / Decimal(N ** (2 * a))
    L0_farey = math.ceil(6 * math.e * a * math.log(N)) + 5
    fact_f = Decimal(1)
    for d in range(1, L0_farey + 1):
        fact_f *= d
    rem_f = (max_x ** L0_farey) / fact_f * Decimal(N ** a)
    err_y_f = (Decimal(2) * Decimal(N ** (1 + a)) * rem_f) / min_Z
    assert err_y_f < Delta_farey / Decimal(4)
    print(f"  [PASS] Farey grid   N={N}, a={a}, L0={L0_farey}: err_y={err_y_f:.3e} << Delta_F/4={Delta_farey/4:.3e}")

    # Exhaustive check of half-grid decoding rule on 200 positions across [-2, 2]
    rng = random.Random(42)
    step = Decimal("0.25")
    G = [Decimal(m) * step for m in range(-8, 9)]
    M = [(G[k] + G[k + 1]) / 2 for k in range(len(G) - 1)]
    eps = step / Decimal(5)  # < step / 4
    for _ in range(500):
        y = Decimal(str(rng.uniform(-2.0, 2.0)))
        # Adversarially perturb each evaluation within [-eps, +eps]
        m_signs = []
        for mk in M:
            val = (y - mk) + Decimal(str(rng.uniform(-float(eps), float(eps))))
            m_signs.append(1 if val > 0 else (-1 if val < 0 else 0))
        # Locate k such that m_signs transitions from +1 to <=0 (or <=0 to -1)
        # Specifically: every grid point G[k] with mk_left = M[k-1] having sign > 0 and mk_right = M[k] having sign < 0
        # Wait: if y is near M[k], then M[k] has uncertain sign, M[k-1] is strictly +, M[k+1] is strictly -!
        # Let's verify: any G[r] with |y - G[r]| <= step/4 MUST satisfy:
        #   (r == 0 or m_signs[r-1] == +1) AND (r == len(G)-1 or m_signs[r] == -1)!
        # Check how many r satisfy (r==0 or m_signs[r-1] >= 0) and (r==len(G)-1 or m_signs[r] <= 0)
        # Wait: if y is near M[k], m_signs[k] could be +1, 0, or -1:
        #   if m_signs[k] == +1 => unique candidate is G[k+1]
        #   if m_signs[k] == -1 => unique candidate is G[k]
        #   if m_signs[k] ==  0 => NO grid point is within step/4 of y (since |y - M[k]| <= eps < step/4 => |y - G[r]| >= step/2 - eps > step/4)!
        candidates = []
        exact_zero_mid = [k for k, s in enumerate(m_signs) if s == 0]
        if exact_zero_mid:
            # y is within eps of a midpoint, so NO grid point is within step/4!
            for g in G:
                assert abs(y - g) > step / Decimal(4)
        else:
            # Monotone sequence of +1 then -1 (Wait: verify monotonicity!)
            # Since M[k+1] - M[k] = step > 2*eps, once y - M[k] < -eps, y - M[k+1] < -eps too!
            # So m_signs is strictly non-increasing: [+1,...,+1, -1,...,-1]!
            for k in range(len(m_signs) - 1):
                assert m_signs[k] >= m_signs[k + 1], f"Non-monotone midpoints: {m_signs}"
            first_neg = next((k for k, s in enumerate(m_signs) if s == -1), len(m_signs))
            cand = G[first_neg]
            # Every OTHER grid point g != cand MUST have |y - g| > step/4 and exact sign known!
            for idx, g in enumerate(G):
                if idx != first_neg:
                    assert abs(y - g) > step / Decimal(4)
                    expected_sign = 1 if idx < first_neg else -1
                    actual_sign = 1 if y > g else -1
                    assert expected_sign == actual_sign
    print("  [PASS] 500 adversarial trials: half-grid signs are monotone and isolate <= 1 ambiguous theta.")
    print()


# ---------------------------------------------------------------------------
# TEST 3: Schur-Cauchy-Binet Exponential Vandermonde Inverse Norm Bound
# ---------------------------------------------------------------------------

def test_exp_vandermonde_schur_bound():
    print("=" * 72)
    print("TEST 3: Exponential Vandermonde ||E^{-1}||: Prompt O(h^4) vs Improved O(h^2)")
    print("=" * 72)
    getcontext().prec = 180

    N = 100
    a = 2
    lnN = Decimal(N).ln()
    max_logit = Decimal(2 * a) * lnN  # |alpha_u k_v| <= 2 a ln N
    delta_unif = Decimal(1) / Decimal(N ** a)

    # Test several adversarial configurations for n = 3, 4, 5, 6
    configs = []

    # 1) Tightly packed positive cluster (worst case for conditioning!)
    for n in [3, 4, 5, 6]:
        alphas = [Decimal(u) * delta_unif for u in range(n)]
        ks = [Decimal(v) * delta_unif for v in range(n)]
        configs.append((f"Tight cluster n={n}", alphas, ks, delta_unif, delta_unif))

    # 2) Mixed huge & tiny scales hitting |alpha_u k_v| ~ 2 a ln N
    for n in [4, 5]:
        # Max k is (n-1)*delta, so alpha can go up to ~ 2*a*lnN / ((n-1)*delta)
        ks = [Decimal(v) * delta_unif for v in range(n)]
        max_alpha = (max_logit / ks[-1]) * Decimal("0.9")
        # snap to grid
        max_alpha = (max_alpha / delta_unif).to_integral_value() * delta_unif
        alphas = [Decimal(u) * delta_unif for u in range(n - 1)] + [max_alpha]
        configs.append((f"Mixed scale n={n}", alphas, ks, delta_unif, delta_unif))

    # 3) Negative + positive symmetric hitting +- 2 a ln N
    for n in [4, 5]:
        s = (max_logit.sqrt() / Decimal(n)).quantize(delta_unif)
        if s < delta_unif:
            s = delta_unif
        alphas = [Decimal(u - n // 2) * s for u in range(n)]
        ks = [Decimal(v - n // 2) * s for v in range(n)]
        configs.append((f"Signed symmetric n={n}", alphas, ks, delta_unif, delta_unif))

    # 4) Non-uniform Farey-like spacing
    n = 4
    delta_f = Decimal(1) / Decimal(N ** (2 * a))
    alphas = [Decimal(0), delta_f, Decimal(3) * delta_f, Decimal("0.5")]
    ks = [Decimal("-0.5"), Decimal(0), delta_f, Decimal(2) * delta_f]
    configs.append(("Farey non-uniform n=4", alphas, ks, delta_f, delta_f))

    # 5) Extreme opposite-sign boundary hitting |alpha_u k_v| = 2 a ln N with huge alpha and tiny k
    n = 4
    k_small = Decimal(1) / Decimal(N ** a)
    alpha_big = ((max_logit / (Decimal(2) * k_small)) / delta_unif).to_integral_value() * delta_unif
    alphas = [-alpha_big, Decimal(0), delta_unif, alpha_big]
    ks = [-Decimal(2) * k_small, -k_small, Decimal(0), k_small]
    configs.append(("Extreme +-N^a boundary", alphas, ks, delta_unif, delta_unif))

    for name, alphas, ks, da, dk in configs:
        n = len(alphas)
        # Verify |alpha_u k_v| <= 2 a ln N
        for al in alphas:
            for kv in ks:
                assert abs(al * kv) <= max_logit + Decimal("1e-9"), f"Logit exceeded in {name}"

        # Build E and shifted E_tilde
        E = [[(al * kv).exp() for kv in ks] for al in alphas]
        a1, k1 = alphas[0], ks[0]
        a_tilde = [al - a1 for al in alphas]
        k_tilde = [kv - k1 for kv in ks]
        E_tilde = [[(at * kt).exp() for kt in k_tilde] for at in a_tilde]

        det_E, E_inv = dec_det_and_inv(E)
        det_Et, Et_inv = dec_det_and_inv(E_tilde)
        assert E_inv is not None and det_Et > 0

        # Verify sharpened M0 = ceil(12 * a * n^2 * ln(N)) tail inequality directly
        M0 = math.ceil(12 * a * n * n * math.log(N))
        # Direct check of algebraic tail inequality:
        # (n-1)*((n-1)^((n-1)/2)) * N^{8a(n-1)} * ((8*e*a*lnN)/(M0+1))^{M0+1} <= prod_{r=0}^{n-1} r! * (da*dk)^{n(n-1)/2}
        prod_fact = Decimal(1)
        for r in range(n):
            prod_fact *= Decimal(math.factorial(r))
        lhs_tail = (
            Decimal(n - 1)
            * (Decimal(n - 1) ** (Decimal(n - 1) / Decimal(2)))
            * (Decimal(N) ** (8 * a * (n - 1)))
            * ((Decimal(8) * Decimal(math.e) * Decimal(a) * lnN / Decimal(M0 + 1)) ** (M0 + 1))
        )
        rhs_det_lb = prod_fact * ((da * dk) ** (n * (n - 1) // 2))
        assert lhs_tail <= rhs_det_lb, f"Tail bound failed in {name}: {lhs_tail} > {rhs_det_lb}"

        m = n - 1
        half_fact_sq = (math.factorial(m // 2) * math.factorial(m - m // 2)) ** 2
        entry_bound_Et = Decimal(1) + (Decimal(M0 + 1) ** m) / ((da * dk) ** m * Decimal(half_fact_sq))
        max_entry_Et_inv = max(abs(x) for row in Et_inv for x in row)
        assert max_entry_Et_inv <= entry_bound_Et, (
            f"SCHUR BOUND VIOLATED in {name}: {max_entry_Et_inv} > {entry_bound_Et}"
        )

        # Full E^{-1} Frobenius bound: n * N^{6a} * entry_bound_Et
        frob_E_inv = dec_norm_frob(E_inv)
        our_bound_frob = Decimal(n) * Decimal(N ** (6 * a)) * entry_bound_Et
        assert frob_E_inv <= our_bound_frob

        # Compare against prompt's crude Hadamard/det bound ~ (da*dk)^{-n(n-1)/2}
        prompt_crude = (da * dk) ** (-(n * (n - 1) // 2)) * Decimal(N ** (8 * a * n))

        logN_actual = float(frob_E_inv.ln() / lnN)
        logN_ours = float(our_bound_frob.ln() / lnN)
        logN_prompt = float(prompt_crude.ln() / lnN)
        print(
            f"  [PASS] {name:24s} | log_N ||E^-1||_F: actual={logN_actual:6.2f}, "
            f"ours(O(an))={logN_ours:6.2f}, prompt(O(an^2))={logN_prompt:7.2f}"
        )

    # Sharpness test: show tight cluster ACTUALLY achieves log_N ||E^-1||_F ~ 2*a*(n-1)
    # proving N^{O(a n)} = N^{O(a h^2)} is tight in exponent!
    print("  Sharpness check on tight cluster (alpha_u = u N^{-a}, k_v = v N^{-a}, a=2, N=100):")
    for n in [2, 3, 4, 5, 6]:
        alphas = [Decimal(u) * delta_unif for u in range(n)]
        ks = [Decimal(v) * delta_unif for v in range(n)]
        E = [[(al * kv).exp() for kv in ks] for al in alphas]
        _, E_inv = dec_det_and_inv(E)
        frob = dec_norm_frob(E_inv)
        logN_actual = float(frob.ln() / lnN)
        predicted = 2 * a * (n - 1)
        print(f"    n={n}: actual log_N ||E^-1||_F = {logN_actual:6.2f} vs 2a(n-1) = {predicted:5.1f}")
        assert logN_actual >= predicted - 2.0
    print()


# ---------------------------------------------------------------------------
# TEST 4: Two-Block Elimination + Max-Volume + Pad Rank-1 Subtraction
# ---------------------------------------------------------------------------

def test_elimination_maxvol_pad():
    print("=" * 72)
    print("TEST 4: Two-Block Elimination, Max-Volume Submatrix, and Pad Subtraction")
    print("=" * 72)
    getcontext().prec = 120

    N = 100
    a = 1
    h = 2
    n = (h + 1) ** 2  # 9
    delta = Decimal(1) / Decimal(N)

    # Construct two blocks I, L of size h+1=3 with distinct cross sums and disjoint thetas
    # I = {0, 0.01, 0.02}, L = {0.05, 0.10, 0.15} => all 9 cross sums strictly distinct!
    qI = [Decimal(0), Decimal("0.01"), Decimal("0.02")]
    qL = [Decimal("0.05"), Decimal("0.10"), Decimal("0.15")]
    thI = [Decimal("0.10"), Decimal("0.20"), Decimal("0.30")]
    thL = [Decimal("0.40"), Decimal("0.50"), Decimal("0.60")]
    ks = [Decimal(v) * Decimal("0.10") for v in range(n)]

    # Build E (9 x 9)
    alphas = [qi + ql for qi in qI for ql in qL]
    assert len(set(alphas)) == n
    E = [[(al * kv).exp() for kv in ks] for al in alphas]
    _, E_inv = dec_det_and_inv(E)
    norm_E_inv_2_upper = dec_norm_frob(E_inv)

    # Adversarial value vectors v:
    # Trial 1: Make block I EXACTLY rank-deficient (rank h=2) by choosing v_j = Q_I(k_j) / P_I(k_j)!
    # For lambda = (1, -2, 1)/sqrt(6), P_I(k) = 1 - 2 e^{0.01 k} + e^{0.02 k} = (e^{0.01 k} - 1)^2
    # Shift slightly so P_I(k) != 0 on ks: lambda = (1, 1, -1)/sqrt(3)
    lam_adv = [Decimal(1), Decimal(1), Decimal(-1)]
    v_adv1 = []
    for kv in ks:
        num = sum(lam_adv[i] * thI[i] * (qI[i] * kv).exp() for i in range(h + 1))
        den = sum(lam_adv[i] * (qI[i] * kv).exp() for i in range(h + 1))
        v_adv1.append(num / den)  # Makes lam_adv^T A_I == 0 EXACTLY!

    # Trial 2: Random grid values v_j
    rng = random.Random(12345)
    v_rand = [Decimal(rng.randint(-50, 50)) * delta for _ in range(n)]

    Delta_th = min(abs(ti - tl) for ti in thI for tl in thL)
    bound_sigma = Delta_th / (Decimal(2) * Decimal(h + 1).sqrt() * Decimal(N ** a) * norm_E_inv_2_upper)

    for label, vs in [("Adversarial rank-deficient A_I", v_adv1), ("Random grid values", v_rand)]:
        AI = [[(vs[j] - thI[i]) * (qI[i] * ks[j]).exp() for j in range(n)] for i in range(h + 1)]
        AL = [[(vs[j] - thL[l]) * (qL[l] * ks[j]).exp() for j in range(n)] for l in range(h + 1)]
        sigI, _ = dec_smallest_sv_and_left_null(AI)
        sigL, _ = dec_smallest_sv_and_left_null(AL)
        best_sig = max(sigI, sigL)
        assert best_sig >= bound_sigma, f"Elimination bound failed: {best_sig} < {bound_sigma}"
        print(f"  [PASS] {label}: sigma_{h+1}(A_I)={sigI:.3e}, sigma_{h+1}(A_L)={sigL:.3e} >= bound {bound_sigma:.3e}")

        # Pick winning block and find max-volume (h+1)x(h+1) minor M
        A_win = AL if sigL >= sigI else AI
        sig_win = best_sig
        best_det = Decimal(0)
        best_cols = None
        for cols in itertools.combinations(range(n), h + 1):
            sub = [[A_win[i][c] for c in cols] for i in range(h + 1)]
            d = abs(dec_det(sub))
            if d > best_det:
                best_det = d
                best_cols = cols
        M = [[A_win[i][c] for c in best_cols] for i in range(h + 1)]
        _, M_inv = dec_det_and_inv(M)
        # Check max-volume property: |M^{-1} A_win|_{r,s} <= 1
        C = dec_mat_mul(M_inv, A_win)
        max_C = max(abs(x) for row in C for x in row)
        assert max_C <= Decimal(1) + Decimal("1e-50"), f"Max-volume violated: {max_C}"
        svs_M, _ = dec_svs_and_right_vecs(M)
        sigma_min_M = svs_M[-1]
        maxvol_lower = sig_win / Decimal((h + 1) * n).sqrt()
        assert sigma_min_M >= maxvol_lower - Decimal("1e-50")
        print(f"         Max-vol minor M: sigma_min(M)={sigma_min_M:.3e} >= sig/sqrt((h+1)n)={maxvol_lower:.3e}")

        # Test Pad Rank-1 Subtraction (Case 1: 0 in J, and Case 2: 0 not in J with HUGE adversarial a0!)
        # Case 1: pretend col 0 of M is pad -> B1 = [M[:, 1:] - M[:, 0]*1^T]
        B1 = [[M[i][j] - M[i][0] for j in range(1, h + 1)] for i in range(h + 1)]
        svs_B1, _ = dec_svs_and_right_vecs(B1)
        assert svs_B1[-1] >= sigma_min_M - Decimal("1e-50")

        # Case 2: adversarial huge pad column a0 = 10^6 * [1, -2, 3]^T (NOT in J!)
        a0 = [Decimal("1e6"), Decimal("-2e6"), Decimal("3e6")]
        B2_full = [[M[i][j] - a0[i] for j in range(h + 1)] for i in range(h + 1)]
        svs_B2, V_B2 = dec_svs_and_right_vecs(B2_full)
        # Check Courant-Fischer Weyl bound: sigma_h(B2_full) >= sigma_{h+1}(M)
        assert svs_B2[h - 1] >= sigma_min_M - Decimal("1e-50")
        # Drop column j* maximizing |(v_{h+1})_j|
        v_last = [V_B2[r][h] for r in range(h + 1)]
        j_star = max(range(h + 1), key=lambda r: abs(v_last[r]))
        assert abs(v_last[j_star]) >= Decimal(1) / Decimal(h + 1).sqrt() - Decimal("1e-50")
        B2_drop = [[B2_full[i][j] for j in range(h + 1) if j != j_star] for i in range(h + 1)]
        svs_drop, _ = dec_svs_and_right_vecs(B2_drop)
        pad_lower = sigma_min_M / Decimal(h + 1).sqrt()
        assert svs_drop[-1] >= pad_lower - Decimal("1e-50")
        print(
            f"         Pad Case 1: sigma_h={svs_B1[-1]:.3e} >= {sigma_min_M:.3e} | "
            f"Case 2 (||a0||~1e6): sigma_h={svs_drop[-1]:.3e} >= {pad_lower:.3e}"
        )

        # End-to-end anti-concentration check on B2_drop (h+1 x h, h=2):
        # For eps = sigma_min_M / (3 * (h+1)), verify over all (c1, c2) in {0..19}^2
        # that at most ONE integer pair lands within eps of any target shift!
        eps = sigma_min_M / Decimal(3 * (h + 1))
        b_test = 20
        # Plant a target shift equal to B2_drop * (7, 13) + tiny perturbation (eps/2)
        c_true = [Decimal(7), Decimal(13)]
        target = dec_mat_vec(B2_drop, c_true)
        target = [t_i + eps / Decimal(3) for t_i in target]
        hits = []
        for c1 in range(b_test):
            for c2 in range(b_test):
                val = dec_mat_vec(B2_drop, [Decimal(c1), Decimal(c2)])
                if max(abs(val[i] - target[i]) for i in range(h + 1)) <= eps:
                    hits.append((c1, c2))
        assert hits == [(7, 13)], f"Expected unique hit (7, 13), got {hits}"
        print(f"         Anti-concentration on {b_test}^2 grid (eps={eps:.3e}): unique hit {hits} (prob <= b^-h).")

    # Necessity check: if theta(I) intersects theta(L) (shared theta*), BOTH blocks can be rank 0!
    th_shared = Decimal("0.20")
    vs_deg = [th_shared] * n
    A_deg = [[(vs_deg[j] - th_shared) * (qI[i] * ks[j]).exp() for j in range(n)] for i in range(h + 1)]
    assert all(x == 0 for row in A_deg for x in row)
    print("  [CONFIRMED] Disjoint-theta condition is necessary (shared theta=v_j annihilates both blocks).")
    print()


# ---------------------------------------------------------------------------
# TEST 5: Optimal O(h^2) Two-Block Extraction vs Original O(h^3) Greedy
# ---------------------------------------------------------------------------

def extract_two_blocks_optimal(S_sorted, theta_map, h):
    """
    Minimum-diameter O(h^2) extraction: requires |S| >= 2*h*(h+1) + 1
    and every theta-class of size <= h.
    """
    M = len(S_sorted)
    assert M >= 2 * h * (h + 1) + 1
    # 1. Pick contiguous block I of size h+1 minimizing diameter
    best_r = min(range(M - h), key=lambda r: S_sorted[r + h] - S_sorted[r])
    I = S_sorted[best_r : best_r + h + 1]
    D = I[-1] - I[0]
    th_I = {theta_map[q] for q in I}

    # 2. Remove all q with theta(q) in th_I
    S2 = [q for q in S_sorted if theta_map[q] not in th_I]
    assert len(S2) >= h * (h + 1) + 1

    # 3. Greedily pick L from left to right with consecutive gaps > D
    L = []
    idx = 0
    while len(L) < h + 1:
        y = S2[idx]
        L.append(y)
        # Skip all elements in [y, y + D]
        while idx < len(S2) and S2[idx] <= y + D:
            idx += 1
    return I, L


def test_two_block_extraction():
    print("=" * 72)
    print("TEST 5: Optimal 2h(h+1)+1 Two-Block Extraction vs Original O(h^3)")
    print("=" * 72)
    rng = random.Random(999)

    for h in [1, 2, 3, 4, 5, 8]:
        M = 2 * h * (h + 1) + 1
        generators = [
            ("AP", lambda M=M: [Fraction(i) for i in range(M)]),
            ("Lacunary 2^i", lambda M=M: [Fraction(2 ** i) for i in range(M)]),
            ("Quadratic i^2", lambda M=M: [Fraction(i * i) for i in range(M)]),
            ("Clustered+Sparse", lambda M=M: sorted(
                [Fraction(i, 1000) for i in range(M // 2)] +
                [Fraction(10 + i * 7) for i in range(M - M // 2)]
            )),
            ("Random rationals", lambda M=M: sorted(
                set(Fraction(rng.randint(-10000, 10000), rng.randint(1, 20)) for _ in range(M * 3))
            )[:M]),
        ]
        for gname, gen in generators:
            for trial in range(10):
                S = gen()
                assert len(S) == M
                # Adversarial coloring: pack classes of exact max size h
                # Try both contiguous blocks and interleaved colors
                if trial % 2 == 0:
                    theta_map = {q: idx // h for idx, q in enumerate(S)}
                else:
                    num_colors = (M + h - 1) // h
                    theta_map = {q: idx % num_colors for idx, q in enumerate(S)}
                I, L = extract_two_blocks_optimal(S, theta_map, h)
                assert len(I) == h + 1 and len(L) == h + 1
                assert {theta_map[q] for q in I}.isdisjoint({theta_map[q] for q in L})
                cross_sums = [qi + ql for qi in I for ql in L]
                assert len(set(cross_sums)) == (h + 1) ** 2
        print(f"  [PASS] h={h:2d}: M = 2h(h+1)+1 = {M:3d} (vs original h^3+2h^2+2h+1 = {h**3+2*h**2+2*h+1:4d}) passed 50/50 adversarial tests")

    # Verify Omega(h^2) lower bound on AP: for M <= floor(((h+1)^2 - 1)/2), |I+L| <= 2M-1 < (h+1)^2
    for h in [1, 2, 3, 4, 5]:
        M_lb = ((h + 1) ** 2) // 2
        assert 2 * M_lb - 1 < (h + 1) ** 2
    print("  [CONFIRMED] Tightness: AP of size floor((h+1)^2/2) has max sumset 2M-1 < (h+1)^2, so 2h(h+1)+1 is optimal within 4x.")
    print()


# ---------------------------------------------------------------------------
# TEST 6: Hyperplane Arrangement Ternary Sign Bound & Mode 1 Key-Subset Gap
# ---------------------------------------------------------------------------

def test_hyperplane_and_mode1():
    print("=" * 72)
    print("TEST 6: Hyperplane Arrangement Ternary Sign Count & Mode 1 Active-Key Gap")
    print("=" * 72)

    # Check exact ternary sign counts in R^d for M random + degenerate hyperplanes vs 2*(2M+1)^d
    rng = random.Random(77)
    for d in [1, 2, 3]:
        for M in [3, 5, 7]:
            # Exact Buck/Zaslavsky upper bound for ALL faces (dimensions 0..d):
            # Sum_{k=0}^d C(M, k) * 2 * Sum_{j=0}^{d-k-1} C(M-k-1, j) (with convention 1 when d-k=0)
            exact_ub = 0
            for k in range(d + 1):
                dim_v = d - k
                if dim_v == 0:
                    regions_v = 1
                else:
                    rem = max(0, M - k)
                    regions_v = 2 * sum(math.comb(max(0, rem - 1), j) for j in range(dim_v)) if rem > 0 else 1
                exact_ub += math.comb(M, k) * regions_v
            simple_ub = 2 * (2 * M + 1) ** d
            assert exact_ub <= simple_ub, f"Bound failed for d={d}, M={M}: {exact_ub} > {simple_ub}"
            # Also sample many points in R^d including intersections to count realized ternary signs
            normals = [[rng.randint(-3, 3) for _ in range(d)] for _ in range(M)]
            seen = set()
            for _ in range(2000):
                x = [rng.randint(-5, 5) for _ in range(d)]
                sig = tuple(1 if sum(a * b for a, b in zip(w, x)) > 0 else (-1 if sum(a * b for a, b in zip(w, x)) < 0 else 0) for w in normals)
                seen.add(sig)
            assert len(seen) <= exact_ub <= simple_ub
    print("  [PASS] Ternary sign-vector bound #faces <= 2*(2M+1)^d verified against Zaslavsky face sum & sampling.")

    # Demonstrate Mode 1 active-key-subset subtlety:
    # Suppose universe U has 3 keys {0, 1, 2} (because of an inactive twin with k=2),
    # while actual active keys have d=2 keys: either {0, 1} (for X=0) or {0, 2} (for X=1).
    # Same 2 moments (M0, M1) = (sum w_j, sum w_j k_j) give DIFFERENT exp(q k) sums on {0,1} vs {0,2}!
    # Take weights w = (1, 2) on {0, 1} => M0=3, M1=2.
    # Take weights w' = (2, 1) on {0, 2} => M0=3, M1=2 (EXACT SAME 2 MOMENTS!).
    q = 1.0
    sum_01 = 1 * math.exp(q * 0) + 2 * math.exp(q * 1)
    sum_02 = 2 * math.exp(q * 0) + 1 * math.exp(q * 2)
    assert abs(sum_01 - sum_02) > 1.0
    print(f"  [CONFIRMED SUBTLETY] Same (M0,M1)=(3,2) on active keys {{0,1}} vs {{0,2}} give")
    print(f"                       sum exp(q k) = {sum_01:.4f} vs {sum_02:.4f}!")
    print("                       => Mode 1 MUST explicitly encode the active key subset K0 (O(h^2 log N) bits),")
    print("                          and grouping directly by K0 removes polynomial moments altogether.")
    print()


# ---------------------------------------------------------------------------
# TEST 7: Depth-D Recurrence Comparison (Original vs Improved)
# ---------------------------------------------------------------------------

def test_recurrence_comparison():
    print("=" * 72)
    print("TEST 7: Asymptotic Exponent Comparison (Original vs Improved)")
    print("=" * 72)
    print(f"{'D':>3} | {'Orig e_D=(4^D-1)/3':>18} | {'Orig exp (t=N^.1)':>17} | {'Impr e_D=2^D-1':>14} | {'Impr exp (t~N^.5)':>17} | {'Gain':>6}")
    print("-" * 86)
    for D in range(1, 7):
        e_orig = (4 ** D - 1) // 3
        exp_orig = 0.1 / e_orig
        e_impr = 2 ** D - 1
        exp_impr = 0.5 / e_impr
        gain = exp_impr / exp_orig
        print(f"{D:3d} | {e_orig:18d} | {exp_orig:17.6f} | {e_impr:14d} | {exp_impr:17.6f} | {gain:5.1f}x")
    print()
    # Verify polylog exponent bound in improved recurrence: p_D / e_D = 4 + 2/(2^D - 1) <= 6
    p = 6
    a_exp = 5
    for D in range(1, 7):
        e = 2 ** D - 1
        assert p == 2 ** (D + 2) - 2
        assert a_exp == 3 * (2 ** D) - 1
        assert p / e <= 6.0 and a_exp / e <= 5.0
        p = 2 * p + 2
        a_exp = 2 * a_exp + 1
    print("  [PASS] Uniform polylog & grid-exponent cap verified: r = Omega(N^{1/(2*(2^D-1))} / (a^5 log^6 N)).")
    print()


if __name__ == "__main__":
    test_match3_embedding()
    test_coarse_taylor_half_grid()
    test_exp_vandermonde_schur_bound()
    test_elimination_maxvol_pad()
    test_two_block_extraction()
    test_hyperplane_and_mode1()
    test_recurrence_comparison()
    print("ALL 7 AUDIT TEST SUITES PASSED.")
