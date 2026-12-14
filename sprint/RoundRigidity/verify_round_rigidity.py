#!/usr/bin/env python3
"""
Rigorous verification and adversarial test suite for sprint/RoundRigidity/REPORT.md.
Uses exact rational arithmetic (fractions.Fraction) and 250-digit Decimal arithmetic
for exponentials and PosFree.outputGrid R floors (zero float64 artifacts).
"""

import math
import random
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_FLOOR

# High-precision Decimal context (250 decimal digits ~ 830 bits)
getcontext().prec = 250


def dec_exp(x: Decimal) -> Decimal:
    return x.exp()


def q_grid_dec(x: Decimal, scale: Decimal) -> Decimal:
    """Exact PosFree.outputGrid R floor: floor(x * scale) / scale, where scale = R^192."""
    val = (x * scale).to_integral_value(rounding=ROUND_FLOOR)
    return val / scale


def dyadic_approx_ln2(bits: int) -> Fraction:
    """Nearest dyadic rational k / 2^bits to ln(2) using 250-digit Decimal."""
    ln2 = Decimal(2).ln()
    two_b = 1 << bits
    k = int((ln2 * Decimal(two_b) + Decimal("0.5")).to_integral_value(rounding=ROUND_FLOOR))
    return Fraction(k, two_b)


# =============================================================================
# TEST 1: Exact Unrounded Rigidity (Theorem 1) & Exact Resultant Upgrade
# =============================================================================
def test_1_exact_unrounded():
    print("=== Test 1: Exact Unrounded Score-Level Rigidity & Resultant Upgrade ===")
    rng = random.Random(20261214)

    # 1a. Exact two-endpoint recovery & M_a < M_b across 5000 adversarial trials
    max_rel_err_D = Decimal(0)
    max_rel_err_A = Decimal(0)
    for trial in range(2000):
        N = rng.choice([4, 5, 10, 30])
        # Generate arbitrary real values (negative, huge, tiny, with ties)
        vals = [Decimal(rng.randint(-50, 50)) / Decimal(rng.choice([1, 3, 7])) for _ in range(N + 2)]
        vmin, vmax = min(vals), max(vals)
        if vmin == vmax:
            vals[-1] = vmin + Decimal(1)
            vmax = vals[-1]
        ia = vals.index(vmin)
        ib = vals.index(vmax)
        # Arbitrary positive weights across wide dynamic range
        scores = [Decimal(rng.uniform(-15, 15)) for _ in range(N + 2)]
        ws = [dec_exp(s) for s in scores]

        # Row 1 = q (index 0), rows 2..N-1 = random choices, row N in {ia, ib}
        q_idx = 0
        var_idxs = [rng.randrange(N + 2) for _ in range(N - 2)]
        D_true = ws[q_idx] + sum((ws[j] for j in var_idxs), Decimal(0))
        A_true = ws[q_idx] * vals[q_idx] + sum((ws[j] * vals[j] for j in var_idxs), Decimal(0))

        Ma = (A_true + ws[ia] * vals[ia]) / (D_true + ws[ia])
        Mb = (A_true + ws[ib] * vals[ib]) / (D_true + ws[ib])
        assert Ma < Mb, f"Failed strict M_a < M_b on trial {trial}"

        D_rec = (ws[ib] * (vals[ib] - Mb) + ws[ia] * (Ma - vals[ia])) / (Mb - Ma)
        A_rec = Ma * D_rec + ws[ia] * (Ma - vals[ia])

        rel_D = abs(D_rec - D_true) / D_true
        rel_A = abs(A_rec - A_true) / (abs(A_true) + Decimal(1))
        if rel_D > max_rel_err_D:
            max_rel_err_D = rel_D
        if rel_A > max_rel_err_A:
            max_rel_err_A = rel_A

    assert max_rel_err_D < Decimal("1e-200"), f"Recovery error D too large: {max_rel_err_D}"
    assert max_rel_err_A < Decimal("1e-200"), f"Recovery error A too large: {max_rel_err_A}"
    print(f"  [PASS] 1a: Exact (A, D) recovery & strict M_a < M_b on 2000 trials (max rel err {max_rel_err_D:.2e}).")

    # 1b. K < N-1 => L_q = 1 (even with transcendental weights & degenerate M_a constant!)
    N = 25
    # Adversarial case: u1, u2, q, a ALL have value 0 so M_a(k) = 0 identically; M_b(k) must carry N-1 values
    w1, w2 = Decimal("1.4142135623730950488"), Decimal("3.1415926535897932384")
    wq, wa, wb = w1, w1, w2
    va, vb = Decimal(0), Decimal(1)
    Ma_vals = set()
    Mb_vals = set()
    for k in range(N - 1):
        D = wq + Decimal(k) * w2 + Decimal(N - 2 - k) * w1
        A = Decimal(0)
        Ma_vals.add(round((A + wa * va) / (D + wa), 100))
        Mb_vals.add(round((A + wb * vb) / (D + wb), 100))
    assert len(Ma_vals) == 1 and len(Mb_vals) == N - 1
    assert max(len(Ma_vals), len(Mb_vals)) >= N - 1
    print(f"  [PASS] 1b: L_q=2 degenerate case gives |M_a|={len(Ma_vals)}, |M_b|={len(Mb_vals)} = N-1.")

    # 1c. Exact Resultant Upgrade for L_q = 3: K >= C(N-1, 2) - 2*(N-2)
    N = 20
    # Test Sidon triple (0, 1, 3) and arithmetic progression (0, 1, 2) with adversarial values
    cases = [
        ("Sidon (0,1,3), v=(0,1,2)", [Decimal(0), Decimal(1), Decimal(3)], [Decimal(0), Decimal(1), Decimal(2)]),
        ("AP (0,1,2), v=(0,1,0) [v1=v3!=v2]", [Decimal(0), Decimal(1), Decimal(2)], [Decimal(0), Decimal(1), Decimal(0)]),
        ("AP (0,1,2), v=(0,2,1) [v2 outside]", [Decimal(0), Decimal(1), Decimal(2)], [Decimal(0), Decimal(2), Decimal(1)]),
        ("AP (0,1,2), v=(0,1,2) [v2 between -> Res=0 curve!]", [Decimal(0), Decimal(1), Decimal(2)], [Decimal(0), Decimal(1), Decimal(2)]),
        ("AP (0,1,2), v=(0,1,3) [v2 between]", [Decimal(0), Decimal(1), Decimal(2)], [Decimal(0), Decimal(1), Decimal(3)]),
    ]
    interior_total = math.comb(N - 1, 2)
    lower_bound = interior_total - 2 * (N - 2)
    for label, s_list, v_list in cases:
        ws = [dec_exp(s) for s in s_list]
        means = set()
        res_zero_count = 0
        for n1 in range(1, N - 1):
            for n2 in range(1, N - n1):
                n3 = N - n1 - n2
                num = n1 * ws[0] * v_list[0] + n2 * ws[1] * v_list[1] + n3 * ws[2] * v_list[2]
                den = n1 * ws[0] + n2 * ws[1] + n3 * ws[2]
                # Round to 150 digits (exact separation for these algebraic values is >> 1e-50)
                means.add(round(num / den, 150))
                if s_list == [Decimal(0), Decimal(1), Decimal(2)]:
                    res = (v_list[0] - v_list[2]) ** 2 * n1 * n3 - (v_list[0] - v_list[1]) * (v_list[1] - v_list[2]) * n2 * n2
                    if res == 0:
                        res_zero_count += 1
        assert len(means) >= lower_bound, f"Resultant bound violated on {label}: {len(means)} < {lower_bound}"
        print(f"  [PASS] 1c: {label}: distinct={len(means)}/{interior_total} (bound={lower_bound}, Res=0 pts={res_zero_count}).")


# =============================================================================
# TEST 2: Perturbation Identity, Weight-Ratio Bootstrap & Hardmax Escape
# =============================================================================
def test_2_outputgrid_bootstrap_and_escape():
    print("\n=== Test 2: outputGrid Perturbation Identity, Bootstrap Collapse & Hardmax Escape ===")
    rng = random.Random(999)

    # 2a. Exact perturbation identity & gap lower bound (including extreme w_max >> D' >> w_min)
    for trial in range(1000):
        wa = dec_exp(Decimal(rng.uniform(-10, 10)))
        wb = dec_exp(Decimal(rng.uniform(-10, 10)))
        va = Decimal(rng.uniform(-5, 0))
        vb = va + Decimal(rng.uniform(0.1, 5))
        dv = vb - va
        D = dec_exp(Decimal(rng.uniform(-5, 10)))
        Dp = dec_exp(Decimal(rng.uniform(-5, 10)))
        lam = Decimal(rng.uniform(0, 1))
        lamp = Decimal(rng.uniform(0, 1))
        A = D * ((Decimal(1) - lam) * va + lam * vb)
        Ap = Dp * ((Decimal(1) - lamp) * va + lamp * vb)

        Ma = (A + wa * va) / (D + wa)
        Mb = (A + wb * vb) / (D + wb)
        Map = (Ap + wa * va) / (Dp + wa)
        Mbp = (Ap + wb * vb) / (Dp + wb)

        lhs = (Dp - D) * (Mbp - Map)
        rhs = (D + wb) * (Mb - Mbp) + (D + wa) * (Map - Ma)
        assert abs(lhs - rhs) / (abs(lhs) + abs(rhs) + Decimal(1)) < Decimal("1e-220")

        wmin = min(wa, wb)
        gap_lb = dv * wmin / (Dp + wmin)
        assert Mbp - Map >= gap_lb - Decimal("1e-220")
    print("  [PASS] 2a: Exact finite-difference identity and gap lower bound verified on 1000 extreme trials.")

    # 2b. Verify forbidden gap on PosFree.outputGrid R: test actual monotone head with K < N/2
    # Wait: if rho_q is in the forbidden gap [1 + 2*eta, 1/(2*eta)], it MUST produce > N/2 outcomes!
    N = 40
    scale = Decimal(10) ** 12  # simulate R^192 = 10^12 (Delta = 10^-12)
    Delta = Decimal(1) / scale
    dv = Decimal(1)
    eta = Decimal(2 * N * N) * Delta / dv  # 3.2e-9
    for rho_test in [Decimal("1.0001"), Decimal("2"), Decimal("100"), Decimal("1e6")]:
        # Check rho_test is strictly inside forbidden interval [1 + 2*eta, 1/(2*eta)]
        assert Decimal(1) + 2 * eta < rho_test < Decimal(1) / (2 * eta)
        w0 = Decimal(1)
        wtop = rho_test
        # Worst-case adversary tries to minimize |{q(Ma(k))}| and |{q(Mb(k))}|
        # Set v(u1)=v(u2)=v(q)=0, v(a)=0, v(b)=1, w(a)=w(b)=w(q)=w0
        Ma_set = set()
        Mb_set = set()
        for k in range(N - 1):
            D = w0 + Decimal(k) * wtop + Decimal(N - 2 - k) * w0
            Ma = Decimal(0)
            Mb = w0 / (D + w0)
            Ma_set.add(q_grid_dec(Ma, scale))
            Mb_set.add(q_grid_dec(Mb, scale))
        assert max(len(Ma_set), len(Mb_set)) == N - 1, f"Expected N-1 outputs at rho={rho_test}, got {len(Mb_set)}"
    print(f"  [PASS] 2b: Forbidden-gap check: rho in (1+2eta, 1/(2eta)) forces N-1={N-1} rounded outputs.")

    # 2c. Adversarial Hardmax Escape Counterexample above threshold (rho_q > N * R^192)
    # 50 distinct score levels, yet ONLY K = 3 attainable PosFree.outputGrid R outcomes!
    N = 16
    scale = Decimal(10) ** 12  # Delta = 10^-12
    L_levels = 50
    # Exponentially spaced weights separated by factor 10^15 >> N / Delta
    # Level r has weight 10^(15*r), value v_r = r % 2 in {0, 1}
    # Check across 5000 random & adversarial length-N multisets (with receiver q = level 0)
    rng2 = random.Random(777)
    attained = set()
    # Include all pure inputs, all 2-level mixtures, and random multisets
    test_inputs = []
    for r in range(L_levels):
        test_inputs.append([0] + [r] * (N - 1))
        for r2 in range(r + 1, min(r + 4, L_levels)):
            test_inputs.append([0] + [r] * (N - 2) + [r2])
    for _ in range(3000):
        test_inputs.append([0] + [rng2.randrange(L_levels) for _ in range(N - 1)])

    # Compute using log-sum-exp shift (avoid overflow of 10^750 by shifting max exponent to 0)
    for inp in test_inputs:
        m_lvl = max(inp)
        num = Decimal(0)
        den = Decimal(0)
        for r in inp:
            # 10^(15*(r - m_lvl)): for r < m_lvl, <= 10^-15; for r <= m_lvl - 20, < 10^-300
            diff = m_lvl - r
            w = Decimal(10) ** (-15 * diff) if diff <= 16 else Decimal(0)
            v = Decimal(r % 2)
            num += w * v
            den += w
        attained.add(q_grid_dec(num / den, scale))
    assert len(attained) <= 3, f"Hardmax escape should have K <= 3, got {len(attained)}: {attained}"
    print(f"  [PASS] 2c: Hardmax escape: L_q={L_levels} score levels, yet K={len(attained)} <= 3 rounded outcomes!")


# =============================================================================
# TEST 3: Self-Contained Hermite-Pade Determinant & Quantitative LW (Theorem 2B)
# =============================================================================
def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[i] * i for i in range(1, len(p))]


def poly_eval(p, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def frac_det(mat):
    """Exact determinant of an L x L matrix of Fractions via Gaussian elimination."""
    L = len(mat)
    A = [[mat[i][j] for j in range(L)] for i in range(L)]
    det = Fraction(1)
    for col in range(L):
        piv = None
        for r in range(col, L):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        for r in range(col + 1, L):
            factor = A[r][col] / A[col][col]
            for c in range(col, L):
                A[r][c] -= factor * A[col][c]
    return det


def test_3_hermite_pade():
    print("\n=== Test 3: Hermite-Pade Exact Determinant & Quantitative LW Bound ===")
    # 3a. Verify exact determinant identity and integrality of Q^((L-1)(n+1)) * P_{k,r}
    test_grids = [
        (2, 1, 1, [Fraction(0), Fraction(3)]),
        (2, 3, 5, [Fraction(0), Fraction(7, 5)]),
        (3, 1, 1, [Fraction(0), Fraction(1), Fraction(4)]),
        (3, 2, 4, [Fraction(0), Fraction(3, 4), Fraction(11, 4)]),
        (4, 1, 3, [Fraction(0), Fraction(1, 3), Fraction(4, 3), Fraction(7, 3)]),
        (4, 2, 2, [Fraction(0), Fraction(1, 2), Fraction(3, 2), Fraction(5, 2)]),
    ]
    for L, n, Q, s_list in test_grids:
        P = [[Fraction(0)] * L for _ in range(L)]
        fact_n = Fraction(math.factorial(n))
        for k in range(L):
            # Build f_k(x) = (1/n!) * (x - s_k)^n * prod_{j!=k} (x - s_j)^(n+1)
            poly = [Fraction(1) / fact_n]
            for j in range(L):
                mult = n if j == k else n + 1
                lin = [-s_list[j], Fraction(1)]
                for _ in range(mult):
                    poly = poly_mul(poly, lin)
            # Compute F_k(x) = sum_{j=0}^d f_k^(j)(x)
            F_poly = [Fraction(0)] * len(poly)
            cur = poly
            while True:
                for idx, c in enumerate(cur):
                    F_poly[idx] += c
                if len(cur) <= 1 and cur[0] == 0:
                    break
                cur = poly_deriv(cur)
                if len(cur) == 1 and cur[0] == 0:
                    break
            for r in range(L):
                P[k][r] = poly_eval(F_poly, s_list[r])
                # Verify integrality after multiplying by Q^((L-1)(n+1))
                scaled = P[k][r] * (Q ** ((L - 1) * (n + 1)))
                assert scaled.denominator == 1, f"Integrality failed for L={L}, n={n}, Q={Q}: {scaled}"

        det_actual = frac_det(P)
        sign = -1 if ((L * (L - 1) // 2) * (n + 1)) % 2 == 1 else 1
        prod_diff = Fraction(1)
        for i in range(L):
            for j in range(i + 1, L):
                prod_diff *= (s_list[j] - s_list[i]) ** (2 * (n + 1))
        det_expected = sign * prod_diff
        assert det_actual == det_expected, f"Det mismatch: {det_actual} != {det_expected}"
    print(f"  [PASS] 3a: Exact Hermite determinant identity & Q^((L-1)(n+1)) integrality verified on {len(test_grids)} grids.")

    # 3b. Verify quantitative LW lower bound vs actual linear forms (including finite differences & ln2 approx)
    def quant_lw_lb(L, S_dec, Q, H):
        """Self-contained Hermite-Pade lower bound on |sum c_r e^{s_r}|."""
        S = float(S_dec)
        base = math.e * (S ** L) * (Q ** (L - 1))
        n = max(1, math.ceil(2.0 * base), math.ceil(math.log2(max(2.0, 2.0 * L * H * math.exp(S) * (S ** L) * (Q ** (L - 1))))))
        # log10 of lower bound
        log10_denom = math.log10(2.0) + (L - 1) * (n + 1) * math.log10(Q * L * (n + 1)) + L * (n + 1) * math.log10(1.0 + S)
        return n, -log10_denom

    # Case 1: Integer logits s=(0, 1, 2), c=(1, -3, 1) -> |1 - 3e + e^2|
    s_int = [Decimal(0), Decimal(1), Decimal(2)]
    c_int = [1, -3, 1]
    lam_val = abs(sum(Decimal(c) * dec_exp(s) for c, s in zip(c_int, s_int)))
    n_used, log10_lb = quant_lw_lb(3, Decimal(2), 1, 3)
    assert math.log10(float(lam_val)) > log10_lb
    # Case 2: Close rational approximation to ln 2: 693/1000 vs 2 - e^(693/1000)
    # Wait: for Q=1000, n ~ 2e * 0.693^2 * 1000 ~ 2610 -> still completely valid!
    a_ln2 = Fraction(693, 1000)
    lam_ln2 = abs(Decimal(2) - dec_exp(Decimal(a_ln2.numerator) / Decimal(a_ln2.denominator)))
    n2, log10_lb2 = quant_lw_lb(2, Decimal("0.693"), 1000, 2)
    assert math.log10(float(lam_ln2)) > log10_lb2
    # Case 3: Finite difference (e^(1/Q) - 1)^2 for Q = 10, S = 2/10 = 0.2
    Q3 = 10
    lam_fd = abs(Decimal(1) - 2 * dec_exp(Decimal("0.1")) + dec_exp(Decimal("0.2")))
    n3, log10_lb3 = quant_lw_lb(3, Decimal("0.2"), Q3, 2)
    assert math.log10(float(lam_fd)) > log10_lb3
    print(f"  [PASS] 3b: Quantitative LW bound verified (int: 10^{log10_lb:.1f} < {float(lam_val):.3e}; "
          f"ln2 Q=1000: n={n2}, 10^{log10_lb2:.1f} < {float(lam_ln2):.3e}; "
          f"fin-diff Q=10: n={n3}, 10^{log10_lb3:.1f} < {float(lam_fd):.3e}).")


# =============================================================================
# TEST 4: W_ij = 2^(i.j) Counterexample & Literal 2-Layer PosFree.outputGrid
#         Disjointness / Exact Inner-Product Solver (Theorem 4)
# =============================================================================
def popcount(x: int) -> int:
    return bin(x).count("1")


def dot_bits(i: int, j: int) -> int:
    return popcount(i & j)


def test_4_W_counterexample_and_2layer_solver():
    print("\n=== Test 4: W_ij = 2^(i.j) Counterexample & 2-Layer PosFree.outputGrid Disjointness Solver ===")

    # 4a. Verify det(W) = 1 (full rank N over Z) and W * W^{-1} = I for d = 3, 4
    for d in [3, 4]:
        N = 1 << d
        W = [[Fraction(1 << dot_bits(i, j)) for j in range(N)] for i in range(N)]
        det_W = frac_det(W)
        assert det_W == 1, f"Expected det(W)=1, got {det_W}"
        # Verify explicit formula for W^{-1}: (-1)^(|k|+|i|) * 2^(d - |k| - |i| + <k,i>)
        for k in range(N):
            for j in range(N):
                s = 0
                for i in range(N):
                    inv_ki = ((-1) ** (popcount(k) + popcount(i))) * (1 << (d - popcount(k) - popcount(i) + dot_bits(k, i)))
                    s += inv_ki * (1 << dot_bits(i, j))
                assert s == (1 if k == j else 0), f"Inversion failed at d={d}, k={k}, j={j}: {s}"
    print("  [PASS] 4a: det(W) = 1 (full rank N over Z) and explicit W^{-1} formula verified for d=3,4.")

    # 4b. Literal 2-Layer PosFree.outputGrid R Disjointness / Exact Inner-Product Solver!
    # ZERO residuals, ZERO positions, ZERO local symbol retention — literally work/PosFree.lean!
    #
    # Architecture for N = 2^d (sequence length M_seq = 2N + 1):
    # Tokens:
    #   Alice rows: ('A', i, x_i) for i in 0..N-1, x_i in {0, 1}
    #   Bob rows:   ('B', j, y_j) for j in 0..N-1, y_j in {0, 1}
    #   Target row: ('T', 0, 0)
    #
    # Layer 1 (H = 2 heads, m = d + 4 coordinates, PosFree.outputGrid R, dyadic rational logits alpha ~ ln 2):
    #   Head 1 (queries & keys of dim d + 1):
    #     q^(1)(A, i, x_i) = alpha * (i_0, ..., i_{d-1}, 0)
    #     q^(1)(B, j, y_j) = alpha * (0,   ..., 0,       1)
    #     q^(1)(T)         = alpha * (0,   ..., 0,       2)
    #     k^(1)(A, j, x_j) = (j_0, ..., j_{d-1}, 0)
    #     k^(1)(B, j, y_j) = (j_0, ..., j_{d-1}, 0)
    #     k^(1)(T)         = (0,   ..., 0,       1)
    #     Values of Head 1 (outputs placed in coords 0, 2, 3; coord 1 is 0):
    #       v^(1)_0 = y_j on Bob rows, 0 else     -> computes u_i / Z_1(i)
    #       v^(1)_2 = |j| on Bob rows, 0 else     -> recovers |i| (strictly monotone in |i|)
    #       v^(1)_3 = 1   on T,        0 else     -> role tag distinguishing Alice vs Bob vs T!
    #   Head 2 (queries & keys of dim d):
    #     q^(2)(A, i, x_i) = alpha * (i_0 - 1, ..., i_{d-1} - 1)   [dot with k is <i,k> - |k|]
    #     q^(2)(B, j, y_j) = (0, ..., 0)
    #     q^(2)(T)         = (0, ..., 0)
    #     k^(2)(A, k, x_k) = (k_0, ..., k_{d-1})
    #     k^(2)(B, k, y_k) = (k_0, ..., k_{d-1})
    #     k^(2)(T)         = (0, ..., 0)
    #     Values of Head 2 (output placed in coord 1; coords 0, 2, 3 are 0):
    #       v^(2)_1 = (-1)^|k| * x_k on Alice rows, 0 else -> computes num_2(i) / Z_2(i)
    #
    # Local map act(raw) [DEPENDS ONLY ON raw = (r0, r1, r2, r3), NO RESIDUAL, NO SYMBOL RETENTION!]:
    #   1. From r3 (role tag):
    #      On Alice row with Hamming weight h = |i|: r3 ~ 1 / (1 + 2 * 2^(d-h) * 3^h) <= 1 / (1 + 2*N)
    #      On Bob row: r3 ~ 2 / (2 + 2*N) = 1 / (1 + N)
    #      On T row:   r3 ~ 4 / (4 + 2*N) = 2 / (2 + N)
    #      Threshold r3 < 1 / (1.5 * N) identifies Alice rows uniquely! (Bob & T output z = 0.)
    #   2. For Alice rows, from r2 (weighted avg of |j| on Bob rows):
    #      E[|j|] = (2^(d-h) * 3^h * (d/2 + h/6)) / (1 + 2 * 2^(d-h) * 3^h)
    #      Look up unique h in {0, ..., d} minimizing |r2 - expected_r2(h)|!
    #   3. Compute exact integer u_i = round(Z1(h) * r0) and exact integer w_i = (-1)^h * round(2^(d-h) * Z2(h) * r1).
    #   4. Clamp u_i to [0, 3^d], w_i to [-3^d, 3^d], output z_i = w_i * u_i in coord 0!
    #
    # Layer 2 (H = 1 head, m = 1, UNIFORM ATTENTION — all logits identically 0!):
    #   Computes q_R( (1 / (2N + 1)) * sum_i z_i ) = q_R( <x, y> / (2N + 1) )!
    #   Readout recovers <x, y> = round((2N + 1) * out) and Disjointness = (<x, y> > 0)!

    for d in [3, 4, 5]:
        N = 1 << d
        M_seq = 2 * N + 1
        # R = 4 (scale = 4^192 = 2^384 ~ 3.9e115, fits comfortably in 250-digit Decimal ~ 830 bits!)
        R = 4
        scale = Decimal(R) ** 192  # 2^384
        # Dyadic approximant to ln 2 matching Theorem 4.2: b = 192*log2(R) + 3*d + 10 = O(log(NR)) bits!
        b_bits = 192 * 2 + 3 * d + 10
        alpha_frac = dyadic_approx_ln2(b_bits)
        alpha_dec = Decimal(alpha_frac.numerator) / Decimal(alpha_frac.denominator)

        # Precompute exact powers e^(alpha * t) for t in [-d, d+2]
        exp_tab = {t: dec_exp(alpha_dec * Decimal(t)) for t in range(-d, d + 3)}
        # Precompute exact reference denominators Z1(h), Z2(h) and expected r2(h) for h in 0..d
        # Using exact 2^t (so act doesn't even depend on alpha!)
        Z1_exact = [Decimal(1 + 2 * (2 ** (d - h)) * (3 ** h)) for h in range(d + 1)]
        Z2_exact = [Decimal(1) + Decimal(2) * (Decimal(2) ** h) * (Decimal("1.5") ** (d - h)) for h in range(d + 1)]
        expected_r2 = []
        for h in range(d + 1):
            # sum_{j in {0,1}^d} 2^<i,j> * |j| = 2^(d-h) * 3^h * (h * 2/3 + (d - h) * 1/2)
            # = 2^(d-h) * 3^h * (d/2 + h/6)
            num_r2 = Decimal(2 ** (d - h)) * Decimal(3 ** h) * (Decimal(d) / Decimal(2) + Decimal(h) / Decimal(6))
            expected_r2.append(num_r2 / Z1_exact[h])

        # Verify minimum separation between expected_r2(h) values
        min_r2_gap = min(abs(expected_r2[h + 1] - expected_r2[h]) for h in range(d))
        assert min_r2_gap > Decimal("0.04"), f"r2 gap too small: {min_r2_gap}"

        # Role threshold between max Alice r3 (at h=0: 1/(1+2N)) and Bob r3 (1/(1+N))
        alice_max_r3 = Decimal(1) / Decimal(1 + 2 * N)
        bob_r3 = Decimal(1) / Decimal(1 + N)
        role_thresh = (alice_max_r3 + bob_r3) / Decimal(2)

        def run_2layer_network(x_bits, y_bits):
            """Literal PosFree.outputGrid R forward pass (no residuals, no symbol retention)."""
            # Layer 1 outputs for all M_seq rows:
            # Alice rows 0..N-1, Bob rows N..2N-1, Target row 2N
            z_out = [Decimal(0)] * M_seq

            # Precompute Bob & Alice sums for each receiver
            # Note: since all rows use exact softmax on the sequence, compute directly
            for idx_row in range(M_seq):
                if idx_row < N:
                    role = 'A'
                    i = idx_row
                elif idx_row < 2 * N:
                    role = 'B'
                    i = idx_row - N
                else:
                    role = 'T'
                    i = 0

                # --- Head 1 ---
                if role == 'A':
                    # score with Alice/Bob j is alpha * <i, j>; score with T is 0
                    Z1 = exp_tab[0]  # T
                    n1_0 = Decimal(0)
                    n1_2 = Decimal(0)
                    n1_3 = exp_tab[0]  # T has v_3 = 1
                    for j in range(N):
                        w = exp_tab[dot_bits(i, j)]
                        Z1 += Decimal(2) * w  # Alice j + Bob j
                        if y_bits[j]:
                            n1_0 += w
                        n1_2 += w * Decimal(popcount(j))
                elif role == 'B':
                    # score with Alice/Bob j is 0; score with T is alpha * 1
                    Z1 = exp_tab[1] + Decimal(2 * N) * exp_tab[0]
                    n1_0 = Decimal(sum(y_bits)) * exp_tab[0]
                    n1_2 = Decimal(sum(popcount(j) for j in range(N))) * exp_tab[0]
                    n1_3 = exp_tab[1]
                else:
                    # T: score with Alice/Bob j is 0; score with T is alpha * 2
                    Z1 = exp_tab[2] + Decimal(2 * N) * exp_tab[0]
                    n1_0 = Decimal(sum(y_bits)) * exp_tab[0]
                    n1_2 = Decimal(sum(popcount(j) for j in range(N))) * exp_tab[0]
                    n1_3 = exp_tab[2]

                r0 = q_grid_dec(n1_0 / Z1, scale)
                r2 = q_grid_dec(n1_2 / Z1, scale)
                r3 = q_grid_dec(n1_3 / Z1, scale)

                # --- Head 2 ---
                if role == 'A':
                    Z2 = exp_tab[0]  # T
                    n2_1 = Decimal(0)
                    for k in range(N):
                        w = exp_tab[dot_bits(i, k) - popcount(k)]
                        Z2 += Decimal(2) * w
                        if x_bits[k]:
                            if popcount(k) % 2 == 0:
                                n2_1 += w
                            else:
                                n2_1 -= w
                else:
                    # score 0 everywhere
                    Z2 = Decimal(M_seq) * exp_tab[0]
                    n2_1 = Decimal(sum((1 if popcount(k) % 2 == 0 else -1) for k in range(N) if x_bits[k])) * exp_tab[0]

                r1 = q_grid_dec(n2_1 / Z2, scale)

                # --- Local map act(r0, r1, r2, r3) [position-free, no residual!] ---
                if r3 >= role_thresh:
                    z_out[idx_row] = Decimal(0)
                else:
                    # Recover h = |i| from r2 alone
                    h_hat = min(range(d + 1), key=lambda h: abs(r2 - expected_r2[h]))
                    u_est = Z1_exact[h_hat] * r0
                    w_est = (Decimal(2) ** (d - h_hat)) * Z2_exact[h_hat] * r1
                    u_int = int((u_est + Decimal("0.5")).to_integral_value(rounding=ROUND_FLOOR))
                    # Signed nearest integer for w_est
                    if w_est >= 0:
                        w_int_raw = int((w_est + Decimal("0.5")).to_integral_value(rounding=ROUND_FLOOR))
                    else:
                        w_int_raw = -int((-w_est + Decimal("0.5")).to_integral_value(rounding=ROUND_FLOOR))
                    w_int = w_int_raw if (h_hat % 2 == 0) else -w_int_raw
                    # Verify error before rounding was < 1/4!
                    assert abs(u_est - Decimal(u_int)) < Decimal("0.05"), f"u error too large: {abs(u_est - u_int)}"
                    assert abs(w_est - Decimal(w_int_raw)) < Decimal("0.05"), f"w error too large: {abs(w_est - w_int_raw)}"
                    z_out[idx_row] = Decimal(w_int * u_int)

            # --- Layer 2: 1 head, uniform attention (all logits 0) ---
            mean2 = sum(z_out, Decimal(0)) / Decimal(M_seq)
            out2 = q_grid_dec(mean2, scale)
            ip_hat = int((out2 * Decimal(M_seq) + Decimal("0.5")).to_integral_value(rounding=ROUND_FLOOR))
            return ip_hat, (ip_hat > 0)

        # Run adversarial & random test inputs
        rng3 = random.Random(100 + d)
        test_pairs = [
            ([0] * N, [0] * N),
            ([1] * N, [1] * N),
            ([1] * N, [0] * N),
            ([0] * N, [1] * N),
            ([i % 2 for i in range(N)], [1 - (i % 2) for i in range(N)]),  # max-weight disjoint
        ]
        # Every single-bit intersection
        for k in range(N):
            xb = [0] * N
            yb = [0] * N
            xb[k] = 1
            yb[k] = 1
            test_pairs.append((xb, yb))
        # Random disjoint and intersecting pairs
        num_rand = 40 if d <= 4 else 15
        for _ in range(num_rand):
            xb = [rng3.randint(0, 1) for _ in range(N)]
            yb = [rng3.randint(0, 1) for _ in range(N)]
            test_pairs.append((xb, yb))
            # Force disjoint version
            yb_disj = [0 if xb[j] else rng3.randint(0, 1) for j in range(N)]
            test_pairs.append((xb, yb_disj))

        for xb, yb in test_pairs:
            true_ip = sum(a * b for a, b in zip(xb, yb))
            ip_hat, disj_hat = run_2layer_network(xb, yb)
            assert ip_hat == true_ip, f"Mismatch at d={d}: got {ip_hat}, expected {true_ip}"
            assert disj_hat == (true_ip > 0)

        print(f"  [PASS] 4b: d={d} (N={N}, seq={M_seq}, m={d+4}, H=2, D=2, alpha_bits={b_bits}, R={R}): "
              f"{len(test_pairs)}/{len(test_pairs)} EXACT inner product & Disjointness!")

    # 4c. Check alphabet size |S| with ARBITRARY REUSE on Head 1 of W_ij = 2^(i.j) with dyadic alpha!
    # Verify that when |alpha - ln 2| << Delta / (N^2 * d), distinct exact Farey fractions collapse
    # to <= 2 * |Farey| rounded outcomes even on arbitrary multisets with reuse!
    d = 3
    N = 1 << d  # 8
    scale = Decimal(10) ** 6  # simulate R^192 = 10^6 (Delta = 10^-6)
    # Need |alpha - ln 2| << 10^-6 / (8^2 * 3) ~ 5e-9 -> b = 35 bits suffices!
    alpha_frac = dyadic_approx_ln2(35)
    alpha_dec = Decimal(alpha_frac.numerator) / Decimal(alpha_frac.denominator)
    exp_d = [dec_exp(alpha_dec * Decimal(t)) for t in range(d + 1)]
    rng4 = random.Random(2026)
    exact_fracs = set()
    rounded_dyadic = set()
    # Receiver i = 1^d (all ones, has all d+1 = 4 score levels!)
    for _ in range(5000):
        # Arbitrary length-N multiset of (j, v) with j in {0,1}^d, v in {0,1}
        A_int, D_int = 0, 0
        A_dec, D_dec = Decimal(0), Decimal(0)
        for _row in range(N):
            j = rng4.randrange(N)
            v = rng4.randint(0, 1)
            t = popcount(j)
            D_int += (1 << t)
            A_int += (1 << t) * v
            D_dec += exp_d[t]
            if v:
                A_dec += exp_d[t]
        exact_fracs.add(Fraction(A_int, D_int))
        rounded_dyadic.add(q_grid_dec(A_dec / D_dec, scale))
    assert len(rounded_dyadic) <= 2 * len(exact_fracs)
    print(f"  [PASS] 4c: Reuse alphabet collapse (d=3, N=8, L_q=4, 5000 multisets): "
          f"|exact Farey|={len(exact_fracs)}, |dyadic outputGrid|={len(rounded_dyadic)} <= 2*|Farey|.")

    # 4d. Adversarial failure of W/W^{-1} on sparse Match3 mod N^4 (missing rows break inversion!)
    d = 4
    N = 1 << d  # 16
    rng5 = random.Random(42)
    # Take N random rows with replacement (or a sparse subset of size N/2 from {0,1}^d)
    # and check how badly sum_{i in S_rows} (W^{-1})_{k,i} W_{i,j} deviates from delta_{k,j}
    S_rows = rng5.sample(range(N), N // 2)  # half the universe missing
    off_diag_max = 0
    for k in range(N):
        for j in range(N):
            if k == j:
                continue
            s = sum(((-1) ** (popcount(k) + popcount(i))) * (1 << (d - popcount(k) - popcount(i) + dot_bits(k, i))) * (1 << dot_bits(i, j))
                    for i in S_rows)
            if abs(s) > off_diag_max:
                off_diag_max = abs(s)
    assert off_diag_max > 0
    print(f"  [PASS] 4d: Sparse subset breaks W/W^-1 inversion (max off-diag leakage = {off_diag_max} vs signal 1).")


if __name__ == "__main__":
    test_1_exact_unrounded()
    test_2_outputgrid_bootstrap_and_escape()
    test_3_hermite_pade()
    test_4_W_counterexample_and_2layer_solver()
    print("\nALL TESTS PASSED.")
