"""Comprehensive adversarial and structural stress tests for sprint/rational_depth.md
and its relation to oscillation.md, scalar_depth.md, direct-product.md, and PosFree.lean.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math
import random

getcontext().prec = 150

# =============================================================================
# TEST A: Match3 arithmetic mod N^4 with n = floor(N/8) (both 1-bit and t-block)
# =============================================================================
def test_match3_labels():
    print("=== TEST A: Match3 tag/offset arithmetic mod N^4 with n = floor(N/8) ===")
    for N in [24, 32, 48, 64]:
        n = N // 8
        K = 4 * N * N
        M = N ** 4
        # 1-bit labels (oscillation.md / rational_depth.md Section 4)
        for trial in range(3):
            rng = random.Random(100 + N + trial)
            X = [rng.randint(0, 1) for _ in range(n)]
            A = [((1 if X[i] == 1 else 7) * K + i) % M for i in range(n)]
            B = [(3 * K + n * i + n - 1 - i) % M for i in range(n)]
            T = [(-4 * K - n * i - n + 1) % M for i in range(n)]
            F = (16 * K) % M
            all_syms = A + B + T + [F]
            assert len(set(all_syms)) == 3 * n + 1, f"Collision for N={N}"
            # Check all candidate symbols distinct too
            A0 = [(7 * K + i) % M for i in range(n)]
            A1 = [(1 * K + i) % M for i in range(n)]
            assert len(set(A0 + A1 + B + T + [F])) == 4 * n + 1
            # Check exact Match3 solutions at every target T_i (with reuse allowed!)
            sym_set = set(all_syms)
            for i in range(n):
                found = False
                for u in all_syms:
                    need = (-T[i] - u) % M
                    if need in sym_set:
                        found = True
                        break
                assert found == (X[i] == 1), f"Mismatch at N={N}, i={i}: found={found}, X[i]={X[i]}"
        # t-block labels (rational_depth.md Section 5 / direct-product.md)
        for t in [1, 2, max(1, n // 2)]:
            l = n // t
            P = t * l
            if P == 0:
                continue
            rng = random.Random(200 + N + t)
            X = [rng.randint(0, 1) for _ in range(P)]
            Y = [rng.randint(0, 1) for _ in range(P)]
            A = [((1 if X[z] == 1 else 7) * K + z) % M for z in range(P)]
            B = [((3 if Y[z] == 1 else 10) * K + P * (z // l) + P - 1 - z) % M for z in range(P)]
            Q = [(-4 * K - P * i - P + 1) % M for i in range(t)]
            F = (16 * K) % M
            all_syms = A + B + Q + [F]
            assert len(set(all_syms)) == 2 * P + t + 1
            sym_set = set(all_syms)
            for i in range(t):
                expected = any(X[z] == 1 and Y[z] == 1 for z in range(i * l, (i + 1) * l))
                found = False
                for u in all_syms:
                    need = (-Q[i] - u) % M
                    if need in sym_set:
                        found = True
                        break
                assert found == expected, f"t-block mismatch N={N}, t={t}, i={i}"
    print("  PASS: All 1-bit and t-block Match3 encodings verified (no wraparound, no false triples).")

# =============================================================================
# TEST B: Implicit differentiation recurrence B_{j+1} in Section 2 (line 88)
# =============================================================================
def poly_add(p, q):
    res = dict(p)
    for k, v in q.items():
        res[k] = res.get(k, 0) + v
        if res[k] == 0:
            del res[k]
    return res

def poly_sub(p, q):
    return poly_add(p, {k: -v for k, v in q.items()})

def poly_mul(p, q):
    res = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            key = (i1 + i2, j1 + j2)
            res[key] = res.get(key, 0) + v1 * v2
    return {k: v for k, v in res.items() if v != 0}

def poly_dt(p):
    return {(i - 1, j): i * v for (i, j), v in p.items() if i > 0}

def poly_dy(p):
    return {(i, j - 1): j * v for (i, j), v in p.items() if j > 0}

def poly_eval(p, t, y):
    s = Decimal(0)
    for (i, j), v in p.items():
        s += Decimal(v) * (t ** i) * (y ** j)
    return s

def test_implicit_diff_recurrence():
    print("\n=== TEST B: Section 2 implicit differentiation recurrence B_j / P_y^(2j) ===")
    # Test on P(t, y) = y^3 + t*y - 1 = 0 at t0 = 1.5
    P = {(0, 3): 1, (1, 1): 1, (0, 0): -1}
    Pt = poly_dt(P)
    Py = poly_dy(P)
    # Solve P(1.5, y) = 0 by Newton's method
    t0 = Decimal('1.5')
    y0 = Decimal('0.5')
    for _ in range(50):
        y0 -= poly_eval(P, t0, y0) / poly_eval(Py, t0, y0)
    assert abs(poly_eval(P, t0, y0)) < Decimal('1e-140')

    # Compute B_j via recurrence in line 88
    B = [{(0, 1): 1}]  # B_0 = y
    for j in range(6):
        Bj = B[-1]
        # D(f) = Py * f_t - Pt * f_y
        def D_op(f):
            return poly_sub(poly_mul(Py, poly_dt(f)), poly_mul(Pt, poly_dy(f)))
        term1 = poly_mul(Py, D_op(Bj))
        term2 = poly_mul({(0, 0): 2 * j}, poly_mul(Bj, D_op(Py)))
        B.append(poly_sub(term1, term2))

    # Compare B_j(t0, y0) / Py(t0, y0)^(2j) against numerical Taylor expansion of phi(t0+s)
    # Using power series inversion of (y0 + sum c_k s^k)^3 + (t0 + s)(y0 + sum c_k s^k) - 1 = 0
    K = 7
    c = [y0]
    py0 = poly_eval(Py, t0, y0)
    # Solve coefficient by coefficient
    for k in range(1, K):
        # Coeff of s^k in (sum_{a<k} c_a s^a + c_k s^k)^3 + (t0+s)(sum c_a s^a)
        # Linear term in c_k is (3 y0^2 + t0) c_k = py0 * c_k
        rem = Decimal(0)
        # From y^3: sum_{a+b+d=k, a,b,d < k} c_a c_b c_d
        for a in range(k):
            for b in range(k):
                d = k - a - b
                if 0 <= d < k:
                    rem += c[a] * c[b] * c[d]
        # From s * y: c_{k-1}
        rem += c[k - 1]
        c.append(-rem / py0)

    fac = Decimal(1)
    max_err = Decimal(0)
    for j in range(K):
        if j > 0:
            fac *= j
        deriv_true = c[j] * fac
        deriv_formula = poly_eval(B[j], t0, y0) / (py0 ** (2 * j))
        err = abs(deriv_true - deriv_formula)
        max_err = max(max_err, err)
    print(f"  Max error over j=0..6 for P(t,y)=y^3+ty-1: {max_err:.3e}")
    assert max_err < Decimal('1e-130')
    print("  PASS: B_j / P_y^(2j) matches phi^(j) identically.")

# =============================================================================
# TEST C: Adversarial non-actual rational cut bug in Section 4 (line 162)
# =============================================================================
def test_nonactual_cut_adversary():
    print("\n=== TEST C: Adversarial input for line 162 ('all possible rational cuts') ===")
    N = 100
    a = 2
    # Actual receiver cuts: ONLY {0, 1}.
    actual_cuts = [Fraction(0), Fraction(1)]
    # Senders: v_1 = 1/2 + 10^-50 (violates |v_i - 1/2| >= N^-a), v_2 = 1/2 + 1/4, v_3 = 1/2 - 1/4
    eps_tiny = Decimal('1e-50')
    vals = [Decimal('0.5') + eps_tiny, Decimal('0.75'), Decimal('0.25')]
    w = [Decimal(1), Decimal(1), Decimal(1)]
    # Verify ALL hypotheses of rational_depth.md (lines 14-16) hold on actual cuts {0, 1}:
    min_actual_gap = min(abs(v - Decimal(int(th))) for v in vals for th in actual_cuts if v != Decimal(int(th)))
    assert min_actual_gap >= Decimal(N) ** (-a)
    # Check ratio at non-actual rational cut theta_0 = 1/2 (height <= N^a):
    theta0 = Decimal('0.5')
    mags = [abs(w[i] * (vals[i] - theta0)) for i in range(len(vals))]
    ratio = max(mags) / min(mags)
    print(f"  Min gap to actual cuts {{0, 1}}: {min_actual_gap:.3f} >= N^-a = {N**(-a):.1e} (VALID input)")
    print(f"  Ratio |w_i(v_i - 1/2)| at non-actual rational cut 1/2: {ratio:.2e} >> N^a = {N**a}")
    print("  CONFIRMED: oscillation.md(3) fails at non-actual cut 1/2; line 162 must restrict to actual cuts.")

# =============================================================================
# TEST D: Rank-2 score 2xy - y^2 vs w_i polynomial ratio constraint
# =============================================================================
def test_rank2_vs_weight_ratio():
    print("\n=== TEST D: Rank-2 score 2xy - y^2 vs polynomial w_i ratio ===")
    N = 64
    n = N // 8  # 8 bits
    a = 2
    # Unconstrained rank-2: x_i = y_i = i * sqrt(10 * ln(N)) -> sharp peak
    scale_sharp = math.sqrt(10 * math.log(N))
    y_sharp = [i * scale_sharp for i in range(n)]
    # Softmax weight of true match i vs nearest neighbor i+1:
    # exp(2 x_i y_i - y_i^2) / exp(2 x_i y_{i+1} - y_{i+1}^2) = exp((y_i - y_{i+1})^2)
    ratio_sharp = math.exp(scale_sharp ** 2)
    log_w_span_sharp = y_sharp[-1] ** 2
    # Constrained to w_i = exp(-y_i^2) in [N^-a, 1] -> max y_i^2 <= a * ln(N)
    scale_valid = math.sqrt(a * math.log(N)) / (n - 1)
    y_valid = [i * scale_valid for i in range(n)]
    ratio_valid = math.exp(scale_valid ** 2)
    w_span_valid = math.exp(y_valid[-1] ** 2)
    print(f"  Sharp rank-2 (N={N}, n={n}): peak/neighbor = {ratio_sharp:.2e}, but log(max/min w_i) = {log_w_span_sharp:.1f} (>> a*ln(N)={a*math.log(N):.1f})")
    print(f"  Valid w_i<=N^a: max/min w_i = {w_span_valid:.2f} <= {N**a}, but peak/neighbor = {ratio_valid:.6f} (flat!)")

# =============================================================================
# TEST E: Sidon/random rational exponents + distant branch point for linear-in-m test
# =============================================================================
def mat_inv_inf_norm(A):
    n = len(A)
    M = [[A[i][j] for j in range(n)] + [Decimal(1) if i == j else Decimal(0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) == 0:
            return None
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        for j in range(2 * n):
            M[col][j] /= div
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(2 * n):
                    M[r][j] -= fac * M[col][j]
    inv = [row[n:] for row in M]
    return max(sum(abs(x) for x in row) for row in inv)

def build_taylor_matrix(lams, phi_c):
    m = len(lams)
    n = 2 * m
    M = [[Decimal(0)] * n for _ in range(n)]
    for j, lam in enumerate(lams):
        pow_fac = [Decimal(1)]
        for r in range(1, n):
            pow_fac.append(pow_fac[-1] * lam / Decimal(r))
        for r in range(n):
            M[r][j] = pow_fac[r]
            s = Decimal(0)
            for l in range(r + 1):
                s += pow_fac[r - l] * phi_c[l]
            M[r][m + j] = s
    return M

def phi_taylor_sqrt_distant(t0, K, R):
    """phi(t) = sqrt(1 - t/R) with branch point at t = R (distant!)."""
    # 1 - (t0 + s)/R = (1 - t0/R) * (1 - s/(R - t0))
    a0 = (Decimal(1) - t0 / R).sqrt()
    d = R - t0
    c = [a0]
    for l in range(1, K):
        c.append(c[-1] * (Decimal('0.5') - (l - 1)) * Decimal(-1) / (Decimal(l) * d))
    return c

def phi_taylor_sqrt(t0, K):
    c = [t0.sqrt()]
    for l in range(1, K):
        c.append(c[-1] * (Decimal('0.5') - (l - 1)) / (Decimal(l) * t0))
    return c

def test_sidon_and_distant_branch():
    print("\n=== TEST E: Sidon/random exponents & distant branch point sqrt(1 - t/R) ===")
    t0 = Decimal('1.5')
    # 1. Sidon-like rational exponents in [-1, 0] with pairwise sums mostly distinct
    rng = random.Random(42)
    base_lams = [Decimal(0)] + sorted([-Decimal(rng.randint(1, 10000)) / Decimal(10000) for _ in range(13)], reverse=True)
    # Deduplicate
    base_lams = list(dict.fromkeys(base_lams))
    print("  1) Random rational exponents in [-1, 0], phi(t) = sqrt(t):")
    for m in [2, 4, 6, 8, 10, 12]:
        lams = base_lams[:m]
        Mt = build_taylor_matrix(lams, phi_taylor_sqrt(t0, 2 * m))
        li = float(mat_inv_inf_norm(Mt).ln())
        # Count distinct pairwise sums
        sums = len({lams[i] + lams[j] for i in range(m) for j in range(i, m)})
        print(f"    m={m:2d} (|2*Lam|={sums:2d}): log||M_til^-1|| = {li:8.3f}, /m = {li/m:6.3f}, /m^2 = {li/(m*m):6.3f}")

    # 2. Distant branch point R = 10^4: phi(t) = sqrt(1 - t/10^4)
    print("  2) Distant branch point phi(t) = sqrt(1 - t/10^4), unit spacing:")
    R = Decimal(10000)
    for m in [2, 4, 6, 8, 10, 12]:
        lams = [Decimal(-j) for j in range(m)]
        Mt = build_taylor_matrix(lams, phi_taylor_sqrt_distant(t0, 2 * m, R))
        li = float(mat_inv_inf_norm(Mt).ln())
        print(f"    m={m:2d}: log||M_til^-1|| = {li:8.3f}, /m = {li/m:6.3f}, /m^2 = {li/(m*m):6.3f}")

    # 3. Rational curve phi(t) = 1/(t + 1): check linear-in-m elimination L_m((t+1)R) = -B_tilde
    print("  3) Rational curve phi(t) = 1/(t+1), verify L_m((t+1)R) kills A and isolates B:")
    # Let R(t) = A(t) - (1/(t+1)) B(t). Then (t+1)R(t) = (t+1)A(t) - B(t).
    # L_m((t+1)R(t)) = sum a_j (prod_{k!=j} (lam_j - lam_k)) e^{lam_j t} (exact!).
    m = 5
    lams = [Decimal(-j) / Decimal(10) for j in range(m)]
    a_coef = [Decimal(j + 1) for j in range(m)]
    b_coef = [Decimal((-1) ** j * (2 * j + 1)) for j in range(m)]
    # Evaluate derivatives of g(t) = (t+1)A(t) - B(t) at t0=1.5 up to order m
    # g^(r)(t0) = sum_j [ a_j * ((t0+1)*lam_j^r + r*lam_j^(r-1)) - b_j * lam_j^r ] * e^{lam_j t0}
    def dpow(x, k):
        return Decimal(1) if k == 0 else x ** k
    g_deriv = []
    for r in range(m + 1):
        val = Decimal(0)
        for j, lam in enumerate(lams):
            e = (lam * t0).exp()
            t_term = (t0 + 1) * dpow(lam, r) + (Decimal(r) * dpow(lam, r - 1) if r >= 1 else Decimal(0))
            val += (a_coef[j] * t_term - b_coef[j] * dpow(lam, r)) * e
        g_deriv.append(val)
    # Coefficients of prod_{k=0}^{m-1} (X - lam_k) = sum_{r=0}^m c_r X^r
    poly = [Decimal(1)]
    for lam in lams:
        new_poly = [Decimal(0)] * (len(poly) + 1)
        for idx, coef in enumerate(poly):
            new_poly[idx + 1] += coef
            new_poly[idx] -= coef * lam
        poly = new_poly
    lhs = sum(poly[r] * g_deriv[r] for r in range(m + 1))
    rhs = Decimal(0)
    for j, lam in enumerate(lams):
        prod_gap = Decimal(1)
        for k, lk in enumerate(lams):
            if k != j:
                prod_gap *= (lam - lk)
        rhs += a_coef[j] * prod_gap * (lam * t0).exp()
    err = abs(lhs - rhs)
    print(f"    |L_m((t+1)R)(t0) - sum a_j prod(lam_j-lam_k) e^(lam_j t0)| = {err:.3e}")
    assert err < Decimal('1e-135')
    print("    PASS: Exact differential annihilation for rational curves verified.")

# =============================================================================
# TEST F: Repeated-demands sub-Weibull(1/2) barrier verification
# =============================================================================
def test_repeated_demands_barrier():
    print("\n=== TEST F: Sub-Weibull(1/2) repeated-demands barrier ===")
    # Suppose 2^s tables partition the uniform probability space Omega into 2^s equal cells E_T (Pr[E_T]=2^-s).
    # For each table T, suppose cost K(T, m) satisfies Pr[K(T, m) >= B] = 2^(-sqrt(B)).
    # If K(T, m) = s^2 on E_T (possible since Pr[E_T] = 2^-s = 2^(-sqrt(s^2))),
    # then for the REACHED table T*(m), K(T*(m), m) = s^2 ALWAYS (prob 1, expectation s^2)!
    for s in [4, 8, 16, 32]:
        B_forced = s * s
        tail_at_B = 2.0 ** (-math.sqrt(B_forced))
        cell_prob = 2.0 ** (-s)
        assert abs(tail_at_B - cell_prob) < 1e-15
        print(f"  s={s:2d}: cell prob 2^-s = {cell_prob:.3e} == tail 2^-sqrt({B_forced}) -> E[K(T*,m)] = {B_forced} = s^2")
    print("  CONFIRMED: Sub-Weibull(1/2) per-table tail cannot beat s^2 under 2^s adaptive demands.")

if __name__ == "__main__":
    test_match3_labels()
    test_implicit_diff_recurrence()
    test_nonactual_cut_adversary()
    test_rank2_vs_weight_ratio()
    test_sidon_and_distant_branch()
    test_repeated_demands_barrier()
