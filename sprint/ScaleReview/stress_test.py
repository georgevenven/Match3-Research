"""Independent referee stress tests for sprint/normalization.md and
sprint/planted_xor.md (lines 246-289).

Tests:
1. Exact formal polynomial coefficient expansion & norm bounds (line 79).
2. Valid boundary regimes: non-integer s, exact R=s, R=b, max n_k, sub-cover
   positive weights (sharpening of line 7), empty top tiers, worst-case I_l.
3. Invalid regimes & edge cases:
   - Empty head (Z=0): unmodified sigma=0 failure vs extended virtual-source
     sigma_0 = P(T_{L-1}) * prod E_a(n_l) exact fix.
   - Invalid tiers: W > u_0, 0 < W <= u_{L-1}/2, non-dyadic tier ratios.
   - Gap violation (s < R < b): super-polynomial L1 blowup of sigma.
   - Threshold sweep for b/s ratio (8192 vs ~40 for F(x)).
4. Arbitrary discontinuous/non-monotone multi-head decoder end-to-end test
   (exact tensor replacement vs Hoeffding draws) + instability counterexample.
5. Sharpened polynomials: Chebyshev S_l (sqrt(s)) and L=1 optimal two-interval
   product Q_1*Q_2 (sqrt(N*s/b)) vs Green's function integral.
6. Joint adaptive comparison protocol (planted_xor.md lines 260-275) full
   simulation with adversarial fingerprint faults, ties, equalities, invalid
   paths, and step-by-step progress-potential invariant verification.
7. Distinct-symbol encoding (planted_xor.md lines 249-259) exhaustive small-N
   and boundary checks including index reuse.
"""
from fractions import Fraction as Fr
from decimal import Decimal as D, getcontext
from itertools import product
from math import ceil, comb, isqrt, log, log2, prod, sqrt, cos, pi
from random import Random

getcontext().prec = 140
getcontext().Emin = -10**9
getcontext().Emax = 10**9


# ---------------------------------------------------------------------------
# 1. Formal polynomial arithmetic (exact Fraction) to verify line 79 norms
# ---------------------------------------------------------------------------

def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fr(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(a, b):
    return poly_add(a, [-c for c in b])


def poly_mul(a, b):
    res = [Fr(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_eval(p, x):
    acc = Fr(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_l1_norm(p):
    return sum(abs(c) for c in p)


def build_cheb_1_minus_2x(h):
    """Exact polynomial T_h(1 - 2x) in variable x."""
    if h == 0:
        return [Fr(1)]
    if h == 1:
        return [Fr(1), Fr(-2)]
    a = [Fr(1)]
    b = [Fr(1), Fr(-2)]
    mult = [Fr(2), Fr(-4)]  # 2*(1 - 2x)
    for _ in range(h - 1):
        c = poly_sub(poly_mul(mult, b), a)
        a, b = b, c
    return b


def build_F_poly(h):
    """Exact formal polynomial F(x) = (1 - T_h(1-2x)) / (2 h^2 x)."""
    Th = build_cheb_1_minus_2x(h)
    num = poly_sub([Fr(1)], Th)
    assert num[0] == 0, "Constant term of 1 - T_h(1-2x) must vanish"
    denom = Fr(2 * h * h)
    return [c / denom for c in num[1:]]


def build_majority_poly(v, Fp):
    """Exact formal polynomial P_x(x) = Maj_v(F(x)) in x."""
    one_minus = poly_sub([Fr(1)], Fp)
    # Precompute powers
    Fp_pow = [[Fr(1)]]
    Om_pow = [[Fr(1)]]
    for _ in range(v):
        Fp_pow.append(poly_mul(Fp_pow[-1], Fp))
        Om_pow.append(poly_mul(Om_pow[-1], one_minus))
    res = [Fr(0)]
    for j in range((v + 1) // 2, v + 1):
        term = poly_mul(Fp_pow[j], Om_pow[v - j])
        coeff = Fr(comb(v, j))
        term = [c * coeff for c in term]
        res = poly_add(res, term)
    return res


def test_formal_polynomial_and_norms():
    print("=== 1. Formal Polynomial & Coefficient Norm Verification ===")
    for h in (2, 3, 5, 8):
        Th = build_cheb_1_minus_2x(h)
        assert poly_l1_norm(Th) <= 7**h
        Fp = build_F_poly(h)
        assert len(Fp) - 1 == h - 1
        assert Fp[0] == 1  # F(0) = 1
        assert poly_l1_norm(Fp) <= 7**h
        for v in (1, 3, 5):
            Pp = build_majority_poly(v, Fp)
            assert Pp[0] == 1  # P(0) = 1
            norm_P = poly_l1_norm(Pp)
            bound_P = (1 + 2 * 7**h) ** v
            assert norm_P <= bound_P, f"Norm bound failed: {norm_P} > {bound_P}"
            # Verify (1 - P(T))/T and (P(T/2) - P(T))/T are exact polynomials
            # in T = N*x with non-increasing coefficient norms
            N = 10
            P_T = [c / (Fr(N) ** j) for j, c in enumerate(Pp)]
            Q0 = [-c for c in P_T[1:]]  # (1 - P(T))/T
            Qhalf = [c * (Fr(1, 2) ** j - 1) for j, c in enumerate(P_T) if j >= 1]
            assert poly_l1_norm(Q0) <= norm_P
            assert poly_l1_norm(Qhalf) <= norm_P
            # Check exact agreement at T=0 and T=3
            assert poly_eval(Q0, Fr(0)) == -P_T[1]
            assert poly_eval(Q0, Fr(3)) * 3 == 1 - poly_eval(P_T, Fr(3))
            assert poly_eval(Qhalf, Fr(3)) * 3 == (
                poly_eval(P_T, Fr(3, 2)) - poly_eval(P_T, Fr(3))
            )
    # Check E_a(y) coefficient norm <= a + 1 <= 2^a
    for a in range(1, 10):
        E = [Fr(1)]
        for j in range(1, a + 1):
            E = poly_mul(E, [Fr(1), Fr(-1, j)])
        assert poly_l1_norm(E) == a + 1 <= 2**a
        assert poly_eval(E, Fr(0)) == 1
        for k in range(1, a + 1):
            assert poly_eval(E, Fr(k)) == 0
    print("  PASS: All formal polynomial identities and line-79 norm bounds verified exactly.")


# ---------------------------------------------------------------------------
# 2. High-precision evaluator for sigma (and extended empty-head sigma_0)
# ---------------------------------------------------------------------------

def poly_F_dec(h, x):
    if x == 0:
        return D(1)
    a, b = D(1), D(1) - D(2) * x
    for _ in range(h - 1):
        a, b = b, D(2) * (D(1) - D(2) * x) * b - a
    val = (D(1) - b) / (D(2 * h * h) * x)
    if val < 0 and abs(val) < D('1e-110'):
        val = D(0)
    return val


def majority_dec(v, f):
    if f <= 0:
        return D(0)
    if f >= 1:
        return D(1)
    if f * 2 > 1:
        return D(1) - majority_dec(v, D(1) - f)
    k = (v + 1) // 2
    term = D(comb(v, k)) * (f ** k) * ((D(1) - f) ** (v - k))
    total = term
    while k < v:
        term = term * D(v - k) * f / (D(k + 1) * (D(1) - f))
        k += 1
        total += term
        if term * D(v) < total * D('1e-120'):
            break
    return total


def gate_exact(a, n):
    """E_a(n) = prod_{j=1}^a (1 - n/j) = (-1)^a * C(n-1, a) for n > a."""
    if n == 0:
        return D(1)
    if 1 <= n <= a:
        return D(0)
    # Exact integer value: (-1)^a * comb(n-1, a)
    val = comb(n - 1, a)
    return D(-val if (a % 2 == 1) else val)


def eval_sigma(weights, us, s, b, eps=D('1e-5'), include_empty_coord=False):
    """Evaluate signed polynomial sigma on explicit weight list (may have
    zeros, invalid tiers, non-dyadic us, or gap violations).
    Returns (sigma_vec, sigma_0, D_vec, stats).
    """
    N = len(weights)
    L = len(us)
    a = ceil(2 * float(s))
    r = ceil(2 * float(s) * log(4 / float(eps)))
    # Follow normalization.md line 69 exact choice of delta
    den_int = 16 * (L + 1) ** 2 * ((2 * N) ** (a * L + r)) * int(ceil(1 / float(eps)))
    v = den_int.bit_length() | 1
    h = ceil(8 * sqrt(N / float(b)))

    def P_of(T):
        return majority_dec(v, poly_F_dec(h, T / D(N)))

    D_vec = [D(0)] * N
    tiers_data = []
    prefix_E = D(1)
    for l, u in enumerate(us):
        # Tier l is (u/2, u]
        n_l = sum(1 for w in weights if u < D(2) * w <= D(2) * u)
        g = gate_exact(a, n_l)
        I_l = (D(1) - g) * prefix_E
        prefix_E *= g
        c_l = [min(D(1), w / u) for w in weights]
        T_l = sum(c_l, D(0))
        p_l = P_of(T_l)
        top = D(1) if l == 0 else P_of(T_l / D(2))
        if T_l == 0:
            # Polynomial quotient times c_l=0 is identically 0
            pass
        else:
            factor = (top - p_l) / T_l
            for i in range(N):
                D_vec[i] += factor * c_l[i]
        tiers_data.append((I_l, p_l, T_l, c_l))

    sigma = D_vec.copy()
    max_abs_I = D(0)
    for I_l, p_l, T_l, c_l in tiers_data:
        if abs(I_l) > max_abs_I:
            max_abs_I = abs(I_l)
        if T_l == 0:
            S_l = [D(0)] * N
        else:
            sfac = (D(1) - (D(1) - T_l / D(s)) ** r) / T_l
            S_l = [sfac * ci for ci in c_l]
        coef = I_l * p_l
        for i in range(N):
            sigma[i] += coef * (S_l[i] - D_vec[i])

    sigma_0 = D(0)
    if include_empty_coord:
        # Extended empty-head virtual coordinate: P(T_{L-1}) * prod_{l=0}^{L-1} E_a(n_l)
        sigma_0 = tiers_data[-1][1] * prefix_E

    stats = {
        "N": N, "L": L, "a": a, "r": r, "v": v, "h": h,
        "D_l1": sum((abs(x) for x in D_vec), D(0)),
        "sigma_l1": sum((abs(x) for x in sigma), D(0)),
        "max_abs_I": max_abs_I,
    }
    return sigma, sigma_0, D_vec, stats


def eval_sigma_grouped(groups, us, s, b, eps=D('1e-5'), include_empty_coord=False):
    """Grouped version: groups = [(count, weight), ...] for large N."""
    N = sum(c for c, _ in groups)
    L = len(us)
    a = ceil(2 * float(s))
    r = ceil(2 * float(s) * log(4 / float(eps)))
    den_int = 16 * (L + 1) ** 2 * ((2 * N) ** (a * L + r)) * int(ceil(1 / float(eps)))
    v = den_int.bit_length() | 1
    h = ceil(8 * sqrt(N / float(b)))

    def P_of(T):
        return majority_dec(v, poly_F_dec(h, T / D(N)))

    G = len(groups)
    D_vec = [D(0)] * G
    tiers_data = []
    prefix_E = D(1)
    for l, u in enumerate(us):
        n_l = sum(c for c, w in groups if u < D(2) * w <= D(2) * u)
        g = gate_exact(a, n_l)
        I_l = (D(1) - g) * prefix_E
        prefix_E *= g
        c_l = [D(cnt) * min(D(1), w / u) for cnt, w in groups]
        T_l = sum(c_l, D(0))
        p_l = P_of(T_l)
        top = D(1) if l == 0 else P_of(T_l / D(2))
        if T_l != 0:
            factor = (top - p_l) / T_l
            for i in range(G):
                D_vec[i] += factor * c_l[i]
        tiers_data.append((I_l, p_l, T_l, c_l))

    sigma = D_vec.copy()
    for I_l, p_l, T_l, c_l in tiers_data:
        if T_l == 0:
            S_l = [D(0)] * G
        else:
            sfac = (D(1) - (D(1) - T_l / D(s)) ** r) / T_l
            S_l = [sfac * ci for ci in c_l]
        coef = I_l * p_l
        for i in range(G):
            sigma[i] += coef * (S_l[i] - D_vec[i])

    sigma_0 = tiers_data[-1][1] * prefix_E if include_empty_coord else D(0)
    return sigma, sigma_0, D_vec, {"D_l1": sum((abs(x) for x in D_vec), D(0)),
                                   "sigma_l1": sum((abs(x) for x in sigma), D(0)),
                                   "h": h, "v": v, "a": a, "r": r}


def l1_err_grouped(sigma, groups):
    Z = sum((D(c) * w for c, w in groups), D(0))
    truth = [D(c) * w / Z for c, w in groups]
    return sum((abs(x - y) for x, y in zip(sigma, truth)), D(0))


def test_valid_edges_and_sharpenings():
    print("\n=== 2. Valid Edge Cases & Sub-Cover Weight Sharpening ===")
    eps = D('1e-5')

    # 2a. Non-integer s = 1.5, exact R = 1.5, n_k = 2 < 3 = ceil(2*1.5)
    s = D('1.5')
    b = int(ceil(8192 * 1.5))
    N = b + 10
    us = [D(8), D(4), D(2), D(1)]
    # W = 4 (exact top of tier 1), 1 copy of 4, 1 copy of 2 -> Z=6, R=1.5=s
    groups = [(1, D(4)), (1, D(2)), (N - 2, D(0))]
    sig, sig0, _, _ = eval_sigma_grouped(groups, us, s, b, eps, include_empty_coord=True)
    err = l1_err_grouped(sig, groups)
    assert err < eps and sig0 == 0
    print(f"  Non-integer s=1.5, exact R=s, W=u_k: L1 err={err:.3e}, sigma_0={sig0}")

    # 2b. Sub-cover positive weights! W in (u_{L-1}/2, u_0], PLUS tiny weights <= u_{L-1}/2
    s = D(2)
    b = 8192 * 2
    N = 2 * b
    us = [D(4), D(2), D(1)]  # covers (0.5, 4]; weight 1e-6 is BELOW u_{L-1}/2 = 0.5!
    groups_conc = [(1, D(2)), (1, D(1)), (N - 2, D('1e-6'))]  # Z ~ 3 + 0.032 < 4 = 2*W -> R < 2 = s
    sig, sig0, _, _ = eval_sigma_grouped(groups_conc, us, s, b, eps, include_empty_coord=True)
    err_c = l1_err_grouped(sig, groups_conc)
    assert err_c < eps and sig0 == 0
    # Broad case with sub-cover tiny weights
    groups_broad = [(1, D(2)), (b, D('0.1')), (N - b - 1, D('1e-6'))]  # wait: R = (2 + 0.1*b)/2 < b; scale to R >= b
    groups_broad = [(1, D(1)), (2 * b, D('0.5')), (N - 2 * b - 1, D('1e-6'))]  # wait N=2b -> adjust N
    N2 = 3 * b
    groups_broad = [(1, D(1)), (2 * b, D('0.5')), (N2 - 2 * b - 1, D('1e-6'))]  # W=1 in (0.5, 1], Z = 1+b+tiny -> R > b
    sig_b, sig0_b, _, _ = eval_sigma_grouped(groups_broad, us, s, b, eps, include_empty_coord=True)
    err_b = l1_err_grouped(sig_b, groups_broad)
    assert err_b < eps and abs(sig0_b) < eps
    print(f"  Sub-cover tiny weights (w_j << u_{{L-1}}/2): conc err={err_c:.3e}, broad err={err_b:.3e}, |sigma_0|={abs(sig0_b):.3e}")

    # 2c. Broad input with n_k = 1 (single max item) + 2b items at half weight
    groups_n1 = [(1, D(2)), (2 * b, D(1)), (N2 - 2 * b - 1, D(0))]  # W=2, Z=2+2b, R=1+b > b, n_k=1!
    sig_n1, sig0_n1, _, _ = eval_sigma_grouped(groups_n1, us, s, b, eps, include_empty_coord=True)
    err_n1 = l1_err_grouped(sig_n1, groups_n1)
    assert err_n1 < eps and sig0_n1 == 0
    print(f"  Broad input with n_k=1 (I_k=1!): L1 err={err_n1:.3e}, sigma_0={sig0_n1}")

    # 2d. Worst-case |I_l| broad input: N/L items in EVERY tier!
    L = 4
    us4 = [D(8), D(4), D(2), D(1)]
    per = N2 // L
    groups_worstI = [(per, D(8)), (per, D(4)), (per, D(2)), (N2 - 3 * per, D(1))]
    sig_w, sig0_w, _, st_w = eval_sigma_grouped(groups_worstI, us4, s, b, eps, include_empty_coord=True)
    err_w = l1_err_grouped(sig_w, groups_worstI)
    assert err_w < eps and abs(sig0_w) < eps
    print(f"  Worst-case |I_l| (N/L per tier, L=4): L1 err={err_w:.3e}, |sigma_0|={abs(sig0_w):.3e}")


def test_empty_heads_and_invalid_tiers():
    print("\n=== 3. Empty Heads, Invalid Tiers, Gap Violations & b/s Sweep ===")
    eps = D('1e-5')
    s = D(1)
    b = 8192
    N = 2 * b
    us = [D(4), D(2), D(1)]

    # 3a. Empty head (Z = 0)
    groups_empty = [(N, D(0))]
    sig, sig0, _, st = eval_sigma_grouped(groups_empty, us, s, b, eps, include_empty_coord=True)
    assert sig == [D(0)] and sig0 == D(1)
    print(f"  Empty head (Z=0): unmodified sigma={sig} (sum=0, FAILS as dist), extended sigma_0={sig0} (EXACT fix)")

    # 3b. Invalid tier: W > u_0 (above top)
    groups_above = [(1, D(100)), (1, D(10)), (N - 2, D(0))]  # R = 1.1 <= 1? Make R=1: (1, 100) only or s=2
    sig_ab, _, _, _ = eval_sigma_grouped([(1, D(100)), (1, D(10)), (N - 2, D(0))], us, D(2), 8192 * 2, eps)
    err_ab = l1_err_grouped(sig_ab, [(1, D(100)), (1, D(10)), (N - 2, D(0))])
    print(f"  Invalid tier W > u_0 (clipped weights): L1 err={err_ab:.4f} (FAILS as expected)")
    assert err_ab > D('0.5')

    # 3c. Invalid tier: 0 < W <= u_{L-1}/2 (below bottom)
    groups_below = [(1, D('0.1')), (N - 1, D(0))]  # R = 1, W = 0.1 <= 0.5
    sig_bl, _, _, _ = eval_sigma_grouped(groups_below, us, s, b, eps)
    err_bl = l1_err_grouped(sig_bl, groups_below)
    print(f"  Invalid tier W <= u_{{L-1}}/2: L1 err={err_bl:.4f} (FAILS as expected)")
    assert err_bl > D('0.99')

    # 3d. Non-dyadic tier spacing (ratio 3 instead of 2):
    # For h=ceil(8*sqrt(2))=12, N=16384, F(T/N)=0.5 occurs around T ~ 220.
    # Choose u_0=48, u_1=16, u_2=16/3, u_3=16/9, W=1 (in (16/18, 16/9]), R=b=8192:
    # T_0 = 8192/48 = 170.7 (< 220 -> P~1), T_1 = 512, T_1/2 = 256 (> 220 -> P~0),
    # so (1 - P(T_0)) ~ 0 and (P(T_1/2) - P(T_1)) ~ 0 -> telescoping drops ~1!
    us_bad2 = [D(48), D(16), D(16) / D(3), D(16) / D(9)]
    groups_nd2 = [(b, D(1)), (N - b, D(0))]
    sig_nd2, _, _, _ = eval_sigma_grouped(groups_nd2, us_bad2, s, b, eps)
    err_nd2 = l1_err_grouped(sig_nd2, groups_nd2)
    print(f"  Non-dyadic ratio 3 (u=[48,16,16/3,16/9], R=b): L1 err={err_nd2:.4f} (telescoping FAILS)")
    assert err_nd2 > D('0.99')

    # 3e. Gap violation (s < R < b): catastrophic super-polynomial blowup!
    # Pick R = 200 (strictly between s=1 and b=8192), put 100 in tier 0 and 100 in tier 1
    groups_gap = [(100, D(4)), (100, D(2)), (N - 200, D(0))]  # R = 150 in (1, 8192)
    sig_gap, _, _, st_gap = eval_sigma_grouped(groups_gap, us, s, b, eps)
    print(f"  Gap violation (R=150 in (1, 8192)): ||sigma||_1 = {st_gap['sigma_l1']:.3e} (CATASTROPHIC BLOWUP!)")
    assert st_gap['sigma_l1'] > D('1e20')

    # 3f. Check exact breakdown of b/s ratio for F(x) with h = ceil(8*sqrt(N/b))
    # F(x) <= 1/16 on T >= b/4 always holds; we only need F(x) > 1/2 (or >= 15/16) on T <= s!
    print("  Checking b/s threshold for F(T/N) >= 15/16 (and > 1/2) on T <= s:")
    for ratio in (8192, 1024, 256, 64, 32, 16, 8, 5):
        s_t = 1
        b_t = ratio
        N_t = 4 * b_t
        h_t = ceil(8 * sqrt(N_t / b_t))  # = 16
        f_at_s = poly_F_dec(h_t, D(s_t) / D(N_t))
        f_at_b4 = poly_F_dec(h_t, D(b_t) / D(4 * N_t))
        print(f"    b/s={ratio:4d}: F(s/N)={float(f_at_s):.5f}, F(b/(4N))={float(f_at_b4):.5f}")


def test_arbitrary_decoder_end_to_end():
    print("\n=== 4. Arbitrary Discontinuous Multi-Head Decoder End-to-End ===")
    # Use H=2 heads, m=2 coordinates, small N=8192+2, s=1, b=8192, eta=0.35
    # To compute EXACT expectation over r0 draws without N^(H*r0) enumeration,
    # notice that if weights have only 3 distinct (value_vec, weight) types,
    # summing over multinomial counts of the 3 types gives the EXACT tensor-product
    # sum over all N^(H*r0) tuples!
    s, b = 1, 8192
    N = b + 2
    us = [D(4), D(2), D(1)]
    eps_draw = D('1e-5')

    # Head 0: concentrated (R = 1.0), 3 value-weight types
    # Type 0: 1 row, w=4, v=(+1, -1)
    # Type 1: 1 row, w=0, v=(-1, +1)
    # Type 2: N-2 rows, w=0, v=(0, 0) -> wait give nonzero tiny weight so R <= 1?
    # Make s=2, b=16384, N=16386 so R can be 1.5!
    s, b = 2, 16384
    N = b + 4
    # Head 0 (concentrated, R=1.5):
    h0_groups = [(1, D(4)), (1, D(2)), (N - 2, D(0))]
    h0_vals = [(D('1'), D('-1')), (D('-0.5'), D('1')), (D('0'), D('0'))]
    # True mean head 0: (4*(1,-1) + 2*(-0.5, 1))/6 = (0.5, -1/3)
    # Head 1 (broad, R = b+1 > b):
    h1_groups = [(b // 2, D(1)), (b // 2, D(1)), (N - b, D(1))]
    h1_vals = [(D('0.8'), D('0.2')), (D('-0.2'), D('0.8')), (D('-1'), D('-1'))]
    # True mean head 1: approx (0.3, 0.5)

    Z0 = sum(D(c) * w for c, w in h0_groups)
    p0 = [D(c) * w / Z0 for c, w in h0_groups]
    Z1 = sum(D(c) * w for c, w in h1_groups)
    p1 = [D(c) * w / Z1 for c, w in h1_groups]
    mu0 = (sum(p * v[0] for p, v in zip(p0, h0_vals)),
           sum(p * v[1] for p, v in zip(p0, h0_vals)))
    mu1 = (sum(p * v[0] for p, v in zip(p1, h1_vals)),
           sum(p * v[1] for p, v in zip(p1, h1_vals)))

    eta = D('0.4')

    def arbitrary_decoder(m0, m1):
        """Wildly discontinuous, non-monotone decoder that is constant (+1)
        inside the eta-box around (mu0, mu1) and oscillates adversarially outside!"""
        in_box = (
            abs(m0[0] - mu0[0]) <= eta and abs(m0[1] - mu0[1]) <= eta and
            abs(m1[0] - mu1[0]) <= eta and abs(m1[1] - mu1[1]) <= eta
        )
        if in_box:
            return D(1)
        # Discontinuous, non-monotone adversarial sign outside the box
        code = int(floor_scaled(m0[0], 17)) ^ int(floor_scaled(m0[1], 31)) ^ \
               int(floor_scaled(m1[0], 53)) ^ int(floor_scaled(m1[1], 97))
        return D(-1) if (code & 1) == 0 else D(1)

    def floor_scaled(x, mult):
        return int((x * D(mult)).to_integral_value())

    r0 = 6  # small enough for EXACT multinomial enumeration over all 3-type tuples
    # Check exact Hoeffding/multinomial expectation vs signed-polynomial replacement
    sig0, _, _, _ = eval_sigma_grouped(h0_groups, us, s, b, eps_draw)
    sig1, _, _, _ = eval_sigma_grouped(h1_groups, us, s, b, eps_draw)

    # Enumerate all multinomial count vectors (k0, k1, k2) with k0+k1+k2 = r0
    def multinom_outcomes(r0_val, vals):
        outs = []
        for k0 in range(r0_val + 1):
            for k1 in range(r0_val - k0 + 1):
                k2 = r0_val - k0 - k1
                coef = comb(r0_val, k0) * comb(r0_val - k0, k1)
                mean_x = (D(k0) * vals[0][0] + D(k1) * vals[1][0] + D(k2) * vals[2][0]) / D(r0_val)
                mean_y = (D(k0) * vals[0][1] + D(k1) * vals[1][1] + D(k2) * vals[2][1]) / D(r0_val)
                outs.append((k0, k1, k2, coef, (mean_x, mean_y)))
        return outs

    o0 = multinom_outcomes(r0, h0_vals)
    o1 = multinom_outcomes(r0, h1_vals)

    def dpow(x, e):
        return D(1) if e == 0 else x ** e

    E_exact = D(0)
    E_signed = D(0)
    l1_tensor_diff = D(0)
    for k0, k1, k2, c0, m0 in o0:
        wp0 = D(c0) * dpow(p0[0], k0) * dpow(p0[1], k1) * dpow(p0[2], k2)
        ws0 = D(c0) * dpow(sig0[0], k0) * dpow(sig0[1], k1) * dpow(sig0[2], k2)
        for j0, j1, j2, c1, m1 in o1:
            wp1 = D(c1) * dpow(p1[0], j0) * dpow(p1[1], j1) * dpow(p1[2], j2)
            ws1 = D(c1) * dpow(sig1[0], j0) * dpow(sig1[1], j1) * dpow(sig1[2], j2)
            dec = arbitrary_decoder(m0, m1)
            E_exact += dec * wp0 * wp1
            E_signed += dec * ws0 * ws1
            l1_tensor_diff += abs(ws0 * ws1 - wp0 * wp1)

    eps0 = l1_err_grouped(sig0, h0_groups)
    eps1 = l1_err_grouped(sig1, h1_groups)
    telescoping_bound = (D(1) + max(eps0, eps1)) ** (2 * r0) - D(1)
    assert l1_tensor_diff <= telescoping_bound + D('1e-80')
    assert abs(E_signed - E_exact) <= l1_tensor_diff + D('1e-80')
    print(f"  Exact multinomial E_draws={E_exact:.6f}, E_signed={E_signed:.6f}")
    print(f"  |E_signed - E_exact|={abs(E_signed - E_exact):.3e} <= L1_tensor={l1_tensor_diff:.3e} <= bound={telescoping_bound:.3e}")


def test_sharpened_L1_and_chebyshev_S():
    print("\n=== 5. Sharpened Polynomials: Chebyshev S_l & Optimal L=1 Two-Interval ===")
    # 5a. Chebyshev S_l vs geometric S_l on [1/2, s]
    s = 64
    eps = D('1e-5')
    r_geom = ceil(2 * s * log(4 / float(eps)))  # ~ 1651

    def cheb_T(deg, y):
        if deg == 0:
            return D(1)
        if deg == 1:
            return y
        a, b = D(1), y
        for _ in range(deg - 1):
            a, b = b, D(2) * y * b - a
        return b

    # 1 - g(T) = T_d((s + 0.5 - 2T)/(s - 0.5)) / T_d((s + 0.5)/(s - 0.5))
    denom_arg = (D(s) + D('0.5')) / (D(s) - D('0.5'))
    d_cheb = 1
    while D(1) / cheb_T(d_cheb, denom_arg) > eps / D(4):
        d_cheb += 1
    # Verify max error on [1/2, s]
    max_err = D(0)
    for k in range(201):
        T = D('0.5') + (D(s) - D('0.5')) * D(k) / D(200)
        arg = (D(s) + D('0.5') - D(2) * T) / (D(s) - D('0.5'))
        err = abs(cheb_T(d_cheb, arg) / cheb_T(d_cheb, denom_arg))
        if err > max_err:
            max_err = err
    assert max_err <= eps / D(4)
    print(f"  S_l on [0.5, {s}] (eps=1e-5): geometric deg={r_geom}, Chebyshev deg={d_cheb} (speedup {r_geom/d_cheb:.1f}x, max err={max_err:.3e})")

    # 5b. L=1 two-interval approximation: 1 - q(Z) = Q1(Z) * Q2(Z) on [1, s] U [b, N]
    N_l1, s_l1, b_l1 = 10**6, 100, 10**4
    # Q1: Chebyshev on [1, s], <= eps on [1, s], Q1(0) = 1
    arg1_0 = D(s_l1 + 1) / D(s_l1 - 1)
    d1 = 1
    while D(1) / cheb_T(d1, arg1_0) > eps:
        d1 += 1
    # Max of |Q1| on [b, N] is at Z = N
    arg1_N = D(s_l1 + 1 - 2 * N_l1) / D(s_l1 - 1)
    max_Q1_upper = abs(cheb_T(d1, arg1_N) / cheb_T(d1, arg1_0))
    # Q2: Chebyshev on [b, N], Q2(0) = 1, <= eps / max_Q1_upper on [b, N]
    arg2_0 = D(N_l1 + b_l1) / D(N_l1 - b_l1)
    d2 = 1
    while D(1) / cheb_T(d2, arg2_0) > eps / max_Q1_upper:
        d2 += 1
    # Check max |Q1(Z)*Q2(Z)| on [1, s] U [b, N]
    err_low = max(
        abs(cheb_T(d1, D(s_l1 + 1 - 2 * z) / D(s_l1 - 1)) / cheb_T(d1, arg1_0))
        * abs(cheb_T(d2, D(N_l1 + b_l1 - 2 * z) / D(N_l1 - b_l1)) / cheb_T(d2, arg2_0))
        for z in [1, 2, 10, 50, 99, 100]
    )
    err_high = max(
        abs(cheb_T(d1, D(s_l1 + 1 - 2 * z) / D(s_l1 - 1)) / cheb_T(d1, arg1_0))
        * abs(cheb_T(d2, D(N_l1 + b_l1 - 2 * z) / D(N_l1 - b_l1)) / cheb_T(d2, arg2_0))
        for z in [b_l1, b_l1 + 1, 50000, 500000, N_l1]
    )
    assert err_low <= eps and err_high <= eps
    # Compare against normalization.md's L=1 degree (v*(h-1) + 2s + r)
    a_nm = 2 * s_l1
    r_nm = ceil(2 * s_l1 * log(4 / float(eps)))
    den_bits = (16 * 4 * ((2 * N_l1) ** (a_nm + r_nm)) * int(1 / float(eps))).bit_length()
    h_nm = ceil(8 * sqrt(N_l1 / b_l1))
    d_nm = den_bits * (h_nm - 1) + a_nm + r_nm
    print(f"  L=1 (N={N_l1}, s={s_l1}, b={b_l1}): Q1*Q2 deg={d1+d2} (d1={d1}, d2={d2}) vs norm.md deg={d_nm} ({d_nm/(d1+d2):.1f}x smaller!)")
    print(f"    errors: low={err_low:.3e}, high={err_high:.3e}")

    # Numerical Green's function lower bound check: d_opt >= ln(1/eps) / g_K(0)
    # Approximate c and g_K(0) via Gauss-Chebyshev-like midpoint quadrature
    def num_greens_g0(s_v, b_v, N_v, steps=2000):
        # I1 = int_s^b x / sqrt((x-1)(x-s)(b-x)(N-x)) dx
        # I0 = int_s^b 1 / sqrt((x-1)(x-s)(b-x)(N-x)) dx
        # Substitute x = (b+s)/2 + (b-s)/2 * cos(theta), theta in (0, pi)
        # dx / sqrt((x-s)(b-x)) = dtheta!
        I1, I0 = 0.0, 0.0
        for j in range(steps):
            th = (j + 0.5) * pi / steps
            x = 0.5 * (b_v + s_v) + 0.5 * (b_v - s_v) * cos(th)
            w = (pi / steps) / sqrt((x - 1.0) * (N_v - x))
            I1 += x * w
            I0 += w
        c_val = I1 / I0
        # g_K(0) = int_0^1 (c - x) / sqrt((1-x)(s-x)(b-x)(N-x)) dx
        # Substitute x = 1 - t^2, t in (0, 1), dx / sqrt(1-x) = 2 dt!
        g0 = 0.0
        for j in range(steps):
            t = (j + 0.5) / steps
            x = 1.0 - t * t
            g0 += (2.0 / steps) * (c_val - x) / sqrt((s_v - x) * (b_v - x) * (N_v - x))
        return c_val, g0

    c_v, g0 = num_greens_g0(s_l1, b_l1, N_l1)
    d_lower = log(1.0 / float(eps)) / g0
    print(f"    Green's function c={c_v:.1f}, g_K(0)={g0:.6f}, theoretical degree lower bound >= {d_lower:.1f} (vs Q1*Q2 deg {d1+d2})")


# ---------------------------------------------------------------------------
# 6. Joint adaptive GT / comparison tree-walk simulation (planted_xor 260-275)
# ---------------------------------------------------------------------------

def test_joint_adaptive_gt_protocol():
    print("\n=== 6. Joint Adaptive Comparison Protocol Simulation (planted_xor 260-275) ===")
    rng = Random(424242)

    # Build an adaptive sequence of L=5 comparisons on d=12 bit strings
    # (including exact equalities, adjacent values, adaptive branching depending
    # on prior outcomes, and invalid-path default extensions!)
    L_comp = 5
    d_bits = 12
    subdiv_depth = ceil(log2(d_bits + 1))  # max binary subdiv steps
    # Common depth d0: per comparison, subdiv_depth + 1 steps (pad each comparison
    # cleanly so every comparison has identical depth, or pad at the end).
    # We'll follow lines 268-274 literally: pad to common depth d0 and append chain!

    def make_instance(seed):
        r_inst = Random(seed)
        # Adaptive oracle: given completed outcomes tuple of ('<', '>', '='),
        # returns (a_bits, b_bits) of length d_bits
        cache = {}
        def get_pair(outcomes):
            if outcomes not in cache:
                t = len(outcomes)
                # Force occasional equalities and near-ties
                mode = r_inst.randrange(4)
                a = r_inst.randrange(1 << d_bits)
                if mode == 0:
                    b = a  # exact equality!
                elif mode == 1:
                    b = a ^ 1  # differ only in last bit
                elif mode == 2:
                    b = a ^ (1 << (d_bits - 1))  # differ in first bit
                else:
                    b = r_inst.randrange(1 << d_bits)
                cache[outcomes] = (
                    format(a, f"0{d_bits}b"),
                    format(b, f"0{d_bits}b"),
                )
            return cache[outcomes]
        return get_pair

    # Tree representation: a node is a path (list of edges from root).
    # Each node state:
    #   completed: tuple of (ell, c_a, c_b) where ell==d_bits has c_a=c_b=None
    #   interval: (l, r) for current comparison, or None if in padding/terminal chain
    #   pad_step: int >= 0 once all L_comp comparisons are completed
    #   invalid_flag: bool (set if equal bits were sent at a singleton ell < d_bits)
    def outcomes_of(completed):
        out = []
        for ell, ca, cb in completed:
            if ell == d_bits:
                out.append('=')
            elif ca < cb:
                out.append('<')
            elif ca > cb:
                out.append('>')
            else:
                out.append('INVALID')
        return tuple(out)

    def true_path_for(get_pair, d0):
        """Construct the unique true path up to depth d0 + 1000."""
        path = []
        completed = ()
        interval = (0, d_bits)
        pad_step = 0
        node = (completed, interval, pad_step, False)
        path.append(node)
        while len(completed) < L_comp:
            a, b = get_pair(outcomes_of(completed))
            l, r = interval
            if l < r:
                m = (l + r) // 2
                if a[:m + 1] == b[:m + 1]:
                    interval = (m + 1, r)
                else:
                    interval = (l, m)
            else:
                ell = l
                if ell == d_bits:
                    completed = completed + ((d_bits, None, None),)
                else:
                    completed = completed + ((ell, a[ell], b[ell]),)
                interval = (0, d_bits) if len(completed) < L_comp else None
            node = (completed, interval, pad_step, False)
            path.append(node)
        assert len(path) - 1 <= d0
        return path  # terminal node is at depth len(path)-1 <= d0; chain extends deterministically

    def is_on_true_path(node, true_prefix, d0):
        depth = node_depth(node, d0)
        if depth < len(true_prefix):
            return node == true_prefix[depth]
        # On terminal chain of true leaf
        true_leaf = true_prefix[-1]
        return (node[0] == true_leaf[0] and node[1] is None and not node[3])

    def node_depth(stack):
        return len(stack) - 1

    # Compute true d0 bound: each comparison takes at most ceil(log2(d+1)) + 1 steps
    d0 = L_comp * (subdiv_depth + 1)

    def eq_test_with_fault(s1, s2, rng_loc, force_fault=False):
        if s1 == s2:
            return True, False  # parity fingerprint has 0 false-negative error!
        if force_fault:
            return True, True
        # 12 independent public parity fingerprints
        mistake = (rng_loc.randrange(4096) == 0)
        return mistake, mistake

    # Run 200 trials: 100 normal random coins + 100 with INJECTED adversarial faults
    # (up to floor(u/4) - 1 bad steps!) verifying exact progress invariant EVERY step!
    delta_target = 1e-6
    u_steps = 2 * d0 + 2 * ceil(log2(1 / delta_target)) + 2
    max_bad_allowed = (u_steps - 1) // 4

    for trial in range(200):
        get_pair = make_instance(1000 + trial)
        true_prefix = []
        # Build true path explicitly
        completed = ()
        interval = (0, d_bits)
        true_prefix.append((completed, interval, 0, False))
        while len(completed) < L_comp:
            a, b = get_pair(outcomes_of(completed))
            l, r = interval
            if l < r:
                m = (l + r) // 2
                interval = (m + 1, r) if a[:m + 1] == b[:m + 1] else (l, m)
            else:
                if l == d_bits:
                    completed = completed + ((d_bits, None, None),)
                else:
                    completed = completed + ((l, a[l], b[l]),)
                interval = (0, d_bits) if len(completed) < L_comp else None
            true_prefix.append((completed, interval, 0, False))
        true_outcomes = outcomes_of(true_prefix[-1][0])

        # Inject deterministic adversarial fault schedule on second 100 trials
        inject_steps = set()
        if trial >= 100:
            inject_steps = set(rng.sample(range(u_steps), max_bad_allowed))

        stack = [((), (0, d_bits), 0, False)]  # root at depth 0
        bad_count = 0

        def progress(stk):
            # Find deepest ancestor on true path
            anc_depth = 0
            for idx, nd in enumerate(stk):
                if idx < len(true_prefix):
                    on_true = (nd == true_prefix[idx])
                else:
                    on_true = (nd[0] == true_prefix[-1][0] and nd[1] is None and not nd[3])
                if on_true:
                    anc_depth = idx
                else:
                    break
            dist = (len(stk) - 1) - anc_depth
            return anc_depth - dist

        phi = progress(stack)
        assert phi == 0

        for step in range(u_steps):
            node = stack[-1]
            comp, interv, pstep, inv = node
            step_had_fault = False
            force = (step in inject_steps)

            # Check 1: local next-bit claims (exact, 0 error)
            cond1 = (not inv)
            pref_A = []
            pref_B = []
            for idx_c, (ell, ca, cb) in enumerate(comp):
                prior_out = outcomes_of(comp[:idx_c])
                a_i, b_i = get_pair(prior_out)
                if ell < d_bits:
                    if ca == cb or a_i[ell] != ca or b_i[ell] != cb:
                        cond1 = False
                pref_A.append(a_i[:ell])
                pref_B.append(b_i[:ell])

            # Check 2: concatenated prefix equality (including current l bits)
            if interv is not None:
                a_cur, b_cur = get_pair(outcomes_of(comp))
                l_cur, r_cur = interv
                pref_A.append(a_cur[:l_cur])
                pref_B.append(b_cur[:l_cur])
            cat_A = "".join(pref_A)
            cat_B = "".join(pref_B)
            eq2, fault2 = eq_test_with_fault(cat_A, cat_B, rng, force_fault=force)
            step_had_fault |= fault2

            # Check 3: if interv is not None and r < d_bits, test inequality of first r+1 bits
            cond3 = True
            if interv is not None and interv[1] < d_bits:
                eq3, fault3 = eq_test_with_fault(
                    a_cur[:interv[1] + 1], b_cur[:interv[1] + 1], rng, force_fault=force
                )
                cond3 = (not eq3)
                step_had_fault |= fault3

            # Verify necessity & sufficiency of exact conditions (when no fault)
            exact_on_true = (progress(stack) == len(stack) - 1)
            exact_conds = cond1 and (cat_A == cat_B) and (
                True if (interv is None or interv[1] == d_bits)
                else (a_cur[:interv[1] + 1] != b_cur[:interv[1] + 1])
            )
            assert exact_on_true == exact_conds, f"Invariant mismatch at trial {trial} step {step}"

            if not (cond1 and eq2 and cond3):
                # Move up (stay at root if at root)
                if len(stack) > 1:
                    stack.pop()
            else:
                # Next step down
                if interv is None:
                    # Deterministic step down padding/terminal chain
                    stack.append((comp, None, pstep + 1, False))
                else:
                    l_cur, r_cur = interv
                    if l_cur < r_cur:
                        m = (l_cur + r_cur) // 2
                        eq_m, fault_m = eq_test_with_fault(
                            a_cur[:m + 1], b_cur[:m + 1], rng, force_fault=force
                        )
                        step_had_fault |= fault_m
                        next_interv = (m + 1, r_cur) if eq_m else (l_cur, m)
                        stack.append((comp, next_interv, 0, False))
                    else:
                        ell = l_cur
                        if ell == d_bits:
                            new_comp = comp + ((d_bits, None, None),)
                            new_interv = (0, d_bits) if len(new_comp) < L_comp else None
                            stack.append((new_comp, new_interv, 0, False))
                        else:
                            ca, cb = a_cur[ell], b_cur[ell]
                            new_comp = comp + ((ell, ca, cb),)
                            new_interv = (0, d_bits) if len(new_comp) < L_comp else None
                            stack.append((new_comp, new_interv, 0, ca == cb))

            new_phi = progress(stack)
            if step_had_fault:
                bad_count += 1
                assert new_phi >= phi - 1, f"Bad step lost >1: {phi} -> {new_phi}"
            else:
                assert new_phi == phi + 1, f"Good step didn't add +1: {phi} -> {new_phi}"
            phi = new_phi

        assert bad_count < u_steps / 4
        assert phi > d0
        # Must be on the TRUE terminal chain!
        assert stack[-1][1] is None and not stack[-1][3]
        assert outcomes_of(stack[-1][0]) == true_outcomes

    print(f"  PASS: 200 trials (100 random + 100 adversarial with {max_bad_allowed} faults/{u_steps} steps);")
    print(f"        exact necessity/sufficiency & progress invariant verified on every step!")


# ---------------------------------------------------------------------------
# 7. Distinct-symbol encoding check (planted_xor.md lines 249-259)
# ---------------------------------------------------------------------------

def test_distinct_encoding():
    print("\n=== 7. Distinct-Symbol Encoding & Reuse Check (planted_xor 249-259) ===")
    # Check minimum N where R = floor(N^4 / 100) >= 1 and encoding works
    for N in range(4, 20):
        M = N**4
        R = M // 100
        m0 = (N - 1) // 2
        assert R >= m0, f"R={R} < m0={m0} at N={N}"
        # Extreme values x, y in [0, R): test 0 and R-1 plus random distinct
        rng = Random(N)
        xs = list(range(m0)) if m0 <= 2 else [0, R - 1] + rng.sample(range(1, R - 1), m0 - 2)
        for j in range(m0 + 1):
            # Plant j matches from xs, rest disjoint
            rem = [u for u in range(R) if u not in xs]
            if len(rem) < m0 - j:
                continue
            ys = xs[:j] + rng.sample(rem, m0 - j)
            rows = [(-16 * R) % M] + [4 * R + x for x in xs] + [12 * R - y for y in ys] + [25 * R] * (N - 1 - 2 * m0)
            assert len(set(rows)) == N
            # Check ALL unordered triples (including reuse i1 <= i2 <= i3!)
            all_hits = []
            for i1 in range(N):
                for i2 in range(i1, N):
                    for i3 in range(i2, N):
                        if (rows[i1] + rows[i2] + rows[i3]) % M == 0:
                            all_hits.append((i1, i2, i3))
            # Every hit must use target 0, one Alice row in [1..m0], one Bob row in [m0+1..2*m0]
            assert len(all_hits) == j
            for i1, i2, i3 in all_hits:
                assert i1 == 0 and 1 <= i2 <= m0 < i3 <= 2 * m0
    print("  PASS: Distinct encoding verified for all N=4..19 including index reuse & non-target triples.")


if __name__ == "__main__":
    test_formal_polynomial_and_norms()
    test_valid_edges_and_sharpenings()
    test_empty_heads_and_invalid_tiers()
    test_arbitrary_decoder_end_to_end()
    test_sharpened_L1_and_chebyshev_S()
    test_joint_adaptive_gt_protocol()
    test_distinct_encoding()
    print("\nALL STRESS TESTS PASSED.")
