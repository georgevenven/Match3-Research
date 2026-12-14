#!/usr/bin/env python3
"""
Verification and numerical test suite for sprint/SuperCounts/proof.md.
Uses only the Python standard library (fractions, decimal, itertools, math, random).
"""

import cmath
import itertools
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction


def test_lemma1_and_theorem1_superincreasing():
    """Verify Deterministic-Filler Decoupling & Single-Row Superincreasing exact probability."""
    # Parameters: N=40, 8 ordinary symbols, 5 superincreasing levels + 3 lower levels, filler F
    rng = random.Random(42)
    h = 5
    q = 1.0
    theta = Fraction(1, 3)
    # Superincreasing levels with consecutive gap >= 6 (e^6 > 400 >> 2*h*max|v-theta|/min|v-theta|)
    ks = [30.0, 24.0, 18.0, 12.0, 6.0, 0.0, -1.0, -2.0]
    k_star = 6.0
    vs = [Fraction(rng.randint(1, 5), 1) for _ in range(8)]
    k_F = 20.0
    v_F = Fraction(7, 1)
    N = 40
    tau = 1e-3

    # Exact enumeration over all 2^8 ordinary count vectors m in {1, 2}^8 with m_F = N - sum(m)
    hits_exact = 0
    for bits in itertools.product([1, 2], repeat=8):
        m_F = N - sum(bits)
        val = m_F * (float(v_F - theta)) * math.exp(q * (k_F - k_star))
        for m_j, k_j, v_j in zip(bits, ks, vs):
            val += m_j * (float(v_j - theta)) * math.exp(q * (k_j - k_star))
        if abs(val) <= tau:
            hits_exact += 1

    # Also test with an adversarial target shift c_0 that hits at least one vector
    ref_bits = (1, 2, 1, 2, 1, 2, 1, 2)
    ref_mF = N - sum(ref_bits)
    ref_val = ref_mF * (float(v_F - theta)) * math.exp(q * (k_F - k_star))
    for m_j, k_j, v_j in zip(ref_bits, ks, vs):
        ref_val += m_j * (float(v_j - theta)) * math.exp(q * (k_j - k_star))

    # Fix outside counts (indices 5,6,7) and fix m_F = ref_mF: at most 1 assignment on 0..4 works
    hits_fixed_mF = 0
    for top_bits in itertools.product([1, 2], repeat=h):
        bits = top_bits + ref_bits[h:]
        val = ref_mF * (float(v_F - theta)) * math.exp(q * (k_F - k_star))
        for m_j, k_j, v_j in zip(bits, ks, vs):
            val += m_j * (float(v_j - theta)) * math.exp(q * (k_j - k_star))
        if abs(val - ref_val) <= tau:
            hits_fixed_mF += 1
    assert hits_fixed_mF == 1, f"Expected unique top assignment, got {hits_fixed_mF}"

    # Across ALL 2^8 vectors with true m_F = N - sum(m), hits <= (h+1) * 2^(8-h)
    hits_total_shifted = 0
    for bits in itertools.product([1, 2], repeat=8):
        m_F = N - sum(bits)
        val = m_F * (float(v_F - theta)) * math.exp(q * (k_F - k_star))
        for m_j, k_j, v_j in zip(bits, ks, vs):
            val += m_j * (float(v_j - theta)) * math.exp(q * (k_j - k_star))
        if abs(val - ref_val) <= tau:
            hits_total_shifted += 1
    prob = hits_total_shifted / (2**8)
    assert prob <= (h + 1) * (2 ** (-h)), f"Prob {prob} exceeded (h+1)*2^-h"
    print(f"[PASS] Test 1 (Superincreasing + Filler): fixed-mF hits={hits_fixed_mF}, shifted prob={prob:.5f} <= {(h+1)*2**(-h):.5f}")


def test_theorem2_isolated_top_level():
    """Verify Theorem 2: Q(K_1 - K_2) > (4a+4) ln N forces all close rows onto at most one cut."""
    N = 100
    a = 1
    Q = 1.0
    gap = (4 * a + 4) * math.log(N) + 1.0
    K1 = 0.0
    K2 = -gap / Q
    # Senders on K1 and below K2
    senders = [(K1, Fraction(3, 7), 2), (K1, Fraction(5, 7), 1),
               (K2, Fraction(10, 1), 2), (K2 - 1.0, Fraction(-10, 1), 2)]
    M1 = sum(m for k, v, m in senders if k == K1)
    V1 = sum(m * v for k, v, m in senders if k == K1)
    top_mean = float(V1 / M1)

    max_dev = 0.0
    for i in range(50):
        q = Q * (1.0 + i / 50.0)
        num = sum(m * float(v) * math.exp(q * (k - K1)) for k, v, m in senders)
        den = sum(m * math.exp(q * (k - K1)) for k, v, m in senders)
        f_q = num / den
        max_dev = max(max_dev, abs(f_q - top_mean))

    bound = 2.0 * (N ** (-3 * a - 3))
    assert max_dev <= bound, f"Deviation {max_dev} exceeded {bound}"
    # Any two cuts separated by N^{-2a} = 1e-4 cannot both be within tau + max_dev of top_mean
    assert max_dev < 0.25 * (N ** (-2 * a))
    print(f"[PASS] Test 2 (Isolated Top Level): max |f_m(q) - V1/M1| = {max_dev:.3e} <= {bound:.3e}")


def prime_factors(n):
    facs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs


def test_theorem3_prime_triangular_anticoncentration():
    """Verify Theorem 3: greedy prime-triangular selection and exact non-vanishing lower bound."""
    # Construct values on one key level with denominators having many primes (even composite!)
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    # Build composite denominators so naive disjoint-prime assumption would fail, testing greedy!
    vals = [
        Fraction(1, 2 * 3),
        Fraction(5, 3 * 5),
        Fraction(1, 5 * 7),
        Fraction(3, 7 * 11),
        Fraction(2, 11 * 13),
        Fraction(4, 13 * 17),
        Fraction(1, 17 * 19),
        Fraction(3, 19 * 23),
        Fraction(2, 23 * 29),
        Fraction(5, 29 * 31),
        Fraction(1, 31 * 37),
    ]
    # Compute lcm and its prime powers
    lcm_facs = {}
    for v in vals:
        for p, e in prime_factors(v.denominator).items():
            lcm_facs[p] = max(lcm_facs.get(p, 0), e)

    # Greedy triangular selection from Theorem 3
    active_primes = set(lcm_facs.keys())
    selected_idx = []
    selected_primes = []
    while active_primes:
        p = min(active_primes)
        e_p = lcm_facs[p]
        # Pick a sender whose denominator achieves p^{e_p}
        idx = next(i for i, v in enumerate(vals) if prime_factors(v.denominator).get(p, 0) == e_p)
        selected_idx.append(idx)
        selected_primes.append(p)
        for q in prime_factors(vals[idx].denominator):
            active_primes.discard(q)

    t = len(selected_idx)
    assert t >= 4, f"Expected at least 4 triangular senders, got {t}"

    # Verify triangularity property: p_u does not divide b_{j_r} for r < u
    for u in range(t):
        p_u = selected_primes[u]
        for r in range(u):
            assert vals[selected_idx[r]].denominator % p_u != 0

    # Exhaustively check ALL nonzero d in {-1, 0, 1}^t with sum(d) == 0
    prod_b = 1
    for i in selected_idx:
        prod_b *= vals[i].denominator
    min_abs = None
    checked = 0
    for d in itertools.product([-1, 0, 1], repeat=t):
        if not any(d) or sum(d) != 0:
            continue
        checked += 1
        s = sum(d[r] * vals[selected_idx[r]] for r in range(t))
        assert s != 0, f"Found vanishing combination {d}!"
        val_abs = abs(s)
        assert val_abs >= Fraction(1, prod_b)
        if min_abs is None or val_abs < min_abs:
            min_abs = val_abs
    print(f"[PASS] Test 3 (Prime-Triangular): t={t}, checked {checked} zero-sum combos, min |sum| = {float(min_abs):.3e} >= {1/prod_b:.3e}")


def test_theorem4_strip_analyticity_and_bombieri_pila():
    """Verify Lemma 2 (Uniform Strip Analyticity) & Theorem 4 (Cauchy-Binet determinant vanishing)."""
    # Strip analyticity check
    N = 100
    a = 1
    Q = 1.5
    W_U = 12.0
    ks = [0.0, -0.5, -2.0, -5.0, -W_U / Q]
    vs = [90.0, -80.0, 50.0, -95.0, 70.0]
    ms = [1, 2, 1, 2, 1]
    max_y = math.pi * Q / (3.0 * (W_U + 1.0))

    max_mod = 0.0
    for ix in range(11):
        x = Q / 2.0 + (2.0 * Q) * ix / 10.0
        for iy in range(-10, 11):
            y = max_y * iy / 10.0
            z = complex(x, y)
            num = sum(m * v * cmath.exp(z * k) for m, v, k in zip(ms, vs, ks))
            den = sum(m * cmath.exp(z * k) for m, k in zip(ms, ks))
            assert den.real > 0, "Denominator real part must stay strictly positive!"
            max_mod = max(max_mod, abs(num / den))
    assert max_mod <= 2.0 * (N ** a)

    # Bombieri-Pila determinant bound check in high precision Decimal
    getcontext().prec = 120
    d = 4
    monomials = [(al, be) for al in range(d + 1) for be in range(d + 1 - al)]
    D = len(monomials)  # 15
    q0 = Decimal("1.5")
    R0 = Decimal("0.2")
    delta = R0 / (Decimal(2) * Decimal(1).exp())

    # Evaluate exact softmax f_U at D points in [q0 - delta/2, q0 + delta/2]
    qs = [q0 - delta / 2 + delta * i / (D - 1) for i in range(D)]
    def f_dec(q):
        ks_d = [Decimal(0), Decimal("-0.5"), Decimal("-1.0"), Decimal("-2.0")]
        vs_d = [Decimal("1"), Decimal("2"), Decimal("-1"), Decimal("3")]
        ms_d = [Decimal(1), Decimal(2), Decimal(1), Decimal(2)]
        num = sum(m * v * (q * k).exp() for m, v, k in zip(ms_d, vs_d, ks_d))
        den = sum(m * (q * k).exp() for m, k in zip(ms_d, ks_d))
        return num / den

    M = []
    for q in qs:
        y = f_dec(q)
        row = [(Decimal(1) if al == 0 else q**al) * (Decimal(1) if be == 0 else y**be) for al, be in monomials]
        M.append(row)

    # Compute |det(M)| via Gaussian elimination
    A = [row[:] for row in M]
    det = Decimal(1)
    for col in range(D):
        piv = max(range(col, D), key=lambda r: abs(A[r][col]))
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        for r in range(col + 1, D):
            f = A[r][col] / A[col][col]
            for c in range(col, D):
                A[r][c] -= f * A[col][c]

    log10_det = float(abs(det).ln() / Decimal(10).ln())
    # Compare with theoretical decay (1/(4e))^{D(D-1)/2}
    rho = Decimal(1) / (Decimal(4) * Decimal(1).exp())
    log10_rho_binom = float((D * (D - 1) // 2) * rho.ln() / Decimal(10).ln())
    assert log10_det < -60.0, f"Expected tiny Bombieri-Pila determinant, got 10^{log10_det:.1f}"
    print(f"[PASS] Test 4 (Strip Analyticity + Bombieri-Pila): max|f_U|={max_mod:.2f} <= {2*N**a}, log10|det|={log10_det:.1f} (decay scale {log10_rho_binom:.1f})")


def test_theorem5_unipotent_operator():
    """Verify Theorem 5: exact annihilation and unipotent inverse bound for rational curves."""
    # Test on polynomial basis {(z - q*)^k / k!} for degree d=3, t=4 levels
    d = 3
    deltas = [Fraction(0), Fraction(-1, 2), Fraction(-3, 2), Fraction(-5, 2)]
    # Check T_Delta = (Delta * I + N)^{d+1} and its exact inverse on R_{<=d}[z]
    def mat_mul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def mat_pow(A, p):
        n = len(A)
        res = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for _ in range(p):
            res = mat_mul(res, A)
        return res

    # Shift matrix N in basis {(z-q*)^k / k!}: N[i][i+1] = 1
    N_mat = [[Fraction(1 if j == i + 1 else 0) for j in range(d + 1)] for i in range(d + 1)]
    for Delta in [Fraction(-1, 2), Fraction(3, 4), Fraction(-2, 3)]:
        # T_Delta = (Delta * I + N)^{d+1}
        A = [[(Delta if i == j else Fraction(0)) + N_mat[i][j] for j in range(d + 1)] for i in range(d + 1)]
        T = mat_pow(A, d + 1)
        # Explicit inverse formula from Theorem 5: Delta^{-(d+1)} sum_{k=0}^d (-1)^k C(d+k, k) Delta^{-k} N^k
        T_inv = [[Fraction(0) for _ in range(d + 1)] for _ in range(d + 1)]
        for k in range(d + 1):
            coeff = ((-1) ** k) * math.comb(d + k, k) * (Delta ** (-(d + 1 + k)))
            Nk = mat_pow(N_mat, k)
            for i in range(d + 1):
                for j in range(d + 1):
                    T_inv[i][j] += coeff * Nk[i][j]
        prod = mat_mul(T, T_inv)
        for i in range(d + 1):
            for j in range(d + 1):
                assert prod[i][j] == Fraction(1 if i == j else 0), "Unipotent inverse identity failed!"
        # Verify norm bound
        norm_inf = max(sum(abs(T_inv[i][j]) for j in range(d + 1)) for i in range(d + 1))
        bound = (Fraction(4) / min(Fraction(1), abs(Delta))) ** (2 * d + 1)
        assert norm_inf <= bound, f"Norm {float(norm_inf)} exceeded {float(bound)}"

    # Verify exact annihilation of all l != l* and exact action on l* numerically
    # F_1(z) = sum_l (a_l V(z) - b_l U(z)) e^{z Delta_l}
    # For U(z) = z^2 + 1, V(z) = z + 2, d=2, check L_{l*} kills other terms
    # Using exact polynomial-exponential differentiation
    def diff_poly_exp(poly, lam):
        # d/dz (sum c_k z^k e^{lam z}) = sum (lam c_k + (k+1) c_{k+1}) z^k e^{lam z}
        out = [lam * poly[k] + ((k + 1) * poly[k + 1] if k + 1 < len(poly) else Fraction(0))
               for k in range(len(poly))]
        return out

    def apply_factor(poly, lam, shift):
        # Apply (d/dz - shift) to poly(z) e^{lam z}
        dp = diff_poly_exp(poly, lam)
        return [dp[k] - shift * poly[k] for k in range(len(poly))]

    U_p = [Fraction(1), Fraction(0), Fraction(1)]  # 1 + z^2
    V_p = [Fraction(2), Fraction(1), Fraction(0)]  # 2 + z
    d_test = 2
    a_c = [Fraction(1), Fraction(-2), Fraction(3)]
    b_c = [Fraction(-1), Fraction(1), Fraction(1)]
    dels = [Fraction(0), Fraction(-1, 2), Fraction(-3, 2)]
    l_star = 1

    # Apply prod_{l != l_star} (d/dz - dels[l])^{d_test + 1} to each term m
    for m in range(3):
        p = [a_c[m] * V_p[k] - b_c[m] * U_p[k] for k in range(d_test + 1)]
        for l in range(3):
            if l == l_star:
                continue
            for _ in range(d_test + 1):
                p = apply_factor(p, dels[m], dels[l])
        if m != l_star:
            assert all(c == 0 for c in p), f"Term {m} was not annihilated: {p}"
        else:
            assert any(c != 0 for c in p), "Target term l* unexpectedly vanished!"
    print("[PASS] Test 5 (Unipotent Operator): exact inverse identity, norm bound, and annihilation verified")


def test_theorem6_pairing_and_schwarzian():
    """Verify Theorem 6: Leading-Pair Claim + Schwarzian derivative invariant for s_U = 2."""
    # Part A: Test the 5-line Leading-Pair Claim on random sets M of size > 2^(t/2 + 1)
    rng = random.Random(123)
    t = 6
    vs = [1, 2, 3, 1, 2, 3]  # Every value class has size 2 <= t/2 = 3
    ks = [10, 9, 7, 4, 2, 0]
    all_vecs = list(itertools.product([1, 2], repeat=t))
    for trial in range(25):
        M = rng.sample(all_vecs, (1 << (t // 2 + 1)) + 1)  # size 17 > 2^4 = 16
        # Follow the exact proof construction
        l1 = next(idx for idx in range(t) if len({m[idx] for m in M}) == 2)
        M1 = [m for m in M if m[l1] == 1]
        M2 = [m for m in M if m[l1] == 2]
        if len(M2) > len(M1):
            M1, M2 = M2, M1
        assert len(M1) > (1 << (t // 2))
        C_star = [idx for idx in range(t) if vs[idx] == vs[l1]]
        seen = {}
        m0 = m2 = None
        for m in M1:
            key = tuple(m[idx] for idx in C_star)
            if key in seen:
                m0, m2 = seen[key], m
                break
            seen[key] = m
        assert m0 is not None and m2 is not None
        m1 = M2[0]
        d = [m1[i] - m0[i] for i in range(t)]
        dp = [m2[i] - m0[i] for i in range(t)]
        l2 = next(idx for idx in range(t) if dp[idx] != 0)
        assert l2 > l1 and vs[l2] != vs[l1]

        # Check all contributing pairs (l, lp) in H_{d, dp}
        target_sum = ks[l1] + ks[l2]
        hits = []
        for l in range(t):
            for lp in range(t):
                coeff = d[l] * dp[lp] * (vs[l] - vs[lp])
                if coeff != 0:
                    s = ks[l] + ks[lp]
                    assert s <= target_sum, f"Found sum {s} > target {target_sum}"
                    if s == target_sum:
                        hits.append((l, lp, coeff))
        assert len(hits) == 1 and hits[0][0] == l1 and hits[0][1] == l2

    # Part B: Verify Schwarzian derivative S(f_U) == -Delta^2 / 2 for s_U = 2
    getcontext().prec = 80
    Delta = Decimal("1.37")
    V1, M1, V2, M2 = Decimal("3.1"), Decimal("2"), Decimal("-1.7"), Decimal("5")
    h_step = Decimal("1e-18")
    def f2(q):
        e = (q * Delta).exp()
        return (V1 * e + V2) / (M1 * e + M2)
    q_test = Decimal("1.23")
    # High-precision finite differences for f', f'', f'''
    fp = (f2(q_test + h_step) - f2(q_test - h_step)) / (2 * h_step)
    fpp = (f2(q_test + h_step) - 2 * f2(q_test) + f2(q_test - h_step)) / (h_step ** 2)
    fppp = (f2(q_test + 2 * h_step) - 2 * f2(q_test + h_step) + 2 * f2(q_test - h_step) - f2(q_test - 2 * h_step)) / (2 * h_step ** 3)
    schwarzian = fppp / fp - Decimal("1.5") * ((fpp / fp) ** 2)
    expected = -(Delta ** 2) / 2
    err = abs(schwarzian - expected)
    assert err < Decimal("1e-20"), f"Schwarzian mismatch: err={err}"
    print(f"[PASS] Test 6 (Pairing Leading-Pair + Schwarzian): 25/25 trials unique max pair; |S(f_U) + Delta^2/2| = {float(err):.2e}")


def inv_norm_inf_dec(M):
    n = len(M)
    A = [row[:] + [Decimal(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        d = A[col][col]
        A[col] = [x / d for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(2 * n)]
    return max(sum(abs(A[r][n + c]) for c in range(n)) for r in range(n))


def test_frontier_conditioning_and_real_barrier():
    """Verify Frontier Conjecture scaling (deg_y >= 2) and Proposition 1 (real-operand barrier)."""
    getcontext().prec = 180

    # Part A: Check sqrt(q) and sqrt(q + 10^6) linear-in-t exponent scaling
    for name, fn in [("sqrt(q)", lambda q: q.sqrt()), ("sqrt(q+1e6)", lambda q: (q + Decimal("1e6")).sqrt())]:
        ratios = []
        for t in [2, 4, 6]:
            delta = Decimal(1) / t
            qs = [Decimal(1) + delta * i / (2 * t - 1) for i in range(2 * t)]
            ks = [-Decimal(l) for l in range(t)]
            M = []
            for q in qs:
                row = [(q * k).exp() for k in ks]
                p = fn(q)
                row += [p * v for v in row]
                M.append(row)
            l10 = float(inv_norm_inf_dec(M).ln() / Decimal(10).ln())
            ratios.append((t, l10))
        # Verify growth is sub-quadratic (l10(6)/36 < l10(2)/4)
        assert ratios[2][1] / 36.0 < ratios[0][1] / 4.0

    # Part B: Verify Proposition 1 (exact zero-sum (h+1)-column block over R)
    h = 4
    qs = [Decimal(1) + Decimal(i) / 10 for i in range(h)]
    ks = [-Decimal(l) / 2 for l in range(h + 1)]
    # Solve sum_{l=0}^h v_l e^{q_i k_l} = 0 with v_h = 1
    E_sq = [[(q * ks[l]).exp() for l in range(h)] for q in qs]
    rhs = [-(q * ks[h]).exp() for q in qs]
    # Solve E_sq * v = rhs
    aug = [E_sq[i][:] + [rhs[i]] for i in range(h)]
    for col in range(h):
        piv = max(range(col, h), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        d = aug[col][col]
        aug[col] = [x / d for x in aug[col]]
        for r in range(h):
            if r != col:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(h + 1)]
    vs_real = [aug[i][h] for i in range(h)] + [Decimal(1)]
    max_res = max(abs(sum(vs_real[l] * (q * ks[l]).exp() for l in range(h + 1))) for q in qs)
    assert max_res < Decimal("1e-150"), f"Block sum residual too large: {max_res}"
    print(f"[PASS] Test 7 (Frontier + Real Barrier): sub-quadratic deg_y>=2 scaling verified; real (h+1)-block residual={float(max_res):.2e}")


if __name__ == "__main__":
    test_lemma1_and_theorem1_superincreasing()
    test_theorem2_isolated_top_level()
    test_theorem3_prime_triangular_anticoncentration()
    test_theorem4_strip_analyticity_and_bombieri_pila()
    test_theorem5_unipotent_operator()
    test_theorem6_pairing_and_schwarzian()
    test_frontier_conditioning_and_real_barrier()
    print("ALL 7 TEST SUITES PASSED.")
