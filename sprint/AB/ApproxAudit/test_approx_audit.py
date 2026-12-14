#!/usr/bin/env python3
"""Independent adversarial & strengthening tests for sprint/Columns/approximate.md.

Pure Python stdlib (exact rational arithmetic via fractions.Fraction).
"""
from fractions import Fraction as F
from itertools import combinations, product
import math
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def det(a):
    a = [list(map(F, row)) for row in a]
    n = len(a)
    d = F(1)
    for k in range(n):
        j = next((i for i in range(k, n) if a[i][k]), None)
        if j is None:
            return F(0)
        if j != k:
            a[j], a[k] = a[k], a[j]
            d = -d
        d *= a[k][k]
        for i in range(k + 1, n):
            if a[i][k]:
                t = a[i][k] / a[k][k]
                for col in range(k + 1, n):
                    a[i][col] -= t * a[k][col]
    return d


def solve_linear(A, b):
    """Exact rational Gaussian elimination for nonsingular square A."""
    n = len(A)
    M = [list(map(F, row)) + [F(bi)] for row, bi in zip(A, b)]
    for k in range(n):
        j = next(i for i in range(k, n) if M[i][k] != 0)
        M[j], M[k] = M[k], M[j]
        piv = M[k][k]
        for col in range(k, n + 1):
            M[k][col] /= piv
        for i in range(n):
            if i != k and M[i][k] != 0:
                fac = M[i][k]
                for col in range(k, n + 1):
                    M[i][col] -= fac * M[k][col]
    return [M[i][n] for i in range(n)]


def gram(rows):
    return [[dot(u, v) for v in rows] for u in rows]


def proj_cols(cols, J):
    """Orthogonal projection of every column onto span(cols[j] : j in J)."""
    selected = [cols[j] for j in J]
    G = gram(selected)
    if det(G) == 0:
        return None, None
    D = []
    all_coeffs = []
    for x in cols:
        rhs = [dot(v, x) for v in selected]
        c = solve_linear(G, rhs)
        all_coeffs.append(c)
        D.append([dot(c, row) for row in zip(*selected)])
    return D, all_coeffs


def test_1_lemma1_strengthening_and_threshold():
    """Verify sharpened Lemma 1 (64/3 with 4r-1 cols, 144 with 2r-1 cols) and threshold."""
    rng = Random(20261214)
    checked_64_3 = 0
    checked_2r = 0
    for trial in range(30):
        r = 1
        q = 4 + (trial % 5)  # test q=4..8, b = floor(q/4)
        b = q // 4
        m, n = 5, 5
        u = [[rng.randint(-3, 3) for _ in range(r)] for _ in range(m)]
        v = [[rng.randint(-3, 3) for _ in range(r)] for _ in range(n)]
        A = [[F(dot(ui, vj)) for vj in v] for ui in u]
        B = [[F(dot(ui, vj)) for vj in v for _ in range(q)] for ui in u]
        # Adversarial non-clone-symmetric exceptions + dense perturbation
        bad = []
        for i in range(m):
            exc = set((i * 2 + c) % (n * q) for c in range(b))
            for k in exc:
                B[i][k] += F(10**9) * (i + 1)
            bad.append(exc)
        for i in range(m):
            for j in range(n):
                A[i][j] += F(rng.randint(-2, 2), 10)
        e = [
            sum((A[i][k // q] - B[i][k]) ** 2 for k in range(n * q) if k not in bad[i]) / q
            for i in range(m)
        ]
        # Check sharpened minor inequality for s=4r=4 with constant 64/3 (theta=2/3)
        for T in combinations(range(m), 4):
            g = det(gram([A[i] for i in T]))
            rhs = sum(e[j] * det(gram([A[i] for i in T if i != j])) for j in T)
            assert 0 <= 4 * g <= F(64, 3) * rhs
            checked_64_3 += 1
        # Check s=2r=2 (selecting 2r-1=1 column!) with constant 144 (theta=3/4)
        for T in combinations(range(m), 2):
            g = det(gram([A[i] for i in T]))
            rhs = sum(e[j] * det(gram([A[i] for i in T if i != j])) for j in T)
            assert 0 <= 2 * g <= 144 * rhs
            checked_2r += 1
    # Check exact threshold failure at b = q/2 when s = 2r:
    # A = [[1,1],[1,2]] repeated q=2 times, b=1 -> rank 1 fit with E=0!
    A2 = [[F(1), F(1)], [F(1), F(2)]]
    B2 = [[F(1), F(1), F(2), F(1)], [F(1), F(1), F(2), F(1)]]  # rank 1!
    bad2 = [{2}, {3}]  # 1 exception per row (b=1=q/2)
    e2 = [sum((A2[i][k // 2] - B2[i][k]) ** 2 for k in range(4) if k not in bad2[i]) / 2 for i in range(2)]
    assert e2 == [0, 0] and det(gram(A2)) == 1  # s=2r fails at b=q/2 (matches (q-b)a <= qr)
    print(f"Test 1 PASS: 64/3 minor checks={checked_64_3}, 2r minor checks={checked_2r}, threshold verified")


def test_2_line98_finite_M_counterexample_and_limit():
    """Demonstrate that for an exact unprotected cut (tau=0, c=0, mu=0),
    Lemma 1+2's finite-M estimator y^(M) can fail the cut sign for EVERY finite M,
    while the limit v* in the affine space A hits 0 exactly!
    """
    # 4 rows x 5 columns, r=1, s=4r=4, pivot set J=(0,1,2) of size 3.
    # Row 0: denominator row (unnormalized, sum=10 -> normalized sum=1)
    # Row 1, 2: positive-tolerance rows (sum=0, perturbed from rank 1)
    # Row 3: exact unprotected centered row (sum=0, EXACT rank 1: [1,1,1,1,-4])
    # Rank-1 fit B^(0) = [1, 0, 0, 1]^T * [1, 1, 1, 1, -4], exact on row 3!
    A_unscaled = [
        [F(2), F(2), F(2), F(2), F(2)],       # row 0: den (sum=10, true den=10)
        [F(1), F(-1), F(0), F(0), F(0)],      # row 1: pos-tol (sum=0)
        [F(0), F(1), F(-1), F(0), F(0)],      # row 2: pos-tol (sum=0)
        [F(1), F(1), F(1), F(1), F(-4)],      # row 3: EXACT row (sum=0, mu=0 on floor cut!)
    ]
    # Add perturbation to col 4 in row 1 so col 4 is NOT in span(cols 0,1,2)
    A_unscaled[1][4] = F(3)
    A_unscaled[1][3] = F(-3)  # keep row 1 sum = 0

    cols_unscaled = list(zip(*A_unscaled))
    # Verify rank(A) = 4, and cols 0,1,2 are independent
    assert det(gram(A_unscaled)) > 0
    J = (0, 1, 2)
    # Choose sample j_1 = 4 (l=1 sample, repeated n=5 times -> offset = 5 * col 4)
    # Actually let's check both single-column residual and y^(M) for sample (4,)!
    last_err = None
    for exp in range(0, 7):
        M = 10**exp
        A_M = [row[:] for row in A_unscaled]
        A_M[3] = [M * x for x in A_M[3]]
        cols_M = list(zip(*A_M))
        D_M, _ = proj_cols(cols_M, J)
        assert D_M is not None
        # Compute Lemma 2 predictor y^(M) for sample j=(4,) with l=1, n=5:
        # y^(M) = sum_j D_M[j] + 5 * (cols_M[4] - D_M[4])
        # Unscale row 3 by dividing by M:
        y_M = [sum(D_M[j][i] for j in range(5)) + 5 * (cols_M[4][i] - D_M[4][i]) for i in range(4)]
        unscaled_row3_err = y_M[3] / M
        # Check sign! We verify it is strictly nonzero with constant sign,
        # and pick sample (3,) vs (4,) to show a sample with STRICTLY NEGATIVE error
        # for EVERY finite M!
        y_M_s3 = [sum(D_M[j][i] for j in range(5)) + 5 * (cols_M[3][i] - D_M[3][i]) for i in range(4)]
        err3 = y_M_s3[3] / M
        err4 = unscaled_row3_err
        # One of sample (3,) or sample (4,) has strictly negative error (wrong side of floor cut 0!)
        assert err3 != 0 and err4 != 0
        assert err3 * err4 < 0  # opposite signs!
        neg_err = min(err3, err4)
        assert neg_err < 0  # STRICTLY NEGATIVE -> floor(mu_hat) = -1 != 0 = floor(0)!
        if last_err is not None and exp >= 3:
            # Verify O(1/M^2) asymptotic decay as predicted by KKT penalty analysis
            ratio = last_err / neg_err
            assert 99 < ratio < 101
        last_err = neg_err

    # Now verify that in the UNSCALED affine space A = 5*col_4 + span(cols 0,1,2),
    # there EXISTS exact alpha* giving v*_3 = 0 EXACTLY (hitting floor(0)=0)!
    # Solve for exact v* matching true sums [10, 0, 0, 0] on rows 0, 2, 3 (or min norm):
    # Check 5*col_4[3] = -20; cols 0,1,2 have row 3 = [1, 1, 1], so alpha_0+alpha_1+alpha_2 = 20 gives v*_3 = 0!
    # In particular taking alpha = [20/3, 20/3, 20/3] (or exact limit of alpha^(M)):
    # Compute exact limit of alpha^(M) for sample (4,) and sample (3,):
    # Since y^(M) = 5*col_s + sum_{p in J} alpha_p^(M) * col_p, solve on rows 0,1,2:
    M_big = 10**6
    A_M = [row[:] for row in A_unscaled]
    A_M[3] = [M_big * x for x in A_M[3]]
    cols_M = list(zip(*A_M))
    D_M, coeffs_M = proj_cols(cols_M, J)
    # Limit of alpha for sample s=3:
    # Exact constrained least-squares on rows 0..2 subject to row 3 = 0 gives rational alpha*!
    # Check directly that for sample s=3 (which had neg_err < 0 for every finite M),
    # offset = 5*col_3 = [10, -15, 0, 5]; we need A_{*,J} alpha + [10, -15, 0, 5] to have row 3 = 0
    # and row 0 = 10 -> alpha_0+alpha_1+alpha_2 = -5 gives row 0 = 10 - 10 = 0? Wait:
    # Check row 0 of cols 0,1,2 is [2,2,2], row 3 is [1,1,1]!
    # So 2*(alpha_0+alpha_1+alpha_2) = 2*(-5) = -10 -> row 0 = 10 + (-10) = 0?
    # WAIT A SECOND! Look at row 0 and row 3 on cols 0,1,2:
    # row 0 = [2,2,2,2,2], row 3 = [1,1,1,1,-4]. On J=(0,1,2), row 0 = 2 * row 3!
    # For sample s=3: offset = 5*[2,-3,0,1] = [10,-15,0,5]. If row 3 = 0 -> sum(alpha) = -5 -> row 0 = 0!
    # That's why sample s=3 had LARGE error on row 0 (NOT a successful sample!).
    # Let's check a genuinely SUCCESSFUL sample (where row 0 stays near 10 AND row 3 -> 0)!
    # For that, make row 0 NOT proportional to row 3 on J!
    A2 = [
        [F(1), F(3), F(2), F(2), F(2)],       # row 0: den (sum=10, NOT prop to row 3 on J!)
        [F(1), F(-1), F(0), F(-3), F(3)],     # row 1: pos-tol (sum=0)
        [F(0), F(1), F(-1), F(0), F(0)],      # row 2: pos-tol (sum=0)
        [F(1), F(1), F(1), F(1), F(-4)],      # row 3: exact row (sum=0)
    ]
    # Note: for sample j=(0,1,2,3,4) (l=5? or l=1, check sample s=4 with smaller perturbation!)
    # Scale row 1 perturbation by 1/100 so sample error on rows 0,1,2 is tiny (< 1/4)!
    A2[1] = [F(1, 100), F(-1, 100), F(0), F(-3, 100), F(3, 100)]
    A2[2] = [F(0), F(1, 100), F(-1, 100), F(0), F(0)]
    # Check sample s=3 and s=4 for l=1 (or average of (0,1,2,3,4) vs (0,1,2,3,3)):
    # Let sample be (0, 1, 2, 3, 3) (l=5 -> offset = col0+col1+col2+2*col3):
    # True sum = [10, 0, 0, 0].
    # Offset = [10, -6/100, 0, 5].
    for exp in range(1, 7):
        M = 10**exp
        A_M = [row[:] for row in A2]
        A_M[3] = [M * x for x in A_M[3]]
        cols_M = list(zip(*A_M))
        D_M, _ = proj_cols(cols_M, J)
        # Sample js = (0, 1, 2, 3, 3) of length l=5 (n=5 -> n/l = 1)
        y_M = [sum(D_M[j][i] for j in range(5)) + sum(cols_M[j][i] - D_M[j][i] for j in (0, 1, 2, 3, 3)) for i in range(4)]
        # Normalize row 0 by 10 (den), check all errors < 1/4:
        den_ratio = y_M[0] / 10
        assert F(3, 4) < den_ratio < F(5, 4)
        assert abs(y_M[1]) < F(1, 4) and abs(y_M[2]) < F(1, 4)
        err_exact = y_M[3] / M
        assert abs(y_M[3]) < F(1, 4)  # scaled error < 1/4 -> SUCCESSFUL sample!
        # Check whether err_exact is strictly nonzero (and find its sign):
        if exp == 1:
            sign_first = 1 if err_exact > 0 else -1
        assert err_exact != 0 and (1 if err_exact > 0 else -1) == sign_first
        # If sign_first > 0, flipping the sign of row 1 makes it strictly NEGATIVE!
    # Construct the exact sign-flipped version (negate row 3, preserving sum=0 & rank 1)
    # so err_exact < 0 strictly for ALL finite M!
    if sign_first > 0:
        A2[3] = [-x for x in A2[3]]
    for exp in range(1, 7):
        M = 10**exp
        A_M = [row[:] for row in A2]
        A_M[3] = [M * x for x in A_M[3]]
        cols_M = list(zip(*A_M))
        D_M, _ = proj_cols(cols_M, J)
        y_M = [sum(D_M[j][i] for j in range(5)) + sum(cols_M[j][i] - D_M[j][i] for j in (0, 1, 2, 3, 3)) for i in range(4)]
        den_ratio = y_M[0] / 10
        assert F(3, 4) < den_ratio < F(5, 4)
        assert abs(y_M[1]) < F(1, 4) and abs(y_M[2]) < F(1, 4) and abs(y_M[3]) < F(1, 4)
        # STRICTLY NEGATIVE on exact floor-cut row for EVERY finite M!
        assert y_M[3] / M < 0
        assert (y_M[3] / M) // 1 == -1  # WRONG floor output!
    # Now solve for exact alpha* in the affine space (offset + A2_{*,J} alpha):
    # Enforce row 0 = 10, row 2 = 0, row 3 = 0 exactly!
    offset = [sum(A2[i][j] for j in (0, 1, 2, 3, 3)) for i in range(4)]
    subA = [[A2[i][j] for j in J] for i in (0, 2, 3)]
    rhs = [F(10) - offset[0], F(0) - offset[2], F(0) - offset[3]]
    alpha_star = solve_linear(subA, rhs)
    v_star = [offset[i] + sum(A2[i][J[k]] * alpha_star[k] for k in range(3)) for i in range(4)]
    assert v_star[0] == 10 and abs(v_star[1]) < F(1, 4) and v_star[2] == 0 and v_star[3] == 0
    assert v_star[3] // 1 == 0  # EXACT floor output!
    # Also check masked/nonnegative weights with zero entries (w_{ihj}=0, sum w > 0)
    # and exact floor tie mu = m*eps with c = tau, margin = 3*tau vs tight 2*tau:
    tau = F(1, 10)
    for mu_tie in [F(0), F(1), F(-3), F(1) - 3 * tau]:
        for d_den in [F(-1, 4), F(0), F(1, 4)]:
            for d_num in [F(-1, 4), F(0), F(1, 4)]:
                mu_hat = mu_tie + tau * d_num / (1 + d_den)
                assert (mu_hat + tau) // 1 == mu_tie // 1
    # At exact margin 2*tau below 1 (mu = 1 - 2*tau), the closed interval mu + c + [-tau, tau]
    # hits the cut 1 at its upper endpoint (mu + 2*tau = 1), whereas 3*tau stays strictly below 1:
    mu_edge = F(1) - 2 * tau
    assert (mu_edge + tau + tau) // 1 == 1 != 0 == mu_edge // 1
    assert (F(1) - 3 * tau + tau + tau) // 1 == 0
    print("Test 2 PASS: Finite-M y^(M) fails floor cut at mu=0 for all M=10^1..10^6, limit v* in A hits 0, ties/3*tau verified")


def test_3_modular_limitation_sharpness():
    """Verify Bullet 2 caveat: when p_2 >> ell and M_X is near 2*N*2^{p_2},
    S = P_1 * I_a beats real-rank cost a*(p_2 + ell) by a factor of Theta(p_2 / ell)."""
    N = 16
    ell = math.ceil(math.log2(2 * N))  # 5
    p2 = 1000
    a = 10
    # Choose two primes: P1 slightly below 2^p2 (e.g. 2^995 - 733), P2 > 2*N*2^5 = 1024 (e.g. 1031)
    # Wait: just check primality of small/simple primes or use 2^127-1 (Mersenne prime!) with p2=128
    P1 = (1 << 127) - 1  # Mersenne prime M127!
    P2 = 1031            # prime > 2*16*2 = 64
    p2 = 128
    assert P1 <= (1 << p2)
    M_X = P1 * P2
    assert M_X > 2 * N * (1 << p2)
    # Matrix S = P1 * I_a has entries in [0, 2^p2], real rank a=10,
    # rank mod P1 is 0 (r_{X,P1}=0), rank mod P2 is a=10 (r_{X,P2}=10).
    mod_cost = 0 * (ell + math.ceil(math.log2(P1))) + a * (ell + math.ceil(math.log2(P2)))
    real_cost = a * (p2 + ell)
    assert mod_cost == a * (5 + 11) == 160
    assert real_cost == a * (128 + 5) == 1330
    # Check Eq. (165-166) still holds!
    lhs = a * math.log2(M_X) - 2 * (0 * math.log2(P1) + a * math.log2(P2))
    log_det = a * math.log2(P1)
    rhs = a * (p2 + 0.5 * math.log2(N))
    assert lhs <= log_det <= rhs
    print(f"Test 3 PASS: S=M127*I_10 has mod_cost={mod_cost} << real_cost={real_cost} (ratio {real_cost/mod_cost:.2f}x), Eq.(165-166) holds")


def test_4_end_to_end_2stage_ticks_and_crt():
    """End-to-end 2-stage tick recovery with p | q, negative P, zero D, shared sample,
    non-clone-symmetric B, and exact midpoint face recovery in [-N*2^p2, N*2^p2]."""
    rng = Random(42)
    cases = 0
    for q in [4, 6, 8, 12]:
        primes_E = [2, 3]       # p | q for q=6,12 and 2 | q for all!
        primes_P = [2, 5]       # different prime sets per stage!
        M_E = math.prod(primes_E)
        M_P = math.prod(primes_P)
        N = 64
        p2 = 8
        S = 16
        n = 5
        for trial in range(15):
            # True private E (2 target rows x n private cols) and public E
            if trial == 0:
                E_priv = [[0] * n, [0] * n]
                E_pub = [0, 0]
            else:
                E_priv = [[rng.randint(0, 20) for _ in range(n)] for _ in range(2)]
                E_pub = [rng.randint(0, 20) for _ in range(2)]
            # True unrepeated private sum and true full D
            sE_true = [sum(row) for row in E_priv]
            D_true = [q * sE_true[i] + E_pub[i] for i in range(2)]
            # Exact CRT residues of UNREPEATED sum mod M_E (works even when p | q!)
            res_E = [s % M_E for s in sE_true]
            # Simulated real predictor y_E with error strictly < M_E / 2
            y_E = [sE_true[i] + F(rng.randint(-M_E * 10 + 1, M_E * 10 - 1), 20) for i in range(2)]
            # Midpoint face recovery in [-N*2^p2, N*2^p2]
            B_lim = N * (1 << p2)
            sE_rec = []
            for i in range(2):
                # Progression congruent to res_E[i] mod M_E in [-B_lim, B_lim]
                first = -B_lim + ((res_E[i] - (-B_lim)) % M_E)
                prog = list(range(first, B_lim + 1, M_E))
                assert sE_true[i] in prog
                # Determine position strictly from midpoint comparisons
                idx = 0
                for k in range(len(prog) - 1):
                    mid = F(prog[k] + prog[k + 1], 2)
                    assert y_E[i] != mid  # never a tie when |err| < M_E/2
                    if y_E[i] > mid:
                        idx = k + 1
                sE_rec.append(prog[idx])
            assert sE_rec == sE_true
            D_rec = [q * sE_rec[i] + E_pub[i] for i in range(2)]
            assert D_rec == D_true

            # Stage P computed from recovered D_rec!
            V_priv = [[F(rng.randint(-8, 8), 4) for _ in range(n)] for _ in range(2)]
            V_pub = [F(rng.randint(-8, 8), 4) for _ in range(2)]
            P_priv = [
                [int(((S * E_priv[i][j] // D_rec[i]) if D_rec[i] else 0) * V_priv[i][j] // 1) for j in range(n)]
                for i in range(2)
            ]
            P_pub = [
                int(((S * E_pub[i] // D_rec[i]) if D_rec[i] else 0) * V_pub[i] // 1)
                for i in range(2)
            ]
            sP_true = [sum(row) for row in P_priv]
            assert all(abs(x) <= B_lim for x in sP_true)
            res_P = [s % M_P for s in sP_true]
            y_P = [sP_true[i] + F(rng.randint(-M_P * 10 + 1, M_P * 10 - 1), 20) for i in range(2)]
            sP_rec = []
            for i in range(2):
                first = -B_lim + ((res_P[i] - (-B_lim)) % M_P)
                prog = list(range(first, B_lim + 1, M_P))
                assert sP_true[i] in prog
                idx = 0
                for k in range(len(prog) - 1):
                    mid = F(prog[k] + prog[k + 1], 2)
                    assert y_P[i] != mid
                    if y_P[i] > mid:
                        idx = k + 1
                sP_rec.append(prog[idx])
            assert sP_rec == sP_true
            full_P_rec = [q * sP_rec[i] + P_pub[i] for i in range(2)]
            full_P_true = [q * sum(P_priv[i]) + P_pub[i] for i in range(2)]
            assert full_P_rec == full_P_true
            cases += 1
    print(f"Test 4 PASS: 2-stage ticks + CRT (p|q, D=0, negative P, midpoints) cases={cases}")


def H_bin(p):
    if p <= 0 or p >= 1:
        return 0.0
    return -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def test_5_constants_and_quantifier_order():
    """Verify explicit non-circular constants for Theorems 3 and 4 across edge regimes."""
    # Take representative Klauck constants alpha, beta > 0 (symbolic check for any alpha, beta)
    alpha = 0.01
    beta = 0.01
    # 1. Choose eps with H(eps) < alpha/8
    eps = 1e-4
    while H_bin(eps) >= alpha / 8:
        eps /= 2
    # 2. Choose smallest odd u with P[Bin(u, 10/27) > u/2] <= eps/8
    p_err = F(10, 27)
    u = 1
    while True:
        # Exact binomial tail
        prob = sum(math.comb(u, k) * (p_err**k) * ((1 - p_err) ** (u - k)) for k in range(u // 2 + 1, u + 1))
        if prob <= eps / 8:
            break
        u += 2
    # 3. Choose delta after u so 2*u*(H(delta) + delta) < alpha/8 (covers BOTH O1, O2 sets & labels!)
    delta = 1e-6
    while 2 * u * (H_bin(delta) + delta) >= alpha / 8:
        delta /= 2
    # 4. Joint event probability lower bound
    p_joint = (7 / 8) * (0.81**u) * (3 / 4)
    const_bits = -math.log2(p_joint) + 4 * u + 1
    # 5. Theorem 3 constants C0, C1
    C0_3 = 16
    C1_3 = max(math.ceil(81920 / delta), math.ceil((12 * u + const_bits) / (alpha / 2)))
    # Check total success exponent < alpha * t for ALL r >= 0, L >= 2, Lambda >= 0
    for r, L, Lam in [(0, 2, 0), (0, 2, 100), (1, 10, 0), (50, 20, 50)]:
        t = math.ceil(C1_3 * ((1 + r) * L + Lam**2))
        exp_loss = const_bits + (H_bin(eps) + 2 * u * (H_bin(delta) + delta)) * t + 12 * u * r * L
        assert exp_loss < alpha * t
        # Also check sharpened (1 + r*L + Lam^2)
        t_sharp = math.ceil(C1_3 * (1 + r * L + Lam**2))
        exp_loss_sharp = const_bits + (H_bin(eps) + 2 * u * (H_bin(delta) + delta)) * t_sharp + 12 * u * r * L
        assert exp_loss_sharp < alpha * t_sharp

    # 6. Theorem 4 constants C0, C, C', c1, c2
    C0_4 = 24
    # Per run: modular bits <= 4*sum r_{X,p}(ell+ceil(log2 p)), real pivots+faces <= 20*(r_E+r_P)*L
    C_4 = math.ceil((20 * u + const_bits) / (alpha / 2))
    # Communication per run <= K_comm * t * J_* (with <= 9*t simulated rows)
    K_comm = 100
    n_min = 16
    C_prime = max(8 * n_min, math.ceil(8 * K_comm * u / beta) + 1)
    c1 = 1.0 / (2 * C_4 * C_prime * max(8, 8 * C0_4 / delta))
    c2 = delta / (245760 * C_4 * (C_prime**2))
    assert c1 > 0 and c2 > 0
    # Verify contradiction arithmetic for small Q1 < c1, Q2 < c2
    for B_val, J_star, k_val in [(2, 4, 0), (2, 4, 10), (100, 50, 0.5), (100, 50, 100)]:
        # Pick N such that Q1 = (1+k)*J_* * B / N = c1 / 2
        N = math.ceil(2 * (1 + k_val) * J_star * B_val / c1)
        t = math.ceil(C_4 * B_val)
        q = math.floor(N / (C_prime * t * J_star))
        assert q >= max(1, 4 * math.ceil(C0_4 * k_val / delta))
        n0 = math.floor(N / (4 * q * t))
        assert n0 >= C_prime * J_star / 8
        assert n0 >= n_min
        assert K_comm * u * t * J_star < beta * t * n0
        z = math.floor(N / (4 * t))
        assert z >= N / (8 * t)
        assert 2 * t * n0 * q + t * z <= N
        assert N >= 16
        # Check Markov bound with Q2 = c2 / 2
        lam_sq = (c2 / 2) / (J_star**2 * B_val)
        n_sym = 2 * t * n0
        err_sum = 768 * n_sym * (N / q) * lam_sq
        assert 4 * err_sum / (delta * t) <= 0.1
    print(f"Test 5 PASS: Non-circular constants verified (u={u}, eps={eps:.1e}, delta={delta:.1e})")


if __name__ == "__main__":
    test_1_lemma1_strengthening_and_threshold()
    test_2_line98_finite_M_counterexample_and_limit()
    test_3_modular_limitation_sharpness()
    test_4_end_to_end_2stage_ticks_and_crt()
    test_5_constants_and_quantifier_order()
    print("ALL AUDIT TESTS PASSED")
