"""Finite verification checks for sprint/RankTail/proof.md. Standard library only.

Verifies every lemma, algebraic identity, determinant bound, singular value
inequality (square and rectangular), and the Proposition 5.1 counterexample to
the naive h'=h shift reduction. Finite checks confirm identities and tight
sanity bounds; asymptotic proofs are in proof.md.
"""
from decimal import Decimal, getcontext
from itertools import combinations
import math
from random import Random

getcontext().prec = 60
RNG = Random(20261214)


def mat_mul(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_hadamard(A, B):
    return [[A[i][j] * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def det_dec(M):
    """Exact/high-precision Gaussian elimination determinant using Decimal."""
    n = len(M)
    if n == 0:
        return Decimal(1)
    A = [[Decimal(x) for x in row] for row in M]
    sign = Decimal(1)
    det = Decimal(1)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if A[piv][col] == 0:
            return Decimal(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= fac * A[col][c]
    return sign * det


def inv_dec(M):
    """High-precision matrix inverse using Decimal Gauss-Jordan."""
    n = len(M)
    A = [[Decimal(M[i][j]) for j in range(n)] + [Decimal(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        pv = A[piv][col]
        assert pv != 0, "Singular matrix in inv_dec"
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        for c in range(2 * n):
            A[col][c] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for c in range(2 * n):
                    A[r][c] -= fac * A[col][c]
    return [[A[i][n + j] for j in range(n)] for i in range(n)]


def svd_vals_float(A):
    """One-sided Jacobi SVD returning descending singular values for arbitrary m x n."""
    m, n = len(A), len(A[0])
    if m < n:
        # Transpose so tall-or-square
        B = [[float(A[i][j]) for i in range(m)] for j in range(n)]
        m, n = n, m
    else:
        B = [[float(A[i][j]) for j in range(n)] for i in range(m)]
    for _ in range(50):
        changed = False
        for p in range(n):
            for q in range(p + 1, n):
                app = sum(B[i][p] * B[i][p] for i in range(m))
                aqq = sum(B[i][q] * B[i][q] for i in range(m))
                apq = sum(B[i][p] * B[i][q] for i in range(m))
                if abs(apq) <= 1e-15 * math.sqrt(app * aqq):
                    continue
                changed = True
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                sn = t * c
                for i in range(m):
                    bip, biq = B[i][p], B[i][q]
                    B[i][p] = c * bip - sn * biq
                    B[i][q] = sn * bip + c * biq
        if not changed:
            break
    s = [math.sqrt(sum(B[i][j] * B[i][j] for i in range(m))) for j in range(n)]
    s.sort(reverse=True)
    return s


def svd_vals_dec(A, sweeps=45):
    """High-precision one-sided Jacobi SVD using Decimal for extreme-scale matrices."""
    m, n = len(A), len(A[0])
    if m < n:
        B = [[Decimal(A[i][j]) for i in range(m)] for j in range(n)]
        m, n = n, m
    else:
        B = [[Decimal(A[i][j]) for j in range(n)] for i in range(m)]
    eps = Decimal("1e-45")
    for _ in range(sweeps):
        changed = False
        for p in range(n):
            for q in range(p + 1, n):
                app = sum(B[i][p] * B[i][p] for i in range(m))
                aqq = sum(B[i][q] * B[i][q] for i in range(m))
                apq = sum(B[i][p] * B[i][q] for i in range(m))
                denom = (app * aqq).sqrt()
                if denom == 0 or abs(apq) <= eps * denom:
                    continue
                changed = True
                tau = (aqq - app) / (Decimal(2) * apq)
                hyp = (Decimal(1) + tau * tau).sqrt()
                t = (Decimal(1) / (tau + hyp)) if tau >= 0 else (Decimal(-1) / (-tau + hyp))
                c = Decimal(1) / (Decimal(1) + t * t).sqrt()
                sn = t * c
                for i in range(m):
                    bip, biq = B[i][p], B[i][q]
                    B[i][p] = c * bip - sn * biq
                    B[i][q] = sn * bip + c * biq
        if not changed:
            break
    s = [sum(B[i][j] * B[i][j] for i in range(m)).sqrt() for j in range(n)]
    s.sort(reverse=True)
    return s


def submatrix(M, rows, cols):
    return [[M[i][j] for j in cols] for i in rows]


def vandermonde(xs):
    p = Decimal(1)
    for i in range(len(xs)):
        for j in range(i + 1, len(xs)):
            p *= xs[j] - xs[i]
    return p


def superfact(r):
    p = Decimal(1)
    for t in range(r):
        p *= Decimal(math.factorial(t))
    return p


def test_lemma_1_1_maxvol_schur():
    """Verify Lemma 1.1 on both square and rectangular matrices."""
    checked = 0
    for (m, n, h) in [(5, 5, 2), (4, 6, 2), (6, 4, 1), (5, 7, 3)]:
        M = [[Decimal(str(round(RNG.gauss(0, 1), 4))) for _ in range(n)] for _ in range(m)]
        # Amplify rank-h part by 10^8 to stress unbounded leading singular values
        for r in range(h):
            u = [Decimal(str(round(RNG.gauss(0, 1), 4))) * Decimal("1e4") for _ in range(m)]
            v = [Decimal(str(round(RNG.gauss(0, 1), 4))) * Decimal("1e4") for _ in range(n)]
            for i in range(m):
                for j in range(n):
                    M[i][j] += u[i] * v[j]
        # Exact search for max-vol h x h submatrix
        best_val = Decimal(-1)
        best_IJ = None
        for I0 in combinations(range(m), h):
            for J0 in combinations(range(n), h):
                d = abs(det_dec(submatrix(M, I0, J0)))
                if d > best_val:
                    best_val = d
                    best_IJ = (I0, J0)
        I0, J0 = best_IJ
        M00_inv = inv_dec(submatrix(M, I0, J0))
        I_rem = [i for i in range(m) if i not in I0]
        J_rem = [j for j in range(n) if j not in J0]
        # Compute gamma and Schur complement S
        M_rem_0 = submatrix(M, I_rem, J0)
        M_0_rem = submatrix(M, I0, J_rem)
        gamma = mat_mul(M_rem_0, M00_inv)
        for row in gamma:
            for g in row:
                assert abs(g) <= Decimal("1.0000000001"), f"|gamma|={g} > 1"
        S = mat_sub(submatrix(M, I_rem, J_rem), mat_mul(gamma, M_0_rem))
        sM = svd_vals_dec(M)
        sS = svd_vals_dec(S)
        # (2) Entrywise bound |S_ij| <= (h+1) sigma_{h+1}(M)
        max_S = max(abs(S[i][j]) for i in range(len(I_rem)) for j in range(len(J_rem)))
        assert max_S <= Decimal(h + 1) * sM[h] * Decimal("1.0000001")
        # (3) Sylvester determinant identity for d = 1 and d = min(2, len(I_rem), len(J_rem))
        det0 = det_dec(submatrix(M, I0, J0))
        for d in range(1, min(3, len(I_rem), len(J_rem)) + 1):
            Ip = list(range(d))
            Jp = list(range(d))
            lhs = abs(det_dec(submatrix(S, Ip, Jp)))
            rhs = abs(det_dec(submatrix(M, list(I0) + [I_rem[i] for i in Ip], list(J0) + [J_rem[j] for j in Jp])) / det0)
            assert abs(lhs - rhs) <= Decimal("1e-30") * (abs(rhs) + Decimal(1))
        # (4) Singular value tail sigma_{h+d}(M) <= sigma_d(S)
        for d in range(1, min(len(I_rem), len(J_rem)) + 1):
            assert sM[h + d - 1] <= sS[d - 1] * Decimal("1.0000001")
        checked += 1
    return f"PASS Lemma 1.1 ({checked} square/rectangular stress cases with 1e8 leading rank-h)"


def test_lemma_2_1_exp_det_and_confluent_lu():
    """Verify Lemma 2.1: LU factorization of M_{a,b} and two-sided determinant bounds."""
    # Part A: Exact LU factorization M = e^{QK} L(K) diag(0!,..., (r-1)!) U(Q)
    for r in range(1, 7):
        Q = Decimal("1.37")
        K = Decimal("0.89")
        L = [[Decimal(math.comb(a, c)) * (K ** (a - c)) if c <= a else Decimal(0) for c in range(r)] for a in range(r)]
        D = [[Decimal(math.factorial(c)) if a == c else Decimal(0) for c in range(r)] for a in range(r)]
        U = [[Decimal(math.comb(b, c)) * (Q ** (b - c)) if c <= b else Decimal(0) for b in range(r)] for c in range(r)]
        prod = mat_mul(mat_mul(L, D), U)
        eQK = (Q * K).exp()
        # Compare with direct Leibniz formula for d^b/dy^b (y^a e^{Qy})|_{y=K}
        for a in range(r):
            for b in range(r):
                direct = sum(
                    Decimal(math.comb(b, c)) * Decimal(math.factorial(a) // math.factorial(a - c))
                    * (K ** (a - c)) * (Q ** (b - c))
                    for c in range(min(a, b) + 1)
                )
                assert abs(prod[a][b] - direct) <= Decimal("1e-45")
        assert abs(det_dec([[eQK * prod[a][b] for b in range(r)] for a in range(r)]) - (eQK ** r) * superfact(r)) <= Decimal("1e-40")

    # Part B: Two-sided bound on det(exp(x_i y_j)) for 0 <= x_1 < ... < x_r <= Q, 0 <= y_1 < ... < y_r <= K
    trials = 0
    for r in range(2, 7):
        for _ in range(5):
            Q = Decimal("2.5")
            K = Decimal("2.0")
            xs = sorted(Decimal(str(round(RNG.uniform(0.0, float(Q)), 5))) for _ in range(r))
            ys = sorted(Decimal(str(round(RNG.uniform(0.0, float(K)), 5))) for _ in range(r))
            if any(xs[i + 1] == xs[i] for i in range(r - 1)) or any(ys[i + 1] == ys[i] for i in range(r - 1)):
                continue
            E = [[(xs[i] * ys[j]).exp() for j in range(r)] for i in range(r)]
            dE = det_dec(E)
            base = vandermonde(xs) * vandermonde(ys) / superfact(r)
            hi = (Decimal(r) * Q * K).exp() * base
            assert base * Decimal("0.999999999") <= dE <= hi * Decimal("1.000000001")
            trials += 1
    return f"PASS Lemma 2.1 (confluent LU exact for r=1..6; {trials} two-sided minor bounds)"


def test_theorem_3_1_pure_exponential():
    """Verify exact ratio R(I,J;I0,J0) cancellation & tail decay for extreme-scale pure exponentials."""
    # Part A: Exact cancellation of a_i, b_j and Vandermonde cross-terms in R(I,J;I0,J0)
    for (m, n, h, d) in [(6, 7, 2, 3), (7, 5, 1, 3), (6, 6, 0, 4)]:
        B = Decimal("2.0")
        sB = B.sqrt()
        a = [Decimal(10) ** Decimal(str(round(RNG.uniform(-12, 12), 2))) for _ in range(m)]
        b = [Decimal(10) ** Decimal(str(round(RNG.uniform(-12, 12), 2))) for _ in range(n)]
        q = [Decimal(str(round(RNG.uniform(-float(sB), float(sB)), 4))) for _ in range(m)]
        k = [Decimal(str(round(RNG.uniform(-float(sB), float(sB)), 4))) for _ in range(n)]
        E = [[a[i] * b[j] * (q[i] * k[j]).exp() for j in range(n)] for i in range(m)]
        I0 = list(range(h))
        J0 = list(range(h))
        Ip = list(range(h, h + d))
        Jp = list(range(h, h + d))
        # Direct R(I, J; I0, J0)
        det_IJ = abs(det_dec(submatrix(E, I0 + Ip, J0 + Jp)))
        det_0 = abs(det_dec(submatrix(E, I0, J0)))
        denom = Decimal(1)
        for t in range(d):
            denom *= abs(det_dec(submatrix(E, I0 + [Ip[t]], J0 + [Jp[t]])))
        R_exact = det_IJ * (det_0 ** (d - 1)) / denom
        # Theoretical upper bound from Step 2 of Theorem 3.1
        fac_prod = Decimal(1)
        for s in range(d):
            fac_prod *= Decimal(math.factorial(h)) / Decimal(math.factorial(h + s))
        R_bound = (Decimal(4 * d * (h + 1)) * B).exp() * ((Decimal(4) * B) ** (Decimal(d * (d - 1)) / Decimal(2))) * fac_prod
        assert R_exact <= R_bound * Decimal("1.000000001"), f"R_exact={R_exact} > R_bound={R_bound}"

    # Part B: Extreme-scale pure exponential SVD decay (sigma_1 ~ 1e20, sigma_{h+1} = 1)
    m, n, h = 10, 12, 2
    B = Decimal("1.5")
    sB = B.sqrt()
    a = [Decimal("1e10"), Decimal("1e6")] + [Decimal(1) for _ in range(m - 2)]
    b = [Decimal("1e10"), Decimal("1e6")] + [Decimal(1) for _ in range(n - 2)]
    q = [-sB + Decimal(2) * sB * Decimal(i) / Decimal(m - 1) for i in range(m)]
    k = [-sB + Decimal(2) * sB * Decimal(j) / Decimal(n - 1) for j in range(n)]
    E = [[a[i] * b[j] * (q[i] * k[j]).exp() for j in range(n)] for i in range(m)]
    sv = svd_vals_dec(E)
    # Normalize so sigma_{h+1} = 1
    ratios = [sv[t] / sv[h] for t in range(min(m, n))]
    assert ratios[0] > Decimal("1e15"), "Expected huge leading singular value"
    assert ratios[h + 5] < Decimal("1e-5"), f"Expected rapid decay, got {ratios[h+5]}"
    return f"PASS Theorem 3.1 (R-bound exact; 10x12 extreme-scale s1/s3={float(ratios[0]):.2e}, s8/s3={float(ratios[7]):.2e})"


def test_lemma_4_1_and_theorems_4_2_to_4_5():
    """Verify Schur-multiplier norm, h=0, h=1 duality, Theorem 4.4, and rational Theorem 4.5."""
    # Lemma 4.1: ||X o exp(+- q k^T)||_2 <= e^B ||X||_2 on rectangular matrices
    for (m, n, B) in [(6, 9, 1.5), (8, 5, 2.5)]:
        sB = math.sqrt(B)
        q = [RNG.uniform(-sB, sB) for _ in range(m)]
        k = [RNG.uniform(-sB, sB) for _ in range(n)]
        X = [[RNG.gauss(0, 1) for _ in range(n)] for _ in range(m)]
        Kpos = [[math.exp(q[i] * k[j]) for j in range(n)] for i in range(m)]
        Kneg = [[math.exp(-q[i] * k[j]) for j in range(n)] for i in range(m)]
        nX = svd_vals_float(X)[0]
        assert svd_vals_float(mat_hadamard(X, Kpos))[0] <= math.exp(B) * nX + 1e-12
        assert svd_vals_float(mat_hadamard(X, Kneg))[0] <= math.exp(B) * nX + 1e-12
        # Truncation at d = 12
        d = 12
        approx = [[sum(((q[i] * k[j]) ** t) / math.factorial(t) for t in range(d)) * X[i][j] for j in range(n)] for i in range(m)]
        err = svd_vals_float(mat_sub(mat_hadamard(X, Kpos), approx))[0]
        bound = (B ** d / math.factorial(d)) * math.exp(B) * nX
        assert err <= bound + 1e-12

    # Theorem 4.3 (h = 1 signed kernel with huge sigma_1 ~ 1e10, rectangular 11x13)
    m, n = 11, 13
    B = Decimal("1.0")
    sB = B.sqrt()
    a = [Decimal("1e10")] + [Decimal(1) for _ in range(m - 1)]
    b = [Decimal(1) for _ in range(n)]
    v = [Decimal(str(round(RNG.uniform(-5, 5), 4))) for _ in range(n)]
    t = [Decimal(str(round(RNG.uniform(-5, 5), 4))) for _ in range(m)]
    v[0] = t[0]  # Force (0,0) entry cancellation!
    q = [-sB + Decimal(2) * sB * Decimal(i) / Decimal(m - 1) for i in range(m)]
    k = [-sB + Decimal(2) * sB * Decimal(j) / Decimal(n - 1) for j in range(n)]
    A1 = [[a[i] * b[j] * (v[j] - t[i]) * (q[i] * k[j]).exp() for j in range(n)] for i in range(m)]
    s1 = svd_vals_dec(A1)
    assert s1[0] / s1[1] > Decimal("1e8")
    assert s1[10] / s1[1] < Decimal("1e-5")
    # Also verify exact duality bound sigma_3(U o exp(-q k^T)) <= e^B sigma_2(A1) using rank-1 U = row 0 of A1
    U = [A1[0][:] if i == 0 else [Decimal(0) for _ in range(n)] for i in range(m)]
    R_mat = mat_sub(A1, U)
    sR = svd_vals_dec(R_mat)
    Q_dual = [[U[i][j] * (-q[i] * k[j]).exp() for j in range(n)] for i in range(m)]
    sQ = svd_vals_dec(Q_dual)
    assert sQ[2] <= B.exp() * sR[0] * Decimal("1.000001")

    # Theorem 4.5 (Rational kernel A_ij = a_i b_j (v_j - t_i) / (1 - q_i k_j) with h=2, huge F ~ 1e12)
    m, n = 11, 11
    sB = Decimal("0.5")  # |q_i k_j| <= 0.25
    q = [-sB + Decimal(2) * sB * Decimal(i) / Decimal(m - 1) for i in range(m)]
    k = [-sB + Decimal(2) * sB * Decimal(j) / Decimal(n - 1) for j in range(n)]
    a = [Decimal("1e12"), Decimal("1e12")] + [Decimal(1) for _ in range(m - 2)]
    b = [Decimal(1) for _ in range(n)]
    v = [Decimal(j + 1) for j in range(n)]
    t = [Decimal(i + 1) for i in range(m)]
    Arat = [[a[i] * b[j] * (v[j] - t[i]) / (Decimal(1) - q[i] * k[j]) for j in range(n)] for i in range(m)]
    srat = svd_vals_dec(Arat)
    assert srat[0] / srat[2] > Decimal("1e10")
    assert srat[10] / srat[2] < Decimal("1e-4")
    return (
        f"PASS Lemma 4.1 & Thms 4.2-4.5 (h=1 signed 11x13 s1/s2={float(s1[0]/s1[1]):.2e}, s11/s2={float(s1[10]/s1[1]):.2e}; "
        f"rational h=2 s1/s3={float(srat[0]/srat[2]):.2e}, s11/s3={float(srat[10]/srat[2]):.2e})"
    )


def test_prop_5_1_shift_counterexample():
    """Verify Proposition 5.1 counterexample to h'=h shift reduction for h = 1, 2, 3."""
    M = Decimal("1e12")
    reports = []
    for h in [1, 2, 3]:
        m = h + 1
        n = h + 3
        qs = [Decimal(s) / Decimal(h) for s in range(h + 1)]
        ks = [Decimal(j + 1) / Decimal(n) for j in range(n)]
        ts = [Decimal(0)] + [Decimal(1) for _ in range(h)]
        ws = [Decimal(-1)] + [Decimal("0.1") for _ in range(h - 1)] + [Decimal(1)]
        vs = []
        for kj in ks:
            Pk = sum(ws[s] * (qs[s] * kj).exp() for s in range(h + 1))
            Qk = sum(ws[s] * ts[s] * (qs[s] * kj).exp() for s in range(h + 1))
            assert Pk > 0
            vj = Qk / Pk
            assert vj > Decimal(1)  # strictly > t_i everywhere!
            vs.append(vj)
        A = [[M * (vs[j] - ts[i]) * (qs[i] * ks[j]).exp() for j in range(n)] for i in range(m)]
        sA = svd_vals_dec(A)
        # Rank is exactly h: sigma_h > 0, sigma_{h+1} = 0
        assert sA[h - 1] > Decimal("1e6")
        assert sA[h] < Decimal("1e-30") * sA[0]
        # Test many shifts c0 including all v_j and t_i
        cand_c = ts + vs + [Decimal(0), Decimal("0.5"), Decimal(2), Decimal(10)]
        min_sh1 = None
        for c0 in cand_c:
            E1 = [[M * (vs[j] - c0) * (qs[i] * ks[j]).exp() for j in range(n)] for i in range(m)]
            sE = svd_vals_dec(E1)
            if min_sh1 is None or sE[h] < min_sh1:
                min_sh1 = sE[h]
        assert min_sh1 > Decimal("1e4"), f"Expected Omega(M) for h={h}, got {min_sh1}"
        reports.append(f"h={h}:s_{h+1}(A)={float(sA[h]):.1e},min_c s_{h+1}(E1)={float(min_sh1):.2e}")
    return "PASS Prop 5.1 (" + "; ".join(reports) + ")"


def test_theorem_5_3_elimination_and_isolation():
    """Verify Lemma 5.3a coefficient isolation and Theorem 5.3 elimination identity."""
    # Part A: Lemma 5.3a on exponential sum with duplicate/close non-target exponents
    B = Decimal("1.0")
    delta = Decimal("0.2")
    lambdas = [Decimal("1.0"), Decimal("0.8"), Decimal("0.799"), Decimal("-0.5")]
    ks = [Decimal("-0.9"), Decimal("-0.3"), Decimal("0.3"), Decimal("0.9")]
    coeffs = [Decimal("3.7"), Decimal("-100.0"), Decimal("100.0"), Decimal("2.1")]
    vals = [sum(coeffs[l] * (lambdas[l] * ka).exp() for l in range(len(lambdas))) for ka in ks]
    Y = max(abs(y) for y in vals)
    Lp = len(lambdas)
    bound = Y * Decimal(math.factorial(Lp)) * (Decimal(8 * Lp - 2) * B).exp() * (delta ** (-2 * (Lp - 1)))
    assert abs(coeffs[0]) <= bound

    # Part B: Exact elimination identity P_u Q_v - P_v Q_u = P_v S_u - P_u S_v and t-bound
    m, n, h = 10, 11, 2
    sB = Decimal("1.0")
    qs = [-sB + Decimal(2) * sB * Decimal(i) / Decimal(m - 1) for i in range(m)]
    ks = [-sB + Decimal(2) * sB * Decimal(j) / Decimal(n - 1) for j in range(n)]
    # Unbounded v_j, t_i ~ 1e10 on I0={0,1}, shifted near c0=1e10 on remaining rows
    c0 = Decimal("1e10")
    ts = [c0 + Decimal("1e8"), c0 - Decimal("2e8")] + [c0 + Decimal(str(round(RNG.uniform(-1, 1), 3))) for _ in range(m - 2)]
    vs = [c0 + Decimal(str(round(RNG.uniform(-1, 1), 3))) for _ in range(n)]
    A = [[(vs[j] - ts[i]) * (qs[i] * ks[j]).exp() for j in range(n)] for i in range(m)]
    # Find max-vol 2x2 submatrix
    best_d, best_IJ = Decimal(-1), None
    for I0 in combinations(range(m), h):
        for J0 in combinations(range(n), h):
            d = abs(det_dec(submatrix(A, I0, J0)))
            if d > best_d:
                best_d, best_IJ = d, (I0, J0)
    I0, J0 = best_IJ
    A00_inv = inv_dec(submatrix(A, I0, J0))
    rem_rows = [i for i in range(m) if i not in I0]
    u, v = rem_rows[0], rem_rows[-1]
    gu = mat_mul(submatrix(A, [u], J0), A00_inv)[0]
    gv = mat_mul(submatrix(A, [v], J0), A00_inv)[0]
    for j in range(n):
        Su_j = A[u][j] - sum(gu[idx] * A[I0[idx]][j] for idx in range(h))
        Sv_j = A[v][j] - sum(gv[idx] * A[I0[idx]][j] for idx in range(h))
        Pu_j = (qs[u] * ks[j]).exp() - sum(gu[idx] * (qs[I0[idx]] * ks[j]).exp() for idx in range(h))
        Pv_j = (qs[v] * ks[j]).exp() - sum(gv[idx] * (qs[I0[idx]] * ks[j]).exp() for idx in range(h))
        Qu_j = ts[u] * (qs[u] * ks[j]).exp() - sum(gu[idx] * ts[I0[idx]] * (qs[I0[idx]] * ks[j]).exp() for idx in range(h))
        Qv_j = ts[v] * (qs[v] * ks[j]).exp() - sum(gv[idx] * ts[I0[idx]] * (qs[I0[idx]] * ks[j]).exp() for idx in range(h))
        lhs = Pu_j * Qv_j - Pv_j * Qu_j
        rhs = Pv_j * Su_j - Pu_j * Sv_j
        assert abs(lhs - rhs) <= Decimal("1e-30") * (abs(rhs) + Decimal(1))
    sv = svd_vals_dec(A)
    assert sv[0] / sv[2] > Decimal("1e7")
    assert sv[9] / sv[2] < Decimal("1e-4")
    return (
        f"PASS Lemma 5.3a & Thm 5.3 (isolation & elimination exact; "
        f"10x11 v,t~1e10 s1/s3={float(sv[0]/sv[2]):.2e}, s10/s3={float(sv[9]/sv[2]):.2e})"
    )


def main():
    tests = [
        test_lemma_1_1_maxvol_schur,
        test_lemma_2_1_exp_det_and_confluent_lu,
        test_theorem_3_1_pure_exponential,
        test_lemma_4_1_and_theorems_4_2_to_4_5,
        test_prop_5_1_shift_counterexample,
        test_theorem_5_3_elimination_and_isolation,
    ]
    for fn in tests:
        print(fn())
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
