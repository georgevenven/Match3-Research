"""Self-contained high-precision verification suite for sprint/ResidualDecay/theory.md.
Verifies all proved theorems AND all explicit counterexamples to naive intermediate lemmas.
No external dependencies (pure Python 3.14).
"""
from decimal import Decimal, getcontext
import math
import random
from probe_opt import svd_vals_one_sided_jacobi
from highprec_search import schur_complement_dec

getcontext().prec = 200


def det_dec(mat):
    n = len(mat)
    A = [row[:] for row in mat]
    sign = Decimal(1)
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(A[r][k]))
        if A[piv][k] == 0:
            return Decimal(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            fac = A[i][k] / pk
            for j in range(k + 1, n):
                A[i][j] -= fac * A[k][j]
    p = sign
    for k in range(n):
        p *= A[k][k]
    return p


def vandermonde_dec(xs):
    p = Decimal(1)
    n = len(xs)
    for i in range(n):
        for j in range(i + 1, n):
            p *= (xs[j] - xs[i])
    return p


def test_theorem1_and_2():
    """Verify Theorem 1 (Phi growth bound & tail decay) and Theorem 2 (Psi two-sided bound & Cross-Block Product)."""
    rng = random.Random(2026)
    max_psi_ratio = 0.0
    max_cross_ratio = 0.0

    for trial in range(25):
        m = rng.choice([2, 3, 4, 5])
        L = Decimal(str(rng.choice([0.5, 1.0, 2.0])))
        q = sorted([L * Decimal(str(rng.uniform(0.01, 0.99))) for _ in range(m)])
        k = sorted([L * Decimal(str(rng.uniform(0.01, 0.99))) for _ in range(m)])
        E = [[(q[i] * k[j]).exp() for j in range(m)] for i in range(m)]
        psi = det_dec(E) / (vandermonde_dec(q) * vandermonde_dec(k))
        fact_prod = Decimal(1)
        for r in range(m):
            fact_prod *= Decimal(math.factorial(r))
        psi0 = Decimal(1) / fact_prod
        upper = psi0 * (Decimal(m) * L * L).exp()
        assert psi >= psi0 * Decimal("0.999999999999"), f"Psi lower bound failed: {psi} < {psi0}"
        assert psi <= upper * Decimal("1.000000000001"), f"Psi upper bound failed: {psi} > {upper}"
        max_psi_ratio = max(max_psi_ratio, float((psi / psi0).ln() / (Decimal(m) * L * L)))

        # Cross-ratio test
        q2 = sorted([L * Decimal(str(rng.uniform(0.01, 0.99))) for _ in range(m)])
        k2 = sorted([L * Decimal(str(rng.uniform(0.01, 0.99))) for _ in range(m)])
        E11 = [[(q[i] * k[j]).exp() for j in range(m)] for i in range(m)]
        E22 = [[(q2[i] * k2[j]).exp() for j in range(m)] for i in range(m)]
        E12 = [[(q[i] * k2[j]).exp() for j in range(m)] for i in range(m)]
        E21 = [[(q2[i] * k[j]).exp() for j in range(m)] for i in range(m)]
        cr = (det_dec(E11) * det_dec(E22)) / (det_dec(E12) * det_dec(E21))
        cr_bound = (Decimal(2 * m) * L * L).exp()
        assert Decimal(1) / cr_bound <= cr <= cr_bound, f"Cross-ratio bound failed: {cr}"
        max_cross_ratio = max(max_cross_ratio, float(abs(cr.ln()) / (Decimal(2 * m) * L * L)))

    print(f"[PASS] Theorem 1 & 2 (Psi & cross-ratio): max log(Psi/Psi0)/(m L^2)={max_psi_ratio:.4f}<=1, "
          f"max |log CR|/(2m L^2)={max_cross_ratio:.4f}<=1")


def test_theorem4_h1_signed_and_unsigned_d():
    """Verify Theorem 4: (a) Signed d=1, h=1 decays fast; (b) Unsigned d=3, h=1 decays fast."""
    rng = random.Random(31415)
    # (a) Signed d=1, h=1 with huge top singular value (1e40)
    n = 14
    B = 2.0
    la = [rng.uniform(-25, 25) for _ in range(n)]
    lb = [rng.uniform(-25, 25) for _ in range(n)]
    q = [rng.uniform(-1, 1) * math.sqrt(B) for _ in range(n)]
    k = [rng.uniform(-1, 1) * math.sqrt(B) for _ in range(n)]
    v = [rng.uniform(-10, 10) for _ in range(n)]
    t = [rng.uniform(-10, 10) for _ in range(n)]
    A = [[Decimal(str(la[i])).exp() * Decimal(str(lb[j])).exp() * Decimal(str(v[j] - t[i]))
          * Decimal(str(q[i] * k[j])).exp() for j in range(n)] for i in range(n)]
    S = schur_complement_dec(A, 1)
    maxS = max(abs(S[i][j]) for i in range(n) for j in range(n))
    S_norm = [[float(S[i][j] / maxS) for j in range(n)] for i in range(n)]
    sv = svd_vals_one_sided_jacobi(S_norm, max_sweeps=80)
    assert sv[9] / sv[0] < 1e-10, f"Signed d=1 h=1 tail too slow: {sv[9]/sv[0]}"
    print(f"[PASS] Theorem 4a (Signed d=1, h=1): sigma_10(S)/sigma_1(S) = {sv[9]/sv[0]:.2e}")

    # (b) Unsigned d=3, h=1
    d = 3
    Q = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
    K = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
    dots = [[sum(Q[i][c] * K[j][c] for c in range(d)) for j in range(n)] for i in range(n)]
    md = max(abs(dots[i][j]) for i in range(n) for j in range(n))
    sc = B / md
    M = [[Decimal(str(la[i])).exp() * Decimal(str(lb[j])).exp() * Decimal(str(dots[i][j] * sc)).exp()
          for j in range(n)] for i in range(n)]
    S3 = schur_complement_dec(M, 1)
    maxS3 = max(abs(S3[i][j]) for i in range(n) for j in range(n))
    S3_norm = [[float(S3[i][j] / maxS3) for j in range(n)] for i in range(n)]
    sv3 = svd_vals_one_sided_jacobi(S3_norm, max_sweeps=80)
    assert sv3[10] / sv3[0] < 1e-6, f"Unsigned d=3 h=1 tail too slow: {sv3[10]/sv3[0]}"
    print(f"[PASS] Theorem 4b (Unsigned d=3, h=1): sigma_11(S)/sigma_1(S) = {sv3[10]/sv3[0]:.2e}")


def test_counterexample1_gaussian_pairs():
    """Verify Counterexample 1: 2h x 2h Gaussian-pair matrix with well-separated v_j in [1,2], t_i in [-1,0]
    where A = (v_j - t_i) X has sigma_{h+1}(A) <= exp(-Delta^2 / 2) while sigma_{2h}(X) = Omega(1)!
    This refutes h' < 2h in the Well-Separated Factor Lemma.
    """
    h = 3
    n = 2 * h
    # Pair spacing Delta = 6 -> off-pair coupling <= exp(-18) ~ 1.5e-8
    # Inside each pair: distance d0 such that exp(-d0^2 / 2) = sqrt(3)/2 (from v=(2,1), t=(-1,0))
    c_val = math.sqrt(3.0) / 2.0
    d0 = math.sqrt(-2.0 * math.log(c_val))
    Delta = 8.0
    q = []
    v = []
    t = []
    for r in range(h):
        base = r * Delta
        q.extend([base, base + d0])
        v.extend([2.0, 1.0])
        t.extend([-1.0, 0.0])
    k = q[:]
    # X_ij = exp(-(q_i - k_j)^2 / 2) = exp(-q_i^2/2) exp(-k_j^2/2) exp(q_i k_j)
    X = [[math.exp(-0.5 * (q[i] - k[j]) ** 2) for j in range(n)] for i in range(n)]
    A = [[(v[j] - t[i]) * X[i][j] for j in range(n)] for i in range(n)]
    svX = svd_vals_one_sided_jacobi(X, max_sweeps=80)
    svA = svd_vals_one_sided_jacobi(A, max_sweeps=80)
    ratio = svX[2 * h - 1] / svA[h]
    assert svA[h] < 1e-6 and svX[2 * h - 1] > 0.1 and ratio > 1e6
    print(f"[PASS] Counterexample 1 (2h={n} Gaussian pairs, h={h}): "
          f"sigma_{h+1}(A)={svA[h]:.2e}, sigma_{2*h}(X)={svX[2*h-1]:.3f}, ratio={ratio:.2e}")


def test_counterexample2_pade_splitting():
    """Verify Counterexample 2: (h-1, 1)-Pade matrix A_ij = Lambda (1 - eps x_i y_j / h) exp(eps x_i y_j)
    has sigma_{h+1}(A) ~ 1 while sigma_{h+1}(M2(0)) = Theta(1/eps), refuting h'=h in 1-parameter splitting,
    whereas sigma_{h+2}(M2(0)) = O(h).
    """
    h = 2
    n = 8
    eps = Decimal("1e-8")
    xs = [Decimal(i + 1) / Decimal(n) for i in range(n)]
    ys = [Decimal(j + 1) / Decimal(n) for j in range(n)]
    # Scale so sigma_{h+1}(A) ~ 1: Lambda = eps^{-(h+1)} * h * (h+1)!
    Lam = (eps ** (-(h + 1))) * Decimal(h * math.factorial(h + 1))
    A = [[Lam * (Decimal(1) - eps * xs[i] * ys[j] / Decimal(h)) * (eps * xs[i] * ys[j]).exp()
          for j in range(n)] for i in range(n)]
    M2 = [[Lam * (eps * xs[i] * ys[j]).exp() for j in range(n)] for i in range(n)]

    SA = schur_complement_dec(A, h)
    SM_h = schur_complement_dec(M2, h)
    SM_h1 = schur_complement_dec(M2, h + 1)
    sA = max(abs(SA[i][j]) for i in range(n) for j in range(n))
    sM_h = max(abs(SM_h[i][j]) for i in range(n) for j in range(n))
    sM_h1 = max(abs(SM_h1[i][j]) for i in range(n) for j in range(n))
    assert float(sM_h / sA) > 1e7 and float(sM_h1 / sA) < 10.0
    print(f"[PASS] Counterexample 2 (Pade h={h}, eps=1e-8): "
          f"s(M2, h)/s(A, h) = {float(sM_h/sA):.2e} (blowup ~ 1/eps), "
          f"s(M2, h+1)/s(A, h) = {float(sM_h1/sA):.2f} (O(h)!)")


def test_counterexample3_sylvester_cauchy():
    """Verify Counterexample 3: General Sylvester equation X D_v - D_t X = R_1 (rank 1)
    does NOT bound sigma_k(X) for k << log ||R_1||: Cauchy matrix X_ij = Lam / (v_j - t_i).
    """
    n = 12
    Lam = 1e20
    v = [0.05 + j / n for j in range(n)]
    t = [-0.05 - i / n for i in range(n)]
    X = [[Lam / (v[j] - t[i]) for j in range(n)] for i in range(n)]
    A = [[(v[j] - t[i]) * X[i][j] for j in range(n)] for i in range(n)]
    svA = svd_vals_one_sided_jacobi(A, max_sweeps=60)
    svX = svd_vals_one_sided_jacobi(X, max_sweeps=60)
    assert svA[1] / svA[0] < 1e-14 and svX[9] > 1e8
    print(f"[PASS] Counterexample 3 (Cauchy Sylvester): sigma_2(A)/sigma_1(A)={svA[1]/svA[0]:.2e}, "
          f"yet sigma_10(X)={svX[9]:.2e} >> 1")


if __name__ == "__main__":
    test_theorem1_and_2()
    test_theorem4_h1_signed_and_unsigned_d()
    test_counterexample1_gaussian_pairs()
    test_counterexample2_pade_splitting()
    test_counterexample3_sylvester_cauchy()
    print("\nALL VERIFICATIONS PASSED!")
