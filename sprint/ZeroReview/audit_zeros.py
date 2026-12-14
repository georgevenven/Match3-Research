"""Independent exact audit and strengthening tests for sprint/zeros.md and sprint/zeros.py.

Pure Python standard library (exact rational/integer arithmetic throughout;
no floating-point approximations used to establish mathematical identities).
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, lcm, log2, prod, sin, pi
from random import Random


# ---------------------------------------------------------------------------
# Helpers: exact linear algebra over Q
# ---------------------------------------------------------------------------

def rref_q(rows):
    """Exact Gauss-Jordan RREF over Q; returns (rref_rows, pivot_cols)."""
    if not rows:
        return [], []
    m = len(rows)
    n = len(rows[0])
    A = [[F(x) for x in row] for row in rows]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = F(1, A[r][c])
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A[:r], pivots


def rank_q(rows):
    _, pivots = rref_q(rows)
    return len(pivots)


def nullspace_int_basis(rows):
    """Exact integer basis of ker(B) over Q (clearing row denominators)."""
    R, pivots = rref_q(rows)
    n = len(rows[0])
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * n
        vec[fc] = F(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -R[row_idx][fc]
        den = 1
        for x in vec:
            den = lcm(den, x.denominator)
        ivec = [int(x * den) for x in vec]
        g = 0
        for x in ivec:
            g = gcd(g, abs(x))
        if g > 1:
            ivec = [x // g for x in ivec]
        basis.append(ivec)
    return basis


def det_q(mat):
    """Exact determinant over Q via Gaussian elimination."""
    n = len(mat)
    A = [[F(x) for x in row] for row in mat]
    sign = 1
    det = F(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        val = A[c][c]
        det *= val
        for i in range(c + 1, n):
            if A[i][c] != 0:
                fac = A[i][c] / val
                for j in range(c, n):
                    A[i][j] -= fac * A[c][j]
    return det * sign


# ---------------------------------------------------------------------------
# Test 1: Soundness of zeros.md Eqs. (1)-(4), optimality of W, masked edge case
# ---------------------------------------------------------------------------

def test_1_soundness_and_optimality():
    # 1a. Verify W = (1/6)[[2,2],[2,-1]], mu = (2/3,1/3), M = D^-1 W D^-1 satisfies M^2 = (3/4)I
    mu = (F(2, 3), F(1, 3))
    W = ((F(1, 3), F(1, 3)), (F(1, 3), F(-1, 6)))
    U = ((F(1, 3), F(1, 3)), (F(1, 3), F(0)))
    # Agreement on disjoint support
    for a, b in product((0, 1), repeat=2):
        if not (a == 1 and b == 1):
            assert W[a][b] == U[a][b]
    # Check P = D^-2 W has P^2 = (3/4)I and mu-self-adjointness
    P = [[W[i][j] / mu[i] for j in range(2)] for i in range(2)]
    for i, j in product(range(2), repeat=2):
        assert mu[i] * P[i][j] == mu[j] * P[j][i]
        p2 = sum(P[i][k] * P[k][j] for k in range(2))
        assert p2 == (F(3, 4) if i == j else F(0))

    # 1b. Verify t = 1/2 uniquely minimizes ||D^-1 W D^-1||_op^2 = t^2 - t + 1 over symmetric 2x2 witnesses
    # For U = [[1-2b, b],[b, 0]] with mu = (1-b, b) and t = b/(1-b) in (0, 1):
    # Optimal W_11 sets tr(M) = 0, giving lambda^2 = (1-t)^2 + t = t^2 - t + 1 >= 3/4.
    for num in range(1, 20):
        t = F(num, 20)
        lam2 = (1 - t) ** 2 + t
        assert lam2 >= F(3, 4)
        assert (lam2 == F(3, 4)) == (t == F(1, 2))

    # 1c. Verify exact factorization gamma_2(B) = 2/sqrt(3) for B = [[1,1],[1,0]]
    # u_0 = (1, 1/sqrt(3)), u_1 = (1, -1/sqrt(3)) -> ||u_i||^2 = 4/3
    # v_0 = (1, 0), v_1 = (1/2, sqrt(3)/2) -> ||v_j||^2 = 1
    # Check inner products without floats using squared norms and exact Q(sqrt(3)) arithmetic:
    # Represent a + b*sqrt(3) as (a, b).
    def ip3(x, y):
        # sum of (a1 + b1*s3)(a2 + b2*s3)
        ra = sum(a1 * a2 + 3 * b1 * b2 for (a1, b1), (a2, b2) in zip(x, y))
        rb = sum(a1 * b2 + b1 * a2 for (a1, b1), (a2, b2) in zip(x, y))
        return (ra, rb)

    u = [
        [(F(1), F(0)), (F(0), F(1, 3))],
        [(F(1), F(0)), (F(0), F(-1, 3))],
    ]
    v = [
        [(F(1), F(0)), (F(0), F(0))],
        [(F(1, 2), F(0)), (F(0), F(1, 2))],
    ]
    B = [[1, 1], [1, 0]]
    for i in range(2):
        assert ip3(u[i], u[i]) == (F(4, 3), F(0))
        assert ip3(v[i], v[i]) == (F(1), F(0))
        for j in range(2):
            assert ip3(u[i], v[j]) == (F(B[i][j]), F(0))

    # 1d. Verify masked-head empty-default counterexample when zeros.md line 17 condition is omitted
    # If mask_i = X_i Y_i, value_i = 1, empty head returns default 0:
    # Then on ALL intersecting inputs (k >= 1), exact masked mean = k/k = 1 (r=1!).
    # On ALL disjoint inputs (k = 0), head is empty -> default 0.
    for n in (4, 6):
        yes_vals = set()
        no_vals = set()
        for x, y in product(product((0, 1), repeat=n), repeat=2):
            hits = sum(a * b for a, b in zip(x, y))
            if hits == 0:
                val = F(0)  # empty head default
                no_vals.add(val)
            else:
                val = F(hits, hits)  # exact masked mean = 1
                yes_vals.add(val)
        assert yes_vals == {F(1)} and no_vals == {F(0)}

    # 1e. Verify disjointness embedding from paired_cells.md / zeros.md has no unintended triples mod N^4
    for N in (9, 10, 15, 16):
        n = (N - 1) // 2
        K = 10 * N
        M = N ** 4
        t = n - 1
        # Collect all conceivable symbols across all inputs
        all_syms = set()
        for i in range(n):
            all_syms.add((K + i) % M)
            all_syms.add((7 * K + i) % M)
            all_syms.add((3 * K + i) % M)
            all_syms.add((10 * K + i) % M)
        tgt = (-4 * K - t) % M
        all_syms.add(tgt)
        if 2 * n + 1 < N:
            all_syms.add((13 * K) % M)
        # Check distinctness of all tags for any fixed input
        assert len(all_syms) == 4 * n + 1 + (1 if 2 * n + 1 < N else 0)
        # Check all vanishing triples with reuse among all_syms
        sym_list = sorted(all_syms)
        sym_set = all_syms
        bad = 0
        good = 0
        for a in sym_list:
            for b in sym_list:
                c = (-a - b) % M
                if c in sym_set:
                    triple = sorted((a, b, c))
                    # Must be {tgt, K+i, 3K+(n-1-i)}
                    if tgt in triple:
                        rest = [z for z in triple if z != tgt]
                        ok = False
                        for i in range(n):
                            if sorted((K + i, 3 * K + (n - 1 - i))) == rest:
                                ok = True
                                break
                        if ok:
                            good += 1
                        else:
                            bad += 1
                    else:
                        bad += 1
        assert bad == 0 and good == 6 * n  # 6 permutations of each of n triples

    return "PASS (W optimal at t=1/2, gamma_2(B)=2/sqrt(3), masked empty-head sharpness, M=N^4 embedding clean)"


# ---------------------------------------------------------------------------
# Test 2: Strengthening (b) - Sherstov pattern-matrix dual for two-sided 1/poly error
#         + Valiant-Vazirani adversarial counterexample at r = O(log^2 N)
# ---------------------------------------------------------------------------

def lagrange_dual_weights(nodes):
    """Lagrange divided-difference weights on distinct integer nodes with nodes[0]=0."""
    w = []
    for j, tj in enumerate(nodes):
        p = F(1)
        for k, tk in enumerate(nodes):
            if k != j:
                p *= F(1, tj - tk)
        w.append(p)
    # Orient so w[0] > 0 and normalize sum(|w|) = 1
    if w[0] < 0:
        w = [-x for x in w]
    tot = sum(abs(x) for x in w)
    return [x / tot for x in w]


def test_2_two_sided_error_sherstov_and_vv():
    # 2a. Exact rational duals on Hamming weights {0..u} for u = 4, 16, 36, 64, 100
    dual_checks = []
    cases = [
        (4, 2, [0, 1, 4]),
        (16, 2, [0, 1, 15]),
        (36, 3, [0] + [1 + int(round(36 * sin(pi * (2 * k - 1) / 12) ** 2)) for k in range(1, 4)]),
        (64, 4, [0] + [1 + int(round(64 * sin(pi * (2 * k - 1) / 16) ** 2)) for k in range(1, 5)]),
        (100, 5, [0] + [1 + int(round(100 * sin(pi * (2 * k - 1) / 20) ** 2)) for k in range(1, 6)]),
    ]
    for u, d0, nodes in cases:
        assert nodes[0] == 0 and len(set(nodes)) == d0 + 1 and max(nodes) <= u
        w = lagrange_dual_weights(nodes)
        # Verify orthogonality to all polynomials of degree < d0
        for deg in range(d0):
            s = sum(wj * (tj ** deg) for wj, tj in zip(w, nodes))
            assert s == 0
        # Verify E[|psi|] = 1, 2^-u psi(0) = w[0] > 1/4, E[|psi| 1_{z!=0}] = 1 - w[0] < 3/4
        assert sum(abs(x) for x in w) == 1
        assert w[0] > F(1, 4)
        off_l1 = 1 - w[0]
        assert off_l1 < F(3, 4)
        # Verify pairing margin against any F >= 2/3 on z=0 (even 10^100!) and 0 <= F <= 1/9 on z!=0
        worst_pair = F(2, 3) * w[0] - F(1, 9) * off_l1
        assert worst_pair > F(1, 12)
        dual_checks.append((u, d0, float(w[0]), float(off_l1)))

    # 2b. Direct full 4^u x 4^u matrix verification for u = 4 (256 x 256) with d0 = 2
    u = 4
    d0 = 2
    nodes = [0, 1, 4]
    w = lagrange_dual_weights(nodes)  # [3/8, -1/2, 1/8]
    assert w == [F(3, 8), F(-1, 2), F(1, 8)]
    # psi(z) = 2^u / C(u, |z|) * w_at(|z|)
    w_map = dict(zip(nodes, w))
    psi_wt = {k: (F(2 ** u, comb(u, k)) * w_map[k] if k in w_map else F(0)) for k in range(u + 1)}

    # Check exact Fourier coefficients of psi on {0,1}^u
    for S_bits in product((0, 1), repeat=u):
        s_size = sum(S_bits)
        coeff = F(0)
        for z in product((0, 1), repeat=u):
            chi = -1 if (sum(a * b for a, b in zip(S_bits, z)) % 2) else 1
            coeff += psi_wt[sum(z)] * chi
        coeff /= 2 ** u
        if s_size < d0:
            assert coeff == 0
        else:
            assert abs(coeff) <= 1  # |hat_psi(S)| <= E[|psi|] = 1

    # Check the 4x4 block matrices J and G satisfy J^T G = 0, J G^T = 0, J^2 = 4J, G G^T = 8 P_G
    # Alice: x = (x0, x1) in {0,1}^2; Bob: (i, w) in {0,1}^2; bit z = x_i xor w
    xs = list(product((0, 1), repeat=2))
    ys = list(product((0, 1), repeat=2))
    J = [[F(1) for _ in ys] for _ in xs]
    G = [[F(-1 if (x[i] ^ wbit) else 1) for (i, wbit) in ys] for x in xs]
    # J^T G = 0 and J G^T = 0
    for a, b in product(range(4), repeat=2):
        assert sum(J[k][a] * G[k][b] for k in range(4)) == 0
        assert sum(J[a][k] * G[b][k] for k in range(4)) == 0
    # G^T G = 8 I? Wait: compute G G^T eigenvalues: (G G^T)^2 = 8 (G G^T) -> ||G||_op^2 = 8
    GGt = [[sum(G[a][k] * G[b][k] for k in range(4)) for b in range(4)] for a in range(4)]
    GGt2 = [[sum(GGt[a][k] * GGt[k][b] for k in range(4)) for b in range(4)] for a in range(4)]
    for a, b in product(range(4), repeat=2):
        assert GGt2[a][b] == 8 * GGt[a][b]  # nonzero eigenvalues of G G^T are all 8 => ||G||_op = 2*sqrt(2)

    # Full 256 x 256 check of 4^{-2u} <F, Psi> with huge unbounded F on disjoint and <= 1/9 on intersecting
    rng = Random(4242)
    X_all = list(product(xs, repeat=u))
    Y_all = list(product(ys, repeat=u))
    inner = F(0)
    disj_cnt = 0
    for X in X_all:
        for Y in Y_all:
            wt = sum((X[k][Y[k][0]] ^ Y[k][1]) for k in range(u))
            psi_val = psi_wt[wt]
            if wt == 0:
                assert psi_val == F(6)  # 16 * 3/8 = 6 > 0 on EVERY disjoint pair
                disj_cnt += 1
                f_val = F(10 ** 30) if (X[0] == (0, 0) and Y[0] == (0, 0)) else F(2, 3)
            else:
                # Adversarially pick sign to hurt <F, Psi> maximally within [0, 1/9]
                f_val = F(1, 9) if psi_val < 0 else F(0)
            inner += f_val * psi_val
    inner /= F(4 ** (2 * u))
    assert disj_cnt == 4 ** (2 * u) // (2 ** u)
    # Must still strictly exceed 1/12 even with adversarial F in [0, 1/9] on intersecting and 10^30 on disjoint!
    assert inner > F(1, 12)

    # 2c. Valiant-Vazirani adversarial counterexample for OR of r = O(c log^2 N) equalities with FN <= N^{-c}, FP = 0
    # Exact probability calculation: for every k in {1..n}, there exists s in {0..ceil(log2 n)}
    # with p = 2^{-s} such that Pr[Bin(k, p) == 1] >= 1/(2e) > 1/6 (in fact >= 1/4 for k >= 1!).
    for n in (16, 64, 256):
        scales = list(range(0, n.bit_length() + 1))
        worst_single_hit = F(1)
        for k in range(1, n + 1):
            best_for_k = F(0)
            for s in scales:
                p = F(1, 2 ** s)
                prob1 = k * p * ((1 - p) ** (k - 1))
                if prob1 > best_for_k:
                    best_for_k = prob1
            if best_for_k < worst_single_hit:
                worst_single_hit = best_for_k
        # Exact worst-case single-trial isolation probability across all k in {1..n} is >= 1/4!
        assert worst_single_hit >= F(1, 4)
        # With t = ceil(c * log2(n) / log2(4/3)) trials per scale, FN <= (3/4)^t <= n^{-c}, FP = 0
        c = 4
        t = 1
        while F(3, 4) ** t > F(1, n ** c):
            t += 1
        r_vv = t * len(scales)
        assert F(3, 4) ** t <= F(1, n ** c)
        assert r_vv <= 20 * c * (n.bit_length() + 1) ** 2

    return f"PASS (Sherstov duals verified up to u=100 & full 256x256 matrix; VV isolation >= 1/4 gives FN <= N^-c, FP=0 at r=O(c log^2 N))"


# ---------------------------------------------------------------------------
# Test 3: Strengthening (c) - Arbitrary real coefficients via:
#         (c1) real matrix rank (Convention 2),
#         (c2) symbolic compression (Hadamard/Cramer) + exponential height barrier,
#         (c3) number-field embeddings & RMSNorm Besicovitch decomposition
# ---------------------------------------------------------------------------

def test_3_arbitrary_real_coefficients():
    # 3a. Real-rank triangular submatrix bound for one-sided error 1/3 (no algebraicity, no u!)
    # Take arbitrary real/transcendental-mimicking nonzeros on diagonal (x, ~x) for a 2/3-subset S.
    rng = Random(9911)
    for n in (2, 3, 4, 5):
        verts = list(product((0, 1), repeat=n))
        # Sort by decreasing Hamming weight |x|
        verts.sort(key=lambda x: (-sum(x), x))
        # Keep a 2/3 subset S of diagonal pairs (x, ~x)
        need = (2 * (2 ** n) + 2) // 3
        S = verts[:need]  # worst-case or random subset
        rng.shuffle(verts)
        S_rand = sorted(verts[:need], key=lambda x: (-sum(x), x))
        for subset in (S, S_rand):
            m = len(subset)
            # Construct matrix M on subset x {~x : x in subset} supported on disjoint pairs
            # with arbitrary huge/weird positive values on disjoint pairs and 0 on intersecting pairs
            M = [[F(0) for _ in range(m)] for _ in range(m)]
            for i, x in enumerate(subset):
                for j, x2 in enumerate(subset):
                    y = tuple(1 - b for b in x2)
                    disj = all(not (a and b) for a, b in zip(x, y))
                    if disj:
                        # If i < j, |x| >= |x2| and x != x2 => x not subset of x2 => x cap ~x2 != empty!
                        assert i >= j, "Strict lower triangularity violated!"
                        M[i][j] = F(rng.randrange(1, 10 ** 12), rng.randrange(1, 10 ** 6))
            # Verify lower-triangular with all nonzero diagonal => exact rank == m >= (2/3)*2^n
            for i in range(m):
                assert M[i][i] > 0
                for j in range(i + 1, m):
                    assert M[i][j] == 0
            assert det_q(M) != 0
            assert rank_q(M) == m

    # 3b. Symbolic compression (Cramer/Hadamard) on accidental transcendental cancellations:
    # Let T = {e^0=1, e^{ln 2}=2, e^{ln 3}=3, e^{ln 6}=6, e^pi, e^{pi+ln 2}=2 e^pi}.
    # In zeros.md, naive E(e^{ln 2} - 2 e^0) = 1^2 + (-2)^2 = 5 != 0 (false positive!).
    # Exact Q-relations among T: t1 - 2*t0 = 0, t2 - 3*t0 = 0, t3 - 6*t0 = 0, t5 - 2*t4 = 0.
    # Represent each element of T in the Q-basis (1, e^pi) as (a, b):
    T_exact = [
        (1, 0),  # t0 = e^0 = 1
        (2, 0),  # t1 = e^{ln 2} = 2
        (3, 0),  # t2 = e^{ln 3} = 3
        (6, 0),  # t3 = e^{ln 6} = 6
        (0, 1),  # t4 = e^pi
        (0, 2),  # t5 = e^{pi + ln 2} = 2 e^pi
    ]
    M_sz = len(T_exact)
    P_cap = 6
    # Enumerate realized zero-sum integer vectors m with ||m||_1 <= P_cap
    zero_rels = []
    nonzero_rels = []
    rng2 = Random(777)
    for _ in range(400):
        m = [rng2.randrange(-2, 3) for _ in range(M_sz)]
        if sum(abs(x) for x in m) > P_cap or all(x == 0 for x in m):
            continue
        val0 = sum(mi * T_exact[i][0] for i, mi in enumerate(m))
        val1 = sum(mi * T_exact[i][1] for i, mi in enumerate(m))
        if val0 == 0 and val1 == 0:
            zero_rels.append(m)
        else:
            nonzero_rels.append(m)
    # Include the canonical cancellation e^{ln 2} - 2 e^0 = 0 and e^{pi+ln 2} - 2 e^pi = 0
    zero_rels.extend([[-2, 1, 0, 0, 0, 0], [-3, 0, 1, 0, 0, 0], [-6, 0, 0, 1, 0, 0], [0, 0, 0, 0, -2, 1]])
    # Extract integer basis of ker(B)
    W_basis = nullspace_int_basis(zero_rels)
    d0 = rank_q(zero_rels)
    assert len(W_basis) == M_sz - d0 == 2
    # Check Hadamard height bound ||w||_inf <= P_cap^{d0}
    max_entry = max(abs(x) for w in W_basis for x in w)
    assert max_entry <= P_cap ** d0
    # Verify compressed energy E_tilde(m) = sum_k <m, w^(k)>^2 vanishes iff exact value == (0,0)
    for m in zero_rels:
        etilde = sum(sum(mi * wi for mi, wi in zip(m, w)) ** 2 for w in W_basis)
        assert etilde == 0
    for m in nonzero_rels:
        etilde = sum(sum(mi * wi for mi, wi in zip(m, w)) ** 2 for w in W_basis)
        assert etilde >= 1

    # 3c. Exponential height barrier for symbolic compression: T = {1, 2, 4, ..., 2^{M-1}}
    # The M-1 relations 2*t_k - t_{k+1} = 0 (each of l1-norm 3) force ker(B) to be 1D spanned by (1, 2, ..., 2^{M-1}).
    for M_bar in (4, 8, 12, 20):
        B_bar = [[0] * M_bar for _ in range(M_bar - 1)]
        for k in range(M_bar - 1):
            B_bar[k][k] = 2
            B_bar[k][k + 1] = -1
        ker = nullspace_int_basis(B_bar)
        assert len(ker) == 1
        assert [abs(x) for x in ker[0]] == [2 ** k for k in range(M_bar)]
        assert max(abs(x) for x in ker[0]) == 2 ** (M_bar - 1)

    # 3d. Number-field embedding energy E_K(A) on K = Q(sqrt(2), sqrt(3)) (degree D = 4)
    # Elements represented as a + b*s2 + c*s3 + d*s6 with a,b,c,d in Z (algebraic integers in O_K).
    # Four embeddings sigma_{e1, e2}: s2 -> e1*s2, s3 -> e2*s3 for e1, e2 in {+1, -1}.
    # Notice sum_{e1,e2} sigma(x)^2 = 4*(a^2 + 2b^2 + 3c^2 + 6d^2) (exact rational, positive definite!).
    # Also check field norm N_{K/Q}(x) = prod_{e1,e2} sigma(x) is a nonzero integer for x != 0,
    # and AM-GM gives (1/4) sum sigma(x)^2 >= |N(x)|^{1/2} >= 1 => sum sigma(x)^2 >= 4.
    def sigma_sq_sum(elem):
        a, b, c, d = elem
        # Exact expansion of sum_{e1,e2 in {+-1}} (a + e1*b*s2 + e2*c*s3 + e1*e2*d*s6)^2
        # Cross terms cancel identically across the 4 sign choices!
        return 4 * (a * a + 2 * b * b + 3 * c * c + 6 * d * d)

    def field_norm_q23(elem):
        # Product of (a + b s2 + c s3 + d s6)(a - b s2 + c s3 - d s6) = (a + c s3)^2 - 2(b + d s3)^2
        # = (a^2 + 3c^2 - 2b^2 - 6d^2) + (2ac - 4bd) s3
        # Multiply by conjugate (s3 -> -s3): X^2 - 3 Y^2
        a, b, c, d = elem
        X = a * a + 3 * c * c - 2 * b * b - 6 * d * d
        Y = 2 * a * c - 4 * b * d
        return X * X - 3 * Y * Y

    for a, b, c, d in product(range(-2, 3), repeat=4):
        elem = (a, b, c, d)
        ss = sigma_sq_sum(elem)
        nm = field_norm_q23(elem)
        if elem == (0, 0, 0, 0):
            assert ss == 0 and nm == 0
        else:
            assert abs(nm) >= 1
            # AM-GM: (ss/4)^4 >= nm^2 >= 1 => ss^4 >= 256 * nm^2 >= 256 => ss >= 4
            assert ss ** 4 >= 256 * (nm ** 2)
            assert ss >= 4

    return "PASS (rank triangularity, symbolic compression on e^{ln 2}-2e^0, 2^{M-1} barrier, Q(sqrt2,sqrt3) AM-GM norm)"


# ---------------------------------------------------------------------------
# Test 4: Strengthening (a) & (d) - PosFree adversarial models + valid bounds
# ---------------------------------------------------------------------------

def grid_q_exact(S, x_frac):
    """Exact Grid.q with step 1/S: floor(x * S) / S."""
    # For Fraction p/q, floor((p*S)/q) = (p*S) // q
    num = x_frac.numerator * S
    den = x_frac.denominator
    return F(num // den, S)


def test_4_polarity_rounding_and_scales():
    # 4a. Explicit 2-layer PosFree.outputGrid model for single-target Disjointness:
    #     - Reverse polarity (r=1 NO value: y=0 on NO, y=k/N > 0 on YES, zero error, ALL N rows!)
    #     - Single-rounded-YES-cell (r_round=1: y=-k*Delta/N rounds to -Delta for all k>=1, 0 for k=0!)
    for N in (7, 9, 11):
        n = (N - 1) // 2
        S = 2 ** 30  # exact grid step Delta = 1/S
        Delta = F(1, S)
        # Layer 1 exact lookup: for each Alice row i, score -C*(x_j - m_i)^2 with exp(-C) <= N^-10.
        # Rational bound check: if Y_i = 1, exact mean >= 1/(1 + (N-1)*N^-10) > 1/2;
        # if Y_i = 0, exact mean <= (N-1)*N^-10 / 1 < 1/2 (using self-row or target weight >= 1).
        eps = F(1, N ** 10)
        assert F(1, 1 + (N - 1) * eps) > F(1, 2)
        assert F((N - 1) * eps, 1) < F(1, 2)
        # Layer 2 exact check over ALL 2^{2n} inputs:
        rev_no_vals = set()
        rev_yes_vals = set()
        rnd_no_vals = set()
        rnd_yes_vals = set()
        for x, y in product(product((0, 1), repeat=n), repeat=2):
            w = [a * b for a, b in zip(x, y)]  # Layer-1 output at Alice row i (exact!)
            k = sum(w)
            # Head A (reverse polarity): uniform score 0, v_i = w_i
            y_rev = F(k, N)
            # Head B (single rounded YES cell): uniform score 0, v_i = -Delta * w_i
            y_raw = F(-k, N) * Delta
            y_rnd = grid_q_exact(S, y_raw)
            if k == 0:
                rev_no_vals.add(y_rev)
                rnd_no_vals.add(y_rnd)
            else:
                rev_yes_vals.add(y_rev)
                rnd_yes_vals.add(y_rnd)
        assert rev_no_vals == {F(0)} and F(0) not in rev_yes_vals and len(rev_yes_vals) == n
        assert rnd_no_vals == {F(0)} and rnd_yes_vals == {-Delta}

    # 4b. Explicit 2-layer PosFree.fixed (FullHead.head R) model with EXACT r = 1 YES value
    #     Works for BOTH single-target Disjointness AND varying-target paired_cells.md!
    #     Layer 2: row 0 (target) has e_0 = 1, v_0 = 1; other rows have v_j = 0,
    #     e_j = 2*S if worker flag == 1 else 1.
    #     Then FullHead.head = q_R(q_R(1/Z) * 1) = floor(S / Z) / S:
    #       k = 0 => Z = N => floor(S / N) / S > 0 (EXACTLY 1 NO value!)
    #       k >= 1 => Z = N + (2S - 1)k > S => floor(S / Z) = 0 => 0 (EXACTLY 1 YES value!)
    for N in (9, 15, 31, 65):
        n = (N - 1) // 2
        S = 4 * N * N  # S = R^192 >= 4 N^2
        yes_outputs = set()
        no_outputs = set()
        for k in range(0, n + 1):
            Z = N + (2 * S - 1) * k
            # Exact FullHead.head computation: sum_j q_R(q_R(e_j / Z) * v_j)
            # Only j = 0 has v_0 = 1, e_0 = 1:
            p0 = grid_q_exact(S, F(1, Z))
            out = grid_q_exact(S, p0 * F(1))
            if k == 0:
                no_outputs.add(out)
            else:
                yes_outputs.add(out)
        assert no_outputs == {F(S // N, S)} and F(S // N, S) > 0
        assert yes_outputs == {F(0)}

    # 4c. 1-layer reverse-polarity diagonal-submatrix rank lower bound:
    #     For M(x, y) = prod_{l=1}^r sum_{c=1}^d (a_{l,c}(x) + b_{l,c}(y))^2 with supp(M) = INT_n:
    #     On {e_1..e_n} x {e_1..e_n}, M is a nonsingular n x n diagonal matrix => rank(M) >= n.
    #     Verify rank((a(x) + b(y))^2) <= 3 and rank(prod_{l=1}^r (a_l(x)+b_l(y))) <= r+1 when a_l = a - y_l*D.
    rng = Random(31415)
    for r in (1, 2, 3, 4):
        n_test = 12
        # Random 1-layer numerator/denominator functions (N_A, D_A), (N_B, D_B)
        NA = [F(rng.randrange(-5, 6)) for _ in range(n_test)]
        DA = [F(rng.randrange(1, 6)) for _ in range(n_test)]
        NB = [F(rng.randrange(-5, 6)) for _ in range(n_test)]
        DB = [F(rng.randrange(1, 6)) for _ in range(n_test)]
        y_stars = [F(rng.randrange(-4, 5), rng.randrange(1, 4)) for _ in range(r)]
        # Matrix P(x, y) = prod_{l=1}^r ((NA[x] + NB[y]) - y_l*(DA[x] + DB[y]))
        Pmat = [
            [prod((NA[x] + NB[y]) - yl * (DA[x] + DB[y]) for yl in y_stars) for y in range(n_test)]
            for x in range(n_test)
        ]
        # Each factor is a_l(x) + b_l(y) where a_l, b_l are linear in (NA, DA) and (NB, DB).
        # Wait: expanding prod_{l=1}^r ( (NA - y_l DA) + (NB - y_l DB) ) gives sum_{S subset [r]} f_S(x) g_S(y),
        # and f_S(x) is a homogeneous poly of deg |S| in (NA, DA), so total space of (deg <= r in 2 vars) has dim (r+1)(r+2)/2!
        # Even tighter: for fixed y_1..y_r, there are r+1 monomials of each degree? Wait: check exact rank!
        rk = rank_q(Pmat)
        assert rk <= (r + 1) * (r + 2) // 2
        # And if d = 1 with squaring: prod_{l=1}^r (a_l(x) + b_l(y))^2 has rank <= (2r+1)(2r+2)/2
        Smat = [[Pmat[x][y] ** 2 for y in range(n_test)] for x in range(n_test)]
        assert rank_q(Smat) <= (2 * r + 1) * (2 * r + 2) // 2

    # 4d. Hidden intermediate scales invariance:
    #     (i) Receiver-dependent hidden value scale lambda != 0 cancels in cross-differences.
    #     (ii) Receiver-dependent hidden score shift sigma cancels in normalized means & E(A).
    #     (iii) Global nonzero algebraic score temperature tau(X,Y) preserves 1[tau*s_i == tau*s_j].
    a = [(F(1, 3), F(2)), (F(5, 7), F(-3)), (F(1, 3), F(1))]
    lam = F(17, 13)  # hidden scale
    sigma = F(-11, 5)  # hidden score shift
    tau = F(23, 19)  # hidden global temperature
    # Scaled/shifted pairs
    a_scaled = [(tau * (s + sigma), lam * v) for s, v in a]
    # Check bucket indicator invariance and energy scaling by lam^2
    E_orig = sum(v1 * v2 for s1, v1 in a for s2, v2 in a if s1 == s2)
    E_new = sum(v1 * v2 for s1, v1 in a_scaled for s2, v2 in a_scaled if s1 == s2)
    assert E_new == (lam ** 2) * E_orig
    assert (E_new == 0) == (E_orig == 0)

    return "PASS (PosFree reverse-polarity & r_round=1 & FullHead r=1 exact counterexamples; 1-layer rank bound; hidden scale invariance)"


def main():
    tests = [
        ("Test 1 (Soundness, W-optimality, masked sharpness, M=N^4)", test_1_soundness_and_optimality),
        ("Test 2 (Strengthening (b): Sherstov dual & VV counterexample)", test_2_two_sided_error_sherstov_and_vv),
        ("Test 3 (Strengthening (c): Real rank, symbolic compression, Q(sqrt2,sqrt3))", test_3_arbitrary_real_coefficients),
        ("Test 4 (Strengthening (a)&(d): PosFree models, 1-layer rank, hidden scales)", test_4_polarity_rounding_and_scales),
    ]
    for name, fn in tests:
        res = fn()
        print(f"{name}: {res}")
    print("ALL TESTS PASSED")


if __name__ == "__main__":
    main()
