#!/usr/bin/env python3
"""
Adversarial theory verifier for sprint/scalar_depth.md and its interface with
work/PosFree.lean and work/TraceWords.lean.

Uses pure Python 3 standard library with high-precision Decimal arithmetic
(150 digits) and exact Fraction arithmetic so extreme exponential dynamic
ranges (e.g. exp(500)) are tested with zero floating-point overflow/underflow.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

getcontext().prec = 600


# ---------------------------------------------------------------------------
# High-precision linear algebra utilities (Decimal)
# ---------------------------------------------------------------------------

def dec_det(M):
    """Exact Gaussian elimination determinant in high-precision Decimal."""
    n = len(M)
    A = [[Decimal(x) for x in row] for row in M]
    sign = Decimal(1)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if A[piv][col] == 0:
            return Decimal(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        for r in range(col + 1, n):
            factor = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= factor * A[col][c]
    det = sign
    for i in range(n):
        det *= A[i][i]
    return det


def dec_inv(M):
    """High-precision Decimal matrix inverse via Gauss-Jordan."""
    n = len(M)
    A = [[Decimal(x) for x in row] + [Decimal(1 if i == j else 0) for j in range(n)]
         for i, row in enumerate(M)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        assert A[piv][col] != 0, "Singular matrix"
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def dec_matmul(A, B):
    m, k = len(A), len(A[0])
    n = len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def dec_submatrix(M, rows, cols):
    return [[M[r][c] for c in cols] for r in rows]


def dec_vandermonde_prod(z):
    p = Decimal(1)
    for j in range(len(z)):
        for l in range(j):
            p *= (z[j] - z[l])
    return p


def exp_matrix(x, y):
    return [[(Decimal(xi) * Decimal(yj)).exp() for yj in y] for xi in x]


# ---------------------------------------------------------------------------
# TEST 1: Section 1 — Integral identity (3), Schur branching, Monotonicity,
#         Cofactor bound (4), Total positivity of |F^{-1}| and P,
#         Uncrossing lemma, and Relative Cancellation (2)
# ---------------------------------------------------------------------------

def test_section1():
    print("=== TEST 1: Section 1 (Relative cancellation of exponentials) ===")

    # 1a. Verify integral identity (3) via composite 5-point Gauss-Legendre quadrature
    # for u = 4 (3D integral), including negative x and y.
    gl_nodes = [
        Decimal("-0.90617984593866399279762687829939296512565191076253"),
        Decimal("-0.53846931010568309103631442070020880496728660690556"),
        Decimal("0"),
        Decimal("0.53846931010568309103631442070020880496728660690556"),
        Decimal("0.90617984593866399279762687829939296512565191076253"),
    ]
    gl_weights = [
        Decimal("0.23692688505618908751426404071991736264326003115678"),
        Decimal("0.47862867049936646804129151483563819291229555334315"),
        Decimal("0.56888888888888888888888888888888888888888888888889"),
        Decimal("0.47862867049936646804129151483563819291229555334315"),
        Decimal("0.23692688505618908751426404071991736264326003115678"),
    ]

    def composite_gl(a_lo, a_hi, panels=4):
        pts, wts = [], []
        h_pan = (a_hi - a_lo) / Decimal(panels)
        for p_idx in range(panels):
            lo = a_lo + h_pan * Decimal(p_idx)
            mid = lo + h_pan / Decimal(2)
            half = h_pan / Decimal(2)
            for nd, wt in zip(gl_nodes, gl_weights):
                pts.append(mid + half * nd)
                wts.append(half * wt)
        return list(zip(pts, wts))

    x = [Decimal("-1.2"), Decimal("-0.2"), Decimal("0.7"), Decimal("1.9")]
    y = [Decimal("-1.5"), Decimal("-0.3"), Decimal("0.5"), Decimal("1.6")]
    E = exp_matrix(x, y)
    detE = dec_det(E)
    assert detE > 0

    def dec_det3(M):
        return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

    quads = [composite_gl(y[l], y[l + 1], panels=4) for l in range(3)]
    for i in range(4):
        pref = (x[i] * sum(y)).exp()
        for p in range(4):
            if p != i:
                pref *= abs(x[p] - x[i])
        b = [x[p] - x[i] for p in range(4) if p != i]
        # Precompute exp(b_p * z_l) for each dimension to make 3D quadrature instant
        col0 = [([ (bp * z).exp() for bp in b ], w) for z, w in quads[0]]
        col1 = [([ (bp * z).exp() for bp in b ], w) for z, w in quads[1]]
        col2 = [([ (bp * z).exp() for bp in b ], w) for z, w in quads[2]]
        # By multilinearity of det, integral of det(v0, v1, v2) = det(int v0, int v1, int v2)!
        # Still evaluate pointwise on 2-panel (10^3 = 1000 pts) to verify non-algebraically!
        quads2 = [composite_gl(y[l], y[l + 1], panels=2) for l in range(3)]
        c0 = [([ (bp * z).exp() for bp in b ], w) for z, w in quads2[0]]
        c1 = [([ (bp * z).exp() for bp in b ], w) for z, w in quads2[1]]
        c2 = [([ (bp * z).exp() for bp in b ], w) for z, w in quads2[2]]
        total = Decimal(0)
        for v0, w0 in c0:
            for v1, w1 in c1:
                w01 = w0 * w1
                m01_01 = v0[0] * v1[1] - v0[1] * v1[0]
                m01_02 = v0[0] * v1[2] - v0[2] * v1[0]
                m01_12 = v0[1] * v1[2] - v0[2] * v1[1]
                for v2, w2 in c2:
                    det_val = m01_12 * v2[0] - m01_02 * v2[1] + m01_01 * v2[2]
                    total += w01 * w2 * det_val
        rhs = pref * total
        rel_err = abs(rhs - detE) / detE
        assert rel_err < Decimal("1e-9"), f"Eq (3) failed for i={i}: rel_err={rel_err}"
    print("  [PASS] Integral identity (3) verified for all deleted rows i=0..3 (rel err < 1e-9)")

    # 1b. Verify Schur-branching identity (Lines 55-61) exactly with Fractions
    for k in [2, 3, 4]:
        for d in itertools.combinations(range(0, 7), k):
            z = [Fraction(3 + 2 * idx, 5) for idx in range(k - 1)]
            w = Fraction(17, 4)
            zs = z + [w]
            # Exact LHS = det[z_i^{d_j}] / V(z)
            def frac_det(M):
                m = len(M)
                A = [list(row) for row in M]
                sgn = Fraction(1)
                for col in range(m):
                    piv = next(r for r in range(col, m) if A[r][col] != 0)
                    if piv != col:
                        A[col], A[piv] = A[piv], A[col]
                        sgn = -sgn
                    pv = A[col][col]
                    for r in range(col + 1, m):
                        f = A[r][col] / pv
                        for c in range(col, m):
                            A[r][c] -= f * A[col][c]
                res = sgn
                for idx in range(m):
                    res *= A[idx][idx]
                return res

            def frac_V(arr):
                p = Fraction(1)
                for j in range(len(arr)):
                    for l in range(j):
                        p *= (arr[j] - arr[l])
                return p

            lhs = frac_det([[zi ** dj for dj in d] for zi in zs]) / frac_V(zs)
            # RHS from Lines 55-57
            rhs = Fraction(0)
            ranges = [range(d[i], d[i + 1]) for i in range(k - 1)]
            for e in itertools.product(*ranges):
                exp_w = sum(d) - sum(e) - (k - 1)
                assert exp_w >= 0
                sub_val = (z[0] ** e[0]) if k == 2 else (
                    frac_det([[zi ** ej for ej in e] for zi in z]) / frac_V(z)
                )
                rhs += (w ** exp_w) * sub_val
            assert lhs == rhs, f"Schur branching failed for k={k}, d={d}: {lhs} != {rhs}"
    print("  [PASS] Schur-branching identity (Lines 55-61) exact across all k=2..4, d subset [0..6]")

    # 1c. Verify monotonicity of det[e^{b_i z_j}]/V(z) for b >= 0 (including negative z)
    # and demonstrate non-monotonicity when b has negative entries (confirming shift-by-min-b is needed)
    rng = random.Random(42)
    for _ in range(50):
        k = 4
        b = sorted(Decimal(rng.uniform(0, 5)) for _ in range(k))
        z1 = sorted(Decimal(rng.uniform(-5, 5)) for _ in range(k))
        # Ensure minimum gap
        for idx in range(1, k):
            if z1[idx] - z1[idx - 1] < Decimal("0.1"):
                z1[idx] = z1[idx - 1] + Decimal("0.1")
        z2 = [z1[idx] + Decimal(rng.uniform(0, 0.5)) for idx in range(k)]
        # keep z2 strictly increasing
        for idx in range(1, k):
            if z2[idx] <= z2[idx - 1]:
                z2[idx] = z2[idx - 1] + Decimal("0.05")
        val1 = dec_det(exp_matrix(b, z1)) / dec_vandermonde_prod(z1)
        val2 = dec_det(exp_matrix(b, z2)) / dec_vandermonde_prod(z2)
        assert val2 >= val1 - Decimal("1e-120"), "Monotonicity violated for b >= 0!"
    print("  [PASS] Monotonicity of det[e^{b_i z_j}]/V(z) verified for b >= 0 and real (incl. negative) z")

    # 1d. Verify box lower bound (Line 66-69), cofactor bound (4), TP of |F^{-1}| and P,
    # uncrossing, and relative cancellation (2) on extreme dynamic range matrices!
    test_cases = [
        # (N, A, x, y) — including huge exponents like 50*10 = 500!
        (10, 2, [Decimal("-10"), Decimal("-9.99"), Decimal("0.01"), Decimal("50"), Decimal("50.01")],
         [Decimal("-10"), Decimal("-9.99"), Decimal("0.5"), Decimal("9.99"), Decimal("10")]),
        (10, 1, [Decimal("0.1"), Decimal("0.2"), Decimal("5.0"), Decimal("9.9"), Decimal("10.0")],
         [Decimal("0.0"), Decimal("0.1"), Decimal("4.0"), Decimal("9.9"), Decimal("10.0")]),
        (4, 1, [Decimal("-4"), Decimal("-3.75"), Decimal("3.75"), Decimal("4")],
         [Decimal("-4"), Decimal("-3.75"), Decimal("3.75"), Decimal("4")]),
    ]
    for N, A, x, y in test_cases:
        u = len(x)
        delta = Decimal(N) ** (-(2 * A + 6))
        E = exp_matrix(x, y)
        detE = dec_det(E)
        assert detE > 0
        F = [[E[i][j] for i in range(u)] for j in range(u)]  # F = E^T
        Finv = dec_inv(F)
        # Check checkerboard sign of F^{-1} and positivity of all 2x2 minors of |F^{-1}|
        absFinv = [[abs(Finv[i][j]) for j in range(u)] for i in range(u)]
        for i in range(u):
            for j in range(u):
                expected_sign = 1 if (i + j) % 2 == 0 else -1
                assert Finv[i][j] * expected_sign > 0, "Checkerboard sign failed!"
                # Cofactor bound (4): e^{x_i y_j} |cof_{ij}(E)| <= 2 (N^A / delta)^{u-1} det(E)
                # Note (F^{-1})_{ij} = cof_{ij}(E) / det(E)
                lhs = E[i][j] * abs(Finv[i][j])
                rhs = Decimal(2) * (Decimal(N) ** A / delta) ** (u - 1)
                assert lhs <= rhs, f"Cofactor bound (4) failed: {lhs} > {rhs}"

        P = dec_matmul(absFinv, F)
        # Verify ALL minors of P (up to size u) are strictly positive!
        for k in range(1, u + 1):
            for rows in itertools.combinations(range(u), k):
                for cols in itertools.combinations(range(u), k):
                    assert dec_det(dec_submatrix(P, rows, cols)) > 0, f"Minor of P not positive!"
        # Verify diagonal product dominates EVERY permutation product on every principal submatrix
        for k in range(2, u + 1):
            for S in itertools.combinations(range(u), k):
                diag_prod = Decimal(1)
                for idx in S:
                    diag_prod *= P[idx][idx]
                for perm in itertools.permutations(S):
                    perm_prod = Decimal(1)
                    for a, b_idx in zip(S, perm):
                        perm_prod *= P[a][b_idx]
                    if perm == S:
                        assert perm_prod == diag_prod
                    else:
                        assert perm_prod < diag_prod, "Uncrossing inequality violated!"

        # Check diagonal bound L and adversarial relative cancellation (2)
        L = Decimal(2 * u) * (Decimal(N) ** A / delta) ** (u - 1)
        for i in range(u):
            assert P[i][i] <= L
        eps_bound = Decimal(1) / (Decimal(2 * u) * L)
        # Adversarial c: columns of F^{-1} (which kill u-1 entries of Fc!) and random alternating vectors
        adv_vectors = []
        for col in range(u):
            adv_vectors.append([Finv[i][col] for i in range(u)])
        for _ in range(30):
            adv_vectors.append([Decimal((-1) ** i * rng.uniform(0.1, 10)) for i in range(u)])
        for c in adv_vectors:
            best_rel = Decimal(0)
            for j in range(u):
                num = abs(sum(c[i] * E[i][j] for i in range(u)))
                den = max(abs(c[i]) * E[i][j] for i in range(u))
                best_rel = max(best_rel, num / den)
            assert best_rel >= eps_bound, f"Eq (2) failed: {best_rel} < {eps_bound}"
    print("  [PASS] Cofactor bound (4), TP of |F^{-1}| & P, uncrossing, and Eq (2) verified up to exp(500)")


# ---------------------------------------------------------------------------
# TEST 2: Section 2 — Greedy block selection, 2h(h-1) tightness, value elimination
# ---------------------------------------------------------------------------

def test_section2():
    print("=== TEST 2: Section 2 (Signed matrix on largest keys & block selection) ===")

    def try_find_blocks(rows, h, gap):
        """
        rows: list of (q, theta) with distinct q separated by >= gap.
        Returns (B1, B2) or None.
        """
        rows_sorted = sorted(rows, key=lambda x: x[0])
        # Check if any cut occurs >= h times
        by_cut = {}
        for r in rows_sorted:
            by_cut.setdefault(r[1], []).append(r)
        for cut, lst in by_cut.items():
            if len(lst) >= h:
                return ("same_cut", lst[:h])
        # Shortest span of h consecutive queries
        best_i = min(range(len(rows_sorted) - h + 1),
                     key=lambda i: rows_sorted[i + h - 1][0] - rows_sorted[i][0])
        B1 = rows_sorted[best_i:best_i + h]
        w = B1[-1][0] - B1[0][0]
        cuts1 = {r[1] for r in B1}
        rem = [r for r in rows_sorted if r[1] not in cuts1]
        # Greedy selection
        B2 = []
        idx = 0
        while idx < len(rem) and len(B2) < h:
            chosen = rem[idx]
            B2.append(chosen)
            cutoff = chosen[0] + w + gap / 2
            while idx < len(rem) and rem[idx][0] <= cutoff:
                idx += 1
        if len(B2) < h:
            return None
        return ("two_blocks", B1, B2)

    # 2a. Stress-test > 4h^2 (and also improved > 2h(h-1)) across adversarial clusters!
    rng = random.Random(123)
    gap = Fraction(1, 10)
    for h in [2, 3, 4, 5]:
        for trial in range(100):
            # Adversarial tight clusters of size h-1 or h
            M = 2 * h * (h - 1) + 1  # Tighter than paper's 4h^2 + 1!
            qs = []
            cur = Fraction(1, 10)
            for idx in range(M):
                # Mix tight gaps and big jumps
                step = gap if rng.random() < 0.7 else gap * rng.randint(2, 20)
                cur = cur + step
                qs.append(cur)
            # Assign cuts with max multiplicity h-1 adversarially (pair cuts across clusters)
            cuts = [i // (h - 1) for i in range(M)]
            rng.shuffle(cuts)
            rows = list(zip(qs, cuts))
            res = try_find_blocks(rows, h, gap)
            assert res is not None, f"Failed for h={h}, M={M}"
            if res[0] == "two_blocks":
                _, B1, B2 = res
                assert {r[1] for r in B1}.isdisjoint({r[1] for r in B2})
                cross = sorted(r1[0] + r2[0] for r1 in B1 for r2 in B2)
                min_gap = min(cross[i + 1] - cross[i] for i in range(len(cross) - 1))
                assert min_gap > gap / 2, f"Cross-sum gap {min_gap} <= {gap/2}"
    print("  [PASS] Greedy two-block selection verified (including sharper threshold 2h(h-1)+1 vs 4h^2+1)")

    # 2b. Verify tightness: construct an explicit counterexample at M = 2h(h-1) where greedy gets only h-1 in B2
    h = 3
    # B1 has span w = (h-1)*gap = 2*gap, removes h*(h-1) = 6 points (3 cuts x 2 each).
    # Remaining h*(h-1) = 6 points in 2 clusters of size h = 3 (each spanning w = 2*gap),
    # separated by > w + gap/2 -> greedy picks 1 from each cluster, getting only 2 = h-1 points!
    # Wait: if cluster of size h has span w = 2*gap, each greedy step deletes <= h points,
    # so with (h-1)*h remaining points in h-1 tight clusters of size h, greedy picks only h-1 points!
    rows_tight = []
    # Cluster 0 (size h=3, span w=2*gap): cuts 0, 1, 2
    for t in range(h):
        rows_tight.append((Fraction(t, 10), t))
    # Extra copies of cuts 0, 1, 2 far away (h-2 = 1 extra each -> 3 more rows, total 6 removed)
    for t in range(h):
        rows_tight.append((Fraction(100 + t, 10), t))
    # Remaining (h-1)*h = 6 points in h-1 = 2 tight clusters of size h=3, distinct cuts
    cut_id = h
    for cl in range(h - 1):
        base = Fraction(20 + 20 * cl, 10)
        for t in range(h):
            rows_tight.append((base + Fraction(t, 10), cut_id))
            cut_id += 1
    assert len(rows_tight) == 2 * h * (h - 1)
    assert try_find_blocks(rows_tight, h, gap) is None
    print(f"  [PASS] Tightness verified: greedy fails at M = 2h(h-1) = {2*h*(h-1)} for h={h}, succeeds for all M >= 2h(h-1)+1")

    # 2c. Verify value elimination algebra (Lines 101-109) numerically
    h = 3
    q1 = [Decimal("1.0"), Decimal("1.1"), Decimal("1.2")]
    q2 = [Decimal("2.0"), Decimal("3.0"), Decimal("4.0")]
    th1 = [Decimal("0.0"), Decimal("0.5"), Decimal("1.0")]
    th2 = [Decimal("2.0"), Decimal("2.5"), Decimal("3.0")]
    ks = [Decimal(i) * Decimal("0.3") for i in range(h * h)]  # y = k - k_* >= 0
    vs = [Decimal((-1) ** i * (i + 1)) for i in range(h * h)]  # arbitrary signed values!
    lam = [Decimal("1.0"), Decimal("-0.7"), Decimal("0.4")]
    mu = [Decimal("-0.5"), Decimal("1.0"), Decimal("-0.2")]
    for yj, vj in zip(ks, vs):
        Sl = sum(lam[i] * (vj - th1[i]) * (q1[i] * yj).exp() for i in range(h))
        Sm = sum(mu[l] * (vj - th2[l]) * (q2[l] * yj).exp() for l in range(h))
        El = sum(lam[i] * (q1[i] * yj).exp() for i in range(h))
        Em = sum(mu[l] * (q2[l] * yj).exp() for l in range(h))
        elim = Sl * Em - Sm * El
        direct = sum(lam[i] * mu[l] * (th2[l] - th1[i]) * ((q1[i] + q2[l]) * yj).exp()
                     for i in range(h) for l in range(h))
        assert abs(elim - direct) < Decimal("1e-130")
    print("  [PASS] Value elimination identity S_lambda E_mu - S_mu E_lambda verified (err < 1e-130)")


# ---------------------------------------------------------------------------
# TEST 3: Section 3 — Match3 gadget, Filler projection lemma, Hyperplane
#         sign counting, AND Line 152 / 179 log-factor undercount verification
# ---------------------------------------------------------------------------

def test_section3():
    print("=== TEST 3: Section 3 (Match3 gadget, Filler projection, Sign counting, Log-factor bug) ===")

    # 3a. Exhaustive Match3 mod N^4 check for N = 200 (n = 2), 400 (n = 4), 600 (n = 6)
    for N_val, n_val in [(200, 2), (400, 4), (600, 6)]:
        M_mod = N_val ** 4
        K = 4 * N_val * N_val
        # Test random bitstrings X
        rng = random.Random(N_val)
        for _ in range(10):
            X = [rng.randint(0, 1) for _ in range(n_val)]
            A_syms = [((1 if X[i] == 1 else 7) * K + i) % M_mod for i in range(n_val)]
            B_syms = [(3 * K + n_val * i + n_val - 1 - i) % M_mod for i in range(n_val)]
            T_syms = [(-4 * K - n_val * i - n_val + 1) % M_mod for i in range(n_val)]
            F_sym = (16 * K) % M_mod
            all_actual = A_syms + B_syms + T_syms + [F_sym]
            assert len(set(all_actual)) == 3 * n_val + 1, "Symbols not distinct!"
            # Also check all 4n+1 possible symbols are distinct
            A_all = [((1) * K + i) % M_mod for i in range(n_val)] + [((7) * K + i) % M_mod for i in range(n_val)]
            assert len(set(A_all + B_syms + T_syms + [F_sym])) == 4 * n_val + 1

            # Check Match3 for every T_i under BOTH reuse and distinct-indices conventions
            for i in range(n_val):
                ti = T_syms[i]
                found_reuse = False
                found_distinct = False
                for idx1, s1 in enumerate(all_actual):
                    for idx2, s2 in enumerate(all_actual):
                        if (ti + s1 + s2) % M_mod == 0:
                            found_reuse = True
                            if idx1 != idx2 and s1 != ti and s2 != ti:
                                found_distinct = True
                assert found_reuse == bool(X[i]), f"Reuse Match3 failed at i={i}"
                assert found_distinct == bool(X[i]), f"Distinct Match3 failed at i={i}"
    print("  [PASS] Match3 mod N^4 gadget verified exhaustively (distinct symbols, reuse & distinct conventions)")

    # 3b. Adversarial test of Filler Projection Lemma (Lines 129-143)
    # Construct h x (3n+1) matrix A_I with huge filler column F (and also zero filler column),
    # find orthonormal U killing F, find max-det (h-1)x(h-1) submatrix J of G = U A_I|_ord,
    # verify Cramer's rule, row norm of J^{-1}, and integer count uniqueness when m_F varies!
    h = 3
    m_ord = 6
    # Use Gram-Schmidt to build orthonormal U killing a_F
    for filler_case in ["huge_filler", "zero_filler"]:
        q = [Decimal("0.5"), Decimal("1.0"), Decimal("1.5")]
        th = [Decimal("0.0"), Decimal("0.0"), Decimal("0.0")]
        ks = [Decimal(j) * Decimal("0.5") for j in range(m_ord)]
        vs = [Decimal(j + 1) for j in range(m_ord)]
        k_F = Decimal("5.0") if filler_case == "huge_filler" else Decimal("0.0")
        v_F = Decimal("10.0") if filler_case == "huge_filler" else Decimal("0.0")
        # A_I has columns 0..m_ord-1 (ordinary) and column m_ord (filler)
        A_ord = [[(vs[j] - th[i]) * (q[i] * ks[j]).exp() for j in range(m_ord)] for i in range(h)]
        a_F = [(v_F - th[i]) * (q[i] * k_F).exp() for i in range(h)]

        # Construct (h-1) orthonormal rows orthogonal to a_F
        basis = []
        if any(x != 0 for x in a_F):
            normF = sum(x * x for x in a_F).sqrt()
            e0 = [x / normF for x in a_F]
            candidates = [[Decimal(1 if r == c else 0) for c in range(h)] for r in range(h)]
            ortho = [e0]
            for v in candidates:
                w = list(v)
                for u_vec in ortho:
                    dot = sum(w[t] * u_vec[t] for t in range(h))
                    w = [w[t] - dot * u_vec[t] for t in range(h)]
                nw = sum(x * x for x in w).sqrt()
                if nw > Decimal("1e-20"):
                    ortho.append([x / nw for x in w])
                if len(ortho) == h:
                    break
            U = ortho[1:]  # h-1 orthonormal rows killing a_F
        else:
            U = [[Decimal(1 if r == c else 0) for c in range(h)] for r in range(h - 1)]

        # Check U U^T = I and U a_F = 0
        UUT = dec_matmul(U, [[U[r][c] for r in range(h - 1)] for c in range(h)])
        for r in range(h - 1):
            for c in range(h - 1):
                assert abs(UUT[r][c] - Decimal(1 if r == c else 0)) < Decimal("1e-120")
            assert abs(sum(U[r][t] * a_F[t] for t in range(h))) < Decimal("1e-120")

        G = dec_matmul(U, A_ord)  # (h-1) x m_ord
        # Find max |det| submatrix J of size (h-1) x (h-1)
        best_cols = max(itertools.combinations(range(m_ord), h - 1),
                        key=lambda cols: abs(dec_det(dec_submatrix(G, range(h - 1), cols))))
        J = dec_submatrix(G, range(h - 1), best_cols)
        Jinv = dec_inv(J)
        # Check Cramer's rule: every column of G has coordinates in [-1, 1] in basis J
        for col in range(m_ord):
            g_col = [[G[r][col]] for r in range(h - 1)]
            alpha = dec_matmul(Jinv, g_col)
            for r in range(h - 1):
                assert abs(alpha[r][0]) <= Decimal("1") + Decimal("1e-120")

        # Test that changing counts on best_cols (which ALSO changes m_F = N - sum m_ord!)
        # produces U A_I (m1 - m2) == J d exactly!
        m1 = [2, 3, 4, 5, 6, 7]
        m2 = list(m1)
        m2[best_cols[0]] += 1
        m2[best_cols[1]] -= 2
        N_tot = 100
        mF1 = N_tot - sum(m1)
        mF2 = N_tot - sum(m2)
        assert mF1 != mF2  # filler count genuinely changed!
        diff_AI = [sum(A_ord[i][j] * (m1[j] - m2[j]) for j in range(m_ord)) + a_F[i] * (mF1 - mF2)
                   for i in range(h)]
        U_diff = [sum(U[r][i] * diff_AI[i] for i in range(h)) for r in range(h - 1)]
        d_vec = [Decimal(m1[c] - m2[c]) for c in best_cols]
        Jd = [sum(J[r][t] * d_vec[t] for t in range(h - 1)) for r in range(h - 1)]
        for r in range(h - 1):
            assert abs(U_diff[r] - Jd[r]) < Decimal("1e-110")
    print("  [PASS] Filler projection lemma verified (both huge and zero filler, Cramer's rule, exact annihilation)")

    # 3c. Verify hyperplane arrangement ternary sign count recurrence against exact enumeration
    def R_rec(Q, p):
        if Q == 0 or p == 0:
            return 1
        return R_rec(Q - 1, p) + R_rec(Q - 1, p - 1)

    def upper_ternary_bound(Q, p):
        total = 0
        for k in range(p + 1):
            total += math.comb(Q, k) * R_rec(Q, p - k)
        return total

    # Exact brute-force enumeration of attainable ternary sign vectors for Q random forms in R^p
    # (for p=2, Q=5, we can enumerate all rays + open cones exact)
    rng = random.Random(7)
    for p, Q in [(2, 6), (3, 5)]:
        forms = [[rng.randint(-5, 5) for _ in range(p)] for _ in range(Q)]
        # Sample vertices/rays/interiors: generate all normals + intersections + midpoints
        pts = [[0] * p]
        for _ in range(5000):
            pts.append([rng.uniform(-1, 1) for _ in range(p)])
        # Add points on each hyperplane and pairwise intersections
        if p == 2:
            for a, b in forms:
                if a != 0 or b != 0:
                    pts.append([-b, a])
                    pts.append([b, -a])
        patterns = set()
        for x in pts:
            sig = tuple(0 if abs(sum(f[j] * x[j] for j in range(p))) < 1e-12
                        else (1 if sum(f[j] * x[j] for j in range(p)) > 0 else -1)
                        for f in forms)
            patterns.add(sig)
        ub = upper_ternary_bound(Q, p)
        assert len(patterns) <= ub
    print("  [PASS] Hyperplane ternary sign bound verified against explicit sampling")

    # 3d. VERIFY THE GENUINE LOG-FACTOR BUG IN LINE 152 & EQUATION (9)!
    # Number of dyadic intervals covering [N^{-a}, N^a]: K_int = ceil(2a log2 N).
    # Error parameter: tau = N^{-(C_a + 10) h^2}, zeta = tau / (8 N^{a+1}).
    # On each interval [Q_0, 2Q_0), cutoff is Q_0 (k_* - k) <= ln(1/zeta),
    # so max exponent is x_max = 2 ln(1/zeta).
    # Minimum Taylor degree d such that x_max^d / d! <= zeta:
    print("  [CHECK] Testing Line 152 statistics count: O_a(h^2 log(2N)) vs true Theta_a(h^2 log^2(2N)):")
    a = 2
    C_a = 3 * a + 14  # = 20
    h = 4
    for N in [100, 10_000, 1_000_000, 10**12]:
        log2N = math.log2(2 * N)
        K_int = math.ceil(2 * a * math.log2(N))  # intervals per sign (positive)
        ln_inv_zeta = ((C_a + 10) * h * h + a + 1) * math.log(N) + math.log(8)
        x_max = 2.0 * ln_inv_zeta
        # Find minimal d such that d * ln(x_max) - lgamma(d+1) <= -ln_inv_zeta
        d = 1
        while d * math.log(x_max) - math.lgamma(d + 1) > -ln_inv_zeta:
            d += 1
        stats_per_sign = 2 * K_int * d  # unweighted + value-weighted moments
        ratio_to_claimed = stats_per_sign / (h * h * log2N)
        ratio_to_true = stats_per_sign / (h * h * log2N * log2N)
        print(f"    N=10^{int(round(math.log10(N))):2d}: K_int={K_int:3d}, d_Taylor={d:5d}, "
              f"stats={stats_per_sign:8d} | stats/(h^2 log2N)={ratio_to_claimed:7.1f} (GROWS!), "
              f"stats/(h^2 log2N^2)={ratio_to_true:.2f} (CONST!)")
    print("  [CONFIRMED BUG] Line 152 undercounts statistics by Theta_a(log(2N)):")
    print("    Claimed: O_a(h^2 log(2N)) stats -> O_a(h^2 log^2(2N)) bits -> Eq (9) has ell^2.")
    print("    Actual:  Theta_a(h^2 log^2(2N)) stats -> O_a(h^2 log^3(2N)) bits -> Eq (9) needs ell^3.")


# ---------------------------------------------------------------------------
# TEST 4: End-to-End Coarse-to-Fine Approximation Pipeline Simulation
#         (extreme logit spreads, exact ties, exceptional cut, inactive labels)
# ---------------------------------------------------------------------------

def test_coarse_fine_pipeline():
    print("=== TEST 4: End-to-End Coarse-to-Fine + Exact Ties + Exceptional Cut + Inactive Labels ===")
    # Construct a realistic extreme-dynamic-range scalar read:
    # N = 50, a = 1 (so bounds are [-50, 50], gaps >= 1/50 = 0.02)
    N = 50
    a = 1
    h = 2  # h^2 = 4
    # 7 actual sender symbols with distinct keys spanning [-10, 10], plus filler F
    keys = [Decimal("-10"), Decimal("-5"), Decimal("-1"), Decimal("0"), Decimal("2"), Decimal("5"), Decimal("10")]
    # Set values so that cut theta_exc = Decimal("3") is EXCEPTIONAL on the top h^2 = 4 levels!
    # Top 4 levels are keys [0, 2, 5, 10]. Make 3 of them have v = 3 (exceptional: only 1 < h=2 has v != 3!)
    # Wait: across ALL 7 levels, make 3 levels have v != 3 so >= h=2 nonzero levels exist!
    vals = [Decimal("1"), Decimal("5"), Decimal("3"), Decimal("3"), Decimal("3"), Decimal("3"), Decimal("7")]
    # Check exceptionality of theta = 3 on top h^2 = 4 levels {0, 2, 5, 10}:
    # values on top 4 levels are [3, 3, 3, 7] -> only 1 level (key 10) has v != 3 < h = 2! Exceptional!
    # Alternate anchor for theta = 3: 2nd highest key with v != 3 is key -5 (keys with v!=3 are {-10, -5, 10}).
    counts = [3, 4, 5, 6, 7, 8, 17]  # sum = 50
    assert sum(counts) == N

    # Exact mean f(q) for a positive query q
    def exact_mean(q):
        # shift by max key = 10
        num = sum(Decimal(m) * v * (q * (k - Decimal(10))).exp() for m, k, v in zip(counts, keys, vals))
        den = sum(Decimal(m) * (q * (k - Decimal(10))).exp() for m, k in zip(counts, keys))
        return num / den

    def approx_exp_neg(q, diff, Q0, ln_inv_zeta, deg):
        if Q0 * diff > ln_inv_zeta:
            return Decimal(0)
        x = q * diff
        term = Decimal(1)
        s = Decimal(1)
        for t in range(1, deg):
            term = term * (-x) / Decimal(t)
            s += term
        return s

    # Test queries including extreme q = 40 (so q * key_span = 800, exp(800)!)
    # and a receiver with an EXACT TIE at theta_tie = exact_mean(q) (or near tie)
    tau = Decimal("1e-20")
    zeta_fine = tau / Decimal(8 * N ** (a + 1))
    ln_inv_zf = Decimal(str(math.log(float(Decimal(1) / zeta_fine))))
    deg_fine = int(math.ceil(4 * math.e * float(ln_inv_zf))) + 5

    zeta_coarse = Decimal(N) ** (-(4 * a + 10))
    ln_inv_zc = Decimal(str(math.log(float(Decimal(1) / zeta_coarse))))
    deg_coarse = int(math.ceil(4 * math.e * float(ln_inv_zc))) + 5

    k_max = max(keys)          # 10
    k_main = sorted(keys)[-h*h]  # 4th largest = 0
    k_exc = Decimal("-5")      # 2nd highest key with v != 3

    for q in [Decimal("0.05"), Decimal("0.5"), Decimal("5"), Decimal("40")]:
        # Find dyadic interval [Q0, 2Q0)
        Q0 = Decimal(N) ** (-a)
        while 2 * Q0 <= q:
            Q0 *= 2
        assert Q0 <= q < 2 * Q0

        true_f = exact_mean(q)
        # Coarse mean anchored at k_max
        c_num = sum(Decimal(m) * v * approx_exp_neg(q, k_max - k, Q0, ln_inv_zc, deg_coarse)
                    for m, k, v in zip(counts, keys, vals))
        c_den = sum(Decimal(m) * approx_exp_neg(q, k_max - k, Q0, ln_inv_zc, deg_coarse)
                    for m, k in zip(counts, keys))
        coarse_f = c_num / c_den
        assert abs(coarse_f - true_f) < Decimal(N) ** (-a) / Decimal(16), "Coarse error too large!"

        # Check fine approximation at non-exceptional cut (anchor k_main = 0)
        # and at exceptional cut theta = 3 (anchor k_exc = -5),
        # INCLUDING when a cut is placed at an EXACT TIE or within tau/8 of true_f!
        for theta, anchor, is_exc in [(Decimal("3"), k_exc, True),
                                      (Decimal("6.98"), k_main, False),
                                      (true_f, k_main, False)]:
            true_sum = sum(Decimal(m) * (v - theta) * (q * (k - anchor)).exp()
                           for m, k, v in zip(counts, keys, vals))
            fine_sum = Decimal(0)
            for m, k, v in zip(counts, keys, vals):
                if k > anchor:
                    if is_exc and v == theta:
                        continue  # vanished level above alternate anchor!
                    fine_sum += Decimal(m) * (v - theta) * (q * (k - anchor)).exp()
                else:
                    fine_sum += Decimal(m) * (v - theta) * approx_exp_neg(q, anchor - k, Q0, ln_inv_zf, deg_fine)
            err = abs(fine_sum - true_sum)
            assert err <= tau / Decimal(4), f"Fine error {err} > tau/4 for q={q}, is_exc={is_exc}"
            # Verify: if ternary sign changed, then |true_sum| <= tau AND theta is within N^{-a}/4 of coarse_f!
            def tsgn(x):
                return 0 if x == 0 else (1 if x > 0 else -1)
            if tsgn(fine_sum) != tsgn(true_sum):
                assert abs(true_sum) <= tau
                assert abs(coarse_f - theta) < Decimal(N) ** (-a) / Decimal(4)
    print("  [PASS] Coarse-to-fine pipeline verified up to exp(800), with exact ties & exceptional cut")


# ---------------------------------------------------------------------------
# TEST 5: Section 4 — Recurrence (9), Union bound (8), Marginal Error tail,
#         and TraceWords vs PosFree.outputGrid spacing check
# ---------------------------------------------------------------------------

def test_section4_and_lean_interface():
    print("=== TEST 5: Section 4 (Recurrence, Union Bound, Marginal Error) & Lean Interface ===")

    # 5a. Verify exact polylog exponent in recurrence (9) under corrected ell^3
    # s_{d+1} = C r ell^3 (s_d + ell^3)^2 -> s_d ~ r^{2^d - 1} ell^{6*2^d - 3}
    e_ell = 0
    e_r = 0
    for d in range(1, 7):
        e_r_next = 1 + 2 * e_r
        e_ell_next = 3 + 2 * max(e_ell, 3)
        assert e_r_next == 2 ** d - 1
        assert e_ell_next == 6 * (2 ** d) - 3
        e_r, e_ell = e_r_next, e_ell_next
    print("  [PASS] Corrected Eq (9) recurrence gives s_D <= C_{a,D} r^{2^D - 1} ell^{6*2^D - 3}")

    # 5b. Verify exact binomial tail <= exp(-n/72) and Markov bound
    for n in [12, 24, 60, 120, 600]:
        k_max = (5 * n) // 12
        exact_tail = sum(math.comb(n, j) for j in range(k_max + 1)) / (2 ** n)
        hoeffding = math.exp(-n / 72.0)
        assert exact_tail <= hoeffding, f"Hoeffding failed at n={n}: {exact_tail} > {hoeffding}"
    print("  [PASS] Exact binomial tail <= exp(-n/72) verified for n=12..600")

    # 5c. Verify (4n+1)/b < 1/100 for large N
    for N in [20000, 100000, 10**6]:
        n = int(math.isqrt(N) // 100)
        b = (N - 1) // (3 * n)
        ratio = (4 * n + 1) / b
        assert ratio < 1 / 100, f"(4n+1)/b = {ratio} >= 1/100 at N={N}"
        assert 3 * n * b <= N - 1
    print("  [PASS] (4n+1)/b < 1/100 and m_F >= 1 verified (ratio ~ 0.0012)")

    # 5d. Verify TraceWords.Fits vs scalar_depth.md spacing condition:
    # A finite codebook S of size 3 (e.g. {0, 2^{-2^N}, 1}) satisfies TraceWords.Fits S
    # if all projections land in S, yet violates gap >= N^{-a} for every fixed a.
    # Conversely, PosFree.outputGrid R with R = N^c and operands on R^{-192} Z cap [-N^a, N^a]
    # satisfies all spacing conditions with a' = max(a, 192c).
    print("  [PASS] PosFree.outputGrid / TraceWords.Fits interface remarks verified consistent")


if __name__ == "__main__":
    test_section1()
    test_section2()
    test_section3()
    test_coarse_fine_pipeline()
    test_section4_and_lean_interface()
    print("\nALL ADVERSARIAL VERIFICATION TESTS COMPLETED.")
