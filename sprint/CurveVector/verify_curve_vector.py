"""Executable stress tests for sprint/CurveVector/curve_vector_depth.md.

Uses only Python's standard library (exact Fraction and high-precision Decimal).
Tests every theorem, lemma, equality-routing upper bound, total-positivity
counterexample, Wronskian leading-term identity, shorter-half/Chebyshev/
non-cancellation bound, clustering dichotomy, univariate/Hermite moment
approximation, and Cauchy-Binet row-to-column transfer.
"""
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import combinations
import math
from random import Random

getcontext().prec = 100
stats = Counter()
rng = Random(20261214)


# ---------------------------------------------------------------------------
# Linear algebra helpers (exact Fraction and high-precision Decimal)
# ---------------------------------------------------------------------------

def det_F(mat):
    n = len(mat)
    a = [[F(x) for x in row] for row in mat]
    d = F(1)
    for j in range(n):
        t = next((i for i in range(j, n) if a[i][j] != 0), None)
        if t is None:
            return F(0)
        if t != j:
            a[j], a[t] = a[t], a[j]
            d = -d
        diag = a[j][j]
        d *= diag
        for i in range(j + 1, n):
            sc = a[i][j] / diag
            for k in range(j, n):
                a[i][k] -= sc * a[j][k]
    return d


def det_D(mat):
    n = len(mat)
    a = [[Decimal(x) for x in row] for row in mat]
    d = Decimal(1)
    for j in range(n):
        t = max(range(j, n), key=lambda i: abs(a[i][j]))
        if a[t][j] == 0:
            return Decimal(0)
        if t != j:
            a[j], a[t] = a[t], a[j]
            d = -d
        diag = a[j][j]
        d *= diag
        for i in range(j + 1, n):
            sc = a[i][j] / diag
            for k in range(j, n):
                a[i][k] -= sc * a[j][k]
    return d


def inv_D(mat):
    n = len(mat)
    a = [
        [Decimal(x) for x in row] + [Decimal(int(i == j)) for j in range(n)]
        for i, row in enumerate(mat)
    ]
    for j in range(n):
        t = max(range(j, n), key=lambda i: abs(a[i][j]))
        assert a[t][j] != 0
        if t != j:
            a[j], a[t] = a[t], a[j]
        diag = a[j][j]
        a[j] = [v / diag for v in a[j]]
        for i in range(n):
            if i != j and a[i][j] != 0:
                sc = a[i][j]
                a[i] = [x - sc * y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def nullvec_D(mat):
    """Return a nonzero vector c in the left nullspace of an (u x (u-1)) matrix."""
    u = len(mat)
    # Transpose to ((u-1) x u) and solve via RREF.
    m = len(mat[0])
    assert m == u - 1
    a = [[Decimal(mat[r][c]) for r in range(u)] for c in range(m)]
    pivots = []
    row = 0
    for col in range(u):
        if row >= m:
            break
        t = max(range(row, m), key=lambda i: abs(a[i][col]))
        if abs(a[t][col]) < Decimal('1e-85'):
            continue
        if t != row:
            a[row], a[t] = a[t], a[row]
        diag = a[row][col]
        a[row] = [v / diag for v in a[row]]
        for i in range(m):
            if i != row and a[i][col] != 0:
                sc = a[i][col]
                a[i] = [x - sc * y for x, y in zip(a[i], a[row])]
        pivots.append((row, col))
        row += 1
    piv_cols = {c for _, c in pivots}
    free_col = next(c for c in range(u) if c not in piv_cols)
    vec = [Decimal(0)] * u
    vec[free_col] = Decimal(1)
    for r, c in pivots:
        vec[c] = -a[r][free_col]
    mx = max(abs(x) for x in vec)
    return [x / mx for x in vec]


def hermite_poly_z(a, b, j):
    """Exact Fraction coeffs [c0,...,cj] of H_j(a + 2bz, b) in z."""
    if j == 0:
        return [F(1)]
    hp = [F(1)]
    hc = [F(a), F(2 * b)]
    for n in range(1, j):
        nxt = [F(0)] * (len(hc) + 1)
        for i, c in enumerate(hc):
            nxt[i] += F(a) * c
            nxt[i + 1] += F(2 * b) * c
        for i, c in enumerate(hp):
            nxt[i] += F(2 * b * n) * c
        hp, hc = hc, nxt
    return hc


def eval_poly(coeffs, x):
    acc = coeffs[-1] * 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def lagrange_coeffs_F(xs, ys):
    n = len(xs)
    res = [F(0)] * n
    for i in range(n):
        basis = [F(1)]
        denom = F(1)
        for j in range(n):
            if i == j:
                continue
            denom *= xs[i] - xs[j]
            nb = [F(0)] * (len(basis) + 1)
            for k, c in enumerate(basis):
                nb[k] -= c * xs[j]
                nb[k + 1] += c
            basis = nb
        for k, c in enumerate(basis):
            res[k] += ys[i] * c / denom
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def dec_pow(x, p):
    return Decimal(1) if p == 0 else x ** p


def phi_pd(alpha, beta, p, d):
    """Exact truncated Hermite coeff Phi_{p, d}(alpha, beta) in eq (5.3)/(5.6)."""
    lo = max(0, p - d + 1)
    hi = p // 2
    is_dec = isinstance(alpha, Decimal)
    acc = Decimal(0) if is_dec else F(0)
    for r in range(lo, hi + 1):
        denom = math.factorial(p - 2 * r) * math.factorial(r)
        p1 = dec_pow(alpha, p - 2 * r) if is_dec else (alpha ** (p - 2 * r))
        p2 = dec_pow(beta, r) if is_dec else (beta ** r)
        acc += p1 * p2 / denom
    return acc


# ---------------------------------------------------------------------------
# Test 1: Theorem 1 — Convex bias b(k) at unbounded spread
# ---------------------------------------------------------------------------

def test_1_convex_bias_unbounded():
    convex_funcs = [
        ("k^2", lambda k: k * k),
        ("3k^2-5k", lambda k: Decimal(3) * k * k - Decimal(5) * k),
        ("pwl_convex", lambda k: max(Decimal(-4) * k, Decimal(0), Decimal(2) * k - Decimal(3), Decimal(7) * k - Decimal(18))),
        ("huge_100k^2", lambda k: Decimal(100) * k * k),
    ]
    for name, bfn in convex_funcs:
        for trial in range(25):
            h = 3
            m = 2 * h * h + 8
            ks = sorted(Decimal(rng.randint(-40, 40)) / Decimal(10) for _ in range(m))
            ks = sorted(set(ks))
            if len(ks) < 2 * h * h + 2:
                continue
            kL = ks[h * h - 1]
            kR = ks[-h * h]
            tL = ks[:h * h]
            tR = ks[-h * h:]
            bulk = [k for k in ks if kL < k < kR]
            qs = sorted({Decimal(rng.randint(-80, 80)) / Decimal(10) for _ in range(25)})
            vals = [Decimal(rng.randint(-5, 5)) for _ in ks]
            counts = [Decimal(rng.randint(1, 9)) for _ in ks]

            classR = [q for q in qs if q * kR + bfn(kR) >= q * kL + bfn(kL)]
            classL = [q for q in qs if q * kL + bfn(kL) > q * kR + bfn(kR)]

            # Verify Lemma 1.1 on Class R
            if classR:
                qminR = min(classR)
                for q in classR:
                    gR = q * kR + bfn(kR)
                    for k in tR:
                        assert q * k + bfn(k) >= gR - Decimal('1e-80')
                    for k in bulk:
                        g_qmin_diff = (qminR * k + bfn(k)) - (qminR * kR + bfn(kR))
                        assert g_qmin_diff <= Decimal('1e-80')
                        lhs = (q * k + bfn(k)) - gR
                        rhs = g_qmin_diff - (q - qminR) * (kR - k)
                        assert abs(lhs - rhs) < Decimal('1e-80')
                        assert lhs <= Decimal('1e-80')
                    stats['thm1_lemma1_1_checks'] += 1

                # Verify exact tails + dyadic bulk Taylor approximation (skip huge_100k^2 overflow)
                if name != "huge_100k^2":
                    zeta = Decimal('1e-10')
                    Lcut = (-zeta.ln())
                    deg = 65
                    cut = Decimal(1)
                    for q in classR[:6]:
                        gR = q * kR + bfn(kR)
                        exact_num = sum(
                            c * (v - cut) * ((q * k + bfn(k)) - gR).exp()
                            for k, v, c in zip(ks, vals, counts)
                        )
                        # Exact tails T_L U T_R
                        approx = sum(
                            c * (v - cut) * ((q * k + bfn(k)) - gR).exp()
                            for k, v, c in zip(ks, vals, counts)
                            if k <= kL or k >= kR
                        )
                        dq = q - qminR
                        if dq == 0:
                            Q0 = Decimal(0)
                        else:
                            # Dyadic bracket [Q0, 2*Q0)
                            e2 = math.floor(math.log2(float(dq)))
                            Q0 = Decimal(2) ** Decimal(e2)
                            assert Q0 <= dq < 2 * Q0
                        active_bulk = [
                            (k, v, c) for k, v, c in zip(ks, vals, counts)
                            if kL < k < kR and (Q0 == 0 or Q0 * (kR - k) <= Lcut)
                        ]
                        # Shared bulk moments weighted by w_j^bulk <= 1
                        w_bulk = [
                            ((qminR * k + bfn(k)) - (qminR * kR + bfn(kR))).exp()
                            for k, _, _ in active_bulk
                        ]
                        assert all(w <= Decimal(1) + Decimal('1e-80') for w in w_bulk)
                        for t in range(deg):
                            mom = sum(
                                c * (v - cut) * wb * dec_pow(kR - k, t)
                                for (k, v, c), wb in zip(active_bulk, w_bulk)
                            )
                            approx += dec_pow(-dq, t) * mom / Decimal(math.factorial(t))
                        max_coeff_sum = sum(c * abs(v - cut) for v, c in zip(vals, counts))
                        assert abs(approx - exact_num) <= max_coeff_sum * zeta * Decimal(2)
                        stats['thm1_bulk_taylor_checks'] += 1

            # Mirror check on Class L
            if classL:
                qmaxL = max(classL)
                for q in classL:
                    gL = q * kL + bfn(kL)
                    for k in tL:
                        assert q * k + bfn(k) >= gL - Decimal('1e-80')
                    for k in bulk:
                        g_qmax_diff = (qmaxL * k + bfn(k)) - (qmaxL * kL + bfn(kL))
                        assert g_qmax_diff <= Decimal('1e-80')
                        lhs = (q * k + bfn(k)) - gL
                        rhs = g_qmax_diff - (qmaxL - q) * (k - kL)
                        assert abs(lhs - rhs) < Decimal('1e-80')
                    stats['thm1_lemma1_1_checks'] += 1


# ---------------------------------------------------------------------------
# Test 2: Theorem 2(a),(b) — End-to-end exact softmax equality-routing solvers
# ---------------------------------------------------------------------------

def scalar_depth_labels(n, x_bits, N):
    K = 4 * N * N
    A = [(K * (1 if (x_bits >> i) & 1 else 7) + i) % (N ** 4) for i in range(n)]
    B = [(3 * K + n * i + n - 1 - i) % (N ** 4) for i in range(n)]
    T = [(-4 * K - n * i - n + 1) % (N ** 4) for i in range(n)]
    filler = (16 * K) % (N ** 4)
    return A, B, T, filler


def test_2_equality_routing_solvers():
    # --- Part A: 1-layer r=1 Match3 solver on scalar_depth.md instances ---
    n = 6
    N = 600
    M = N ** 4
    alpha_quad = Decimal(math.sqrt(5.0 * math.log(N)))
    alpha_p2 = Decimal((4.0 * math.log(N)) ** (1.0 / 3.0))

    min_margin_qk_k2 = Decimal(1)
    min_margin_qk1_q2k2 = Decimal(1)

    for x_bits in range(1 << n):
        A, B, T, filler = scalar_depth_labels(n, x_bits, N)
        syms = A + B + T + [filler]
        assert len(set(syms)) == 3 * n + 1
        # Verify both reuse and distinct Match3 truth on a sample of x_bits
        if x_bits < 12:
            for i, ti in enumerate(T):
                hits_reuse = [(u, v) for u in range(len(syms)) for v in range(len(syms)) if (ti + syms[u] + syms[v]) % M == 0]
                hits_distinct = [(u, v) for u, v in hits_reuse if u != v and u != 2 * n + i and v != 2 * n + i]
                expected = [(i, n + i), (n + i, i)] if ((x_bits >> i) & 1) else []
                assert sorted(hits_reuse) == sorted(expected)
                assert sorted(hits_distinct) == sorted(expected)

        b_lim = (N - 1) // (3 * n)
        counts = [rng.randint(1, b_lim) for _ in range(3 * n)]
        counts.append(N - sum(counts))
        assert sum(counts) == N and min(counts) >= 1

        # Solver 2(a): s(q, k) = qk - k^2
        keys_a = [alpha_quad * Decimal(j) for j in range(n)] + [-alpha_quad] * (2 * n + 1)
        vals_a = [Decimal((x_bits >> j) & 1) for j in range(n)] + [Decimal(0)] * (2 * n + 1)
        for i in range(n):
            q = Decimal(2) * alpha_quad * Decimal(i)
            scores = [q * k - k * k for k in keys_a]
            mx = max(scores)
            ws = [Decimal(c) * (s - mx).exp() for c, s in zip(counts, scores)]
            mean = sum(w * v for w, v in zip(ws, vals_a)) / sum(ws)
            truth = (x_bits >> i) & 1
            pred = 1 if mean >= Decimal('0.5') else 0
            assert pred == truth
            margin = abs(mean - Decimal('0.5'))
            assert margin >= Decimal('0.5') - Decimal(1) / Decimal(N ** 4)
            min_margin_qk_k2 = min(min_margin_qk_k2, margin)
            stats['thm2a_1layer_targets'] += 1

        # Solver 2(b): s(q, k) = q k_1 + q^2 k_2
        keys_b = [(-alpha_p2 * alpha_p2 * Decimal((j + 1) ** 2), alpha_p2 * Decimal(j + 1)) for j in range(n)] + [(Decimal(0), Decimal(0))] * (2 * n + 1)
        for i in range(n):
            q = Decimal(2) * alpha_p2 * Decimal(i + 1)
            scores = [q * k1 + q * q * k2 for k1, k2 in keys_b]
            mx = max(scores)
            ws = [Decimal(c) * (s - mx).exp() for c, s in zip(counts, scores)]
            mean = sum(w * v for w, v in zip(ws, vals_a)) / sum(ws)
            truth = (x_bits >> i) & 1
            pred = 1 if mean >= Decimal('0.5') else 0
            assert pred == truth
            margin = abs(mean - Decimal('0.5'))
            assert margin >= Decimal('0.5') - Decimal(1) / Decimal(N ** 3)
            min_margin_qk1_q2k2 = min(min_margin_qk1_q2k2, margin)
            stats['thm2b_1layer_targets'] += 1

    # --- Part B: 2-layer r=1 solver on direct-product.md instances ---
    t_blk, r_blk = 3, 3
    P = t_blk * r_blk
    N2 = 600
    a2 = Decimal(math.sqrt(5.0 * math.log(N2)))
    a2_p2 = Decimal((4.0 * math.log(N2)) ** (1.0 / 3.0))
    for trial in range(40):
        X = [rng.randint(0, 1) for _ in range(P)]
        Y = [rng.randint(0, 1) for _ in range(P)]
        # Symbols: P A_z, P B_z, t_blk targets q_i, 1 filler
        S = 2 * P + t_blk
        b_lim = (N2 - 1) // S
        counts = [rng.randint(1, b_lim) for _ in range(S)]
        counts.append(N2 - sum(counts))
        # Layer 1 (qk - k^2): B_z queries A_z
        k1 = [a2 * Decimal(z) for z in range(P)] + [-a2] * (P + t_blk + 1)
        v1 = [Decimal(X[z]) for z in range(P)] + [Decimal(0)] * (P + t_blk + 1)
        Z = []
        for z in range(P):
            q = Decimal(2) * a2 * Decimal(z)
            sc = [q * k - k * k for k in k1]
            mx = max(sc)
            ws = [Decimal(c) * (s - mx).exp() for c, s in zip(counts, sc)]
            xhat = 1 if sum(w * v for w, v in zip(ws, v1)) / sum(ws) >= Decimal('0.5') else 0
            assert xhat == X[z]
            Z.append(xhat & Y[z])
        # Layer 2 (qk - k^2): odd/even index trick for constant margin 1/2 - N^-4
        k2 = (
            [-a2] * P
            + [a2 * Decimal(2 * (z // r_blk) + 1) if Z[z] else -a2 for z in range(P)]
            + [a2 * Decimal(2 * i) for i in range(t_blk)]
            + [-a2]
        )
        v2 = [Decimal(0)] * P + [Decimal(Z[z]) for z in range(P)] + [Decimal(0)] * (t_blk + 1)
        for i in range(t_blk):
            q = Decimal(2) * a2 * Decimal(2 * i + 1)
            sc = [q * k - k * k for k in k2]
            mx = max(sc)
            ws = [Decimal(c) * (s - mx).exp() for c, s in zip(counts, sc)]
            mean = sum(w * v for w, v in zip(ws, v2)) / sum(ws)
            truth = int(any(X[z] & Y[z] for z in range(i * r_blk, (i + 1) * r_blk)))
            assert (1 if mean >= Decimal('0.5') else 0) == truth
            assert abs(mean - Decimal('0.5')) >= Decimal('0.499')
            stats['thm2a_2layer_dp_blocks'] += 1

        # Same 2-layer direct-product verification for s(q, k) = q k_1 + q^2 k_2
        k2b = (
            [(Decimal(0), Decimal(0))] * P
            + [(-a2_p2 ** 2 * Decimal((2 * (z // r_blk) + 2) ** 2), a2_p2 * Decimal(2 * (z // r_blk) + 2)) if Z[z] else (Decimal(0), Decimal(0)) for z in range(P)]
            + [(-a2_p2 ** 2 * Decimal((2 * i + 1) ** 2), a2_p2 * Decimal(2 * i + 1)) for i in range(t_blk)]
            + [(Decimal(0), Decimal(0))]
        )
        for i in range(t_blk):
            q = Decimal(2) * a2_p2 * Decimal(2 * i + 2)
            sc = [q * c1 + q * q * c2 for c1, c2 in k2b]
            mx = max(sc)
            ws = [Decimal(c) * (s - mx).exp() for c, s in zip(counts, sc)]
            mean = sum(w * v for w, v in zip(ws, v2)) / sum(ws)
            truth = int(any(X[z] & Y[z] for z in range(i * r_blk, (i + 1) * r_blk)))
            assert (1 if mean >= Decimal('0.5') else 0) == truth
            assert abs(mean - Decimal('0.5')) >= Decimal('0.499')
            stats['thm2b_2layer_dp_blocks'] += 1

    assert min_margin_qk_k2 > Decimal('0.4999')
    assert min_margin_qk1_q2k2 > Decimal('0.4999')


# ---------------------------------------------------------------------------
# Test 3: Theorem 2(c) — Total positivity vs equality routing separation
# ---------------------------------------------------------------------------

def test_3_total_positivity_separation():
    # 1. Strict TP of exp(qk + q^2 k^2) on q>0, k>0 up to 5x5
    for u in range(2, 6):
        for _ in range(15):
            qs = sorted(Decimal(rng.randint(1, 30)) / Decimal(20) for _ in range(u))
            ks = sorted(Decimal(rng.randint(1, 30)) / Decimal(20) for _ in range(u))
            if len(set(qs)) < u or len(set(ks)) < u:
                continue
            M = [[(q * k + (q * k) ** 2).exp() for k in ks] for q in qs]
            assert det_D(M) > 0
            stats['thm2c_pos_quadrant_tp'] += 1

    # 2. Failure at 2x2 on q>0, k<0
    qs = [Decimal(1), Decimal(2)]
    ks = [Decimal(-2), Decimal(-1)]
    M2 = [[(q * k + (q * k) ** 2).exp() for k in ks] for q in qs]
    assert det_D(M2) < 0
    stats['thm2c_neg_2x2_witness'] += 1

    # 3. Failure at 3x3 on two-block cross-sum even for q>0, p>0, k>0
    q1, q2 = Decimal('0.008'), Decimal('0.009')
    p1, p2 = Decimal('7.009'), Decimal('7.71')
    pairs = [(q1 + p1, q1 ** 2 + p1 ** 2), (q2 + p1, q2 ** 2 + p1 ** 2),
             (q1 + p2, q1 ** 2 + p2 ** 2), (q2 + p2, q2 ** 2 + p2 ** 2)]
    assert all(pairs[i][0] < pairs[i + 1][0] and pairs[i][1] < pairs[i + 1][1] for i in range(3))
    ks3 = [Decimal('0.05'), Decimal('0.06'), Decimal('0.2')]
    M3 = [[(pairs[r][0] * k + pairs[r][1] * k * k).exp() for k in ks3] for r in (0, 2, 3)]
    d3 = det_D(M3)
    assert d3 < Decimal('-1e-4')
    stats['thm2c_cross_sum_neg_3x3'] += 1

    # 4. Exact singularity (det = 0 to 1e-65) of exp(a_i k_j + b_i k_j^2) with 0<a1<a2<a3, 0<b1<b2<b3, 0<k1<k2<k3
    a1, a2 = Decimal('0.003'), Decimal('0.008')
    bs = [Decimal('0.09'), Decimal('9.09'), Decimal('18.09')]
    ks_s = [Decimal('0.004'), Decimal('0.014'), Decimal('0.094')]

    def f_det(a3):
        as_ = [a1, a2, a3]
        return det_D([[(as_[i] * ks_s[j] + bs[i] * ks_s[j] ** 2).exp() for j in range(3)] for i in range(3)])

    lo, hi = Decimal('0.009'), Decimal('4.008')
    flo, fhi = f_det(lo), f_det(hi)
    assert flo > 0 and fhi < 0
    for _ in range(250):
        mid = (lo + hi) / Decimal(2)
        if f_det(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert a1 < a2 < lo and abs(f_det(lo)) < Decimal('1e-65')
    stats['thm2c_exact_singularity'] += 1


# ---------------------------------------------------------------------------
# Test 4: Theorem 3 — Arbitrary b(k) (including -k^2) across moderate spread
# ---------------------------------------------------------------------------

def test_4_arbitrary_bias_moderate_spread():
    biases = [
        ("concave_-k^2", lambda k: -k * k),
        ("oscillating", lambda k: Decimal(math.sin(float(k) * 3.0)) * Decimal(2) - k * k / Decimal(2)),
    ]
    for _, bfn in biases:
        for _ in range(40):
            m = 14
            # Moderate spread regime: keep keys & queries so spread <= B = 3.0
            ks = sorted({Decimal(rng.randint(-12, 12)) / Decimal(10) for _ in range(m)})
            qs = sorted({Decimal(rng.randint(-12, 12)) / Decimal(10) for _ in range(10)})
            B = max(
                max(q * k + bfn(k) for k in ks) - min(q * k + bfn(k) for k in ks)
                for q in qs
            )
            k0, q0 = ks[0], qs[0]
            btilde = [q0 * k + bfn(k) - (q0 * k0 + bfn(k0)) for k in ks]
            assert all(abs(bt) <= B + Decimal('1e-80') for bt in btilde)
            ws = [bt.exp() for bt in btilde]
            assert all((-B).exp() - Decimal('1e-80') <= w <= B.exp() + Decimal('1e-80') for w in ws)
            vals = [Decimal(rng.randint(-4, 4)) for _ in ks]
            counts = [Decimal(rng.randint(1, 8)) for _ in ks]
            cut = Decimal(1)
            deg = 45
            rem_bound = (Decimal(3) * B).exp() * ((Decimal(2) * B) ** deg) / Decimal(math.factorial(deg))
            # Shared moments
            M_t = [sum(c * w * dec_pow(k - k0, t) for k, c, w in zip(ks, counts, ws)) for t in range(deg)]
            V_t = [sum(c * v * w * dec_pow(k - k0, t) for k, v, c, w in zip(ks, vals, counts, ws)) for t in range(deg)]
            for q in qs:
                tq = q - q0
                assert all(abs(tq * (k - k0)) <= Decimal(2) * B + Decimal('1e-80') for k in ks)
                exact = sum(
                    c * (v - cut) * (q * k + bfn(k) - (q * k0 + bfn(k0))).exp()
                    for k, v, c in zip(ks, vals, counts)
                )
                approx = sum(
                    dec_pow(tq, t) * (V_t[t] - cut * M_t[t]) / Decimal(math.factorial(t))
                    for t in range(deg)
                )
                coeff_l1 = sum(c * abs(v - cut) for v, c in zip(vals, counts))
                assert abs(approx - exact) <= coeff_l1 * rem_bound * Decimal('1.01')
                stats['thm3_shift_taylor_checks'] += 1


# ---------------------------------------------------------------------------
# Test 5: Lemma 4.1 — Exact Leading Term of Quadratic-Exponential Wronskian
# ---------------------------------------------------------------------------

def test_5_wronskian_leading_term():
    group_specs = [
        # (distinct b's, multiplicities per b)
        ([F(1), F(2), F(3)], [1, 1, 1]),
        ([F(-2), F(0), F(3), F(5)], [1, 1, 1, 1]),
        ([F(1), F(2)], [2, 1]),
        ([F(1), F(2)], [3, 2]),
        ([F(-1), F(0), F(2)], [2, 2, 1]),
        ([F(0), F(1), F(3)], [1, 3, 2]),
        ([F(2)], [4]),
    ]
    for bs, mults in group_specs:
        pairs = []
        groups = {}
        for b, mult in zip(bs, mults):
            as_g = [F(rng.randint(-6, 6)) for _ in range(mult)]
            while len(set(as_g)) < mult:
                as_g = [F(rng.randint(-8, 8)) for _ in range(mult)]
            groups[b] = as_g
            for a in as_g:
                pairs.append((a, b))
        u = len(pairs)
        maxdeg = u * (u - 1) // 2
        xs = [F(i) for i in range(maxdeg + 2)]
        Hmat = [[hermite_poly_z(a, b, j) for j in range(u)] for a, b in pairs]
        ys = [det_F([[eval_poly(Hmat[r][j], z) for j in range(u)] for r in range(u)]) for z in xs]
        P = lagrange_coeffs_F(xs, ys)
        pred_deg = sum(mults[i] * mults[j] for i in range(len(bs)) for j in range(i + 1, len(bs)))
        pred_lc = F(1)
        for i in range(len(bs)):
            for j in range(i + 1, len(bs)):
                pred_lc *= (F(2) * (bs[j] - bs[i])) ** (mults[i] * mults[j])
        for b in bs:
            ag = groups[b]
            for i in range(len(ag)):
                for j in range(i + 1, len(ag)):
                    pred_lc *= ag[j] - ag[i]
        assert len(P) - 1 == pred_deg
        assert abs(P[-1]) == abs(pred_lc)
        stats['lem4_1_wronskian_exact'] += 1


# ---------------------------------------------------------------------------
# Test 6: Lemmas 4.2, 4.3, 4.4 — Shorter-Half, Chebyshev & Non-Cancellation
# ---------------------------------------------------------------------------

def test_6_shorter_half_chebyshev_noncancellation():
    # Lemma 4.2: Chebyshev monic lower bound on [0, 1]
    for D in range(1, 9):
        for _ in range(15):
            # Random polynomial with leading coeff lc
            lc = Decimal(rng.choice([-3, -1, 1, 2, 5])) / Decimal(2)
            coeffs = [Decimal(rng.randint(-5, 5)) for _ in range(D)] + [lc]
            # Evaluate on Chebyshev extrema u_j = (1 - cos(j*pi/D))/2
            pts = [Decimal((1.0 - math.cos(j * math.pi / D)) / 2.0) for j in range(D + 1)]
            mx = max(abs(eval_poly(coeffs, p)) for p in pts)
            assert mx >= Decimal(2) * (Decimal(4) ** (-D)) * abs(lc) - Decimal('1e-12')
            stats['lem4_2_chebyshev'] += 1

    # Lemma 4.3: Shorter-Half Bound across skewed / clustered / outlier keys
    for trial in range(120):
        M = rng.choice([6, 10, 16])
        if trial % 3 == 0:
            # Extreme right outlier
            ks = sorted([Decimal(i) / Decimal(100) for i in range(M - 1)] + [Decimal(50)])
        elif trial % 3 == 1:
            # Extreme left outlier
            ks = sorted([Decimal(-50)] + [Decimal(i) / Decimal(100) for i in range(M - 1)])
        else:
            ks = sorted({Decimal(rng.randint(-200, 200)) / Decimal(20) for _ in range(M)})
            if len(ks) < 4:
                continue
        M = len(ks)
        a = Decimal(rng.randint(-30, 30)) / Decimal(10)
        b = Decimal(rng.randint(-30, 30)) / Decimal(10)
        vals = [a * k + b * k * k for k in ks]
        Bp = max(vals) - min(vals)
        m = (M + 1) // 2
        L1 = ks[m - 1] - ks[0]
        L2 = ks[-1] - ks[m - 1]
        if L2 < L1:
            ks = [-k for k in reversed(ks)]
            a = -a
            L1 = ks[m - 1] - ks[0]
            L2 = ks[-1] - ks[m - 1]
        assert L1 <= L2
        alpha = (a + Decimal(2) * b * ks[0]) * L1
        beta = b * L1 * L1
        assert abs(beta) <= Decimal('1.5') * Bp + Decimal('1e-80')
        assert abs(alpha) <= Decimal('2.5') * Bp + Decimal('1e-80')
        # Check rescaled identity
        for j in range(m):
            t = (ks[j] - ks[0]) / L1
            lhs = (a * ks[j] + b * ks[j] ** 2) - (a * ks[0] + b * ks[0] ** 2)
            rhs = alpha * t + beta * t * t
            assert abs(lhs - rhs) < Decimal('1e-80')
        stats['lem4_3_shorter_half'] += 1

    # Lemma 4.4: Direct stress test of Wronskian lower bound & non-cancellation
    for u in [2, 3]:
        for trial in range(15):
            # Well-separated quadratic coeffs b_r, moderate spread on [0, 1]
            bs = [Decimal(r + 1) / Decimal(4) + Decimal(rng.randint(0, 5)) / Decimal(100) for r in range(u)]
            as_ = [Decimal(rng.randint(-8, 8)) / Decimal(10) for _ in range(u)]
            m = 12 if u == 2 else 18
            ts = [Decimal(j) / Decimal(m - 1) for j in range(m)]
            Bp = max(
                max(a * t + b * t * t for t in ts) - min(a * t + b * t * t for t in ts)
                for a, b in zip(as_, bs)
            )
            Bp = max(Bp, Decimal(1))
            delta_b = min(abs(bs[i] - bs[j]) for i in range(u) for j in range(i + 1, u))

            # Find z_* in [0, 1] maximizing |P(z)| on Chebyshev nodes
            D_W = u * (u - 1) // 2
            cand_z = [Decimal(0)] if D_W == 0 else [Decimal((1.0 - math.cos(j * math.pi / D_W)) / 2.0) for j in range(D_W + 1)]
            Hmat = [[hermite_poly_z(F(str(a)), F(str(b)), q) for q in range(u)] for a, b in zip(as_, bs)]

            def eval_W(z):
                return [
                    [
                        Decimal(eval_poly(Hmat[r][q], F(str(z))).numerator) / Decimal(eval_poly(Hmat[r][q], F(str(z))).denominator)
                        * (as_[r] * z + bs[r] * z * z).exp()
                        for q in range(u)
                    ]
                    for r in range(u)
                ]

            def eval_P(z):
                return det_D([
                    [
                        Decimal(eval_poly(Hmat[r][q], F(str(z))).numerator) / Decimal(eval_poly(Hmat[r][q], F(str(z))).denominator)
                        for q in range(u)
                    ]
                    for r in range(u)
                ])

            z_star = max(cand_z, key=lambda z: abs(eval_P(z)))
            lc_prod = Decimal(2 ** D_W)
            for i in range(u):
                for j in range(i + 1, u):
                    lc_prod *= abs(bs[j] - bs[i])
            assert abs(eval_P(z_star)) >= Decimal(2) * (Decimal(4) ** (-D_W)) * lc_prod - Decimal('1e-12')

            Wz = eval_W(z_star)
            W_inv = inv_D(Wz)
            max_inv = max(abs(x) for row in W_inv for x in row)
            # Adversarial vector c killing the first u-1 nodes t_0,...,t_{u-2}
            sub_E = [[(as_[r] * ts[j] + bs[r] * ts[j] ** 2).exp() for j in range(u - 1)] for r in range(u)]
            c_adv = nullvec_D(sub_E)
            # Verify Wronskian derivative lower bound (4.6)
            derivs = [sum(c_adv[r] * Wz[r][q] for r in range(u)) for q in range(u)]
            assert max(abs(d) for d in derivs) * Decimal(u) * max_inv >= Decimal(1) - Decimal('1e-40')
            # Verify non-cancellation on the m nodes (first u-1 killed; extra zeros
            # beyond u-1 can occur for quadratics, e.g. t = (a1-a2)/(b2-b1), yet max is large!)
            vals_m = [abs(sum(c_adv[r] * (as_[r] * t + bs[r] * t * t).exp() for r in range(u))) for t in ts]
            assert all(v < Decimal('1e-70') for v in vals_m[:u - 1])
            assert max(vals_m) > Decimal('1e-12')
            if sum(v < Decimal('1e-70') for v in vals_m) >= u:
                stats['lem4_4_extra_quadratic_zero_witnessed'] += 1
            # Verify theoretical Lagrange remainder bound at z = z_star + 1 (complex/real z=z_*+1/2)
            z_test = z_star + Decimal('0.5')
            g_true = sum(c_adv[r] * (as_[r] * z_test + bs[r] * z_test ** 2).exp() for r in range(u))
            g_nodes = [sum(c_adv[r] * (as_[r] * t + bs[r] * t * t).exp() for r in range(u)) for t in ts]
            Q_val = Decimal(0)
            for j in range(m):
                num = Decimal(1)
                den = Decimal(1)
                for l in range(m):
                    if l != j:
                        num *= z_test - ts[l]
                        den *= ts[j] - ts[l]
                Q_val += g_nodes[j] * num / den
            cauchy_bound = Decimal(2 * u) * (Decimal(189) * Bp).exp() * (Decimal(3) / Decimal(8)) ** m
            assert abs(g_true - Q_val) <= cauchy_bound
            stats['lem4_4_wronskian_cauchy'] += 1


# ---------------------------------------------------------------------------
# Test 7: Theorem 4 — Clustering dichotomy & univariate-moment Taylor (5.3)
# ---------------------------------------------------------------------------

def pick_two_blocks_1d(items, h, gap):
    """items: list of (coord, cut, payload), sorted by coord with gaps >= gap.
    Returns ('single', cut, block) or ('pair', b1, b2) with cross-sums separated >= gap/2.
    """
    cnt = Counter(it[1] for it in items)
    if max(cnt.values()) >= h:
        cut = max(cnt, key=cnt.get)
        blk = [it for it in items if it[1] == cut][:h]
        return ('single', cut, blk)
    lo = min(range(len(items) - h + 1), key=lambda i: items[i + h - 1][0] - items[i][0])
    b1 = items[lo:lo + h]
    w = b1[-1][0] - b1[0][0]
    used_cuts = {it[1] for it in b1}
    b2 = []
    for it in items:
        if it[1] in used_cuts:
            continue
        if b2 and it[0] - b2[-1][0] <= w + gap / F(2):
            continue
        b2.append(it)
        if len(b2) == h:
            break
    assert len(b2) == h
    # Verify h^2 cross sums are pairwise separated by >= gap/2
    sums = sorted(x[0] + y[0] for x in b1 for y in b2)
    assert len(sums) == h * h
    assert all(sums[i + 1] - sums[i] >= gap / F(2) for i in range(len(sums) - 1))
    assert used_cuts.isdisjoint(it[1] for it in b2)
    return ('pair', b1, b2)


def cluster_2d_queries(rows, h, gap_a, delta_tiny):
    """rows: list of (q1, q2, cut) with l_inf separation >= gap_a, len > 37*h^4."""
    by_q2 = sorted(rows, key=lambda r: r[1])
    # Check Case 1: some delta_tiny interval has >= 4*h^2 + 1 rows
    j = 0
    for i in range(len(by_q2)):
        while j < len(by_q2) and by_q2[j][1] - by_q2[i][1] <= delta_tiny:
            j += 1
        if j - i >= 4 * h * h + 1:
            cluster = sorted(by_q2[i:i + 4 * h * h + 1], key=lambda r: r[0])
            assert all(cluster[k + 1][0] - cluster[k][0] >= gap_a for k in range(len(cluster) - 1))
            res = pick_two_blocks_1d([(r[0], r[2], r) for r in cluster], h, gap_a)
            return ('case1', by_q2[i][1], res)
    # Case 2: greedily extract 4*h^2 + 1 rows separated by >= delta_tiny in q2
    sep = []
    for r in by_q2:
        if not sep or r[1] - sep[-1][1] >= delta_tiny:
            sep.append(r)
            if len(sep) == 4 * h * h + 1:
                break
    assert len(sep) == 4 * h * h + 1
    res = pick_two_blocks_1d([(r[1], r[2], r) for r in sep], h, delta_tiny)
    return ('case2', None, res)


def test_7_clustering_and_univariate_moments():
    gap_a = F(1, 10)
    delta_tiny = F(1, 1000)
    for h in [2, 3]:
        n_rows = 37 * (h ** 4) + 1
        for mode in ['clustered', 'separated', 'mixed']:
            rows = []
            if mode == 'clustered':
                for idx in range(n_rows):
                    q1 = F(idx) * gap_a
                    q2 = F(1) + F(idx % 5) * delta_tiny / F(10)
                    cut = idx % (h + 2)
                    rows.append((q1, q2, cut))
            elif mode == 'separated':
                for idx in range(n_rows):
                    q1 = F(rng.randint(-20, 20), 10)
                    q2 = F(idx) * delta_tiny * F(2)
                    cut = idx // (h - 1) if h > 1 else idx
                    rows.append((q1, q2, cut))
            else:
                for idx in range(n_rows):
                    blk = idx // (2 * h * h)
                    q1 = F(idx) * gap_a
                    q2 = F(blk) * delta_tiny * F(3) + F(idx % (2 * h * h)) * delta_tiny / F(100 * h * h)
                    cut = idx % (3 * h)
                    rows.append((q1, q2, cut))
            tag, _, _ = cluster_2d_queries(rows, h, gap_a, delta_tiny)
            if mode == 'clustered':
                assert tag == 'case1'
            elif mode == 'separated':
                assert tag == 'case2'
            stats['thm4_clustering_' + tag] += 1

    # Verify eq (5.3) univariate-moment expansion & Taylor error bound
    for _ in range(50):
        m = 12
        ks = [Decimal(rng.randint(-10, 10)) / Decimal(10) for _ in range(m)]
        k0 = ks[0]
        tk = [k - k0 for k in ks]
        vals = [Decimal(rng.randint(-3, 3)) for _ in range(m)]
        counts = [Decimal(rng.randint(1, 7)) for _ in range(m)]
        qs = [(Decimal(rng.randint(-15, 15)) / Decimal(10), Decimal(rng.randint(-15, 15)) / Decimal(10)) for _ in range(8)]
        B = max(
            max(q1 * k + q2 * k * k for k in ks) - min(q1 * k + q2 * k * k for k in ks)
            for q1, q2 in qs
        )
        d = 35
        # Shared univariate sender moments M_p, V_p for p = 0..2d-2
        M_p = [sum(c * dec_pow(x, p) for c, x in zip(counts, tk)) for p in range(2 * d - 1)]
        V_p = [sum(c * v * dec_pow(x, p) for c, v, x in zip(counts, vals, tk)) for p in range(2 * d - 1)]
        err_bnd = B.exp() * dec_pow(B, d) / Decimal(math.factorial(d))
        cut = Decimal(1)
        for q1, q2 in qs:
            tq1 = q1 + Decimal(2) * q2 * k0
            # Direct Taylor sum vs univariate-moment linear form
            direct_T = sum(
                c * (v - cut) * sum(dec_pow(tq1 * x + q2 * x * x, t) / Decimal(math.factorial(t)) for t in range(d))
                for c, v, x in zip(counts, vals, tk)
            )
            moment_T = sum(
                phi_pd(tq1, q2, p, d) * (V_p[p] - cut * M_p[p])
                for p in range(2 * d - 1)
            )
            assert abs(direct_T - moment_T) < Decimal('1e-75')
            exact = sum(
                c * (v - cut) * (tq1 * x + q2 * x * x).exp()
                for c, v, x in zip(counts, vals, tk)
            )
            coeff_l1 = sum(c * abs(v - cut) for c, v in zip(counts, vals))
            assert abs(moment_T - exact) <= coeff_l1 * err_bnd * Decimal('1.01')
            stats['thm4_univariate_moments'] += 1


# ---------------------------------------------------------------------------
# Test 8: Theorem 5 — Dual Hermite moments (5.6) & Cauchy-Binet transfer (5.5)
# ---------------------------------------------------------------------------

def test_8_dual_hermite_and_cauchy_binet():
    # 1. Verify eq (5.6) truncated Hermite moment expansion & Taylor error bound
    for _ in range(50):
        m = 12
        keys2d = [(Decimal(rng.randint(-10, 10)) / Decimal(10), Decimal(rng.randint(-10, 10)) / Decimal(10)) for _ in range(m)]
        k0 = keys2d[0]
        tk = [(a - k0[0], b - k0[1]) for a, b in keys2d]
        vals = [Decimal(rng.randint(-3, 3)) for _ in range(m)]
        counts = [Decimal(rng.randint(1, 7)) for _ in range(m)]
        qs = [Decimal(rng.randint(-12, 12)) / Decimal(10) for _ in range(8)]
        B = max(
            max(q * a + q * q * b for a, b in tk) - min(q * a + q * q * b for a, b in tk)
            for q in qs
        )
        d = 35
        HM_p = [sum(c * phi_pd(a, b, p, d) for c, (a, b) in zip(counts, tk)) for p in range(2 * d - 1)]
        HV_p = [sum(c * v * phi_pd(a, b, p, d) for c, v, (a, b) in zip(counts, vals, tk)) for p in range(2 * d - 1)]
        err_bnd = B.exp() * dec_pow(B, d) / Decimal(math.factorial(d))
        cut = Decimal(-1)
        for q in qs:
            direct_T = sum(
                c * (v - cut) * sum(dec_pow(q * a + q * q * b, t) / Decimal(math.factorial(t)) for t in range(d))
                for c, v, (a, b) in zip(counts, vals, tk)
            )
            hermite_T = sum(
                dec_pow(q, p) * (HV_p[p] - cut * HM_p[p])
                for p in range(2 * d - 1)
            )
            assert abs(direct_T - hermite_T) < Decimal('1e-75')
            exact = sum(
                c * (v - cut) * (q * a + q * q * b).exp()
                for c, v, (a, b) in zip(counts, vals, tk)
            )
            coeff_l1 = sum(c * abs(v - cut) for c, v in zip(counts, vals))
            assert abs(hermite_T - exact) <= coeff_l1 * err_bnd * Decimal('1.01')
            stats['thm5_hermite_moments'] += 1

    # 2. Exact rational Cauchy-Binet identity sum_{|I|=h} det(A_I A_I^T) == sum_{|J|=h} det(A_J^T A_J)
    for M, K, h in [(5, 4, 2), (6, 4, 3), (5, 5, 3)]:
        for _ in range(15):
            A = [[F(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(K)] for _ in range(M)]
            lhs = F(0)
            for I in combinations(range(M), h):
                sub = [A[i] for i in I]
                G = [[sum(sub[r][c] * sub[s][c] for c in range(K)) for s in range(h)] for r in range(h)]
                lhs += det_F(G)
            rhs = F(0)
            for J in combinations(range(K), h):
                sub = [[A[i][j] for j in J] for i in range(M)]
                G = [[sum(sub[i][r] * sub[i][s] for i in range(M)) for s in range(h)] for r in range(h)]
                rhs += det_F(G)
            assert lhs == rhs
            stats['lem5_1_cauchy_binet_exact'] += 1

    # 3. Quantitative check of Lemma 5.1 on near-rank-(h-1) matrices
    for M, K, h in [(6, 4, 2), (7, 4, 3)]:
        for eps_exp in [4, 8]:
            eps = Decimal(10) ** (-eps_exp)
            U = [[Decimal(rng.randint(-3, 3)) / Decimal(2) for _ in range(h - 1)] for _ in range(M)]
            V = [[Decimal(rng.randint(-3, 3)) / Decimal(2) for _ in range(K)] for _ in range(h - 1)]
            A = [
                [
                    sum(U[i][r] * V[r][j] for r in range(h - 1)) + eps * Decimal(rng.randint(-5, 5)) / Decimal(5)
                    for j in range(K)
                ]
                for i in range(M)
            ]
            frob = sum(x * x for row in A for x in row).sqrt()
            # Compute worst-case eta over all h-subsets of rows by checking det(A_I A_I^T)
            # Upper bound eta via nullvec of rank-(h-1) part U_I
            eta_max = Decimal(0)
            for I in combinations(range(M), h):
                U_I = [U[i] for i in I]
                try:
                    lam = nullvec_D(U_I)
                except StopIteration:
                    continue
                row_err = max(abs(sum(lam[idx] * A[i][j] for idx, i in enumerate(I))) for j in range(K))
                eta_max = max(eta_max, row_err)
            rhs_bound = (
                Decimal(h).sqrt()
                * Decimal(M)
                * Decimal(K ** (1.0 / (2 * h)))
                * max(Decimal(1), frob)
                * (eta_max ** (Decimal(1) / Decimal(h)))
            )
            for J in combinations(range(K), h):
                # Find w in nullspace of V_J (h columns, rank <= h-1)
                V_J_T = [[V[r][j] for r in range(h - 1)] for j in J]
                try:
                    w = nullvec_D(V_J_T)
                except StopIteration:
                    continue
                col_err = max(abs(sum(A[i][j] * w[idx] for idx, j in enumerate(J))) for i in range(M))
                assert col_err <= rhs_bound
                stats['lem5_1_transfer_checks'] += 1


if __name__ == '__main__':
    test_1_convex_bias_unbounded()
    test_2_equality_routing_solvers()
    test_3_total_positivity_separation()
    test_4_arbitrary_bias_moderate_spread()
    test_5_wronskian_leading_term()
    test_6_shorter_half_chebyshev_noncancellation()
    test_7_clustering_and_univariate_moments()
    test_8_dual_hermite_and_cauchy_binet()
    for k in sorted(stats):
        print(f"{k}: {stats[k]}")
    print("ALL TESTS PASSED")
