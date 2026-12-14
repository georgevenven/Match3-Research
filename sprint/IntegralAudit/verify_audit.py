#!/usr/bin/env python3
"""
High-precision adversarial verification for the Match3 exponential-matrix
cofactor, integral-monotonicity, dual-potential, and spectral-radius audit.
Uses arbitrary-precision Decimal arithmetic (no external packages required).
"""

from decimal import Decimal, getcontext
import math
import random

getcontext().prec = 140


def dec(v):
    return Decimal(str(v))


def inv_dec(M):
    n = len(M)
    A = [row[:] + [Decimal(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(A[r][k]))
        A[k], A[piv] = A[piv], A[k]
        p = A[k][k]
        for c in range(2 * n):
            A[k][c] /= p
        for r in range(n):
            if r != k:
                f = A[r][k]
                for c in range(2 * n):
                    A[r][c] -= f * A[k][c]
    return [row[n:] for row in A]


def det_dec(M):
    n = len(M)
    if n == 0:
        return Decimal(1)
    A = [row[:] for row in M]
    sign = Decimal(1)
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(A[r][k]))
        if A[piv][k] == 0:
            return Decimal(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for r in range(k + 1, n):
            f = A[r][k] / A[k][k]
            for c in range(k + 1, n):
                A[r][c] -= f * A[k][c]
    res = sign
    for k in range(n):
        res *= A[k][k]
    return res


def midpoint_duals(xd, yd):
    t = len(xd)
    a = [Decimal(0)]
    for k in range(t - 1):
        a.append(a[-1] + (xd[k + 1] - xd[k]) * (yd[k] + yd[k + 1]) / Decimal(2))
    b = [xd[k] * yd[k] - a[k] for k in range(t)]
    return a, b


def sharp_cofactor_bound(t, i, M_bound, gap_lb):
    """
    Rigorous bound on exp(x_i y_j) |cof_{ij}(E)| / det(E) using delta = gap_lb / 4
    with |x_r| <= M_bound and consecutive gaps >= gap_lb (so N^a = M_bound, N^{-a} = gap_lb,
    and the general product is K = M_bound / gap_lb = N^{2a}).
    """
    m = t - 1
    if m == 0:
        return 1.0
    # More general form: delta = min(gap_lb / 4, 1 / (4 * M_bound))?
    # Wait: in the prompt |x_r|, |y_s| <= N^a and gaps >= N^{-a}, so M_bound = N^a, gap_lb = N^{-a},
    # hence gap_lb / 4 = 1 / (4 * N^a) = 1 / (4 * M_bound) AUTOMATICALLY!
    # Check both factors explicitly:
    delta = gap_lb / 4.0
    # Factor 1 + Factor 2 exponent: 2 * M_bound * (2m - 1) * delta
    exp12 = 2.0 * M_bound * (2 * m - 1) * delta
    # Factor 3 exponent: (ln 2) * (m * H_{m-1} - (m - 1)) since 2*delta/gap_lb = 1/2
    H = sum(1.0 / d for d in range(1, m))
    exp3 = math.log(2.0) * (m * H - (m - 1)) if m >= 2 else 0.0
    fact = math.factorial(i) * math.factorial(t - 1 - i)
    return math.exp(exp12 + exp3) / (fact * (gap_lb * delta) ** m)


def sharp_trace_bound(t, M_bound, gap_lb):
    m = t - 1
    if m == 0:
        return 1.0
    delta = gap_lb / 4.0
    exp12 = 2.0 * M_bound * (2 * m - 1) * delta
    H = sum(1.0 / d for d in range(1, m))
    exp3 = math.log(2.0) * (m * H - (m - 1)) if m >= 2 else 0.0
    return t * (2.0 ** m) * math.exp(exp12 + exp3) / (math.factorial(m) * (gap_lb * delta) ** m)


def test_schur_negative_z_counterexample():
    """Verify Schur polynomial s_{(2,0)}(z1, z2) is NOT nondecreasing for negative z."""
    def s20(z1, z2):
        return z1 * z1 + z1 * z2 + z2 * z2

    v1 = s20(-3.0, -1.0)
    v2 = s20(-2.0, -1.0)
    assert v2 < v1, "Expected s_{(2,0)} to decrease on negative coordinates"
    return (v1, v2)


def test_route1_and_route2_naive_failures():
    """
    Show explicitly why Claim 1 alone fails to close:
    (a) Route 1 (dual-potential scaling): e^{a_i+b_j - x_i y_j} = e^{M^2/2} blows up exponentially.
    (b) Route 2 (naive cycle bound plugging |E^{-1}_{ji}| <= B / E_{ij}): leaves e^{+M^2}.
    """
    M = 20.0  # N^a = 20
    # t = 2: x = (0, M), y = (0, M)
    # Midpoint dual potentials: a = (0, M^2/2), b = (0, M^2/2)
    # Gap a_1 + b_2 - x_1 y_2 = M^2 / 2 = 200 -> exp(200) ~ 7.2e86
    dual_slack = M * M / 2.0
    # Naive Route 2 cycle factor for i1=2, i2=1, j1=1, j2=2: exp((x2-x1)(y2-y1)) = exp(M^2) = exp(400)
    naive_cycle_exp = M * M
    # True |E^{-1}_{12}| * E_{21} = 1 / (exp(M^2) - 1) ~ exp(-400)
    # True |Et^{-1}_{12}| = exp(200) / (exp(400) - 1) ~ exp(-200)
    # True rho(|E^{-1}| E) = (exp(M^2/2) + 1) / (exp(M^2/2) - 1) ~ 1
    # Counterexample non-STP matrix M >= 0 with M_{ji} E_{ij} <= 1 for all i, j, yet rho(M E) ~ exp(M^2/2):
    # E = [[1, 1], [1, L]], M = [[1, 1], [1, 1/L]] -> M E = [[2, 1+L], [1+1/L, 2]], rho ~ sqrt(L) = exp(M^2/2).
    return dual_slack, naive_cycle_exp


def verify_instance(x, y, N_a, label):
    t = len(x)
    xd = [dec(v) for v in x]
    yd = [dec(v) for v in y]
    gap_lb = 1.0 / N_a
    # Verify preconditions
    for v in x + y:
        assert abs(v) <= N_a + 1e-12, f"{label}: magnitude violated: {v} > {N_a}"
    for k in range(t - 1):
        assert x[k + 1] - x[k] >= gap_lb - 1e-12, f"{label}: x gap violated"
        assert y[k + 1] - y[k] >= gap_lb - 1e-12, f"{label}: y gap violated"

    a, b = midpoint_duals(xd, yd)
    Et = [[(xd[i] * yd[j] - a[i] - b[j]).exp() for j in range(t)] for i in range(t)]
    Et_inv = inv_dec(Et)

    # Check checkerboard sign of Et_inv (hence P = |E^{-1}| = S E^{-1} S)
    for j in range(t):
        for i in range(t):
            expected_sign = 1 if (i + j) % 2 == 0 else -1
            assert (Et_inv[j][i] > 0) == (expected_sign > 0), f"{label}: sign violation at ({j},{i})"

    # Q = |E^{-1}| E is diagonally similar to |Et^{-1}| Et via D_b
    # Specifically (|Et^{-1}| Et)_{jk} = e^{b_j - b_k} Q_{jk}, so Q_{jj} and all 2x2 minors have same sign!
    Qt = [[sum(abs(Et_inv[j][i]) * Et[i][k] for i in range(t)) for k in range(t)] for j in range(t)]

    # 1. Verify all 2x2 minors of Q are strictly positive!
    for u in range(t):
        for r in range(u + 1, t):
            for v in range(t):
                for s in range(v + 1, t):
                    minor = Qt[u][v] * Qt[r][s] - Qt[u][s] * Qt[r][v]
                    assert minor > 0, f"{label}: 2x2 minor of Q not positive at ({u},{r})x({v},{s}): {minor}"

    # 2. Verify Claim 1 and sharp cofactor bound for every (i, j)
    max_ratio_to_bound = 0.0
    for i in range(t):
        bound_i = sharp_cofactor_bound(t, i, N_a, gap_lb)
        for j in range(t):
            R_ij = float(abs(Et_inv[j][i]) * Et[i][j])
            assert R_ij <= bound_i * (1 + 1e-12), f"{label}: cofactor bound failed at ({i},{j}): {R_ij} > {bound_i}"
            max_ratio_to_bound = max(max_ratio_to_bound, R_ij / bound_i)

    # 3. Verify tr(Q) <= sharp_trace_bound
    trQ = float(sum(Qt[j][j] for j in range(t)))
    tr_bound = sharp_trace_bound(t, N_a, gap_lb)
    assert trQ <= tr_bound * (1 + 1e-12), f"{label}: trace bound failed: {trQ} > {tr_bound}"

    # 4. Verify Bellman-Ford potentials p_k on w_{jk} = log(Qt_{jk} / Qt_{jj})
    # (Using Qt gives potentials shifted by b_k, identical algebra!)
    w = [[float((Qt[j][k] / Qt[j][j]).ln()) for k in range(t)] for j in range(t)]
    # Check no positive cycle by running t rounds of Bellman-Ford for longest path
    p = [0.0] * t
    for _ in range(t):
        for j in range(t):
            for k in range(t):
                if p[j] + w[j][k] > p[k] + 1e-12:
                    p[k] = p[j] + w[j][k]
    # Verify inequality e^{p_j - p_k} Qt_{jk} <= Qt_{jj} for all j, k
    for j in range(t):
        for k in range(t):
            lhs = math.exp(p[j] - p[k]) * float(Qt[j][k])
            rhs = float(Qt[j][j])
            assert lhs <= rhs * (1 + 1e-9), f"{label}: potential inequality failed at ({j},{k}): {lhs} > {rhs}"

    # 5. Adversarial test of g(y_j) lower bound on random & near-null vectors c
    # Construct near-worst-case c by taking a column of Et^{-1} or alternating-sign combinations!
    worst_g_ratio = float("inf")
    test_cs = []
    # Scaled standard basis of g: choose g = e_r in scaled coords -> c = column r of Et^{-1}
    for r in range(t):
        test_cs.append([Et_inv[r][i] for i in range(t)])
    # Alternating sign near-cancellation: c_i = (-1)^i * (sum_j |Et_inv[j][i]|)
    test_cs.append([Decimal((-1) ** i) * sum(abs(Et_inv[j][i]) for j in range(t)) for i in range(t)])
    # Random vectors in scaled coordinates
    for _ in range(10):
        g_rand = [Decimal(str(random.uniform(-1, 1))) for _ in range(t)]
        c_tilde = [sum(g_rand[j] * Et_inv[j][i] for j in range(t)) for i in range(t)]
        test_cs.append(c_tilde)

    for c_tilde in test_cs:
        # In scaled coords: g_tilde_j = sum_i c_tilde_i Et_{ij}, w_tilde_j = sum_i |c_tilde_i| Et_{ij}
        # Notice g_tilde_j / w_tilde_j == g(y_j) / sum_i |c_i| e^{x_i y_j} EXACTLY (e^{-b_j} cancels!)
        best_j_ratio = Decimal(0)
        for j in range(t):
            g_t = sum(c_tilde[i] * Et[i][j] for i in range(t))
            w_t = sum(abs(c_tilde[i]) * Et[i][j] for i in range(t))
            if w_t > 0:
                best_j_ratio = max(best_j_ratio, abs(g_t) / w_t)
        r_val = float(best_j_ratio)
        assert r_val >= (1.0 / trQ) * (1 - 1e-9), f"{label}: g lower bound failed: {r_val} < {1/trQ}"
        worst_g_ratio = min(worst_g_ratio, r_val)

    return trQ, tr_bound, max_ratio_to_bound, worst_g_ratio * trQ


def verify_monotonicity_box(x, y, i, j, N_a):
    """Directly verify D(z) / D(y_{-j}) >= lower bound at adversarial corners of B_j."""
    t = len(x)
    m = t - 1
    xd = [dec(v) for v in x]
    yd = [dec(v) for v in y]
    gap_lb = 1.0 / N_a
    delta = dec(gap_lb / 4.0)

    u = [xd[r] - xd[i] for r in range(t) if r != i]
    z_star = [yd[k] for k in range(t) if k != j]
    # Adversarial corner of B_j: push l < j to y_l + delta? or y_l? push l >= j to y_{l+1} - delta!
    # Check several corners including the one minimizing z_q - z_p (l < j at y_l + delta, l >= j at y_{l+1} - delta)
    # and the one minimizing all z_l (l < j at y_l, l >= j at y_{l+1} - delta).
    D_star = det_dec([[(u[r] * z_star[l]).exp() for l in range(m)] for r in range(m)])
    H = sum(1.0 / d for d in range(1, m))
    lb = math.exp(-(2 * m - 1) / 2.0 - (math.log(2.0) * (m * H - (m - 1)) if m >= 2 else 0.0))

    corners = [
        [z_star[l] + (delta if l < j else -delta) for l in range(m)],
        [z_star[l] + (Decimal(0) if l < j else -delta) for l in range(m)],
        [z_star[l] + (delta if l < j else Decimal(0)) for l in range(m)],
    ]
    min_ratio = float("inf")
    for z in corners:
        Dz = det_dec([[(u[r] * z[l]).exp() for l in range(m)] for r in range(m)])
        ratio = float(Dz / D_star)
        assert ratio >= lb * (1 - 1e-9), f"Monotonicity bound violated: {ratio} < {lb}"
        min_ratio = min(min_ratio, ratio)
    return min_ratio, lb


def main():
    print("=== 1. Schur negative-coordinate counterexample ===")
    v1, v2 = test_schur_negative_z_counterexample()
    print(f"s_(2,0)(-3,-1) = {v1} > s_(2,0)(-2,-1) = {v2} (NOT nondecreasing without z-shift!)")

    print("\n=== 2. Naive Route 1 & Route 2 gaps (t=2, x=y=(0, 20)) ===")
    dual_slack, naive_cycle = test_route1_and_route2_naive_failures()
    print(f"Route 1 dual-potential slack exp(a_1+b_2-x_1 y_2) = exp({dual_slack}) ~ {math.exp(dual_slack):.3e}")
    print(f"Route 2 naive cycle factor exp((x2-x1)(y2-y1))    = exp({naive_cycle}) ~ {math.exp(naive_cycle):.3e}")

    print("\n=== 3. Suite of exact & adversarial sequences ===")
    random.seed(12345)
    cases = []
    # Negative + positive uniform grid (tests negative y_l explicitly!)
    N_a = 10.0
    gap = 0.1
    cases.append(([-1.0 + k * gap for k in range(6)], [-2.0 + k * gap for k in range(6)], N_a, "neg_unif_t6"))
    cases.append(([-10.0, -9.9, -0.1, 0.0, 9.9, 10.0], [-10.0, -9.9, -0.1, 0.0, 9.9, 10.0], N_a, "neg_pos_clusters_t6"))
    # Pairs with huge gaps
    N_a2 = 100.0
    gap2 = 0.01
    cases.append(([0.0, 0.01, 50.0, 50.01, 99.99, 100.0], [0.0, 0.01, 50.0, 50.01, 99.99, 100.0], N_a2, "pairs_M100_t6"))
    # Extreme asymmetric
    cases.append(([-100.0 + k * 0.01 for k in range(5)] + [100.0], [-100.0] + [99.95 + k * 0.01 for k in range(5)], N_a2, "extreme_asym_t6"))
    # Uniform t=2, 4, 8
    for t in [2, 4, 8]:
        cases.append(([k * 0.1 for k in range(t)], [k * 0.1 for k in range(t)], 10.0, f"unif_t{t}"))
    # Random log-spaced gaps with both signs
    for trial in range(15):
        t = random.choice([3, 4, 5, 6, 7])
        N_a_r = 20.0
        g_r = 1.0 / N_a_r
        # Sample t sorted points in [-N_a_r, N_a_r] with min gap g_r
        def sample_seq():
            gaps = [g_r + (10 ** random.uniform(-1.3, 0.8)) for _ in range(t - 1)]
            total = sum(gaps)
            if total > 2 * N_a_r - 1.0:
                scale = (2 * N_a_r - (t - 1) * g_r - 0.5) / (total - (t - 1) * g_r)
                gaps = [g_r + (g - g_r) * max(0.0, scale) for g in gaps]
            s = [-sum(gaps) / 2.0 + random.uniform(-0.2, 0.2)]
            for g in gaps:
                s.append(s[-1] + g)
            # clamp shift
            lo, hi = min(s), max(s)
            if hi > N_a_r:
                s = [v - (hi - N_a_r) for v in s]
            if min(s) < -N_a_r:
                s = [v - (min(s) + N_a_r) for v in s]
            return s
        cases.append((sample_seq(), sample_seq(), N_a_r, f"rand_{trial}_t{t}"))

    for x, y, Na, label in cases:
        trQ, trB, max_rat, g_trQ = verify_instance(x, y, Na, label)
        print(f"{label:22s} | trQ={trQ:10.3e} <= bound={trB:10.3e} | max(R/B)={max_rat:8.2e} | min(g*trQ)={g_trQ:6.3f}")

    print("\n=== 4. Direct box-monotonicity verification (including negative z) ===")
    x_neg = [-5.0, -4.9, -0.2, 0.0, 4.9, 5.0]
    y_neg = [-5.0, -4.9, -0.2, 0.0, 4.9, 5.0]
    worst_margin = float("inf")
    for i in range(len(x_neg)):
        for j in range(len(y_neg)):
            r, lb = verify_monotonicity_box(x_neg, y_neg, i, j, 10.0)
            worst_margin = min(worst_margin, r / lb)
    print(f"All 36 (i,j) pairs on neg/pos clustered t=6 passed; min(actual / lower_bound) = {worst_margin:.3f} >= 1.0")
    print("\nALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
