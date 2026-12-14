#!/usr/bin/env python3
"""
Independent, zero-dependency verification tests for the audit of sprint/shifted_groups.md
and its cross-references (sender_groups.md, opposite.md, curvature.md).
"""

import math
import random
from decimal import Decimal, getcontext


def mat_det_and_rank(mat, tol=1e-9):
    """Gaussian elimination with partial pivoting returning (rank, det) for a square matrix."""
    n = len(mat)
    A = [row[:] for row in mat]
    rank = 0
    det = 1.0
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) <= tol:
            det = 0.0
            continue
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        rank += 1
        pv = A[col][col]
        for r in range(col + 1, n):
            factor = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= factor * A[col][c]
    return rank, det


def null_vector_decimal(M):
    """Find a nonzero right null vector for an m x (m+1) matrix of Decimals via Gaussian elimination."""
    m = len(M)
    n = len(M[0])
    assert n == m + 1
    A = [[Decimal(x) for x in row] for row in M]
    piv_cols = []
    row = 0
    for col in range(n):
        if row >= m:
            break
        piv = max(range(row, m), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < Decimal("1e-50"):
            continue
        A[row], A[piv] = A[piv], A[row]
        pv = A[row][col]
        for c in range(col, n):
            A[row][c] /= pv
        for r in range(m):
            if r != row and A[r][col] != 0:
                f = A[r][col]
                for c in range(col, n):
                    A[r][c] -= f * A[row][c]
        piv_cols.append(col)
        row += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    assert free_cols, "Matrix has full column rank"
    fc = free_cols[0]
    x = [Decimal(0)] * n
    x[fc] = Decimal(1)
    for r, pc in enumerate(piv_cols):
        x[pc] = -A[r][fc]
    return x


def test_secondary_draw_exchangeability():
    """Test 1: Verify Section 2 dominance bound <= 2/(T+1) with ties, duplicates, and extreme scales."""
    rng = random.Random(20261214)
    results = {}

    scenarios = [
        ("distinct_random", lambda J: [(rng.uniform(-50, 50), rng.uniform(-1, 1)) for _ in range(J)]),
        ("heavy_W_ties", lambda J: [(rng.choice([0.0, 10.0, 20.0]), rng.uniform(0, 1)) for _ in range(J)]),
        ("heavy_both_ties", lambda J: [(rng.choice([0.0, 5.0]), rng.choice([0.0, 1e-12, 1.0])) for _ in range(J)]),
        ("single_value_outlier", lambda J: [(rng.uniform(-5, 5), 1.0 if i == 0 else 0.0) for i in range(J)]),
        ("extreme_tiny_diff", lambda J: [(rng.uniform(-100, 100), 10.0 ** rng.uniform(-150, -1)) for _ in range(J)]),
        ("all_values_equal", lambda J: [(rng.uniform(-20, 20), 42.0) for _ in range(J)]),
    ]

    T = 15
    J = 40
    trials = 20000

    for name, gen in scenarios:
        items = gen(J)
        failures = 0
        R_theta_violations = 0

        for _ in range(trials):
            draws = [rng.randrange(J) for _ in range(T + 1)]
            prios = [rng.random() for _ in range(T + 1)]

            ref_indices = list(range(1, T + 1))
            z_idx = max(ref_indices, key=lambda idx: (items[draws[idx]][0], prios[idx]))
            s_z, v_z = items[draws[z_idx]]

            def log_D(idx):
                sc, val = items[draws[idx]]
                dv = abs(val - v_z)
                if dv == 0.0:
                    return -math.inf
                return sc + math.log(dv)

            s_idx = max(ref_indices, key=lambda idx: (log_D(idx), prios[idx]))
            s_s, v_s = items[draws[s_idx]]
            log_Ds = log_D(s_idx)

            s_y, v_y = items[draws[0]]
            log_Dy = log_D(0)

            if not (s_y <= s_z and log_Dy <= log_Ds):
                failures += 1

            if math.isfinite(log_Ds):
                for theta in [v_z, v_s, 0.5 * (v_z + v_s), v_z + 1e-20, 0.0, 1e6]:
                    wz = 1.0
                    ws = math.exp(s_s - s_z)
                    Ds_scaled = ws * abs(v_s - v_z)
                    R_theta = max(wz * abs(v_z - theta), ws * abs(v_s - theta))
                    if Ds_scaled > 2.0 * R_theta * (1.0 + 1e-12):
                        R_theta_violations += 1

        rate = failures / trials
        bound = 2.0 / (T + 1)
        assert rate <= bound + 0.015, f"{name}: failure rate {rate:.4f} exceeded {bound:.4f}"
        assert R_theta_violations == 0, f"{name}: D_s <= 2 R_theta violated!"
        results[name] = (rate, bound)

    print("[PASS] Test 1 (Secondary draw exchangeability & D_s <= 2 R_theta):",
          {k: f"{v[0]:.4f} <= {v[1]:.4f}" for k, v in results.items()})


def test_hinge_interlacing_and_sharpening():
    """Test 2: Verify Section 3 Hinge Interlacing Lemma, tent F(t), and 4d+5 / 4(d+1)E sharpening."""
    rng = random.Random(1337)

    for d in [1, 2, 3, 4, 5]:
        E = 2.5
        for label, K in [("paper_8(d+1)E", 8 * (d + 1) * E), ("sharp_4(d+1)E+", 4 * (d + 1) * E + 0.5)]:
            # Construct d+1 overlapping strings b_1 < a_1 < b_2 < a_2 < b_3 with b_3^(r) = b_1^(r+1)
            pts = [0.0]
            for _ in range(4 * (d + 1)):
                pts.append(pts[-1] + K + rng.uniform(0.0, 3.0 * K))
            A_sel = []
            cols = []
            for r in range(d + 1):
                b1, a1, b2, a2, b3 = pts[4 * r : 4 * r + 5]
                w1 = (b3 - b2) / (b3 - b1)
                w2 = -1.0
                w3 = (b2 - b1) / (b3 - b1)
                assert abs(abs(w1) + abs(w2) + abs(w3) - 2.0) < 1e-12
                a_pick = a1 if (b3 - b2 >= b2 - b1) else a2
                val_pick = (
                    w1 * max(0.0, a_pick - b1)
                    + w2 * max(0.0, a_pick - b2)
                    + w3 * max(0.0, a_pick - b3)
                )
                assert val_pick >= K / 2.0 - 1e-9
                A_sel.append(a_pick)
                cols.append((b1, b2, b3, w1, w2, w3))

            D = [[0.0] * (d + 1) for _ in range(d + 1)]
            for p in range(d + 1):
                for r, (b1, b2, b3, w1, w2, w3) in enumerate(cols):
                    D[p][r] = (
                        w1 * max(0.0, A_sel[p] - b1)
                        + w2 * max(0.0, A_sel[p] - b2)
                        + w3 * max(0.0, A_sel[p] - b3)
                    )

            for p in range(d + 1):
                assert D[p][p] >= K / 2.0 - 1e-9
                for r in range(d + 1):
                    if p != r:
                        assert abs(D[p][r]) < 1e-12, f"Off-diagonal nonzero: {D[p][r]}"

            for _ in range(40):
                M_tilde = [
                    [D[p][r] + rng.uniform(-2 * E, 2 * E) for r in range(d + 1)]
                    for p in range(d + 1)
                ]
                for p in range(d + 1):
                    diag_val = abs(M_tilde[p][p])
                    off_sum = sum(abs(M_tilde[p][r]) for r in range(d + 1) if r != p)
                    assert diag_val > off_sum, f"Diagonal dominance failed for {label}, d={d}"
                rank, _ = mat_det_and_rank(M_tilde)
                assert rank == d + 1

    # Verify greedy partition dichotomy on adversarial A, B sets (including exact ties)
    for _ in range(250):
        nA = rng.randint(5, 40)
        nB = rng.randint(5, 40)
        A = [rng.choice([-1e5, -10.0, 0.0, 0.0, 1e-9, rng.uniform(-50, 50), 1e5]) for _ in range(nA)]
        B = [rng.choice([-1e5, -10.0, 0.0, 0.0, 1e-9, rng.uniform(-50, 50), 1e5]) for _ in range(nB)]
        K = 10.0

        combined = [(a, 'A', i) for i, a in enumerate(A)] + [(b, 'B', j) for j, b in enumerate(B)]
        rng.shuffle(combined)
        combined.sort(key=lambda x: x[0])

        chosen_pos = [0]
        while True:
            last_val, last_kind, _ = combined[chosen_pos[-1]]
            other_kind = 'B' if last_kind == 'A' else 'A'
            nxt = None
            for idx in range(chosen_pos[-1] + 1, len(combined)):
                if combined[idx][1] == other_kind and combined[idx][0] >= last_val + K:
                    nxt = idx
                    break
            if nxt is None:
                break
            chosen_pos.append(nxt)

        blocks = []
        for t in range(len(chosen_pos)):
            lo = chosen_pos[t]
            hi = chosen_pos[t + 1] if t + 1 < len(chosen_pos) else len(combined)
            blocks.append(combined[lo:hi])

        seen_A = set()
        for blk in blocks:
            blk_As = [item[0] for item in blk if item[1] == 'A']
            for item in blk:
                if item[1] == 'A':
                    seen_A.add(item[2])
            for b in B:
                all_le = all(a <= b + K + 1e-12 for a in blk_As)
                all_ge = all(a >= b - K - 1e-12 for a in blk_As)
                assert all_le or all_ge, f"Dichotomy failed! blk_As={blk_As}, b={b}, K={K}"
        assert len(seen_A) == nA

    # Verify score range bound Delta + K + log 2 in both cases
    Delta = 12.0
    E = Delta + math.log(2.0)
    K = 8 * 4 * E
    A_y_list = [-90.0, -85.0, -40.0, -5.0, 0.0]
    for B_x in [-100.0, -60.0, -20.0, 10.0]:
        log_D = [rng.uniform(0.0, Delta) for _ in A_y_list]
        s_vals = [ld - (max(a, B_x) + math.log1p(math.exp(-abs(a - B_x)))) for ld, a in zip(log_D, A_y_list)]
        sub_le = [i for i, a in enumerate(A_y_list) if a <= B_x + K]
        if sub_le:
            assert max(s_vals[i] for i in sub_le) - min(s_vals[i] for i in sub_le) <= Delta + K + math.log(2.0) + 1e-9
        sub_ge = [i for i, a in enumerate(A_y_list) if a >= B_x - K]
        if sub_ge:
            sh = [s_vals[i] + A_y_list[i] for i in sub_ge]
            assert max(sh) - min(sh) <= Delta + K + math.log(2.0) + 1e-9

    print("[PASS] Test 2 (Hinge interlacing, 4d+5 & 4(d+1)E sharpening, greedy dichotomy, score ranges)")


def test_shifted_basis_extreme_crowding():
    """Test 3: Verify Section 4 max-volume basis & shifted Taylor protocol with r_y = 1e-50."""
    getcontext().prec = 120
    delta_x = Decimal("1e-60")
    r_list = [Decimal("1e-50"), Decimal("3e-50"), Decimal("1e-35"), Decimal("1e-20"), Decimal("1e-10"), Decimal("1e-2")]
    a_vals = [Decimal("-1.8"), Decimal("-1.2"), Decimal("-0.7"), Decimal("-0.3"), Decimal("-0.1"), Decimal("0.0")]
    l = 25
    a_star = max(a_vals)

    def P_l(z):
        term = Decimal(1)
        tot = Decimal(1)
        for k in range(1, l + 1):
            term = term * z / Decimal(k)
            tot += term
        return tot

    D_vals = [a.exp() * (Decimal(1) + delta_x / r) for a, r in zip(a_vals, r_list)]
    D_s = max(D_vals)
    R_theta_min = D_s / Decimal(2)

    for a, r, Dy in zip(a_vals, r_list, D_vals):
        approx = a_star.exp() * P_l(a - a_star) * (r + delta_x) / r
        rel_err = abs(approx - Dy) / Dy
        assert rel_err < Decimal("1e-18"), f"Taylor rel error too large: {rel_err}"
        assert abs(approx) <= Decimal(4) * R_theta_min, "Basis form exceeded 4 R_theta"

    vecs = [[Decimal(1) / r, r.ln() / r] for r in r_list]
    best_det = Decimal(-1)
    best_pair = None
    for i in range(len(vecs)):
        for j in range(i + 1, len(vecs)):
            det = abs(vecs[i][0] * vecs[j][1] - vecs[i][1] * vecs[j][0])
            if det > best_det:
                best_det = det
                best_pair = (i, j)
    i0, j0 = best_pair
    b0, b1 = vecs[i0], vecs[j0]
    det0 = b0[0] * b1[1] - b0[1] * b1[0]
    for v in vecs:
        c0 = (v[0] * b1[1] - v[1] * b1[0]) / det0
        c1 = (b0[0] * v[1] - b0[1] * v[0]) / det0
        assert abs(c0) <= Decimal("1.0000000001") and abs(c1) <= Decimal("1.0000000001")

    print("[PASS] Test 3 (Shifted Taylor rel_err < 1e-18 & max-vol coeffs <= 1 even at r_y = 1e-50)")


def test_counterexamples_affine_and_poly_partition():
    """Test 4: (a) Affine-only partition fails for exp(q.u)|b+w.u|-a0; (b) deg-D poly has Theta(D^2) crossings on y=e^-x."""
    # 4a. Two-shell counterexample in R^2
    J = 20
    k_per_group = 10
    L_half = J * k_per_group
    xs = [2.0 * i / (L_half - 1) for i in range(L_half)]
    crossed = 0
    for j in range(J):
        sub_x = xs[j * k_per_group : (j + 1) * k_per_group]
        pts = [(x, math.exp(-x)) for x in sub_x] + [(x, 1.01 * math.exp(-x)) for x in sub_x]
        vals = [math.exp(x) * y - 1.005 for x, y in pts]
        if min(vals) < 0 < max(vals):
            crossed += 1
    assert crossed == J

    # 4b. Polynomial partitioning failure using exact high-precision Decimal linear algebra
    getcontext().prec = 100
    for D in [2, 3, 4, 5]:
        exps = [(a, b) for a in range(D + 1) for b in range(D + 1 - a)]
        n_mon = len(exps)
        n_roots = n_mon - 1
        roots = [Decimal(-1) + Decimal(2 * i) / Decimal(n_roots - 1) for i in range(n_roots)]
        M = [[(Decimal(1) if a == 0 else r ** a) * ((-Decimal(b) * r).exp()) for (a, b) in exps] for r in roots]
        coeffs = null_vector_decimal(M)

        def eval_P(x):
            return sum(c * (Decimal(1) if a == 0 else x ** a) * ((-Decimal(b) * x).exp()) for c, (a, b) in zip(coeffs, exps))

        for r in roots:
            assert abs(eval_P(r)) < Decimal("1e-60")
        mids = [roots[0] - Decimal("0.05")] + [
            (roots[i] + roots[i + 1]) / Decimal(2) for i in range(n_roots - 1)
        ] + [roots[-1] + Decimal("0.05")]
        mid_vals = [eval_P(m) for m in mids]
        sign_changes = sum(1 for i in range(len(mid_vals) - 1) if mid_vals[i] * mid_vals[i + 1] < 0)
        assert sign_changes == n_roots, f"D={D}: expected {n_roots} sign changes, got {sign_changes}"

    print("[PASS] Test 4 (Affine counterexample: J/J crossed; deg-D poly has (D+1)(D+2)/2-1 = Theta(D^2) crossings on y=e^-x)")


def test_3d_surface_sheet_decomposition_and_1d_roots():
    """Test 5: Verify 3D surface b+w.u = a0*exp(-q.u) splits into <= 2 xy-monotone sheets with linear fold line,
    and 1D test exp(q*u)|b+w*u| - a0 has <= 4 roots."""
    rng = random.Random(777)

    # 5a. 3D sheet decomposition
    for _ in range(500):
        q = [rng.uniform(-2, 2) for _ in range(3)]
        w = [rng.uniform(-2, 2) for _ in range(3)]
        if abs(q[2]) < 0.1 or abs(w[2]) < 0.1:
            continue
        b = rng.uniform(-2, 2)
        a0 = rng.uniform(0.1, 3.0)
        x, y = rng.uniform(-2, 2), rng.uniform(-2, 2)
        C1 = b + w[0] * x + w[1] * y
        C2 = q[0] * x + q[1] * y

        def phi(z):
            arg = max(-500.0, min(500.0, -q[2] * z - C2))
            return w[2] * z + C1 - a0 * math.exp(arg)

        if w[2] * q[2] > 0:
            assert (w[2] > 0 and phi(50) > phi(-50)) or (w[2] < 0 and phi(50) < phi(-50))
        else:
            z_star = (-math.log(-w[2] / (a0 * q[2])) - C2) / q[2]
            val_star = phi(z_star)
            expected_affine = (
                b + w[0] * x + w[1] * y
                - (w[2] / q[2]) * (math.log(-w[2] / (a0 * q[2])) + q[0] * x + q[1] * y)
                + w[2] / q[2]
            )
            assert abs(val_star - expected_affine) < 1e-10
            zs = [z_star - 20.0 + 40.0 * i / 400.0 for i in range(401)]
            vals = [phi(z) for z in zs]
            sign_changes = sum(1 for i in range(len(vals) - 1) if vals[i] * vals[i + 1] < 0)
            assert sign_changes <= 2

    # 5b. 1D root bound: exp(q*u)(b + w*u) = +- a0 has <= 2 roots per sign (<= 3 total because opposite signs on different sides of -b/w, wait: check <= 3!)
    max_roots_1d = 0
    for _ in range(500):
        q = rng.uniform(-2, 2)
        w = rng.uniform(-2, 2)
        b = rng.uniform(-2, 2)
        a0 = rng.uniform(0.01, 2.0)
        us = [-10.0 + 20.0 * i / 2000.0 for i in range(2001)]
        vals = [math.exp(max(-500, min(500, q * u))) * abs(b + w * u) - a0 for u in us]
        sc = sum(1 for i in range(len(vals) - 1) if vals[i] * vals[i + 1] < 0)
        max_roots_1d = max(max_roots_1d, sc)
        assert sc <= 3, f"1D test had {sc} roots (>3)!"

    print(f"[PASS] Test 5 (3D <= 2 xy-monotone sheets with linear fold; 1D max sign changes observed = {max_roots_1d} <= 3)")


def test_curvature_and_zero_radius():
    """Test 6: Verify curvature.md 5-direction lower bound with G ~ 1e-20, plus exact zero-radius R_theta=0 check."""
    rng = random.Random(999)
    for trial in range(120):
        S = 10
        scores = [0.0] + [rng.uniform(-5.0, -0.5) for _ in range(S - 1)]
        w = [math.exp(s) for s in scores]
        rho = max(w) - min(w)
        assert rho >= 0.3

        v0 = 1.2345
        dv = [rng.uniform(-1e-20, 1e-20) for _ in range(S)]
        G = max(w[i] * abs(dv[i] - dv[0]) for i in range(S))
        assert G > 0

        m = [rng.randint(1, 20) for _ in range(S)]
        Z = sum(m[i] * w[i] for i in range(S))
        df = sum(m[i] * w[i] * dv[i] for i in range(S)) / Z
        g = [w[i] * (dv[i] - df) for i in range(S)]

        pairs = []
        pts2d = []
        for i in range(S):
            for j in range(i + 1, S):
                pairs.append((i, j))
                pts2d.append((w[i] - w[j], w[i] * dv[i] - w[j] * dv[j]))

        best_det = -1.0
        best_basis = None
        for a in range(len(pts2d)):
            for b in range(a + 1, len(pts2d)):
                det = abs(pts2d[a][0] * pts2d[b][1] - pts2d[a][1] * pts2d[b][0])
                if det > best_det:
                    best_det = det
                    best_basis = (pairs[a], pairs[b])

        i_max = max(range(S), key=lambda i: w[i])
        i_min = min(range(S), key=lambda i: w[i])
        p = [0.0] * S
        p[i_max] = 1.0
        p[i_min] = -1.0

        dirs = [p]
        for (i, j) in best_basis:
            q = [0.0] * S
            q[i] = 1.0
            q[j] = -1.0
            dirs.append([p[k] + q[k] for k in range(S)])
            dirs.append([p[k] - q[k] for k in range(S)])

        ok = False
        for u in dirs:
            assert sum(abs(x) for x in u) <= 4.0 + 1e-12
            assert abs(sum(u)) < 1e-12
            uw = sum(u[k] * w[k] for k in range(S))
            ug = sum(u[k] * g[k] for k in range(S))
            if abs(uw) >= rho / 2.0 - 1e-12 and abs(ug) >= G / 8.0 - 1e-32:
                ok = True
                break
        assert ok, f"Trial {trial}: 5-direction curvature bound failed!"

    # Zero-radius check: if R_theta = 0 on non-exceptional pair, v_z = v_s = theta => D_s = 0 => all v_y = theta
    # so Bob's signed sum is identically 0 and error radius is 0.
    v_z = 3.14159
    v_s = v_z
    theta = v_z
    W_z, W_s = 2.7, 1.1
    R_theta = max(W_z * abs(v_z - theta), W_s * abs(v_s - theta))
    assert R_theta == 0.0 and W_s * abs(v_s - v_z) == 0.0

    print("[PASS] Test 6 (Curvature 5-direction bound at G ~ 1e-20 & exact R_theta=0 case)")


if __name__ == "__main__":
    test_secondary_draw_exchangeability()
    test_hinge_interlacing_and_sharpening()
    test_shifted_basis_extreme_crowding()
    test_counterexamples_affine_and_poly_partition()
    test_3d_surface_sheet_decomposition_and_1d_roots()
    test_curvature_and_zero_radius()
    print("\nALL 6 INDEPENDENT AUDIT TESTS PASSED.")
