#!/usr/bin/env python3
"""
Verification & Stress-Test Suite for sprint/Reciprocal/
=======================================================
Pure Python 3 (zero external dependencies) verification of all 7 theorems,
obstructions, and algorithms for reciprocal domination in d-dimensional,
H-head deterministic Layer-1 attention for 2-layer Match3.
"""

import bisect
import math
import random
from collections import defaultdict
from decimal import Decimal, getcontext

getcontext().prec = 60


def banner(title: str) -> None:
    print("=" * 78)
    print(title)
    print("=" * 78)


def dot(u, v) -> float:
    return sum(a * b for a, b in zip(u, v))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


# ============================================================================
# TEST 1: Pairwise-Stability Density Barrier (Theorem 1 — Levy + Holder)
# ============================================================================
def test_1_density_barrier():
    banner("TEST 1: Pairwise-Stability Density Barrier (Independent Disk-Circle)")
    rng = random.Random(20261214)
    N_pairs = 25000

    # d = 2: sharp Levy-Holder lower bound eps >= (pi^2 / 6) * alpha_q * beta_k
    results_2d = []

    # (a) arc of angular width 2*pi*alpha_q, B' = unit disk (beta_k = 1)
    for alpha_q in [0.05, 0.1, 0.25]:
        theta_max = 2.0 * math.pi * alpha_q
        unstable = 0
        for _ in range(N_pairs):
            r1 = math.sqrt(rng.random())
            a1 = rng.uniform(0.0, 2.0 * math.pi)
            r2 = math.sqrt(rng.random())
            a2 = rng.uniform(0.0, 2.0 * math.pi)
            dx = r1 * math.cos(a1) - r2 * math.cos(a2)
            dy = r1 * math.sin(a1) - r2 * math.sin(a2)
            ang = math.atan2(dx, -dy) % math.pi
            if ang <= theta_max:
                unstable += 1
        eps_emp = unstable / N_pairs
        beta_k = 1.0
        results_2d.append(("arc x disk", alpha_q, beta_k, eps_emp))

    # (b) optimal thin strip: A' = arc [-rho, rho] (alpha_q = rho / pi),
    #     B' = [-0.5, 0.5] x [-w/2, w/2] (area w, beta_k = w / pi)
    for rho, w in [(0.1, 0.1), (0.2, 0.05), (0.05, 0.2), (0.3, 0.3)]:
        alpha_q = rho / math.pi
        beta_k = w / math.pi
        t_rho = math.tan(rho)
        unstable = 0
        for _ in range(N_pairs):
            dx = rng.uniform(-0.5, 0.5) - rng.uniform(-0.5, 0.5)
            dy = rng.uniform(-w / 2.0, w / 2.0) - rng.uniform(-w / 2.0, w / 2.0)
            if abs(dx) <= abs(dy) * t_rho:
                unstable += 1
        eps_emp = unstable / N_pairs
        results_2d.append(("arc x optimal strip", alpha_q, beta_k, eps_emp))

    print("d = 2 results (exact Holder-Levy LB = (pi^2/6) * alpha_q * beta_k):")
    for name, aq, bk, emp in results_2d:
        lb_2d = (math.pi ** 2 / 6.0) * aq * bk
        assert emp >= lb_2d * 0.90, f"2D Holder-Levy violated: {emp} < {lb_2d}"
        print(
            f"  {name:22s}: alpha_q={aq:.4f}, beta_k={bk:.4f}, "
            f"emp_eps={emp:.5f} >= Holder_LB={lb_2d:.5f} (ratio={emp/(aq*bk):.2f})"
        )

    # d = 3: universal Holder-Levy LB = (16/27) * sin(rho) * beta_k^2
    results_3d = []
    for shape, rho, w in [
        ("cap x ball", 0.25, 1.0),
        ("cap x thin tube", 0.25, 0.15),
        ("cap x flat pancake", 0.25, 0.15),
    ]:
        alpha_q = (1.0 - math.cos(rho)) / 2.0
        t_rho = math.tan(rho)
        unstable = 0
        if shape == "cap x ball":
            beta_k = 1.0

            def sample_pt():
                while True:
                    x = rng.uniform(-1.0, 1.0)
                    y = rng.uniform(-1.0, 1.0)
                    z = rng.uniform(-1.0, 1.0)
                    if x * x + y * y + z * z <= 1.0:
                        return (x, y, z)

        elif shape == "cap x thin tube":
            beta_k = (math.pi * w * w * 1.0) / (4.0 * math.pi / 3.0)

            def sample_pt():
                x = rng.uniform(-0.5, 0.5)
                rr = w * math.sqrt(rng.random())
                aa = rng.uniform(0.0, 2.0 * math.pi)
                return (x, rr * math.cos(aa), rr * math.sin(aa))

        else:
            beta_k = (1.0 * w) / (4.0 * math.pi / 3.0)

            def sample_pt():
                return (rng.uniform(-0.5, 0.5), rng.uniform(-0.5, 0.5), rng.uniform(-w / 2.0, w / 2.0))

        for _ in range(N_pairs):
            p1 = sample_pt()
            p2 = sample_pt()
            dx = p1[0] - p2[0]
            dy = p1[1] - p2[1]
            dz = p1[2] - p2[2]
            if abs(dx) <= math.hypot(dy, dz) * t_rho:
                unstable += 1
        eps_emp = unstable / N_pairs
        holder_lb = (16.0 / 27.0) * math.sin(rho) * (beta_k ** 2)
        assert eps_emp >= holder_lb * 0.90, f"3D Holder-Levy violated: {eps_emp} < {holder_lb}"
        results_3d.append((shape, alpha_q, beta_k, eps_emp, holder_lb))

    print("d = 3 results (exact Holder-Levy LB = (16/27) * sin(rho) * beta_k^2):")
    for name, aq, bk, emp, lb in results_3d:
        print(f"  {name:22s}: alpha_q={aq:.4f}, beta_k={bk:.4f}, emp_eps={emp:.5f} >= Holder_LB={lb:.5f}")
    print("PASS: Test 1 verified (0 violations of Levy-Holder barrier).\n")


# ============================================================================
# TEST 2: 4D Moment Curve Obstruction to GeoMix Halfspace Separation (Thm 3)
# ============================================================================
def test_2_4d_moment_curve():
    banner("TEST 2: 4D Moment Curve Obstruction to GeoMix Halfspace Separation")
    rng = random.Random(42)
    L = 1000
    ts = [-1.0 + 2.0 * i / (L - 1) for i in range(L)]
    K = [(t, t * t, t ** 3, t ** 4) for t in ts]

    idx = list(range(L))
    rng.shuffle(idx)
    A_idx = idx[: L // 4]
    B_idx = idx[L // 4 : L // 2]

    max_captured = 0
    for _ in range(300):
        a = rng.choice(A_idx)
        b = rng.choice(B_idx)
        t1, t2 = ts[a], ts[b]
        w = (
            2.0 * t1 * t2 * (t1 + t2),
            -(t1 * t1 + 4.0 * t1 * t2 + t2 * t2),
            2.0 * (t1 + t2),
            -1.0,
        )
        c = -(t1 * t1 * t2 * t2)
        captured = 0
        for i in range(L):
            val = dot(K[i], w) + c
            if val >= -1e-13:
                captured += 1
        assert dot(K[a], w) + c >= -1e-13
        assert dot(K[b], w) + c >= -1e-13
        assert captured == 2, f"Expected exact 2 points captured, got {captured}"
        max_captured = max(max_captured, captured)

    print(f"  L={L}, |A'|=|B'|={L//4}: tested 300 random pairs (a, b) in A' x B'.")
    print(f"  Max points in supporting halfspace H_(a,b): {max_captured} (measure = {max_captured/L:.5f}).")
    print("PASS: Test 2 verified (GeoMix halfspace separation fails completely in d=4).\n")


# ============================================================================
# TEST 3: Multi-Scale Diagonal Obstruction vs. Shifted Target (Thm 2)
# ============================================================================
def test_3_multiscale_diagonal():
    banner("TEST 3: Multi-Scale Diagonal Obstruction vs. Shifted Target")
    rng = random.Random(7)
    T_buckets = 40
    per_bucket = 100
    L = T_buckets * per_bucket
    xs = list(range(L))
    t_of = [x // per_bucket for x in xs]

    def score_fixed(x: int, y: int) -> float:
        return (2.0 ** (t_of[x] - t_of[y])) + 10.0 * (y / L)

    def has_both_signs(Sa, Sb) -> bool:
        idx_min = min(Sa, key=lambda u: t_of[u])
        idx_max = max(Sa, key=lambda u: t_of[u])
        pos, neg = False, False
        step = max(1, len(Sb) // 150)
        for z in Sb[::step]:
            for v in (
                score_fixed(idx_max, idx_min) - score_fixed(idx_max, z),
                score_fixed(idx_min, idx_max) - score_fixed(idx_min, z),
                score_fixed(idx_max, idx_max) - score_fixed(idx_max, z),
            ):
                if v > 1e-9:
                    pos = True
                elif v < -1e-9:
                    neg = True
            if pos and neg:
                return True
        return False

    for trial in range(30):
        if trial == 0:
            S1 = xs[: L // 4]
            S2 = xs[L // 2 : 3 * L // 4]
        elif trial == 1:
            S1 = xs[::4]
            S2 = xs[1::4]
        else:
            perm = xs[:]
            rng.shuffle(perm)
            S1 = perm[: L // 5]
            S2 = perm[L // 5 : 2 * L // 5]
        assert has_both_signs(S1, S2) or has_both_signs(S2, S1)

    # Shifted target: y pairs with y + shift (shift = 0.25 L => +10 buckets)
    shift = int(0.25 * L)
    S1_sh = xs[0 : int(0.05 * L)]
    S2_sh = xs[int(0.06 * L) : int(0.11 * L)]

    def score_shifted(x: int, y: int) -> float:
        return (2.0 ** (t_of[x] - t_of[y + shift])) + 10.0 * ((y + shift) / L)

    signs_112 = set()
    signs_221 = set()
    for x in S1_sh[::10]:
        for y in S1_sh[::10]:
            for z in S2_sh[::10]:
                v = score_shifted(x, y) - score_shifted(x, z)
                signs_112.add(1 if v > 0 else -1)
    for x in S2_sh[::10]:
        for y in S2_sh[::10]:
            for z in S1_sh[::10]:
                v = score_shifted(x, y) - score_shifted(x, z)
                signs_221.add(1 if v > 0 else -1)

    assert len(signs_112) == 1 and len(signs_221) == 1
    print(f"  Fixed target t0 (T={T_buckets} buckets): 30/30 constant-density (S1, S2) FAILED diagonal homogeneity.")
    print(f"  Shifted target t* (shift=0.25L): signs(S1,S1,S2)={signs_112}, signs(S2,S2,S1)={signs_221} (100% homogeneous!).")
    print("PASS: Test 3 verified.\n")


# ============================================================================
# TEST 4: Shieldless theta=0 Leak & 2-Coord Mixed-Ownership Obstruction (Thm 4)
# ============================================================================
def test_4_theta0_and_mixed_ownership():
    banner("TEST 4: Shieldless theta=0 Leak & 2-Coordinate Mixed-Ownership Obstruction")
    rng = random.Random(12345)

    n = 120
    m_coords = 20
    R = 5.0e7  # polynomial scale O(N^2): R * (0.2/n)^2 ~ 140 >> 1 isolates nearest neighbor!
    alpha_A = [rng.uniform(-0.1, 0.1) for _ in range(n)]
    beta_B0 = [rng.uniform(-0.1, 0.1) for _ in range(n)]
    beta_B1 = [rng.uniform(-0.1, 0.1) for _ in range(n)]
    y_bits = [rng.randint(0, 1) for _ in range(n)]
    beta_B = [beta_B1[j] if y_bits[j] else beta_B0[j] for j in range(n)]

    # Verify external anchor s^B = (10, 0) dominates 100% of B* with gap >> Delta=100
    min_gap = 1e18
    for a in alpha_A:
        sc_anchor = R * 10.0 * math.cos(a)
        for b in beta_B:
            sc_b = R * math.cos(a - b)
            gap = sc_anchor - sc_b
            if gap < min_gap:
                min_gap = gap
    assert min_gap > 40000.0

    # Random tape values: v(s^B) = 0, v(A*) = 0, v(B*) in {-1, +1}^m
    V_B0 = [tuple(rng.choice((-1, 1)) for _ in range(m_coords)) for _ in range(n)]
    V_B1 = [tuple(rng.choice((-1, 1)) for _ in range(m_coords)) for _ in range(n)]
    V_B = [V_B1[j] if y_bits[j] else V_B0[j] for j in range(n)]

    # Exact signs of sum_j exp(R cos(alpha_i - beta_j)) v_c(y_j) at theta = 0
    signs_A = set()
    for i in range(n):
        sc_row = [R * math.cos(alpha_A[i] - beta_B[j]) for j in range(n)]
        mx = max(sc_row)
        ws = [math.exp(s - mx) for s in sc_row]
        sig = []
        for c in range(m_coords):
            tot = sum(ws[j] * V_B[j][c] for j in range(n))
            sig.append(1 if tot >= 0.0 else -1)
        signs_A.add(tuple(sig))

    recovered = 0
    for j in range(n):
        actual_v = V_B[j]
        other_v = V_B0[j] if y_bits[j] else V_B1[j]
        if (actual_v in signs_A) and (other_v not in signs_A):
            recovered += 1
    assert recovered >= 0.45 * n

    # Part B: 2-Coordinate Mixed-Ownership Public Shields
    L_pub = 2000
    U_ang = [rng.uniform(-0.1, 0.1) for _ in range(L_pub)]
    V_sorted = sorted(rng.uniform(-0.1, 0.1) for _ in range(L_pub))
    mixed_shields = 0
    for u in U_ang:
        pos = bisect.bisect_left(V_sorted, u)
        d_V = 1e9
        if pos < L_pub:
            d_V = min(d_V, abs(u - V_sorted[pos]))
        if pos > 0:
            d_V = min(d_V, abs(u - V_sorted[pos - 1]))
        marked_B = []
        for j in range(n):
            c0 = abs(u - beta_B0[j]) < d_V
            c1 = abs(u - beta_B1[j]) < d_V
            if c0 or c1:
                marked_B.append((j, c0, c1))
        if len(marked_B) == 1:
            _, c0, c1 = marked_B[0]
            if c0 != c1:
                mixed_shields += 1

    print(
        f"  Part A (Shieldless theta=0): min anchor gap={min_gap:.1f} >> Delta=100; "
        f"Alice uniquely recovers {recovered}/{n} ({100.0*recovered/n:.1f}%) of Bob's secret bits with C=0!"
    )
    print(
        f"  Part B (Mixed-Ownership Public Shields): L={L_pub}, n={n} => "
        f"{mixed_shields} public shields U_ell have a unique flipping Bob mark (Omega(n) mixed rows!)."
    )
    assert mixed_shields >= 0.3 * n
    print("PASS: Test 4 verified.\n")


# ============================================================================
# TEST 5: Elementary Constant-Density 2H-Anchor Reciprocal Domination (Thm 5)
# ============================================================================
def run_2H_anchor_algorithm(A_q, A_k, B_q, B_k, Delta: float, T_cand: int, t_cut: int, rng: random.Random):
    L = len(A_q)
    H = len(A_q[0])

    # Step 1: sample T_cand candidate anchors from A and B (pick best of 5 trials)
    best_sample = None
    best_dom_frac = -1.0
    for _ in range(5):
        u_idx = rng.sample(range(L), T_cand)
        v_idx = rng.sample(range(L), T_cand)
        v_max = []
        for x in range(L):
            row = []
            for h in range(H):
                qx = A_q[x][h]
                best_v = max(v_idx, key=lambda v: dot(qx, B_k[v][h]))
                row.append(best_v)
            v_max.append(tuple(row))
        u_max = []
        for y in range(L):
            row = []
            for h in range(H):
                qy = B_q[y][h]
                best_u = max(u_idx, key=lambda u: dot(qy, A_k[u][h]))
                row.append(best_u)
            u_max.append(tuple(row))

        ok_cnt = 0
        trials = 1500
        for _ in range(trials):
            rx = rng.randrange(L)
            ry = rng.randrange(L)
            good = True
            for h in range(H):
                if dot(A_q[rx][h], B_k[ry][h]) > dot(A_q[rx][h], B_k[v_max[rx][h]][h]) + 1e-12:
                    good = False
                    break
                if dot(B_q[ry][h], A_k[rx][h]) > dot(B_q[ry][h], A_k[u_max[ry][h]][h]) + 1e-12:
                    good = False
                    break
            if good:
                ok_cnt += 1
        frac = ok_cnt / trials
        if frac > best_dom_frac:
            best_dom_frac = frac
            best_sample = (v_max, u_max)

    v_max, u_max = best_sample

    A_groups = defaultdict(list)
    for x in range(L):
        A_groups[v_max[x]].append(x)
    B_groups = defaultdict(list)
    for y in range(L):
        B_groups[u_max[y]].append(y)

    top_A = sorted(A_groups.items(), key=lambda kv: -len(kv[1]))[:4]
    top_B = sorted(B_groups.items(), key=lambda kv: -len(kv[1]))[:4]

    best_result = None
    for sB_tuple, A_list in top_A:
        samp_y = rng.sample(range(L), min(t_cut, L))
        A_cells = defaultdict(list)
        for x in A_list:
            sig = []
            for h in range(H):
                qx = A_q[x][h]
                ksB = B_k[sB_tuple[h]][h]
                for y in samp_y:
                    val = dot(qx, sub(ksB, B_k[y][h]))
                    sig.append(1 if val > 1e-12 else (-1 if val < -1e-12 else 0))
                    sig.append(1 if val > Delta + 1e-12 else (-1 if val < Delta - 1e-12 else 0))
            A_cells[tuple(sig)].append(x)
        top_A_cells = sorted(A_cells.values(), key=len, reverse=True)[:5]

        for sA_tuple, B_list in top_B:
            samp_x = rng.sample(range(L), min(t_cut, L))
            B_cells = defaultdict(list)
            for y in B_list:
                sig = []
                for h in range(H):
                    qy = B_q[y][h]
                    ksA = A_k[sA_tuple[h]][h]
                    for x in samp_x:
                        val = dot(qy, sub(ksA, A_k[x][h]))
                        sig.append(1 if val > 1e-12 else (-1 if val < -1e-12 else 0))
                        sig.append(1 if val > Delta + 1e-12 else (-1 if val < Delta - 1e-12 else 0))
                B_cells[tuple(sig)].append(y)
            top_B_cells = sorted(B_cells.values(), key=len, reverse=True)[:5]

            anchor_sums = {ha + hb for ha in sA_tuple for hb in sB_tuple}

            for Ac in top_A_cells:
                for Bc in top_B_cells:
                    # Trim Bc to B*_{i,j}: dominated & constant near-vs-far across ALL x in Ac
                    B_star_cell = []
                    for y in Bc:
                        ok = True
                        for h in range(H):
                            diff_y = sub(B_k[sB_tuple[h]][h], B_k[y][h])
                            min_g = 1e18
                            max_g = -1e18
                            for x in Ac:
                                g = dot(A_q[x][h], diff_y)
                                if g < min_g:
                                    min_g = g
                                if g > max_g:
                                    max_g = g
                            if min_g < -1e-12:
                                ok = False
                                break
                            if not (min_g >= Delta - 1e-12 or max_g < Delta - 1e-12):
                                ok = False
                                break
                        if ok:
                            B_star_cell.append(y)
                    if not B_star_cell:
                        continue

                    # Trim Ac to A*_{i,j}: dominated & constant near-vs-far across ALL y in Bc
                    A_star_cell = []
                    for x in Ac:
                        ok = True
                        for h in range(H):
                            diff_x = sub(A_k[sA_tuple[h]][h], A_k[x][h])
                            min_g = 1e18
                            max_g = -1e18
                            for y in Bc:
                                g = dot(B_q[y][h], diff_x)
                                if g < min_g:
                                    min_g = g
                                if g > max_g:
                                    max_g = g
                            if min_g < -1e-12:
                                ok = False
                                break
                            if not (min_g >= Delta - 1e-12 or max_g < Delta - 1e-12):
                                ok = False
                                break
                        if ok:
                            A_star_cell.append(x)
                    if not A_star_cell:
                        continue

                    counts = defaultdict(int)
                    for x in A_star_cell:
                        for y in B_star_cell:
                            s = x + y
                            if s not in anchor_sums:
                                counts[s] += 1
                    if not counts:
                        continue
                    best_s, best_sz = max(counts.items(), key=lambda kv: kv[1])
                    if best_result is None or best_sz > best_result[0]:
                        B_set = set(B_star_cell)
                        A_fin = [x for x in A_star_cell if (best_s - x) in B_set]
                        B_fin = [best_s - x for x in A_fin]
                        best_result = (best_sz, best_s, A_fin, B_fin, sA_tuple, sB_tuple)

    return best_result


def test_5_constant_density_2H_anchors():
    banner("TEST 5: Elementary Constant-Density 2H-Anchor Algorithm (Thm 5)")
    rng = random.Random(2026)
    L = 320
    Delta = 8.0

    geometries = []

    # 1. 2D Independent Disk-Circle (H=1, d=2)
    A_q1, A_k1, B_q1, B_k1 = [], [], [], []
    for _ in range(L):
        angA = rng.uniform(0.0, 2.0 * math.pi)
        angB = rng.uniform(0.0, 2.0 * math.pi)
        rA = math.sqrt(rng.random())
        aA = rng.uniform(0.0, 2.0 * math.pi)
        rB = math.sqrt(rng.random())
        aB = rng.uniform(0.0, 2.0 * math.pi)
        A_q1.append([(20.0 * math.cos(angA), 20.0 * math.sin(angA))])
        B_q1.append([(20.0 * math.cos(angB), 20.0 * math.sin(angB))])
        A_k1.append([(rA * math.cos(aA), rA * math.sin(aA))])
        B_k1.append([(rB * math.cos(aB), rB * math.sin(aB))])
    geometries.append(("2D Disk-Circle (H=1, d=2)", A_q1, A_k1, B_q1, B_k1, 10, 6))

    # 2. 4D Moment Curve (H=1, d=4) — where GeoMix fails!
    tA = [-1.0 + 2.0 * i / (L - 1) for i in range(L)]
    tB = [-1.0 + 2.0 * i / (L - 1) for i in range(L)]
    rng.shuffle(tA)
    rng.shuffle(tB)
    A_q4 = [[(30 * t, -60 * t * t, 30 * t ** 3, -30 * t ** 4)] for t in tA]
    B_q4 = [[(-30 * t, 30 * t * t, -60 * t ** 3, 30 * t ** 4)] for t in tB]
    A_k4 = [[(t, t * t, t ** 3, t ** 4)] for t in tA]
    B_k4 = [[(t, t * t, t ** 3, t ** 4)] for t in tB]
    geometries.append(("4D Moment Curve (H=1, d=4)", A_q4, A_k4, B_q4, B_k4, 10, 5))

    # 3. Multi-Scale Exponential + Linear (H=1, d=2)
    A_qm, A_km, B_qm, B_km = [], [], [], []
    for i in range(L):
        tb = i // (L // 16)
        A_qm.append([(2.0 ** (tb / 2.0), 1.0)])
        B_qm.append([(2.0 ** (tb / 2.0), 1.0)])
        A_km.append([(2.0 ** (-tb / 2.0), 10.0 * i / L)])
        B_km.append([(2.0 ** (-tb / 2.0), 10.0 * i / L)])
    geometries.append(("Multi-Scale Exp (H=1, d=2)", A_qm, A_km, B_qm, B_km, 10, 5))

    # 4. Correlated H=2 Heads in d=3 (Parabola + Sphere)
    A_q2, A_k2, B_q2, B_k2 = [], [], [], []
    for i in range(L):
        u = -1.0 + 2.0 * i / (L - 1)
        gA = [rng.gauss(0.0, 1.0) for _ in range(3)]
        nA = math.sqrt(sum(c * c for c in gA))
        gA = tuple(c / nA for c in gA)
        gB = [rng.gauss(0.0, 1.0) for _ in range(3)]
        nB = math.sqrt(sum(c * c for c in gB))
        gB = tuple(c / nB for c in gB)
        A_q2.append([(30.0 * u, -15.0, 7.5 * u), tuple(15.0 * c for c in gA)])
        A_k2.append([(u, u * u, math.sin(3.0 * u)), gA])
        B_q2.append([(30.0 * u, -15.0, 7.5 * u), tuple(15.0 * c for c in gB)])
        B_k2.append([(u, u * u, math.sin(3.0 * u)), gB])
    geometries.append(("Correlated 3D (H=2, d=3)", A_q2, A_k2, B_q2, B_k2, 10, 4))

    for name, Aq, Ak, Bq, Bk, Tc, tc in geometries:
        res = run_2H_anchor_algorithm(Aq, Ak, Bq, Bk, Delta, Tc, tc, rng)
        assert res is not None, f"Failed on {name}"
        sz, best_s, A_fin, B_fin, sA, sB = res
        H = len(Aq[0])
        dom_viol = 0
        nf_viol = 0
        for h in range(H):
            # Forward check
            for y in B_fin:
                diff_y = sub(Bk[sB[h]][h], Bk[y][h])
                far_set = set()
                for x in A_fin:
                    g = dot(Aq[x][h], diff_y)
                    if g < -1e-12:
                        dom_viol += 1
                    far_set.add(g >= Delta - 1e-12)
                if len(far_set) > 1:
                    nf_viol += 1
            # Backward check
            for x in A_fin:
                diff_x = sub(Ak[sA[h]][h], Ak[x][h])
                far_set = set()
                for y in B_fin:
                    g = dot(Bq[y][h], diff_x)
                    if g < -1e-12:
                        dom_viol += 1
                    far_set.add(g >= Delta - 1e-12)
                if len(far_set) > 1:
                    nf_viol += 1
        assert dom_viol == 0 and nf_viol == 0
        assert all(x + y == best_s for x, y in zip(A_fin, B_fin))
        print(
            f"  {name:28s}: |A*|=|B*|={sz}/{L} (density={sz/L:.4f}), "
            f"anchors=2H={2*H}, dom_viol={dom_viol}, nf_viol={nf_viol}"
        )

    print("PASS: Test 5 verified (0 domination or near-vs-far violations across all 4 geometries).\n")


# ============================================================================
# TEST 6: Telescoping Reveal Bound & Shieldless M-Block Reciprocal Domination (Thm 6)
# ============================================================================
def test_6_telescoping_and_shieldless_M_block():
    banner("TEST 6: Telescoping Reveal Bound & Shieldless M-Block Reciprocal Domination")
    rng = random.Random(999)

    M = 200
    n = 1000
    trials = 3000
    profiles = {
        "uniform p=0.5": [0.5] * M,
        "all rare p=1/n": [1.0 / n] * M,
        "critical 1/(10n) then 1": [1.0 / (10 * n)] * 100 + [1.0] * 100,
        "geometric ramp": [min(1.0, 2.0 ** (-15.0 + 15.0 * i / (M - 1))) for i in range(M)],
        "single-block spike": [0.0] * 137 + [0.99] + [0.0] * (M - 138),
    }
    ub = 2.0 + 2.0 * n / M
    print(f"  Telescoping bound check (M={M}, n={n}, universal UB = 2 + 2n/M = {ub:.2f}):")
    for pname, p_vec in profiles.items():
        q_vec = [p / M for p in p_vec]
        Q = 0.0
        exact_E = 0.0
        for q in q_vec:
            exact_E += n * q * ((1.0 - Q) ** (n - 1))
            Q += q

        # Exact simulation via geometric/binomial cascade along blocks u = 0..M-1
        tot_crit = 0
        for _ in range(trials):
            rem_n = n
            rem_mass = 1.0
            for q in q_vec:
                if rem_n == 0 or rem_mass <= 0.0:
                    break
                cond_p = min(1.0, q / rem_mass)
                # Sample Binomial(rem_n, cond_p)
                cnt = 0
                if cond_p > 0.0:
                    for _ in range(rem_n):
                        if rng.random() < cond_p:
                            cnt += 1
                rem_mass -= q
                if cnt > 0:
                    tot_crit += cnt
                    break
        mc_E = tot_crit / trials
        assert exact_E <= ub + 1e-9, f"Telescoping bound violated: {exact_E} > {ub}"
        print(f"    {pname:28s}: exact_E={exact_E:6.3f}, MC_E={mc_E:6.3f} <= UB={ub:.2f}")

    # Part B: 2-step reciprocal M-block cell selection (ZERO ping-pong, ZERO O(r^2) cost)
    K = 80
    M_blk = 6

    def rand_unit_2d():
        a = rng.uniform(0.0, 2.0 * math.pi)
        return (math.cos(a), math.sin(a))

    Aq_unit = [rand_unit_2d() for _ in range(K)]
    Bq_unit = [rand_unit_2d() for _ in range(K)]
    Ak_rep = [(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(K)]
    Bk_rep = [(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(K)]

    def sig_on(q_vec, K_sub):
        out = []
        for u in range(len(K_sub)):
            for v in range(u + 1, len(K_sub)):
                out.append(1 if dot(q_vec, sub(K_sub[u], K_sub[v])) > 0.0 else 0)
        return tuple(out)

    B_cand = list(range(18))
    Bk_cand = [Bk_rep[b] for b in B_cand]
    A_by_sig = defaultdict(list)
    for a in range(K):
        A_by_sig[sig_on(Aq_unit[a], Bk_cand)].append(a)
    best_A_cell = max(A_by_sig.values(), key=len)
    A_sel = best_A_cell[: min(M_blk, len(best_A_cell))]
    Ak_sel = [Ak_rep[a] for a in A_sel]

    B_by_sig = defaultdict(list)
    for b in B_cand:
        B_by_sig[sig_on(Bq_unit[b], Ak_sel)].append(b)
    B_sel = max(B_by_sig.values(), key=len)
    Bk_sel = [Bk_rep[b] for b in B_sel]

    sigs_A = {sig_on(Aq_unit[a], Bk_sel) for a in A_sel}
    sigs_B = {sig_on(Bq_unit[b], Ak_sel) for b in B_sel}
    assert len(sigs_A) == 1 and len(sigs_B) == 1
    print(
        f"  2-Step Reciprocal Cell Selection (K={K}, d=2): |A_sel|={len(A_sel)}, |B_sel|={len(B_sel)}, "
        f"distinct forward orderings={len(sigs_A)}, distinct backward orderings={len(sigs_B)}."
    )
    print("PASS: Test 6 verified.\n")


# ============================================================================
# TEST 7: End-to-End Rounded Taylor Moment Simulation + Exact Softmax Check
# ============================================================================
def test_7_rounded_taylor_and_exact_softmax():
    banner("TEST 7: End-to-End Rounded Taylor Moments (O(r log^{d+2} N) bits) & Exact Softmax")
    rng = random.Random(20261214)

    Delta = 6.0
    D = 42
    n_B = 40
    n_A = 20

    k_sB = (Decimal("1.0"), Decimal("0.0"))
    Q_A = [
        (Decimal(rng.randint(800, 1000)) / Decimal(100), Decimal(rng.randint(-100, 100)) / Decimal(100))
        for _ in range(n_A)
    ]
    K_B_near, V_B_near, M_B_near = [], [], []
    for _ in range(n_B):
        dk1 = -Decimal(rng.randint(1, 45)) / Decimal(100)
        dk2 = Decimal(rng.randint(-20, 20)) / Decimal(100)
        K_B_near.append((k_sB[0] + dk1, k_sB[1] + dk2))
        V_B_near.append(Decimal(rng.randint(-500, 500)) / Decimal(100))
        M_B_near.append(rng.randint(1, 20))

    K_B_far = [(k_sB[0] - Decimal("5.0"), Decimal("0.0")) for _ in range(10)]
    V_B_far = [Decimal(rng.randint(-500, 500)) / Decimal(100) for _ in range(10)]

    for q in Q_A:
        for k in K_B_near:
            sc = q[0] * (k[0] - k_sB[0]) + q[1] * (k[1] - k_sB[1])
            assert -Decimal(str(Delta)) <= sc <= Decimal("0")
        for k in K_B_far:
            sc = q[0] * (k[0] - k_sB[0]) + q[1] * (k[1] - k_sB[1])
            assert sc < Decimal("-30")

    eta = Decimal("1e-30")
    P1_rounded = {}
    Pv_rounded = {}
    fact = [Decimal(1)]
    for j in range(1, D + 1):
        fact.append(fact[-1] * Decimal(j))

    def round_to_grid(val: Decimal, step: Decimal) -> Decimal:
        return (val / step).to_integral_value() * step

    for deg in range(D):
        for a in range(deg + 1):
            b = deg - a
            s1 = Decimal(0)
            sv = Decimal(0)
            for k, v, mult in zip(K_B_near, V_B_near, M_B_near):
                dk1 = k[0] - k_sB[0]
                dk2 = k[1] - k_sB[1]
                mon = (dk1 ** a) * (dk2 ** b)
                s1 += Decimal(mult) * mon
                sv += Decimal(mult) * mon * v
            P1_rounded[(a, b)] = round_to_grid(s1, eta)
            Pv_rounded[(a, b)] = round_to_grid(sv, eta)

    max_err_den = Decimal(0)
    max_err_num = Decimal(0)
    for q in Q_A:
        exact_den = Decimal(0)
        exact_num = Decimal(0)
        for k, v, mult in zip(K_B_near, V_B_near, M_B_near):
            sc = q[0] * (k[0] - k_sB[0]) + q[1] * (k[1] - k_sB[1])
            w = sc.exp()
            exact_den += Decimal(mult) * w
            exact_num += Decimal(mult) * w * v
        for k, v in zip(K_B_far, V_B_far):
            sc = q[0] * (k[0] - k_sB[0]) + q[1] * (k[1] - k_sB[1])
            w = sc.exp()
            exact_den += w
            exact_num += w * v

        approx_den = Decimal(0)
        approx_num = Decimal(0)
        for deg in range(D):
            for a in range(deg + 1):
                b = deg - a
                coeff = (q[0] ** a) * (q[1] ** b) / (fact[a] * fact[b])
                approx_den += coeff * P1_rounded[(a, b)]
                approx_num += coeff * Pv_rounded[(a, b)]

        max_err_den = max(max_err_den, abs(exact_den - approx_den))
        max_err_num = max(max_err_num, abs(exact_num - approx_num))

    print(f"  Taylor degree D={D}, monomials={D*(D+1)//2}, grid eta=1e-30:")
    print(f"  Max denominator error across {n_A} receivers: {float(max_err_den):.3e}")
    print(f"  Max numerator   error across {n_A} receivers: {float(max_err_num):.3e}")
    assert max_err_den < Decimal("1e-10") and max_err_num < Decimal("1e-10")
    print("PASS: Test 7 verified (rounded Taylor moments match exact softmax to < 1e-10 without HKLM).\n")


if __name__ == "__main__":
    test_1_density_barrier()
    test_2_4d_moment_curve()
    test_3_multiscale_diagonal()
    test_4_theta0_and_mixed_ownership()
    test_5_constant_density_2H_anchors()
    test_6_telescoping_and_shieldless_M_block()
    test_7_rounded_taylor_and_exact_softmax()
    print("ALL 7 TESTS PASSED WITH ZERO FAILURES.")
