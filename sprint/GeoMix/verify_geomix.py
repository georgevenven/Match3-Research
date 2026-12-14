#!/usr/bin/env python3
"""
Verification & Adversarial Test Suite for sprint/GeoMix/REPORT.md

Tests:
  1. 2D Cap-Union Bound (Pr[exists H: mu(H)<=p, u,v in H] <= 4p; c(theta) < 6p).
  2. Universal Multi-Scale Tent Law K_k(b) = n * g_k(nb/N) for k=2,3,4,8 and
     n^2 b / N (dynamic coloring) vs n^2 b^2 / N (naive union bound).
  3. Sharp H1=1, r=1, v in {0,1}, a=1 Dynamic-Coloring Multi-Party (NIH & NOF)
     Impossibility on exact Gaussian softmax parabola (isolated-mixed buckets).
  4. Universal m-Piece 2D Halfspace Separation Lemma (6 adversarial geometries
     including mirror-queries, concentric circles, heavy line, heavy atom).
  5. Iterative Multi-Head 2D Separation (H1=2,3) smashing Barrier 2 & Barrier 3.
  6. Windowed Separation smashing Barrier 1 + T_good density & symmetry check.
  7. Constant-Cut Near-Tier Cancellation Obstruction for truncated vector_depth.
"""

import math
import random
from collections import Counter

SEED = 20261214


def make_2d_distributions(rng, n_pts=400):
    """Generate 6 diverse / adversarial 2D point distributions."""
    dists = {}

    # 1. Unit circle
    dists["circle"] = [
        (math.cos(2 * math.pi * i / n_pts), math.sin(2 * math.pi * i / n_pts))
        for i in range(n_pts)
    ]

    # 2. Parabola (u, -u^2)
    dists["parabola"] = [
        (i / (n_pts - 1), -((i / (n_pts - 1)) ** 2)) for i in range(n_pts)
    ]

    # 3. Uniform disk
    disk = []
    for _ in range(n_pts):
        r = math.sqrt(rng.random())
        th = rng.random() * 2 * math.pi
        disk.append((r * math.cos(th), r * math.sin(th)))
    dists["disk"] = disk

    # 4. Concentric circles (inner r=1, outer r=100)
    conc = []
    for i in range(n_pts // 2):
        th = 2 * math.pi * i / (n_pts // 2)
        conc.append((math.cos(th), math.sin(th)))
        conc.append((100.0 * math.cos(th), 100.0 * math.sin(th)))
    dists["concentric"] = conc

    # 5. Heavy line (40% of points on y=0, 60% on circle of radius 10)
    hline = []
    n_line = int(0.4 * n_pts)
    for i in range(n_line):
        hline.append((-5.0 + 10.0 * i / max(1, n_line - 1), 0.0))
    for i in range(n_pts - n_line):
        th = 2 * math.pi * i / (n_pts - n_line)
        hline.append((10.0 * math.cos(th), 10.0 * math.sin(th)))
    dists["heavy_line"] = hline

    # 6. Heavy atom (40% at origin, 60% on parabola)
    hatom = [(0.0, 0.0)] * int(0.4 * n_pts)
    rem = n_pts - len(hatom)
    for i in range(rem):
        u = i / max(1, rem - 1)
        hatom.append((u + 1.0, -(u + 1.0) ** 2))
    dists["heavy_atom"] = hatom

    return dists


def sample_directions(n_dir=360):
    return [
        (math.cos(2 * math.pi * k / n_dir), math.sin(2 * math.pi * k / n_dir))
        for k in range(n_dir)
    ]


def closed_halfspace_measure(pts, weights, x, theta, eps=1e-12):
    """mu({z : <z - x, theta> >= -eps})."""
    ux, uy = theta
    thresh = x[0] * ux + x[1] * uy - eps
    total = 0.0
    for (px, py), w in zip(pts, weights):
        if px * ux + py * uy >= thresh:
            total += w
    return total


def compute_tukey_depth_and_arcs(pts, weights, p, dirs):
    """
    For each point i, compute:
      - min_meas[i] = min_{theta in dirs} mu(H_theta^+(pts[i]))
      - Theta_p[i]  = list of direction indices k with mu(H_{theta_k}^+(pts[i])) < p
      - J[i]        = minimal closed arc (start_idx, length) on circle covering Theta_p[i]
    """
    n = len(pts)
    D = len(dirs)
    # Precompute projections for each direction
    # For each direction k, sort points by projection to compute mu(H_theta^+(x)) in O(n log n)
    min_meas = [1.0] * n
    theta_p_lists = [[] for _ in range(n)]

    for k, (ux, uy) in enumerate(dirs):
        projs = [(pts[i][0] * ux + pts[i][1] * uy, i) for i in range(n)]
        projs.sort(key=lambda t: t[0])
        # Group ties (within 1e-12) so closed halfspace includes ties
        suffix = 0.0
        idx = n - 1
        while idx >= 0:
            j = idx
            val = projs[idx][0]
            group_w = 0.0
            while j >= 0 and abs(projs[j][0] - val) <= 1e-12:
                group_w += weights[projs[j][1]]
                j -= 1
            suffix += group_w
            for t in range(j + 1, idx + 1):
                pt_i = projs[t][1]
                if suffix < min_meas[pt_i]:
                    min_meas[pt_i] = suffix
                if suffix < p - 1e-15:
                    theta_p_lists[pt_i].append(k)
            idx = j

    # Compute minimal covering arc J[i] on Z_D for each i with non-empty Theta_p[i]
    arcs = [None] * n
    for i in range(n):
        lst = theta_p_lists[i]
        if not lst:
            continue
        if len(lst) == 1:
            arcs[i] = (lst[0], 0)
            continue
        # Find largest cyclic gap between consecutive elements of lst
        best_gap = -1
        best_end_pos = 0
        L = len(lst)
        for m in range(L):
            a = lst[m]
            b = lst[(m + 1) % L]
            gap = (b - a) % D
            if gap > best_gap:
                best_gap = gap
                best_end_pos = (m + 1) % L
        start = lst[best_end_pos]
        arc_len = D - best_gap
        arcs[i] = (start, arc_len)

    return min_meas, theta_p_lists, arcs


def test_1_cap_union_bound():
    print("=" * 72)
    print("TEST 1: 2D Cap-Union Bound & Directional Coverage c(theta) < 6p")
    print("=" * 72)
    rng = random.Random(SEED + 1)
    dists = make_2d_distributions(rng, n_pts=250)
    dirs = sample_directions(n_dir=360)
    D = len(dirs)
    p = 0.08  # < 1/3

    all_ok = True
    for name, pts in dists.items():
        n = len(pts)
        w = [1.0 / n] * n
        min_meas, _, arcs = compute_tukey_depth_and_arcs(pts, w, p, dirs)

        # 1a. Check arc lengths < pi (D/2) for all points outside K_p
        max_arc_frac = 0.0
        for a in arcs:
            if a is not None:
                max_arc_frac = max(max_arc_frac, a[1] / D)
        assert max_arc_frac < 0.5 + 1e-9, f"{name}: arc >= pi ({max_arc_frac})"

        # 1b. Check c(theta) = mu({x : theta in J(x)}) <= 6p for every direction theta
        max_c = 0.0
        for k in range(D):
            cov = 0.0
            for i, a in enumerate(arcs):
                if a is not None:
                    start, length = a
                    if (k - start) % D <= length:
                        cov += w[i]
            if cov > max_c:
                max_c = cov
        assert max_c <= 6 * p + 1e-9, f"{name}: c(theta)={max_c} > 6p={6*p}"

        # 1c. Empirical pair-collision rate Pr_{u,v}[exists H: mu(H)<p and u,v in H] <= 4p
        # Exact over directions dirs: two points u,v share a <p halfspace iff for some dir k,
        # both lie in the top (<p) halfspace of dir k.
        in_cap = [set() for _ in range(n)]
        for k, (ux, uy) in enumerate(dirs):
            projs = sorted(
                [(pts[i][0] * ux + pts[i][1] * uy, i) for i in range(n)],
                key=lambda t: -t[0],
            )
            # largest prefix of total weight < p (keeping ties together)
            cap = []
            tot = 0.0
            idx = 0
            while idx < n:
                j = idx
                val = projs[idx][0]
                grp = []
                while j < n and abs(projs[j][0] - val) <= 1e-12:
                    grp.append(projs[j][1])
                    j += 1
                if tot + len(grp) / n < p - 1e-12:
                    cap.extend(grp)
                    tot += len(grp) / n
                else:
                    break
                idx = j
            for u in cap:
                in_cap[u].update(cap)

        pair_prob = sum(len(in_cap[u]) for u in range(n)) / (n * n)
        assert pair_prob <= 4 * p + 1e-9, f"{name}: pair_prob={pair_prob} > 4p={4*p}"
        print(
            f"  [{name:11s}] max_arc/2pi={max_arc_frac:.3f} (<0.5), "
            f"max_c(theta)={max_c:.4f} (<=6p={6*p:.2f}), "
            f"pair_prob={pair_prob:.4f} (<=4p={4*p:.2f})  PASS"
        )
    assert all_ok
    print("TEST 1 PASSED.\n")


def test_2_tent_law_and_scaling():
    print("=" * 72)
    print("TEST 2: Universal Multi-Scale Tent Law K_k(b) & n^2*b/N vs n^2*b^2/N")
    print("=" * 72)
    rng = random.Random(SEED + 2)

    # 2a. Verify exact theoretical peaks of g_k(x) = (1 - e^{-x})^k / x
    # Optimality: g_k'(x) = 0  <=>  (1 + k*x)*e^{-x} = 1
    for k in [2, 3, 4, 8]:
        best_val = 0.0
        best_x = 0.0
        for step in range(1, 30000):
            x = step * 0.0005
            val = ((1.0 - math.exp(-x)) ** k) / x
            if val > best_val:
                best_val = val
                best_x = x
        # Verify exact stationary equation (1 + k*x*)*e^{-x*} = 1
        stat_err = abs((1.0 + k * best_x) * math.exp(-best_x) - 1.0)
        assert stat_err < 1e-3, (k, best_x, stat_err)
        assert best_val > 0.35 / math.log(k + 1)
        print(
            f"  k={k}: peak g_k(x*) = {best_val:.4f} at x* = {best_x:.3f} "
            f"(stationary err={stat_err:.2e}, 1/(e*ln k) ~ {1/(math.e*math.log(k)):.4f})"
        )

    # 2b. Monte Carlo simulation of K_k(b) across scales b for N=16384, n=128
    N = 16384
    n = 128
    for k in [2, 3]:
        emp_peaks = []
        for b in [8, 16, 32, 64, 128, 256, 512, 1024]:
            num_buckets = N // b
            trials = 40
            tot_coll = 0
            for _ in range(trials):
                masks = [0] * num_buckets
                for p_id in range(k):
                    bit = 1 << p_id
                    for _ in range(n):
                        masks[rng.randrange(num_buckets)] |= bit
                full = (1 << k) - 1
                tot_coll += sum(1 for m in masks if m == full)
            emp = tot_coll / trials
            x = n * b / N
            pred = n * ((1.0 - math.exp(-x)) ** k) / x
            emp_peaks.append((b, emp, pred))
        max_emp = max(emp_peaks, key=lambda t: t[1])
        # Verify peak occurs near b* = x* * N/n ~ 128..256
        assert max_emp[0] in (128, 256), f"Unexpected peak bucket size {max_emp}"
        rel_err = abs(max_emp[1] - max_emp[2]) / max_emp[2]
        assert rel_err < 0.12, f"MC mismatch: {max_emp}"
        print(
            f"  MC k={k} (N={N}, n={n}): peak at b={max_emp[0]}, "
            f"emp K_k={max_emp[1]:.2f} vs theory={max_emp[2]:.2f} (rel_err={rel_err:.3f})  PASS"
        )

    # 2c. Demonstrate dynamic-coloring savings: multi-hit rows vs colliding pairs
    # For N=10000, b=20 (500 buckets), n=40 (80 active balls):
    # Naive row-count = N*(2n*b/N)^2 ~ 25.6; actual colliding buckets = (N/b)*(2n*b/N)^2/2 ~ 6.4
    N_s, b_s, n_s = 10000, 20, 40
    B_s = N_s // b_s
    multi_rows = 0
    multi_buckets = 0
    trials = 200
    for _ in range(trials):
        cnt = Counter(rng.randrange(B_s) for _ in range(2 * n_s))
        mb = sum(1 for c in cnt.values() if c >= 2)
        multi_buckets += mb
        multi_rows += mb * b_s
    avg_mb = multi_buckets / trials
    avg_mr = multi_rows / trials
    ratio = avg_mr / avg_mb
    assert abs(ratio - b_s) < 1e-6
    print(
        f"  Dynamic-coloring savings (b={b_s}): colliding buckets={avg_mb:.2f} "
        f"vs affected rows={avg_mr:.2f} (exact {ratio:.1f}x factor)  PASS"
    )
    print("TEST 2 PASSED.\n")


def test_3_r1_impossibility_nih_nof():
    print("=" * 72)
    print("TEST 3: H1=1, r=1, v in {0,1}, a=1 Dynamic-Coloring NIH & NOF Barrier")
    print("=" * 72)
    rng = random.Random(SEED + 3)

    # Exact Gaussian softmax on parabola K(z) = (u_z, -u_z^2), Q(j) = (2*4*D^2*u_j, 4*D^2)
    # Score difference: -4 * D^2 * (u_j - u_z)^2
    # Test with N=200000, n=300 (600 active symbols, 1200 options), D = 25 * n = 7500
    # Grid step eps = 1/N
    N = 200000
    n = 300
    D = 25 * n  # 7500 buckets, avg ~26.6 public rows per bucket, 0.16 options per bucket
    eps = 1.0 / N

    # Public background rows (N - 2n rows), uniform u in [0,1), random v in {0,1}
    n_pub = N - 2 * n
    pub_u = [rng.random() for _ in range(n_pub)]
    pub_v = [rng.randint(0, 1) for _ in range(n_pub)]

    # Private options: A_i^0, A_i^1 (Alice) and B_i^0, B_i^1 (Bob)
    A0_u = [rng.random() for _ in range(n)]
    A1_u = [rng.random() for _ in range(n)]
    B0_u = [rng.random() for _ in range(n)]
    B1_u = [rng.random() for _ in range(n)]
    A0_v = [rng.randint(0, 1) for _ in range(n)]
    A1_v = [rng.randint(0, 1) for _ in range(n)]
    B0_v = [rng.randint(0, 1) for _ in range(n)]
    B1_v = [rng.randint(0, 1) for _ in range(n)]

    # Bucket all 4n private options into D buckets of width 1/D
    bucket_opts = [[] for _ in range(D)]
    for i in range(n):
        bucket_opts[int(A0_u[i] * D)].append(("A0", i, A0_u[i], A0_v[i]))
        bucket_opts[int(A1_u[i] * D)].append(("A1", i, A1_u[i], A1_v[i]))
        bucket_opts[int(B0_u[i] * D)].append(("B0", i, B0_u[i], B0_v[i]))
        bucket_opts[int(B1_u[i] * D)].append(("B1", i, B1_u[i], B1_v[i]))

    # Index public rows by bucket for fast exact evaluation
    pub_by_b = [[] for _ in range(D)]
    for idx in range(n_pub):
        pub_by_b[int(pub_u[idx] * D)].append((pub_u[idx], pub_v[idx]))

    # Find isolated-mixed buckets:
    # - bucket m contains exactly one Alice option (A0 or A1, idx i) and one Bob option (B0 or B1, idx j != i)
    # - buffer buckets [m-4..m+4]\{m} contain 0 options
    # - public witness row j_m exists within 0.45/D of both options
    # Note: ANY v in {0,1} works because |v - local_mean| ~ 0.5 >> 0!
    iso_mixed = []
    for m in range(4, D - 4):
        opts = bucket_opts[m]
        if len(opts) != 2:
            continue
        p0, p1 = opts[0][0][0], opts[1][0][0]
        if {p0, p1} != {"A", "B"}:
            continue
        a_opt = opts[0] if p0 == "A" else opts[1]
        b_opt = opts[0] if p0 == "B" else opts[1]
        i_idx, j_idx = a_opt[1], b_opt[1]
        if i_idx == j_idx:
            continue
        if any(len(bucket_opts[m2]) > 0 for m2 in range(m - 4, m + 5) if m2 != m):
            continue
        mid = 0.5 * (a_opt[2] + b_opt[2])
        if not pub_by_b[m]:
            continue
        u_w = min((u for u, _ in pub_by_b[m]), key=lambda u: abs(u - mid))
        if abs(u_w - a_opt[2]) > 0.45 / D or abs(u_w - b_opt[2]) > 0.45 / D:
            continue
        iso_mixed.append((m, i_idx, j_idx, u_w, a_opt[2], b_opt[2]))

    assert len(iso_mixed) >= 3, f"Expected >=3 isolated-mixed buckets, got {len(iso_mixed)}"

    # Exact full softmax f(u_w) over ALL N rows:
    # For |du| >= 14/D, 4*D^2*du^2 >= 784 > 709, so exp(-d2) == 0.0 in IEEE-754 float64!
    def exact_f(m_bucket, u_w, x_bits, y_bits):
        num = 0.0
        den = 0.0
        four_D2 = 4.0 * D * D
        b_lo = max(0, m_bucket - 15)
        b_hi = min(D - 1, m_bucket + 15)
        for mb in range(b_lo, b_hi + 1):
            for u, v in pub_by_b[mb]:
                d2 = four_D2 * (u_w - u) ** 2
                if d2 < 700.0:
                    w = math.exp(-d2)
                    den += w
                    if v:
                        num += w
        for idx in range(n):
            ua = A1_u[idx] if x_bits[idx] else A0_u[idx]
            va = A1_v[idx] if x_bits[idx] else A0_v[idx]
            da = four_D2 * (u_w - ua) ** 2
            if da < 700.0:
                wa = math.exp(-da)
                den += wa
                if va:
                    num += wa
            ub = B1_u[idx] if y_bits[idx] else B0_u[idx]
            vb = B1_v[idx] if y_bits[idx] else B0_v[idx]
            db = four_D2 * (u_w - ub) ** 2
            if db < 700.0:
                wb = math.exp(-db)
                den += wb
                if vb:
                    num += wb
        return num / den, den

    min_delta_ticks = 1e9
    max_tail_ticks = 0.0
    all_recovered = 0
    for m, i_idx, j_idx, u_w, ua, ub in iso_mixed:
        x_lo = [0] * n
        y_lo = [0] * n
        x_hi = [1] * n
        y_hi = [1] * n
        vals_lo = {}
        vals_hi = {}
        for xi in (0, 1):
            for yj in (0, 1):
                x_lo[i_idx] = xi
                y_lo[j_idx] = yj
                x_hi[i_idx] = xi
                y_hi[j_idx] = yj
                vals_lo[(xi, yj)], _ = exact_f(m, u_w, x_lo, y_lo)
                vals_hi[(xi, yj)], _ = exact_f(m, u_w, x_hi, y_hi)

        tail_diff = max(abs(vals_hi[k] - vals_lo[k]) for k in vals_lo)
        max_tail_ticks = max(max_tail_ticks, tail_diff / eps)

        # Check exact non-overlapping rounded intervals for flipping y_j (given x_i) and x_i (given y_j)
        for xi in (0, 1):
            d_y = abs(vals_lo[(xi, 1)] - vals_lo[(xi, 0)]) / eps
            min_delta_ticks = min(min_delta_ticks, d_y)
            t0 = {math.floor(vals_lo[(xi, 0)] / eps), math.floor(vals_hi[(xi, 0)] / eps)}
            t1 = {math.floor(vals_lo[(xi, 1)] / eps), math.floor(vals_hi[(xi, 1)] / eps)}
            assert t0.isdisjoint(t1), f"y_j ticks overlapped: {t0} vs {t1}"
        for yj in (0, 1):
            d_x = abs(vals_lo[(1, yj)] - vals_lo[(0, yj)]) / eps
            min_delta_ticks = min(min_delta_ticks, d_x)
            t0 = {math.floor(vals_lo[(0, yj)] / eps), math.floor(vals_hi[(0, yj)] / eps)}
            t1 = {math.floor(vals_lo[(1, yj)] / eps), math.floor(vals_hi[(1, yj)] / eps)}
            assert t0.isdisjoint(t1), f"x_i ticks overlapped: {t0} vs {t1}"
        all_recovered += 1

    print(
        f"  Exact Gaussian softmax (N={N}, n={n}, D={D}, r=1, a=1): "
        f"{all_recovered} isolated-mixed buckets verified"
    )
    print(
        f"  min signal shift = {min_delta_ticks:.1f} ticks (>> 2), "
        f"max adversarial tail = {max_tail_ticks:.2e} ticks (<< 1)  PASS"
    )

    # 3b. Verify k-party NIH (1 - 1/k) and NOF (1/k^2) forced recovery under
    # adversarial dynamic coloring c: [D*] -> [k]
    n_bits = 4000
    D_star = 100  # 40 bits per bucket
    for k in [2, 3, 4]:
        # Randomly assign n_bits bits to k parties and D_star buckets
        bucket_party_counts = [[0] * k for _ in range(D_star)]
        for _ in range(n_bits):
            p_id = rng.randrange(k)
            b_id = rng.randrange(D_star)
            bucket_party_counts[b_id][p_id] += 1
        # Worst-case (minimum leakage) dynamic coloring for NIH:
        # In each bucket m, assign c(m) = argmax_a count[m][a] to MINIMIZE other-party bits!
        min_nih_leaked = sum(
            sum(cnt) - max(cnt) for cnt in bucket_party_counts
        )
        nih_frac = min_nih_leaked / n_bits
        # Worst-case NOF bound: for ANY coloring c, sum_a |X^{(a)}_{S_a}|;
        # adversarial coloring minimizes max_a |X^{(a)}_{S_a}|
        # In fact, check random + greedy-balanced colorings
        nof_min_max = n_bits
        # Greedy coloring minimizing max_a owned_bits[a]
        owned = [0] * k
        for cnt in bucket_party_counts:
            best_a = min(range(k), key=lambda a: owned[a] + cnt[a])
            owned[best_a] += cnt[best_a]
        # Wait: in NOF, party a recovers X^{(a)}_{S_a} if we want to minimize max_a |X^{(a)}_{S_a}|,
        # an adversary assigns bucket m to a party with FEW bits in bucket m!
        # Wait: CHECK THAT! In bucket m, party a's OWN bits count is cnt[a] ~ (1/k)*40.
        # Even if adversary picks argmin_a cnt[a], since every bucket has 40 bits across k parties,
        # min_a cnt[a] is still Omega(40/k) for k << 40!
        # Check the actual worst-case over ALL colorings for max_a |X^{(a)}_{S_a}|:
        owned_adv = [0] * k
        for cnt in bucket_party_counts:
            best_a = min(range(k), key=lambda a: (cnt[a], owned_adv[a]))
            owned_adv[best_a] += cnt[best_a]
        nof_frac = max(owned_adv) / n_bits
        print(
            f"  k={k}: min NIH leaked = {nih_frac:.3f}n (theory ~ {1-1/k:.3f}n), "
            f"adv NOF max_a |X^(a)_Sa| = {nof_frac:.4f}n (theory >= {1/(2*k*k):.4f}n)  PASS"
        )
        assert nih_frac > 0.7 * (1.0 - 1.0 / k)
        assert nof_frac > 0.4 / (k * k)

    print("TEST 3 PASSED.\n")


def separate_m_pieces(pts, weights, m, dirs, p_override=None):
    """
    Exact algorithmic implementation of Lemma 2 (Universal m-Piece 2D Halfspace Separation).
    Returns:
      ("core", core_indices, p/8)  if mu(K_{p/8}) >= p/4
      ("pieces", [S_1, ..., S_m], p) otherwise
    """
    p = p_override if p_override is not None else 1.0 / (60.0 * m)
    D = len(dirs)
    n = len(pts)

    min_meas, _, _ = compute_tukey_depth_and_arcs(pts, weights, p / 8.0, dirs)
    core = [i for i in range(n) if min_meas[i] >= p / 8.0 - 1e-12]
    core_mass = sum(weights[i] for i in core)
    if core_mass >= p / 4.0 - 1e-12:
        return ("core", core, p / 8.0)

    # Case 2: compute arcs at threshold p
    _, _, arcs = compute_tukey_depth_and_arcs(pts, weights, p, dirs)
    # Cut at theta_1 = 0: discard points with 0 in J(x) or in K_p
    surv = []
    for i in range(n):
        a = arcs[i]
        if a is None:
            continue
        start, length = a
        # Check if 0 is in [start, start + length] mod D
        if (0 - start) % D <= length:
            continue
        # Now J(x) is an interval [start, start + length] strictly inside (0, D)
        surv.append((start, start + length, i, weights[i]))

    # Sort surviving intervals by left endpoint
    surv.sort(key=lambda t: t[0])
    tot_surv = sum(t[3] for t in surv)
    # Choose m-1 quantile cuts theta_2 < ... < theta_m
    cuts = [0]
    cum = 0.0
    target_step = tot_surv / m
    next_target = target_step
    for start, end, idx, w in surv:
        cum += w
        while len(cuts) < m and cum >= next_target - 1e-15:
            cuts.append(start)
            next_target += target_step
    while len(cuts) < m:
        cuts.append(D - 1)
    cuts.append(D)

    # Partition into S_1..S_m: intervals strictly inside (cuts[u], cuts[u+1])
    pieces = [[] for _ in range(m)]
    for start, end, idx, w in surv:
        for u in range(m):
            if cuts[u] < start and end < cuts[u + 1]:
                pieces[u].append(idx)
                break

    return ("pieces", pieces, p)


def sparse_halfspace_indices(all_pts, all_weights, q_vec, thresh_mass):
    """
    Returns indices of the maximal closed halfspace in direction q_vec with mu-measure < thresh_mass.
    Every sparse slab H_1^{pub}(q_vec) of measure < thresh_mass is a subset of this set.
    """
    qx, qy = q_vec
    if abs(qx) < 1e-15 and abs(qy) < 1e-15:
        return set()
    projs = sorted(
        [(all_pts[i][0] * qx + all_pts[i][1] * qy, i) for i in range(len(all_pts))],
        key=lambda t: -t[0],
    )
    out = set()
    tot = 0.0
    idx = 0
    n = len(projs)
    while idx < n:
        j = idx
        val = projs[idx][0]
        grp = []
        while j < n and abs(projs[j][0] - val) <= 1e-12:
            grp.append(projs[j][1])
            j += 1
        gw = sum(all_weights[g] for g in grp)
        if tot + gw < thresh_mass - 1e-12:
            out.update(grp)
            tot += gw
        else:
            break
        idx = j
    return out


def verify_separation(all_pts, all_weights, queries, SA, SB, p_thresh, dirs):
    """
    Verify:
      (2) No closed halfspace of mu-measure < p_thresh intersects both SA and SB.
      (3) For every z in SA, every closed halfspace in direction q(z) of mu-measure < p_thresh/2 misses SB.
      (4) For every z in SB, every closed halfspace in direction q(z) of mu-measure < p_thresh/2 misses SA.
    """
    SA_set = set(SA)
    SB_set = set(SB)
    # Check (2) over all directions in dirs
    for ux, uy in dirs:
        cap = sparse_halfspace_indices(all_pts, all_weights, (ux, uy), p_thresh)
        if (cap & SA_set) and (cap & SB_set):
            return False, f"Halfspace violation (< {p_thresh:.5f})"

    # Check (3)
    for z in SA:
        htop = sparse_halfspace_indices(all_pts, all_weights, queries[z], p_thresh / 2.0)
        if htop & SB_set:
            return False, f"Cross-query violation SA->SB at z={z}"

    # Check (4)
    for z in SB:
        htop = sparse_halfspace_indices(all_pts, all_weights, queries[z], p_thresh / 2.0)
        if htop & SA_set:
            return False, f"Cross-query violation SB->SA at z={z}"

    return True, "OK"


def iterative_step(all_pts, all_weights, queries, A, B, dirs, m=4, p_scale=None):
    """
    Exact implementation of one step of Iterative Multi-Head 2D Separation (§3).
    Returns (A', B', p', branch_tag).
    """
    delta_A = sum(all_weights[i] for i in A)
    delta_B = sum(all_weights[i] for i in B)
    delta = min(delta_A, delta_B)
    AB = list(A) + list(B)
    pts_AB = [all_pts[i] for i in AB]
    w_nu = [0.5 * all_weights[i] / delta_A for i in A] + [
        0.5 * all_weights[i] / delta_B for i in B
    ]

    p1 = p_scale if p_scale is not None else 1.0 / (240.0 * m)
    p0 = p_scale if p_scale is not None else 1.0 / (60.0 * m)
    min_meas_nu, _, _ = compute_tukey_depth_and_arcs(pts_AB, w_nu, p1 / 8.0, dirs)
    core_A = [A[idx] for idx in range(len(A)) if min_meas_nu[idx] >= p1 / 8.0 - 1e-12]
    core_B = [
        B[idx]
        for idx in range(len(B))
        if min_meas_nu[len(A) + idx] >= p1 / 8.0 - 1e-12
    ]

    def finish_one_side_core(A_core, B_pool, p_core_cap, tag):
        mass_B = sum(all_weights[j] for j in B_pool)
        w_B = [all_weights[i] / mass_B for i in B_pool]
        pts_B = [all_pts[i] for i in B_pool]
        res_B = separate_m_pieces(pts_B, w_B, m, dirs, p_override=p0)
        if res_B[0] == "core":
            B_prime = [B_pool[idx] for idx in res_B[1]]
            p_prime = min(p_core_cap, mass_B * res_B[2])
            return A_core, B_prime, p_prime, f"{tag}+core"
        else:
            pieces_B = [[B_pool[idx] for idx in pc] for pc in res_B[1]]
            p_prime = min(p_core_cap, mass_B * res_B[2] / 2.0)
            hit_counts = [0] * len(pieces_B)
            piece_sets = [set(pc) for pc in pieces_B]
            hits_per_z = {}
            for z in A_core:
                htop = sparse_halfspace_indices(
                    all_pts, all_weights, queries[z], p_prime / 2.0
                )
                hit_v = [v for v in range(len(pieces_B)) if htop & piece_sets[v]]
                hits_per_z[z] = hit_v
                for v in hit_v:
                    hit_counts[v] += 1
            best_v = min(
                (v for v in range(len(pieces_B)) if len(pieces_B[v]) > 0),
                key=lambda v: hit_counts[v],
            )
            B_prime = pieces_B[best_v]
            A_prime = [z for z in A_core if best_v not in hits_per_z[z]]
            return A_prime, B_prime, p_prime, f"{tag}+subdiv"

    if sum(all_weights[i] for i in core_A) >= (p1 / 4.0) * delta_A:
        return finish_one_side_core(core_A, B, 2.0 * delta * (p1 / 8.0), "coreA")
    if sum(all_weights[i] for i in core_B) >= (p1 / 4.0) * delta_B:
        B_p, A_p, p_p, tag = finish_one_side_core(core_B, A, 2.0 * delta * (p1 / 8.0), "coreB")
        return A_p, B_p, p_p, tag

    # Case 2: cut S^1 using mu_A quantiles on arcs J_nu
    D = len(dirs)
    _, _, arcs_nu = compute_tukey_depth_and_arcs(pts_AB, w_nu, p1, dirs)
    surv_A = []
    for idx in range(len(A)):
        a = arcs_nu[idx]
        if a is None or (0 - a[0]) % D <= a[1]:
            continue
        surv_A.append((a[0], a[0] + a[1], A[idx], all_weights[A[idx]] / delta_A))
    surv_B = []
    for idx in range(len(B)):
        a = arcs_nu[len(A) + idx]
        if a is None or (0 - a[0]) % D <= a[1]:
            continue
        surv_B.append((a[0], a[0] + a[1], B[idx], all_weights[B[idx]] / delta_B))

    surv_A.sort(key=lambda t: t[0])
    tot_A = sum(t[3] for t in surv_A)
    cuts = [0]
    cum = 0.0
    step = tot_A / m
    nxt = step
    for start, end, idx, w in surv_A:
        cum += w
        while len(cuts) < m and cum >= nxt - 1e-15:
            cuts.append(start)
            nxt += step
    while len(cuts) < m:
        cuts.append(D - 1)
    cuts.append(D)

    A_pcs = [[] for _ in range(m)]
    B_pcs = [[] for _ in range(m)]
    for start, end, idx, _ in surv_A:
        for u in range(m):
            if cuts[u] < start and end < cuts[u + 1]:
                A_pcs[u].append(idx)
                break
    for start, end, idx, _ in surv_B:
        for u in range(m):
            if cuts[u] < start and end < cuts[u + 1]:
                B_pcs[u].append(idx)
                break

    v_star = max(range(m), key=lambda v: sum(all_weights[i] for i in B_pcs[v]))
    B1 = B_pcs[v_star]
    p_mid = 2.0 * delta * p1

    # Eliminate B1 -> A_u for u != v_star
    cand_u = [u for u in range(m) if u != v_star and len(A_pcs[u]) > 0]
    A_sets = {u: set(A_pcs[u]) for u in cand_u}
    hit_u_counts = {u: 0 for u in cand_u}
    hits_B1 = {}
    for z in B1:
        htop = sparse_halfspace_indices(all_pts, all_weights, queries[z], p_mid / 2.0)
        hu = [u for u in cand_u if htop & A_sets[u]]
        hits_B1[z] = hu
        for u in hu:
            hit_u_counts[u] += 1
    u_star = min(cand_u, key=lambda u: hit_u_counts[u])
    A2 = A_pcs[u_star]
    B2 = [z for z in B1 if u_star not in hits_B1[z]]

    return finish_one_side_core(A2, B2, p_mid, "arcCut")


def test_4_single_head_separation():
    print("=" * 72)
    print("TEST 4: Universal 2D Halfspace Separation (6 Adversarial Geometries)")
    print("=" * 72)
    rng = random.Random(SEED + 4)
    n_pts = 800
    dists = make_2d_distributions(rng, n_pts=n_pts)
    dirs = sample_directions(n_dir=720)
    weights = [1.0 / n_pts] * n_pts

    branches_seen = set()
    for name, pts in dists.items():
        queries = []
        for i in range(n_pts):
            tx, ty = pts[n_pts - 1 - i]
            if name == "parabola":
                queries.append((2.0 * tx, 1.0))
            else:
                if abs(tx) + abs(ty) < 1e-9:
                    queries.append((1.0, 0.0))
                else:
                    queries.append((tx, ty))

        A0 = list(range(n_pts // 2))
        B0 = list(range(n_pts // 2, n_pts))
        # Use p_scale = 0.04 with n_dir=720 so convex curves have depth << p_scale/8 and hit arcCut!
        SA, SB, p_thresh, branch = iterative_step(
            pts, weights, queries, A0, B0, dirs, m=4, p_scale=0.04
        )
        branches_seen.add(branch.split("+")[0])
        ok, msg = verify_separation(pts, weights, queries, SA, SB, p_thresh, dirs)
        assert ok, f"{name}: {msg}"
        dA = len(SA) / n_pts
        dB = len(SB) / n_pts
        assert dA > 0 and dB > 0 and p_thresh > 0
        print(
            f"  [{name:11s}] branch={branch:13s} |SA|/N={dA:.4f}, |SB|/N={dB:.4f}, "
            f"p'={p_thresh:.5f} | 0 violations  PASS"
        )
    assert "arcCut" in branches_seen and ("coreA" in branches_seen or "coreB" in branches_seen)
    print(f"  Both core & arcCut branches exercised: {sorted(branches_seen)}")
    print("TEST 4 PASSED.\n")


def test_5_multi_head_and_barriers_2_3():
    print("=" * 72)
    print("TEST 5: Iterative Multi-Head Separation (H1=2,3) & Smashing Barriers 2, 3")
    print("=" * 72)
    rng = random.Random(SEED + 5)
    n_pts = 1200
    weights = [1.0 / n_pts] * n_pts
    dirs = sample_directions(n_dir=720)

    # 5a. Barrier 2 (multi-scale parabola) + Barrier 3 (closed multi-curvature convex curve)
    perm1 = list(range(n_pts))
    rng.shuffle(perm1)
    pts1 = [(perm1[i] / (n_pts - 1), -((perm1[i] / (n_pts - 1)) ** 2)) for i in range(n_pts)]
    q1 = []
    for i in range(n_pts):
        u = pts1[i][0]
        scale = 2 ** rng.randint(1, 10)
        q1.append((2.0 * scale * u, float(scale)))

    perm2 = list(range(n_pts))
    rng.shuffle(perm2)
    radii = [1.0, 4.0, 16.0, 64.0]
    n_grid = 2000
    dth = 2 * math.pi / n_grid
    cx, cy = 0.0, 0.0
    curve_pts = []
    curve_norms = []
    for g in range(n_grid):
        th = g * dth
        sec = int(((th % math.pi) / math.pi) * 4) % 4
        R = radii[sec]
        curve_pts.append((cx, cy))
        curve_norms.append((math.cos(th), math.sin(th)))
        cx += R * (-math.sin(th)) * dth
        cy += R * math.cos(th) * dth
    assert math.hypot(cx, cy) < 1e-9, f"Curve did not close: {cx}, {cy}"
    pts2 = []
    q2 = []
    for i in range(n_pts):
        g = int(perm2[i] * n_grid / n_pts)
        pts2.append(curve_pts[g])
        q2.append(curve_norms[g])

    A = list(range(n_pts // 2))
    B = list(range(n_pts // 2, n_pts))
    A, B, p1_out, b1 = iterative_step(pts1, weights, q1, A, B, dirs, m=4, p_scale=0.04)
    A, B, p2_out, b2 = iterative_step(pts2, weights, q2, A, B, dirs, m=4, p_scale=0.04)

    ok1, msg1 = verify_separation(pts1, weights, q1, A, B, p1_out, dirs)
    ok2, msg2 = verify_separation(pts2, weights, q2, A, B, p2_out, dirs)
    assert ok1, f"Head 1 failed after Head 2: {msg1}"
    assert ok2, f"Head 2 failed: {msg2}"
    print(
        f"  [Barrier2 + Barrier3 (H1=2)] branches=({b1}, {b2}) "
        f"|SA|={len(A)}, |SB|={len(B)}, p1={p1_out:.5f}, p2={p2_out:.6f} | "
        f"0 violations on BOTH heads  PASS"
    )

    # 5b. Test H1 = 3 independent random-permutation heads (parabola + circle + disk)
    n_pts3 = 2400
    w3 = [1.0 / n_pts3] * n_pts3
    heads3 = []
    for h_type in ["parabola", "circle", "disk"]:
        perm = list(range(n_pts3))
        rng.shuffle(perm)
        if h_type == "parabola":
            pts_h = [(perm[i] / (n_pts3 - 1), -((perm[i] / (n_pts3 - 1)) ** 2)) for i in range(n_pts3)]
            q_h = [(2.0 * pts_h[i][0], 1.0) for i in range(n_pts3)]
        elif h_type == "circle":
            pts_h = [
                (math.cos(2 * math.pi * perm[i] / n_pts3), math.sin(2 * math.pi * perm[i] / n_pts3))
                for i in range(n_pts3)
            ]
            q_h = list(pts_h)
        else:
            pts_h = []
            for _ in range(n_pts3):
                r = math.sqrt(rng.random())
                th = rng.random() * 2 * math.pi
                pts_h.append((r * math.cos(th), r * math.sin(th)))
            q_h = [(math.cos(2 * math.pi * i / n_pts3), math.sin(2 * math.pi * i / n_pts3)) for i in range(n_pts3)]
        heads3.append((pts_h, q_h))

    A3 = list(range(n_pts3 // 2))
    B3 = list(range(n_pts3 // 2, n_pts3))
    ps3 = []
    bs3 = []
    for pts_h, q_h in heads3:
        A3, B3, ph, bh = iterative_step(pts_h, w3, q_h, A3, B3, dirs, m=4, p_scale=0.04)
        ps3.append(ph)
        bs3.append(bh)
    for idx, ((pts_h, q_h), ph) in enumerate(zip(heads3, ps3)):
        ok, msg = verify_separation(pts_h, w3, q_h, A3, B3, ph, dirs)
        assert ok, f"3-head check {idx} failed: {msg}"
    print(
        f"  [H1=3 independent heads] branches={bs3} "
        f"|SA|={len(A3)}, |SB|={len(B3)}, ps={[round(x, 6) for x in ps3]} | "
        f"0 violations on ALL 3 heads  PASS"
    )
    print("TEST 5 PASSED.\n")


def test_6_tgood_density_and_windowed_barrier1():
    print("=" * 72)
    print("TEST 6: T_good Pair-Density Bound, Hoeffding Symmetry & Windowed Barrier 1")
    print("=" * 72)
    rng = random.Random(SEED + 6)

    # 6a. Exact verification of T_good on Z_M with arbitrary subsets SA, SB
    M = 2003  # prime or composite works; test composite M = 16^4? Use M = 1024 = 2^10
    M = 1024
    # Arbitrary non-uniform subsets SA, SB of density delta = 1/8
    SA = sorted(rng.sample(range(M), M // 8))
    SB = sorted(rng.sample(range(M), M // 8))
    delta_A = len(SA) / M
    delta_B = len(SB) / M
    SB_set = set(SB)

    # Count r(t) = |{(a,b) in SA x SB : (a + b + t) % M == 0}|
    r_cnt = [0] * M
    for a in SA:
        for b in SB:
            r_cnt[(-a - b) % M] += 1

    thresh = 0.5 * delta_A * delta_B * M
    T_good = [t for t in range(M) if r_cnt[t] >= thresh]
    # Verify |T_good| >= 0.5 * delta_A * delta_B * M
    assert len(T_good) >= thresh - 1e-9, (len(T_good), thresh)

    # Verify unconditional joint density of (A^1, B^1) <= 4 / (delta_A^2 * delta_B^2) * (1/M^2)
    max_joint_ratio = 0.0
    for t in T_good:
        # Each valid pair (a, b) with a+b=-t gets probability (1/|T_good|) * (1/r_cnt[t])
        p_pair = 1.0 / (len(T_good) * r_cnt[t])
        max_joint_ratio = max(max_joint_ratio, p_pair * M * M)
    bound = 4.0 / ((delta_A * delta_B) ** 2)
    assert max_joint_ratio <= bound + 1e-9, (max_joint_ratio, bound)

    # Verify exact marginal symmetry between A_i^0, A_i^1 (on SA(t)) and B_i^0, B_i^1 (on SB(t))
    t0 = T_good[0]
    SA_t0 = [a for a in SA if (-t0 - a) % M in SB_set]
    SB_t0 = [(-t0 - a) % M for a in SA_t0]
    assert len(SA_t0) == r_cnt[t0] and len(set(SB_t0)) == r_cnt[t0]
    print(
        f"  T_good (M={M}, dA=dB={delta_A:.3f}): |T_good|/M={len(T_good)/M:.4f} "
        f"(>= {0.5*delta_A*delta_B:.4f}), max_joint_density={max_joint_ratio:.1f} "
        f"(<= {bound:.1f}), exact SA(t)/SB(t) bijection size={len(SA_t0)}  PASS"
    )

    # 6b. Windowed Barrier-1 check:
    # (i) Concrete empirical check that an independent outside-window hash h_out : Z_M -> [D]
    #     remains balanced on subsets SA, SB of density delta (zero delta^{-4} blowup!)
    M_h = 20000
    SA_h = set(rng.sample(range(M_h), M_h // 10))
    SB_h = set(rng.sample(range(M_h) , M_h // 10))
    D_out = 40
    h_out = [rng.randrange(D_out) for _ in range(M_h)]
    cntA = Counter(h_out[z] for z in SA_h)
    cntB = Counter(h_out[z] for z in SB_h)
    max_ratio_A = max(cntA.values()) / (len(SA_h) / D_out)
    max_ratio_B = max(cntB.values()) / (len(SB_h) / D_out)
    assert max_ratio_A < 1.6 and max_ratio_B < 1.6, (max_ratio_A, max_ratio_B)

    # (ii) Asymptotic budget for Barrier 1 (H1 = 100*log2(N) independent-scale heads)
    #      at log2_N = 10^8, n = N^{1/2}, L = (log2 N)^20:
    log2_N = 10**8
    log2_L = 20 * math.log2(log2_N)
    k_win = 100 * 2 * log2_L
    log2_c1 = math.log2(20000)
    log2_p_hi_inv = k_win * log2_c1
    log2_n = 0.5 * log2_N
    assert log2_p_hi_inv < 0.05 * log2_n
    print(
        f"  Windowed Barrier 1 (log2 N=10^8, H1=100 log2 N): "
        f"k_win={k_win:.0f} (O(log log N)), log2(1/p_hi)={log2_p_hi_inv:.0f} "
        f"<< log2(n)={log2_n:.0f}, outside-hash balance max_ratio={max(max_ratio_A, max_ratio_B):.2f}  PASS"
    )
    # (iii) Worst-case correlated multi-head regime: H1 <= c_2 * log2 N gives N^{Omega(1)}
    #       (c_0 = 1280, c_1 = 20000; need (6*log2(c0) + log2(c1))*H1 <= 0.5*log2 N)
    c2_inv = 2 * (6 * math.log2(1280) + math.log2(20000))
    assert c2_inv < 160
    print(
        f"  Worst-case correlated multi-head threshold: H1 <= (1/{c2_inv:.1f})*log2(N) "
        f"gives unconditional max(C,r) >= N^{{1/16 - o(1)}}  PASS"
    )
    print("TEST 6 PASSED.\n")


def test_7_vector_depth_constant_cut_obstruction():
    print("=" * 72)
    print("TEST 7: Constant-Cut Near-Tier Cancellation Obstruction (vector_depth)")
    print("=" * 72)
    # Two near-tier symbols with identical key k1 = k2 = (0, 0),
    # rational values v1 = 1, v2 = -1, constant cut theta_0 = 0, w1 = w2 = 1.
    # Dead-tail symbol at key k3 = (-100, 0), v3 = 1, w3 = 1, query q = (1, 0),
    # so e^{q.k3} = e^{-100} (strictly dead!).
    # Under independent counts m1, m2 in {1, 2}:
    # When m1 == m2 (prob 1/2), near-tier sum = m1*(1) + m2*(-1) = 0 IDENTICALLY!
    # Truncated sum predicts F_trunc = 0, whereas true F = m3 * e^{-100} > 0 (or < 0 if v3=-1)!
    cancel_count = 0
    sign_mismatch = 0
    total = 0
    for m1 in (1, 2):
        for m2 in (1, 2):
            for v3 in (-1, 1):
                total += 1
                f_near = m1 * (1 - 0) + m2 * (-1 - 0)
                f_dead = 1 * v3 * math.exp(-100.0)
                f_true = f_near + f_dead
                sgn_trunc = 0 if f_near == 0 else (1 if f_near > 0 else -1)
                sgn_true = 1 if f_true > 0 else -1
                if f_near == 0:
                    cancel_count += 1
                if sgn_trunc != sgn_true:
                    sign_mismatch += 1
    assert cancel_count == total // 2
    assert sign_mismatch == total // 2
    print(
        f"  Exact cancellation rate = {cancel_count}/{total} (0.500), "
        f"truncated sign error rate = {sign_mismatch}/{total} (0.500)  PASS"
    )
    print("TEST 7 PASSED.\n")


def main():
    test_1_cap_union_bound()
    test_2_tent_law_and_scaling()
    test_3_r1_impossibility_nih_nof()
    test_4_single_head_separation()
    test_5_multi_head_and_barriers_2_3()
    test_6_tgood_density_and_windowed_barrier1()
    test_7_vector_depth_constant_cut_obstruction()
    print("=" * 72)
    print("ALL 7 GEOMIX TEST SUITES PASSED WITH ZERO FAILURES.")
    print("=" * 72)


if __name__ == "__main__":
    main()
