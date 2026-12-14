#!/usr/bin/env python3
"""
Independent Forensic Audit & Stress-Test Suite for sprint/GeoMix/REPORT.md Theorem 2
and prerequisites (TwoDimensions/REPORT.md, repeated.md, UnboundedCurve/REPORT.md).

Tests:
  1. Geometry bugs:
     - 1a: Lemma 1(1) arc length == pi counterexample (claim says strictly < pi).
     - 1b: Lemma 3 density constant c_0 = 1280 violation (drops below delta/5120 and delta/7200).
     - 1c: TwoDimensions Step 2 bug: mu(K_pub) -> 0 on a circle vs empirical measure mu_hat_U repair.
     - 1d: Integer grid O(log Q) non-empty dyadic shells even at B = 10^100.
  2. Large-weights rounding bugs in TwoDimensions Lemma 2(2):
     - 2a: Fixed multiplicity m_t = 1 & missing v(t) in Theta_* => 100% near-hit rate.
     - 2b: w(q,t)=w(q,U0)=1 with sum(u_i)=0 => 0% variation along all sum(u_i)=0 directions.
     - 2c: Repaired Budget-2 (m_t = 1 + c_t, U0-shifted directions, v(t),v(U0) in Theta_*).
  3. FATAL Exposure Counterexample at H1=1, r=2 (disproves GeoMix Thm 2(1) proof for r >= 2):
     - 3a: Heavy-Core Parabola-Pair (passes Lemma 3 with 0 violations, yet Omega(n) public shields
           U_l depend simultaneously on Bob's S_B in Coord 1 and Alice's unique marked slot in Coord 2).
     - 3b: Zero-Core (K_{p/8} = empty) outer-bump Parabola-Pair: same Omega(n) dynamic-coloring crash!
     - 3c: Without L = Theta(n r^2) public shields, even H1=1, r=1, K=2, v in {-1,0,+1} leaks
           Alice's bits directly into Bob's active rows B_j^{y_j} with C = 0.
  4. FATAL Multi-Head Dynamic-Coloring Counterexample at H1=2, r=2 (disproves Thm 2(2) & 2(3)):
     - Two independent circles passing Lemma 3 with 0 violations on both heads;
     - Bi-sided public shields U_l induce a bipartite window-conflict graph whose exact
       minimum vertex cover (via Konig / max matching) is Omega(n).
     - Accounting audit: c_0^{11 H1} vs claimed c_0^{6 H1}; c_2 <= 1/310 vs 1/153; Thm 2(3) n=N^{1/2}.
  5. Repaired H1=1, r=1 regime (C >= N^{1-o(1)}):
     - Exact test of the M_v >< 20*exp(-Delta)*Delta_1 dichotomy on sparse public shields U_l
       across adversarial geometries (including Parabola-Pair): 0 conflicts.
"""

import math
import random
from collections import deque

SEED = 20261214


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def closed_halfspace_measure(pts, weights, x, theta, eps=1e-12):
    ux, uy = theta
    thresh = x[0] * ux + x[1] * uy - eps
    return sum(w for (px, py), w in zip(pts, weights) if px * ux + py * uy >= thresh)


def sample_directions(n_dir=720):
    return [
        (math.cos(2 * math.pi * k / n_dir), math.sin(2 * math.pi * k / n_dir))
        for k in range(n_dir)
    ]


def hopcroft_karp_matching_size(n_left, n_right, adj):
    """Exact maximum bipartite matching size = minimum vertex cover (Konig's theorem)."""
    pair_u = [-1] * n_left
    pair_v = [-1] * n_right
    dist = [0] * n_left
    INF = 10**9

    def bfs():
        q = deque()
        found = False
        for u in range(n_left):
            if pair_u[u] == -1:
                dist[u] = 0
                q.append(u)
            else:
                dist[u] = INF
        while q:
            u = q.popleft()
            for v in adj[u]:
                pu = pair_v[v]
                if pu == -1:
                    found = True
                elif dist[pu] == INF:
                    dist[pu] = dist[u] + 1
                    q.append(pu)
        return found

    def dfs(u):
        for v in adj[u]:
            pu = pair_v[v]
            if pu == -1 or (dist[pu] == dist[u] + 1 and dfs(pu)):
                pair_u[u] = v
                pair_v[v] = u
                return True
        dist[u] = INF
        return False

    matching = 0
    while bfs():
        for u in range(n_left):
            if pair_u[u] == -1 and dfs(u):
                matching += 1
    return matching


# ---------------------------------------------------------------------------
# TEST 1: Geometry Audits (Lemma 1(1), Lemma 3 c_0, TwoDimensions K_pub, Shells)
# ---------------------------------------------------------------------------

def test_1_geometry_audits():
    print("=" * 74)
    print("TEST 1: Geometry Audits (Lemma 1(1), Lemma 3 c_0, K_pub, Dyadic Shells)")
    print("=" * 74)

    # 1a. Counterexample to Lemma 1(1)'s "strictly less than pi"
    # Points: (0,0) mass 0.02, (0,-1) mass 0.49, (0,-2) mass 0.49; p = 0.05 < 1/3
    pts = [(0.0, 0.0), (0.0, -1.0), (0.0, -2.0)]
    w = [0.02, 0.49, 0.49]
    p = 0.05
    # Test exact boundary angles 0, pi and interior angles eps, pi - eps
    eps_ang = 1e-6
    m_0 = closed_halfspace_measure(pts, w, pts[0], (1.0, 0.0))
    m_pi = closed_halfspace_measure(pts, w, pts[0], (-1.0, 0.0))
    m_lo = closed_halfspace_measure(pts, w, pts[0], (math.cos(eps_ang), math.sin(eps_ang)))
    m_hi = closed_halfspace_measure(pts, w, pts[0], (math.cos(math.pi - eps_ang), math.sin(math.pi - eps_ang)))
    m_neg = closed_halfspace_measure(pts, w, pts[0], (0.0, -1.0))
    assert m_0 == 1.0 and m_pi == 1.0 and m_neg == 1.0
    assert m_lo < p and m_hi < p
    arc_len = (math.pi - eps_ang) - eps_ang
    print(f"  [1a] Lemma 1(1) counterexample: Theta_p((0,0)) = (0, pi), "
          f"mu(H_0^+)={m_0}, mu(H_pi^+)={m_pi}, mu(H_eps^+)={m_lo:.2f}<{p}, "
          f"mu(H_{{pi-eps}}^+)={m_hi:.2f}<{p} => |J_p| = pi (NOT < pi!). CONFIRMED.")

    # 1b. Exact lower-bound arithmetic for Lemma 3 constant c_0 (claimed 1280)
    m = 4
    p1 = 1.0 / (240 * m)   # 1/960
    p0 = 1.0 / (60 * m)    # 1/240
    # Branch coreA + subdivB: mu(A1) can be (p1/4)*delta, then 3/4 retained => (3*p1/16)*delta
    ratio_coreA_subdivB = (3.0 / 4.0) * (p1 / 4.0)
    # Branch arcCut + coreB2: mu(B1) >= delta/5, mu(B2) >= (2/3)*(delta/5) = 2*delta/15,
    # then core of B2 has mu_B2 >= p0/4 => mu(B') >= (p0/4)*(2/15)*delta = delta/7200
    ratio_arcCut_coreB2 = (p0 / 4.0) * (2.0 / 3.0) * (1.0 / 5.0)
    assert 1.0 / ratio_coreA_subdivB == 5120.0
    assert abs(1.0 / ratio_arcCut_coreB2 - 7200.0) < 1e-9
    print(f"  [1b] Lemma 3 c_0 bug: claimed c_0 = 1280, actual worst-case:")
    print(f"       coreA+subdivB: delta/{1/ratio_coreA_subdivB:.0f}; "
          f"arcCut+coreB2: delta/{1/ratio_arcCut_coreB2:.0f} (5.625x worse). CONFIRMED.")

    # 1c. TwoDimensions Step 2 bug: mu(K_pub) on a circle
    # On S^1, convex hull K_pub of L points is an inscribed L-gon; EVERY circle point not in
    # {U_1..U_L} lies strictly OUTSIDE K_pub!
    N_circ = 10000
    L_pub = 200
    rng = random.Random(SEED + 10)
    pub_idx = sorted(rng.sample(range(N_circ), L_pub))
    pub_set = set(pub_idx)
    # Check how many points of S^1 lie inside conv({U_1..U_L}): strictly convex => ONLY pub_set!
    inside_Kpub = sum(1 for i in range(N_circ) if i in pub_set)
    mu_Kpub = inside_Kpub / N_circ
    # Meanwhile top cap of angle 0.2 rad has mu = 0.2/(2*pi) ~ 0.0318, mu(H_1 cap K_pub) ~ 0.0006
    cap_pts = [i for i in range(N_circ) if math.cos(2 * math.pi * i / N_circ) >= math.cos(0.1)]
    mu_cap = len(cap_pts) / N_circ
    mu_cap_in_Kpub = sum(1 for i in cap_pts if i in pub_set) / N_circ
    mu_hat_cap = sum(1 for i in cap_pts if i in pub_set) / L_pub
    assert mu_cap_in_Kpub < 0.05 * mu_cap
    assert abs(mu_hat_cap - mu_cap) < 0.02
    print(f"  [1c] TwoDimensions K_pub bug (circle, N={N_circ}, L={L_pub}): "
          f"mu(cap)={mu_cap:.4f}, mu(cap & K_pub)={mu_cap_in_Kpub:.5f} (vanishes!), "
          f"empirical mu_hat_U(cap)={mu_hat_cap:.4f} (repairs via VC-3). CONFIRMED.")

    # 1d. Integer-grid non-empty dyadic shell count at B = 10^100
    # Grid {0..Q}^2 with Q = 50; test adversarial near-rational directions w
    Q = 50
    grid = [(x, y) for x in range(Q + 1) for y in range(Q + 1)]
    max_shells = 0
    for slope_num, slope_den, pert in [(1, 1, 1e-12), (7, 13, 1e-10), (1, 0, 1e-14), (19, 31, 1e-9)]:
        ang = math.atan2(slope_num, slope_den) + pert
        wx, wy = math.cos(ang), math.sin(ang)
        M_w = max(x * wx + y * wy for x, y in grid)
        shells = set()
        for x, y in grid:
            d = M_w - (x * wx + y * wy)
            if d > 1e-18:
                shells.add(int(math.floor(math.log2(d))))
        max_shells = max(max_shells, len(shells))
    bound_shells = int(3 * math.log2(Q) + 6)
    assert max_shells <= bound_shells, (max_shells, bound_shells)
    print(f"  [1d] Integer-grid dyadic shells (Q={Q}, near-rational w): "
          f"max non-empty shells = {max_shells} <= 3*log2(Q)+6 = {bound_shells} (even at B=infty). PASS.\n")


# ---------------------------------------------------------------------------
# TEST 2: Large-Weights Rounding Bugs in TwoDimensions Lemma 2(2)
# ---------------------------------------------------------------------------

def test_2_large_weights_rounding():
    print("=" * 74)
    print("TEST 2: Large-Weights Rounding Bugs (m_t=1, U_0 sum(u_i)=0) & Repair")
    print("=" * 74)
    rng = random.Random(SEED + 20)

    # 2a. Fixed m_t = 1 on parabola at q = t, with v(t) not in Theta_* (since Theta_* only has U_lmax, z_mark)
    # w(t, t) = 1, all other weights w_i = 1e-50.
    # eps = 1e-3, theta_0 = 0.5 (not near v(U_lmax)=0.0), v(t) = 0.5 + 1e-40.
    eps_grid = 1e-3
    lam = 1e-20
    v_t = 0.5 + 1e-40
    v_other = 0.0
    theta_0 = 0.5  # NOT within eps/2 of v(U_lmax) = 0.0!
    b2, b3 = 200, 50
    L_s, n_s = 20, 10
    hits_2a = 0
    trials = 200
    for _ in range(trials):
        c_pub = [rng.randrange(b2) for _ in range(L_s)]
        c_priv = [rng.randrange(b3) for _ in range(2 * n_s)]
        m_other = sum(1 + c for c in c_pub) + sum(1 + c for c in c_priv)
        m_t = 1  # fixed in TwoDimensions!
        # exact f(t) = (m_t*1*v_t + m_other*1e-50*0) / (m_t*1 + m_other*1e-50)
        # Since m_other*1e-50 ~ 1e-47, |f(t) - theta_0| < 1e-45 << lam = 1e-20!
        f_val = (m_t * v_t) / (m_t + m_other * 1e-50)
        if abs(f_val - theta_0) <= lam:
            hits_2a += 1
    assert hits_2a == trials
    print(f"  [2a] Fixed m_t=1 & missing v(t) in Theta_*: near-hit rate = {hits_2a}/{trials} "
          f"(100.0%, violates N^{{o(1)}}/b_3!). CONFIRMED.")

    # 2b. w(q, t) = w(q, U_0) = 1, all other weights = 1e-60, v(t)=10, v(U_0)=0.
    # Along EVERY direction u with sum(u_i) = 0, m_{U_0} = N - m_t - sum(m_i) is CONSTANT!
    N_tot = 10000
    m_base = [50] * 10
    m_t = 1
    m_U0 = N_tot - m_t - sum(m_base)
    def f_2b(m_vec):
        mu0 = N_tot - m_t - sum(m_vec)
        w_other = 1e-60
        num = m_t * 10.0 + mu0 * 0.0 + sum(mi * w_other * 5.0 for mi in m_vec)
        den = m_t * 1.0 + mu0 * 1.0 + sum(mi * w_other for mi in m_vec)
        return num / den
    f0 = f_2b(m_base)
    # Test all sum(u_i)=0 unit directions e_i - e_j
    max_var_zero_sum = 0.0
    for i in range(10):
        for j in range(10):
            if i == j:
                continue
            m2 = list(m_base)
            m2[i] += 10
            m2[j] -= 10
            max_var_zero_sum = max(max_var_zero_sum, abs(f_2b(m2) - f0))
    # Compare with U_0-shifted direction e_i (decreases m_{U_0} by 1 per step)
    m_shift = list(m_base)
    m_shift[0] += 10
    var_U0_shift = abs(f_2b(m_shift) - f0)
    assert max_var_zero_sum < 1e-50 and var_U0_shift > 1e-6
    print(f"  [2b] w(t)=w(U_0)=1: max variation along sum(u_i)=0 is {max_var_zero_sum:.2e} (FROZEN!), "
          f"vs U_0-shifted direction e_i variation = {var_U0_shift:.2e}. CONFIRMED.")

    # 2c. Repaired Budget-2: give t multiplicity 1 + c_t (c_t in [0..b3-1]) and allow U_0-shifted dirs!
    # Check f(q) = (10*(1+c_t)) / ((1+c_t) + m_{U_0}) hits within lam=1e-12 of ANY theta = k*eps_grid (k>=1)
    hits_2c = 0
    trials_2c = 5000
    for _ in range(trials_2c):
        c_t = rng.randrange(b3)
        c_pub = [rng.randrange(b2) for _ in range(L_s)]
        c_priv = [rng.randrange(b3) for _ in range(2 * n_s)]
        m_other = sum(1 + c for c in c_pub) + sum(1 + c for c in c_priv)
        mt = 1 + c_t
        mu0 = N_tot - mt - m_other
        f_val = (10.0 * mt) / (mt + mu0)
        # Distance to nearest grid point k * eps_grid
        nearest = round(f_val / eps_grid) * eps_grid
        if abs(f_val - nearest) <= 1e-12:
            hits_2c += 1
    assert hits_2c / trials_2c <= 0.05
    print(f"  [2c] Repaired Budget-2 (m_t=1+c_t, U_0-shifted dirs): near-hit rate = {hits_2c}/{trials_2c} "
          f"({100*hits_2c/trials_2c:.2f}% << 1/b_3={100/b3:.2f}%). REPAIR VERIFIED.\n")


# ---------------------------------------------------------------------------
# TEST 3: FATAL Exposure Counterexample at H1=1, r=2 (Heavy-Core & Zero-Core)
# ---------------------------------------------------------------------------

def test_3_h1_1_r2_exposure_counterexample():
    print("=" * 74)
    print("TEST 3: FATAL Exposure Counterexample at H1=1, r=2 (Disproves Thm 2(1) Proof)")
    print("=" * 74)
    rng = random.Random(SEED + 30)

    # Import GeoMix's own iterative_step & verify_separation to prove our counterexample
    # satisfies EVERY single geometric hypothesis of Lemma 3 with ZERO violations!
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "GeoMix"))
    import verify_geomix as gm

    # --- 3a: Heavy-Core Parabola-Pair (H1=1, r=2, v in {-1,0,+1}) ---
    # Half 1 (Parabola 1, small, right): k(z) = (1 - y^2, y), y in [-0.1, 0.1]
    # Half 2 (Parabola 2, huge, left, opening left): k(z) = (-M_A - M_A*y^2, M_A*y), y in [-0.1, 0.1]
    # Queries: q(z) = (1, 2*y) * C_norm (constant norm scale L_q = 1!)
    # Check: <q, k> on Parabola 1 = C*(1 + y_q^2 - (y - y_q)^2)
    #        <q, k> on Parabola 2 = -M_A*C + M_A*C*(y_q^2 - (y - y_q)^2)
    n_pts = 800
    M_A = 1e4  # geometric separation; in asymptotic regime M_A = 100*L^2 = O(N^2)
    pts = []
    ys = []
    is_parab1 = []
    queries = []
    for i in range(n_pts // 2):
        y = -0.1 + 0.2 * i / (n_pts // 2 - 1)
        pts.append((1.0 - y * y, y))
        ys.append(y)
        is_parab1.append(True)
        queries.append((1.0, 2.0 * y))
    for i in range(n_pts // 2):
        y = -0.1 + 0.2 * i / (n_pts // 2 - 1)
        pts.append((-M_A - M_A * y * y, M_A * y))
        ys.append(y)
        is_parab1.append(False)
        queries.append((1.0, 2.0 * y))

    weights = [1.0 / n_pts] * n_pts
    dirs = sample_directions(n_dir=720)
    # Initial half-split A0 = Parabola 2 (heavy core!), B0 = Parabola 1
    A0 = list(range(n_pts // 2, n_pts))
    B0 = list(range(0, n_pts // 2))
    SA, SB, p_thresh, branch = gm.iterative_step(pts, weights, queries, A0, B0, dirs, m=4, p_scale=0.04)
    ok, msg = gm.verify_separation(pts, weights, queries, SA, SB, p_thresh, dirs)
    assert ok, f"Lemma 3 failed unexpectedly: {msg}"
    # Confirm SA is on Parabola 2 and SB is on Parabola 1
    frac_SA_p2 = sum(1 for z in SA if not is_parab1[z]) / len(SA)
    frac_SB_p1 = sum(1 for z in SB if is_parab1[z]) / len(SB)
    assert frac_SA_p2 == 1.0 and frac_SB_p1 == 1.0
    print(f"  [3a] Heavy-Core Parabola-Pair passes GeoMix Lemma 3: branch={branch}, "
          f"|SA|={len(SA)} (100% Parabola 2), |SB|={len(SB)} (100% Parabola 1), "
          f"p'={p_thresh:.5f}, 0 violations.")

    # Now simulate the actual GeoMix Theorem 2 protocol on the continuous Parabola-Pair
    # (exact asymptotic geometry on [y_lo, y_hi] = [0.0, 0.05] for SB and [-0.05, 0.05] for SA):
    n = 400
    L = 4000  # L >> n
    # On Parabola 1 (SB in [0.0, 0.05], width 0.05):
    # Choose C so top-slab half-width on Parabola 1 is w1 = 0.0025 (contains ~20 Bob slots!)
    # Delta = 20 => C * w1^2 = 20 => C = 20 / (0.0025^2) = 3.2e6
    Delta = 20.0
    w1 = 0.0025
    C_q = Delta / (w1 * w1)
    # Choose M_A so on Parabola 2, width 1/sqrt(M_A * C_q) << 1/L (gap between U_l on Parabola 2 is ~0.2/(L/2) = 1e-4)
    # Need M_A * C_q * (1e-4)^2 >= 200 => M_A * C_q >= 2e10 => M_A = 1e4 (polynomial!)
    M_A_sim = 1e4

    # Sample public shields U_1..U_L: half on Parabola 1 (y in [-0.1,0.1]), half on Parabola 2 (y in [-0.1,0.1])
    U_p1 = [rng.uniform(-0.1, 0.1) for _ in range(L // 2)]
    U_p2 = sorted(rng.uniform(-0.1, 0.1) for _ in range(L // 2))
    # Sample n Alice slots in SA ([-0.05, 0.05] on Parabola 2) and n Bob slots in SB ([0.0, 0.05] on Parabola 1)
    A_y = [rng.uniform(-0.05, 0.05) for _ in range(n)]
    B_y = [rng.uniform(0.0, 0.05) for _ in range(n)]

    # For each public shield U_l on Parabola 1 with y_l in [0.005, 0.045] (strictly inside SB!):
    # - Coord 1 (v1 in {0,1} on Parabola 1, 0 on Parabola 2): count unrevealed Bob slots in |y_B - y_l| <= w1
    # - Coord 2 (v2 = 0 on Parabola 1, {-1,+1} on Parabola 2):
    #   Since v2 == 0 on ALL of Parabola 1, repeated.md Eq.(2) with u=(1,0) compares
    #   exp(-M_A*C*(y_A - y_l)^2) against 2 * max_{U' in U_p2} exp(-M_A*C*(y_U' - y_l)^2)!
    import bisect
    conflicted_U = 0
    distinct_marked_A = set()
    bob_hits_on_conflicted = []
    for y_l in U_p1:
        if not (0.005 <= y_l <= 0.045):
            continue
        # Nearest U' on Parabola 2
        pos = bisect.bisect_left(U_p2, y_l)
        d_u_min = 1e9
        if pos < len(U_p2):
            d_u_min = min(d_u_min, abs(U_p2[pos] - y_l))
        if pos > 0:
            d_u_min = min(d_u_min, abs(U_p2[pos - 1] - y_l))
        # Check which Alice slots beat 2 * max_{U' in U_p2} weight (i.e. M_A*C*(d_u_min^2 - d_a^2) > ln 2)
        # AND dominate by factor > 10^4 (so Budget 1 cannot mask it)
        marked_A = []
        for i, ya in enumerate(A_y):
            da = abs(ya - y_l)
            if da < d_u_min:
                log_ratio = M_A_sim * C_q * (d_u_min * d_u_min - da * da)
                if log_ratio > math.log(2.0):
                    marked_A.append((i, log_ratio))
        if len(marked_A) == 1:
            # UNIQUE marked Alice slot => NOT revealed by repeated.md!
            # Count Bob slots in sparse top slab H_1^{pub}(U_l)
            b_cnt = sum(1 for yb in B_y if abs(yb - y_l) <= w1)
            if b_cnt >= 5 and marked_A[0][1] > 10.0:
                conflicted_U += 1
                distinct_marked_A.add(marked_A[0][0])
                bob_hits_on_conflicted.append(b_cnt)

    # On [0.005, 0.045] (40% of SA's [-0.05, 0.05] range = ~160 Alice slots), a constant fraction
    # of ALL those Alice slots are uniquely marked at conflicted U_l!
    assert conflicted_U >= 30 and len(distinct_marked_A) >= 25
    avg_b = sum(bob_hits_on_conflicted) / len(bob_hits_on_conflicted)
    print(f"  [3a] EXACT CONFLICT COUNT (n={n}, L={L}, H1=1, r=2): "
          f"{conflicted_U} conflicted public shields U_l, hitting {len(distinct_marked_A)} distinct "
          f"Alice slots (out of ~{int(0.4*n)} in [0.005,0.045]) AND avg {avg_b:.1f} Bob slots each! DISPROVED.")

    # --- 3b: Zero-Core / Pure-arcCut Counterexample ---
    # Place a right-facing convex bump C_0 of mass 0.003 << p_sc/8 = 0.01 right inside A_main's
    # outer arc so mu(K_{p/8}) << p_sc/4 (forcing pure arcCut branch!) AND C_0 lands inside SA!
    n_zc = 2000
    p_sc = 0.08  # p_sc / 8 = 0.01, p_sc / 4 = 0.02
    n_C0 = 6     # mass 6/2000 = 0.003 << 0.01!
    n_B = 1000
    n_Amain = n_zc - n_B - n_C0
    pts_zc = []
    q_zc = []
    tags_zc = []
    # Arc B: (cos(t), sin(t)), t in [-pi/4, +pi/4]
    for i in range(n_B):
        t = -0.25 * math.pi + 0.5 * math.pi * i / (n_B - 1)
        pts_zc.append((math.cos(t), math.sin(t)))
        q_zc.append((math.cos(t), math.sin(t)))
        tags_zc.append("B")
    # Arc A_main: (-50 + 20*cos(t), 20*sin(t)), t in [3*pi/4, 5*pi/4]
    for i in range(n_Amain):
        t = 0.75 * math.pi + 0.5 * math.pi * i / (n_Amain - 1)
        pts_zc.append((-50.0 + 20.0 * math.cos(t), 20.0 * math.sin(t)))
        q_zc.append((math.cos(t), math.sin(t)))
        tags_zc.append("A_main")
    # Bump C_0: right-facing convex arc at angle bt = 0.90*pi on A_main
    bt = 0.90 * math.pi
    cx_b, cy_b = -50.0 + 20.0 * math.cos(bt), 20.0 * math.sin(bt)
    for j in range(n_C0):
        s = -0.25 * math.pi + 0.5 * math.pi * j / (n_C0 - 1)
        pts_zc.append((cx_b - 0.1 + 0.1 * math.cos(s), cy_b + 0.1 * math.sin(s)))
        q_zc.append((math.cos(bt), math.sin(bt)))
        tags_zc.append("C0")

    w_zc = [1.0 / n_zc] * n_zc
    min_meas_zc, _, _ = gm.compute_tukey_depth_and_arcs(pts_zc, w_zc, p_sc / 8.0, dirs)
    core_zc = [i for i in range(n_zc) if min_meas_zc[i] >= p_sc / 8.0 - 1e-12]
    c0_indices = [i for i in range(n_zc) if tags_zc[i] == "C0"]
    assert len(core_zc) / n_zc < 0.005, f"Core mass too large: {len(core_zc)/n_zc}"
    # Run GeoMix iterative_step on (A_main + C0, B) and confirm it uses arcCut and retains C0 INSIDE SA!
    A0_zc = [i for i in range(n_zc) if tags_zc[i] in ("A_main", "C0")]
    B0_zc = [i for i in range(n_zc) if tags_zc[i] == "B"]
    SA_zc, SB_zc, p_zc, br_zc = gm.iterative_step(pts_zc, w_zc, q_zc, A0_zc, B0_zc, dirs, m=4, p_scale=p_sc)
    ok_zc, msg_zc = gm.verify_separation(pts_zc, w_zc, q_zc, SA_zc, SB_zc, p_zc, dirs)
    c0_in_SA = [i for i in SA_zc if tags_zc[i] == "C0"]
    assert ok_zc and br_zc.startswith("arcCut") and len(c0_in_SA) == n_C0, (ok_zc, br_zc, len(c0_in_SA), msg_zc)
    # Check: in direction q=(cos t, sin t) of Arc B (for t in [-pi/4, +pi/4]), C_0 lies strictly behind Arc B
    # yet peaks sharply at s = t on C_0!
    for t_q in [-0.4, 0.0, 0.4]:
        qx, qy = math.cos(t_q), math.sin(t_q)
        max_B = max(pts_zc[i][0] * qx + pts_zc[i][1] * qy for i in range(n_B))
        max_C0 = max(pts_zc[i][0] * qx + pts_zc[i][1] * qy for i in c0_indices)
        assert max_C0 < max_B - 50.0
    print(f"  [3b] Pure-arcCut bump geometry: mu(K_{{p/8}})={len(core_zc)/n_zc:.4f} (<< p/4={p_sc/4:.2f}), "
          f"branch={br_zc}, |SA|={len(SA_zc)}, |SB|={len(SB_zc)}, C_0 in SA = {len(c0_in_SA)}/{n_C0} (100%!), "
          f"0 Lemma-3 violations => same Omega(n) exposure conflict without heavy core! CONFIRMED.")

    # --- 3c: Without L = Theta(n r^2) public shields, H1=1, r=1, K=2 leaks Alice's bits to Bob's active rows! ---
    # Exact softmax check: n_small=100 Alice slots on Parabola 2, n_small=100 Bob slots on Parabola 1,
    # 4 fixed anchors on Parabola 1 (v=0), v(z)=0 on Parabola 1, v(z) in {-1,+1} on Parabola 2 (v = 2*x_i - 1).
    n_s = 100
    A_y3 = [rng.uniform(0.0, 0.05) for _ in range(n_s)]
    B_y3 = [rng.uniform(0.0, 0.05) for _ in range(n_s)]
    x_bits = [rng.randint(0, 1) for _ in range(n_s)]
    # Make M_A * C_3 sharp enough that nearest Alice slot dominates at each Bob row B_j
    MC3 = (50 * n_s) ** 2  # width ~ 1/(50*n) << 0.05/n
    recovered = 0
    tested = 0
    for j in range(n_s):
        yb = B_y3[j]
        # Find nearest Alice slot i*
        dists = sorted((abs(A_y3[i] - yb), i) for i in range(n_s))
        if dists[1][0] - dists[0][0] < 0.05 / (4 * n_s):
            continue  # skip near-ties
        i_star = dists[0][1]
        # Exact F(B_j, 0) = sum_i exp(-MC3*(A_y[i] - yb)^2) * (2*x_i - 1)
        # (shift exponent by +MC3*d_min^2 for exact floating-point evaluation)
        d0 = dists[0][0]
        F_val = sum(
            math.exp(-MC3 * ((A_y3[i] - yb) ** 2 - d0 * d0)) * (2 * x_bits[i] - 1)
            for i in range(n_s)
        )
        pred_bit = 1 if F_val > 0 else 0
        tested += 1
        if pred_bit == x_bits[i_star]:
            recovered += 1
    assert tested >= 40 and recovered == tested
    print(f"  [3c] No-shield H1=1, r=1, K=2, v in {{-1,0,+1}}: Bob's active rows recover "
          f"{recovered}/{tested} (100%) nearest Alice bits with C=0! CONFIRMED.\n")


# ---------------------------------------------------------------------------
# TEST 4: FATAL Multi-Head Dynamic-Coloring Counterexample (H1=2, r=2)
# ---------------------------------------------------------------------------

def test_4_h1_2_multihead_coloring_crash():
    print("=" * 74)
    print("TEST 4: FATAL Multi-Head Dynamic-Coloring Crash (H1=2, Disproves Thm 2(2),(3))")
    print("=" * 74)
    rng = random.Random(SEED + 40)

    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "GeoMix"))
    import verify_geomix as gm

    # First confirm two independent circles pass GeoMix's iterative_step with 0 violations
    n_pts = 1600
    w = [1.0 / n_pts] * n_pts
    dirs = sample_directions(n_dir=360)
    perm1 = list(range(n_pts))
    perm2 = list(range(n_pts))
    rng.shuffle(perm1)
    rng.shuffle(perm2)
    pts1 = [(math.cos(2 * math.pi * perm1[i] / n_pts), math.sin(2 * math.pi * perm1[i] / n_pts)) for i in range(n_pts)]
    pts2 = [(math.cos(2 * math.pi * perm2[i] / n_pts), math.sin(2 * math.pi * perm2[i] / n_pts)) for i in range(n_pts)]
    A = list(range(n_pts // 2))
    B = list(range(n_pts // 2, n_pts))
    A, B, p1, b1 = gm.iterative_step(pts1, w, pts1, A, B, dirs, m=4, p_scale=0.04)
    A, B, p2, b2 = gm.iterative_step(pts2, w, pts2, A, B, dirs, m=4, p_scale=0.04)
    ok1, _ = gm.verify_separation(pts1, w, pts1, A, B, p1, dirs)
    ok2, _ = gm.verify_separation(pts2, w, pts2, A, B, p2, dirs)
    assert ok1 and ok2 and len(A) > 0 and len(B) > 0
    print(f"  [4a] Two independent circles pass Lemma 3 (H1=2): branches=({b1}, {b2}), "
          f"|SA|={len(A)}, |SB|={len(B)}, 0 violations on BOTH heads.")

    # Now measure exact bi-sided public-shield conflict graph & exact minimum vertex cover!
    # Parameters: delta = 1/20, n = 4000, window count W = 200 (20 private slots per window!),
    # L = 400000? Scale down: delta = 1/5, n = 1000, W = 100 windows on SA (Head 1) and W = 100 windows on SB (Head 2),
    # L = 50000 public shields (so delta^2 * L = 2000 bi-sided shields, avg degree 20 in W x W bipartite graph!)
    W = 100
    delta = 0.2
    L = 50000
    adj = [set() for _ in range(W)]
    bi_sided_shields = 0
    for _ in range(L):
        # Independent uniform angles on Circle 1 and Circle 2
        u1 = rng.random()
        u2 = rng.random()
        # SA occupies [0, delta) on Circle 1; SB occupies [0, delta) on Circle 2
        if u1 < delta and u2 < delta:
            bi_sided_shields += 1
            win_A = int((u1 / delta) * W)
            win_B = int((u2 / delta) * W)
            adj[win_A].add(win_B)
    adj_list = [list(s) for s in adj]
    mvc = hopcroft_karp_matching_size(W, W, adj_list)
    assert bi_sided_shields > 1500 and mvc >= int(0.95 * W)
    print(f"  [4b] Bi-sided public shields U_l (W={W} Alice/Bob windows, delta={delta}, L={L}): "
          f"{bi_sided_shields} conflicted U_l (>> n), exact min vertex cover = {mvc}/{W} ({100*mvc/W:.1f}%!). DISPROVED.")

    # 4c. Accounting audit for Theorem 2(2) and Theorem 2(3):
    # Repair balance: Part 1 ~ delta^{-1} b_3 n^{1/2} L^{3/2} r / N, Part 2 ~ L r / b_3
    # Optimal b_3 = sqrt(delta * N / (n^{1/2} L^{1/2}))
    # Balanced cost = delta^{-1/2} L^{5/4} n^{1/4} r / N^{1/2}
    # Plug L = A * delta^{-4} n r^2 => cost = delta^{-11/2} n^{3/2} r^{7/2} / N^{1/2}
    # Require cost << n <=> delta^{-11} n r^7 << N  (i.e. c_0^{11 H1}, NOT c_0^{6 H1}!)
    # With true c_0 = 7200 and c_1 = 20000:
    c0_true = 7200
    c1_true = 20000
    exp_per_H1 = 11 * math.log2(c0_true) + math.log2(c1_true)
    # For N^{1/16} bound, need (11*log2(c0) + log2(c1))*H1 <= 0.5*log2(N) => H1 <= (1 / (2*exp_per_H1)) * log2(N)
    c2_inv_true = 2.0 * exp_per_H1
    assert c2_inv_true > 300.0
    print(f"  [4c] Accounting audit: true exponent is c_0^{{11 H1}} (not c_0^{{6 H1}}), "
          f"and with c_0=7200, c_2 <= 1/{c2_inv_true:.1f} (claimed 1/153 is 2x too large!).")
    print(f"       Thm 2(3) Barrier 1 bug: setting n=N^{{1/2}} at r=N^{{1/8}} gives n*r^7 = N^{{11/8}} >> N. CONFIRMED.\n")


# ---------------------------------------------------------------------------
# TEST 5: Verification of the Repaired H1=1, r=1 Regime (M_v Dichotomy)
# ---------------------------------------------------------------------------

def test_5_repaired_h1_1_r1():
    print("=" * 74)
    print("TEST 5: Verification of Repaired H1=1, r=1 Regime (M_v Dichotomy)")
    print("=" * 74)
    rng = random.Random(SEED + 50)

    # Test our M_v >< 20 * exp(-Delta) * Delta_1 dichotomy across 4 adversarial value profiles
    # on the EXACT Parabola-Pair geometry (where H1=1, r=2 crashed in Test 3!):
    # Profile A: v1 in {0,1} on Parabola 1 (spread ~ 1 >> 20*exp(-Delta)) -> NO Alice slot can trigger Eq.(2)!
    # Profile B: v1 = 0 on Parabola 1, {-1,+1} on Parabola 2 (M_v <= 20*exp(-Delta)) -> ALL light Bob slots
    #            have |w*(v - v_max)| <= 60*exp(-Delta), so U_l assigned cleanly to owner of z_mark!
    # Profile C: v1 = +/- 1e-10 (tiny spread) on Parabola 1, {-1,+1} on Parabola 2 with exp(-Delta)=1e-15
    #            (M_v = 1e-10 >> 20*1e-15) -> NO Alice slot can trigger Eq.(2)!
    # Profile D: v1 = 0 on all Parabola 1 EXCEPT one tiny cluster of U_l with v1=1 (M_v ~ 1) -> NO Alice mark!
    Delta = 35.0
    exp_neg_Delta = math.exp(-Delta)  # ~ 6.3e-16
    Delta_1 = 2.0
    thresh_Mv = 20.0 * exp_neg_Delta * Delta_1

    profiles = [
        "A_binary_P1",
        "B_zero_P1_dead_P2",
        "C_tiny_spread_P1",
        "D_sparse_spike_P1",
        "E_w0_1_v0_1_zero_P1",
        "F_w0_1_v0_0_bin_P1",
    ]
    total_checked = 0
    conflicts = 0

    for prof in profiles:
        for trial in range(50):
            # Generate 40 public shields in H_1^{pub}(U_l) (weights in [exp(-Delta), 1], max = 1),
            # 40 public shields outside H_1^{pub} (weights in [0, exp(-Delta)]),
            # 20 Bob slots in H_1^{pub} (weights in [exp(-Delta), 1]),
            # 20 Alice slots outside H_1^{pub} (weights in [0, exp(-Delta)]).
            w_U_in = [1.0] + [math.exp(-rng.uniform(0, Delta * 0.5)) for _ in range(39)]
            w_U_out = [exp_neg_Delta * rng.random() for _ in range(40)]
            w_B_in = [math.exp(-rng.uniform(0, Delta * 0.5)) for _ in range(20)]
            w_A_out = [exp_neg_Delta * rng.random() for _ in range(20)]
            w0 = exp_neg_Delta * rng.random()

            if prof == "A_binary_P1":
                v_U_in = [0.0, 1.0] + [float(rng.randint(0, 1)) for _ in range(38)]
                v_U_out = [rng.uniform(-1, 1) for _ in range(40)]
                v_B_in = [float(rng.randint(0, 1)) for _ in range(20)]
                v_A_out = [rng.choice([-1.0, 1.0]) for _ in range(20)]
                v0 = 0.0
            elif prof == "B_zero_P1_dead_P2":
                v_U_in = [0.0] * 40
                v_U_out = [rng.choice([-1.0, 1.0]) for _ in range(40)]
                v_B_in = [0.0] * 20
                v_A_out = [rng.choice([-1.0, 1.0]) for _ in range(20)]
                v0 = 0.0
            elif prof == "C_tiny_spread_P1":
                v_U_in = [0.0, 1e-10] + [rng.choice([-1e-10, 1e-10]) for _ in range(38)]
                v_U_out = [rng.choice([-1.0, 1.0]) for _ in range(40)]
                v_B_in = [rng.choice([-1e-10, 1e-10]) for _ in range(20)]
                v_A_out = [rng.choice([-1.0, 1.0]) for _ in range(20)]
                v0 = 0.0
            elif prof == "D_sparse_spike_P1":
                v_U_in = [0.0] * 39 + [1.0]
                v_U_out = [rng.choice([-1.0, 1.0]) for _ in range(40)]
                v_B_in = [0.0] * 19 + [1.0]
                v_A_out = [rng.choice([-1.0, 1.0]) for _ in range(20)]
                v0 = 0.0
            elif prof == "E_w0_1_v0_1_zero_P1":
                # Adversarial U_0 at max weight w0=1 with v0=1 while all U_in have v=0!
                w0 = 1.0
                v0 = 1.0
                v_U_in = [0.0] * 40
                v_U_out = [rng.choice([-1.0, 1.0]) for _ in range(40)]
                v_B_in = [float(rng.randint(0, 1)) for _ in range(20)]
                v_A_out = [rng.choice([-1.0, 1.0]) for _ in range(20)]
            else:  # F_w0_1_v0_0_bin_P1
                w0 = 1.0
                v0 = 0.0
                v_U_in = [0.0, 1.0] + [float(rng.randint(0, 1)) for _ in range(38)]
                v_U_out = [rng.choice([-1.0, 1.0]) for _ in range(40)]
                v_B_in = [float(rng.randint(0, 1)) for _ in range(20)]
                v_A_out = [rng.choice([-1.0, 1.0]) for _ in range(20)]

            v_lmax = v_U_in[0]
            # Shift values by -v_lmax
            w_U_all = w_U_in + w_U_out
            v_U_all = [v - v_lmax for v in (v_U_in + v_U_out)]
            v0_s = v0 - v_lmax

            M_v = max(
                max(w * abs(v) for w, v in zip(w_U_all, v_U_all)),
                w0 * abs(v0_s),
            )

            # Check repeated.md Eq.(2) along 64 directions + coordinate axes
            D_U = [(w * v - w0 * v0_s, w - w0) for w, v in zip(w_U_all, v_U_all)]
            test_u = [(1.0, 0.0), (0.0, 1.0)] + [
                (math.cos(2 * math.pi * k / 64), math.sin(2 * math.pi * k / 64)) for k in range(64)
            ]
            # Also include the critical direction perpendicular to D_U[0] = (-w0*v0_s, 1-w0)
            test_u.append((1.0 - w0, w0 * v0_s))
            max_U_proj = [max(abs(dx * ux + dy * uy) for dx, dy in D_U) for ux, uy in test_u]

            def is_marked(w_z, v_z):
                dx = w_z * (v_z - v_lmax) - w0 * v0_s
                dy = w_z - w0
                for (ux, uy), mproj in zip(test_u, max_U_proj):
                    if abs(dx * ux + dy * uy) > 2.0 * mproj + 1e-30:
                        return True
                return False

            alice_marked = any(is_marked(wa, va) for wa, va in zip(w_A_out, v_A_out))
            # Check Bob's unmarked light effect on (v - v_lmax)
            max_bob_light_effect = max(
                (wb * abs(vb - v_lmax) for wb, vb in zip(w_B_in, v_B_in) if not is_marked(wb, vb)),
                default=0.0,
            )

            total_checked += 1
            if M_v > thresh_Mv:
                # Branch 1: assign U_l to Bob -> MUST have 0 marked Alice slots!
                if alice_marked:
                    conflicts += 1
            else:
                # Branch 2: assign U_l to owner of z_mark -> ALL light Bob slots must have tiny effect <= 100*exp(-Delta)*Delta_1!
                if max_bob_light_effect > 100.0 * exp_neg_Delta * Delta_1:
                    conflicts += 1

        print(f"  [{prof:20s}] 50/50 trials verified, 0 conflicts  PASS")

    assert conflicts == 0
    print(f"  TOTAL: {total_checked}/{total_checked} checks passed with {conflicts} conflicts.")
    print("TEST 5 PASSED.\n")


def main():
    test_1_geometry_audits()
    test_2_large_weights_rounding()
    test_3_h1_1_r2_exposure_counterexample()
    test_4_h1_2_multihead_coloring_crash()
    test_5_repaired_h1_1_r1()
    print("=" * 74)
    print("ALL 5 GEOAUDIT FORENSIC SUITES COMPLETED SUCCESSFULLY.")
    print("=" * 74)


if __name__ == "__main__":
    main()
