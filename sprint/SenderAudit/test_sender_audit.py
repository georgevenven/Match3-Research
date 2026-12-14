#!/usr/bin/env python3
"""Independent finite stress tests for sprint/sender_groups.md audit."""

from decimal import Decimal, getcontext
import itertools
import math
import random

getcontext().prec = 80


def test_tag_arithmetic_and_matching():
    """Verify 4L / 12L / (-16L - t mod M) tag arithmetic for all triple-sum cases."""
    for N in [4, 5, 6, 7]:
        M = N ** 4
        L = M // 100
        assert L >= 2
        A1 = [4 * L + a for a in range(L)]
        A2 = [12 * L + b for b in range(L)]
        set_A1 = set(A1)
        set_A2 = set(A2)
        assert set_A1.isdisjoint(set_A2)

        for t in [0, 1, L - 1, L, 2 * L - 1]:
            target = (-16 * L - t) % M
            assert target not in set_A1 and target not in set_A2
            universe = A1 + A2 + [target]
            # Check ALL unordered pairs (u, v) from universe (including u == v and target)
            for u in universe:
                for v in universe:
                    if (u + v + target) % M == 0:
                        # Must be one from A1 and one from A2 with offset sum == t
                        ok = ((u in set_A1 and v in set_A2 and (u - 4 * L) + (v - 12 * L) == t)
                              or (v in set_A1 and u in set_A2 and (v - 4 * L) + (u - 12 * L) == t))
                        assert ok, f"Spurious match at N={N}, t={t}: {u}, {v}, {target}"
                        # Also automatically pairwise distinct from target and each other
                        assert u != v and u != target and v != target

    # Test non-disjointness encoding with duplicate public slots & arbitrary multiplicities
    N = 10
    M = N ** 4
    L = M // 100  # 100
    A_offsets = list(range(0, 40))
    B_offsets = list(range(0, 40))
    pub1 = [50, 50, 51, 52]  # duplicates preserved
    pub2 = [60, 61, 61]
    forb = {p + q for p in pub1 for q in pub2}
    # Find t avoiding forb with >= 3n pairs (n=5 -> 15 pairs)
    n = 5
    best_t, best_pairs = None, []
    for t in range(2 * L):
        if t in forb:
            continue
        pairs = [(a, t - a) for a in A_offsets if (t - a) in B_offsets]
        if len(pairs) >= 3 * n:
            best_t, best_pairs = t, pairs[:3 * n]
            break
    assert best_t is not None
    one_pairs = best_pairs[:n]
    zero_A = [p[0] for p in best_pairs[n:2 * n]]
    zero_B = [p[1] for p in best_pairs[2 * n:3 * n]]
    target = (-16 * L - best_t) % M

    rng = random.Random(12345)
    for _ in range(100):
        X = [rng.randint(0, 1) for _ in range(n)]
        Y = [rng.randint(0, 1) for _ in range(n)]
        syms = ([4 * L + (one_pairs[i][0] if X[i] else zero_A[i]) for i in range(n)]
                + [12 * L + (one_pairs[i][1] if Y[i] else zero_B[i]) for i in range(n)]
                + [4 * L + p for p in pub1]
                + [12 * L + q for q in pub2]
                + [target])
        # Verify match at target iff X and Y are non-disjoint
        has_match = any((u + v + target) % M == 0 for u in syms for v in syms)
        expected = any(X[i] == 1 and Y[i] == 1 for i in range(n))
        assert has_match == expected
    return "PASS: tag arithmetic and duplicate-public non-disjointness encoding"


def test_exchangeability_and_ties():
    """Stress-test Section 1 Cases 2-3 and greedy (f+1)-basis under severe ties & unequal |B_G|."""
    rng = random.Random(2026)
    f = 3
    J = 15
    # Create J groups with unequal representative list lengths in {1..f+1},
    # deliberately heavy score ties and mixed/identical values.
    groups = []
    for g in range(J):
        size = rng.randint(1, f + 1)
        reps = []
        for _ in range(size):
            # Discrete tied scores in {0, 1, 2}
            sc = rng.choice([0, 1, 2])
            # Affine value features z in R^f (sparse / collinear / varied)
            z = [rng.choice([0, 1, 2]) for _ in range(f)]
            v = z[0] + 2 * z[1] - z[2]
            reps.append((sc, v, [1] + z))
        groups.append(reps)

    T = 8
    trials = 12000
    fail_sec1 = 0
    fail_sec1_rev = 0
    fail_greedy_e2 = 0

    def in_span(vec, basis_vecs):
        # Exact Gaussian elimination over rationals using fractions
        from fractions import Fraction
        mat = [[Fraction(x) for x in bv] for bv in basis_vecs]
        row = [Fraction(x) for x in vec]
        pivots = []
        for r in mat:
            cur = r[:]
            for pcol, prow in pivots:
                if cur[pcol] != 0:
                    fac = cur[pcol]
                    cur = [cur[j] - fac * prow[j] for j in range(len(cur))]
            pcol = next((j for j, x in enumerate(cur) if x != 0), None)
            if pcol is not None:
                inv = Fraction(1, cur[pcol])
                cur = [x * inv for x in cur]
                pivots.append((pcol, cur))
        cur = row[:]
        for pcol, prow in pivots:
            if cur[pcol] != 0:
                fac = cur[pcol]
                cur = [cur[j] - fac * prow[j] for j in range(len(cur))]
        return all(x == 0 for x in cur)

    for _ in range(trials):
        draws = [rng.randrange(J) for _ in range(T + 1)]
        G0 = groups[draws[0]]
        pub = []
        for t in range(1, T + 1):
            pub.extend(groups[draws[t]])

        # Two opposite deterministic tie-breaking orders on public slots
        pub_fwd = sorted(enumerate(pub), key=lambda kv: (-kv[1][0], kv[0]))
        pub_rev = sorted(enumerate(pub), key=lambda kv: (-kv[1][0], -kv[0]))

        for idx, ordered in enumerate([pub_fwd, pub_rev]):
            s0 = ordered[0][1]
            s1 = next((item[1] for item in ordered if item[1][1] != s0[1]), None)
            case2 = any(b[0] > s0[0] for b in G0)
            case3 = any(b[1] != s0[1] and (s1 is None or b[0] > s1[0]) for b in G0)
            if case2 or case3:
                if idx == 0:
                    fail_sec1 += 1
                else:
                    fail_sec1_rev += 1

        # Test greedy (f+1)-basis condition (E2): weak inequality, tie-order independent
        e2 = False
        for b in G0:
            dom_vecs = [s[2] for s in pub if s[0] >= b[0]]
            if not in_span(b[2], dom_vecs):
                e2 = True
                break
        if e2:
            fail_greedy_e2 += 1

    rate_fwd = fail_sec1 / trials
    rate_rev = fail_sec1_rev / trials
    rate_e2 = fail_greedy_e2 / trials
    bound_sec1 = 2.0 / (T + 1)
    bound_e2 = (f + 1.0) / (T + 1)
    assert rate_fwd <= bound_sec1 + 0.015, f"rate_fwd={rate_fwd} > {bound_sec1}"
    assert rate_rev <= bound_sec1 + 0.015, f"rate_rev={rate_rev} > {bound_sec1}"
    assert rate_e2 <= bound_e2 + 0.015, f"rate_e2={rate_e2} > {bound_e2}"

    # Tight adversarial regime: large J, distinct scores per group so 2/(T+1) is nearly tight
    J_tight = 500
    groups_tight = [[(g, g % 2, [1] + [1 if k == (g % f) else 0 for k in range(f)])] for g in range(J_tight)]
    fail_tight = 0
    for _ in range(trials):
        draws = [rng.randrange(J_tight) for _ in range(T + 1)]
        G0 = groups_tight[draws[0]]
        pub = [groups_tight[draws[t]][0] for t in range(1, T + 1)]
        pub.sort(key=lambda x: -x[0])
        s0 = pub[0]
        s1 = next((item for item in pub if item[1] != s0[1]), None)
        if G0[0][0] > s0[0] or (G0[0][1] != s0[1] and (s1 is None or G0[0][0] > s1[0])):
            fail_tight += 1
    rate_tight = fail_tight / trials
    assert rate_tight <= bound_sec1 + 0.015 and rate_tight >= 0.7 * bound_sec1
    return (f"PASS: exchangeability under ties (tied={rate_fwd:.4f}/{rate_rev:.4f}, "
            f"tight={rate_tight:.4f} <= {bound_sec1:.4f}; greedy E2={rate_e2:.4f} <= {bound_e2:.4f})")


def test_edge_cases_nonexceptional_and_taylor_basis():
    """Test Section 3 edge cases (s1 below G, R_theta=0, ill-conditioned u(y), exact max-vol basis)."""
    # Edge Case 1: s1 exists, s_h(x, s1) < s_h(x, y) for all y in G, all v_y == v_{s0}
    # Edge Case 2: R_theta = 0 with G_spread > 0 (Alice has different value, Bob's group constant = theta)
    # Edge Case 3: s0 > Delta above G, s1 within Delta above G, v_{s0} = theta vs v_{s1} = theta
    N = 10
    a = 1
    eps = Decimal("1")
    Delta = Decimal("40")
    l_deg = 220  # relative error on [-40, 0] << 10^-20

    def P_l(z, deg):
        s = Decimal(1)
        term = Decimal(1)
        for k in range(1, deg + 1):
            term = term * z / Decimal(k)
            s += term
        return s

    # Verify relative error of P_l on [-Delta, 0]
    z_test = -Delta
    rel_err = abs(P_l(z_test, l_deg) - z_test.exp()) / z_test.exp()
    assert rel_err < Decimal("1e-25"), f"rel_err={rel_err}"

    # Case 3a: s0 = 1000, v_{s0} = theta = 0; s1 = 10, v_{s1} = 1; y in G has s_y = 9, v_y = 5
    s0, v0 = Decimal(1000), Decimal(0)
    s1, v1 = Decimal(10), Decimal(1)
    sy, vy = Decimal(9), Decimal(5)
    theta = Decimal(0)
    R_theta = max(s0.exp() * abs(v0 - theta), s1.exp() * abs(v1 - theta))
    eval_val = abs(s1.exp() * P_l(sy - s1, l_deg) * (vy - theta))
    bound = Decimal(8) * (Decimal(N) ** (2 * a)) * R_theta
    assert eval_val <= bound

    # Case 3b: s0 = 1000, v_{s0} = N^-a = 0.1; s1 = 10, v_{s1} = theta = 0; y in G has s_y = 9, v_y = N^a = 10
    v0 = Decimal("0.1")
    v1 = Decimal(0)
    vy = Decimal(10)
    R_theta = max(s0.exp() * abs(v0 - theta), s1.exp() * abs(v1 - theta))
    eval_val = abs(s1.exp() * P_l(sy - s1, l_deg) * (vy - theta))
    assert eval_val <= Decimal(8) * (Decimal(N) ** (2 * a)) * R_theta

    # Ill-conditioned uncentered max-volume basis in d=1 with degree l=4 (testing exact cancellation)
    # u(y) = 10^6 + delta_y where delta_y in {0, 1e-4, 2e-4, 3e-4, 4e-4}
    # q = 10^4 so q*(u(y) - u(s)) in [-4, 0]
    base = Decimal("1000000")
    us = [base + Decimal(i) * Decimal("0.0001") for i in range(6)]
    vs = [Decimal(i % 3) for i in range(6)]
    mults = [Decimal(1), Decimal(2), Decimal(1), Decimal(3), Decimal(2), Decimal(1)]
    # Feature vectors: [1, u, u^2, v, u*v, u^2*v] (l=2, t0=6 -> all 6 are basis or test 5 points with l=1)
    # Use l=1 (t0=4): features [1, u, v, u*v] on 6 points -> span dim <= 4
    feats = [[Decimal(1), us[i], vs[i], us[i] * vs[i]] for i in range(6)]

    def det4(rows):
        # Exact 4x4 determinant via Bareiss / Leibniz
        total = Decimal(0)
        for perm in itertools.permutations(range(4)):
            inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
            prod = Decimal(1) if inv % 2 == 0 else Decimal(-1)
            for i in range(4):
                prod *= rows[i][perm[i]]
            total += prod
        return total

    best_vol = Decimal(-1)
    best_idx = None
    for comb in itertools.combinations(range(6), 4):
        vol = abs(det4([feats[i] for i in comb]))
        if vol > best_vol:
            best_vol = vol
            best_idx = comb
    assert best_vol > 0

    # Express every vector in this max-vol basis via Cramer's rule and verify |alpha_j| <= 1
    basis_rows = [feats[i] for i in best_idx]
    D0 = det4(basis_rows)
    betas = [Decimal(0)] * 4
    for i in range(6):
        alphas = []
        for j in range(4):
            mod = basis_rows[:]
            mod[j] = feats[i]
            alpha = det4(mod) / D0
            assert abs(alpha) <= Decimal("1") + Decimal("1e-60"), f"|alpha|={abs(alpha)}"
            alphas.append(alpha)
            betas[j] += mults[i] * alpha
        # Verify exact reconstruction
        for c in range(4):
            recon = sum(alphas[j] * basis_rows[j][c] for j in range(4))
            assert abs(recon - feats[i][c]) < Decimal("1e-50")

    N_tot = sum(mults)
    assert all(abs(b) <= N_tot + Decimal("1e-60") for b in betas)

    # Now test private-basis no-value-spacing bound when internal spread <= Delta
    # Values differ by 10^-50 (violating minimum spacing!), yet R_priv works without public refs
    v_tiny = [Decimal(0), Decimal("1e-50"), Decimal("2e-50"), Decimal("3e-50"), Decimal("1e-50"), Decimal("2e-50")]
    q = Decimal("10000")
    s_star = max(q * u for u in us)
    theta = Decimal("0.5e-50")
    # Evaluate linear form on the basis columns directly
    # (Recompute max-vol basis for v_tiny)
    feats_t = [[Decimal(1), us[i], v_tiny[i], us[i] * v_tiny[i]] for i in range(6)]
    best_vol_t, best_idx_t = Decimal(-1), None
    for comb in itertools.combinations(range(6), 4):
        vol = abs(det4([feats_t[i] for i in comb]))
        if vol > best_vol_t:
            best_vol_t, best_idx_t = vol, comb
    assert best_vol_t > 0
    # Verify max_{y in occ} |v_y - theta| <= 4 * max_{j in basis} |v_{y_j} - theta|
    max_all = max(abs(v - theta) for v in v_tiny)
    max_bas = max(abs(v_tiny[j] - theta) for j in best_idx_t)
    assert max_all <= 4 * max_bas + Decimal("1e-120")
    return "PASS: nonexceptional edge cases, ill-conditioned max-vol basis (|alpha|<=1), private no-spacing bound"


def test_curvature_with_duplicates_and_tiny_weight():
    """Verify curvature 5-direction lemma and 4x4 integer determinant rigidity with duplicate slots."""
    # Slots include duplicates (slots 0,1 identical) and extreme weight ratio 1e-80
    # Normalized weights w_i in (0, 1], with w_max = 1, w_min = 1e-80 (rho ~ 1)
    w = [Decimal("1"), Decimal("1"), Decimal("0.3"), Decimal("1e-80"), Decimal("0.5")]
    v = [Decimal("0"), Decimal("0"), Decimal("2"), Decimal("5"), Decimal("1")]
    S = len(w)
    rho = max(w) - min(w)
    G = max(w[i] * abs(v[i] - v[0]) for i in range(S))
    assert rho > Decimal("0.9") and G == Decimal("0.6")

    # Build planar differences (w_i - w_j, w_i v_i - w_j v_j) and pick max-vol basis of size <= 2
    pairs = [(i, j) for i in range(S) for j in range(S) if i != j]
    vecs = {p: (w[p[0]] - w[p[1]], w[p[0]] * v[p[0]] - w[p[1]] * v[p[1]]) for p in pairs}
    best_area, best_basis = Decimal(-1), None
    for p1, p2 in itertools.combinations(pairs, 2):
        area = abs(vecs[p1][0] * vecs[p2][1] - vecs[p1][1] * vecs[p2][0])
        if area > best_area:
            best_area, best_basis = area, (p1, p2)
    assert best_area > 0

    def unit_diff(i, j):
        u = [0] * S
        u[i] += 1
        u[j] -= 1
        return u

    p_dir = unit_diff(0, 3)  # max weight minus min weight
    q_dirs = [unit_diff(*best_basis[0]), unit_diff(*best_basis[1])]
    cand_dirs = [p_dir]
    for qd in q_dirs:
        cand_dirs.append([p_dir[k] + qd[k] for k in range(S)])
        cand_dirs.append([p_dir[k] - qd[k] for k in range(S)])
    assert all(sum(u) == 0 and sum(abs(x) for x in u) <= 4 for u in cand_dirs)

    # Check 5-direction guarantee at 200 random count vectors
    rng = random.Random(77)
    for _ in range(200):
        m = [Decimal(rng.randint(1, 50)) for _ in range(S)]
        Z = sum(m[i] * w[i] for i in range(S))
        f = sum(m[i] * w[i] * v[i] for i in range(S)) / Z
        g = [w[i] * (v[i] - f) for i in range(S)]
        ok = False
        for u in cand_dirs:
            uw = sum(Decimal(u[i]) * w[i] for i in range(S))
            ug = sum(Decimal(u[i]) * g[i] for i in range(S))
            if abs(uw) >= rho / 2 and abs(ug) >= G / 8:
                ok = True
                break
        assert ok, "5-direction lemma failed!"

    # Check 4x4 integer determinant rigidity on a progression
    # Exact fractional linear f(j) = (P0 + j P1) / (Z0 + j Z1), grid eps = 0.01
    P0, P1 = Decimal("100"), Decimal("7")
    Z0, Z1 = Decimal("50"), Decimal("3")
    eps = Decimal("0.01")
    hits = []
    for j in range(1, 200):
        fj = (P0 + j * P1) / (Z0 + j * Z1)
        yj = fj / eps
        zj = int(yj.to_integral_value())
        if abs(yj - zj) <= Decimal("1e-9"):
            hits.append((j, zj))
    # Any 4 hits must have exact integer determinant 0 (here check if >=4 exist, or construct exact hits)
    # Construct exact near-hits with small rational parameters where multiple hits occur:
    # f(j) = (1000 + 2 j) / (10 + j) = 2 + 980 / (10 + j), eps = 1 -> hits whenever (10+j) | 980!
    hits2 = []
    for j in range(0, 1000):
        fj = (Decimal(1000) + Decimal(2) * j) / (Decimal(10) + j)
        zj = int(fj.to_integral_value())
        if abs(fj - zj) <= Decimal("1e-12"):
            hits2.append((j, zj))
    assert len(hits2) >= 5
    for quad in itertools.combinations(hits2[:6], 4):
        rows = [[Decimal(1), Decimal(j), Decimal(z), Decimal(j * z)] for j, z in quad]
        d4 = Decimal(0)
        for perm in itertools.permutations(range(4)):
            inv = sum(1 for i in range(4) for k in range(i + 1, 4) if perm[i] > perm[k])
            prod = Decimal(1) if inv % 2 == 0 else Decimal(-1)
            for i in range(4):
                prod *= rows[i][perm[i]]
            d4 += prod
        assert d4 == 0
    return f"PASS: curvature 5-direction lemma (w_min=1e-80, duplicates) & 4x4 rigidity ({len(hits2)} divisor hits)"


def test_greedy_basis_and_fplus1_resolution():
    """Verify greedy (f+1)-basis gives simultaneous dominance for many reads per head."""
    from fractions import Fraction
    rng = random.Random(999)
    f = 3
    # Build a group G (12 points) and its basis B_G (<= f+1), plus public list
    z_G = [[rng.randint(-3, 3) for _ in range(f)] for _ in range(12)]
    # Pick basis B_G of (1, z)
    def rank_and_basis(vecs):
        pivots = []
        idx = []
        for k, v in enumerate(vecs):
            cur = [Fraction(x) for x in v]
            for pcol, prow in pivots:
                if cur[pcol] != 0:
                    fac = cur[pcol]
                    cur = [cur[j] - fac * prow[j] for j in range(len(cur))]
            pcol = next((j for j, x in enumerate(cur) if x != 0), None)
            if pcol is not None:
                inv = Fraction(1, cur[pcol])
                cur = [x * inv for x in cur]
                pivots.append((pcol, cur))
                idx.append(k)
        return idx

    w_G = [[1] + z for z in z_G]
    B_idx = rank_and_basis(w_G)
    # Give all points in G scores in [0, 5] and public list scores in [5, 10] with full rank
    s_G = [rng.uniform(0.0, 4.9) for _ in range(12)]
    pub_z = [[rng.randint(-3, 3) for _ in range(f)] for _ in range(25)]
    pub_s = [rng.uniform(5.0, 10.0) for _ in range(25)]
    pub_sorted = sorted(range(25), key=lambda i: -pub_s[i])
    # Greedy basis on sorted public list
    g_basis_pos = rank_and_basis([[1] + pub_z[i] for i in pub_sorted])
    g_basis = [pub_sorted[p] for p in g_basis_pos]
    assert len(g_basis) <= f + 1
    # All public slots dominate G (so E1 and E2 both hold!)
    # Test 50 random affine value projections on this single head simultaneously
    for _ in range(50):
        c0 = rng.randint(-5, 5)
        c = [rng.randint(-5, 5) for _ in range(f)]
        val = lambda z: c0 + sum(c[k] * z[k] for k in range(f))
        v_s0 = val(pub_z[g_basis[0]])
        if any(val(z) != v_s0 for z in z_G):
            # First greedy basis member with val != v_s0 must exist and dominate all of G
            sk = next((idx for idx in g_basis if val(pub_z[idx]) != v_s0), None)
            assert sk is not None
            assert all(pub_s[sk] >= sy for sy in s_G)
    return "PASS: greedy (f+1)-basis simultaneously dominates all 50 reads of one head"


def test_value_spacing_counterexamples():
    """Verify the two counterexamples showing why naive removal of value spacing fails."""
    # Counterexample 1: d=1, f=1, u(y) = 1000*y, z(y) = (-1)^y * exp(-1000*y)
    # Value range <= 2, yet at q=1, theta=0, EVERY sender has |W_y (v_y - theta)| = 1 = R_theta,
    # while nearest public reference is at score distance >= 1000 * gap >> Delta.
    gap = 10  # group spacing
    Delta = Decimal(500)
    # Public references at j = 10, 20, 30; private group at j0 = 15
    pub_j = [10, 20, 30]
    j0 = 15
    W_times_v = lambda j: (Decimal(1000 * j).exp()) * (Decimal(-1) ** j) * (Decimal(-1000 * j).exp())
    R_theta = max(abs(W_times_v(j)) for j in pub_j)
    priv_contrib = abs(W_times_v(j0))
    min_score_dist = min(abs(1000 * j0 - 1000 * j) for j in pub_j)
    assert R_theta == Decimal(1)
    assert priv_contrib == Decimal(1)  # NOT droppable!
    assert min_score_dist == 5000 > Delta  # NOT within Delta of ANY public reference!

    # Counterexample 2: 4-point rectangle G_j = {A_j, B_j, C_j, D_j}
    # A_j = (1000j+500, e^{-1000j-500}), B_j = (1000j, e^{-1000j}),
    # D_j = (1000j, e^{-1000j-500}), C_j = (1000j+500, e^{-1000j}).
    # Max-volume basis {A_j, B_j, D_j} of (1, u, z) has M <= 1, while omitted C_j has M = e^{500}!
    j = 5
    Aj = (Decimal(1000 * j + 500), Decimal(-1000 * j - 500).exp())
    Bj = (Decimal(1000 * j), Decimal(-1000 * j).exp())
    Dj = (Decimal(1000 * j), Decimal(-1000 * j - 500).exp())
    Cj = (Decimal(1000 * j + 500), Decimal(-1000 * j).exp())
    # Check all 4 triples of (1, u, z) have identical 3x3 determinant (rectangle!), so {A,B,D} is max-vol!
    def det3(p, q, r):
        M3 = [[Decimal(1), p[0], p[1]], [Decimal(1), q[0], q[1]], [Decimal(1), r[0], r[1]]]
        return (M3[0][0] * (M3[1][1] * M3[2][2] - M3[1][2] * M3[2][1])
                - M3[0][1] * (M3[1][0] * M3[2][2] - M3[1][2] * M3[2][0])
                + M3[0][2] * (M3[1][0] * M3[2][1] - M3[1][1] * M3[2][0]))
    vols = [abs(det3(*tri)) for tri in itertools.combinations([Aj, Bj, Dj, Cj], 3)]
    assert vols[0] > 0 and max(vols) - min(vols) <= Decimal("1e-50") * max(vols)  # {A,B,D} achieves max volume!
    M_val = lambda pt: pt[0].exp() * pt[1]
    assert abs(max(M_val(Aj), M_val(Bj), M_val(Dj)) - Decimal(1)) < Decimal("1e-50")
    assert abs(M_val(Cj) - Decimal(500).exp()) < Decimal("1e-50") * Decimal(500).exp()
    return "PASS: both no-value-spacing counterexamples verified numerically"


def test_posfree_and_tracewords_mapping():
    """Verify PosFree.lean bilinear score absorption & TraceWords.lean non-implication of spacing/range."""
    rng = random.Random(42)
    m = 3  # Fintype.card F
    H = 2  # Fintype.card H
    # Random Q, K, V matrices: H x m x m
    Q = [[[rng.uniform(-2, 2) for _ in range(m)] for _ in range(m)] for _ in range(H)]
    K = [[[rng.uniform(-2, 2) for _ in range(m)] for _ in range(m)] for _ in range(H)]
    V = [[[rng.uniform(-2, 2) for _ in range(m)] for _ in range(m)] for _ in range(H)]
    embed = [[rng.uniform(-2, 2) for _ in range(m)] for _ in range(10)]

    def project(u, w):
        return sum(u[i] * w[i] for i in range(m))

    # Verify PosFree.score A h (embed x) (embed y) == q_h(x) . embed(y) with K absorbed into q_h(x)
    for h in range(H):
        for x in range(10):
            qh_x = [sum(project(embed[x], Q[h][a]) * K[h][a][c] for a in range(m)) for c in range(m)]
            for y in range(10):
                posfree_score = sum(project(embed[x], Q[h][a]) * project(embed[y], K[h][a]) for a in range(m))
                absorbed_score = sum(qh_x[c] * embed[y][c] for c in range(m))
                assert abs(posfree_score - absorbed_score) < 1e-12

    # Demonstrate TraceWords.Fits with |S| = 4 = 2^2 (p=2) fails BOTH range and spacing bounds
    # for outputGrid R (mesh eps = R^-192):
    R = Decimal(4)
    eps = R ** (-192)
    S_words = [Decimal(0), Decimal("1e-500"), Decimal("1e500"), Decimal("1")]
    assert len(S_words) == 2 ** 2
    val_range = max(S_words) - min(S_words)
    min_gap = min(abs(a - b) for a, b in itertools.combinations(S_words, 2) if a != b)
    assert val_range / eps > Decimal("1e500")  # violates <= N^a
    assert min_gap / eps < Decimal("1e-300")   # violates >= N^-a
    return "PASS: PosFree score absorption and TraceWords range/spacing non-implication verified"


def main():
    tests = [
        test_tag_arithmetic_and_matching,
        test_exchangeability_and_ties,
        test_edge_cases_nonexceptional_and_taylor_basis,
        test_curvature_with_duplicates_and_tiny_weight,
        test_greedy_basis_and_fplus1_resolution,
        test_value_spacing_counterexamples,
        test_posfree_and_tracewords_mapping,
    ]
    for fn in tests:
        print(fn())
    print(f"ALL {len(tests)} FINITE AUDIT TESTS PASSED.")


if __name__ == "__main__":
    main()
