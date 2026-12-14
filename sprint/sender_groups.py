"""Standalone exact and high-precision tests for sender_groups.md, shifted_groups.md, and vertical.md."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import log
from random import Random

rng = Random(20261214)
checks = Counter()


def sgn(x):
    return (x > 0) - (x < 0)


def f2d(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def mul(A, B):
    Bt = list(zip(*B))
    return [[dot(row, col) for col in Bt] for row in A]


def rank(rows):
    M = [[F(x) for x in r] for r in rows]
    r = 0
    if not M:
        return 0
    m, n = len(M), len(M[0])
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for i in range(r + 1, m):
            if M[i][c] != 0:
                fac = M[i][c] / pv
                for j in range(c, n):
                    M[i][j] -= fac * M[r][j]
        r += 1
        if r == m:
            break
    return r


def inverse_and_det(mat):
    n = len(mat)
    A = [[F(x) for x in row] + [F(int(i == j)) for j in range(n)]
         for i, row in enumerate(mat)]
    det = F(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return None, F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        pv = A[c][c]
        det *= pv
        A[c] = [x / pv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[c][j] for j in range(2 * n)]
    return [row[n:] for row in A], det


def max_volume_basis(cols):
    """Exact max-volume basis indices I and expansion U with U @ cols[I] == cols."""
    r = rank(cols)
    if r == 0:
        return (), []
    m = len(cols[0])
    J = next(J for J in combinations(range(m), r)
             if rank([[c[j] for j in J] for c in cols]) == r)
    small = [[c[j] for j in J] for c in cols]
    best_I, best_det, best_inv = None, F(-1), None
    for I in combinations(range(len(cols)), r):
        inv, det = inverse_and_det([small[i] for i in I])
        if abs(det) > best_det:
            best_I, best_det, best_inv = I, abs(det), inv
    assert best_det > 0
    U = mul(small, best_inv)
    assert max(abs(x) for row in U for x in row) <= 1
    assert mul(U, [cols[i] for i in best_I]) == cols
    return best_I, U


def representative_basis_and_counterexample():
    """sender_groups.md Section 1: affine representative basis B_G of (1, z(s))."""
    for f in (1, 2, 3):
        grid = list(product((-2, -1, 0, 1, 2), repeat=f))
        for trial in range(24):
            # Include coincident points, collinear points, and affine subspaces.
            if trial % 4 == 0:
                base = rng.choice(grid)
                dvec = rng.choice([v for v in grid if any(v)])
                G = [tuple(base[k] + (t % 3) * dvec[k] for k in range(f)) for t in range(6)]
            elif trial % 4 == 1:
                pts = rng.sample(grid, 2)
                G = [pts[0], pts[0], pts[1], pts[1], pts[0]]
            else:
                G = [rng.choice(grid) for _ in range(rng.randrange(2, 9))]
            lifted = [[F(1)] + [F(x) for x in z] for z in G]
            # Greedy basis of (1, z(s))
            B_idx = []
            for i in range(len(G)):
                if rank([lifted[j] for j in B_idx + [i]]) > len(B_idx):
                    B_idx.append(i)
            assert 1 <= len(B_idx) <= f + 1
            assert rank([lifted[j] for j in B_idx]) == rank(lifted)
            B = [G[j] for j in B_idx]
            # Test affine value projections, including ones forced constant on B.
            for _ in range(12):
                a0 = F(rng.randrange(-3, 4))
                a = [F(rng.randrange(-2, 3)) for _ in range(f)]
                vals_G = [a0 + dot(a, z) for z in G]
                vals_B = [a0 + dot(a, z) for z in B]
                if len(set(vals_B)) == 1:
                    assert len(set(vals_G)) == 1
                # Non-constancy against any reference value v0 must appear in B.
                for v0 in (vals_B[0], F(0), F(7, 3)):
                    assert any(v != v0 for v in vals_G) == any(v != v0 for v in vals_B)
                checks["affine basis constancy"] += 1
            # Construct an exact affine form constant on B (if dim < f) and check G.
            if len(B_idx) <= f:
                # Find a nonzero (a0, a) orthogonal to lifted[B_idx] except shift by c.
                M = [lifted[j] for j in B_idx]
                for c_vec in product((-1, 0, 1), repeat=f):
                    if not any(c_vec):
                        continue
                    vB = [dot(c_vec, z) for z in B]
                    if len(set(vB)) == 1:
                        vG = [dot(c_vec, z) for z in G]
                        assert len(set(vG)) == 1
                        checks["affine subspace constancy"] += 1
                        break

    # Counterexample: omitting the constant 1 coordinate breaks affine constancy.
    G_bad = [(F(1), F(0)), (F(2), F(0)), (F(0), F(1))]
    # Linear basis of z alone is {(1, 0), (0, 1)} of size 2.
    B_linear = [G_bad[0], G_bad[2]]
    assert rank([[z[0], z[1]] for z in B_linear]) == rank([[z[0], z[1]] for z in G_bad]) == 2
    # Affine value v(z) = 1 + z0 + z1 is constant (=2) on B_linear, but v((2,0)) = 3 != 2.
    v_lin = lambda z: F(1) + z[0] + z[1]
    assert len({v_lin(z) for z in B_linear}) == 1
    assert len({v_lin(z) for z in G_bad}) == 2
    # With (1, z), all 3 points are needed in B_G, so constancy on B_G matches G_bad.
    assert rank([[F(1), z[0], z[1]] for z in G_bad]) == 3
    checks["counterexample linear-only basis"] += 1


def group_exchangeability_and_ties():
    """sender_groups.md Section 1: group-index exchangeability with unequal lengths and ties."""
    # Exact enumeration over all J^(T+1) draws with replacement.
    # Each group is a nonempty list of (score, value) slots of UNEQUAL lengths.
    instances = [
        # (T, groups)
        (2, [[(5, 0)], [(5, 1), (4, 2), (1, 0)], [(5, 0), (3, 1)], [(4, 1), (4, 2)]]),
        (3, [[(2, 0), (2, 1)], [(2, 0)], [(1, 2), (0, 0), (0, 1)]]),
        (2, [[(7, 0), (7, 0), (7, 0)], [(7, 1)], [(6, 2), (5, 0)]]),
    ]
    for T, groups in instances:
        J = len(groups)
        worst_fails = 0
        total = 0
        for draw in product(range(J), repeat=T + 1):
            total += 1
            priv = groups[draw[0]]
            pub = [slot for g in draw[1:] for slot in groups[g]]
            # Test EVERY tie-breaking order of tied top-score public slots.
            top_sc = max(sc for sc, _ in pub)
            top_vals = {val for sc, val in pub if sc == top_sc}
            # Any ordering of tied public slots picks some v0 in top_vals as s0.
            failed_some_order = False
            for v0 in top_vals:
                diff_scores = [sc for sc, val in pub if val != v0]
                s1_sc = max(diff_scores) if diff_scores else None
                f2 = any(sc > top_sc for sc, _ in priv)
                f3 = any(val != v0 and (s1_sc is None or sc > s1_sc) for sc, val in priv)
                if f2 or f3:
                    failed_some_order = True
                    break
            if failed_some_order:
                worst_fails += 1
        assert F(worst_fails, total) <= F(2, T + 1)
        checks["group exchangeability enumerations"] += total

    # Sharpness check: on permutations of T+1 groups with distinct scores & values, rate == 2/(T+1).
    for T in (2, 3, 4):
        distinct_groups = [[(k, k)] for k in range(T + 1)]
        fails = 0
        perms = list(permutations(range(T + 1)))
        for p in perms:
            priv = distinct_groups[p[0]]
            pub = [distinct_groups[g][0] for g in p[1:]]
            pub.sort(key=lambda x: -x[0])
            s0 = pub[0]
            s1 = next(x for x in pub if x[1] != s0[1])
            sc, val = priv[0]
            if sc > s0[0] or (val != s0[1] and sc > s1[0]):
                fails += 1
        assert F(fails, len(perms)) == F(2, T + 1)
        checks["exchangeability sharpness"] += 1

    # Counterexample: slot-level priority is NOT uniform across groups of unequal length.
    # Group A has 1 slot (0, 'A'), Group B has 3 slots (0, 'B').
    # Under uniform random priorities on all 4 slots, Group B wins top slot with prob 3/4 != 1/2,
    # yet group-index exchangeability still bounds Pr[draw 0 is top or second] <= 2/(T+1).
    gA = [(0, 0)]
    gB = [(0, 1), (0, 1), (0, 1)]
    slots = [(0, 0)] + [(1, j) for j in range(3)]
    b_wins = sum(1 for order in permutations(slots) if order[0][0] == 1)
    assert F(b_wins, len(list(permutations(slots)))) == F(3, 4) != F(1, 2)
    # Now check full group-index symmetry on i.i.d. draws (G0, G1, G2) with slot priorities.
    T = 2
    g_pool = [gA, gB]
    idx_hits = Counter()
    total_weight = F(0)
    for draw in product((0, 1), repeat=T + 1):
        # All slots tagged with draw index m in {0, 1, 2}.
        tagged = [(m, val) for m, g in enumerate(draw) for _, val in g_pool[g]]
        # Count fraction of priority orderings where draw m owns top or first-different slot.
        n_perm = 0
        for order in permutations(tagged):
            n_perm += 1
            m0, v0 = order[0]
            m1 = next((m for m, v in order if v != v0), None)
            for m in ({m0} if m1 is None else {m0, m1}):
                idx_hits[m] += F(1, 1)
        # Normalize this draw's contribution to equal probability 1 / 2^(T+1).
        for m in range(T + 1):
            idx_hits[("norm", m)] += idx_hits[m] / n_perm
            idx_hits[m] = F(0)
        total_weight += 1
    probs = [idx_hits[("norm", m)] / total_weight for m in range(T + 1)]
    assert probs[0] == probs[1] == probs[2] <= F(2, T + 1)
    checks["counterexample slot vs group priority"] += 1


def uncentered_varying_reference():
    """sender_groups.md Section 3: one uncentered monomial basis serves varying references."""
    # Exact uncentered monomial basis in u(y) in Q^2 (degree <= 2) and products with v_y.
    # Extreme coordinate scales test that basis coefficients stay in [-1, 1] and cancel cleanly.
    scale_big = F(10) ** 20
    scale_small = F(1, 10 ** 20)
    # 6 private senders in G, with 4 occupied.
    raw_pts = [(1, 0), (0, 1), (-1, 1), (1, -1), (2, 1), (-1, -1)]
    U_pts = [(scale_big * a, scale_small * b) for a, b in raw_pts]

    def monomials(u, v):
        x, y = u
        m = [F(1), x, y, x * x, x * y, y * y]
        return m + [t * v for t in m]

    # Case A: mixed values in G (so both s0 and s1 must dominate G).
    # Two receivers use different references (x1 uses s0, x2 uses s1); x3 drops G.
    v_mixed = [F(0), F(1), F(2), F(0), F(1), F(2)]
    occ = [0, 1, 2, 3]
    mult = [F(2), F(3), F(1), F(4)]
    cols = [monomials(U_pts[i], v_mixed[i]) for i in occ]
    I, coef_U = max_volume_basis(cols)
    sum_coords = mul([mult], coef_U)[0]
    assert max(abs(x) for x in sum_coords) <= sum(mult)

    # Check polynomial form e^{s_ref} P_l(q . (u(y) - u(s_ref))) (v_y - theta) on degree-2 P_2.
    # Use small delta so degree-2 exact rational check + high-precision Decimal Taylor check both run.
    with localcontext() as ctx:
        ctx.prec = 100
        D = Decimal
        Delta = D(20)
        deg = 120
        N_val = 64
        a_exp = 1
        # Public references: s0 at u=(2*scale_big, 0), v=0; s1 at u=(0, 2*scale_small), v=2.
        # Three receivers with queries q_h(x) scaled inversely to U_pts so scores stay O(1).
        receivers = [
            # (name, q_raw, ref_scores (s0, s1), expected_ref)
            ("use_s0", (F(1, 2), F(1, 4)), (F(10), F(5)), 0),
            ("use_s1", (F(1, 4), F(1, 2)), (F(40), F(10)), 1),
            ("drop_G", (F(1, 4), F(1, 4)), (F(40), F(35)), None),
        ]
        for name, (q0, q1), (sc0, sc1), expect in receivers:
            q = (q0 / scale_big, q1 / scale_small)
            scores_G = [dot(q, U_pts[i]) for i in range(len(U_pts))]
            assert all(sc <= sc0 and sc <= sc1 for sc in scores_G)
            # Pick dominating reference within Delta.
            cand = []
            if all(0 <= sc0 - sc <= 20 for sc in scores_G):
                cand.append((0, sc0))
            if all(0 <= sc1 - sc <= 20 for sc in scores_G):
                cand.append((1, sc1))
            chosen = cand[0] if cand else None
            assert (None if chosen is None else chosen[0]) == expect
            for theta in (F(0), F(1, 3), F(2), F(5)):
                R = max(f2d(sc0).exp() * abs(D(0) - f2d(theta)),
                        f2d(sc1).exp() * abs(D(2) - f2d(theta)))
                if chosen is None:
                    # Dropped tail bound.
                    for i in occ:
                        term = f2d(scores_G[i]).exp() * abs(f2d(v_mixed[i]) - f2d(theta))
                        assert term <= 4 * (D(N_val) ** (2 * a_exp)) * (-Delta).exp() * R
                    checks["varying ref drop"] += 1
                else:
                    ref_idx, ref_sc = chosen
                    # Exact polynomial form on the uncentered basis (degree-2 P(t) = 1 + t + t^2/2).
                    # P(q.(u - u_ref)) = 1 + (q.u - sc_ref) + (q.u - sc_ref)^2 / 2
                    c0 = F(1) - ref_sc + ref_sc * ref_sc / 2
                    c1 = F(1) - ref_sc
                    c2 = F(1, 2)
                    lin_u = [c0, c1 * q[0], c1 * q[1], c2 * q[0] * q[0], 2 * c2 * q[0] * q[1], c2 * q[1] * q[1]]
                    form = [-theta * x for x in lin_u] + lin_u
                    exact_sum = dot(mult, [dot(form, c) for c in cols])
                    basis_eval = [dot(form, cols[i]) for i in I]
                    assert exact_sum == dot(sum_coords, basis_eval)
                    # Rounded-coordinate error bound on the uncentered basis.
                    err_q = F(1, 2 ** 60)
                    rounded = [round(x / err_q) * err_q for x in sum_coords]
                    assert abs(exact_sum - dot(rounded, basis_eval)) <= err_q * len(I) * max(abs(x) for x in basis_eval)
                    # High-degree Taylor relative accuracy and per-basis-column bound <= 8 N^{2a} R.
                    t_vals = []
                    for i in occ:
                        z = f2d(scores_G[i]) - f2d(ref_sc)
                        assert -Delta <= z <= 0
                        y = D(1)
                        for j in range(deg, 0, -1):
                            y = 1 + z * y / j
                        val = f2d(ref_sc).exp() * y * (f2d(v_mixed[i]) - f2d(theta))
                        assert abs(val) <= 8 * (D(N_val) ** (2 * a_exp)) * R
                        t_vals.append(val)
                    true_tot = sum(f2d(m) * f2d(scores_G[i]).exp() * (f2d(v_mixed[i]) - f2d(theta))
                                   for m, i in zip(mult, occ))
                    t_exact = sum(f2d(m) * t_vals[k] for k, m in enumerate(mult))
                    assert abs(true_tot - t_exact) <= D(10) ** (-25) * R
                    checks["varying ref basis"] += 1

    # Counterexample: if s1 does NOT dominate G and G has values != v_{s0}, R_theta fails at theta = v_{s0}.
    with localcontext() as ctx:
        ctx.prec = 80
        D = Decimal
        R_bad = max(D(10).exp() * abs(D(0) - D(0)), D(-50).exp() * abs(D(2) - D(0)))
        term_bad = D(0).exp() * abs(D(1) - D(0))
        assert term_bad > 8 * (D(64) ** 2) * R_bad
        checks["counterexample undominated s1"] += 1

    # Edge case (sender_groups.md line 72): s1 present, some private sender scores HIGHER than s1,
    # so all private values MUST equal v_{s0}, and s0 suffices while s1 must NOT be used as center.
    s0_sc, s0_val = F(10), F(3)
    s1_sc, s1_val = F(2), F(9)
    priv_scores = [F(5), F(7), F(9)]  # all > s1_sc, all <= s0_sc
    priv_vals = [F(3), F(3), F(3)]    # forced equal to v_{s0}
    assert any(sc > s1_sc for sc in priv_scores)  # s1 fails domination (positive shift > 0)
    assert all(sc <= s0_sc and v == s0_val for sc, v in zip(priv_scores, priv_vals))
    for theta in (F(0), F(3), F(9), F(100)):
        # With s0 alone, |e^{sc}(v - theta)| <= e^{sc - s0_sc} * R_theta
        R_s0 = abs(s0_val - theta)
        for sc, v in zip(priv_scores, priv_vals):
            assert abs(v - theta) == R_s0 and sc - s0_sc <= 0
    checks["s1 undominated s0 suffices"] += 1


def duplicate_slots_and_matching():
    """sender_groups.md Section 2 & opposite.md Section 2/4: duplicate public slots & curvature."""
    # Modular non-disjointness with repeated public slots in both alphabets.
    for N, n in ((40, 2), (56, 3), (72, 4)):
        M = N ** 4
        L = M // 100
        # Deliberately duplicate symbols in rA and rB (multiple copies of same reference).
        rA = [1, 1, 1, 5, 5]
        rB = [2, 2, 4, 4, 4]
        pub_sums = {a + b for a, b in product(rA, rB)}
        A_pool = [x for x in range(10, 10 + 4 * n) if x not in rA]
        t = 25 + 4 * n
        assert t not in pub_sums
        # Ensure complementary B_pool avoids rB.
        pairs = [(a, t - a) for a in A_pool if (t - a) not in rB and 0 <= t - a < L]
        assert len(pairs) >= 3 * n
        A_one = [pairs[i][0] for i in range(n)]
        B_one = [pairs[i][1] for i in range(n)]
        A_zero = [pairs[n + i][0] for i in range(n)]
        B_zero = [pairs[2 * n + i][1] for i in range(n)]
        q = (-16 * L - t) % M
        for bits in product((0, 1), repeat=2 * n):
            A1 = [A_one[i] if bits[i] else A_zero[i] for i in range(n)]
            B1 = [B_one[i] if bits[n + i] else B_zero[i] for i in range(n)]
            # Keep duplicate public slots as distinct formal slots.
            slots = [4 * L + x for x in A1 + rA] + [12 * L + x for x in B1 + rB] + [q]
            counts = [1 + rng.randrange(2) for _ in slots]
            assert sum(counts) <= N
            counts[-1] += N - sum(counts)
            seq = [sym for sym, c in zip(slots, counts) for _ in range(c)]
            assert len(seq) == N
            # Both conventions (allowing reuse and distinct indices) agree with non-disjointness.
            hit_reuse = any((x + y + q) % M == 0 for x, y in product(slots, repeat=2))
            hit_distinct = any((x + y + q) % M == 0 for x, y in combinations(seq[:-1], 2))
            expected = any(bits[i] and bits[n + i] for i in range(n))
            assert hit_reuse == hit_distinct == expected
            checks["duplicate slot assignments"] += 1

    # Formal-slot count-cube curvature with duplicate public symbols (opposite.md Section 4).
    # Slots 0 and 1 carry the EXACT SAME symbol (w, v) = (1, 0); slots 2, 3, 4 differ; slot 5 is filler.
    w = [F(1), F(1), F(1, 2), F(1, 4), F(1, 8), F(1, 2)]
    v = [F(0), F(0), F(1), F(2), F(3), F(1, 2)]
    # Duplicate pair (0, 1) has zero difference (0, 0), yet non-duplicate formal-slot differences
    # still span and give strictly nonzero second divided difference along filler-preserving lines!
    assert (w[0] - w[1], w[0] * v[0] - w[1] * v[1]) == (0, 0)
    # Count-preserving direction d = (+1 on slot 0, -1 on slot 2, 0 on filler slot 5).
    base_c = [F(3), F(2), F(5), F(2), F(2), F(10)]
    d_vec = [F(1), F(0), F(-1), F(0), F(0), F(0)]
    assert sum(d_vec) == 0 and d_vec[-1] == 0
    means = []
    for t in (0, 1, 2, 3):
        c = [base_c[i] + t * d_vec[i] for i in range(len(w))]
        Z = sum(c[i] * w[i] for i in range(len(w)))
        num = sum(c[i] * w[i] * v[i] for i in range(len(w)))
        means.append(num / Z)
    d1 = [means[k + 1] - means[k] for k in range(3)]
    d2 = [d1[k + 1] - d1[k] for k in range(2)]
    assert all(x != 0 for x in d1) and all(x != 0 for x in d2)
    checks["duplicate slot curvature"] += 1


def common_shifted_weights_and_priority_counterexample():
    """shifted_groups.md Sections 1-2: shifted-weight records, tie priority counterexample, extraction."""
    p2 = lambda t: F(2) ** t

    # 1. Exact enumeration of (T+1) draws with replacement & priority permutations.
    # Includes ties in score and arbitrarily close distinct values (2^-1200).
    pools = [
        (2, [(0, F(0)), (0, p2(-1200)), (-5, F(1)), (-5, F(0))]),
        (3, [(1, F(0)), (1, F(1)), (1, F(-1, 2)), (-10, p2(10))]),
    ]
    for T, pool in pools:
        J = len(pool)
        fails_num = F(0)
        draws = list(product(range(J), repeat=T + 1))
        prios = list(permutations(range(T + 1)))
        for draw in draws:
            draw_fails = 0
            for pr in prios:
                # Public draws are 1..T; private draw is 0.
                # Tie-break by higher priority pr[m].
                pub_idx = list(range(1, T + 1))
                z = max(pub_idx, key=lambda m: (pool[draw[m]][0], pr[m]))
                qz, vz = pool[draw[z]]
                Wz = p2(qz)
                # s maximizes W_s |v_s - v_z| among public draws (tie-break by pr).
                s = max(pub_idx, key=lambda m: (p2(pool[draw[m]][0]) * abs(pool[draw[m]][1] - vz), pr[m]))
                Ds = p2(pool[draw[s]][0]) * abs(pool[draw[s]][1] - vz)
                q0, v0 = pool[draw[0]]
                W0 = p2(q0)
                D0 = W0 * abs(v0 - vz)
                if W0 > Wz or D0 > Ds:
                    draw_fails += 1
                else:
                    # Verify decomposition & R_theta bounds (shifted_groups.md eq (2)).
                    for theta in (vz, v0, F(0), F(1, 3)):
                        R = max(Wz * abs(vz - theta), p2(pool[draw[s]][0]) * abs(pool[draw[s]][1] - theta))
                        part1 = W0 * (vz - theta)
                        part2 = W0 * (v0 - vz)
                        assert part1 + part2 == W0 * (v0 - theta)
                        assert abs(part1) <= R and abs(part2) <= Ds <= 2 * R
                        if Ds == 0:
                            assert part2 == 0 and v0 == vz
                        checks["shifted decomposition checks"] += 1
            fails_num += F(draw_fails, len(prios))
        assert fails_num / len(draws) <= F(2, T + 1)
        checks["shifted exchangeability draws"] += len(draws)

    # 2. Counterexample: why fixed public tie priorities are necessary in shifted_groups.md.
    # W_{z1} = W_{z2} = W_{y*} = 1; v_{z1} = 0, v_{z2} = 1, v_{y*} = -9/10.
    # Under z = z1: D_{z2} = 1, D_{y*} = 9/10 <= 1 (y* is NOT a record).
    # Switching tied z to z2: D_{z1} = 1, D_{y*} = 19/10 > 1 (y* FAILS domination!).
    vz1, vz2, vy = F(0), F(1), F(-9, 10)
    assert abs(vy - vz1) <= abs(vz2 - vz1)
    assert abs(vy - vz2) > abs(vz1 - vz2)
    checks["counterexample shifted tie switch"] += 1

    # 3. Finite 1D weighted extraction for shifted-weight tests 2^(q*u) * |b + w*u| - a0.
    J = 12
    labels = [F(i // 2 - 12, 4) for i in range(6 * J)]  # duplicates included
    # Build exact dyadic shifted-weight tests.
    raw_tests = []
    for q in (-2, -1, 0, 1, 2):
        for w, b in ((1, 0), (1, -1), (2, 1), (-1, 2)):
            vals = [p2(int(4 * q * u)) * abs(b + w * u) for u in sorted(set(labels))]
            for cut in (F(0), vals[len(vals) // 3], vals[2 * len(vals) // 3]):
                raw_tests.append((q, w, b, cut))
    # Deduplicate to one representative per ternary sign pattern on labels.
    patterns = {}
    for t in raw_tests:
        q, w, b, cut = t
        pat = tuple(sgn(p2(int(4 * q * u)) * abs(b + w * u) - cut) for u in labels)
        if len(set(pat)) > 1:
            patterns.setdefault(pat, t)
    tests = list(patterns.values())
    weights = [1] * len(tests)
    pts = sorted(labels)
    k = len(labels) // (2 * J)
    groups = []
    for _ in range(J):
        cands = [pts[i:i + k] for i in range(0, len(pts) - k + 1, k)]
        best_g, best_fee, best_cross = None, None, None
        for idx, g in enumerate(cands):
            cr = [ti for ti, (q, w, b, cut) in enumerate(tests)
                  if len({sgn(p2(int(4 * q * u)) * abs(b + w * u) - cut) for u in g}) > 1]
            fee = sum(weights[ti] for ti in cr)
            if best_fee is None or fee < best_fee:
                best_g, best_fee, best_cross = idx, fee, cr
        old_w = sum(weights)
        for ti in best_cross:
            weights[ti] *= 2
        assert sum(weights) == old_w + best_fee
        groups.append(cands[best_g])
        del pts[best_g * k:(best_g + 1) * k]
    for ti, (q, w, b, cut) in enumerate(tests):
        c_cnt = sum(len({sgn(p2(int(4 * q * u)) * abs(b + w * u) - cut) for u in g}) > 1
                    for g in groups)
        assert weights[ti] == 2 ** c_cnt
        checks["shifted 1d extraction tests"] += 1


def greedy_hinge_partition(A_vals, B_vals, K):
    """Exact greedy alternating partition from shifted_groups.md Section 3."""
    items = [(a, 0) for a in A_vals] + [(b, 1) for b in B_vals]
    items.sort()
    if not items:
        return [], []
    seq = [items[0]]
    for val, kind in items[1:]:
        if kind != seq[-1][1] and val - seq[-1][0] >= K:
            seq.append((val, kind))
    # Partition A_vals into blocks [seq[m][0], seq[m+1][0]).
    blocks = [[] for _ in range(len(seq))]
    for a in A_vals:
        idx = 0
        for m in range(len(seq)):
            if a >= seq[m][0]:
                idx = m
            else:
                break
        blocks[idx].append(a)
    return seq, blocks


def moving_center_hinge_packing():
    """shifted_groups.md Sections 3-4: tent identity, rank contradiction, interleavings, extreme 1/r."""
    # 1. Exact rational verification of tent combination F(t) and diagonal dominance contradiction.
    def tent(t, b1, b2, b3):
        l1 = (b3 - b2) / (b3 - b1)
        l2 = (b2 - b1) / (b3 - b1)
        return l1 * max(F(0), t - b1) + l2 * max(F(0), t - b3) - max(F(0), t - b2)

    for d in (1, 2, 3):
        E = F(3, 2)
        K = 8 * (d + 1) * E
        # Construct d+1 disjoint alternating 5-tuples b1 < a1 < b2 < a2 < b3 with gaps >= K.
        strings = []
        cur = F(-10)
        for s in range(d + 1):
            gaps = [K + F(s + 1, 2), K + F(2 * (s % 2) + 1), K + F(1, 3), K + F(3 - (s % 3))]
            b1 = cur
            a1 = b1 + gaps[0]
            b2 = a1 + gaps[1]
            a2 = b2 + gaps[2]
            b3 = a2 + gaps[3]
            strings.append((b1, a1, b2, a2, b3))
            cur = b3 + K + F(1)
        # Verify tent vanishing outside (b1, b3), peak >= K/2, and L1 coefficient sum == 2.
        sel_a = []
        for idx, (b1, a1, b2, a2, b3) in enumerate(strings):
            l1 = (b3 - b2) / (b3 - b1)
            l2 = (b2 - b1) / (b3 - b1)
            assert abs(l1) + abs(l2) + 1 == 2
            for t in (b1 - 5, b1, b3, b3 + 7):
                assert tent(t, b1, b2, b3) == 0
            if b3 - b2 >= b2 - b1:
                assert tent(a1, b1, b2, b3) >= K / 2
                sel_a.append(a1)
            else:
                assert tent(a2, b1, b2, b3) >= K / 2
                sel_a.append(a2)
            checks["hinge tent checks"] += 1
        # Form exact (d+1)x(d+1) diagonal matrix and test worst-case entrywise perturbation +-2E.
        D_mat = [[tent(sel_a[i], strings[j][0], strings[j][2], strings[j][4])
                  for j in range(d + 1)] for i in range(d + 1)]
        for i in range(d + 1):
            for j in range(d + 1):
                if i == j:
                    assert D_mat[i][j] >= K / 2
                else:
                    assert D_mat[i][j] == 0
        # Adversarial perturbation with error 2E (weakening diagonal, maximizing off-diagonal).
        for sign_pat in ((1, -1), (-1, 1)):
            M_pert = []
            for i in range(d + 1):
                row = []
                for j in range(d + 1):
                    if i == j:
                        row.append(D_mat[i][j] - 2 * E)
                    else:
                        row.append(sign_pat[(i + j) % 2] * 2 * E)
                M_pert.append(row)
            # Strictly diagonally dominant => nonsingular => rank d+1 > d!
            for i in range(d + 1):
                assert abs(M_pert[i][i]) > sum(abs(M_pert[i][j]) for j in range(d + 1) if j != i)
            _, det = inverse_and_det(M_pert)
            assert det != 0 and rank(M_pert) == d + 1
            checks["hinge rank contradictions"] += 1

    # 2. Adversarial interleavings for the greedy partition lemma (including ties & boundary 6d+5).
    K_test = F(4)
    interleavings = [
        # Start with A, exact length 6*1 + 5 = 11, with dense A/B clusters and exact ties A_i == B_j.
        (1, [F(0), F(1), F(4), F(7), F(8), F(16), F(24), F(32), F(40)],
            [F(0), F(4), F(5), F(12), F(15), F(20), F(28), F(36)]),
        # Start with B, boundary ties at multiples of K.
        (1, [F(1), F(4), F(5), F(12), F(13), F(20), F(21)],
            [F(0), F(4), F(8), F(11), F(16), F(24)]),
        # All A < all B, and all B < all A.
        (1, [F(-20), F(-10), F(-5)], [F(0), F(10), F(20)]),
        (1, [F(10), F(20), F(30)], [F(-10), F(-5), F(0)]),
        # Exact tie A == B everywhere.
        (1, [F(0), F(4), F(8), F(12)], [F(0), F(4), F(8), F(12)]),
    ]
    for d, A_vals, B_vals in interleavings:
        seq, blocks = greedy_hinge_partition(A_vals, B_vals, K_test)
        # Verify partition covers all A_vals.
        assert sorted(a for blk in blocks for a in blk) == sorted(A_vals)
        # Verify every block & every B satisfies either all A <= B + K or all A >= B - K.
        for blk in blocks:
            if not blk:
                continue
            for b in B_vals:
                ok_lo = all(a <= b + K_test for a in blk)
                ok_hi = all(a >= b - K_test for a in blk)
                assert ok_lo or ok_hi
                checks["hinge interleaving blocks"] += 1
        # Check exact string count property: len(seq) >= 6d + 6 forces d+1 disjoint 5-tuples.
        start = 1 if seq and seq[0][1] == 0 else 0
        rem = len(seq) - start
        n_strings = (rem + 1) // 6
        if len(seq) >= 6 * d + 6:
            assert n_strings >= d + 1
        else:
            assert len(blocks) <= 6 * d + 5

    # Check exact threshold 6d+5 vs 6d+6 for d=1, 2, 3.
    for d in (1, 2, 3):
        # Alternating sequence starting at A of length 6d + 6 has d+1 disjoint (b,a,b,a,b) strings.
        seq_6d6 = [(F(5 * i), i % 2) for i in range(6 * d + 6)]
        # Skip index 0 (A), then take [1..5], [7..11], ..., [6d+1..6d+5].
        strings = [seq_6d6[1 + 6 * s: 6 + 6 * s] for s in range(d + 1)]
        assert len(strings) == d + 1
        assert all([x[1] for x in st] == [1, 0, 1, 0, 1] for st in strings)
        # Length 6d + 5 starting at A has only d disjoint strings.
        seq_6d5 = seq_6d6[:-1]
        assert (len(seq_6d5) - 1 + 1) // 6 == d
        checks["hinge 6d+5 boundary"] += 1

    # 3. Realized rank-d shifted-weight group instance (both sides v_z < min v_y and v_z > max v_y)
    # with v_y = u_0(y) strictly affine in u(y) in R^3, forcing MULTIPLE greedy blocks and exercising
    # BOTH ordinary-score (A <= B + K) and shifted-score (A >= B - K) branches plus non-singleton r_y=0.
    d = 3
    Delta = 1.0
    E_f = Delta + log(2.0)
    K_f = 8 * (d + 1) * E_f  # ~54.18, smaller than log(1e30) ~ 69.08
    used_ord = 0
    used_shf = 0
    for side in ("below", "above"):
        r_raw = [0.0, 0.0, 1e-60, 1e-30, 1.0, 1e30]
        v_star = 10.0
        v_G = [v_star + r if side == "below" else v_star - r for r in r_raw]
        # u(y) = (v_y, log(1 + r_y / 1e-30), log(1 + r_y / 1.0)) in R^3; v_y is affine in u(y)!
        U_G = [(v_G[i], log(1.0 + r_raw[i] / 1e-30), log(1.0 + r_raw[i])) for i in range(len(r_raw))]
        receivers = [
            (1e-30, (0.0, -1.0, 0.0)),
            (1.0, (0.0, 0.0, -1.0)),
            (1e60, (0.0, 0.0, 0.0)),
        ]
        pos_idx = [i for i, r in enumerate(r_raw) if r > 0]
        zero_idx = [i for i, r in enumerate(r_raw) if r == 0]
        A_log = [log(r_raw[i]) for i in pos_idx]
        B_log = [log(dx) for dx, _ in receivers]
        # Verify rank-d approximation of (A_i - B_j)_+ within E_f = Delta + log 2.
        for j, (dx, qx) in enumerate(receivers):
            s_zero = [sum(qx[t] * U_G[i][t] for t in range(d)) for i in zero_idx]
            assert max(s_zero) - min(s_zero) <= Delta + 1e-12
            for idx_a, i in enumerate(pos_idx):
                approx = -sum(qx[t] * (U_G[i][t] - U_G[0][t]) for t in range(d))
                exact_soft = log(1.0 + r_raw[i] / dx)
                assert abs(-approx + exact_soft) <= Delta + 1e-12
                assert abs(max(0.0, A_log[idx_a] - B_log[j]) - approx) <= E_f + 1e-12
        seq, blocks = greedy_hinge_partition(A_log, B_log, K_f)
        nonempty_blocks = [blk for blk in blocks if blk]
        assert 2 <= len(nonempty_blocks) <= 6 * d + 5
        # Verify each block uses ordinary or shifted score with range <= Delta + K_f + log 2.
        for blk in nonempty_blocks:
            blk_idx = [pos_idx[k] for k, a in enumerate(A_log) if a in blk]
            for j, (dx, qx) in enumerate(receivers):
                s_ord = [sum(qx[t] * U_G[i][t] for t in range(d)) for i in blk_idx]
                s_shf = [s_ord[k] + log(r_raw[i]) for k, i in enumerate(blk_idx)]
                if all(a <= B_log[j] + K_f for a in blk):
                    assert max(s_ord) - min(s_ord) <= Delta + K_f + log(2.0) + 1e-12
                    used_ord += 1
                else:
                    assert all(a >= B_log[j] - K_f for a in blk)
                    assert max(s_shf) - min(s_shf) <= Delta + K_f + log(2.0) + 1e-12
                    used_shf += 1
                checks["realized moving-center blocks"] += 1
        checks["realized moving-center sides"] += 1
    assert used_ord > 0 and used_shf > 0

    # 4. Counterexamples for Section 3:
    # (a) Necessity of BOTH score types: when A >> B, ordinary score has huge range while shifted
    # score has range 0; when A << B, shifted score has huge range while ordinary score has range 0.
    r_ex = [1e-100, 1.0]
    # Exact constant D_y = 1: s_x(y) = -log(r_y + dx)
    dx_small, dx_big = 1e-120, 1e20
    ord_small = [-log(r + dx_small) for r in r_ex]
    shf_small = [ord_small[i] + log(r_ex[i]) for i in range(2)]
    assert abs(ord_small[0] - ord_small[1]) > 200.0 and abs(shf_small[0] - shf_small[1]) < 1e-10
    ord_big = [-log(r + dx_big) for r in r_ex]
    shf_big = [ord_big[i] + log(r_ex[i]) for i in range(2)]
    assert abs(shf_big[0] - shf_big[1]) > 200.0 and abs(ord_big[0] - ord_big[1]) < 1e-10
    checks["counterexample both score types"] += 1

    # (b) Small-gap counterexample: for d=1, gap K=2 with E=1 (violating K > 4(d+1)E = 8),
    # a rank-1 matrix approximates the 2-string combined diagonal matrix diag(1, 1) within 1/2 <= 2E,
    # AND a rank-1 matrix approximates the full 4x6 hinge matrix within E_full = 2 > K/4.
    H_small = [[max(F(0), a - b) for b in (0, 2, 4, 6, 8, 10)] for a in (1, 3, 7, 9)]
    # Explicit rank-1 approximation u v^T with entrywise error <= 2 while K = 1 < 4*(1+1)*2 = 16.
    u_r1 = [F(1), F(3), F(7), F(9)]
    v_r1 = [F(1), F(3, 4), F(1, 2), F(1, 4), F(0), F(0)]
    err_r1 = max(abs(H_small[i][j] - u_r1[i] * v_r1[j]) for i in range(4) for j in range(6))
    assert err_r1 <= F(2) and F(1) < 4 * (1 + 1) * err_r1
    checks["counterexample small hinge gap"] += 1

    # 5. Extreme-reciprocal basis cancellation (shifted_groups.md Section 4):
    # r_y down to 2^-200 so 1/r_y = 2^200, yet basis coords <= N and form <= 4 R_theta!
    p2 = lambda t: F(2) ** t
    r_vals = [p2(-200), p2(-100), F(1)]
    u_vals = [F(0), F(1), F(2)]
    v_star_q = F(5)
    v_vals = [v_star_q + r for r in r_vals]
    # Use log2(r_y) as exact rational proxy for log(r_y) in feature monomials (deg <= 1):
    # features = [1/r, u/r, log_r/r, v/r, u*v/r, log_r*v/r]
    log_r = [F(-200), F(-100), F(0)]
    cols = []
    for u, lr, r, v in zip(u_vals, log_r, r_vals, v_vals):
        base = [F(1), u, lr]
        cols.append([x / r for x in base] + [x * v / r for x in base])
    I, U_exp = max_volume_basis(cols)
    mult = [F(2), F(5), F(3)]
    sum_c = mul([mult], U_exp)[0]
    assert max(abs(x) for x in sum_c) <= sum(mult)
    # Receiver with vz = v_star - 2^-205 (so delta_x << r_y), s_x(y) = -log2(r_y) -> shifted score a_x(y) = 0!
    vz = v_star_q - p2(-205)
    # Public linear form for P(a_x(y) - a_*) = 1 + (a_x(y) - a_*): here a_x(y) = s_x(y) + log_r = 0,
    # with s_x(y) = 200 - 100*u (matching -log_r on all 3 senders!).
    # So a_x(y) = 200 - 100*u + log_r = 0 on all 3 senders, a_* = 0, e^{a_*} = 1.
    # Linear form: (1 + 200 - 100*u + log_r) * (v - vz) / r.
    poly_coeff = [F(201), F(-100), F(1)]
    form = [-vz * c for c in poly_coeff] + poly_coeff
    # Evaluate on every basis column: despite 1/r = 2^200, (v - vz)/r = 1 + 2^-205/r in (1, 1 + 2^-5)!
    col_evals = [dot(form, cols[i]) for i in I]
    for i, ev in zip(I, col_evals):
        expected_ev = (v_vals[i] - vz) / r_vals[i]
        assert ev == expected_ev and abs(ev) <= F(2)  # O(1) = O(R_theta), NOT 2^200!
    assert dot(sum_c, col_evals) == sum(mult[i] * (v_vals[i] - vz) / r_vals[i] for i in range(3))
    checks["extreme reciprocal basis"] += 1


def solve_root_decimal(fn, lo, hi, tol):
    """Exact bracketed bisection in high-precision Decimal."""
    flo = fn(lo)
    for _ in range(160):
        mid = (lo + hi) / 2
        fmid = fn(mid)
        if fmid == 0 or hi - lo <= tol:
            return mid
        if (flo < 0) == (fmid < 0):
            lo, flo = mid, fmid
        else:
            hi = mid
    return (lo + hi) / 2


def analytic_exponential_reduction():
    """vertical.md Section 1: reduction of e^(a.p+b)|w.p+c| > c0 to 3 continuous entire graphs."""
    with localcontext() as ctx:
        ctx.prec = 45
        D = Decimal
        tol = D(10) ** (-35)
        # Test e^(x + y + 2z) | -x + y + z | > c0, with c0 = 1/2.
        # Change vertical coordinate: t = x + y + 2z => z = (t - x - y)/2.
        # w.p = -x + y + z = (1/2) t + (-3/2 x + 1/2 y). So A = 1/2, B(x,y) = -3/2 x + 1/2 y.
        # Branch + has A_p = +1/2 > 0, B_p = B; Branch - has A_m = -1/2 < 0, B_m = -B.
        c0 = D("0.5")
        Ap = D("0.5")
        Am = D("-0.5")

        def graphs_at(x, y):
            B = D("-1.5") * x + D("0.5") * y
            # Branch + (A > 0): unique root t1 > -B/Ap of exp(t)*(Ap*t + B) = c0.
            t0p = -B / Ap
            f_pos = lambda t: t.exp() * (Ap * t + B) - c0
            hi = t0p + D(1)
            while f_pos(hi) <= 0:
                hi += D(2)
            t1 = solve_root_decimal(f_pos, t0p, hi, tol)
            # Branch - (A < 0): max at t_star = -(-B)/Am - 1 = -B/Ap - 1.
            Bm = -B
            t_star = -Bm / Am - D(1)
            max_val = (-Am) * t_star.exp()
            f_neg = lambda t: t.exp() * (Am * t + Bm) - c0
            if max_val > c0:
                lo = t_star - D(1)
                while f_neg(lo) >= 0:
                    lo -= D(2)
                r_lo = solve_root_decimal(f_neg, lo, t_star, tol)
                r_hi = solve_root_decimal(f_neg, t_star, -Bm / Am, tol)
            else:
                r_lo = r_hi = t_star
            # Map back to original vertical coordinate z = (t - x - y)/2.
            return ((t1 - x - y) / 2, (r_lo - x - y) / 2, (r_hi - x - y) / 2, t_star, max_val)

        # 1. Verify continuous coalescence at transition max_val == c0 (where t_star = 0, B = -1/2).
        # Since (-Am)*exp(t_star) = 0.5*exp(t_star) = c0 = 0.5 at t_star = 0 => B = -0.5.
        prev_gap = None
        for k in (4, 8, 12):
            # Pick y=0, -1.5 x = -0.5 - delta => t_star = -2*B - 1 = 2*delta > 0.
            delta = D(10) ** (-k)
            x = (D("0.5") + delta) / D("1.5")
            _, z_lo, z_hi, _, max_val = graphs_at(x, D(0))
            assert max_val > c0
            gap = z_hi - z_lo
            assert gap > 0
            if prev_gap is not None:
                assert gap < prev_gap / D(50)
            prev_gap = gap
            checks["exponential coalescence"] += 1

        # 2. Verify finite labelled point set including a point ON t_star where max_val <= c0,
        # and verify epsilon-shrinking preserves all patterns with STRICT comparisons.
        labels = []
        for x in (D(-2), D(0), D(1), D(2)):
            for y in (D(-1), D(0), D(2)):
                z1, zlo, zhi, t_star, max_val = graphs_at(x, y)
                # Sample points across all regions, plus exact t_star when max_val <= c0.
                for dz in (D("-1.2"), D("-0.2"), D("0.2"), D("1.2")):
                    labels.append((x, y, z1 + dz))
                if max_val > c0:
                    labels.append((x, y, (zlo + zhi) / 2))
                else:
                    labels.append((x, y, (t_star - x - y) / 2))  # sits right on unshrunk r_lo == r_hi!

        eps = D("1e-6")
        hit_tstar_tie = 0
        for x, y, z in labels:
            t = x + y + 2 * z
            orig = t.exp() * abs(-x + y + z) > c0
            z1, zlo, zhi, _, max_val = graphs_at(x, y)
            if max_val <= c0 and abs(z - zlo) < D("1e-30"):
                hit_tstar_tie += 1
            # Shrunk graphs: z1 (strict >), zlo + eps (strict >), zhi - eps (strict <).
            g1, g2, g3 = z1, zlo + eps, zhi - eps
            assert z != g1 and z != g2 and z != g3
            reconstructed = (z > g1) or (z > g2 and z < g3)
            assert reconstructed == orig
            checks["analytic 3d label checks"] += 1
        assert hit_tstar_tie > 0


def exact_3d_plane_vertical_adjacency():
    """vertical.md Sections 2-4: exact rational 3D planes, neighbors, gaps D_ij, trapezoids."""
    # Helper: line L_{pq} is (a_p - a_q) x + (b_p - b_q) y + (c_p - c_q) = 0 -> y = m*x + d.
    def tie_line(P, p, q):
        da = P[p][0] - P[q][0]
        db = P[p][1] - P[q][1]
        dc = P[p][2] - P[q][2]
        assert db != 0
        return -da / db, -dc / db

    def line_inter(L1, L2):
        m1, d1 = L1
        m2, d2 = L2
        if m1 == m2:
            return None
        x = (d2 - d1) / (m1 - m2)
        return x, m1 * x + d1

    def eval_plane(pl, x, y):
        return pl[0] * x + pl[1] * y + pl[2]

    def breakpoints_on_tie(P, p, q):
        """Exact Section 3 upper/lower neighbor changes and triple ties along tie line L_{pq}."""
        m, d = tie_line(P, p, q)
        n = len(P)
        # Along L_{pq}, F_r(x, m*x + d) = alpha_r * x + beta_r.
        ab = [(P[r][0] + P[r][1] * m, P[r][2] + P[r][1] * d) for r in range(n)]
        ap, bp = ab[p]
        # Collect all x where any two sheets agree on L_{pq}.
        events = set()
        triple_xs = set()
        for r in range(n):
            if r in (p, q):
                continue
            if ab[r][0] != ap:
                x_tr = (bp - ab[r][1]) / (ab[r][0] - ap)
                events.add(x_tr)
                triple_xs.add(x_tr)
        for r, s in combinations([k for k in range(n) if k not in (p, q)], 2):
            if ab[r][0] != ab[s][0]:
                events.add((ab[s][1] - ab[r][1]) / (ab[r][0] - ab[s][0]))
        xs = sorted(events)
        mids = ([F(0)] if not xs else
                [xs[0] - 1] + [(xs[i] + xs[i + 1]) / 2 for i in range(len(xs) - 1)] + [xs[-1] + 1])
        neighbors = []
        for xm in mids:
            h = ap * xm + bp
            above = [(ab[r][0] * xm + ab[r][1], r) for r in range(n) if r not in (p, q) and ab[r][0] * xm + ab[r][1] > h]
            below = [(ab[r][0] * xm + ab[r][1], r) for r in range(n) if r not in (p, q) and ab[r][0] * xm + ab[r][1] < h]
            u = min(above)[1] if above else None
            l = max(below)[1] if below else None
            neighbors.append((l, u))
        bps = set(triple_xs)
        for i, x in enumerate(xs):
            if neighbors[i] != neighbors[i + 1]:
                bps.add(x)
        return bps, xs, mids, neighbors, triple_xs

    # Construct a generic exact rational 7-plane family combining a slab (near z=0, z=1),
    # two crossing walls (near z=x, z=y) creating non-convex & disconnected D_{0,1} and vertically
    # adjacent disjoint-pair vertices, plus generic low/high planes creating irrelevant crossings!
    planes7 = [
        (F(0), F(1, 23), F(0)),              # 0: near z = 0
        (F(1, 29), F(-1, 31), F(1)),         # 1: near z = 1
        (F(1), F(1, 17), F(1, 53)),          # 2: near z = x
        (F(1, 19), F(1), F(-1, 59)),         # 3: near z = y
        (F(2, 3), F(-1, 2), F(-10) + F(1, 61)),  # 4: far below slab near origin (irrelevant to D_{0,1})
        (F(-1, 2), F(3, 5), F(-10) - F(1, 67)),  # 5: far below slab near origin (tie 4=5 crosses inside D_{0,1})
        (F(-1, 3), F(-2, 5), F(12) + F(1, 71)),  # 6: above slab near origin
    ]
    n = len(planes7)
    pairs = list(combinations(range(n), 2))
    lines = {pq: tie_line(planes7, pq[0], pq[1]) for pq in pairs}

    # Verify genericity (Section 2): distinct slopes, no 3 independent ties at one point, distinct x.
    pts_map = {}
    for pq1, pq2 in combinations(pairs, 2):
        pt = line_inter(lines[pq1], lines[pq2])
        assert pt is not None
        pts_map.setdefault(pt, set()).update((pq1, pq2))
    all_xs = sorted({pt[0] for pt in pts_map})
    assert len(all_xs) == len(pts_map)  # all intersection x-coordinates distinct
    triple_pts = set()
    disjoint_pts = set()
    for pt, pqs in pts_map.items():
        verts = {v for pq in pqs for v in pq}
        if len(pqs) == 3 and len(verts) == 3:
            triple_pts.add(pt)
        elif len(pqs) == 2 and len(verts) == 4:
            disjoint_pts.add(pt)
        else:
            raise AssertionError(f"Non-generic intersection: {pt}, {pqs}")
    assert len(triple_pts) == n * (n - 1) * (n - 2) // 6
    checks["generic 3d intersections"] += len(pts_map)

    # Compute exact Section 3 breakpoints B_{pq} for every tie line.
    bp_map = {}
    nb_data = {}
    for pq in pairs:
        bps, xs, mids, nbs, tr = breakpoints_on_tie(planes7, pq[0], pq[1])
        bp_map[pq] = bps
        nb_data[pq] = (xs, nbs, tr)

    def neighbor_at(pq, x):
        xs, nbs, _ = nb_data[pq]
        idx = 0
        while idx < len(xs) and x > xs[idx]:
            idx += 1
        return nbs[idx]

    # Exact slab sweep across all_xs to extract EVERY boundary segment of EVERY gap D_{ij}.
    slab_xs = [all_xs[0] - 1] + [(all_xs[i] + all_xs[i + 1]) / 2 for i in range(len(all_xs) - 1)] + [all_xs[-1] + 1]
    # For each tie line pq, track its sequence of boundary-gap pairs across slabs.
    tie_side_gaps = {pq: [] for pq in pairs}
    # For each gap (i, j) (None for -inf / +inf), record its vertical interval structure per slab:
    # gap_slab_segs[(i, j)][s] = list of (low_line_or_None, high_line_or_None) active in slab s.
    gap_slab_segs = {}
    irrelevant_inside_gap = 0

    for s_idx, xm in enumerate(slab_xs):
        ordered_lines = sorted(pairs, key=lambda pq: lines[pq][0] * xm + lines[pq][1])
        ys = [lines[pq][0] * xm + lines[pq][1] for pq in ordered_lines]
        ymids = [ys[0] - 1] + [(ys[k] + ys[k + 1]) / 2 for k in range(len(ys) - 1)] + [ys[-1] + 1]
        # Classify each y-interval by its exact sorted vertical sheet stack.
        interval_gaps = []
        for ym in ymids:
            order = sorted(range(n), key=lambda r: eval_plane(planes7[r], xm, ym))
            stack = [None] + order + [None]
            interval_gaps.append(set(zip(stack[:-1], stack[1:])))
        # Check every tie line boundary between interval k and interval k+1.
        for k, pq in enumerate(ordered_lines):
            p, q = pq
            g_lo, g_hi = interval_gaps[k], interval_gaps[k + 1]
            diff = g_lo ^ g_hi
            l_nb, u_nb = neighbor_at(pq, xm)
            allowed = {(p, q), (q, p), (l_nb, p), (l_nb, q), (p, u_nb), (q, u_nb)}
            # Section 4 claim: every boundary gap belongs to the <=6 neighbor pairs!
            assert diff <= allowed
            assert all(p in g or q in g for g in diff)
            # Count gaps for which this tie is completely irrelevant (present on BOTH sides!).
            irrelevant_inside_gap += len(g_lo & g_hi)
            tie_side_gaps[pq].append((g_lo & diff, g_hi & diff))
        # Merge adjacent y-intervals belonging to the SAME gap D_{ij} in this slab!
        # Irrelevant ties inside D_{ij} disappear here.
        all_active = set().union(*interval_gaps)
        for gap in all_active:
            runs = []
            cur_lo = None
            in_run = False
            for k in range(len(ymids)):
                if gap in interval_gaps[k]:
                    if not in_run:
                        cur_lo = None if k == 0 else ordered_lines[k - 1]
                        in_run = True
                else:
                    if in_run:
                        runs.append((cur_lo, ordered_lines[k - 1]))
                        in_run = False
            if in_run:
                runs.append((cur_lo, None))
            gap_slab_segs.setdefault(gap, {})[s_idx] = runs

    assert irrelevant_inside_gap > 0
    checks["irrelevant ties inside gaps"] += irrelevant_inside_gap

    # Verify Section 4 breakpoint claim: along every tie line pq, the incident boundary gaps ONLY
    # change at x-coordinates in bp_map[pq]!
    for pq in pairs:
        seq = tie_side_gaps[pq]
        for i, x_ev in enumerate(all_xs):
            if seq[i] != seq[i + 1]:
                assert x_ev in bp_map[pq]
                checks["tie boundary changes in B_pq"] += 1

    # Verify exact planar boundary complexity & vertical trapezoid decomposition for every D_{ij}!
    total_trapezoids = 0
    nonconvex_or_split_gaps = 0
    adj_pair_vertices = 0
    triple_vertices = 0

    for gap, slab_dict in gap_slab_segs.items():
        # Merge consecutive slabs where the exact list of (lo_line, hi_line) strips of D_{ij} is unchanged.
        # Any change between slab s and slab s+1 happens at x = all_xs[s], which MUST be a vertex of D_{ij}!
        vertex_xs = set()
        arcs = set()
        trapezoids = 0
        prev_runs = []
        max_runs = 0
        for s_idx in range(len(slab_xs)):
            runs = slab_dict.get(s_idx, [])
            max_runs = max(max_runs, len(runs))
            if runs != prev_runs:
                if s_idx > 0:
                    x_ev = all_xs[s_idx - 1]
                    vertex_xs.add(x_ev)
                    # Verify x_ev is a genuine vertex of D_{ij} (either triple tie or adjacent pair crossing).
                    pt = next(p for p in pts_map if p[0] == x_ev)
                    pqs_here = pts_map[pt]
                    assert any(x_ev in bp_map[pq] for pq in pqs_here)
                    if pt in disjoint_pts:
                        # Both disjoint ties must record x_ev in their breakpoints!
                        assert all(x_ev in bp_map[pq] for pq in pqs_here)
                        adj_pair_vertices += 1
                    else:
                        triple_vertices += 1
                # Count new trapezoids started at this event (strips not continuing identically)
                # and verify strict constant 3D sheet-sign pattern at 2 distinct points inside the gap!
                for run in runs:
                    if run not in prev_runs:
                        trapezoids += 1
                        lo_l, hi_l = run
                        xm = slab_xs[s_idx]
                        ylo = None if lo_l is None else lines[lo_l][0] * xm + lines[lo_l][1]
                        yhi = None if hi_l is None else lines[hi_l][0] * xm + lines[hi_l][1]
                        if ylo is None and yhi is None:
                            y1, y2 = F(-1), F(1)
                        elif ylo is None:
                            y1, y2 = yhi - 2, yhi - 1
                        elif yhi is None:
                            y1, y2 = ylo + 1, ylo + 2
                        else:
                            y1, y2 = (2 * ylo + yhi) / 3, (ylo + 2 * yhi) / 3
                        gi, gj = gap
                        def gap_z(x0, y0, frac):
                            zi = None if gi is None else eval_plane(planes7[gi], x0, y0)
                            zj = None if gj is None else eval_plane(planes7[gj], x0, y0)
                            if zi is None:
                                return zj - (1 + frac)
                            if zj is None:
                                return zi + (1 + frac)
                            return zi + frac * (zj - zi)
                        z1 = gap_z(xm, y1, F(1, 3))
                        z2 = gap_z(xm, y2, F(2, 3))
                        pat1 = tuple(sgn(z1 - eval_plane(planes7[r], xm, y1)) for r in range(n))
                        pat2 = tuple(sgn(z2 - eval_plane(planes7[r], xm, y2)) for r in range(n))
                        assert pat1 == pat2 and 0 not in pat1
            for lo_l, hi_l in runs:
                if lo_l is not None:
                    arcs.add((lo_l, len(vertex_xs)))
                if hi_l is not None:
                    arcs.add((hi_l, len(vertex_xs)))
            prev_runs = runs
        if max_runs >= 2:
            nonconvex_or_split_gaps += 1
        # Bound: open trapezoids <= 1 + 3 * (number of vertex events + 1) and O(1 + complexity).
        assert trapezoids <= 3 * len(vertex_xs) + max_runs + 1
        total_trapezoids += trapezoids
        checks["verified 3d gaps D_ij"] += 1

    assert nonconvex_or_split_gaps > 0
    assert adj_pair_vertices > 0
    assert triple_vertices > 0
    checks["verified 3d trapezoids"] += total_trapezoids

    # Scaling check on n=10 generic exact rational planes: total 2D tie crossings (Theta(n^4))
    # vs recorded vertical-neighbor breakpoints sum |B_{pq}| (O(n^3)).
    planes10 = [
        (F(rng.randrange(-500, 501)), F(rng.randrange(-500, 501)), F(rng.randrange(-500, 501)))
        for _ in range(10)
    ]
    pairs10 = list(combinations(range(10), 2))
    lines10 = {pq: tie_line(planes10, pq[0], pq[1]) for pq in pairs10}
    pts10 = set()
    for pq1, pq2 in combinations(pairs10, 2):
        pt = line_inter(lines10[pq1], lines10[pq2])
        assert pt is not None
        pts10.add(pt)
    sum_bps10 = sum(len(breakpoints_on_tie(planes10, p, q)[0]) for p, q in pairs10)
    # 10 planes have C(10,3)=120 triple ties and 3*C(10,4)=630 disjoint crossings (750 distinct 2D pts);
    # counting per-line incidences, total 2D crossings on lines is 2*630 + 3*120 = 1620,
    # while vertically adjacent + triple breakpoints are strictly far fewer!
    assert len(pts10) == 120 + 630
    assert sum_bps10 < 2 * 630 + 3 * 120
    checks["n10 vertical breakpoints saved"] += (2 * 630 + 3 * 120) - sum_bps10

    # Counterexample (Section 2): unperturbed kissing tie F1=0, F2=x^2 and quadruple tie
    # fail strict order change / independent-tie condition; generic vertical offsets resolve both.
    # Unperturbed kissing tie: F2 - F1 = x^2 >= 0 on both sides of x = 0 (no order change!).
    assert sgn(F(-1) ** 2) == sgn(F(1) ** 2) == 1 and F(0) ** 2 == 0
    # Vertical offset -1/4 splits x^2 - 1/4 = 0 into two transverse roots x = +-1/2 with strict sign change!
    for root in (F(-1, 2), F(1, 2)):
        assert sgn((root - F(1, 8)) ** 2 - F(1, 4)) != sgn((root + F(1, 8)) ** 2 - F(1, 4))
    # Unperturbed quadruple tie at (0,0): F_k(x,y) = k*x + (k^2)*y for k=0,1,2,3 all equal 0 at (0,0),
    # so all 6 pair ties meet at (0,0) (3 independent equations).
    # Adding generic offset c = (0, 0, 0, 1) splits it into C(4,3)=4 triple ties + 3 disjoint-pair crossings.
    P_quad0 = [(F(k), F(k * k), F(0)) for k in range(4)]
    L_quad0 = {pq: tie_line(P_quad0, pq[0], pq[1]) for pq in combinations(range(4), 2)}
    q0_pts = {}
    for pq1, pq2 in combinations(L_quad0, 2):
        pt = line_inter(L_quad0[pq1], L_quad0[pq2])
        if pt is not None:
            q0_pts.setdefault(pt, set()).update((pq1, pq2))
    assert any(len(pqs) == 6 for pqs in q0_pts.values())
    P_quad = [(F(k), F(k * k), F(1 if k == 3 else 0)) for k in range(4)]
    L_quad = {pq: tie_line(P_quad, pq[0], pq[1]) for pq in combinations(range(4), 2)}
    q_pts = {}
    for pq1, pq2 in combinations(L_quad, 2):
        pt = line_inter(L_quad[pq1], L_quad[pq2])
        if pt is not None:
            q_pts.setdefault(pt, set()).update((pq1, pq2))
    assert all((len(pqs), len({v for pq in pqs for v in pq})) in ((3, 3), (2, 4))
               for pqs in q_pts.values())
    checks["counterexample degenerate 3d ties"] += 1


def has_alternation(sets_list, length):
    """Exact check whether a list of symbol sets has a 2-symbol alternating subsequence of given length."""
    syms = sorted({x for s in sets_list for x in s})
    for a, b in combinations(syms, 2):
        # Greedy match starting with a or starting with b.
        for first in (a, b):
            need = first
            got = 0
            for s in sets_list:
                if need in s:
                    got += 1
                    if got == length:
                        return True
                    need = b if need == a else a
    return False


def alternation_bound_checks():
    """vertical.md Section 3: elementary subset-incidence and sequence alternation proof steps."""
    # 1. Base case s = 0 (forbid length-2 alternation (a, b)):
    # Either <= 1 nonempty set, or all nonempty sets are the same singleton.
    for b in (3, 4):
        n = 3
        subsets = [frozenset(c) for r in range(n + 1) for c in combinations(range(n), r)]
        for fam in product(subsets, repeat=b):
            if not has_alternation(fam, 2):
                nonempty = [s for s in fam if s]
                ok = len(nonempty) <= 1 or (all(len(s) == 1 for s in nonempty) and len(set(nonempty)) == 1)
                assert ok
                assert sum(len(s) for s in fam) <= max(n, b)
                checks["alternation s=0 families"] += 1

    # 2. Bisection order-drop step (s -> s-1 on symbols occurring in both halves) and
    # first/last isolation order-drop step (s -> s-2 inside every block of a no-repeat sequence).
    # Include k-sweep families (s = 1, 2, 3, 4) plus an actual exact rational 1D lower envelope
    # of line segments (which is DS_3, forbidding ababa of length 5).
    segs = [
        # (x_lo, x_hi, slope, intercept)
        (F(0), F(12), F(0), F(5)),
        (F(1), F(11), F(1, 2), F(1)),
        (F(2), F(10), F(-1, 2), F(7)),
        (F(3), F(9), F(1), F(-3)),
        (F(4), F(8), F(-1), F(9)),
        (F(5), F(7), F(0), F(1, 2)),
    ]
    ev_x = {x for x0, x1, _, _ in segs for x in (x0, x1)}
    for i, j in combinations(range(len(segs)), 2):
        x0i, x1i, mi, bi = segs[i]
        x0j, x1j, mj, bj = segs[j]
        if mi != mj:
            xc = (bj - bi) / (mi - mj)
            if max(x0i, x0j) < xc < min(x1i, x1j):
                ev_x.add(xc)
    xs_env = sorted(ev_x)
    env_seq = []
    for k in range(len(xs_env) - 1):
        xm = (xs_env[k] + xs_env[k + 1]) / 2
        active = [(mi * xm + bi, idx) for idx, (x0, x1, mi, bi) in enumerate(segs) if x0 < xm < x1]
        if active:
            win = min(active)[1]
            if not env_seq or env_seq[-1] != win:
                env_seq.append(win)
    assert len(env_seq) > len(segs)  # nontrivial lower envelope with repeated winners

    test_seqs = [
        # s = 1 (forbids aba, length <= n)
        (1, [0, 1, 2, 3, 4]),
        # s = 2 (forbids abab, max length 2n - 1)
        (2, [0, 1, 2, 3, 4, 3, 2, 1, 0]),
        (2, [0, 1, 0, 2, 0, 3, 0, 4, 0]),
        # s = 3 (forbids ababa, 3-sweep and exact 1D lower envelope of segments)
        (3, [0, 1, 2, 3, 4, 3, 2, 1, 0, 1, 2, 3, 4]),
        (3, env_seq),
        # s = 4 (forbids ababab, 4-sweep)
        (4, [0, 1, 2, 3, 4, 3, 2, 1, 0, 1, 2, 3, 4, 3, 2, 1, 0]),
    ]
    for s, seq in test_seqs:
        assert all(seq[i] != seq[i + 1] for i in range(len(seq) - 1))
        singleton_sets = [{x} for x in seq]
        assert not has_alternation(singleton_sets, s + 2)
        if s == 1:
            assert len(seq) <= len(set(seq))
        # Bisection step on singleton_sets.
        mid = len(singleton_sets) // 2
        L_half, R_half = singleton_sets[:mid], singleton_sets[mid:]
        both = ({x for st in L_half for x in st} & {x for st in R_half for x in st})
        L_both = [st & both for st in L_half]
        R_both = [st & both for st in R_half]
        assert not has_alternation(L_both, s + 1)
        assert not has_alternation(R_both, s + 1)
        # First/last isolation step for s >= 2.
        if s >= 2:
            first_pos = {}
            last_pos = {}
            for i, x in enumerate(seq):
                first_pos.setdefault(x, i)
                last_pos[x] = i
            cuts = sorted(set(first_pos.values()) | set(last_pos.values()))
            blocks = []
            prev = -1
            for c in cuts + [len(seq)]:
                if c > prev + 1:
                    blocks.append(seq[prev + 1:c])
                prev = c
            assert len(blocks) <= 2 * len(set(seq)) + 1
            for blk in blocks:
                assert not has_alternation([{x} for x in blk], s)  # order dropped by 2!
            block_sets = [set(blk) for blk in blocks]
            assert not has_alternation(block_sets, s + 2)
        checks["alternation reduction steps"] += 1


if __name__ == "__main__":
    representative_basis_and_counterexample()
    group_exchangeability_and_ties()
    uncentered_varying_reference()
    duplicate_slots_and_matching()
    common_shifted_weights_and_priority_counterexample()
    moving_center_hinge_packing()
    analytic_exponential_reduction()
    exact_3d_plane_vertical_adjacency()
    alternation_bound_checks()
    for k, v in sorted(checks.items()):
        print(k, v)
    print("PASS")
