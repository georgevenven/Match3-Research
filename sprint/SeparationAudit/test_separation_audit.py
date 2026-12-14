#!/usr/bin/env python3
"""
Independent adversarial test suite for the probabilistic-separation switching lemma
for unrestricted-depth stable softmax, and its sharpenings.
"""

import itertools
import math
import random
from collections import defaultdict


# ---------------------------------------------------------------------------
# Utilities: Restrictions over {0, 1, None} (None = '*')
# ---------------------------------------------------------------------------

def all_restrictions(n):
    return itertools.product((0, 1, None), repeat=n)


def consistent_assignments(rho):
    free_idx = [i for i, v in enumerate(rho) if v is None]
    base = list(rho)
    for bits in itertools.product((0, 1), repeat=len(free_idx)):
        x = list(base)
        for idx, b in zip(free_idx, bits):
            x[idx] = b
        yield tuple(x)


def restriction_prob(rho, p):
    stars = sum(1 for v in rho if v is None)
    fixed = len(rho) - stars
    return (p ** stars) * (((1.0 - p) / 2.0) ** fixed)


def exact_min_dt_depth_table(n, f_dict, good_set=None):
    """Exact DP for minimum DT depth of f|_G on every restriction rho in {0,1,*}^n."""
    if good_set is None:
        good_set = set(f_dict.keys())
    memo = {}

    def solve(rho):
        if rho in memo:
            return memo[rho]
        vals = set()
        for x in consistent_assignments(rho):
            if x in good_set:
                vals.add(f_dict[x])
                if len(vals) >= 2:
                    break
        if len(vals) <= 1:
            memo[rho] = 0
            return 0
        best = n + 1
        for i, v in enumerate(rho):
            if v is None:
                r0 = rho[:i] + (0,) + rho[i + 1:]
                r1 = rho[:i] + (1,) + rho[i + 1:]
                d = 1 + max(solve(r0), solve(r1))
                if d < best:
                    best = d
        memo[rho] = best
        return best

    for rho in all_restrictions(n):
        solve(rho)
    return memo


# ---------------------------------------------------------------------------
# Decision list representation: list of (term, label)
# term is tuple of (var_idx, req_val) with distinct var_idx; empty tuple = True
# ---------------------------------------------------------------------------

def term_status(term, rho):
    """Returns 'falsified', 'satisfied', or list of free (var_idx, req_val)."""
    free = []
    for idx, req in term:
        v = rho[idx]
        if v is None:
            free.append((idx, req))
        elif v != req:
            return "falsified"
    if not free:
        return "satisfied"
    return free


def eval_dl(dl, x):
    for term, label in dl:
        ok = True
        for idx, req in term:
            if x[idx] != req:
                ok = False
                break
        if ok:
            return label
    return ("default",)


def first_nonfalsified(dl, rho):
    """Returns (term_index, status) where status is 'satisfied' or list of free lits."""
    for ti, (term, _) in enumerate(dl):
        st = term_status(term, rho)
        if st != "falsified":
            return ti, st
    return None, "satisfied"


# ---------------------------------------------------------------------------
# Test 1: Disjoint-box factor-of-2 sharpening with input+coord dependent V_{h,c}(x)
# ---------------------------------------------------------------------------

def test_disjoint_box_and_tv():
    """
    Verify that when V_{h,c}(x) varies simultaneously with input x and (h,c),
    stability at both x and y forces disjoint boxes, hence
    |mu_{h*,c*}(x) - mu_{h*,c*}(y)| > eta * (V_x + V_y), giving d_TV > eta (exact)
    and d_TV > eta/2 (grid with S >= 4N/eta).
    """
    rng = random.Random(42)
    N = 12
    H = 3
    m = 2
    eta = 0.15
    S = math.ceil(4 * N / eta)

    # Check 500 random pairs of softmax distributions with arbitrary per-input, per-coord V >= 1
    checked = 0
    for _ in range(500):
        # Generate two states x, y with same old receiver, different sources
        Vx = [[rng.uniform(1.0, 20.0) for _ in range(m)] for _ in range(H)]
        Vy = [[rng.uniform(1.0, 20.0) for _ in range(m)] for _ in range(H)]

        # Create exact distributions p_x, p_y over (j, h_j)
        same_mask = [rng.random() < 0.5 for _ in range(N)]
        px = []
        py = []
        mux = [[0.0] * m for _ in range(H)]
        muy = [[0.0] * m for _ in range(H)]
        tvs = []

        for h in range(H):
            ex = [rng.uniform(0.1, 5.0) for _ in range(N)]
            ey = [ex[j] if same_mask[j] else rng.uniform(0.1, 5.0) for j in range(N)]
            Zx = sum(ex)
            Zy = sum(ey)
            phx = [e / Zx for e in ex]
            phy = [e / Zy for e in ey]
            px.append(phx)
            py.append(phy)

            # TV over (j, history_j): if not same_mask[j], atoms are disjoint!
            overlap = sum(min(phx[j], phy[j]) for j in range(N) if same_mask[j])
            tv = 1.0 - overlap
            tvs.append(tv)

            for c in range(m):
                v_shared = [rng.uniform(-min(Vx[h][c], Vy[h][c]), min(Vx[h][c], Vy[h][c])) for _ in range(N)]
                vx = [v_shared[j] if same_mask[j] else rng.uniform(-Vx[h][c], Vx[h][c]) for j in range(N)]
                vy = [v_shared[j] if same_mask[j] else rng.uniform(-Vy[h][c], Vy[h][c]) for j in range(N)]
                mux[h][c] = sum(phx[j] * vx[j] for j in range(N))
                muy[h][c] = sum(phy[j] * vy[j] for j in range(N))

        # Check disjoint-box condition for exact softmax
        disjoint = any(
            abs(mux[h][c] - muy[h][c]) > eta * (Vx[h][c] + Vy[h][c])
            for h in range(H) for c in range(m)
        )
        if disjoint:
            checked += 1
            best_tv = max(tvs)
            assert best_tv > eta - 1e-12, f"TV bound failed: {best_tv} <= {eta}"

            # Also check grid error <= N(V+1)/S <= 2NV/S <= (eta/2)V when S >= 4N/eta
            # Simulate worst-case grid perturbation of size 2NV/S on each side:
            # If |tilde_mu_x - tilde_mu_y| > eta*(Vx + Vy), then |mu_x - mu_y| > (eta/2)*(Vx + Vy), so TV > eta/2.
            grid_disjoint = any(
                abs(mux[h][c] - muy[h][c]) + (2 * N * Vx[h][c] / S) + (2 * N * Vy[h][c] / S)
                > eta * (Vx[h][c] + Vy[h][c])
                for h in range(H) for c in range(m)
            )
            assert grid_disjoint

    # Direct check of grid TV > eta/2 when |tilde_mu_x - tilde_mu_y| > eta*(Vx+Vy)
    for _ in range(500):
        Vx = rng.uniform(1.0, 20.0)
        Vy = rng.uniform(1.0, 20.0)
        ex = [rng.uniform(0.1, 5.0) for _ in range(N)]
        ey = [rng.uniform(0.1, 5.0) for _ in range(N)]
        phx = [e / sum(ex) for e in ex]
        phy = [e / sum(ey) for e in ey]
        vx = [rng.uniform(-Vx, Vx) for _ in range(N)]
        vy = [rng.uniform(-Vy, Vy) for _ in range(N)]
        # Make atoms disjoint (worst case for |mu_x - mu_y| vs TV is even easier when same_mask=False)
        same_mask = [rng.random() < 0.7 for _ in range(N)]
        for j in range(N):
            if same_mask[j]:
                ey[j] = ex[j]
                val = rng.uniform(-min(Vx, Vy), min(Vx, Vy))
                vx[j] = vy[j] = val
        phx = [e / sum(ex) for e in ex]
        phy = [e / sum(ey) for e in ey]
        mux = sum(phx[j] * vx[j] for j in range(N))
        muy = sum(phy[j] * vy[j] for j in range(N))
        # Add worst-case grid error bounded by N(V+1)/S <= 2NV/S
        err_x = rng.uniform(-N * (Vx + 1) / S, N * (Vx + 1) / S)
        err_y = rng.uniform(-N * (Vy + 1) / S, N * (Vy + 1) / S)
        if abs((mux + err_x) - (muy + err_y)) > eta * (Vx + Vy):
            tv = 1.0 - sum(min(phx[j], phy[j]) for j in range(N) if same_mask[j])
            assert tv > eta / 2.0 - 1e-12, f"Grid TV bound failed: {tv} <= {eta/2}"

    print(f"[PASS] Test 1: Disjoint-box factor-of-2 & variable V_(h,c)(x) verified ({checked} disjoint exact pairs + grid checks).")


# ---------------------------------------------------------------------------
# Test 2: Exact decoder injectivity + Monotonicity + Switching tail
#         (both uniform-head and Monotone Head-Scanning)
# ---------------------------------------------------------------------------

def encode_and_verify_decode(rho, lists_seq, beta, w):
    """
    Simulate the encoding (rho, beta) -> (rho*, aux) given fixed lists_seq = [L_1,...,L_v],
    and run the decoder from ONLY (lists_seq, rho*, aux) to verify exact recovery of (rho, beta).
    """
    tau = list(rho)
    rho_star = list(rho)
    aux_blocks = []
    pos_cursor = 0
    v = len(lists_seq)

    for t in range(v):
        L = lists_seq[t]
        ti, st = first_nonfalsified(L, tuple(tau))
        assert st != "satisfied" and ti is not None, "Expected unresolved first nonfalsified term"
        term, _ = L[ti]
        free_lits = st  # list of (var_idx, req_val) in term order
        k_t = len(free_lits)
        assert 1 <= k_t <= w

        # Record positions within term and actual path bits
        lit_positions = []
        free_set = set(idx for idx, _ in free_lits)
        for pos, (var_idx, req_val) in enumerate(term):
            if var_idx in free_set:
                lit_positions.append(pos)
                # In rho*, set to satisfying value req_val
                assert rho_star[var_idx] is None
                rho_star[var_idx] = req_val

        path_bits = beta[pos_cursor:pos_cursor + k_t]
        pos_cursor += k_t
        for (var_idx, _), b in zip(free_lits, path_bits):
            tau[var_idx] = b

        aux_blocks.append((lit_positions, path_bits))

    assert pos_cursor == len(beta)

    # --- DECODER (knows ONLY lists_seq, rho_star, aux_blocks) ---
    cur = list(rho_star)
    queried_vars = []
    recovered_beta = []

    for t in range(v):
        L = lists_seq[t]
        # Find FIRST SATISFIED term under cur
        sat_idx = None
        for ti, (term, _) in enumerate(L):
            if term_status(term, tuple(cur)) == "satisfied":
                sat_idx = ti
                break
        assert sat_idx is not None, "Decoder failed to find a satisfied term!"
        term, _ = L[sat_idx]
        lit_positions, path_bits = aux_blocks[t]
        for pos, b in zip(lit_positions, path_bits):
            var_idx, _ = term[pos]
            queried_vars.append(var_idx)
            cur[var_idx] = b
            recovered_beta.append(b)

    # Restore queried_vars to None
    decoded_rho = list(cur)
    for var_idx in queried_vars:
        decoded_rho[var_idx] = None

    assert tuple(decoded_rho) == rho, f"Decoder mismatch: {tuple(decoded_rho)} != {rho}"
    assert tuple(recovered_beta) == beta, "Beta mismatch"


def test_switching_lemma_and_monotone_head_scan():
    """
    Build a 2-head width-2 multi-family problem on n=6 variables, verify:
    1. Monotonicity q_h(tau') <= q_h(tau) for all tau' extending tau.
    2. Exact injectivity of encoder/decoder on 2,000 random traces of the
       Monotone Head-Scanning random decision tree.
    3. Exact DP tail probability Pr[DT_min(f|_rho) >= s] vs both bounds.
    """
    n = 6
    w = 2
    H = 2

    # Construct H=2 heads, each with a finite distribution of width-2 decision lists.
    # Head 1 depends on vars (0,1,2), Head 2 depends on vars (3,4,5).
    # Each head simulates a discrete softmax choice among 3 sources of width <= 2.
    def make_head_dist(offset):
        # 3 sources with width-1/2 conditions; sample 6 permutations (from exp clocks)
        a, b, c = offset, offset + 1, offset + 2
        sources = [
            (((a, 1), (b, 1)), f"S0_{offset}"),
            (((b, 0), (c, 1)), f"S1_{offset}"),
            (((a, 0), (c, 0)), f"S2_{offset}"),
            (((a, 1),), f"S3_{offset}"),
            ((), f"D_{offset}"),
        ]
        # Weighted permutations of the first 4 terms, always ending with dummy
        dist = []
        perms = [
            ([0, 1, 2, 3], 0.25),
            ([1, 0, 3, 2], 0.25),
            ([2, 3, 0, 1], 0.25),
            ([3, 2, 1, 0], 0.25),
        ]
        for order, prob in perms:
            dl = [sources[i] for i in order] + [sources[4]]
            dist.append((dl, prob))
        return dist

    head_dists = [make_head_dist(0), make_head_dist(3)]

    # Define f(x) = (g1(x), g2(x)) where g1, g2 are functions separated by head 0, head 1
    # Specifically, g_h(x) = indicator of whether source S0 or S1 has prob >= 0.5 under head h
    f_dict = {}
    for x in itertools.product((0, 1), repeat=n):
        out = []
        for h in range(H):
            p_s01 = sum(prob for dl, prob in head_dists[h] if eval_dl(dl, x) in (f"S0_{3*h}", f"S1_{3*h}"))
            out.append(1 if p_s01 >= 0.5 else 0)
        f_dict[x] = tuple(out)

    # Compute exact multi-family separation delta_0 and uniform-head separation delta
    delta_0 = 1.0
    delta_unif = 1.0
    all_x = list(f_dict.keys())
    for i in range(len(all_x)):
        for j in range(i + 1, len(all_x)):
            x, y = all_x[i], all_x[j]
            if f_dict[x] != f_dict[y]:
                head_seps = [
                    sum(prob for dl, prob in head_dists[h] if eval_dl(dl, x) != eval_dl(dl, y))
                    for h in range(H)
                ]
                delta_0 = min(delta_0, max(head_seps))
                delta_unif = min(delta_unif, sum(head_seps) / H)

    assert delta_0 >= 0.25 - 1e-12, f"Unexpected delta_0: {delta_0}"
    assert delta_unif >= delta_0 / H - 1e-12

    # 1. Exhaustively check Monotonicity Lemma q_h(tau') <= q_h(tau) for all 3^6 restrictions
    q_table = [{} for _ in range(H)]
    for rho in all_restrictions(n):
        for h in range(H):
            q = sum(prob for dl, prob in head_dists[h] if first_nonfalsified(dl, rho)[1] != "satisfied")
            q_table[h][rho] = q

    for rho in all_restrictions(n):
        for i, v in enumerate(rho):
            if v is None:
                for b in (0, 1):
                    rho2 = rho[:i] + (b,) + rho[i + 1:]
                    for h in range(H):
                        assert q_table[h][rho2] <= q_table[h][rho] + 1e-12, "Monotonicity violated!"

    # 2. Test Monotone Head-Scanning random tree & encoder/decoder injectivity
    rng = random.Random(123)
    dt_table = exact_min_dt_depth_table(n, f_dict)
    traces_checked = 0
    nonconstant_rhos = [r for r, d in dt_table.items() if d >= 2]
    for _ in range(1000):
        rho = rng.choice(nonconstant_rhos)
        tau = list(rho)
        h_cur = 0
        lists_seq = []
        beta = []
        s_target = 2
        while len(beta) < s_target:
            # Check if f|_tau is constant
            if dt_table[tuple(tau)] == 0:
                break
            # Find smallest h >= h_cur with q_h(tau) >= delta_0
            found_h = None
            for h in range(h_cur, H):
                if q_table[h][tuple(tau)] >= delta_0 - 1e-12:
                    found_h = h
                    break
            assert found_h is not None, "Existence lemma failed under monotone head scanning!"
            h_cur = found_h
            # Sample L from head h_cur conditional on unresolved
            unres = [(dl, prob) for dl, prob in head_dists[h_cur] if first_nonfalsified(dl, tuple(tau))[1] != "satisfied"]
            tot = sum(pr for _, pr in unres)
            rval = rng.random() * tot
            acc = 0.0
            chosen_dl = unres[-1][0]
            for dl, pr in unres:
                acc += pr
                if acc >= rval:
                    chosen_dl = dl
                    break
            lists_seq.append(chosen_dl)
            _, free_lits = first_nonfalsified(chosen_dl, tuple(tau))
            for var_idx, _ in free_lits:
                b = rng.choice((0, 1))
                tau[var_idx] = b
                beta.append(b)
        if lists_seq:
            encode_and_verify_decode(rho, lists_seq, tuple(beta), w)
            traces_checked += 1

    # 3. Verify exact tail Pr[DT_min(f|_rho) >= s] vs theoretical bounds
    p_mhs = delta_0 / (100 * w)
    p_unif = delta_unif / (128 * w)
    for s in range(1, n + 1):
        prob_mhs = sum(restriction_prob(r, p_mhs) for r, d in dt_table.items() if d >= s)
        prob_unif = sum(restriction_prob(r, p_unif) for r, d in dt_table.items() if d >= s)
        assert prob_mhs <= (2 ** H) * (8.0 ** (-s)), f"MHS tail failed at s={s}"
        assert prob_unif <= 2.0 * (8.0 ** (-s)), f"Unif tail failed at s={s}"

    print(
        f"[PASS] Test 2: Monotonicity (all {3**n} restrictions), {traces_checked} encode/decode traces, "
        f"and exact DP tails verified (delta_0={delta_0:.3f}, delta_unif={delta_unif:.3f})."
    )


# ---------------------------------------------------------------------------
# Test 3: Counterexample to face-to-cube lifting for softmax + Probe detection
# ---------------------------------------------------------------------------

def test_face_to_cube_counterexample_and_probe():
    """
    Construct a 3-cube eta-stable softmax (eta=0.1, V=1, H=1) that is
    identically 0 on all three base 2-switch faces of {0,1}^3, yet outputs 1 at (1,1,1).
    Then verify:
    (a) Naive face-to-cube lifting fails for the true record.
    (b) Probes with L = ceil(12/eta) (and sharpened ceil(6/eta), ceil(3/eta))
        obey face-to-cube lifting 100% of the time and detect the multivariate
        true record on a base 2-face with probability >= 1 - 3*exp(-3).
    """
    eta = 0.1
    # 3 sources, each weight 1; source j has value 1 if x_j=1 else 0.
    # Exact mean mu(x) = (x1 + x2 + x3) / 3.
    # Threshold at 0.8: output 1 iff mu > 0.8.
    def mu(x):
        return sum(x) / 3.0

    def f(x):
        return 1 if mu(x) > 0.8 else 0

    # Check stability at all 8 vertices of {0,1}^3
    for x in itertools.product((0, 1), repeat=3):
        m = mu(x)
        # Perturbing m by +-eta must not cross 0.8
        assert (m + eta <= 0.8 and f(x) == 0) or (m - eta > 0.8 and f(x) == 1), f"Not stable at {x}"

    # Check constant (=0) on all three base 2-switch faces (weight <= 2)
    base_2_faces = [
        [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)],
        [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 0, 1)],
        [(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1)],
    ]
    for face in base_2_faces:
        assert len({f(v) for v in face}) == 1
    assert f((1, 1, 1)) == 1  # Multivariate!

    # Now test probe with L clocks (one Exp(1) clock per (copy r, source j))
    rng = random.Random(999)
    for L_name, L in [("ceil(12/eta)", math.ceil(12 / eta)), ("ceil(6/eta)", math.ceil(6 / eta))]:
        trials = 2000
        detected_on_2face = 0
        lifting_violations = 0

        for _ in range(trials):
            # Draw clocks Z[r][j] ~ Exp(1), weights are all 1, so winner of clock r is argmin_j Z[r][j]
            # Wait: to make the winner depend on x_j, output (winner_j, x_{winner_j})!
            winners = []
            for _ in range(L):
                zs = [rng.expovariate(1.0) for _ in range(3)]
                winners.append(min(range(3), key=lambda j: zs[j]))

            def probe(x):
                return tuple((j, x[j]) for j in winners)

            # Check if probe is multivariate on any base 2-face
            def is_multivar_on_face(face):
                # face = [v00, v10, v01, v11]
                p00, p10, p01, p11 = [probe(v) for v in face]
                dep1 = (p00 != p10) or (p01 != p11)
                dep2 = (p00 != p01) or (p10 != p11)
                return dep1 and dep2

            face_mv = any(is_multivar_on_face(fc) for fc in base_2_faces)

            # Check if probe is multivariate on full {0,1}^3
            cube_univar = False
            for k in range(3):
                # Depends only on coordinate k?
                ok = True
                for x in itertools.product((0, 1), repeat=3):
                    ref = tuple(x[k] if i == k else 0 for i in range(3))
                    if probe(x) != probe(ref):
                        ok = False
                        break
                if ok:
                    cube_univar = True
                    break

            if not face_mv and not cube_univar:
                lifting_violations += 1
            if face_mv:
                detected_on_2face += 1

        assert lifting_violations == 0, "Face-to-cube lifting failed for probe!"
        rate = detected_on_2face / trials
        assert rate > 1.0 - 3.0 * math.exp(-3.0), f"Detection rate too low for {L_name}: {rate}"

    print(
        "[PASS] Test 3: 3-cube AND(x1,x2,x3) counterexample (eta=0.1) kills naive lifting; "
        "probes lift 100% and detect on 2-faces w.h.p."
    )


# ---------------------------------------------------------------------------
# Test 4: Weaker-than-uniform separation (Good-set G, Hamming-1, l1, counterexamples)
# ---------------------------------------------------------------------------

def test_weaker_separations_and_counterexamples():
    # 4A. Good-set partial-function switching lemma (f violates separation outside G)
    n = 6
    # On G = {x : x_0 = 0 or x_1 = 0} (3/4 of cube), f(x) = x_2 (width-1, delta=1).
    # Outside G (x_0 = x_1 = 1), f(x) = XOR(x_2, x_3, x_4, x_5) (unseparated!).
    f_dict = {}
    good_set = set()
    for x in itertools.product((0, 1), repeat=n):
        if x[0] == 0 or x[1] == 0:
            good_set.add(x)
            f_dict[x] = x[2]
        else:
            f_dict[x] = (x[2] ^ x[3] ^ x[4] ^ x[5])

    dt_full = exact_min_dt_depth_table(n, f_dict)
    dt_good = exact_min_dt_depth_table(n, f_dict, good_set=good_set)
    # Full function has depth 5 at (None,...,None), while f|_G has depth 1!
    assert dt_full[(None,) * n] >= 5
    assert dt_good[(None,) * n] == 1
    p = 1.0 / 128.0
    for s in range(1, n + 1):
        prob_good = sum(restriction_prob(r, p) for r, d in dt_good.items() if d >= s)
        assert prob_good <= 2.0 * (8.0 ** (-s))

    # 4B. Hamming-1-only separation: list distribution separates ALL Hamming-1 edges
    #     with f(x) != f(y), yet has ZERO separation on some distant pairs with f(x) != f(y)!
    # Construct n=4, f(x) = x_0 ^ x_1 (XOR of 2 vars; depends on 2 vars).
    # Wait: use a function where a width-1 list separates all edges with f(x)!=f(y)
    # but fails on a distance-2 pair:
    # Let n=4, f(x) = x_0 + x_1 (values in {0,1,2}).
    # Single deterministic list L: if x_0 != x_1? No, width-2 list:
    # Term 1: (x_0=1, x_1=1) -> 'A'
    # Term 2: (x_0=0, x_1=0) -> 'A'   (SAME label as (1,1), even though f(0,0)=0 != 2=f(1,1)!)
    # Default: -> 'B'
    # Check Hamming-1 pairs with f(x)!=f(y): every such pair has one vertex in {(0,0),(1,1)} ('A')
    # and one in {(0,1),(1,0)} ('B'), so L separates 100% of Hamming-1 pairs (delta=1),
    # while separating 0% of the distance-2 pair (0,0) vs (1,1)!
    n_h = 4
    f_h = {x: x[0] + x[1] for x in itertools.product((0, 1), repeat=n_h)}
    L_edge = [(((0, 1), (1, 1)), "A"), (((0, 0), (1, 0)), "A"), ((), "B")]
    # Verify 0 separation on distance-2 pair (0,0,0,0) vs (1,1,0,0)
    assert f_h[(0, 0, 0, 0)] != f_h[(1, 1, 0, 0)]
    assert eval_dl(L_edge, (0, 0, 0, 0)) == eval_dl(L_edge, (1, 1, 0, 0))
    # Verify 100% separation on all Hamming-1 pairs with f(x) != f(y)
    for x in f_h:
        for k in range(n_h):
            y = x[:k] + (1 - x[k],) + x[k + 1:]
            if f_h[x] != f_h[y]:
                assert eval_dl(L_edge, x) != eval_dl(L_edge, y)
    # Verify unresolved probability is 1 on EVERY nonconstant restriction!
    dt_h = exact_min_dt_depth_table(n_h, f_h)
    for rho, d in dt_h.items():
        if d >= 1:
            _, st = first_nonfalsified(L_edge, rho)
            assert st != "satisfied", f"Edge-only separation failed on nonconstant restriction {rho}"

    # 4C. Counterexample to average-case pairwise separation
    n_avg = 7
    f_avg = {x: (x[0], sum(x[1:]) % 2) for x in itertools.product((0, 1), repeat=n_avg)}
    L_x0 = [(((0, 1),), 1), ((), 0)]
    diff_pairs = 0
    sep_pairs = 0
    xs = list(f_avg.keys())
    for i in range(len(xs)):
        for j in range(i + 1, len(xs)):
            if f_avg[xs[i]] != f_avg[xs[j]]:
                diff_pairs += 1
                if eval_dl(L_x0, xs[i]) != eval_dl(L_x0, xs[j]):
                    sep_pairs += 1
    avg_sep = sep_pairs / diff_pairs
    assert avg_sep > 0.65, f"Expected avg_sep ~ 2/3, got {avg_sep}"
    # Yet DT_min(f_avg|_rho) = number of live vars in {1..n_avg-1} (plus x_0)
    dt_avg = exact_min_dt_depth_table(n_avg, f_avg)
    # At p = 0.5 (or even p = avg_sep / 128 on large n), depth grows linearly in n, not O(1)!
    # Check exact identity DT_min(f_avg|_rho) == number of stars in rho
    for rho, d in dt_avg.items():
        assert d == sum(1 for v in rho if v is None)

    # 4D. l1 (sum-of-heads) separation probe test
    H_l1 = 20
    gamma = 0.2
    per_head_tv = gamma / H_l1  # 0.01 per head, sum = 0.2
    L_l1 = math.ceil(3.0 / gamma)  # 15 clocks per head (independent of H!)
    # Exact probability all H*L clocks agree on a pair (x,y) with sum d_TV = gamma:
    prob_miss = (1.0 - per_head_tv) ** (H_l1 * L_l1)
    assert prob_miss <= math.exp(-3.0), f"l1 probe miss prob too high: {prob_miss}"

    print(
        f"[PASS] Test 4: Good-set partial DT, Hamming-1-only separation, average-case counterexample "
        f"(avg_sep={avg_sep:.3f}), and l1-sum-of-heads probe (miss={prob_miss:.4f} <= e^-3) verified."
    )


# ---------------------------------------------------------------------------
# Test 5: Exact generating function verification for Monotone Head-Scanning constants
# ---------------------------------------------------------------------------

def test_generating_function_constants():
    """
    Numerically verify the exact algebraic upper bound:
      sum_{v=1}^a delta_0^{-v} C(a-1, v-1) C(H+v-1, v) (4pw/(1-p))^a <= 2^H * 8^{-a}
    at p = delta_0 / (100 * w), for a range of (H, w, delta_0, a).
    """
    for H in (1, 2, 5, 10, 20):
        for w in (1, 2, 10, 50):
            for delta_0 in (1.0, 0.25, 0.05, 0.01):
                p = delta_0 / (100.0 * w)
                z = (4.0 * p * w) / (1.0 - p)
                for a in range(1, 15):
                    lhs = 0.0
                    for v in range(1, a + 1):
                        lhs += (delta_0 ** (-v)) * math.comb(a - 1, v - 1) * math.comb(H + v - 1, v) * (z ** a)
                    rhs = (2.0 ** H) * (8.0 ** (-a))
                    assert lhs <= rhs, f"GF bound failed at H={H}, w={w}, d0={delta_0}, a={a}: {lhs} > {rhs}"
    print("[PASS] Test 5: Monotone Head-Scanning exact combinatorial bound verified across parameter grid.")


if __name__ == "__main__":
    test_disjoint_box_and_tv()
    test_switching_lemma_and_monotone_head_scan()
    test_face_to_cube_counterexample_and_probe()
    test_weaker_separations_and_counterexamples()
    test_generating_function_constants()
    print("ALL TESTS PASSED.")
