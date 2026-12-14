"""Adversarial verification suite for sprint/ranked.md, tmp/quotas.md, and sprint/gt-product.md.
Python 3 standard library only (exact integer/Fraction/high-precision Decimal arithmetic).
"""
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, floor, log, log2, sqrt
from random import Random

getcontext().prec = 150

R = Random(20261213)
stats = Counter()


# ============================================================================
# TEST 1: Combined-Head Quota Switching Lemma (4) — Exact Injectivity & Tails
# ============================================================================

def eval_term(rho, term):
    """Return 'true', 'false', or 'open' for conjunction `term` under restriction `rho` (-1 = *)."""
    open_pos = []
    for idx, (var, val) in enumerate(term):
        if rho[var] == -1:
            open_pos.append(idx)
        elif rho[var] != val:
            return "false", ()
    if not open_pos:
        return "true", ()
    return "open", tuple(open_pos)


def quota_canonical_longest(lists, quotas, rho):
    """Canonical multi-list quota decision tree: returns (longest_path, depth).
    Each path step is (list_idx, term_idx, zero_hits_before, open_pos, branch_bits).
    """
    H = len(lists)

    def rec(state_rho, h, t_idx, rem, z_before):
        # Advance across lists whose quota is met
        while h < H and rem == 0:
            h += 1
            t_idx = 0
            if h < H:
                rem = quotas[h]
        if h >= H:
            return (), 0

        # Scan list h from t_idx
        while True:
            while h < H and rem == 0:
                h += 1
                t_idx = 0
                if h < H:
                    rem = quotas[h]
            if h >= H:
                return (), 0
            if t_idx >= len(lists[h]):
                # Exhausted list (should not happen if padded with true dummies)
                h += 1
                t_idx = 0
                if h < H:
                    rem = quotas[h]
                continue
            term = lists[h][t_idx]
            status, open_pos = eval_term(state_rho, term)
            if status == "false":
                t_idx += 1
            elif status == "true":
                rem -= 1
                z_before += 1
                t_idx += 1
            else:
                # Unresolved term: query ALL free variables in one block
                d = len(open_pos)
                best_path, best_len = (), -1
                for bits in product((0, 1), repeat=d):
                    nxt = list(state_rho)
                    sat = True
                    for pos, b in zip(open_pos, bits):
                        var, req = term[pos]
                        nxt[var] = b
                        if b != req:
                            sat = False
                    nxt_rem = rem - 1 if sat else rem
                    sub_path, sub_len = rec(tuple(nxt), h, t_idx + 1, nxt_rem, 0)
                    if sub_len + d > best_len:
                        best_len = sub_len + d
                        best_path = ((h, t_idx, z_before, open_pos, bits),) + sub_path
                return best_path, best_len

    return rec(tuple(rho), 0, 0, quotas[0] if H else 0, 0)


def quota_encode(lists, rho, path, s):
    """Encode restriction rho using the first prefix of blocks reaching >= s queried bits."""
    x = list(rho)
    msg = []
    a = 0
    for h, t_idx, z_before, open_pos, bits in path:
        term = lists[h][t_idx]
        msg.append((z_before, open_pos, bits))
        for pos in open_pos:
            var, req = term[pos]
            assert x[var] == -1, "Variable queried twice!"
            x[var] = req  # artificially set to satisfy term
            a += 1
        if a >= s:
            break
    assert a >= s
    return tuple(x), tuple(msg)


def quota_decode(lists, quotas, code):
    """Decode (rho_prime, msg) back to exact original rho."""
    x = list(code[0])
    msg = code[1]
    H = len(lists)
    h = 0
    t_idx = 0
    rem = quotas[0] if H else 0
    live = []

    for z_before, open_pos, bits in msg:
        skips_left = z_before
        while True:
            while h < H and rem == 0:
                h += 1
                t_idx = 0
                if h < H:
                    rem = quotas[h]
            assert h < H, "Decoder ran out of lists before finding block"
            term = lists[h][t_idx]
            status, _ = eval_term(x, term)
            if status == "false":
                t_idx += 1
                continue
            assert status == "true", "Expected satisfied term under encoded restriction"
            if skips_left > 0:
                skips_left -= 1
                rem -= 1
                t_idx += 1
                continue
            # Found the queried term!
            sat = True
            for pos, b in zip(open_pos, bits):
                var, req = term[pos]
                live.append(var)
                x[var] = b
                if b != req:
                    sat = False
            if sat:
                rem -= 1
            t_idx += 1
            break

    for var in live:
        x[var] = -1
    return tuple(x)


def test_quota_switching_lemma():
    """Exhaustive exact check of (4) on all 3^n restrictions for multi-list quota instances."""
    for n in range(3, 7):
        for trial in range(10):
            u = R.choice([1, 2])
            w = min(n, 2 * u)
            # Build 1 receiver list (quota 1) + 1..3 head lists with quotas in {0, 1, 2}
            num_heads = R.choice([1, 2, 3])
            quotas = [1] + [R.choice([0, 1, 2]) for _ in range(num_heads)]
            B = sum(quotas)
            lists = []
            # List 0: partition of cube (decision tree paths of depth <= u)
            # Plus arbitrary lists for heads, padded with true dummies ()
            for li, q in enumerate(quotas):
                terms = []
                n_terms = R.randint(2, 6)
                for _ in range(n_terms):
                    width = R.randint(1, w)
                    vars_chosen = sorted(R.sample(range(n), width))
                    terms.append(tuple((v, R.randrange(2)) for v in vars_chosen))
                # Pad with q true empty dummy terms at the end
                for _ in range(q):
                    terms.append(())
                lists.append(terms)

            # Exact probability denominator with p = 1 / (256 * u)
            # Pr(star) = 1/(256u), Pr(0) = Pr(1) = (256u - 1)/(512u)
            den = 512 * u
            num_star = 2
            num_bit = 256 * u - 1

            seen = [set() for _ in range(n)]
            tail_probs = [0] * n
            depth_sq_num = 0

            for rho in product((-1, 0, 1), repeat=n):
                path, depth = quota_canonical_longest(lists, quotas, rho)
                n_stars = rho.count(-1)
                wt = (num_star ** n_stars) * (num_bit ** (n - n_stars))
                depth_sq_num += wt * (depth * depth)
                assert depth <= n_stars
                for s in range(1, depth + 1):
                    code = quota_encode(lists, rho, path, s)
                    # Check sum of zero-query hits is strictly < B
                    assert sum(step[0] for step in code[1]) < B
                    assert code not in seen[s - 1], f"Collision at s={s}!"
                    seen[s - 1].add(code)
                    dec = quota_decode(lists, quotas, code)
                    assert dec == rho, f"Decode mismatch: {dec} != {rho}"
                    tail_probs[s - 1] += wt
                    stats["quota_injective_codes"] += 1

            total_wt = den ** n
            for s in range(1, n + 1):
                # Check Pr[depth >= s] <= 2^{B+1} * 4^{-s}
                assert tail_probs[s - 1] * (4 ** s) <= (2 ** (B + 1)) * total_wt
                stats["quota_exact_tails"] += 1
            # Check E[depth^2] <= 5 * B^2
            assert depth_sq_num <= 5 * (B * B) * total_wt
            stats["quota_second_moments"] += 1

    # Verify unconditional geometric growth A'_l / A'_{l-1} >= 256 for adversarial b sequences
    for N in [16, 64, 1024]:
        T = ceil(6 * log2(2 * N))
        for b_seq in [(0, 0, 0), (1000, 0, 1000), (0, 5000, 0, 1), (1, 1, 1, 1, 1)]:
            A_prev = 1
            prod_prev = 1
            for l, bl in enumerate(b_seq, start=1):
                A_l = (256 ** l) * (1 + bl) * prod_prev
                assert A_l >= 256 * A_prev
                prod_prev *= (1 + bl + T)
                A_prev = A_l
                stats["geometric_growth_checks"] += 1


# ============================================================================
# TEST 2: Correlated 5-Position Law — Exact Enumeration & Counterexample
# ============================================================================

def test_five_position_law():
    """Exact verification of the 5-position cube & conditional independence of background."""
    for M in [2, 3, 4, 5, 7]:
        # Alternatives: (z, X1^1, Y1^1=-z-X1^1, X2^1, Y2^1=-z-X2^1)
        alts = [
            (z, x1, (-z - x1) % M, x2, (-z - x2) % M)
            for z, x1, x2 in product(range(M), repeat=3)
        ]
        # Every pair among the 5 is exactly uniform on Z_M^2
        for i, j in combinations(range(5), 2):
            cnt = Counter((v[i], v[j]) for v in alts)
            assert len(cnt) == M * M and set(cnt.values()) == {M}
            stats["five_pos_pairwise_exact"] += 1

        # Negative control: omitting dummy base at target (fixing target=z)
        # makes (X1^1, Y1^1) completely deterministic given z (breaks pairwise law!)
        for z0 in range(M):
            cond_pair = {(v[1], v[2]) for v in alts if v[0] == z0}
            assert len(cond_pair) == M  # only M pairs instead of M^2!
        stats["five_pos_no_dummy_counterexample"] += 1

        # Conditional independence of an extra disjoint pair (a_d, b_d) != (1, 1) given z:
        for ad, bd in [(0, 0), (1, 0), (0, 1)]:
            # Generate all (z, X_d^0, X_d^1, Y_d^0) uniformly; Y_d^1 = (-z - X_d^1) % M
            joint = Counter()
            for z, x0, x1, y0 in product(range(M), repeat=4):
                y1 = (-z - x1) % M
                obs_left = x1 if ad else x0
                obs_right = y1 if bd else y0
                joint[(z, obs_left, obs_right)] += 1
            assert len(joint) == M ** 3 and set(joint.values()) == {M}
            stats["disjoint_background_indep"] += 1

        # Negative control: if (a_d, b_d) = (1, 1), observed pair is NOT independent of z!
        joint_11 = Counter()
        for z, x0, x1, y0 in product(range(M), repeat=4):
            y1 = (-z - x1) % M
            joint_11[(z, x1, y1)] += 1
        assert len(joint_11) == M ** 2  # NOT M^3!
        stats["intersecting_background_dep_control"] += 1


# ============================================================================
# TEST 3: Adaptive Elimination & Charging — Adversarial Stress + Counterexamples
# ============================================================================

class AdversarialRanked:
    """Ranked network supporting ties, dummy rejection thresholds, lossy local maps,
    and multiple sources sharing the same dependency bit.
    """
    def __init__(self, n, layers, seed, dummy_thresh=None):
        self.n = n
        self.layers = layers
        self.seed = seed
        self.dummy_thresh = dummy_thresh  # if set, sources below threshold lose to dummy
        self.intern = {}

    def stamp(self, key):
        return self.intern.setdefault(key, len(self.intern))

    def score(self, l, h, i, j, xi, xj):
        # Deliberately produce frequent score ties (mod 3), resolved strictly by -j
        return (hash((self.seed, l, h, i, j, xi, xj)) % 3, -j)

    def run(self, raw):
        xs = list(raw)
        old_rec = [self.stamp(("in", i, x)) for i, x in enumerate(xs)]
        history = []
        for l, widths in enumerate(self.layers):
            new_xs = []
            layer_hist = []
            for i in range(self.n):
                picks = []
                for h, k in enumerate(widths):
                    cands = []
                    for j in range(self.n):
                        sc = self.score(l, h, i, j, xs[i], xs[j])
                        cands.append((sc, j))
                    if self.dummy_thresh is not None:
                        # Add k copies of public dummy at threshold priority
                        for d_idx in range(k):
                            cands.append(((self.dummy_thresh, -(self.n + d_idx)), -1))
                    cands.sort(reverse=True)
                    chosen_js = tuple(j for _, j in cands[:k])
                    picks.append(chosen_js)
                seq = tuple((j, -1 if j == -1 else old_rec[j]) for p in picks for j in p)
                vis = tuple(-1 if j == -1 else xs[j] for p in picks for j in p)
                # Lossy 1-bit state map
                z = hash((self.seed, l, i, xs[i], vis)) & 1
                rec = self.stamp((l, i, old_rec[i], seq, z))
                layer_hist.append((rec, z, tuple(picks)))
                new_xs.append(z)
            history.append(layer_hist)
            old_rec = [q[0] for q in layer_hist]
            xs = new_xs
        return history


def local_dep_pairs(table, base, live):
    out = set()
    v0 = table[base]
    for a, b in combinations(live, 2):
        va = table[base ^ (1 << a)]
        vb = table[base ^ (1 << b)]
        vab = table[base ^ (1 << a) ^ (1 << b)]
        dep_a = (v0 != va) or (vb != vab)
        dep_b = (v0 != vb) or (va != vab)
        if dep_a and dep_b:
            out.add((a, b))
    return out


def support_vars(table, live):
    return {v for v in live if any((not (u >> v & 1)) and table[u] != table[u ^ (1 << v)] for u in table)}


def run_adaptive_elim_check(net, layers, pos, base, alts, cube):
    """Run the deterministic adaptive elimination protocol on an arbitrary k-bit cube,
    verifying: (a) flipping picked u ALWAYS changes chosen record, (b) every point x has
    a single-flip v on the (u, v) face at x (even if v only varies at x ^ (1<<u)),
    (c) pairwise-distinct charging of every reveal step to an original face at x.
    """
    n = net.n
    k_bits = len(pos)
    univ = tuple(range(k_bits))
    rows = {
        (l, i): {u: cube[u][l][i][0] for u in range(1 << k_bits)}
        for l in range(len(layers))
        for i in range(n)
    }

    def elim(domain, live, path):
        sub = {z: {u: t[u] for u in domain} for z, t in rows.items()}
        own = {z: support_vars(t, live) for z, t in sub.items()}
        chosen = next((z for z in sorted(sub) if len(own[z]) >= 2), None)
        if chosen is None:
            assert all(len(s) <= 1 for s in own.values())
            for x in domain:
                charged = set()
                for step_idx, (u_bit, rec_key) in enumerate(path):
                    before = {w for w, _ in path[:step_idx]}
                    avail = [
                        p for p in local_dep_pairs(rows[rec_key], x, univ)
                        if u_bit in p and before.isdisjoint(p)
                    ]
                    assert avail, f"No valid charging pair for step {step_idx} at x={x}"
                    pair = min(avail)
                    assert pair not in charged
                    charged.add(pair)
                assert len(charged) == len(path)
                stats["elim_charging_replays"] += 1
            return

        l, i = chosen
        init_dep = {v for v in live if pos[v] == i and alts[v] != base[i]}
        recv_dep = own[l - 1, i] if l > 0 else init_dep
        if recv_dep:
            picked = next(iter(recv_dep))
            stats["elim_case_receiver"] += 1
        else:
            prev_rec = {
                j: {
                    u: (cube[u][l - 1][j][0] if l > 0 else (
                        alts[pos.index(j)] if j in pos and ((u >> pos.index(j)) & 1) else base[j]
                    ))
                    for u in domain
                }
                for j in range(n)
            }
            old_dep = {j: support_vars(t, live) for j, t in prev_rec.items()}
            # Track how often multiple sources share the same dependency bit!
            bit_mult = Counter(next(iter(s)) for s in old_dep.values() if s)
            if any(c >= 2 for c in bit_mult.values()):
                stats["elim_shared_bit_multiple_sources"] += 1

            def st(u, j):
                return cube[u][l - 1][j][1] if l > 0 else prev_rec[j][u]

            picked = None
            for h in range(len(layers[l])):
                def head_view(u):
                    return tuple(
                        (j, -1 if j == -1 else prev_rec[j][u])
                        for j in cube[u][l][i][2][h]
                    )
                if len({head_view(u) for u in domain}) <= 1:
                    continue
                # Maximize priority over ALL variable sources and ALL domain settings
                best_sc, best_j = max(
                    (net.score(l, h, i, j, st(u, i), st(u, j)), j)
                    for j in range(n) if old_dep[j] for u in domain
                )
                picked = next(iter(old_dep[best_j]))
                stats["elim_case_maximizer"] += 1
                break
            assert picked is not None

        # Verify: flipping picked ALWAYS changes chosen record on domain
        assert all(sub[chosen][u] != sub[chosen][u ^ (1 << picked)] for u in domain)
        # Check cases where v ONLY changes chosen at x^(1<<picked) and NOT at x itself!
        for x in domain:
            x_flip = x ^ (1 << picked)
            v_at_x = [v for v in live if v != picked and sub[chosen][x] != sub[chosen][x ^ (1 << v)]]
            v_at_flip = [v for v in live if v != picked and sub[chosen][x_flip] != sub[chosen][x_flip ^ (1 << v)]]
            assert v_at_x or v_at_flip, "Neither u-slice has a single-flip witness v!"
            if not v_at_x and v_at_flip:
                stats["elim_witness_only_on_opposite_u_slice"] += 1

        for b in (0, 1):
            sub_dom = [u for u in domain if ((u >> picked) & 1) == b]
            elim(sub_dom, tuple(w for w in live if w != picked), path + [(picked, chosen)])

    elim(list(range(1 << k_bits)), univ, [])


def test_five_cube_charging_and_counterexamples():
    """End-to-end test of 5-position cube lifting + charging on adversarial ranked nets
    (including dummy slots, ties, same-pair mates, and lossy maps) + counterexamples when
    hypotheses are weakened.
    """
    # Part A: Stress test 5-position cube lifting & adaptive elimination + charging
    for trial in range(60):
        n = R.choice([8, 12, 18])
        M = 11
        layers = R.choice([
            [(1,)],
            [(2,)],
            [(1, 1), (1,)],
            [(2,), (1, 1), (1,)],
            [(n + 1,)],  # k > N forcing dummy padding!
        ])
        dummy_thresh = R.choice([None, 1, 2])
        net = AdversarialRanked(n, layers, seed=1000 + trial, dummy_thresh=dummy_thresh)

        # Pick 5 distinct positions: target, (L1, R1), (L2, R2)
        pos = R.sample(range(n), 5)
        base = [R.randrange(M) for _ in range(n)]
        z = R.randrange(M)
        x1 = R.randrange(M)
        y1 = (-z - x1) % M
        x2 = R.randrange(M)
        y2 = (-z - x2) % M
        alts = [z, x1, y1, x2, y2]

        # Evaluate entire 5-bit cube {0,1}^5
        cube5 = {}
        for u in range(32):
            inp = base.copy()
            for bit in range(5):
                if (u >> bit) & 1:
                    inp[pos[bit]] = alts[bit]
            cube5[u] = net.run(inp)

        rows = {
            (l, i): {u: cube5[u][l][i][0] for u in range(32)}
            for l in range(len(layers))
            for i in range(n)
        }
        # Check: if all 10 base-anchored 2-faces at u=0 are univariate, then NO pair of
        # switches among {1,2,3,4} (even same-pair (1,2) with target bit 0 = 1!) is dependent!
        base_conflicts = set()
        for t in rows.values():
            base_conflicts |= local_dep_pairs(t, 0, (0, 1, 2, 3, 4))
        if not base_conflicts:
            for t in rows.values():
                for u in range(32):
                    assert not local_dep_pairs(t, u, (0, 1, 2, 3, 4))
            stats["five_cube_lifted_clean"] += 1
        stats["five_cube_trials"] += 1

        # On smaller n, run full adaptive elimination + charging replay on the 4-bit slice (target=1)
        if trial < 25 and n <= 12:
            # Slice with target fixed to z (bit 0 = 1), varying the 4 pair switches {1,2,3,4}
            base_t = base.copy()
            base_t[pos[0]] = z
            cube4 = {u4: cube5[(u4 << 1) | 1] for u4 in range(16)}
            run_adaptive_elim_check(net, layers, pos[1:], base_t, alts[1:], cube4)

    # Part B: Explicit counterexamples when charging hypotheses are weakened!
    # Counterexample B1: Raw-state (non-enriched) records fail the "flipping u always changes record" claim!
    # Setup: 2 free bits u=0, v=1 on rows 0, 1; receiver is row 2 (constant).
    # Layer 1 (k=1): priority(j=0) = 10 if u=1 else 0; priority(j=1) = 5 if v=1 else 0; constant dummy = 2.
    # Local map outputs 1 iff winner != dummy (discards WHICH source won!).
    # Raw state f(u,v) = u OR v depends on BOTH u and v, maximizing source is j=0 at u=1 (priority 10),
    # YET flipping u at v=1 leaves f(1,1) = 1 == f(0,1) = 1 UNCHANGED!
    raw_or = {(u, v): int(u or v) for u in (0, 1) for v in (0, 1)}
    assert raw_or[(1, 1)] == raw_or[(0, 1)]  # flipping u fails to change raw state!
    # Enriched record keeps (winner_index, old_record), which DOES change: (0, 'u=1') != (1, 'v=1')!
    enr_or = {(u, v): (0 if u else (1 if v else -1), u if u else (v if v else -1))
              for u in (0, 1) for v in (0, 1)}
    assert all(enr_or[(0, v)] != enr_or[(1, v)] for v in (0, 1))
    stats["counterexample_raw_state_breaks_charging"] += 1

    # Counterexample B2: Picking a NON-maximizing variable source fails "flipping u always changes record"!
    # Same setup: j=0 has priority 10 at u=1, j=1 has priority 5 at v=1.
    # If we naively picked v (j=1, non-maximizing), then at u=1 flipping v leaves enr_or[(1,0)] == enr_or[(1,1)]!
    assert enr_or[(1, 0)] == enr_or[(1, 1)]
    stats["counterexample_non_maximizer_breaks_charging"] += 1

    # Counterexample B3: Unordered set (ignoring order & old records of winners, only keeping set of indices)
    # breaks charging when k=2 and both sources stay in top-2 while changing state/order!
    # Sources 0 (depends on u) and 1 (depends on v) always beat dummy with k=2:
    # Unordered index set is ALWAYS {0, 1} (constant), whereas ordered enriched record changes on every flip!
    set_only = {(u, v): frozenset({0, 1}) for u in (0, 1) for v in (0, 1)}
    assert len(set(set_only.values())) == 1
    stats["counterexample_unordered_set"] += 1


# ============================================================================
# TEST 4: Softmax Precision Boundaries, FullHead Grid Error, and gt-product.md
# ============================================================================

def q_grid(S, x):
    """Exact grid floor floor(S * x) / S using Fraction."""
    return Fraction(floor(S * x), S)


def full_head_exact(S, exp_ticks, values):
    """Exact rational evaluation of FullHead.head with pre-floored exponential ticks e_j = q_S(exp(t_j))."""
    Z = sum(exp_ticks, Fraction(0))
    if Z == 0:
        return Fraction(0)
    return sum((q_grid(S, q_grid(S, e / Z) * v) for e, v in zip(exp_ticks, values)), Fraction(0))


def test_precision_and_gt_product():
    # 4A: Verify FullHead grid error < N(V+1)/S (including Z=0, negative values, huge ticks)
    for N in [2, 5, 10]:
        for S in [8, 32, 100]:
            for _ in range(30):
                V = R.choice([1, 2, 10])
                # Include extreme tick magnitudes (up to 10^9) and zero-mass cases
                if R.random() < 0.15:
                    e = [Fraction(0)] * N
                else:
                    e = [Fraction(R.choice([0, 1, 2, 7, 10**6, 10**9]), S) for _ in range(N)]
                v = [Fraction(R.randint(-V * S, V * S), S) for _ in range(N)]
                fh = full_head_exact(S, e, v)
                Z = sum(e, Fraction(0))
                ideal = Fraction(0) if Z == 0 else sum((ej / Z) * vj for ej, vj in zip(e, v))
                err = abs(fh - ideal)
                assert err <= Fraction(N * (V + 1), S)
                stats["fullhead_grid_error_bound"] += 1

    # 4B: Non-separability of 2-head exact real sum before quantization:
    # Show f(x, y) = 1[(A1+B1)/(a1+b1) + (A2+B2)/(a2+b2) >= tau] CANNOT be a single
    # real comparison F(x) >= G(y) (contains a 2x2 non-monotone / crossing submatrix [[1,0],[0,1]]).
    # Alice chooses x in {0, 1}: (A1, a1, A2, a2)
    #   x=0: (0, 1, 0, 100)
    #   x=1: (0, 100, 0, 1)
    # Bob chooses y in {0, 1}: (B1, b1, B2, b2)
    #   y=0: (10, 1, 0, 1)
    #   y=1: (0, 1, 10, 1)
    alice_2h = [(0, 1, 0, 100), (0, 100, 0, 1)]
    bob_2h = [(10, 1, 0, 1), (0, 1, 10, 1)]
    mat = []
    for A1, a1, A2, a2 in alice_2h:
        row = []
        for B1, b1, B2, b2 in bob_2h:
            val = Fraction(A1 + B1, a1 + b1) + Fraction(A2 + B2, a2 + b2)
            row.append(val)
        mat.append(row)
    # Diagonal entries are 10/2 = 5; off-diagonal entries are 10/101 < 0.1!
    tau = Fraction(1, 1)
    bool_mat = [[int(v >= tau) for v in row] for row in mat]
    assert bool_mat == [[1, 0], [0, 1]]
    # Any single comparison F(x) >= G(y) is a Ferrers matrix (rows nested by inclusion),
    # so [[1, 0], [0, 1]] is IMPOSSIBLE!
    stats["two_head_sum_not_single_comparison"] += 1

    # 4C: Exact polynomial identity in gt-product.md line 53-55 and comparison contraction
    for z_int in range(0, 50):
        z = Fraction(z_int, 10)
        lhs = 9 * (3 + z ** 3) ** 2 - (4 * (2 + z ** 2) ** 3 + 36)
        rhs = (z - 1) ** 2 * (5 * z ** 4 + 10 * z ** 3 - 9 * z ** 2 + 26 * z + 13)
        assert lhs == rhs and lhs >= 0
    assert (2 / 3) ** (1 / 12) + 2 / 100 < 1.0
    stats["gt_product_identities"] += 1


# ============================================================================
# TEST 5: Multi-Dense-Layer Barrier Counterexamples (End-to-End Exact!)
# ============================================================================

def match3_truth(xs, M, distinct=True):
    """Ground-truth Match3 boolean vector modulo M."""
    N = len(xs)
    ans = [0] * N
    for i in range(N):
        found = False
        for j in range(N):
            if distinct and j == i:
                continue
            for k in range(N):
                if distinct and (k == i or k == j):
                    continue
                if (xs[i] + xs[j] + xs[k]) % M == 0:
                    found = True
                    break
            if found:
                break
        ans[i] = int(found)
    return ans


def test_barrier_1_dense_then_ranked():
    """Barrier Counterexample 1:
    1 Dense Layer (H1=2, m1=ceil(sqrt(N)), p1=O(log N), exact in BOTH RealHead & FullHead)
    followed by 1 Ranked Layer (b2=1) solves ALL-TARGET Match3 mod N^4 deterministically!
    """
    for N in [6, 9, 12, 16]:
        M = N ** 4
        g = int(sqrt(N))
        s = ceil(N / g)
        # Partition [0..N-1] into g blocks B_0, ..., B_{g-1} of size <= s
        blocks = [list(range(u * s, min(N, (u + 1) * s))) for u in range(g)]
        assert sum(len(b) for b in blocks) == N and all(len(b) <= s for b in blocks)
        # Assign g^2 <= N workers to ordered block pairs (u, v)
        workers = [(u, v) for u in range(g) for v in range(g)]
        assert len(workers) <= N

        # Test Grid scale S = 4 * N (integer ticks e_j in {0, 1})
        S_grid = 4 * N

        for trial in range(15):
            if trial % 3 == 0:
                xs = [R.randrange(M) for _ in range(N)]
            elif trial % 3 == 1:
                xs = [R.randrange(M) for _ in range(N)]
                i, j, k = R.sample(range(N), 3)
                xs[k] = (-xs[i] - xs[j]) % M
            else:
                # Heavy duplicates
                pool = [R.randrange(M) for _ in range(max(2, N // 3))]
                xs = [R.choice(pool) for _ in range(N)]

            for mode in ("realhead", "fullhead"):
                # Layer 1 (Dense, H1=2 heads, width m1=s each):
                # Worker w=(u, v) attends uniformly over B_u in Head 0 and B_v in Head 1.
                # Source j at offset t in its block writes value x_j in coord t (0 elsewhere).
                worker_blocks = {}
                for w_idx, (u, v) in enumerate(workers):
                    recovered = []
                    for blk_id in (u, v):
                        B_set = blocks[blk_id]
                        L_b = len(B_set)
                        vals_rec = []
                        for t in range(L_b):
                            target_j = B_set[t]
                            if mode == "realhead":
                                # Exact uniform mean over B_set: x_{target_j} / L_b
                                mean = Fraction(xs[target_j], L_b)
                                # Monotone rounding to step 1/(2*L_b) recovers exact x_{target_j}
                                x_hat = round(mean * L_b)
                            else:
                                # FullHead.head with e_j = 1 if j in B_set else 0, scale S_grid
                                # Wait: q_S(1/L_b) * x_j is exact if L_b | S_grid or we scale!
                                # Better: use S_grid = lcm or use 1/(L_b) * (L_b * x_j)?
                                # With value v_j = x_j and S_grid divisible by all L_b <= s:
                                # actually just check q_S(q_S(1/L_b) * x_j): error < 1/S + M/S,
                                # so S = 4 * M * s makes round(fh * L_b) EXACT!
                                S_fh = 4 * M * s
                                e_ticks = [Fraction(1) if j in B_set else Fraction(0) for j in range(N)]
                                v_vec = [Fraction(xs[j]) if j == target_j else Fraction(0) for j in range(N)]
                                fh = full_head_exact(S_fh, e_ticks, v_vec)
                                x_hat = round(fh * L_b)
                            assert x_hat == xs[target_j]
                            vals_rec.append((target_j, x_hat))
                        recovered.append(vals_rec)
                    worker_blocks[w_idx] = recovered

                # Layer 2 (Ranked, b2 = 1): each target i ranks first any worker containing a valid pair
                for distinct in (True, False):
                    pred = []
                    for i in range(N):
                        def worker_has_match(w_idx):
                            b1, b2 = worker_blocks[w_idx]
                            for j, xj in b1:
                                if distinct and j == i:
                                    continue
                                for k, xk in b2:
                                    if distinct and (k == i or k == j):
                                        continue
                                    if (xs[i] + xj + xk) % M == 0:
                                        return 1
                            return 0
                        # Pick top-1 worker
                        best_w = max(range(len(workers)), key=lambda w: (worker_has_match(w), -w))
                        pred.append(worker_has_match(best_w))
                    assert pred == match3_truth(xs, M, distinct=distinct)
                    stats["barrier1_dense_then_ranked_exact"] += 1


def dec_exp(x):
    return x.exp()


def quantize_monotone(val_dec, step_dec):
    """Monotone rounding: floor(val / step) * step."""
    return Decimal(floor(val_dec / step_dec)) * step_dec


def test_barrier_2_ranked_then_two_dense():
    """Barrier Counterexample 2:
    1 Ranked Layer (b1=1) -> Dense Layer 2 (H2=1, m2=4, p2=O(log N)) -> Dense Layer 3 (H3=1, m3=1, p3=1)
    solves SINGLE-TARGET Match3 mod N^4 EXACTLY and DETERMINISTICALLY on ALL inputs
    (both distinct-index and reuse, including adversarial duplicates & flanking non-matches!).
    """
    for N in [4, 6, 8]:
        M = N ** 4
        # Exact real parameters (fixed per N, independent of input):
        # beta = ln(8 N M^2), gamma = beta * M^2 + beta
        beta = Decimal(8 * N * M * M).ln()
        # Use exact shift-invariant softmax: s_{jk} = -beta*(x_k - w_j)^2 - gamma*1[k=0]
        # Notice gamma = beta * M^2 + beta guarantees k=0 weight <= e^{-beta} = 1/(8 N M^2)
        gamma = beta * Decimal(M * M) + beta

        # Monotone quantization steps (alphabet sizes <= 32 M^2 + 1 => p2 = 8 log2 N + 6 bits)
        step_x1 = Decimal(1) / Decimal(32 * M)
        step_x2 = Decimal(1) / Decimal(16)
        step_k1 = Decimal(1) / Decimal(32 * N)
        step_k2 = Decimal(1) / Decimal(16)
        p2 = ceil(log2(32 * M * M + 1))
        assert p2 <= 8 * ceil(log2(N)) + 7

        # Construct adversarial test cases
        test_inputs = []
        # 1. Zero-hit random
        for _ in range(15):
            test_inputs.append([R.randrange(M) for _ in range(N)])
        # 2. Planted distinct hit at target 0
        for _ in range(15):
            xs = [R.randrange(M) for _ in range(N)]
            j, k = R.sample(range(1, N), 2)
            xs[k] = (-xs[0] - xs[j]) % M
            test_inputs.append(xs)
        # 3. Adversarial: self-match ONLY (x_0 + 2 x_j = 0, no other k != j matches)
        for _ in range(10):
            xs = [R.randrange(M) for _ in range(N)]
            xs[1] = 17
            xs[0] = (-2 * xs[1]) % M
            for k in range(2, N):
                if xs[k] == xs[1]:
                    xs[k] = (xs[k] + 1) % M
            test_inputs.append(xs)
        # 4. Adversarial: self-match PLUS duplicate match at another index k != j
        for _ in range(10):
            xs = [R.randrange(M) for _ in range(N)]
            xs[1] = 17
            xs[2] = 17
            xs[0] = (-2 * xs[1]) % M
            test_inputs.append(xs)
        # 5. Adversarial: target ITSELF equals w_j (2 x_0 + x_j = 0), NO other match!
        for _ in range(10):
            xs = [R.randrange(M) for _ in range(N)]
            xs[0] = 23
            xs[1] = (-2 * xs[0]) % M
            for k in range(2, N):
                if xs[k] == xs[0]:
                    xs[k] = (xs[k] + 5) % M
            test_inputs.append(xs)
        # 6. Adversarial: flanking non-matches w_j - 1 and w_j + 1 (mean of x equals w_j!)
        for _ in range(10):
            xs = [R.randrange(M) for _ in range(N)]
            xs[0] = 100
            xs[1] = 200
            wj = (-xs[0] - xs[1]) % M
            xs[2] = (wj - 1) % M
            xs[3] = (wj + 1) % M
            for k in range(4, N):
                if (xs[0] + xs[1] + xs[k]) % M == 0:
                    xs[k] = (xs[k] + 7) % M
            test_inputs.append(xs)
        # 7. All-zero input (maximal duplicates!)
        test_inputs.append([0] * N)

        for xs in test_inputs:
            # Layer 1 (Ranked, b1 = 1): every row selects position 0 and learns x_0
            x0 = xs[0]
            # Layer 2 (Dense exact softmax + monotone p2-bit rounding, H2=1, m2=4)
            flags_distinct = [0] * N
            flags_reuse = [0] * N
            for j in range(1, N):
                wj = (-x0 - xs[j]) % M
                # Raw scores shifted by max_score for numerical exactness in Decimal
                scores = []
                for k in range(N):
                    dx = xs[k] - wj
                    sc = -beta * Decimal(dx * dx) - (gamma if k == 0 else Decimal(0))
                    scores.append(sc)
                max_sc = max(scores)
                exps = [(sc - max_sc).exp() for sc in scores]
                Z = sum(exps, Decimal(0))
                probs = [e / Z for e in exps]

                mu1 = sum(p * Decimal(xs[k]) for k, p in enumerate(probs))
                mu2 = sum(p * Decimal(xs[k] * xs[k]) for k, p in enumerate(probs))
                mu3 = sum(p * Decimal(k) for k, p in enumerate(probs))
                mu4 = sum(p * Decimal(k * k) for k, p in enumerate(probs))

                q1 = quantize_monotone(mu1, step_x1)
                q2 = quantize_monotone(mu2, step_x2)
                q3 = quantize_monotone(mu3, step_k1)
                q4 = quantize_monotone(mu4, step_k2)

                dw = Decimal(wj)
                dj = Decimal(j)
                est_var_x = q2 - Decimal(2) * dw * q1 + dw * dw
                est_var_k = q4 - Decimal(2) * dj * q3 + dj * dj

                if est_var_x < Decimal("0.5") and est_var_k > Decimal("0.28125"):
                    flags_distinct[j] = 1

                # For reuse variant: don't mask k=0 (scores = -beta*(x_k - w_j)^2 only, m2=2!)
                scores_r = [-beta * Decimal((xs[k] - wj) ** 2) for k in range(N)]
                max_r = max(scores_r)
                exps_r = [(sc - max_r).exp() for sc in scores_r]
                Z_r = sum(exps_r, Decimal(0))
                probs_r = [e / Z_r for e in exps_r]
                q1_r = quantize_monotone(sum(p * Decimal(xs[k]) for k, p in enumerate(probs_r)), step_x1)
                q2_r = quantize_monotone(sum(p * Decimal(xs[k] ** 2) for k, p in enumerate(probs_r)), step_x2)
                if q2_r - Decimal(2) * dw * q1_r + dw * dw < Decimal("0.5"):
                    flags_reuse[j] = 1

            # Also check j = 0 for reuse variant (2*x0 + x_k = 0)
            w0 = (-2 * x0) % M
            scores_0 = [-beta * Decimal((xs[k] - w0) ** 2) for k in range(N)]
            max_0 = max(scores_0)
            exps_0 = [(sc - max_0).exp() for sc in scores_0]
            Z_0 = sum(exps_0, Decimal(0))
            probs_0 = [e / Z_0 for e in exps_0]
            q1_0 = quantize_monotone(sum(p * Decimal(xs[k]) for k, p in enumerate(probs_0)), step_x1)
            q2_0 = quantize_monotone(sum(p * Decimal(xs[k] ** 2) for k, p in enumerate(probs_0)), step_x2)
            dw0 = Decimal(w0)
            if q2_0 - Decimal(2) * dw0 * q1_0 + dw0 * dw0 < Decimal("0.5"):
                flags_reuse[0] = 1

            # Layer 3 (Dense, H3=1, m3=1, p3=1 bit): uniform mean > 1/(2N)
            pred_distinct = int(Fraction(sum(flags_distinct), N) > Fraction(1, 2 * N))
            pred_reuse = int(Fraction(sum(flags_reuse), N) > Fraction(1, 2 * N))

            assert pred_distinct == match3_truth(xs, M, distinct=True)[0]
            assert pred_reuse == match3_truth(xs, M, distinct=False)[0]
            stats["barrier2_ranked_two_dense_exact"] += 1


# ============================================================================
# TEST 6: Multi-Dense-Layer Interactive Protocol Invariant Verification
# ============================================================================

def test_multi_dense_protocol_invariant():
    """Verify the two-party (S_A, S_B) ownership invariant across:
    Ranked prefix -> Type-Q (query-capped) dense layer -> Type-Q (register) dense layer -> Final dense layer.
    """
    N = 10
    M = 17
    Q_alpha = [0, 1, 2]  # query alphabet of size Q1 = 3
    registers = [0, 1]   # r2 = 2 register rows

    for trial in range(25):
        # Partition rows after ranked elimination: S_A owned by Alice, S_B owned by Bob
        owner = [R.choice(["A", "B"]) for _ in range(N)]
        # Alice's private state per row in S_A, Bob's per row in S_B
        state0 = [R.randrange(M) for _ in range(N)]

        # --- Direct global computation ---
        # Dense Layer 1 (Type Q: query in Q_alpha, exact softmax + monotone quantization)
        q1 = [s % len(Q_alpha) for s in state0]
        def exp_w1(q, j, sj):
            return Fraction(1 + ((q * 3 + sj + j) % 5), 1)
        def val1(j, sj):
            return Fraction((sj * 7 + j) % 11, 1)

        out1_direct = []
        for i in range(N):
            num = sum(exp_w1(q1[i], j, state0[j]) * val1(j, state0[j]) for j in range(N))
            den = sum(exp_w1(q1[i], j, state0[j]) for j in range(N))
            out1_direct.append(floor(num * 4 / den))  # monotone quantized output
        state1_direct = [(state0[i] + out1_direct[i] * 3 + i) % M for i in range(N)]

        # Dense Layer 2 (Type Q: register layer, only rows in `registers` attend densely)
        def exp_w2(qi, j, sj):
            return Fraction(1 + ((qi + sj * 2 + j) % 4), 1)
        def val2(j, sj):
            return Fraction((sj * 5 + 1) % 9, 1)
        reg_out_direct = {}
        for r_idx in registers:
            num = sum(exp_w2(state1_direct[r_idx], j, state1_direct[j]) * val2(j, state1_direct[j]) for j in range(N))
            den = sum(exp_w2(state1_direct[r_idx], j, state1_direct[j]) for j in range(N))
            reg_out_direct[r_idx] = floor(num * 4 / den)
        # All rows update locally from their own state1 + public register outputs
        reg_tuple = tuple(reg_out_direct[r_idx] for r_idx in registers)
        state2_direct = [(state1_direct[i] + sum(reg_tuple) + i) % M for i in range(N)]

        # Final Dense Layer 3 (unrestricted, evaluated at target = 5)
        tgt = 5
        num3 = sum(Fraction(1 + ((state2_direct[tgt] + state2_direct[j]) % 7)) * Fraction(state2_direct[j]) for j in range(N))
        den3 = sum(Fraction(1 + ((state2_direct[tgt] + state2_direct[j]) % 7)) for j in range(N))
        final_direct = int(num3 >= Fraction(M, 2) * den3)

        # --- Two-party interactive simulation ---
        # Alice only accesses state0[j] for owner[j]=='A'; Bob only for owner[j]=='B'.
        alice_s0 = {j: state0[j] for j in range(N) if owner[j] == "A"}
        bob_s0 = {j: state0[j] for j in range(N) if owner[j] == "B"}

        # Layer 1: evaluate for all q in Q_alpha publicly via binary search of real comparisons
        public_y1 = {}
        for q in Q_alpha:
            A_num = sum((exp_w1(q, j, s) * val1(j, s) for j, s in alice_s0.items()), Fraction(0))
            A_den = sum((exp_w1(q, j, s) for j, s in alice_s0.items()), Fraction(0))
            B_num = sum((exp_w1(q, j, s) * val1(j, s) for j, s in bob_s0.items()), Fraction(0))
            B_den = sum((exp_w1(q, j, s) for j, s in bob_s0.items()), Fraction(0))
            # Binary search on k = floor(4*(A_num+B_num)/(A_den+B_den)) in [0..44] using comparisons
            lo, hi = 0, 44
            while lo < hi:
                mid = (lo + hi + 1) // 2
                tau = Fraction(mid, 4)
                # Single comparison: f(Alice) >= g(Bob)
                if (A_num - tau * A_den) >= (tau * B_den - B_num):
                    lo = mid
                else:
                    hi = mid - 1
            public_y1[q] = lo

        # Local update preserves ownership!
        alice_s1 = {j: (s + public_y1[s % len(Q_alpha)] * 3 + j) % M for j, s in alice_s0.items()}
        bob_s1 = {j: (s + public_y1[s % len(Q_alpha)] * 3 + j) % M for j, s in bob_s0.items()}

        # Layer 2: reveal register states (cost r2 states), evaluate register dense outputs publicly
        public_reg_out = {}
        for r_idx in registers:
            rq = alice_s1[r_idx] if owner[r_idx] == "A" else bob_s1[r_idx]
            A_num = sum((exp_w2(rq, j, s) * val2(j, s) for j, s in alice_s1.items()), Fraction(0))
            A_den = sum((exp_w2(rq, j, s) for j, s in alice_s1.items()), Fraction(0))
            B_num = sum((exp_w2(rq, j, s) * val2(j, s) for j, s in bob_s1.items()), Fraction(0))
            B_den = sum((exp_w2(rq, j, s) for j, s in bob_s1.items()), Fraction(0))
            lo, hi = 0, 36
            while lo < hi:
                mid = (lo + hi + 1) // 2
                tau = Fraction(mid, 4)
                if (A_num - tau * A_den) >= (tau * B_den - B_num):
                    lo = mid
                else:
                    hi = mid - 1
            public_reg_out[r_idx] = lo

        pub_reg_tuple = tuple(public_reg_out[r_idx] for r_idx in registers)
        alice_s2 = {j: (s + sum(pub_reg_tuple) + j) % M for j, s in alice_s1.items()}
        bob_s2 = {j: (s + sum(pub_reg_tuple) + j) % M for j, s in bob_s1.items()}

        # Final Layer 3: reveal target query state, run 1 comparison
        tgt_q = alice_s2[tgt] if owner[tgt] == "A" else bob_s2[tgt]
        A_num3 = sum((Fraction(1 + ((tgt_q + s) % 7)) * Fraction(s) for s in alice_s2.values()), Fraction(0))
        A_den3 = sum((Fraction(1 + ((tgt_q + s) % 7)) for s in alice_s2.values()), Fraction(0))
        B_num3 = sum((Fraction(1 + ((tgt_q + s) % 7)) * Fraction(s) for s in bob_s2.values()), Fraction(0))
        B_den3 = sum((Fraction(1 + ((tgt_q + s) % 7)) for s in bob_s2.values()), Fraction(0))
        tau3 = Fraction(M, 2)
        final_sim = int((A_num3 - tau3 * A_den3) >= (tau3 * B_den3 - B_num3))

        assert final_sim == final_direct
        stats["multi_dense_protocol_exact"] += 1


def main():
    test_quota_switching_lemma()
    test_five_position_law()
    test_five_cube_charging_and_counterexamples()
    test_precision_and_gt_product()
    test_barrier_1_dense_then_ranked()
    test_barrier_2_ranked_then_two_dense()
    test_multi_dense_protocol_invariant()

    print("Adversarial review tests completed successfully:")
    for k, v in sorted(stats.items()):
        assert v > 0
        print(f"  {k}: {v}")
    print("ALL PASS")


if __name__ == "__main__":
    main()
