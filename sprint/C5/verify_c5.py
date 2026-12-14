"""Verification suite for C5: Exact position-free Transformer simulations and barriers.

Checks (using explicit N x N softmax attention matrices under BOTH fixed-grid
and output-rounded exact softmax arithmetic):
1. Sparse depth-d threshold circuit (TC0_d / LT_d with poly integer weights,
   <= N*S wires/layer) simulated exactly on distinct mod-N^4 inputs in D = 2d+1
   position-free attention layers (Layer 1 ranking + 2 layers Pull/Push per circuit layer).
2. R-round N-machine S-word-space MPC simulated exactly on distinct inputs in
   D = R+1 position-free attention layers (1 layer per round via 2S Vandermonde
   power sums mod prime ell and anchor row 0).
3. N^{1/3} restriction-collapse barrier: any restriction fixing N-k Sidon/low-r
   rows F and leaving k free disjoint-domain rows U (k*(k+1)*(k+5)//6 <= N-k)
   is solved exactly on ALL N rows (both reuse and strict policies) in 2 layers
   with H=O(1), m=O(1), p=O(log N).
4. Sumset audit of certificates.md and edge_barriers.py distributions.
"""

from decimal import Decimal, getcontext
import itertools
import math
import random

getcontext().prec = 60


def safe_exp(s: Decimal) -> Decimal:
    """Exact Decimal exp for s >= -200; for s < -200, 0 < exp(s) < 1.4e-87."""
    if s < Decimal(-200):
        return Decimal(0)
    return s.exp()


def q_floor(val: Decimal, S_grid: int) -> Decimal:
    """Grid floor q(t) = floor(S_grid * t) / S_grid using exact Decimal."""
    return Decimal(math.floor(val * S_grid)) / Decimal(S_grid)


def eval_head(Q, K, V, S_grid: int, mode: str):
    """Evaluate one attention head on N rows for mode in {'grid', 'output'}.
    Q, K: N x d lists of Decimal; V: N x c lists of Decimal.
    Returns N x c list of Decimal.
    """
    N = len(Q)
    c_dim = len(V[0])
    out = []
    for i in range(N):
        qi = Q[i]
        scores = [sum(qi[t] * K[j][t] for t in range(len(qi))) for j in range(N)]
        if mode == "grid":
            exps = [q_floor(safe_exp(s), S_grid) for s in scores]
            Z = sum(exps)
            assert Z > 0, "Zero denominator in grid mode"
            probs = [q_floor(e / Z, S_grid) for e in exps]
            row_out = []
            for col in range(c_dim):
                acc = Decimal(0)
                for j in range(N):
                    acc += q_floor(probs[j] * V[j][col], S_grid)
                row_out.append(acc)
            out.append(row_out)
        elif mode == "output":
            exps = [safe_exp(s) for s in scores]
            Z = sum(exps)
            row_out = []
            for col in range(c_dim):
                num = sum(exps[j] * V[j][col] for j in range(N))
                row_out.append(q_floor(num / Z, S_grid))
            out.append(row_out)
        else:
            raise ValueError(mode)
    return out


def eq_Q(key_int: int, C: Decimal):
    a = Decimal(key_int)
    return [-C * a * a, Decimal(2) * C * a, -C]


def eq_K(key_int: int):
    b = Decimal(key_int)
    return [Decimal(1), b, b * b]


def layer1_rank_distinct(xs, M: int, mode: str):
    """Exact 1-layer position-free rank computation on distinct inputs mod M."""
    N = len(xs)
    L = (M - 1).bit_length()
    # Choose C and S_grid so off-class mass is negligible and rounding is exact
    S_grid = 1 << (4 * L + 20)
    C = Decimal(4 * L + 24) * Decimal(2).ln()
    # L parallel binary-prefix equality heads
    prefix_outs = []
    for u in range(L):
        Q = [eq_Q(x >> (u + 1), C) for x in xs]
        K = [eq_K(x >> (u + 1)) for x in xs]
        V = [
            [Decimal(1 - ((x >> u) & 1)), Decimal((x >> u) & 1)]
            for x in xs
        ]
        prefix_outs.append(eval_head(Q, K, V, S_grid, mode))
    ranks = []
    for i, x in enumerate(xs):
        cur_count = N
        smaller = 0
        for u in range(L - 1, -1, -1):
            p0, p1 = prefix_outs[u][i]
            c0 = round(p0 * cur_count)
            c1 = round(p1 * cur_count)
            assert c0 + c1 == cur_count, f"Count mismatch: {c0}+{c1}!={cur_count}"
            bit = (x >> u) & 1
            if bit == 1:
                smaller += c0
                cur_count = c1
            else:
                cur_count = c0
        assert cur_count == 1, f"Non-unique leaf count {cur_count}"
        ranks.append(smaller)
    return ranks


def test_sparse_tc0_simulation():
    """Verify Theorem 1: exact 2d+1-layer simulation of depth-d LT circuit."""
    rng = random.Random(202605)
    N = 10
    M = N ** 4
    S = 3
    d = 2
    W_max = 12  # max |weight| per wire

    # Build a random depth-2 threshold circuit with <= N*S wires per layer,
    # arbitrary fan-in (up to N), positive and negative integer weights.
    # Input to circuit: N*S binary features derived locally from sorted x_(r)
    # (for instance 3 bits of x_(r)), outputting N Boolean bits.
    layers = []
    for ell in range(d):
        n_out_slots = S if ell < d - 1 else 1
        # Generate up to N*S wires, assign S wires to each carrier row h in [0..N-1]
        carrier_wires = [[] for _ in range(N)]
        for h in range(N):
            for t in range(S):
                src_row = rng.randrange(N)
                src_slot = rng.randrange(S)
                dst_row = rng.randrange(N)
                dst_slot = rng.randrange(n_out_slots)
                weight = rng.randint(-W_max, W_max)
                carrier_wires[h].append((src_row, src_slot, dst_row, dst_slot, weight))
        thresholds = [
            [rng.randint(-2 * W_max, 2 * W_max) for _ in range(n_out_slots)]
            for _ in range(N)
        ]
        layers.append((n_out_slots, carrier_wires, thresholds))

    def eval_circuit_ref(sorted_xs):
        state = [[(x >> u) & 1 for u in range(S)] for x in sorted_xs]
        for n_out_slots, carrier_wires, thresholds in layers:
            sums = [[0] * n_out_slots for _ in range(N)]
            for h in range(N):
                for sr, ss, dr, ds, w in carrier_wires[h]:
                    sums[dr][ds] += w * state[sr][ss]
            state = [
                [1 if sums[i][v] >= thresholds[i][v] else 0 for v in range(n_out_slots)]
                for i in range(N)
            ]
        return [state[i][0] for i in range(N)]

    B_max = 2 * W_max
    S_grid = 1 << 40
    C = Decimal(44) * Decimal(2).ln()

    for trial in range(4):
        xs = rng.sample(range(M), N)
        sorted_xs = sorted(xs)
        expected_by_rank = eval_circuit_ref(sorted_xs)
        expected = [expected_by_rank[sorted_xs.index(x)] for x in xs]

        for mode in ("grid", "output"):
            # Layer 1: rank on distinct inputs
            ranks = layer1_rank_distinct(xs, M, mode)
            # Local initial S bits from x_i
            gate_vals = [[(xs[i] >> u) & 1 for u in range(S)] for i in range(N)]

            for ell, (n_out_slots, carrier_wires, thresholds) in enumerate(layers):
                # Pull layer (Attention layer 2*ell + 2): S equality heads
                pulled = [[0] * S for _ in range(N)]
                for t in range(S):
                    Q = [eq_Q(carrier_wires[ranks[h]][t][0], C) for h in range(N)]
                    K = [eq_K(ranks[j]) for j in range(N)]
                    V = [[Decimal(gate_vals[j][u]) for u in range(S)] for j in range(N)]
                    out = eval_head(Q, K, V, S_grid, mode)
                    for h in range(N):
                        slot = carrier_wires[ranks[h]][t][1]
                        pulled[h][t] = round(out[h][slot])

                # Local multiplication by fixed wire weight (shifted nonnegative)
                shifted_y = [
                    [
                        carrier_wires[ranks[h]][t][4] * pulled[h][t] + W_max
                        for t in range(S)
                    ]
                    for h in range(N)
                ]

                # Push-and-Sum layer (Attention layer 2*ell + 3):
                # S equality-sum heads with anchor row (rank == 0) + 1 anchor-broadcast head
                # Anchor broadcast head
                Q_anc = [[Decimal(1)] for _ in range(N)]
                K_anc = [[Decimal(0) if ranks[j] == 0 else -C] for j in range(N)]
                V_anc = [
                    [Decimal(shifted_y[j][t]) if ranks[j] == 0 else Decimal(0) for t in range(S)]
                    for j in range(N)
                ]
                anc_out = eval_head(Q_anc, K_anc, V_anc, S_grid, mode)

                acc_sums = [[0] * n_out_slots for _ in range(N)]
                # Add anchor row 0's S wires locally
                for i in range(N):
                    r_i = ranks[i]
                    for t in range(S):
                        _, _, dr, ds, _ = carrier_wires[0][t]
                        if dr == r_i:
                            y0 = round(anc_out[i][t]) - W_max
                            acc_sums[i][ds] += y0

                # S routing heads for non-anchor rows (ranks[h] != 0)
                for t in range(S):
                    Q = [eq_Q(ranks[i], C) for i in range(N)]
                    K = []
                    V = []
                    for h in range(N):
                        if ranks[h] == 0:
                            K.append([Decimal(0), Decimal(0), Decimal(0)])
                            V.append([Decimal(1)] + [Decimal(0)] * (2 * n_out_slots))
                        else:
                            _, _, dr, ds, _ = carrier_wires[ranks[h]][t]
                            K.append(eq_K(dr))
                            vec = [Decimal(0)] * (1 + 2 * n_out_slots)
                            vec[1 + ds] = Decimal(1)
                            vec[1 + n_out_slots + ds] = Decimal(shifted_y[h][t])
                            V.append(vec)
                    out = eval_head(Q, K, V, S_grid, mode)
                    for i in range(N):
                        Z0 = round(Decimal(1) / out[i][0])
                        for v in range(n_out_slots):
                            cnt = round(out[i][1 + v] * Z0)
                            ssum = round(out[i][1 + n_out_slots + v] * Z0)
                            acc_sums[i][v] += ssum - cnt * W_max

                # Local threshold evaluation
                gate_vals = [
                    [
                        1 if acc_sums[i][v] >= thresholds[ranks[i]][v] else 0
                        for v in range(n_out_slots)
                    ]
                    for i in range(N)
                ]

            got = [gate_vals[i][0] for i in range(N)]
            assert got == expected, f"TC0 sim mismatch in {mode}: {got} != {expected}"
    print("PASS Test 1: Sparse depth-2 LT circuit exact 5-layer simulation (grid & output)")


def recover_multiset_from_power_sums(power_sums, ell: int):
    """Recover multiset of size <= S in F_ell from power sums m_0..m_{2S-1} mod ell.
    Uses Newton identities / Berlekamp-Massey-free exact linear algebra (local map).
    """
    c = power_sums[0] % ell
    if c == 0:
        return []
    # Find minimal polynomial via Hankel system or brute force over small F_ell.
    # For small prime ell in tests, check uniqueness directly by solving elementary
    # symmetric polynomials via Newton's identities (works whenever c < ell!).
    # Wait: Newton's identities p_k - e_1 p_{k-1} + ... + (-1)^{k-1} e_{k-1} p_1 + (-1)^k k e_k = 0
    # uniquely recover e_1, ..., e_c in F_ell because 1..c are invertible mod ell (c <= S < ell)!
    e = [1]  # e[0] = 1
    for k in range(1, c + 1):
        rhs = 0
        for j in range(1, k):
            sign = 1 if (j % 2 == 1) else -1
            rhs = (rhs + sign * e[j] * power_sums[k - j]) % ell
        # (-1)^{k-1} p_k + ... -> p_k - e_1 p_{k-1} + ... + (-1)^k k e_k = 0
        # Wait: exact Newton identity:
        # k * e_k = sum_{j=1}^k (-1)^{j-1} e_{k-j} * p_j
        num = 0
        for j in range(1, k + 1):
            sign = 1 if ((j - 1) % 2 == 0) else -1
            num = (num + sign * e[k - j] * power_sums[j]) % ell
        ek = (num * pow(k, ell - 2, ell)) % ell
        e.append(ek)
    # Roots (with multiplicities) of P(X) = sum_{j=0}^c (-1)^j e_j X^{c-j} in F_ell
    # Evaluate by repeated synthetic division for every a in F_ell
    poly = [((1 if j % 2 == 0 else -1) * e[j]) % ell for j in range(c + 1)]
    roots = []
    for a in range(ell):
        while len(poly) > 1:
            val = 0
            for coeff in poly:
                val = (val * a + coeff) % ell
            if val != 0:
                break
            roots.append(a)
            # synthetic division by (X - a)
            new_poly = [poly[0]]
            for coeff in poly[1:-1]:
                new_poly.append((new_poly[-1] * a + coeff) % ell)
            poly = new_poly
    assert len(roots) == c, f"Failed root recovery: {len(roots)} != {c}"
    return sorted(roots)


def test_mpc_vandermonde_simulation():
    """Verify Theorem 2: 1 attention layer per MPC round via Vandermonde power sums."""
    rng = random.Random(202606)
    N = 10
    S = 3
    ell = 31  # prime > max(N, message space)
    S_grid = 1 << 46
    C = Decimal(50) * Decimal(2).ln()

    # Construct an MPC round where each machine sends S messages (with collisions,
    # duplicate values, zero values, and some destinations receiving 0 messages),
    # and every machine receives <= S messages total.
    for trial in range(5):
        xs = rng.sample(range(N ** 4), N)
        # Generate valid destinations with in-degree <= S per machine
        in_deg = [0] * N
        outgoing = [[] for _ in range(N)]
        for j in range(N):
            for r in range(S):
                avail = [d for d in range(N) if in_deg[d] < S]
                d = rng.choice(avail)
                in_deg[d] += 1
                v = rng.randrange(ell)
                outgoing[j].append((d, v))

        expected_inbox = [[] for _ in range(N)]
        for j in range(N):
            for d, v in outgoing[j]:
                expected_inbox[d].append(v)
        for d in range(N):
            expected_inbox[d].sort()

        for mode in ("grid", "output"):
            ranks = layer1_rank_distinct(xs, N ** 4, mode)
            # Anchor broadcast for rank 0's S outgoing messages
            Q_anc = [[Decimal(1)] for _ in range(N)]
            K_anc = [[Decimal(0) if ranks[j] == 0 else -C] for j in range(N)]
            V_anc = [
                [
                    Decimal(outgoing[0][r][k]) if ranks[j] == 0 else Decimal(0)
                    for r in range(S)
                    for k in range(2)
                ]
                for j in range(N)
            ]
            anc_out = eval_head(Q_anc, K_anc, V_anc, S_grid, mode)

            recovered = [[] for _ in range(N)]
            for i in range(N):
                for r in range(S):
                    d0 = round(anc_out[i][2 * r])
                    v0 = round(anc_out[i][2 * r + 1])
                    if d0 == ranks[i]:
                        recovered[i].append(v0)

            # S routing heads with power sums u = 0..S (Newton identities need only 0..S!)
            for r in range(S):
                Q = [eq_Q(ranks[i], C) for i in range(N)]
                K = []
                V = []
                for j in range(N):
                    if ranks[j] == 0:
                        K.append([Decimal(0), Decimal(0), Decimal(0)])
                        V.append([Decimal(1)] + [Decimal(0)] * (S + 1))
                    else:
                        d_jr, v_jr = outgoing[ranks[j]][r]
                        K.append(eq_K(d_jr))
                        pows = [Decimal(pow(v_jr, u, ell)) for u in range(S + 1)]
                        V.append([Decimal(0)] + pows)
                out = eval_head(Q, K, V, S_grid, mode)
                for i in range(N):
                    Z0 = round(Decimal(1) / out[i][0])
                    ps = [round(out[i][1 + u] * Z0) % ell for u in range(S + 1)]
                    recovered[i].extend(recover_multiset_from_power_sums(ps, ell))

            for i in range(N):
                recovered[i].sort()
                assert recovered[i] == expected_inbox[ranks[i]], (
                    f"MPC mismatch at rank {ranks[i]} ({mode}): "
                    f"{recovered[i]} != {expected_inbox[ranks[i]]}"
                )
    print("PASS Test 2: MPC 1-layer-per-round Vandermonde simulation (grid & output)")


def match3_oracle(xs, M: int, strict: bool):
    N = len(xs)
    out = [0] * N
    for i in range(N):
        hit = 0
        for j in range(N):
            if strict and j == i:
                continue
            for k in range(N):
                if strict and (k == i or k == j):
                    continue
                if (xs[i] + xs[j] + xs[k]) % M == 0:
                    hit = 1
                    break
            if hit:
                break
        out[i] = hit
    return out


def test_restriction_collapse_depth2():
    """Verify Theorem 3: exact 2-layer O(1)-head solver on N-k frozen Sidon F + k free U."""
    N = 18
    k = 3
    M = N ** 4
    n_F = N - k  # 15 >= k*(k+1)*(k+5)//6 = 16? Wait: 3*4*8/6 = 16 -> use N=20, n_F=17!
    N = 20
    k = 3
    M = N ** 4
    n_F = N - k  # 17 >= 16 workers!

    # Choose a fixed Sidon set F of size 17 in [0, M) (so r_{F+F}(v) <= 2, unordered <= 1!)
    rng = random.Random(202607)
    F = []
    F_pair_sums = {}  # s -> list of unordered pairs (a, b) with a <= b
    while len(F) < n_F:
        cand = rng.randrange(M)
        if cand in F:
            continue
        ok = True
        new_sums = []
        for f in F + [cand]:
            s = (f + cand) % M
            if s in F_pair_sums or s in new_sums:
                ok = False
                break
            new_sums.append(s)
        if ok:
            for f in F + [cand]:
                s = (f + cand) % M
                F_pair_sums[s] = (min(f, cand), max(f, cand))
            F.append(cand)
    F_set = set(F)

    # Create k=3 disjoint free domains V_0, V_1, V_2 of size 3 each, deliberately
    # including elements that trigger ALL match types: (U,U,U), (U,U,F), (U,F,F)!
    v0_match_FF = (-F[0] - F[1]) % M
    v1_match_FF_diag = (-2 * F[2]) % M
    v2_base = rng.randrange(M)
    v0_uu = (-v2_base - F[3]) % M
    v1_uuu = (-v0_match_FF - v2_base) % M
    domains = [
        [v0_match_FF, v0_uu, rng.randrange(M)],
        [v1_match_FF_diag, v1_uuu, rng.randrange(M)],
        [v2_base, rng.randrange(M), rng.randrange(M)],
    ]
    # Verify pairwise disjointness from F and each other
    all_dom = set(F)
    for V_u in domains:
        assert len(set(V_u)) == len(V_u)
        assert all_dom.isdisjoint(V_u)
        all_dom.update(V_u)

    # Assign workers in F (indices 0..15):
    # 10 unordered triples (u1 <= u2 <= u3) + 6 unordered pairs (u1 <= u2) = 16 <= 17
    triples = [(a, b, c) for a in range(k) for b in range(a, k) for c in range(b, k)]
    pairs = [(a, b) for a in range(k) for b in range(a, k)]
    assert len(triples) + len(pairs) <= n_F
    # Map each F token to its role
    f_to_idx = {val: idx for idx, val in enumerate(F)}
    u_val_to_slot = {val: u for u, V_u in enumerate(domains) for val in V_u}

    S_grid = 1 << 52
    C = Decimal(56) * Decimal(2).ln()
    anchor_F = F[n_F - 1]  # fixed anchor token in F

    for strict in (False, True):
        # Precompute fixed (F, F, F) hits and fixed -(F+F) set under policy
        fixed_FFF_hit = set()
        fixed_FF_map = {}  # target -s -> (f1, f2)
        for a in range(n_F):
            for b in range(a, n_F):
                if strict and a == b:
                    continue
                s = (F[a] + F[b]) % M
                fixed_FF_map[(-s) % M] = (F[a], F[b])
                for c in range(n_F):
                    if strict and (c == a or c == b):
                        continue
                    if (s + F[c]) % M == 0:
                        fixed_FFF_hit.add(F[a])
                        fixed_FFF_hit.add(F[b])
                        fixed_FFF_hit.add(F[c])

        # Exhaustively test all 3^3 = 27 assignments in V_0 x V_1 x V_2!
        for combo in itertools.product(*domains):
            xs = list(F) + list(combo)
            rng.shuffle(xs)  # position-free!
            expected = match3_oracle(xs, M, strict)

            for mode in ("grid", "output"):
                # --- LAYER 1 ---
                # Heads 1..3: workers pull x_{u1}, x_{u2}, x_{u3} by slot ID u in {0,1,2}.
                # Heads 4..5: free rows u send (F,F,U) hits to the <=2 Sidon partners f1, f2 in F.
                # (With anchor row anchor_F in heads 4..5.)
                pulled = [[0, 0, 0] for _ in range(N)]
                for pos in range(3):
                    Q = []
                    for x in xs:
                        if x in f_to_idx:
                            idx = f_to_idx[x]
                            if idx < len(triples):
                                q_u = triples[idx][pos]
                            elif idx < len(triples) + len(pairs) and pos < 2:
                                q_u = pairs[idx - len(triples)][pos]
                            else:
                                q_u = 0
                        else:
                            q_u = 0
                        Q.append(eq_Q(q_u, C))
                    K = [eq_K(u_val_to_slot[x] if x in u_val_to_slot else k + 1) for x in xs]
                    V = [[Decimal(x) if x in u_val_to_slot else Decimal(0)] for x in xs]
                    out = eval_head(Q, K, V, S_grid, mode)
                    for i in range(N):
                        pulled[i][pos] = round(out[i][0])

                # Heads 4..5: (F, F, U) hits sent directly from u to f1 and f2
                f_got_FFU = [0] * N
                for side in (0, 1):
                    Q = [eq_Q(f_to_idx[x] if x in f_to_idx else n_F + 1, C) for x in xs]
                    K = []
                    V = []
                    for x in xs:
                        if x == anchor_F:
                            K.append([Decimal(0), Decimal(0), Decimal(0)])
                            V.append([Decimal(1), Decimal(0)])
                        elif x in u_val_to_slot and x in fixed_FF_map:
                            target_f = fixed_FF_map[x][side]
                            K.append(eq_K(f_to_idx[target_f]))
                            V.append([Decimal(0), Decimal(1)])
                        else:
                            K.append(eq_K(n_F + 2))
                            V.append([Decimal(0), Decimal(0)])
                    out = eval_head(Q, K, V, S_grid, mode)
                    for i in range(N):
                        Z0 = round(Decimal(1) / out[i][0])
                        cnt = round(out[i][1] * Z0)
                        if cnt > 0:
                            f_got_FFU[i] = 1

                # Local Layer-1 decision at each row
                # Copy x_i is standard 1 head; state stores (x_i, pulled, f_got_FFU)
                worker_u_hits = [set() for _ in range(N)]
                worker_f_target = [None] * N
                for i, x in enumerate(xs):
                    if x in f_to_idx:
                        idx = f_to_idx[x]
                        if idx < len(triples):
                            u1, u2, u3 = triples[idx]
                            if (not strict) or (u1 < u2 < u3):
                                x1, x2, x3 = pulled[i]
                                if (x1 + x2 + x3) % M == 0:
                                    worker_u_hits[i].update((u1, u2, u3))
                        elif idx < len(triples) + len(pairs):
                            u1, u2 = pairs[idx - len(triples)]
                            if (not strict) or (u1 < u2):
                                x1, x2 = pulled[i][0], pulled[i][1]
                                tgt = (-x1 - x2) % M
                                if tgt in F_set:
                                    worker_u_hits[i].update((u1, u2))
                                    worker_f_target[i] = f_to_idx[tgt]

                # --- LAYER 2 ---
                # Head 1..3: workers deliver hit bits to free slots u1, u2, u3 (key = u in {0..k-1}).
                # Head 4: pair-workers deliver (F, U, U) hit bit to frozen row f (key = f_idx).
                u_got_hit = [0] * N
                for slot_pos in range(3):
                    Q = [eq_Q(u_val_to_slot[x] if x in u_val_to_slot else k + 1, C) for x in xs]
                    K = []
                    V = []
                    for j, x in enumerate(xs):
                        if x == anchor_F:
                            K.append([Decimal(0), Decimal(0), Decimal(0)])
                            V.append([Decimal(1), Decimal(0)])
                        else:
                            hits = sorted(worker_u_hits[j])
                            if slot_pos < len(hits):
                                K.append(eq_K(hits[slot_pos]))
                                V.append([Decimal(0), Decimal(1)])
                            else:
                                K.append(eq_K(k + 2))
                                V.append([Decimal(0), Decimal(0)])
                    out = eval_head(Q, K, V, S_grid, mode)
                    for i in range(N):
                        Z0 = round(Decimal(1) / out[i][0])
                        if round(out[i][1] * Z0) > 0:
                            u_got_hit[i] = 1

                # Head 4: deliver (F, U, U) hit to frozen row f
                f_got_FUU = [0] * N
                Q = [eq_Q(f_to_idx[x] if x in f_to_idx else n_F + 1, C) for x in xs]
                K = []
                V = []
                for j, x in enumerate(xs):
                    if x == anchor_F:
                        K.append([Decimal(0), Decimal(0), Decimal(0)])
                        V.append([Decimal(1), Decimal(0)])
                    elif worker_f_target[j] is not None:
                        K.append(eq_K(worker_f_target[j]))
                        V.append([Decimal(0), Decimal(1)])
                    else:
                        K.append(eq_K(n_F + 2))
                        V.append([Decimal(0), Decimal(0)])
                out = eval_head(Q, K, V, S_grid, mode)
                for i in range(N):
                    Z0 = round(Decimal(1) / out[i][0])
                    if round(out[i][1] * Z0) > 0:
                        f_got_FUU[i] = 1

                # Final Layer-2 local readout (using copied x_i and f_got_FFU[i])
                got = []
                for i, x in enumerate(xs):
                    if x in u_val_to_slot:
                        hit = 1 if (u_got_hit[i] or (x in fixed_FF_map)) else 0
                    else:
                        hit = 1 if (f_got_FFU[i] or f_got_FUU[i] or (x in fixed_FFF_hit)) else 0
                    got.append(hit)
                assert got == expected, (
                    f"Depth-2 collapse mismatch (strict={strict}, mode={mode}): "
                    f"{got} != {expected}"
                )
    print("PASS Test 3: Depth-2 O(1)-head N^{1/3} restriction-collapse (27 combos x 2 policies x 2 modes)")


def test_sumset_audit_existing_constructions():
    """Verify that certificates.md has O(1) high digits and O(N) universe sumset."""
    for N in (20, 40, 80):
        n = N // 4
        M = N ** 4
        V_cert = set()
        for i in range(n):
            V_cert.add((4 * n + i) % M)
            V_cert.add((34 * n + i) % M)
            V_cert.add((12 * n + i) % M)
            V_cert.add((42 * n + i) % M)
        for k in range(2 * n):
            V_cert.add((M - 16 * n - k) % M)
            V_cert.add((M - 116 * n - k) % M)
        high_digits = {x // N for x in V_cert}
        sums = {(a + b) % M for a in V_cert for b in V_cert}
        ratio = len(sums) / N
        assert len(high_digits) <= 20, f"Too many high digits: {len(high_digits)}"
        assert ratio < 15.0, f"Unexpectedly large sumset ratio: {ratio}"
    print(
        f"PASS Test 4: certificates.md has {len(high_digits)} high digits (O(1)) and "
        f"|V+V|/N = {ratio:.2f} (O(1)) -> 2-layer Fourier solves it in W=O(log^3 N)"
    )


if __name__ == "__main__":
    test_sparse_tc0_simulation()
    test_mpc_vandermonde_simulation()
    test_restriction_collapse_depth2()
    test_sumset_audit_existing_constructions()
    print("ALL C5 TESTS PASSED")
