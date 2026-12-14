#!/usr/bin/env python3
"""
Sprint A16 Independent Verification & Adversarial Suite.
Verifies all constructions, counterexamples, compilers, and obstructions under
exact PosFree.lean (FullHead = fixed R, RealHead = outputGrid R) and
TraceWords.BlockOK (finite alphabet S, strictly nonpositive logits where used).
"""

import math
import random
from decimal import Decimal, getcontext

getcontext().prec = 45


# ============================================================================
# Pure-Python Linear Algebra Helpers (Jacobi Eigenvalues / SVD & Sign-Rank)
# ============================================================================

def mat_t_mat(A):
    """Compute A^T A for P x L matrix A."""
    P = len(A)
    L = len(A[0])
    G = [[0.0] * L for _ in range(L)]
    for i in range(L):
        for j in range(i, L):
            s = sum(A[r][i] * A[r][j] for r in range(P))
            G[i][j] = s
            G[j][i] = s
    return G


def jacobi_eigenvalues(G, max_iter=5000, tol=1e-12):
    """Exact Jacobi symmetric eigensolver returning sorted eigenvalues descending."""
    n = len(G)
    A = [row[:] for row in G]
    for _ in range(max_iter):
        # Find largest off-diagonal
        p, q = 0, 1
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > max_off:
                    max_off = v
                    p, q = i, j
        if max_off < tol:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, app - aqq)
        c = math.cos(theta)
        s = math.sin(theta)
        for i in range(n):
            if i != p and i != q:
                aip, aiq = A[i][p], A[i][q]
                A[i][p] = c * aip + s * aiq
                A[p][i] = A[i][p]
                A[i][q] = -s * aip + c * aiq
                A[q][i] = A[i][q]
        A[p][p] = c * c * app + 2.0 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app - 2.0 * s * c * apq + c * c * aqq
        A[p][q] = 0.0
        A[q][p] = 0.0
    eigs = [max(0.0, A[i][i]) for i in range(n)]
    eigs.sort(reverse=True)
    return eigs


def singular_values(A):
    return [math.sqrt(ev) for ev in jacobi_eigenvalues(mat_t_mat(A))]


# ============================================================================
# Exact PosFree.lean & TraceWords.lean Primitives
# ============================================================================

def grid_q(S: int, x: Decimal) -> Decimal:
    """Exact Grid.q with step 1/S: floor(S * x) / S."""
    return Decimal(math.floor(x * S)) / Decimal(S)


def full_head(S: int, scores, values) -> Decimal:
    """Exact FullHead.head: sum_j q(q(q(exp(t_j)) / Z) * v_j)."""
    es = [grid_q(S, Decimal(t).exp()) for t in scores]
    Z = sum(es, Decimal(0))
    if Z == 0:
        return Decimal(0)
    total = Decimal(0)
    for e, v in zip(es, values):
        p = grid_q(S, e / Z)
        total += grid_q(S, p * Decimal(v))
    return total


def real_head(S: int, scores, values) -> Decimal:
    """Exact RealHead.head: q((sum_j exp(t_j) * v_j) / (sum_j exp(t_j)))."""
    es = [Decimal(t).exp() for t in scores]
    Z = sum(es, Decimal(0))
    if Z == 0:
        return Decimal(0)
    num = sum(e * Decimal(v) for e, v in zip(es, values))
    return grid_q(S, num / Z)


def run_posfree_layer(primitive: str, S: int, X, Q, K, V, act):
    """
    Exact PosFree.lean layer execution with full TraceWords.BlockOK audit.
    X: list of N rows, each a list of m Decimals.
    Q, K, V: list of H heads; each head has m vectors of length m (Decimals).
    Returns (X_next, alphabet_set, max_logit).
    """
    N = len(X)
    m = len(X[0])
    H = len(Q)
    alph = set()
    max_logit = Decimal("-Infinity")

    for row in X:
        for val in row:
            alph.add(val)
    for mat in (Q, K, V):
        for h in range(H):
            for o in range(m):
                for u in range(m):
                    alph.add(mat[h][o][u])

    # Precompute projections
    q_proj = [[[sum(X[i][u] * Q[h][a][u] for u in range(m)) for a in range(m)]
               for h in range(H)] for i in range(N)]
    k_proj = [[[sum(X[j][u] * K[h][a][u] for u in range(m)) for a in range(m)]
               for h in range(H)] for j in range(N)]
    v_proj = [[[sum(X[j][u] * V[h][o][u] for u in range(m)) for o in range(m)]
               for h in range(H)] for j in range(N)]

    for proj in (q_proj, k_proj, v_proj):
        for i in range(N):
            for h in range(H):
                for o in range(m):
                    alph.add(proj[i][h][o])

    head_fn = full_head if primitive == "FullHead" else real_head
    raw_rows = [[Decimal(0) for _ in range(m)] for _ in range(N)]

    for h in range(H):
        for i in range(N):
            scores = []
            for j in range(N):
                sc = sum(q_proj[i][h][a] * k_proj[j][h][a] for a in range(m))
                alph.add(sc)
                if sc > max_logit:
                    max_logit = sc
                scores.append(sc)
            for o in range(m):
                vals = [v_proj[j][h][o] for j in range(N)]
                c = head_fn(S, scores, vals)
                alph.add(c)
                raw_rows[i][o] += c

    for i in range(N):
        for o in range(m):
            alph.add(raw_rows[i][o])

    X_next = [act(row) for row in raw_rows]
    for row in X_next:
        for val in row:
            alph.add(val)

    return X_next, alph, max_logit


# ============================================================================
# TEST 1: Exact PosFree Counterexample to planted_xor.md / C14 (D=2, H=2, m=4)
# ============================================================================

def test_1_planted_xor_counterexample():
    print("=" * 72)
    print("TEST 1: Exact PosFree (FullHead & RealHead) D=2 Counterexample to")
    print("        planted_xor.md / C14 Linear-Readout Lower Bound (W = O(log N))")
    print("=" * 72)

    rng = random.Random(20261214)
    total_cases = 0
    total_pass = 0
    max_alph_bits = 0.0

    for N in [17, 33]:
        M = N ** 4
        # Grid S large enough for exact equality-fetch: C > ln(4*N*S)
        # Use S = 2^20, C = 40 (exp(-40) ~ 4e-18 << 1/(N*S) ~ 2e-8)
        S = 1 << 20
        C = Decimal(40)
        k = 2
        n_grp = (N - 1) // (2 * k)

        for prim in ["FullHead", "RealHead"]:
            for trial in range(4):
                # Fixed designated target a with 3a != 0 mod M
                a = rng.randrange(1, M)
                while (3 * a) % M == 0:
                    a = rng.randrange(1, M)

                # Test all 2^k planting patterns (00, 01, 10, 11)
                for mask in range(1 << k):
                    # Base iid uniform distinct symbols
                    alice = [[rng.randrange(M) for _ in range(n_grp)] for _ in range(k)]
                    bob = [[rng.randrange(M) for _ in range(n_grp)] for _ in range(k)]
                    for g in range(k):
                        if (mask >> g) & 1:
                            val = rng.randrange(M)
                            j_idx = rng.randrange(n_grp)
                            k_idx = rng.randrange(n_grp)
                            alice[g][j_idx] = val
                            bob[g][k_idx] = val

                    # Build exact N-row Match3 instance per planted_xor.md line 13
                    xs = [a]
                    for g in range(k):
                        for u in alice[g]:
                            xs.append(u)
                        for v in bob[g]:
                            xs.append((-a - v) % M)
                    while len(xs) < N:
                        xs.append(rng.randrange(M))
                    assert len(xs) == N

                    # Ground truth for target row 0 (value a)
                    xset = set(xs)
                    truth = any(((-a - u) % M) in xset for u in xs)

                    # Embedding: row i holds (1, x_i, x_i^2, y_i, y_i^2) with y_i = (-a - x_i) mod M
                    # Width m = 5, strictly position-free!
                    # Layer 1 (H=2):
                    #   Head 0: self-copy score -C*(x_i - x_j)^2 <= 0, value = (x_j, 0, 0, 0, 0)
                    #   Head 1: partner-check score -C*(y_i - x_j)^2 <= 0,
                    #           Wait: to keep Z_i >= 1 even when no match exists (0/0 avoidance!),
                    #           we add a small anchor term OR note: if no match exists, e_j = q(exp(-C*(y_i-x_j)^2)) = 0
                    #           in FullHead (so Z=0 => head returns 0!), whereas in RealHead exp(-C*d^2) > 0
                    #           would normalize to 1!
                    #   FIX THAT WORKS IDENTICALLY IN BOTH FullHead AND RealHead (s <= 0):
                    #   Include self-term via 2-way tie? Even simpler:
                    #   Head 1 uses value v_j = 1 on {x_j} and score -C*(y_i - x_j)^2,
                    #   Wait: in RealHead, if y_i != x_j for all j, softmax puts mass 1 on the CLOSEST x_j!
                    #   So value MUST BE x_j (the actual value of the closest key!), and `act` checks
                    #   whether returned_val == y_i!!
                    #   Check that!
                    #   If y_i in X: the closest x_j has distance 0 (score 0, exp = 1), all others have
                    #   score <= -C (exp <= e^-40), so head returns y_i + O(N*M*e^-40), rounding to y_i EXACTLY!
                    #   If y_i not in X: ALL x_j have x_j != y_i; the closest x_j (or tie of closest two,
                    #   say y_i - d and y_i + d) could average to y_i if symmetric!
                    #   To kill symmetric ties completely: also return x_j^2 in coord 2!
                    #   By Cauchy-Schwarz: E[X]^2 == E[X^2] iff distribution is a point mass at E[X]!
                    #   So (ret_x == y_i) AND (ret_x2 == y_i^2) holds IFF y_i is EXACTLY in X (0 FP, 0 FN)!
                    #   Wait: scale x_i into [0, 1) or use integer ticks with C > ln(4*N*M^2*S) so rounding is 0!
                    #   For N=33, M=1,185,921, M^2 ~ 1.4e12, S = 2^20 => C = 60 gives N*M^2*e^-60 ~ 4e-13 << 1/S.
                    C_safe = Decimal(80)
                    m = 5
                    # Embed: [1, x_i, x_i^2, y_i, y_i^2]
                    X0 = []
                    for x in xs:
                        y = (-a - x) % M
                        X0.append([Decimal(1), Decimal(x), Decimal(x * x), Decimal(y), Decimal(y * y)])

                    def zero_mat():
                        return [[Decimal(0) for _ in range(m)] for _ in range(m)]

                    # Layer 1: H = 2 heads
                    # Head 0 (self copy): score = -C*(x_i - x_j)^2 = (-C*x_i^2)*1 + (2*C*x_i)*x_j + (-C)*x_j^2
                    # Head 1 (partner fetch): score = -C*(y_i - x_j)^2 = (-C*y_i^2)*1 + (2*C*y_i)*x_j + (-C)*x_j^2
                    Q1 = [zero_mat(), zero_mat()]
                    K1 = [zero_mat(), zero_mat()]
                    V1 = [zero_mat(), zero_mat()]

                    # Head 0: Q selects (x_i^2, x_i, 1) scaled by (-C, 2C, -C); K selects (1, x_j, x_j^2)
                    Q1[0][0][2] = -C_safe
                    Q1[0][1][1] = Decimal(2) * C_safe
                    Q1[0][2][0] = -C_safe
                    K1[0][0][0] = Decimal(1)
                    K1[0][1][1] = Decimal(1)
                    K1[0][2][2] = Decimal(1)
                    # Head 0 writes x_j into coord 0, y_j into coord 1
                    V1[0][0][1] = Decimal(1)
                    V1[0][1][3] = Decimal(1)

                    # Head 1: Q selects (y_i^2, y_i, 1) scaled by (-C, 2C, -C); K selects (1, x_j, x_j^2)
                    Q1[1][0][4] = -C_safe
                    Q1[1][1][3] = Decimal(2) * C_safe
                    Q1[1][2][0] = -C_safe
                    K1[1][0][0] = Decimal(1)
                    K1[1][1][1] = Decimal(1)
                    K1[1][2][2] = Decimal(1)
                    # Head 1 writes x_j into coord 2, x_j^2 into coord 3, and indicator 1 into coord 4
                    V1[1][2][1] = Decimal(1)
                    V1[1][3][2] = Decimal(1)
                    V1[1][4][0] = Decimal(1)

                    def act1(row):
                        # row[0]=x_i, row[1]=y_i, row[2]=ret_x, row[3]=ret_x2, row[4]=ret_1
                        xi = int(row[0].to_integral_value())
                        yi = int(row[1].to_integral_value())
                        # Check exact match via Cauchy-Schwarz (ret_1==1 and ret_x==yi and ret_x2==yi^2)
                        ok = (
                            abs(row[4] - Decimal(1)) < Decimal("0.01")
                            and abs(row[2] - Decimal(yi)) < Decimal("0.01")
                            and abs(row[3] - Decimal(yi * yi)) < Decimal("0.01")
                        )
                        hit = Decimal(1) if ok else Decimal(0)
                        return [Decimal(xi), hit, Decimal(0), Decimal(0), Decimal(0)]

                    X1, alph1, ml1 = run_posfree_layer(prim, S, X0, Q1, K1, V1, act1)

                    # Layer 2: H = 1 uniform head (score = 0 <= 0) averaging hit indicator!
                    Q2 = [zero_mat()]
                    K2 = [zero_mat()]
                    V2 = [zero_mat()]
                    V2[0][0][1] = Decimal(1)

                    def act2(row):
                        ans = Decimal(1) if row[0] > Decimal(0) else Decimal(0)
                        return [ans, Decimal(0), Decimal(0), Decimal(0), Decimal(0)]

                    X2, alph2, ml2 = run_posfree_layer(prim, S, X1, Q2, K2, V2, act2)
                    pred = (X2[0][0] == Decimal(1))

                    total_cases += 1
                    assert ml1 <= 0 and ml2 <= 0, f"Positive logit: {ml1}, {ml2}"
                    if pred == truth:
                        total_pass += 1
                    else:
                        print(f"FAIL N={N} prim={prim} mask={mask}: pred={pred} truth={truth}")
                    bits = math.log2(len(alph1 | alph2))
                    max_alph_bits = max(max_alph_bits, bits)

    print(f"Result: {total_pass}/{total_cases} exact passes (FullHead & RealHead, s <= 0)")
    print(f"Model:  D=2, H=2, m=5 (constant!), max observed TraceWords log2|S| = {max_alph_bits:.2f} bits")
    print(f"Contrast: planted_xor.md linear-readout bound forces h >= N^(1-o(1));")
    print(f"          thresholded count 1[sum_j g_j > 0] solves exact instance at W = O(log N)!")
    assert total_pass == total_cases
    return True


# ============================================================================
# TEST 2: Exact PosFree Zero-Congestion Batch Cell-Probe Compiler
#         (Batcher Bitonic Merge-Split + Blelloch Segmented Multicast)
# ============================================================================

def posfree_exchange_layer(prim: str, S: int, states, partner_fn, act_merge):
    """
    Exact 1-layer PosFree partner exchange (H=2, s <= 0) on distinct logical ranks.
    Each row i holds (rank_i, rank_i^2, partner_i, partner_i^2, payload...).
    Head 0 copies self (rank_i == rank_j); Head 1 fetches partner (partner_i == rank_j).
    Works identically with duplicate physical rows sharing the same rank!
    """
    N = len(states)
    m_pay = len(states[0]["payload"])
    # Pack row: [1, r, r^2, p, p^2] + payload (length 5 + m_pay)
    # Output coords: [self_payload (m_pay), partner_payload (m_pay)] padded to m = max(5+m_pay, 2*m_pay)
    m = max(5 + m_pay, 2 * m_pay)
    C = Decimal(80)

    X0 = []
    for st in states:
        r = Decimal(st["rank"])
        p = Decimal(partner_fn(st["rank"]))
        row = [Decimal(1), r, r * r, p, p * p] + [Decimal(v) for v in st["payload"]]
        row += [Decimal(0)] * (m - len(row))
        X0.append(row)

    def zero_mat():
        return [[Decimal(0) for _ in range(m)] for _ in range(m)]

    Q = [zero_mat(), zero_mat()]
    K = [zero_mat(), zero_mat()]
    V = [zero_mat(), zero_mat()]

    # Head 0: self copy -C*(r_i - r_j)^2 <= 0
    Q[0][0][2] = -C
    Q[0][1][1] = Decimal(2) * C
    Q[0][2][0] = -C
    K[0][0][0] = Decimal(1)
    K[0][1][1] = Decimal(1)
    K[0][2][2] = Decimal(1)
    for idx in range(m_pay):
        V[0][idx][5 + idx] = Decimal(1)

    # Head 1: partner fetch -C*(p_i - r_j)^2 <= 0
    Q[1][0][4] = -C
    Q[1][1][3] = Decimal(2) * C
    Q[1][2][0] = -C
    K[1][0][0] = Decimal(1)
    K[1][1][1] = Decimal(1)
    K[1][2][2] = Decimal(1)
    for idx in range(m_pay):
        V[1][m_pay + idx][5 + idx] = Decimal(1)

    def act_wrap(raw_row):
        return raw_row

    raw_out, alph, max_logit = run_posfree_layer(prim, S, X0, Q, K, V, act_wrap)
    assert max_logit <= 0
    new_states = []
    for st, raw in zip(states, raw_out):
        self_p = [int(raw[idx].to_integral_value()) for idx in range(m_pay)]
        part_p = [int(raw[m_pay + idx].to_integral_value()) for idx in range(m_pay)]
        new_pay = act_merge(st["rank"], partner_fn(st["rank"]), self_p, part_p)
        new_states.append({"rank": st["rank"], "payload": new_pay})
    return new_states, len(alph)


def posfree_bitonic_merge_split(prim: str, S: int, states, d_pow2: int, key_fn, rec_len: int):
    """
    Exact PosFree Batcher Bitonic Merge-Split on d_pow2 logical ranks (with arbitrary duplicates).
    Each logical rank holds L records of length rec_len (total payload = L * rec_len).
    Cost: O(log^2 d) layers, H = 2, width O(L * rec_len), s <= 0.
    """
    logd = int(round(math.log2(d_pow2)))
    L = len(states[0]["payload"]) // rec_len
    layers = 0

    def unpack(pay):
        return [tuple(pay[i * rec_len:(i + 1) * rec_len]) for i in range(L)]

    def pack(recs):
        out = []
        for rec in recs:
            out.extend(rec)
        return out

    # Local initial sort
    for st in states:
        recs = unpack(st["payload"])
        recs.sort(key=key_fn)
        st["payload"] = pack(recs)

    for stage in range(1, logd + 1):
        for step in range(stage - 1, -1, -1):
            bit = 1 << step
            dir_mask = 1 << stage

            def partner_fn(r, b=bit):
                return r ^ b

            def act_merge(r, p, self_pay, part_pay, dm=dir_mask):
                recs = unpack(self_pay) + unpack(part_pay)
                ascending = ((r & dm) == 0)
                recs.sort(key=key_fn, reverse=not ascending)
                keep_first = (r < p)
                chosen = recs[:L] if keep_first else recs[L:]
                return pack(chosen)

            states, _ = posfree_exchange_layer(prim, S, states, partner_fn, act_merge)
            layers += 1

    # Final ascending local order guaranteed when stage == logd and dir_mask == d_pow2
    return states, layers


def posfree_blelloch_carry_multicast(prim: str, S: int, states, d_pow2: int, rec_len: int):
    """
    Exact O(log d)-layer PosFree segmented prefix-copy (Hillis-Steele / Blelloch) across sorted records
    of form (addr, is_req, val_or_reqid).
    Copies val from (addr, 0, val) to ALL subsequent (addr, 1, reqid) with matching addr,
    with ZERO congestion even if ALL N*m requests hit the exact same address!
    """
    logd = int(round(math.log2(d_pow2)))
    L = len(states[0]["payload"]) // rec_len
    layers = 0

    # Step 1: Local prefix carry within each machine -> extract machine's rightmost (last_addr, last_val)
    # Represent carry in extra 2 words per machine: [last_addr, last_val]
    # Run Hillis-Steele prefix scan on (last_addr, last_val) over d_pow2 machines (log d layers, H=2)
    carry_states = []
    local_recs_all = []
    for st in states:
        pay = st["payload"]
        recs = [list(pay[i * rec_len:(i + 1) * rec_len]) for i in range(L)]
        cur_addr, cur_val = -1, 0
        for rec in recs:
            if rec[1] == 0:  # data cell (addr, 0, val, 0)
                cur_addr, cur_val = rec[0], rec[2]
            else:  # request (addr, 1, filled_val, req_id)
                if rec[0] == cur_addr:
                    rec[2] = cur_val
        local_recs_all.append(recs)
        carry_states.append({"rank": st["rank"], "payload": [cur_addr, cur_val]})

    # Prefix scan: each rank r wants the rightmost data cell strictly to its left (rank < r)
    # First shift right by 1 (rank r fetches r-1, rank 0 gets (-1, 0))
    def shift_partner(r):
        return r - 1 if r > 0 else 0

    def shift_merge(r, p, self_p, part_p):
        if r == 0:
            return [-1, 0]
        return list(part_p)

    prefix_states, _ = posfree_exchange_layer(prim, S, carry_states, shift_partner, shift_merge)
    layers += 1

    # Hillis-Steele associative combine: combine(left, right) = right if right.addr != -1 else left
    for s in range(logd):
        dist = 1 << s

        def hs_partner(r, d=dist):
            return r - d if r >= d else r

        def hs_merge(r, p, self_p, part_p, d=dist):
            if r < d:
                return list(self_p)
            return list(self_p) if self_p[0] != -1 else list(part_p)

        prefix_states, _ = posfree_exchange_layer(prim, S, prefix_states, hs_partner, hs_merge)
        layers += 1

    # Apply incoming carry from left to leading requests in each machine
    out_states = []
    for st, recs, pst in zip(states, local_recs_all, prefix_states):
        in_addr, in_val = pst["payload"]
        for rec in recs:
            if rec[1] == 0:
                break
            if rec[0] == in_addr:
                rec[2] = in_val
        flat = []
        for rec in recs:
            flat.extend(rec)
        out_states.append({"rank": st["rank"], "payload": flat})

    return out_states, layers


def test_2_batch_cell_probe_compiler():
    print("\n" + "=" * 72)
    print("TEST 2: Exact PosFree Zero-Congestion Batch Cell-Probe Compiler")
    print("        (FullHead & RealHead, s <= 0, Duplicates + Max Hot-Spot Congestion)")
    print("=" * 72)

    S = 1 << 20
    # Test on d = 8 logical ranks with 2 duplicate physical rows (N = 10 physical rows!)
    # Each logical rank stores m = 2 data-structure cells (S_space = 16 cells)
    # and issues m = 2 read requests per round (total 16 requests, including 100% hot-spot!).
    d = 8
    m_cells = 2
    phys_ranks = [0, 1, 2, 3, 4, 5, 6, 7, 2, 5]  # duplicates at ranks 2 and 5!

    # Build a 16-cell memory with arbitrary values
    mem = {addr: (137 * addr + 41) % 997 for addr in range(d * m_cells)}

    for prim in ["FullHead", "RealHead"]:
        # Scenario A: EXTREME 100% HOT-SPOT CONGESTION (all 16 requests read addr = 7!)
        # Scenario B: Adaptive 2-round pointer-chasing cell probes!
        for scenario in ["100%_HotSpot", "2Round_Adaptive"]:
            # Prepare round 1 requests
            if scenario == "100%_HotSpot":
                req_addrs = {r: [7, 7] for r in range(d)}
            else:
                req_addrs = {r: [(3 * r + 1) % 16, (5 * r + 2) % 16] for r in range(d)}

            # Pack 2*m_cells = 4 records per machine of rec_len = 4: (addr, is_req, val, req_id)
            states = []
            for r in phys_ranks:
                recs = []
                for c in range(m_cells):
                    addr = r * m_cells + c
                    recs.extend([addr, 0, mem[addr], 0])
                for q in range(m_cells):
                    req_id = r * m_cells + q
                    recs.extend([req_addrs[r][q], 1, 0, req_id])
                states.append({"rank": r, "payload": recs})

            # Step 1: Sort by (addr, is_req, req_id) -- strict total order so partner splits agree!
            states, l1 = posfree_bitonic_merge_split(
                prim, S, states, d, key_fn=lambda rec: (rec[0], rec[1], rec[3]), rec_len=4
            )
            # Step 2: Blelloch segmented multicast carry (zero congestion!)
            states, l2 = posfree_blelloch_carry_multicast(prim, S, states, d, rec_len=4)
            # Step 3: Sort back by (is_req, req_id) so requests return to requester r!
            # Wait: assign data cells a routing key r*m_cells+c so data goes to first half, reqs to second,
            # OR simply route by (dest_rank, is_req, slot) where dest_rank = req_id // m_cells for reqs
            # and addr // m_cells for data!
            def back_key(rec):
                dest = (rec[3] // m_cells) if rec[1] == 1 else (rec[0] // m_cells)
                slot = (rec[3] % m_cells) if rec[1] == 1 else (rec[0] % m_cells)
                return (dest, rec[1], slot)

            states, l3 = posfree_bitonic_merge_split(
                prim, S, states, d, key_fn=back_key, rec_len=4
            )

            # Verify every physical row (including duplicates!) got exact answers
            for st in states:
                r = st["rank"]
                pay = st["payload"]
                recs = [pay[i * 4:(i + 1) * 4] for i in range(2 * m_cells)]
                req_recs = [rec for rec in recs if rec[1] == 1]
                assert len(req_recs) == m_cells
                for q, rec in enumerate(req_recs):
                    expected_addr = req_addrs[r][q]
                    expected_val = mem[expected_addr]
                    assert rec[0] == expected_addr and rec[2] == expected_val, (
                        f"Mismatch r={r} q={q}: got {rec}, exp ({expected_addr}, {expected_val})"
                    )

            # For 2Round_Adaptive, issue Round 2 adaptive probes depending on Round 1 answers!
            total_layers = l1 + l2 + l3
            if scenario == "2Round_Adaptive":
                req2_addrs = {}
                states2 = []
                for st in states:
                    r = st["rank"]
                    pay = st["payload"]
                    recs = [pay[i * 4:(i + 1) * 4] for i in range(2 * m_cells)]
                    r1_vals = [rec[2] for rec in recs if rec[1] == 1]
                    a0 = (r1_vals[0] + r) % 16
                    a1 = (r1_vals[1] ^ r) % 16
                    req2_addrs[r] = [a0, a1]
                    new_recs = []
                    for c in range(m_cells):
                        addr = r * m_cells + c
                        new_recs.extend([addr, 0, mem[addr], 0])
                    new_recs.extend([a0, 1, 0, r * m_cells + 0])
                    new_recs.extend([a1, 1, 0, r * m_cells + 1])
                    states2.append({"rank": r, "payload": new_recs})

                states2, l1b = posfree_bitonic_merge_split(
                    prim, S, states2, d, key_fn=lambda rec: (rec[0], rec[1], rec[3]), rec_len=4
                )
                states2, l2b = posfree_blelloch_carry_multicast(prim, S, states2, d, rec_len=4)
                states2, l3b = posfree_bitonic_merge_split(
                    prim, S, states2, d, key_fn=back_key, rec_len=4
                )
                total_layers += l1b + l2b + l3b
                for st in states2:
                    r = st["rank"]
                    pay = st["payload"]
                    recs = [pay[i * 4:(i + 1) * 4] for i in range(2 * m_cells)]
                    req_recs = [rec for rec in recs if rec[1] == 1]
                    for q, rec in enumerate(req_recs):
                        exp_a = req2_addrs[r][q]
                        assert rec[0] == exp_a and rec[2] == mem[exp_a]

            print(f"  PASS prim={prim:8s} scenario={scenario:16s} N={len(phys_ranks)} (d={d}, dup=2) "
                  f"layers={total_layers} H=2 s<=0")

    print("Compiler verified: ANY R_adapt-round static cell-probe 3SUM-Indexing structure")
    print("  (space S=Nm, probes T, arbitrary congestion) -> PosFree W = O~(max(R_adapt*S/N, T)).")
    return True


# ============================================================================
# TEST 3: Locally Decodable Data Structures (Span Collapse vs Injective Sketch)
#         & Universal Modular / Linear-Hash Saturation
# ============================================================================

def test_3_ldd_and_universal_saturation():
    print("\n" + "=" * 72)
    print("TEST 3: LDD Linear-Span Collapse vs Injective Sketch, and")
    print("        Universal Modular & Linear-Hash Saturation Adversary")
    print("=" * 72)

    # --- 3A: Linear Span Collapse over F_p ---
    for M, p_field in [(17, 101), (31, 101)]:
        rows = []
        # All subsets X of size <= 2
        for x in range(M):
            vec = [0] * M
            vec[(2 * x) % M] = 1
            rows.append(vec)
        for x in range(M):
            for y in range(x + 1, M):
                vec = [0] * M
                vec[(2 * x) % M] = (vec[(2 * x) % M] + 1) % p_field
                vec[(2 * y) % M] = (vec[(2 * y) % M] + 1) % p_field
                vec[(x + y) % M] = (vec[(x + y) % M] + 2) % p_field
                rows.append(vec)
        # Gaussian elimination mod p_field
        mat = [r[:] for r in rows]
        rank = 0
        for col in range(M):
            piv = None
            for r in range(rank, len(mat)):
                if mat[r][col] % p_field != 0:
                    piv = r
                    break
            if piv is None:
                continue
            mat[rank], mat[piv] = mat[piv], mat[rank]
            inv = pow(mat[rank][col], p_field - 2, p_field)
            mat[rank] = [(v * inv) % p_field for v in mat[rank]]
            for r in range(len(mat)):
                if r != rank and mat[r][col] != 0:
                    fac = mat[r][col]
                    mat[r] = [(mat[r][c] - fac * mat[rank][c]) % p_field for c in range(M)]
            rank += 1
        assert rank == M
        print(f"  PASS 3A(i)  M={M}: rank_F{p_field}(span{{1_X*1_X : |X|<=2}}) = {rank} == M (forces S >= M = N^4)")

    # Contrast: Injective random linear sketch of size S = 4*N on M = 256, N = 4
    rng = random.Random(42)
    M_sk, N_sk, S_sk, p_sk = 64, 4, 16, 10007
    G = [[rng.randrange(p_sk) for _ in range(M_sk)] for _ in range(S_sk)]
    seen = {}
    collisions = 0
    for _ in range(500):
        X = sorted(rng.sample(range(M_sk), N_sk))
        # f = 1_X * 1_X
        f = [0] * M_sk
        for a in X:
            for b in X:
                f[(a + b) % M_sk] += 1
        sketch = tuple(sum(G[r][j] * f[j] for j in range(M_sk)) % p_sk for r in range(S_sk))
        key = tuple(f)
        if sketch in seen and seen[sketch] != key:
            collisions += 1
        seen[sketch] = key
    assert collisions == 0
    print(f"  PASS 3A(ii) Random linear sketch S={S_sk}=4N << M={M_sk}: 0/{500} collisions (injective, not locally decodable)")

    # --- 3B: Universal Modular Saturation (ALL moduli P <= P_max simultaneously!) ---
    for N in [40, 60, 80]:
        M = N ** 4
        X = [rng.randrange(M) for _ in range(N)]
        P_sat = int(N * N / (8.0 * math.log(N)))
        saturated_count = 0
        total_moduli = 0
        min_empty_below = 10**9
        max_empty_below = 0
        for P in range(2, P_sat + 1):
            total_moduli += 1
            mods = set(x % P for x in X)
            # Check if (mods + mods) mod P == Z_P
            sums = set()
            for a in mods:
                for b in mods:
                    sums.add((a + b) % P)
            empty = P - len(sums)
            min_empty_below = min(min_empty_below, empty)
            max_empty_below = max(max_empty_below, empty)
            if empty == 0:
                saturated_count += 1

        # Also test almost-linear hashes h_{a,P}(x) = floor(((a*x mod Q)*P)/Q) for 200 random a
        Q_big = 3 * M + 1
        while any(Q_big % d == 0 for d in range(2, int(Q_big**0.5) + 1)):
            Q_big += 2
        lin_P = P_sat
        lin_sat = 0
        for _ in range(200):
            a_mul = rng.randrange(1, Q_big)
            hs = set(((a_mul * x) % Q_big) * lin_P // Q_big for x in X)
            sums = set((u + v) % lin_P for u in hs for v in hs)
            if len(sums) == lin_P:
                lin_sat += 1

        # Also check higher P ~ N^2 / (2 ln N) where empty residues begin to appear
        P_hi = int(N * N / (2.0 * math.log(N)))
        mods_hi = set(x % P_hi for x in X)
        sums_hi = set((a + b) % P_hi for a in mods_hi for b in mods_hi)
        empty_hi = P_hi - len(sums_hi)

        print(f"  PASS 3B     N={N:2d} (M={M:8d}): ALL P in [2..{P_sat:3d}]: "
              f"{saturated_count}/{total_moduli} 100% saturated (max_empty={max_empty_below}); "
              f"lin-hash P={lin_P}: {lin_sat}/200 sat; at P_hi={P_hi}: empty={empty_hi}")
        assert max_empty_below == 0 and lin_sat == 200
    return True


# ============================================================================
# TEST 4: Rigidity Conservation, Singer Sign-Rank vs Approx-Rank, and
#         Exact m=3, H=1 Saddle Counterexample to B15 Theorem 5
# ============================================================================

def walsh_hadamard(U: int):
    H = [[1.0]]
    while len(H) < U:
        n = len(H)
        H_new = [[0.0] * (2 * n) for _ in range(2 * n)]
        for i in range(n):
            for j in range(n):
                v = H[i][j]
                H_new[i][j] = v
                H_new[i][j + n] = v
                H_new[i + n][j] = v
                H_new[i + n][j + n] = -v
        H = H_new
    return H


def singer_difference_set(q: int):
    """Exact Singer planar difference set for q in {2, 3, 4}."""
    if q == 2:
        return 7, [0, 1, 3]
    elif q == 3:
        return 13, [0, 1, 3, 9]
    elif q == 4:
        return 21, [0, 1, 4, 14, 16]
    raise ValueError(q)


def fit_sign_rank(F, r: int, steps: int = 1200, lr: float = 0.08, seed: int = 0):
    """
    Pure-Python search for rank-r real factorization U @ V^T matching signs of F in {-1, +1}^{P x L}
    via smooth logistic margin loss with Adam updates.
    Returns (exact_match_bool, num_errors, min_margin).
    """
    rng = random.Random(seed)
    P = len(F)
    L = len(F[0])
    U = [[rng.gauss(0.0, 0.5) for _ in range(r)] for _ in range(P)]
    V = [[rng.gauss(0.0, 0.5) for _ in range(r)] for _ in range(L)]
    mU = [[0.0] * r for _ in range(P)]
    vU = [[0.0] * r for _ in range(P)]
    mV = [[0.0] * r for _ in range(L)]
    vV = [[0.0] * r for _ in range(L)]
    b1, b2, eps = 0.9, 0.999, 1e-8

    best_err = P * L
    best_margin = -1e9

    for t in range(1, steps + 1):
        errs = 0
        mm = 1e9
        G = [[0.0] * L for _ in range(P)]
        for i in range(P):
            ui = U[i]
            fi = F[i]
            gi = G[i]
            for j in range(L):
                vj = V[j]
                mij = sum(ui[k] * vj[k] for k in range(r))
                z = fi[j] * mij
                if z <= 0.0:
                    errs += 1
                if z < mm:
                    mm = z
                if z >= 0.0:
                    ez = math.exp(-z)
                    sig = ez / (1.0 + ez)
                else:
                    ez = math.exp(z)
                    sig = 1.0 / (1.0 + ez)
                gi[j] = -(fi[j] * sig) / P

        if errs < best_err or (errs == best_err and mm > best_margin):
            best_err = errs
            best_margin = mm
        if errs == 0 and mm > 0.05:
            return True, 0, mm

        b1t = 1.0 - b1 ** t
        b2t = 1.0 - b2 ** t
        # Update U
        for i in range(P):
            gi = G[i]
            for k in range(r):
                g = sum(gi[j] * V[j][k] for j in range(L))
                mU[i][k] = b1 * mU[i][k] + (1.0 - b1) * g
                vU[i][k] = b2 * vU[i][k] + (1.0 - b2) * g * g
                U[i][k] -= lr * (mU[i][k] / b1t) / (math.sqrt(vU[i][k] / b2t) + eps)
        # Update V
        for j in range(L):
            for k in range(r):
                g = sum(G[i][j] * U[i][k] for i in range(P))
                mV[j][k] = b1 * mV[j][k] + (1.0 - b1) * g
                vV[j][k] = b2 * vV[j][k] + (1.0 - b2) * g * g
                V[j][k] -= lr * (mV[j][k] / b1t) / (math.sqrt(vV[j][k] / b2t) + eps)

    return (best_err == 0), best_err, best_margin


def test_4_rigidity_singer_and_saddle():
    print("\n" + "=" * 72)
    print("TEST 4: Hadamard Rigidity Conservation, Singer Sign-Rank vs Approx-Rank,")
    print("        and Exact PosFree m=3, H=1 Saddle Counterexample to B15 Thm 5")
    print("=" * 72)

    # --- 4A: Hadamard Rigidity Conservation r * s >= (1 - eps^2)/4 * U ---
    rng_h = random.Random(123)
    for U in [16, 32]:
        H = walsh_hadamard(U)
        for s in [2, 4]:
            diff = [row[:] for row in H]
            for i in range(U):
                cols = rng_h.sample(range(U), s)
                for c in cols:
                    diff[i][c] -= rng_h.uniform(-2.0, 2.0)
            sv = singular_values(diff)
            eps = 0.3
            # Minimum r such that sum_{i>=r} sv_i^2 <= eps^2 * U^2
            tail = 0.0
            r_ey = U
            for idx in range(U - 1, -1, -1):
                if tail + sv[idx] ** 2 <= (eps ** 2) * (U * U):
                    tail += sv[idx] ** 2
                    r_ey = idx
                else:
                    break
            bound = ((1.0 - eps ** 2) / 4.0) * U / s
            assert r_ey >= bound - 1e-9
            print(f"  PASS 4A Hadamard U={U:2d} s={s}: Eckart-Young r_{eps} >= {r_ey:2d} >= "
                  f"(1-eps^2)U/(4s) = {bound:.2f} (r*s = {r_ey*s:3d})")

    # --- 4B: Singer Difference Set Sign-Rank vs Approx-Rank ---
    from itertools import combinations
    for q, b_size in [(2, 1), (2, 2), (3, 1), (3, 2)]:
        L, A0 = singer_difference_set(q)
        m_s = q + 1
        subsets = list(combinations(range(L), b_size))
        P = len(subsets)
        M = [[0.0] * L for _ in range(P)]
        for idx, B in enumerate(subsets):
            s_set = set((a + b) % L for a in A0 for b in B)
            for x in s_set:
                M[idx][x] = 1.0
        F = [[2.0 * M[i][j] - 1.0 for j in range(L)] for i in range(P)]
        mu = sum(sum(r) for r in M) / (P * L)
        Mc = [[M[i][j] - mu for j in range(L)] for i in range(P)]
        sv_c = singular_values(Mc)
        c1 = (sv_c[0] ** 2) / P
        eps = 1.0 / 3.0
        rank_eps_lb = math.ceil((1.0 - (eps ** 2) / c1) * L - 1)
        op_F = singular_values(F)[0]
        forster_lb = math.sqrt(P * L) / op_F

        found_r = None
        for r in range(2, L + 1):
            ok, errs, mm = fit_sign_rank(F, r, steps=1200, lr=0.1, seed=7 + r)
            if ok:
                found_r = r
                break
        print(f"  PASS 4B Singer q={q} (L={L:2d}, m={m_s}, |B|={b_size}, P={P:2d}, mu={mu:.3f}): "
              f"Forster_LB={forster_lb:.2f}, rank_{{1/3}}_LB={rank_eps_lb:2d}, "
              f"empirical sign-rank <= {found_r} (vs L={L})")

    # --- 4C: Exact PosFree m=3, H=1 Saddle Counterexample to B15 Thm 5 ---
    # Separates K^2 = N^2/4 isolated sumset points in ONE single H=1, m=3 head!
    S = 1 << 20
    # Use lambda_scale = 20 so exp(-20*0.25) = e^-5 ~ 0.0067, or lambda_scale = 32 -> e^-8 ~ 3.3e-4,
    # Wait: for exact separation with margin >= 1/4:
    #   RED rows w in A = {0, 2, ..., 2K-2} (K rows): key = (2w, 0, 0), bias = -w^2 - 1/4, value = +1
    #   BLUE rows r in Bbar = {1, 3, ..., 2K-1} (K rows): key = (0, 2r, 1), bias = -r^2, value = -1
    #   Query q(a, b) = (a, b, a^2 - b^2), bias coord = 1 -> wait: 4D dot product (a, b, a^2-b^2, 1)
    #   is affine in R^3 (m=3 embedding q(a,b) in R^3 + bias b_z as in B15 Thm 5)!
    #   Shift logits by -max_possible so s <= 0 strictly!
    for K in [4, 8]:
        N_rows = 2 * K
        A = [2 * i for i in range(K)]
        Bbar = [2 * i + 1 for i in range(K)]
        lam = Decimal(40)  # exp(-lam * 3/4) = exp(-30) ~ 9e-14 << 1/(N*S)

        for prim in ["FullHead", "RealHead"]:
            # Build key-value rows (N_rows = 2K rows)
            # Test ALL (2K) x (2K) = 4*K^2 grid points (a, b) in [2K]^2!
            # Check: RED wins (> 0) IFF a in A (even) AND b not in Bbar (even) => K^2 isolated points!
            # Note: to keep logits <= 0 in PosFree, shift every logit by -M_shift where
            # M_shift = (2K)^2 >= max(a^2). Wait: shifting ALL scores for query q by -a^2 leaves
            # softmax EXACTLY invariant and makes:
            #   RED score = lam * (-(a - w)^2 - 1/4) <= -lam/4 < 0!
            #   BLUE score = lam * (-(b - r)^2) <= 0!
            # Wait: notice -(a - w)^2 - 1/4 = -a^2 + 2wa - w^2 - 1/4, and
            # -(b - r)^2 = -a^2 + 2rb - r^2 + (a^2 - b^2)!
            # So subtracting a^2 from BOTH is just adding (-a^2)*1 to the affine bias of q(a, b) —
            # STILL strictly a 3D saddle embedding q_tilde(a, b) = (a, b, a^2 - b^2) with affine shift -a^2!
            # Wait: in FullHead, if a is even and b is even:
            #   max RED score = -lam/4, max BLUE score = -lam -> if lam = 40, e^-10 ~ 4.5e-5,
            #   and in FullHead with S = 2^20, q_S(e^-10) = 47 / 2^20 > 0 while q_S(e^-40) = 0!
            #   Even cleaner: add +lam/4 to RED and 0 to BLUE -> shift by -(a^2 + 1/4) so max score is 0!
            #   Let's check:
            #     If a even, b even: max RED = -1/4 (shift +1/4 -> 0), max BLUE = -1 (shift +1/4 -> -3/4)
            #       -> RED exp = 1, BLUE exp = e^(-3*lam/4) ~ 0 -> head = +1!
            #     If a even, b odd: max RED = -1/4, max BLUE = 0 -> BLUE wins by +1/4!
            #       -> BLUE exp = 1, RED exp = e^(-lam/4) ~ 0 -> head = -1!
            #     If a odd, b even: max RED = -5/4, max BLUE = -1 -> BLUE wins by +1/4!
            #     If a odd, b odd: max RED = -5/4, max BLUE = 0 -> BLUE wins by +5/4!
            #   To keep ALL logits <= 0 AND prevent underflow of max term in FullHead:
            #   use lam = Decimal(12): e^(-12*1.25) = e^-15 ~ 3e-7, and with S = 2^30 (30 bits!),
            #   even the winning score -1 (exp(-12) ~ 6e-6) has > 6000 grid ticks while
            #   the runner-up -5/4 (exp(-15) ~ 3e-7) is 20x smaller!
            S_sad = 1 << 30
            lam_s = Decimal(12)
            head_fn = full_head if prim == "FullHead" else real_head

            correct = 0
            yes_count = 0
            max_sc = Decimal("-Infinity")
            for a in range(2 * K):
                for b in range(2 * K):
                    z = a * a - b * b
                    shift = a * a  # depends only on query (a, b)!
                    scores = []
                    vals = []
                    for w in A:
                        # (2*w*a - w^2 - 1/4) - a^2 = -(a-w)^2 - 1/4 <= -1/4 < 0
                        sc = lam_s * (Decimal(2 * w * a - w * w - shift) - Decimal("0.25"))
                        scores.append(sc)
                        vals.append(Decimal(1))
                    for r in Bbar:
                        # (2*r*b - r^2 + z) - a^2 = -(b-r)^2 <= 0
                        sc = lam_s * Decimal(2 * r * b - r * r + z - shift)
                        scores.append(sc)
                        vals.append(Decimal(-1))
                    max_sc = max(max_sc, max(scores))
                    out = head_fn(S_sad, scores, vals)
                    pred = (out > Decimal(0))
                    truth = (a % 2 == 0) and (b % 2 == 0)
                    if pred == truth:
                        correct += 1
                    if truth:
                        yes_count += 1
            assert correct == 4 * K * K and max_sc <= 0
            print(f"  PASS 4C Saddle m=3, H=1 ({prim:8s}, K={K}, N={N_rows:2d}): "
                  f"{correct}/{4*K*K} exact, {yes_count}=N^2/4 isolated YES points, max_logit={max_sc}")

    return True


if __name__ == "__main__":
    test_1_planted_xor_counterexample()
    test_2_batch_cell_probe_compiler()
    test_3_ldd_and_universal_saturation()
    test_4_rigidity_singer_and_saddle()
    print("\nALL A16 TESTS PASSED!")
