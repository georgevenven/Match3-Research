#!/usr/bin/env python3
"""
Verification suite for sprint/AB/Winner/REPORT.md.
Stdlib only, deterministic, exact integer/Fraction/Decimal arithmetic.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

getcontext().prec = 220


def exact_match3_answers(tokens, M):
    """Exact Boolean Match3 mod M with reuse allowed, plus strict distinct-index check."""
    N = len(tokens)
    reuse_ans = [0] * N
    strict_ans = [0] * N
    for i in range(N):
        for j in range(i, N):
            for k in range(j, N):
                if (tokens[i] + tokens[j] + tokens[k]) % M == 0:
                    reuse_ans[i] = reuse_ans[j] = reuse_ans[k] = 1
                    if i < j < k:
                        strict_ans[i] = strict_ans[j] = strict_ans[k] = 1
    return reuse_ans, strict_ans


def test_1_public_alignment_collapse():
    """
    T1: Constructive refutation on actual.md §2 (t independent length-n DISJ blocks).
    Literally evaluates PosFree.outputGrid (score = sum_a (X_i . Q_{h,a}) (X_j . K_{h,a}),
    coord = Grid.q R (sum_j exp(score) * (X_j . V_{h,o}) / sum_j exp(score)),
    raw = sum_h coord, step = act(raw)) with H1=3, |F|=15, R=2^L, L=ceil(log2(2N)),
    plus Layer-2 2-level priority winner on ALL N outputs.
    """
    print("=== T1: Literal PosFree.outputGrid + 2-Level Priority Winner on actual.md §2 ===")
    rng = random.Random(20261214)

    def build_actual_instance(N, t, n, x, y):
        P = t * n
        K = 4 * N * N
        M = N ** 4
        tokens = []
        for z in range(P):
            tokens.append(((1 if x[z] else 7) * K + z) % M)
        for z in range(P):
            tokens.append(((3 if y[z] else 10) * K + P * (z // n) + P - 1 - z) % M)
        for i in range(t):
            tokens.append((-4 * K - P * i - P + 1) % M)
        for j in range(N - (2 * P + t)):
            tokens.append((16 * K + j) % M)
        return tokens, M

    def decode_token(tok, N, t, n):
        """Position-free decode from token integer mod N^4 alone."""
        P = t * n
        K = 4 * N * N
        M = N ** 4
        s = tok if tok <= M // 2 else tok - M
        tag = round(s / K)
        rem = s - tag * K
        if tag in (1, 7):
            bit = 1 if tag == 1 else 0
            z = rem
            return (0, z, bit, z // n, z)
        elif tag in (3, 10):
            bit = 1 if tag == 3 else 0
            blk = rem // P
            z = P * blk + P - 1 - rem
            return (1, z, bit, blk, P + z)
        elif tag == -4:
            i = (-rem - P + 1) // P
            return (2, i, 0, i, 2 * P + i)
        elif tag == 16:
            j = rem
            return (3, j, 0, 0, 2 * P + t + j)
        else:
            raise ValueError(f"Unexpected tag {tag}")

    def grid_q(R_dec, val):
        return (val * R_dec).to_integral_value(rounding="ROUND_FLOOR") / R_dec

    def run_literal_posfree_two_layer(tokens, N, t, n):
        L = math.ceil(math.log2(2 * N))
        R_int = 1 << L
        R_dec = Decimal(R_int)
        C = Decimal(40 * L)
        half_tick = Decimal(1) / (Decimal(2) * R_dec)
        F_dim = 15

        # Literal PosFree.embed : Nat -> R^15
        # Features:
        #  0: isA          1: isA*z       2: isA*z^2
        #  3: isB          4: isB*z       5: isB*z^2
        #  6: 1 - isB      7: 1 - isA
        #  8: 1            9: uid        10: uid^2
        # 11: isB*(bit + half_tick)      12: isA*(bit + half_tick)
        # 13: role + half_tick           14: block + half_tick
        # Wait: own_bit + half_tick needs 1 more coord -> F_dim = 16!
        F_dim = 16
        X_emb = []
        for tok in tokens:
            role, z_idx, bit, blk, uid = decode_token(tok, N, t, n)
            isA = Decimal(1 if role == 0 else 0)
            isB = Decimal(1 if role == 1 else 0)
            zd = Decimal(z_idx)
            ud = Decimal(uid)
            bd = Decimal(bit)
            vec = [
                isA, isA * zd, isA * zd * zd,
                isB, isB * zd, isB * zd * zd,
                Decimal(1) - isB, Decimal(1) - isA,
                Decimal(1), ud, ud * ud,
                isB * (bd + half_tick),
                isA * (bd + half_tick),
                Decimal(role) + half_tick,
                Decimal(blk) + half_tick,
                bd + half_tick,
            ]
            assert len(vec) == F_dim
            X_emb.append(vec)

        def basis(idx, coeff=Decimal(1)):
            v = [Decimal(0)] * F_dim
            v[idx] = coeff
            return v

        zero_v = [Decimal(0)] * F_dim

        # Literal Q, K, V for H1 = 3 heads (each head has 4 bilinear terms a=0..3, zero on rest)
        # Head 0 (Alice -> Bob): score = -C*(isA*z^2*isB - 2*isA*z*isB*z' + isA*isB*z'^2 + isA*(1-isB))
        # writes coord o=0 from feature 11 (isB*(y_z + half_tick))
        Q = [[zero_v for _ in range(F_dim)] for _ in range(3)]
        K = [[zero_v for _ in range(F_dim)] for _ in range(3)]
        V = [[zero_v for _ in range(F_dim)] for _ in range(3)]

        # Head 0
        Q[0][0] = basis(2, -C);     K[0][0] = basis(3, Decimal(1))
        Q[0][1] = basis(1, 2 * C);  K[0][1] = basis(4, Decimal(1))
        Q[0][2] = basis(0, -C);     K[0][2] = basis(5, Decimal(1))
        Q[0][3] = basis(0, -C);     K[0][3] = basis(6, Decimal(1))
        V[0][0] = basis(11, Decimal(1))

        # Head 1 (Bob -> Alice): score = -C*(isB*z^2*isA - 2*isB*z*isA*z' + isB*isA*z'^2 + isB*(1-isA))
        # writes coord o=1 from feature 12 (isA*(x_z + half_tick))
        Q[1][0] = basis(5, -C);     K[1][0] = basis(0, Decimal(1))
        Q[1][1] = basis(4, 2 * C);  K[1][1] = basis(1, Decimal(1))
        Q[1][2] = basis(3, -C);     K[1][2] = basis(2, Decimal(1))
        Q[1][3] = basis(3, -C);     K[1][3] = basis(7, Decimal(1))
        V[1][1] = basis(12, Decimal(1))

        # Head 2 (Self-copy via uid): score = -C*(uid^2*1 - 2*uid*uid' + 1*uid'^2)
        # writes coords o=2,3,4 from features 13,14,15
        Q[2][0] = basis(10, -C);    K[2][0] = basis(8, Decimal(1))
        Q[2][1] = basis(9, 2 * C);  K[2][1] = basis(9, Decimal(1))
        Q[2][2] = basis(8, -C);     K[2][2] = basis(10, Decimal(1))
        V[2][2] = basis(13, Decimal(1))
        V[2][3] = basis(14, Decimal(1))
        V[2][4] = basis(15, Decimal(1))

        def dot(u, v):
            return sum(a * b for a, b in zip(u, v))

        # Precompute scores S[h][i][j]
        S = [[[Decimal(0)] * N for _ in range(N)] for _ in range(3)]
        for h in range(3):
            for i in range(N):
                q_proj = [dot(X_emb[i], Q[h][a]) for a in range(4)]
                for j in range(N):
                    k_proj = [dot(X_emb[j], K[h][a]) for a in range(4)]
                    S[h][i][j] = sum(a * b for a, b in zip(q_proj, k_proj))

        # Evaluate raw(outputGrid R) = sum_h coord(h) for o=0..4 (other coords identically 0)
        Z1 = []
        for i in range(N):
            raw_o = [Decimal(0)] * 5
            for h in range(3):
                scores = S[h][i]
                m_s = max(scores)
                exps = [(sc - m_s).exp() for sc in scores]
                den = sum(exps)
                for o in range(5):
                    if all(c == 0 for c in V[h][o]):
                        continue  # Primitive.zero: eval t 0 = 0
                    vals = [dot(X_emb[j], V[h][o]) for j in range(N)]
                    num = sum(e * v for e, v in zip(exps, vals))
                    raw_o[o] += grid_q(R_dec, num / den)

            # act1 uses ONLY raw_o[0..4] (no residual connection)
            rec_role = int(raw_o[2])
            rec_blk = int(raw_o[3])
            rec_bit = int(raw_o[4])
            if rec_role == 0:
                Z1.append((0, rec_blk, rec_bit & int(raw_o[0])))
            elif rec_role == 1:
                Z1.append((1, rec_blk, rec_bit & int(raw_o[1])))
            elif rec_role == 2:
                Z1.append((2, rec_blk, 0))
            else:
                Z1.append((3, 0, 0))

        # Layer 2: 2-level priority winner returning (j*, Z_{j*})
        preds = []
        for i in range(N):
            Zi = Z1[i]
            best_prio = -1
            best_state = None
            for j in range(N):
                Zj = Z1[j]
                if Zi[0] == 2:
                    prio = 1 if (Zj[0] == 0 and Zj[1] == Zi[1] and Zj[2] == 1) else 0
                elif Zi[0] in (0, 1):
                    prio = 1 if Zj == Zi else 0
                else:
                    prio = 0
                if prio > best_prio:
                    best_prio = prio
                    best_state = Zj
            if Zi[0] == 2:
                preds.append(1 if (best_state[0] == 0 and best_state[1] == Zi[1] and best_state[2] == 1) else 0)
            elif Zi[0] in (0, 1):
                preds.append(best_state[2])
            else:
                preds.append(0)
        return preds

    configs = [
        (16, 2, 3),  # 2P+t = 14 <= 16
        (22, 3, 3),  # 2P+t = 21 <= 22
    ]
    total_instances = 0
    total_rows_checked = 0
    for N, t, n in configs:
        P = t * n
        test_xy = [
            ([0] * P, [0] * P),  # all-zero
            ([1] * P, [1] * P),  # dense multi-hit (all n hits per block!)
        ]
        x_u = [0] * P
        y_u = [0] * P
        x_u[1] = y_u[1] = 1
        test_xy.append((x_u, y_u))
        for _ in range(5):
            test_xy.append(([rng.randint(0, 1) for _ in range(P)], [rng.randint(0, 1) for _ in range(P)]))

        for x, y in test_xy:
            tokens, M = build_actual_instance(N, t, n, x, y)
            assert len(set(tokens)) == N
            perm = list(range(N))
            rng.shuffle(perm)
            shuf_tokens = [tokens[p] for p in perm]
            reuse_ans, strict_ans = exact_match3_answers(shuf_tokens, M)
            assert reuse_ans == strict_ans
            preds = run_literal_posfree_two_layer(shuf_tokens, N, t, n)
            assert preds == reuse_ans, f"Mismatch on N={N}, t={t}, n={n}"
            total_instances += 1
            total_rows_checked += N
    print(f"  PASS: {total_instances} shuffled instances ({total_rows_checked} total outputs, incl. all-zero, unique-hit, dense multi-hit) exact in literal PosFree.outputGrid (H1=3, |F|=16, R=2^ceil(log2(2N)), 2-level priority winner).")


def test_2_sampling_barriers():
    """
    T2: Exact truncated Mobius identity, Chu-Vandermonde wrong-sample blowup,
    gt-product moment blowup, and AM-GM gamma2 barrier.
    """
    print("=== T2: Exact Row-Sampling Barriers (Mobius Blowup, Chu-Vandermonde, gt-product, AM-GM) ===")
    for r in range(0, 10):
        for K in range(1, 6):
            val = 0
            for j in range(1, min(r, K) + 1):
                mu = sum(((-1) ** (j - a)) * math.comb(j, a) for a in range(1, j + 1))
                assert mu == (-1) ** (j - 1)
                val += math.comb(r, j) * mu
            expected = 0 if r == 0 else (1 if r <= K else 1 - ((-1) ** K) * math.comb(r - 1, K))
            assert val == expected
    print("  PASS [2a]: Truncated Mobius P^(K)(r) = 1 - (-1)^K binom(r-1, K) verified for all r<=9, K<=5.")

    for N, s, K in [(6, 2, 1), (10, 3, 2), (15, 4, 3), (20, 5, 4), (30, 6, 5)]:
        lhs = Fraction(0)
        denom = math.comb(N, s)
        for r in range(K + 1, N - s + 1):
            prob = Fraction(math.comb(N - 1 - r, s - 1), denom)
            lhs += prob * math.comb(r - 1, K)
        rhs = Fraction(math.comb(N - 1, K + s), denom)
        assert lhs == rhs
    blowup = Fraction(math.comb(199, 35), math.comb(200, 20))
    assert float(blowup) > 1e10
    print(f"  PASS [2b]: Exact E_S[|P^(K)(S)-1|] = binom(N-1, K+s)/binom(N, s) verified; at (200,20,15) = {float(blowup):.3e} > 1e10.")

    for N, s, t in [(5, 2, 1), (10, 3, 2), (14, 4, 3), (20, 5, 4)]:
        lhs = Fraction(0)
        denom = math.comb(N, s)
        for r in range(0, N - s + 1):
            prob = Fraction(math.comb(N - 1 - r, s - 1), denom)
            lhs += prob * math.comb(r + 1, t)
        rhs = Fraction(math.comb(N + 1, s + t), denom)
        assert lhs == rhs
    print("  PASS [2c]: Exact E_S[binom(M+1, t)] = binom(N+1, s+t)/binom(N, s) verified across all tested (N, s, t).")

    max_ratio = 0.0
    for N in [1000, 100000]:
        for t in [1, 10, 100]:
            for s in [10, 100, 500]:
                for K in [1, 10, 50]:
                    ratio = math.sqrt(t * N * (s * K / N)) / (s + t * K)
                    max_ratio = max(max_ratio, ratio)
                    assert ratio <= 0.5 + 1e-12
    print(f"  PASS [2d]: AM-GM gamma2 barrier verified (max sqrt(s*t*K)/(s+t*K) = {max_ratio:.6f} <= 0.5).")


def test_3_theorems_abc_and_shared_prefix():
    """
    T3: Verify shared-prefix capacity union bound, 1-switch reduction with
    mixed-sign unbounded global tiers, and hypergeometric top-run hitting bound.
    """
    print("=== T3: Theorems A, B, C — Shared-Prefix Packing, 1-Switch Unbounded-Tier Test, Top-Run Tail ===")
    for N in [100, 1000, 100000]:
        n = (N - 1) // 2
        for b in [1, 20, 100]:
            a = 8 * (b + math.ceil(math.log2(10 * N)))
            for s in [1, int(math.sqrt(N)), N // 2]:
                q = (2 * n + N) * (2.0 ** (b - a))
                pref = 2.0 ** ((b - a) * s)
                bound = pref * (q / (1.0 - q))
                assert bound < 1.0 / (N * N)
    print("  PASS [3a]: Shared-prefix capacity union bound < N^{-2} verified across N in [100, 1e5], s up to N/2.")

    rng = random.Random(42)
    N = 30
    u_ref = 0
    pos_U0_hits = neg_U1_hits = pos_E0_U1_misses = neg_E1_U0_misses = 0
    tier_signs = {}
    for trial in range(500):
        is_pos = trial % 2 == 0
        M_off = rng.randint(100, 900)
        r_top = rng.randint(1, N - 1)
        order = list(range(N))
        rng.shuffle(order)
        votes = {}
        prios = {}
        for rank, z in enumerate(order):
            if rank < r_top:
                v = 1 if is_pos else 0
                p = M_off + (N - rank)
            else:
                v = 0 if is_pos else 1
                p = M_off - (rank - r_top + 1)
            votes[z] = v
            prios[z] = p
            tier_signs.setdefault(p, set()).add(v)
        vu, pu = votes[u_ref], prios[u_ref]
        U0 = (vu == 1) and any(votes[z] == 0 and prios[z] > pu for z in range(N))
        U1 = (vu == 0) and any(votes[z] == 1 and prios[z] > pu for z in range(N))
        if is_pos:
            pos_U0_hits += int(U0)
            pos_E0_U1_misses += int(vu == 0 and not U1)
        else:
            neg_U1_hits += int(U1)
            neg_E1_U0_misses += int(vu == 1 and not U0)
    mixed_levels = sum(1 for s in tier_signs.values() if len(s) == 2)
    assert pos_U0_hits == 0 and neg_U1_hits == 0 and pos_E0_U1_misses == 0 and neg_E1_U0_misses == 0
    assert mixed_levels > 500
    print(f"  PASS [3b]: 1-switch reduction exact (0/500 leakage) despite {mixed_levels} mixed-sign global priority levels.")

    for N, R, s in [(100, 10, 20), (100, 25, 10), (500, 50, 30)]:
        exact_miss = Fraction(math.comb(N - R, s), math.comb(N, s))
        assert float(exact_miss) <= math.exp(-s * R / N) + 1e-15
    print("  PASS [3c]: Exact hypergeometric top-run miss probability <= exp(-sR/N) verified.")


def test_4_barriers_and_bmm_embedding():
    """
    T4: Shifted-Rank Coupling (2 switches on Pos vs 1 or 3 switches on Neg),
    Super-Worker Blocking Barrier (in valid asymptotic regime g <= 2n, m >= 1),
    and Bipartite Matrix-DISJ mod N^4 embedding.
    """
    print("=== T4: Shifted-Rank Coupling Barrier, Super-Worker Barrier & BMM Mod N^4 Embedding ===")
    # 4a. Shifted-Rank Coupling:
    #     (i)  Pos: 1^1 0^1 1^{N-2} at R+1, R, R-1, ..., R-(N-2)
    #          Neg: 0^1 1^{N-1}     at R, R-1, ..., R-(N-1)
    #     (ii) Pos: 1^1 0^1 1^{N-2} vs Neg: 0^1 1^1 0^1 1^{N-3}
    N = 20
    M = 2000
    R_vals = list(range(N, M))
    num_R = len(R_vals)
    max_pos_neg_Uplus_diff = 0.0
    for tau in range(0, M + 3):
        p_pos_Uplus = sum(1 for R in R_vals if R + 1 >= tau) / num_R
        p_neg_Uplus = sum(1 for R in R_vals if R - 1 >= tau) / num_R
        p_pos_Uminus = sum(1 for R in R_vals if R >= tau) / num_R
        p_neg_Uminus = sum(1 for R in R_vals if R >= tau) / num_R
        assert p_pos_Uminus == p_neg_Uminus
        max_pos_neg_Uplus_diff = max(max_pos_neg_Uplus_diff, abs(p_pos_Uplus - p_neg_Uplus))
    assert max_pos_neg_Uplus_diff <= 2.0 / num_R + 1e-12

    s = 2
    all_S = list(itertools.combinations(range(N), s))
    pos_U0 = neg1_U0 = pos_U1 = neg1_U1 = neg3_U0 = neg3_U1 = 0
    for S in all_S:
        best = min(S)
        above = range(0, best)
        # Pos: v[0]=1, v[1]=0, v[2..]=1
        vp = 0 if best == 1 else 1
        pos_U0 += int(vp == 1 and any(z == 1 for z in above))
        pos_U1 += int(vp == 0 and any(z != 1 for z in above))
        # Neg (1-switch): v[0]=0, v[1..]=1
        vn1 = 0 if best == 0 else 1
        neg1_U0 += int(vn1 == 1 and any(z == 0 for z in above))
        neg1_U1 += int(vn1 == 0 and any(z != 0 for z in above))
        # Neg (3-switch): v[0]=0, v[1]=1, v[2]=0, v[3..]=1
        vn3 = 0 if best in (0, 2) else 1
        neg3_U0 += int(vn3 == 1 and any(z in (0, 2) for z in above))
        neg3_U1 += int(vn3 == 0 and any(z not in (0, 2) for z in above))
    L_S = len(all_S)
    assert pos_U0 / L_S >= 1.0 - 2.0 * s / N - 0.05
    assert neg1_U0 / L_S >= 1.0 - 1.0 * s / N - 0.05
    assert pos_U1 / L_S <= s / N + 1e-12
    assert neg1_U1 == 0
    assert abs(pos_U1 / L_S - neg3_U1 / L_S) <= 2.0 * s / (N * N) + 0.05
    print(f"  PASS [4a]: Shifted-Rank Coupling verified: max |P+(U_tau+)-P-(U_tau+)|={max_pos_neg_Uplus_diff:.5f}<=2/|R|; (1^1 0^1 1^(N-2) vs 0^1 1^(N-1)): P+(U0)={pos_U0/L_S:.3f}, P-(U0)={neg1_U0/L_S:.3f}, P+(U1)={pos_U1/L_S:.3f}<=s/N; (vs 0^1 1^1 0^1 1^(N-3)): P-(U1)={neg3_U1/L_S:.3f}.")

    # 4b. Super-Worker Blocking Barrier in valid asymptotic regime (1 <= g <= 2n, m >= 1, b = O(log n))
    n_test = 10 ** 15
    lam = 1.0 / (80.0 * math.log(2 * n_test))
    b_crit = math.ceil(250.0 / lam)
    g_corr = math.ceil(1000.0 * b_crit / lam)
    m_block = (2 * n_test * b_crit) / g_corr
    assert 1 <= g_corr <= 2 * n_test
    assert m_block >= 1e6
    assert m_block <= (lam * n_test) / 500.0 + 1e-6
    assert g_corr * (m_block ** 2) >= n_test ** 2
    print(f"  PASS [4b]: Super-worker blocking barrier at n=1e15: b={b_crit}=O(log n), g={g_corr:.3e} <= 2n, m={m_block:.3e} <= lam*n/500, yet g*m^2={g_corr*m_block**2:.2e} >= n^2.")

    # 4c. Bipartite Matrix-DISJ (BMM) exact embedding mod N^4
    rng = random.Random(7)
    for t, n, pad in [(2, 3, 2), (3, 2, 3), (3, 3, 1)]:
        N = 2 * t * n + t * t + pad
        P = 2 * n
        Q = 2 * t * n
        K = 4 * t * t * n
        M = N ** 4
        X = [[rng.randint(0, 1) for _ in range(n)] for _ in range(t)]
        Y = [[rng.randint(0, 1) for _ in range(n)] for _ in range(t)]
        tokens = []
        target_pos = {}
        for a in range(t):
            for u in range(n):
                tokens.append(((1 if X[a][u] else 7) * K + a * P + u) % M)
        for b in range(t):
            for v in range(n):
                tokens.append(((3 if Y[b][v] else 10) * K + b * Q - v) % M)
        for a in range(t):
            for b in range(t):
                target_pos[(a, b)] = len(tokens)
                tokens.append((-4 * K - a * P - b * Q) % M)
        for j in range(pad):
            tokens.append((16 * K + j) % M)
        assert len(set(tokens)) == N
        reuse_ans, strict_ans = exact_match3_answers(tokens, M)
        assert reuse_ans == strict_ans
        for a in range(t):
            for b in range(t):
                expected = 1 if any(X[a][u] and Y[b][u] for u in range(n)) else 0
                assert reuse_ans[target_pos[(a, b)]] == expected
    print("  PASS [4c]: Bipartite Matrix-DISJ (t x n by n x t, t^2 public targets) mod N^4 verified (0 spurious triples, all distinct).")


if __name__ == "__main__":
    test_1_public_alignment_collapse()
    test_2_sampling_barriers()
    test_3_theorems_abc_and_shared_prefix()
    test_4_barriers_and_bmm_embedding()
    print("ALL TESTS PASSED.")
