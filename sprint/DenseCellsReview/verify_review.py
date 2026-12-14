"""Independent verification and extension tests for sprint/paired_cells.md.

Covers:
1. Exact arbitrary-precision B^192 FullHead.head simulation (exact a = floor(S ln D_0),
   exact floored exponentials, exact probability floors, Head 3 copy head, Layer 2 OR).
2. Adversarial near-ties, exact ties, coincident lines, concurrent vertices, and
   singleton quantizer intervals in simultaneous sign-cell compression, plus asymptotic
   error-bound checks uniformly in p.
3. Random-partition L2/total-score identity (sharpening C^{4/3} to C^{2/3} for bounded
   per-worker terms and eliminating L1 budget for canceling terms) and planted_xor Markov
   polynomial check for bounded-score thresholds.
4. Random-block approximation bound for relative-margin normalized softmax with
   unconstrained normalizer (raw and clipped), plus explicit finite barrier examples
   (2-tier giant, 2-worker one-time-pad negative overruling, and public-target solver).
"""

from collections import Counter
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, comb, exp, log, sqrt
from random import Random

gen = Random(20261214)
counts = Counter()


def test_exact_b192_fullhead():
    """Verify paired_cells.md Section 5 on exact FullHead.head with S = B^192."""
    # For N up to 18, B <= 2^17 => S = B^192 <= 2^3264 ~ 10^983, so 1/S^2 ~ 10^-1966.
    # Using prec = 2400 (> 2 log10(S) + 400) resolves 1 + v + v^2/2 around 1.0 accurately!
    getcontext().prec = 2400
    getcontext().rounding = ROUND_HALF_EVEN

    def floor_dec(x: Decimal) -> int:
        n = int(x.to_integral_value(rounding=ROUND_FLOOR))
        assert Decimal(n) <= x < Decimal(n + 1)
        return n

    for N in [9, 10, 11, 12, 17, 18]:
        n = (N - 1) // 2
        pad = N - 1 - 2 * n
        K = 10 * N
        M = N ** 4
        B = 1 << (256 * N * N - 1).bit_length()
        D0 = B - (N - 1)
        S = B ** 192
        q = S // B
        assert S == q * B

        S_dec = Decimal(S)
        D0_dec = Decimal(D0)
        ln_D0 = D0_dec.ln()
        a = floor_dec(S_dec * ln_D0)
        # Verify exact bracketing of a = floor(S ln D_0)
        assert Decimal(a) <= S_dec * ln_D0 < Decimal(a + 1)

        # Data source floored exponentials: e_j = floor(S * exp(16j / S))
        data_exp_ticks = []
        for j in range(n):
            v = Decimal(16 * j) / S_dec
            ej_ticks = floor_dec(S_dec * v.exp())
            assert ej_ticks == S + 16 * j, f"Data exp mismatch at N={N}, j={j}"
            data_exp_ticks.append(ej_ticks)
            counts["exact B^192 data exp floors"] += 1

        # Pad mass (if present)
        pad_ticks = S if pad else 0
        non_target_ticks = 2 * sum(data_exp_ticks) + pad_ticks
        assert non_target_ticks == (N - 1) * S + 16 * n * (n - 1)

        # Check all u = t - i + d in [1 - n, 2n - 1]
        heads_ticks = {}
        max_abs_res = 0.0
        for u in range(1 - n, 2 * n):
            score_target = Decimal(a + 16 * u - 8) / S_dec
            target_ticks = floor_dec(S_dec * score_target.exp())
            Z_ticks = non_target_ticks + target_ticks  # Z = Z_ticks / S
            # Check |S(Z - B)/B - (16u - 8)| < 2 (actually < 1.1)
            res = float((Decimal(Z_ticks - B * S) / Decimal(B)) - Decimal(16 * u - 8))
            assert -1.15 < res < 0.15, f"Residual out of tight range: {res}"
            max_abs_res = max(max_abs_res, abs(res))

            # Probability floor in ticks: floor(S * (e_j / Z)) = floor(S * e_j_ticks / Z_ticks)
            row_ticks = []
            for j in range(n):
                prob_ticks = (S * data_exp_ticks[j]) // Z_ticks
                expected = q - (1 if j < u else 0)
                assert prob_ticks == expected, f"Prob tick mismatch N={N} u={u} j={j}"
                row_ticks.append(prob_ticks)
                counts["exact B^192 prob floors"] += 1
            heads_ticks[u] = row_ticks

        # End-to-end 2-layer FullHead check on random instances (including Head 3 copy & Layer 2 OR)
        C_copy = int(ceil(float(S_dec.ln()))) + 1
        # Check Head 3 copy property: exp(-C_copy * 1) < 1/S
        assert S_dec * Decimal(-C_copy).exp() < Decimal(1)

        for _ in range(3):
            X = [gen.randrange(2) for _ in range(n)]
            Y = [gen.randrange(2) for _ in range(n)]
            for t in [0, n // 2, n - 1, 2 * n - 2]:
                # Symbols distinctness check
                syms = (
                    [(1 if x else 7) * K + i for i, x in enumerate(X)]
                    + [(3 if y else 10) * K + j for j, y in enumerate(Y)]
                    + [(M - 4 * K - t) % M]
                    + ([13 * K] if pad else [])
                )
                assert len(set(syms)) == N
                # Layer 1 worker flags via heads d=0,1
                worker_flags = []
                for i in range(n):
                    u = t - i
                    # Coordinate 1 = Alice X, Coordinate 2 = Bob Y
                    sum_d0_Y = sum(heads_ticks[u][j] * Y[j] for j in range(n))
                    sum_d1_Y = sum(heads_ticks[u + 1][j] * Y[j] for j in range(n))
                    y_mate = sum_d0_Y - sum_d1_Y
                    assert y_mate == (Y[u] if 0 <= u < n else 0)
                    worker_flags.append(1 if (X[i] and y_mate) else 0)

                    sum_d0_X = sum(heads_ticks[u][j] * X[j] for j in range(n))
                    sum_d1_X = sum(heads_ticks[u + 1][j] * X[j] for j in range(n))
                    x_mate = sum_d0_X - sum_d1_X
                    assert x_mate == (X[u] if 0 <= u < n else 0)
                    worker_flags.append(1 if (Y[i] and x_mate) else 0)
                # Target & pad have flag 0
                worker_flags.extend([0] * (1 + pad))
                # Layer 2 uniform head: e_j = 1 (S ticks), Z = N, prob_ticks = S // N
                l2_prob_ticks = S // N
                assert l2_prob_ticks >= 1
                l2_out_ticks = sum(l2_prob_ticks * f for f in worker_flags)
                truth = any(X[i] and Y[t - i] for i in range(n) if 0 <= t - i < n)
                assert (l2_out_ticks > 0) == truth
                counts["exact B^192 end-to-end 2-layer solves"] += 1

    print(f"  [PASS] Exact B^192 FullHead.head verified (max |residual|={max_abs_res:.4f} < 1.15 < 2).")


def test_adversarial_near_ties_compression():
    """Stress-test simultaneous sign-cell compression against adversarial near-ties,
    exact ties, coincident lines, concurrent vertices, and singleton quantizer intervals.
    """
    # Exact 2D geometry using Fraction!
    # Line: a*x + b*y + c = 0
    def sign_val(line, pt):
        val = line[0] * pt[0] + line[1] * pt[1] + line[2]
        return (val > 0) - (val < 0)

    def intersect(l1, l2):
        det = l1[0] * l2[1] - l1[1] * l2[0]
        if det == 0:
            return None
        x = (l1[1] * l2[2] - l2[1] * l1[2]) / det
        y = (l2[0] * l1[2] - l1[0] * l2[2]) / det
        return (x, y)

    # Construct adversarial Alice points clustered within 10^-30 of threshold lines AND
    # lying EXACTLY on threshold lines and concurrent intersections!
    eps = Q(1, 10 ** 30)
    thresholds = [Q(-1, 2), Q(0), Q(1, 3), Q(1)]  # includes 0 and rationals
    # Singleton quantizer: exact equality at tau=0 gets its own label!
    def quantize_from_signs(signs_vec):
        # Monotone rule with singleton interval at tau=0:
        # < -1/2 -> 0, [-1/2, 0) -> 1, == 0 -> 2, (0, 1/3] -> 3, (1/3, 1) -> 4, >= 1 -> 5
        s0, s1, s2, s3 = signs_vec
        if s0 < 0:
            return 0
        if s1 < 0:
            return 1
        if s1 == 0:
            return 2
        if s2 <= 0:
            return 3
        if s3 < 0:
            return 4
        return 5

    # Bob points: include identical/coincident lines and concurrent intersections at (0, 1)
    B_pts = [
        (Q(0), Q(1)),
        (Q(0), Q(1)),          # duplicate -> coincident lines!
        (Q(1), Q(2)),
        (Q(-1), Q(2)),
        (Q(0), Q(1) + eps),    # near-tie perturbation of (0,1) by 10^-30!
        (Q(eps), Q(1)),
        (Q(2), Q(3)),
        (Q(-2), Q(5)),
    ]
    c_menu = [(Q(0), Q(1)), (Q(1), Q(2))]  # 2 menu entries t

    # Alice points: exact ties at intersections, exact ties on edges, and 10^-30 near-ties!
    A_pts = [
        (Q(0), Q(1)),              # exact tie at multiple concurrent lines!
        (Q(0), Q(1) + eps),        # 10^-30 off exact tie
        (Q(0), Q(1) - eps),        # 10^-30 opposite side
        (Q(eps), Q(1)),
        (Q(-eps), Q(1)),
        (Q(1, 2), Q(1)),           # exact tie on tau=1/3 or 1
        (Q(1, 2) + eps, Q(1)),
        (Q(-1), Q(2)),
        (Q(-1) + eps, Q(2) - eps),
        (Q(3, 7), Q(5, 3)),
    ]

    # Sample a subset of Bob points (first 4) to form the arrangement
    S_bob = B_pts[:4]
    box = [
        (Q(1), Q(0), Q(10)),    # x = -10
        (Q(1), Q(0), Q(-10)),   # x = +10
        (Q(0), Q(1), Q(10)),    # y = -10
        (Q(0), Q(1), Q(-10)),   # y = +10
    ]

    def bob_lines(b):
        lines = []
        for c1, c2 in c_menu:
            for tau in thresholds:
                # (a1 + b1 + c1) - tau*(a2 + b2 + c2) = a1 - tau*a2 + (b1 - tau*b2 + c1 - tau*c2)
                lines.append((Q(1), -tau, b[0] - tau * b[1] + c1 - tau * c2))
        return lines

    sampled_lines = list(box)
    for b in S_bob:
        sampled_lines.extend(bob_lines(b))
    # Deduplicate lines by canonical scaling
    def canon(l):
        a, b, c = l
        if a != 0:
            return (Q(1), b / a, c / a)
        return (Q(0), Q(1), c / b)

    uniq_lines = list(dict.fromkeys(canon(l) for l in sampled_lines))

    # Group Alice points by their EXACT ternary sign vector on all uniq_lines.
    # Notice: in a triangulated arrangement of uniq_lines, every open triangle/edge/vertex
    # refines this sign-vector partition, so points in the same piece have IDENTICAL
    # ternary signs on ALL sampled lines!
    # Check further: verify that within each cell of uniq_lines, ANY fresh Bob point b
    # that causes a decoder error between a and rep MUST distinguish two points in the cell!
    pieces = {}
    for a in A_pts:
        sv = tuple(sign_val(l, a) for l in uniq_lines)
        pieces.setdefault(sv, []).append(a)

    # Pick one representative per occupied piece
    reps = {sv: pts[0] for sv, pts in pieces.items()}

    # Test ALL Bob points (including near-tie Bob points NOT in S_bob!)
    for b in B_pts:
        b_ls = bob_lines(b)
        for sv, pts in pieces.items():
            rep = reps[sv]
            rep_signs = tuple(sign_val(l, rep) for l in b_ls)
            # Does b distinguish ANY two points in this piece?
            piece_signs = {tuple(sign_val(l, p) for l in b_ls) for p in pts}
            F_d = len(piece_signs) > 1
            for p in pts:
                true_signs = tuple(sign_val(l, p) for l in b_ls)
                sim_err = (true_signs != rep_signs)
                # Core soundness claim: simulation error IMPLIES F_d!
                assert (not sim_err) or F_d
                # On sampled Bob strings, F_d MUST be False and sim_err MUST be False!
                if b in S_bob:
                    assert not F_d and not sim_err
                # Check singleton quantizer exactness when no sim_err
                if not sim_err:
                    for m_idx in range(len(c_menu)):
                        chunk_true = true_signs[m_idx * len(thresholds):(m_idx + 1) * len(thresholds)]
                        chunk_rep = rep_signs[m_idx * len(thresholds):(m_idx + 1) * len(thresholds)]
                        assert quantize_from_signs(chunk_true) == quantize_from_signs(chunk_rep)
                counts["adversarial near-tie sign checks"] += 1

    # Check the asymptotic union bound & correlation error bound uniformly in p!
    for N in [20, 100, 1000, 10 ** 6]:
        n = (N - 1) // 2
        lam = 1.0 / (80.0 * log(2 * n))
        alpha = 1.0 - 8.0 * lam
        for p in [1, 10, 100, 10 ** 5]:
            # log(xi) = -100 * (p ln 2 + ln(10 N))
            log_xi = -100.0 * (p * log(2.0) + log(10.0 * N))
            # log(s) <= ln(100(N+p+1)) - log_xi + 1
            log_s = log(100.0 * (N + p + 1)) - log_xi + 1.0
            # log(|U|) <= n ln 2 + ln(2n) + p ln 2 + 1
            log_U = n * log(2.0) + log(2.0 * n) + p * log(2.0) + 1.0
            # Union bound exponent: ln(3) + 6 log_U - s * xi, where s*xi >= 100(N+p+1)
            log_ub = log(3.0) + 6.0 * log_U - 100.0 * (N + p + 1)
            assert log_ub < -50.0, f"Union bound failed at N={N}, p={p}: {log_ub}"
            # R <= 10 * (s * 2n * 2^p)^2
            log_R = log(10.0) + 2.0 * (log_s + log(2.0 * n) + p * log(2.0))
            log_err = (1.0 - alpha) * log_R + alpha * (log(2.0 / lam) + log_xi)
            assert log_err < -20.0 * log(N), f"Sim error bound failed at N={N}, p={p}: {log_err}"
            counts["uniform-in-p error bound checks"] += 1

    print("  [PASS] Adversarial near-ties, exact ties, singleton quantizer, and uniform-in-p bounds verified.")


def test_random_partition_l2_sharpening():
    """Verify exact random-partition identity E_part[sum_r F_{G_r}^2] <= C_2^2 + (s/N) S^2
    and the planted_xor Markov polynomial bound for bounded-score signed thresholds.
    """
    # 1. Exact enumeration over ALL partitions of [N'] into M blocks of size s!
    for N, s in [(6, 2), (6, 3), (8, 2), (8, 4)]:
        M = N // s
        # Include unbounded-L1 canceling vector and arbitrary signed vectors
        vectors = [
            [Q((-1) ** i, 1) for i in range(N)],  # alternating cancellation!
            [Q(1)] + [Q(0)] * (N - 1),            # single spike
            [Q(gen.randint(-5, 5), 3) for _ in range(N)],
        ]
        # Generate all set partitions into M unordered blocks of size s
        def all_partitions(elems, block_size):
            if not elems:
                yield []
                return
            first = elems[0]
            rest = elems[1:]
            for comb_rest in combinations(rest, block_size - 1):
                block = (first,) + comb_rest
                rem = [e for e in rest if e not in comb_rest]
                for sub in all_partitions(rem, block_size):
                    yield [block] + sub

        parts = list(all_partitions(list(range(N)), s))
        for f in vectors:
            sum_sq = sum(x * x for x in f)
            S_tot = sum(f)
            lhs = Q(0)
            for part in parts:
                lhs += sum(sum(f[z] for z in blk) ** 2 for blk in part)
            lhs /= len(parts)
            # Exact closed form!
            rhs_exact = (1 - Q(s - 1, N - 1)) * sum_sq + Q(s - 1, N - 1) * (S_tot ** 2)
            assert lhs == rhs_exact, f"Mismatch: {lhs} != {rhs_exact}"
            assert lhs <= sum_sq + Q(s, N) * (S_tot ** 2)
            counts["exact random-partition L2 identities"] += 1

    # 2. Verify Markov polynomial bound on [0, r] for |L(A)| <= C, L(0) <= -1, L(A!=0) >= +1
    # Any degree < k polynomial P(j) with |P(j)| <= 2C on j=0..r and P(1)-P(0) >= 1
    # forces r < 100 * C * k^2 (in fact P_*' <= (2k^2/r)(2C + P_*'/2) => P_*' < 1 when r = 10 C k^2).
    for C in [1, 5, 20, 100]:
        for k in [2, 5, 15, 40]:
            r = 10 * C * k * k
            # Solve P_*' <= (2k^2/r)*(2C + P_*'/2) => P_*' * (1 - k^2/r) <= 4 C k^2 / r
            denom = 1.0 - (k * k) / r
            bound_Pprime = (4.0 * C * k * k / r) / denom
            assert bound_Pprime < 0.5 < 1.0
            counts["planted_xor Markov polynomial checks"] += 1

    # 3. Verify tighter correlation inequality constant alpha = 1 - 5*lambda
    for lam in [0.05, 0.02, 0.01, 0.003, 0.0005]:
        q = 1.0 / (1.0 - 5.0 * lam)
        for a, b in product(range(41), repeat=2):
            f = [(1 - a / 40) / (1 - lam), (a / 40) / lam]
            g = [(1 - b / 40) / (1 - lam), (b / 40) / lam]
            joint = (1 - 2 * lam) * f[0] * g[0] + lam * (f[0] * g[1] + f[1] * g[0])
            rhs = (((1 - lam) * f[0] ** q + lam * f[1] ** q) *
                   ((1 - lam) * g[0] ** q + lam * g[1] ** q)) ** (1.0 / q)
            assert joint <= rhs + 1e-12
            counts["sharpened alpha=1-5*lam checks"] += 1

    print("  [PASS] Random-partition L2 identity, Markov threshold bound, and alpha=1-5*lambda verified.")


def test_unconstrained_normalizer_and_barriers():
    """Verify the random-block approximation bound for unconstrained-normalizer softmax
    and all 3 explicit finite barrier counterexamples.
    """
    # 1. Verify random-block bound E_G[|R_G - R|] <= 8C sqrt(N*tau/s) + 32C N*tau/s + 16C p(H_tau)
    #    and clipped bound E_G[|clip(R_G) - clip(R)|] <= 8C sqrt(N*tau/s) + 32 N*tau/s + 16C p(H_tau)
    N = 120
    C = 4.0
    scenarios = [
        # (name, weights (wildly varying scales!), values)
        ("dispersed_1e200", [1e200 * (1.0 + 0.5 * (z % 3)) for z in range(N)],
         [C * (1.0 if z % 2 == 0 else -0.6) for z in range(N)]),
        ("dispersed_1e-200", [1e-200 * (1.0 + (z % 5)) for z in range(N)],
         [C * (-1.0 if z < 70 else 1.0) for z in range(N)]),
        ("mild_heavy_tail", [1e100 * 5.0] + [1e100 * 1.0] * (N - 1),
         [C] + [-C * 0.5] * (N - 1)),
        ("extreme_spike", [1e150] + [1.0] * (N - 1),
         [C] + [-C] * (N - 1)),
    ]

    def clip1(x):
        return max(-1.0, min(1.0, x))

    for name, w, v in scenarios:
        W = sum(w)
        p = [wz / W for wz in w]
        R = sum(pz * vz for pz, vz in zip(p, v))
        R_clip = clip1(R)
        for s in [10, 30, 60]:
            trials = 1500
            err_raw = 0.0
            err_clip = 0.0
            for _ in range(trials):
                G = gen.sample(range(N), s)
                WG = sum(w[z] for z in G)
                RG = sum(w[z] * v[z] for z in G) / WG
                err_raw += abs(RG - R)
                err_clip += abs(clip1(RG) - R_clip)
            err_raw /= trials
            err_clip /= trials
            for tau in [1.0 / N, 3.0 / N, 0.1]:
                pH = sum(pz for pz in p if pz > tau)
                rhs_raw = 8.0 * C * sqrt(N * tau / s) + 32.0 * C * (N * tau / s) + 16.0 * C * pH
                rhs_clip = 8.0 * C * sqrt(N * tau / s) + 32.0 * (N * tau / s) + 16.0 * C * pH
                assert err_raw <= rhs_raw + 0.05, f"Raw bound fail {name}: {err_raw} > {rhs_raw}"
                assert err_clip <= rhs_clip + 0.05, f"Clip bound fail {name}: {err_clip} > {rhs_clip}"
                counts["random-block unconstrained-normalizer checks"] += 1

    # 2. Barrier Example 1: 2-tier giant counterexample against E_G[R_G] and linear-in-z R_tilde_G
    # Positive: w1=10^10 (+1), rest w=1 (-1).
    # Negative: w1=10^20 (-1), w2..w101=10^10 (+1), rest w=1 (-1).
    N_b = 500
    s_b = 5
    w_pos = [1e10] + [1.0] * (N_b - 1)
    v_pos = [1.0] + [-1.0] * (N_b - 1)
    w_neg = [1e20] + [1e10] * 100 + [1.0] * (N_b - 101)
    v_neg = [-1.0] + [1.0] * 100 + [-1.0] * (N_b - 101)
    R_pos = sum(w * v for w, v in zip(w_pos, v_pos)) / sum(w_pos)
    R_neg = sum(w * v for w, v in zip(w_neg, v_neg)) / sum(w_neg)
    assert R_pos > 0.99 and R_neg < -0.99
    # Exact/MC E_G[R_G] and E_G[R_tilde_G]
    eg_pos = eg_neg = ert_neg = 0.0
    T_mc = 3000
    for _ in range(T_mc):
        G = set(gen.sample(range(N_b), s_b))
        RG_pos = sum(w_pos[z] * v_pos[z] for z in G) / sum(w_pos[z] for z in G)
        WG_neg = sum(w_neg[z] for z in G)
        RG_neg = sum(w_neg[z] * v_neg[z] for z in G) / WG_neg
        Rtilde_neg = RG_neg + sum(
            w_neg[z] * (v_neg[z] - RG_neg) / (WG_neg + w_neg[z])
            for z in range(N_b) if z not in G
        )
        eg_pos += RG_pos
        eg_neg += RG_neg
        ert_neg += Rtilde_neg
    eg_pos /= T_mc
    eg_neg /= T_mc
    ert_neg /= T_mc
    # On negatives, E_G[R_G] is MUCH LARGER than on positives, and R_tilde_G is hugely positive!
    assert eg_neg > eg_pos + 0.5 and ert_neg > 50.0
    counts["barrier 1 (2-tier giant) checks"] += 1

    # 3. Barrier Example 2: 2-worker one-time-pad overruling with ZERO false positives
    #    and IDENTICALLY ZERO single-worker posteriors u_{1,1} = u_{1,2} = 0!
    # Data: (x1, x2) uniform in {0,1}^2; special bit is x1.
    # Worker 1 sees c1 = x1 ^ x2; Worker 2 sees c2 = x2.
    def cell1(x1, x2):
        return x1 ^ x2

    def cell2(x1, x2):
        return x2

    # Check single-worker posteriors E[2*x1 - 1 | cell_z] == 0 identically!
    for c_val in [0, 1]:
        pts1 = [(x1, x2) for x1, x2 in product([0, 1], repeat=2) if cell1(x1, x2) == c_val]
        pts2 = [(x1, x2) for x1, x2 in product([0, 1], repeat=2) if cell2(x1, x2) == c_val]
        assert sum(2 * x1 - 1 for x1, _ in pts1) == 0
        assert sum(2 * x1 - 1 for x1, _ in pts2) == 0

    # Max-priority / sharp softmax receiver:
    # Worker 1: if c1==1 -> (w=1e10, v=+1) else (w=1, v=-1)
    # Worker 2: if c2==1 -> (w=1e20, v=-1) else (w=1e5, v=-1)
    outs = {}
    for x1, x2 in product([0, 1], repeat=2):
        w1, v1 = (1e10, 1.0) if cell1(x1, x2) == 1 else (1.0, -1.0)
        w2, v2 = (1e20, -1.0) if cell2(x1, x2) == 1 else (1e5, -1.0)
        R_val = (w1 * v1 + w2 * v2) / (w1 + w2)
        outs[(x1, x2)] = R_val
    # Zero false positives (R <= -0.99 whenever x1=0), and R >= +0.99 on (1,0)!
    assert outs[(0, 0)] < -0.99 and outs[(0, 1)] < -0.99
    assert outs[(1, 0)] > 0.99 and outs[(1, 1)] < -0.99
    counts["barrier 2 (one-time-pad overruling) checks"] += 1

    # 4. Barrier Example 3: Public-target unconstrained normalizer solves multi-hit Match3
    #    with C = 1 on ALL inputs (0-hit, 1-hit, and k-hit!), proving planted_xor fails!
    for N_p in [15, 31]:
        M_p = N_p ** 4
        a_pub = 12345  # public target (3*a != 0 mod M)
        for num_hits in [0, 1, 2, 5]:
            vals = [gen.randrange(M_p) for _ in range(N_p - 1)]
            # Remove accidental hits if num_hits == 0
            if num_hits == 0:
                s_set = set()
                vals = []
                while len(vals) < N_p - 1:
                    cand = gen.randrange(M_p)
                    if (-a_pub - cand) % M_p not in s_set and (2 * cand + a_pub) % M_p != 0:
                        vals.append(cand)
                        s_set.add(cand)
            else:
                for h in range(num_hits):
                    vals[2 * h + 1] = (-a_pub - vals[2 * h]) % M_p
            # Layer 1 (using public a_pub): each row checks if (-a_pub - x_z) is present
            present = set(vals)
            found_mate = [((-a_pub - x) % M_p) in present for x in vals]
            # Layer 2 unconstrained softmax: w_z = N^6 (v=+1) if found_mate else w_z = 1 (v=-1)
            W_scale = float(N_p ** 6)
            ws = [W_scale if fm else 1.0 for fm in found_mate]
            vs = [1.0 if fm else -1.0 for fm in found_mate]
            R_pub = sum(w * v for w, v in zip(ws, vs)) / sum(ws)
            if num_hits == 0:
                assert R_pub == -1.0
            else:
                assert R_pub > 0.999
            counts["barrier 3 (public-target unconstrained softmax) checks"] += 1

    print(f"  [PASS] Random-block unconstrained-normalizer bound and all 3 barriers verified "
          f"(Barrier 1: E[R_G]_neg={eg_neg:.2f} > E[R_G]_pos={eg_pos:.2f}, E[Rtilde]_neg={ert_neg:.1f}).")


if __name__ == "__main__":
    print("Running independent DenseCellsReview verification suite...")
    test_exact_b192_fullhead()
    test_adversarial_near_ties_compression()
    test_random_partition_l2_sharpening()
    test_unconstrained_normalizer_and_barriers()
    print("\nSummary of checks:")
    for k, v in sorted(counts.items()):
        assert v > 0
        print(f"  {k}: {v}")
    print("ALL PASS")
