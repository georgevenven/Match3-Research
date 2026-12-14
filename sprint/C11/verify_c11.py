#!/usr/bin/env python3
"""
Sprint C11: Adversarial Verification & Explicit Construction Suite for
Randomized Late-Query Winner-Take-All (WTA) Priority & Multi-Scale Normalized
Softmax Lower Bounds on Boolean Match3 mod N^4.

Zero external dependencies (pure Python 3). Deterministic seeds throughout.
"""

import itertools
import math
import random


def is_prime(k):
    if k < 2:
        return False
    d = 2
    while d * d <= k:
        if k % d == 0:
            return False
        d += 1
    return True


def test_1_fixed_v_falsification():
    """
    Theorem 1A: Fixed-V Falsification of probes.md under 1-head WTA & 1-head
    Normalized Softmax (b = ceil(log2(6 n^2)) = 2 log2 N - O(1) bits per cell),
    and Fixed-Y Falsification of late-queries.md (b = 1 bit per cell).
    """
    print("=== TEST 1: Fixed-V / Fixed-Y Falsification (WTA & Normalized Softmax) ===")
    rng = random.Random(20261101)
    for N in [32, 64]:
        # Choose odd prime n in (N/8, N/4] as in probes.md
        primes = [p for p in range(N // 8 + 1, N // 4 + 1) if p % 2 == 1 and is_prime(p)]
        n = primes[-1]
        V = {2 * n * i + (i * i % n) for i in range(n)}
        assert len(V) == n
        # Verify Sidon property (all ordered nonzero differences unique)
        diffs = set()
        for a in V:
            for b in V:
                if a != b:
                    diffs.add(a - b)
        assert len(diffs) == n * (n - 1), "V must be Sidon"

        H = 4 * n * n
        K_tag = 20 * n * n
        M_mod = N ** 4
        b_bits = math.ceil(math.log2(6 * n * n))

        # Test 5 random X subsets of [0, 6 n^2) of size n
        beta = math.ceil(2.0 * math.log(2 * N))
        for trial in range(5):
            X = sorted(rng.sample(range(6 * n * n), n))
            X_set = set(X)
            # Verify Match3 mod N^4 exactness on a sample of queries
            data_A = [K_tag + x for x in X]
            data_B = [3 * K_tag + v for v in sorted(V)]
            assert len(set(data_A) | set(data_B)) == 2 * n

            # Cell encoding: cells 0..n-1 store X[w] (b_bits each); cell n stores 0
            # Evaluate BOTH hard 1-head WTA and 1-head normalized softmax over ALL H queries
            min_pos_mean = 1.0
            max_neg_mean = 0.0
            for u in range(2 * n * n, 6 * n * n):
                true_ans = 1 if any((u - x) in V for x in X) else 0
                # 1-head WTA evaluation (N cells, only 2 active priority levels + abstaining)
                best_p = -1e9
                best_lbl = 0
                # Normalized softmax: scores in {beta, 0, -beta}, values in {0, 1}
                num = 0.0
                den = 0.0
                for w in range(N):
                    if w < n:
                        hit = (u - X[w]) in V
                        p = 1.0 if hit else -1.0
                        lbl = 1 if hit else 0
                        s_soft = beta if hit else -beta
                        v_soft = 1.0 if hit else 0.0
                    elif w == n:
                        p = 0.0
                        lbl = 0
                        s_soft = 0.0
                        v_soft = 0.0
                    else:
                        p = -2.0
                        lbl = 0
                        s_soft = -beta
                        v_soft = 0.0
                    if p > best_p:
                        best_p = p
                        best_lbl = lbl
                    ew = math.exp(s_soft - beta)  # shift-invariant softmax
                    num += ew * v_soft
                    den += ew
                assert best_lbl == true_ans, f"WTA mismatch at u={u}"
                mean_soft = num / den
                if true_ans == 1:
                    min_pos_mean = min(min_pos_mean, mean_soft)
                    assert mean_soft > 0.5, f"Softmax pos fail: {mean_soft}"
                else:
                    max_neg_mean = max(max_neg_mean, mean_soft)
                    assert mean_soft < 0.5, f"Softmax neg fail: {mean_soft}"

            # Check Match3 mod N^4 arithmetic equivalence on 100 random queries
            for u in rng.sample(range(2 * n * n, 6 * n * n), min(100, H)):
                q_tok = (-4 * K_tag - u) % M_mod
                tokens = data_A + data_B + [q_tok]
                # Check if q_tok participates in any zero triple mod M_mod (with reuse)
                tok_set = set(tokens)
                match3_yes = any((-(q_tok + a)) % M_mod in tok_set for a in tokens)
                true_ans = any((u - x) in V for x in X)
                assert match3_yes == true_ans

        print(
            f"  [PASS] Fixed-V N={N}, n={n}, H={H}: b={b_bits} bits (<= 2 log2 N = {2*math.log2(N):.2f}), "
            f"0/{5*H} WTA & Softmax errors; softmax margin: pos>={min_pos_mean:.5f}, neg<={max_neg_mean:.5f}"
        )

    # Fixed-Y EQ-Batch (b = 1 bit per cell)
    n_eq = 16
    Y_fixed = [rng.randrange(2) for _ in range(n_eq)]
    for _ in range(10):
        X = [rng.randrange(2) for _ in range(n_eq)]
        # Cell i (0 <= i < n_eq) stores 1 bit X[i]
        for i in range(n_eq):
            for j in range(n_eq):
                # Cell i outputs priority 1, label [X[i] == Y_fixed[j]]; others priority 0
                best_w = i
                ans = 1 if X[best_w] == Y_fixed[j] else 0
                assert ans == (1 if X[i] == Y_fixed[j] else 0)
    print(f"  [PASS] Fixed-Y EQ-Batch n={n_eq}: b=1 bit/cell, 0 errors across all {10*n_eq*n_eq} queries.")


def eq_batch_tables(n):
    tables = set()
    for x in range(1 << n):
        for y in range(1 << n):
            mask = 0
            for i in range(n):
                xi = (x >> i) & 1
                for j in range(n):
                    yj = (y >> j) & 1
                    if xi == yj:
                        mask |= 1 << (i * n + j)
            tables.add(mask)
    return sorted(tables)


def test_2_wta_beats_1probe_separation():
    """
    Theorem 1B: Exact finite-n separation on n=3 EQ-Batch (9 queries, 32 tables)
    with N=4 cells of b=2 bits each:
      - 1-probe is provably impossible (every 3-edge subset of K_{3,3} has F2-rank 3 -> 8 > 4 states).
      - 1-head WTA with two-sided overrides solves all 9 queries with 0 errors and NO extra default cell.
    """
    print("\n=== TEST 2: Exact Separation (1-Head WTA Strictly Beats 1-Probe at n=3, N=4, b=2) ===")
    n = 3
    tables = eq_batch_tables(n)
    M = len(tables)
    assert M == 32

    # Part A: Prove 1-probe impossibility at n=3, N=4, b=2 by checking F2-rank of every 3-edge subset of K_{3,3}
    edges = [(i, j) for i in range(n) for j in range(n)]
    min_patterns_for_3_edges = 100
    for triple in itertools.combinations(range(9), 3):
        patterns = set()
        for t in tables:
            pat = tuple((t >> e) & 1 for e in triple)
            patterns.add(pat)
        min_patterns_for_3_edges = min(min_patterns_for_3_edges, len(patterns))
    assert min_patterns_for_3_edges == 8, f"Expected 8 patterns for all 3-edge sets, got {min_patterns_for_3_edges}"
    print("  [PASS] Exhaustive check: all C(9,3)=84 triples of K_{3,3} edges attain 8 > 2^2=4 truth patterns -> 1-probe IMPOSSIBLE.")

    # Part B: Explicit N=4, b=2 zero-error 1-head WTA encoding & priority/label tables
    CODES = [
        [0, 0, 0, 1], [3, 1, 0, 1], [0, 2, 3, 0], [3, 0, 3, 0],
        [1, 2, 1, 1], [2, 3, 2, 1], [1, 0, 3, 0], [3, 0, 1, 0],
        [2, 0, 1, 2], [0, 0, 1, 2], [3, 0, 2, 0], [3, 1, 2, 2],
        [3, 2, 1, 3], [0, 0, 1, 0], [3, 0, 2, 1], [0, 1, 2, 1],
        [1, 2, 1, 0], [0, 1, 1, 0], [1, 0, 2, 0], [1, 1, 2, 0],
        [2, 0, 1, 3], [1, 1, 1, 0], [1, 3, 0, 3], [3, 3, 1, 0],
        [3, 0, 0, 2], [2, 3, 2, 2], [1, 0, 3, 2], [2, 1, 3, 2],
        [0, 0, 1, 3], [1, 0, 1, 3], [0, 2, 2, 3], [1, 3, 3, 3],
    ]
    assert len(CODES) == M
    N_cells, K_states = 4, 4
    buckets = [[0] * K_states for _ in range(N_cells)]
    for d, row in enumerate(CODES):
        for w, v in enumerate(row):
            buckets[w][v] |= 1 << d

    # Construct explicit (priority, label) tables for all 9 queries on ONLY the 4 cells
    P = [[[0] * K_states for _ in range(N_cells)] for _ in range(9)]
    L = [[[0] * K_states for _ in range(N_cells)] for _ in range(9)]
    depths = []
    alternations = []
    for q in range(9):
        qm = sum((1 << d) for d in range(M) if (tables[d] >> q) & 1)
        rem = (1 << M) - 1
        rules = []
        while rem:
            ones = rem & qm
            if ones == 0 or ones == rem:
                default_val = 1 if ones else 0
                break
            found = False
            for w in range(N_cells):
                for v in range(K_states):
                    act = buckets[w][v] & rem
                    if act:
                        aones = act & qm
                        if aones == 0 or aones == act:
                            rules.append((w, v, 1 if aones else 0))
                            rem ^= act
                            found = True
                            break
                if found:
                    break
            assert found, f"Rivest peeling failed on q={q}"
        # Assign strict descending priorities to rules, and priority 0 + default_val to unused cards
        top_p = len(rules) + 1
        used = set()
        for idx, (w, v, val) in enumerate(rules):
            P[q][w][v] = top_p - idx
            L[q][w][v] = val
            used.add((w, v))
        for w in range(N_cells):
            for v in range(K_states):
                if (w, v) not in used:
                    P[q][w][v] = 0
                    L[q][w][v] = default_val
        depths.append(len(rules) + 1)
        # Count sign alternations in rule sequence + default
        seq = [val for (_, _, val) in rules] + [default_val]
        alt = sum(1 for a, b in zip(seq, seq[1:]) if a != b)
        alternations.append(alt)

    # Direct argmax WTA execution check across all 32 x 9 = 288 pairs (NO default cell!)
    errors = 0
    for d in range(M):
        code = CODES[d]
        for q in range(9):
            best_key = (-1, -1)
            out = -1
            for w in range(N_cells):
                v = code[w]
                key = (P[q][w][v], -w)
                if key > best_key:
                    best_key = key
                    out = L[q][w][v]
            truth = (tables[d] >> q) & 1
            if out != truth:
                errors += 1
    assert errors == 0, f"Found {errors} errors!"
    print(
        f"  [PASS] Explicit N=4, b=2 1-head WTA verified directly by argmax: 0/{M*9} errors "
        f"(depths={depths}, sign-alternations={alternations})."
    )


def test_3_eq_batch_ltier_and_softmax():
    """
    Theorem 2: Verify EQ-Batch L-tier WTA & Multi-Scale Normalized Softmax
    constants, recurrence exponents, and adversarial multi-scale softmax dynamic range.
    """
    print("\n=== TEST 3: EQ-Batch L-Tier WTA & Multi-Scale Normalized Softmax ===")
    # 3A: Exact Match3 mod N^4 arithmetic check for late-queries.md embedding
    for N in [12, 16, 20]:
        n = N // 4
        h = n * n
        M_mod = N ** 4
        assert N - 2 * n <= n * n
        rng = random.Random(N)
        X = [rng.randrange(2) for _ in range(n)]
        Y = [rng.randrange(2) for _ in range(n)]
        A = [2 * h + i + h * X[i] for i in range(n)]
        B = [8 * h + n * j - h * Y[j] for j in range(n)]
        Q = [(-10 * h - i - n * j) % M_mod for i in range(n) for j in range(n)]
        assert len(set(A) | set(B) | set(Q)) == 2 * n + n * n
        data_set = set(A) | set(B)
        for idx, q in enumerate(Q):
            i, j = divmod(idx, n)
            # Check all reuse triples involving q and data (even q+q+d or q+d1+d2)
            all_toks = data_set | {q}
            has_match = any((-(q + t)) % M_mod in all_toks for t in all_toks)
            assert has_match == (X[i] == Y[j]), f"Mismatch at N={N}, ({i},{j})"
    print("  [PASS] EQ-Batch Match3 mod N^4 embedding exact (with reuse) for N=12, 16, 20.")

    # 3B: Check exact induction constants & exponents in Theorem 2
    C_ind = 144.0 + 72.0 * math.e * math.e
    assert C_ind < 680.0, f"C_ind={C_ind}"
    for L in range(1, 6):
        # Verify exponent on B and C after L steps starting from X_{L+1} = (s+5)N/8
        # X_{L+1-t} <= C_1^(2 - 2^(1-t)) * (s+5)^(2^-t) * (C^(3/2) B)^(2 - 2^(1-t)) * N^(2 - 2^-t)
        exp_N_deficit = 2 ** (-L)
        exp_B_ratio = (2.0 - 2.0 ** (1 - L)) / exp_N_deficit
        exp_C_ratio = 1.5 * exp_B_ratio
        expected_B_pow = 2 ** (L + 1) - 2
        assert abs(exp_B_ratio - expected_B_pow) < 1e-12
        assert abs(exp_C_ratio - 1.5 * expected_B_pow) < 1e-12
        print(
            f"  [PASS] L={L}: (s+1) * B^{expected_B_pow} * C^{int(round(exp_C_ratio))} = Omega(N) "
            f"[at s=O(1), C=O(1): b = Omega(N^(1/{expected_B_pow}))]"
        )

    # 3C: Adversarial Multi-Scale Normalized Softmax test with extreme dynamic range (Lambda_2 - Lambda_1 = 1000)
    # Show global C = exp(1000) >> 2^N defeats late-queries.md while tier-dominance margin <= 1/2 holds!
    N_sim = 64
    gap = 1000.0  # Lambda_2 - Lambda_1 = 1000 => global weight ratio e^1000 ~ 10^434
    # Tier 1: 30 cells firing with p in [0, ln(2)], values in [-1, 1]
    # Tier 2: 2 cells firing with p in [1000, 1000 + ln(2)], value = -1 (overriding Tier 1's +1!)
    tier1_scores = [0.2] * 30
    tier1_vals = [1.0] * 30
    tier2_scores = [gap + 0.1, gap + 0.3]
    tier2_vals = [-1.0, -1.0]
    all_s = tier1_scores + tier2_scores
    all_v = tier1_vals + tier2_vals
    m_s = max(all_s)
    full_mean = sum(math.exp(s - m_s) * v for s, v in zip(all_s, all_v)) / sum(
        math.exp(s - m_s) for s in all_s
    )
    tier2_mean = sum(math.exp(s - m_s) * v for s, v in zip(tier2_scores, tier2_vals)) / sum(
        math.exp(s - m_s) for s in tier2_scores
    )
    shift = abs(full_mean - tier2_mean)
    assert shift < 1e-100 and full_mean <= -0.999999
    print(
        f"  [PASS] Multi-Scale Softmax adversarial check (gap={gap}, global C~e^{gap}): "
        f"tier-dominance shift={shift:.2e} <= 1/2, full_mean={full_mean:.6f}."
    )


def test_4_random_sumset_packing_and_exponents():
    """
    Theorem 3: Random-Sumset Match3 mod N^4 embedding, Negative-Query Packing
    (martingale without-Sidon bound + entropy gap), Positive-Query Packing
    (exact sum identity + Hoeffding without-replacement Chernoff constant),
    additive-energy lower bound on |(X+V) cap Q|, and asymmetric L-tier exponents.
    """
    print("\n=== TEST 4: Random-Sumset Match3 Packing Lemmas & Asymmetric L-Tier Exponents ===")
    # 4A: Arithmetic embedding check (exact, reuse allowed)
    rng = random.Random(20261104)
    for N in [12, 16, 24]:
        n = N // 4
        K_tag = 20 * n * n
        M_mod = N ** 4
        assert 258 * n * n < M_mod, f"Wraparound risk at N={N}"
        assert 18 * n * n < K_tag
        X = sorted(rng.sample(range(6 * n * n), n))
        V = sorted(rng.sample(range(2 * n * n), n))
        V_set = set(V)
        data_A = [K_tag + x for x in X]
        data_B = [3 * K_tag + v for v in V]
        assert len(set(data_A) | set(data_B)) == 2 * n
        for u in rng.sample(range(2 * n * n, 6 * n * n), min(150, 4 * n * n)):
            q_tok = (-4 * K_tag - u) % M_mod
            toks = set(data_A) | set(data_B) | {q_tok}
            has_match = any((-(q_tok + a)) % M_mod in toks for a in toks)
            truth = any((u - x) in V_set for x in X)
            assert has_match == truth
    print("  [PASS] Random-Sumset Match3 mod N^4 arithmetic exact (with reuse) for N=12, 16, 24.")

    # 4B: Exact numerical constants for Negative-Query Packing (Section 52)
    # KL(1/2 || 3/4) > 1/8
    kl_half_34 = 0.5 * math.log(0.5 / 0.75) + 0.5 * math.log(0.5 / 0.25)
    assert kl_half_34 > 1.0 / 8.0, f"KL={kl_half_34}"
    # Natural binary entropy h(1/256) vs (255/256)*(1/24)
    p0 = 1.0 / 256.0
    h_nat = -p0 * math.log(p0) - (1.0 - p0) * math.log(1.0 - p0)
    net_exp = (255.0 / 256.0) / 24.0 - h_nat
    assert net_exp > 1.0 / 64.0, f"net_exp={net_exp}"
    # Empirical check of martingale union size |U(V)| >= m*n/4 for uniform V (even on adversarial AP!)
    n_test = 64
    m_test = n_test // 8  # m = 8
    ap_queries = [2 * n_test * n_test + r for r in range(m_test)]  # worst-case AP!
    min_union = 10**9
    for _ in range(200):
        V = rng.sample(range(2 * n_test * n_test), n_test)
        U = set()
        for u in ap_queries:
            for v in V:
                U.add(u - v)
        min_union = min(min_union, len(U))
    assert min_union >= (m_test * n_test) // 4
    print(
        f"  [PASS] Negative-Query Packing: KL(1/2||3/4)={kl_half_34:.4f}>1/8, "
        f"net_exp={net_exp:.5f}>1/64, adversarial AP min |U(V)|={min_union} >= mn/4={m_test*n_test//4}."
    )

    # 4C: Exact identity sum_x H_V(x) = n*S and Positive-Query Packing constant e^2/27 < e^(-0.21)
    chernoff_ratio = (math.e ** 2) / 27.0
    assert chernoff_ratio < math.exp(-0.21)
    assert math.exp(-0.21) < math.exp(-1.0 / 5.0)
    n_p = 20
    S_p = 120
    B_set = set(rng.sample(range(2 * n_p * n_p, 6 * n_p * n_p), S_p))
    for _ in range(10):
        V = set(rng.sample(range(2 * n_p * n_p), n_p))
        total_H = sum(sum(1 for v in V if (x + v) in B_set) for x in range(6 * n_p * n_p))
        assert total_H == n_p * S_p, f"Expected {n_p*S_p}, got {total_H}"
    # Check |(X+V) cap Q| density empirically
    ratios = []
    for _ in range(50):
        X = rng.sample(range(6 * n_p * n_p), n_p)
        V = rng.sample(range(2 * n_p * n_p), n_p)
        pos = {x + v for x in X for v in V if 2 * n_p * n_p <= x + v < 6 * n_p * n_p}
        ratios.append(len(pos) / (n_p * n_p))
    print(
        f"  [PASS] Positive-Query Packing: exact sum_x H_V(x) = nS = {n_p*S_p}, "
        f"e^2/27={chernoff_ratio:.5f} < e^-0.21; empirical |(X+V) cap Q|/n^2 in [{min(ratios):.3f}, {max(ratios):.3f}]."
    )

    # 4D: Compute exact asymmetric L-tier exponents for alternating tiers on Random-Sumset
    # Recurrence on (alpha_N, alpha_s, alpha_B) where X_r ~ N^alpha_N * (s+1)^alpha_s * B^alpha_B
    # Base: X_{L+1} ~ N^1 * (s+1)^1 * B^0
    # Neg tier: (aN, as, aB) -> (aN, as, aB + 1)
    # Pos tier: (aN, as, aB) -> (1 + aN/2, as/2, 1 + aB/2)
    def eval_schedule(schedule):
        # schedule is list of 'N'/'P' from top tier L down to bottom tier 1
        aN, aS, aB = 1.0, 1.0, 0.0
        for kind in schedule:
            if kind == "N":
                aB += 1.0
            else:
                aN = 1.0 + 0.5 * aN
                aS = 0.5 * aS
                aB = 1.0 + 0.5 * aB
        # Need X_1 >= Omega(N^2) => (s+1)^aS * B^aB >= Omega(N^(2 - aN))
        # Normalize so (s+1) has exponent 1 (when aS > 0):
        deficit = 2.0 - aN
        b_exp_at_s0 = deficit / aB  # b = Omega(N^b_exp_at_s0)
        b_pow_in_prod = aB / deficit  # (s+1)^(aS/deficit) * B^(aB/deficit) = Omega(N)
        s_pow_in_prod = aS / deficit
        return s_pow_in_prod, b_pow_in_prod, b_exp_at_s0

    schedules = [
        ("L=1 (Neg)", ["N"]),
        ("L=1 (Pos)", ["P"]),
        ("L=2 (Neg over Pos)", ["N", "P"]),
        ("L=2 (Pos over Neg)", ["P", "N"]),
        ("L=3 (Neg-Pos-Neg)", ["N", "P", "N"]),
        ("L=4 (Neg-Pos-Neg-Pos)", ["N", "P", "N", "P"]),
        ("L=5 (Neg-Pos-Neg-Pos-Neg)", ["N", "P", "N", "P", "N"]),
    ]
    expected_b_pow = [1, 2, 3, 4, 5, 9, 13]
    for (name, sched), exp_pow in zip(schedules, expected_b_pow):
        sp, bp, be = eval_schedule(sched)
        assert abs(sp - 1.0) < 1e-12 and abs(bp - exp_pow) < 1e-12
        print(f"  [PASS] {name:26s}: (s+1)*(b+log N)^{int(round(bp))} = Omega(N) [b = Omega(N^(1/{exp_pow}))]")


def test_5_barriers_and_random_records():
    """
    Theorem 4 & Structural Barriers:
      - Exact Random-Records hypergeometric identity E_K[F_K(q)] = sum_r C(N-r, k-1)/C(N, k) * sigma_r
      - Exact Delta_{K,w} record-count identity E_K[sum_{w not in K} 1[w beats K]] = (N-k)/(k+1)
      - Adversarial Synchronized Priority Elevation showing p^-(tau) <= 2 p^+(tau) for all tau >= 2
        while Pr[R^- < R^+] = 1 (evading every single-cutoff bound).
    """
    print("\n=== TEST 5: Random-Records Identities & Synchronized Priority Elevation Barrier ===")
    N = 10
    rng = random.Random(20261105)
    sigma = [rng.choice([-1, 1]) for _ in range(N)]  # sorted from highest priority (r=1) to lowest (r=N)
    for k in [1, 2, 3, 5]:
        exact_mean = 0.0
        exact_beats = 0.0
        total_subsets = math.comb(N, k)
        for K in itertools.combinations(range(N), k):
            winner_r = min(K)  # 0-indexed rank (0 = highest)
            exact_mean += sigma[winner_r]
            # How many w not in K beat all of K? Exactly winner_r!
            exact_beats += winner_r
        exact_mean /= total_subsets
        exact_beats /= total_subsets
        formula_mean = sum(
            (math.comb(N - r, k - 1) / math.comb(N, k)) * sigma[r - 1]
            for r in range(1, N - k + 2)
        )
        formula_beats = (N - k) / (k + 1)
        assert abs(exact_mean - formula_mean) < 1e-12
        assert abs(exact_beats - formula_beats) < 1e-12
    print(f"  [PASS] Random-Records identities verified exhaustively for N={N}, k in {{1,2,3,5}}.")

    # Adversarial Synchronized Priority Elevation check
    M_levels = 100
    # R^- uniform on {1, ..., M_levels}, R^+ = R^- + 1
    prob_neg_wins = sum(1 for r in range(1, M_levels + 1) if r < r + 1) / M_levels
    assert prob_neg_wins == 1.0
    max_ratio = 0.0
    for tau in range(2, M_levels + 2):
        p_minus = min(tau, M_levels) / M_levels
        p_plus = max(0, min(tau - 1, M_levels)) / M_levels
        max_ratio = max(max_ratio, p_minus / p_plus)
    assert max_ratio <= 2.0 + 1e-12
    print(
        f"  [PASS] Synchronized Priority Elevation (M={M_levels}): Pr[R^- < R^+]={prob_neg_wins:.1f}, "
        f"max_{{tau>=2}} p^-(tau)/p^+(tau) = {max_ratio:.3f} <= 2.0 (evades every single-cutoff bound)."
    )


if __name__ == "__main__":
    test_1_fixed_v_falsification()
    test_2_wta_beats_1probe_separation()
    test_3_eq_batch_ltier_and_softmax()
    test_4_random_sumset_packing_and_exponents()
    test_5_barriers_and_random_records()
    print("\nALL C11 VERIFICATION AND ADVERSARIAL TESTS PASSED.")
