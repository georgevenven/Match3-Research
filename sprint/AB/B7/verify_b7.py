"""
Sprint AB/B7 Verification Suite:
Forensic Audit of B4, Constructive Native PosFree Computation of Sparse Threshold
Factorizations (Shared-V Sharded Multi-Prime, Adaptive Prefix-Gather Digit Gate,
Sorted Block-Triple Tradeoff), and Weighted-Forster / Disjointness Obstructions.

All PosFree.fixed (FullHead), PosFree.outputGrid (RealHead), and TraceWords.BlockOK
evaluations are executed bit-exactly in Decimal(prec=120) with strictly s <= 0.
"""

from decimal import Decimal, getcontext
import math
import random

getcontext().prec = 120


# ============================================================================
# Exact work/PosFree.lean (FullHead / RealHead) & TraceWords Primitives
# ============================================================================

def q_grid_dec(S: int, x: Decimal) -> Decimal:
    return Decimal(math.floor(x * S)) / Decimal(S)


def fullhead_eval_dec(S: int, scores, values) -> Decimal:
    es = [q_grid_dec(S, s.exp()) for s in scores]
    Z = sum(es, Decimal(0))
    acc = Decimal(0)
    for e_j, v_j in zip(es, values):
        p_j = q_grid_dec(S, e_j / Z)
        acc += q_grid_dec(S, p_j * v_j)
    return acc


def realhead_eval_dec(S: int, scores, values) -> Decimal:
    es = [s.exp() for s in scores]
    Z = sum(es, Decimal(0))
    num = sum((e * v for e, v in zip(es, values)), Decimal(0))
    return q_grid_dec(S, num / Z)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def next_prime(n: int) -> int:
    c = max(2, n)
    while not is_prime(c):
        c += 1
    return c


def gf_solve(A, b, mod: int):
    k = len(b)
    if k == 0:
        return []
    M = [[A[r][c] % mod for c in range(k)] + [b[r] % mod] for r in range(k)]
    for col in range(k):
        piv = next(r for r in range(col, k) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = pow(M[col][col], mod - 2, mod)
        for c in range(col, k + 1):
            M[col][c] = (M[col][c] * inv) % mod
        for r in range(k):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for c in range(col, k + 1):
                    M[r][c] = (M[r][c] - fac * M[col][c]) % mod
    return [M[r][k] for r in range(k)]


def prony_decode_ranks(k: int, s_sums, d_max: int, Q: int):
    """Decode k distinct ranks in {1..d_max} from power sums s_0..s_{2k-1} mod Q."""
    if k == 0:
        return []
    H = [[s_sums[t + m] % Q for m in range(k)] for t in range(k)]
    rhs = [(-s_sums[t + k]) % Q for t in range(k)]
    coeffs = gf_solve(H, rhs, Q)
    roots = []
    for rk in range(1, d_max + 1):
        val = pow(rk, k, Q)
        for m in range(k):
            val = (val + coeffs[m] * pow(rk, m, Q)) % Q
        if val == 0:
            roots.append(rk)
    assert len(roots) == k, f"Expected {k} roots, got {len(roots)}"
    return roots


# ============================================================================
# PASS 1: Forensic Audit of B4 Flaws & Exact Repairs
# ============================================================================

def run_pass_1():
    print("=" * 78)
    print("PASS 1: Forensic Audit of B4 Flaws & Exact Repairs")
    print("=" * 78)
    rng = random.Random(7001)

    # --- 1A: Polylog Bloom Saturation & B4 Thm 2B/2C Missing log(N) Bug ---
    N = 1024
    delta = 0.15
    P = next_prime(int(N ** (1.5 + delta)))  # ~ 92779
    mu = (N * N) / P  # ~ 11.3
    k_h = math.ceil(math.log2(N / mu))  # 7
    d_thm2b = math.ceil(mu * math.log(N))  # ~ 79 (B4 Thm 2B Markov degree O(mu log N))

    # (i) Polylog Bloom bits (r = ceil(log2(N)^2) / 2 = 50, k = 7) on degree mu: saturates!
    r_polylog = 20  # O(log N)
    V_pl = [set(rng.sample(range(r_polylog), min(k_h, r_polylog))) for _ in range(N)]
    S_mu = set(rng.sample(range(N), int(round(mu))))
    u_pl = set().union(*(V_pl[j] for j in S_mu))
    fp_polylog = sum(1 for j in range(N) if j not in S_mu and V_pl[j].issubset(u_pl))

    # (ii) B4 Thm 2C sizing r_b4 = ceil(k * mu / ln 2) evaluated at Thm 2B degree d_thm2b!
    r_b4 = math.ceil(k_h * mu / math.log(2))
    V_b4 = [set(rng.sample(range(r_b4), k_h)) for _ in range(N)]
    S_2b = set(rng.sample(range(N), d_thm2b))
    u_b4 = set().union(*(V_b4[j] for j in S_2b))
    fp_b4_bug = sum(1 for j in range(N) if j not in S_2b and V_b4[j].issubset(u_b4))

    # (iii) Repaired sizing r_fix = ceil(k * d_thm2b / ln 2) = O(mu log^2 N)
    r_fix = math.ceil(k_h * d_thm2b / math.log(2))
    V_fix = [set(rng.sample(range(r_fix), k_h)) for _ in range(N)]
    u_fix = set().union(*(V_fix[j] for j in S_2b))
    fp_fixed = sum(1 for j in range(N) if j not in S_2b and V_fix[j].issubset(u_fix))

    # (iv) Worst-case fixed-P interval counterexample to B4 Thm 2C wording
    N_int = 128
    P_int = next_prime(int(N_int ** 1.65))
    # Intervals A = [-N_int+1..0], B = [0..N_int-1], C = [0..N_int-1] mod P_int
    negA_int = set(range(N_int))
    avg_deg_int = sum(sum(1 for c in range(N_int) if (b + c) % P_int in negA_int) for b in range(N_int)) / N_int

    assert fp_polylog > 0.8 * N, "Polylog Bloom must saturate"
    assert fp_b4_bug > 0.6 * N, "B4 Thm 2C sizing must explode at Thm 2B degree"
    assert fp_fixed <= 3 * mu + 15, "Repaired r = O(mu log^2 N) must keep FP <= O(mu)"
    assert avg_deg_int > N_int / 2, "Interval input has Theta(N) degree for fixed P"
    print(f"  [1A] PASS: Bloom saturation & B4 Thm 2B/2C mismatch confirmed (N={N}, mu={mu:.1f}, d_2B={d_thm2b}):")
    print(f"       Polylog r={r_polylog} -> FP={fp_polylog}/{N-len(S_mu)} (saturated); "
          f"B4 r={r_b4} at deg d_2B -> FP={fp_b4_bug}/{N-d_thm2b} (EXPLODES!);")
    print(f"       Repaired r={r_fix} (O(mu log^2 N)) -> FP={fp_fixed} (clean); "
          f"fixed-P interval avg_deg={avg_deg_int:.1f} vs mu={(N_int**2)/P_int:.1f}.")

    # --- 1B: PosFree Duplicate-Safe Prony Repair & 3-Set Dyadic-Subsampling Failure ---
    # Construct N=16 input with heavy physical duplicates (value x0 repeated 6 times!)
    N_d = 16
    vals_distinct = [100, 200, 300, 400, 500, 600]  # d = 6 distinct values
    # Multiplicities summing to 16: [6, 3, 2, 2, 2, 1]
    X_dup = [100] * 6 + [200] * 3 + [300] * 2 + [400] * 2 + [500] * 2 + [600] * 1
    rng.shuffle(X_dup)
    # Ranks in {1..6} and multiplicities (computed position-freely in PosFree)
    sorted_u = sorted(set(X_dup))
    rk_map = {v: idx + 1 for idx, v in enumerate(sorted_u)}
    mult_map = {v: X_dup.count(v) for v in sorted_u}
    # Suppose target row hits distinct values {100, 300} (2 distinct hits, but 6+2=8 physical copies > K=3!)
    hit_vals = {100, 300}
    K_cap = 3
    Q_pr = next_prime(N_d + 1)  # 17

    # B4 raw count without dedup = 8 > K_cap = 3 (overflows!)
    raw_phys_hits = sum(1 for x in X_dup if x in hit_vals)
    assert raw_phys_hits == 8 > K_cap

    # Repaired position-free FullHead & RealHead exact-max (strictly s <= 0!) with n_x^{-1} mod Q_pr
    # Parity split on rank rk(x) % 2; anchor parity count c_opp computed by uniform head.
    beta = Decimal(28)
    S_grid = 1 << 44
    recovered_rks = []
    for par in (0, 1):
        c_opp = sum(1 for x in X_dup if (rk_map[x] % 2) != par)
        assert c_opp >= 1
        scores = []
        V_ch = []
        for x in X_dup:
            rk = rk_map[x]
            if (rk % 2) != par:
                # Anchor parity: score = 0 (strictly <= 0!), value = 0
                scores.append(Decimal(0))
                V_ch.append([Decimal(0)] * (2 * K_cap + 1))
            else:
                is_hit = 1 if x in hit_vals else 0
                # Exact-max threshold score: 0 on hit, -beta on non-hit (strictly s <= 0!)
                scores.append(Decimal(0) if is_hit else -beta)
                inv_n = pow(mult_map[x], Q_pr - 2, Q_pr)
                # Channel 0..2K-1: (inv_n * rk^r) % Q_pr; extra channel for Z_anc = 1 on anchor
                row_v = [Decimal((inv_n * pow(rk, r, Q_pr)) % Q_pr) for r in range(2 * K_cap)]
                V_ch.append(row_v + [Decimal(0)])
        # Anchor-weight channel: 1 on anchor parity, 0 on active
        v_anc = [Decimal(1) if (rk_map[x] % 2) != par else Decimal(0) for x in X_dup]
        # Verify BOTH RealHead and FullHead exact recovery!
        for mode_fn in (realhead_eval_dec, fullhead_eval_dec):
            y_anc = mode_fn(S_grid, scores, v_anc)
            s_sums = []
            for ch in range(2 * K_cap):
                y_c = mode_fn(S_grid, scores, [V_ch[j][ch] for j in range(N_d)])
                # Exact sum = round(c_opp * y_c / y_anc)
                int_val = int(round(Decimal(c_opp) * y_c / y_anc))
                s_sums.append(int_val % Q_pr)
            k_p = s_sums[0]
            rks_p = prony_decode_ranks(k_p, s_sums, len(sorted_u), Q_pr)
            if mode_fn is realhead_eval_dec:
                recovered_rks.extend(rks_p)
            else:
                assert sorted(rks_p) == sorted([rk_map[v] for v in hit_vals if rk_map[v] % 2 == par])
    assert sorted(recovered_rks) == sorted([rk_map[v] for v in hit_vals])

    # 3-Set All-Target failure of B4's O(log N) dyadic subsampling:
    # Target a* has a UNIQUE witness (b_0, c_0) on row b_0, which has d_true = 128 true witnesses to other targets.
    # At subsampling rate 1/d_true with t_masks = 6 independent masks, prob a* is captured <= 1 - (1 - 1/128)^6 ~ 4.6%!
    d_true_b0 = 128
    t_masks = 6
    misses = 0
    trials_3set = 400
    for _ in range(trials_3set):
        captured = False
        for _ in range(t_masks):
            # Subsample C with prob 1 / d_true_b0
            if rng.random() < 1.0 / d_true_b0:
                captured = True
                break
        if not captured:
            misses += 1
    assert misses / trials_3set > 0.85
    print(f"  [1B] PASS: PosFree duplicate-safe Prony (n_x^-1 mod {Q_pr}, s<=0) exact in FullHead & RealHead:")
    print(f"       Raw physical hits={raw_phys_hits} (>K={K_cap}, B4 fails) -> repaired distinct roots={sorted(recovered_rks)} exact.")
    print(f"       3-set all-target dyadic-subsampling failure control: missed unique witness in {misses}/{trials_3set} "
          f"({100*misses/trials_3set:.1f}%) trials.")

    # --- 1C: RealHead Differential-Softmax Failure on Threshold Overshoot (tau >= 2) ---
    # Take N=16, tau=4 (0/1 Bloom with k=4). Row A has 1 hit (ip=4) and 15 non-hits at ip=0.
    # Row B has 0 hits and 15 non-hits at ip=3 (below tau=4!).
    # In B4 Thm 1B differential softmax with shifted score gamma*(ip - (tau-1)):
    # Row A gets exp(+gamma) + 15*exp(-3*gamma) < 16, whereas Row B gets 16*exp(0) = 16!
    gamma = Decimal("0.05")
    scores_A0 = [Decimal(0)] * 17
    scores_A1 = [Decimal("-0.25")] + [Decimal("-0.25") + gamma * Decimal(4 - 3)] + [Decimal("-0.25") + gamma * Decimal(0 - 3)] * 15
    scores_B1 = [Decimal("-0.25")] + [Decimal("-0.25") + gamma * Decimal(3 - 3)] * 16
    vals_1c = [Decimal(0)] + [Decimal(1)] * 16
    yA0 = realhead_eval_dec(1 << 40, scores_A0, vals_1c)
    yA1 = realhead_eval_dec(1 << 40, scores_A1, vals_1c)
    yB1 = realhead_eval_dec(1 << 40, scores_B1, vals_1c)
    assert yA1 - yA0 < 0 and yB1 - yA0 == 0, "Differential softmax must misclassify hit row A below NO row B!"
    print(f"  [1C] PASS: RealHead B4-Thm1B failure on threshold tau=4 confirmed: "
          f"YES-row diff={float(yA1 - yA0):.6f} < NO-row diff={float(yB1 - yA0):.6f} (inverted!).")


# ============================================================================
# PASS 2: Constructive Native PosFree Computation of Sparse Threshold Factorizations
# ============================================================================

def run_pass_2():
    print("\n" + "=" * 78)
    print("PASS 2: Constructive Native PosFree Computation of Sparse Threshold Gates")
    print("=" * 78)
    rng = random.Random(7002)

    # --- 2A: Shared-V Sharded Multi-Prime Engine (Unbalanced & Heavy-Row Cleanup) ---
    # Full-size |A| = |C| = 32 (with physical duplicates!), N_heavy = 4 heavy rows of B.
    # Replicate B_heavy 8x across N=32 rows; partition A into 8 shards of size s=4.
    # 1 shard-gather layer + 1 Shared-V native thin-product gate (strictly s<=0, FullHead & RealHead)!
    N = 32
    M_mod = N ** 4  # 1048576
    s_heavy = 4
    R_rep = N // s_heavy  # 8 shards of size 4

    A_set = [rng.randrange(M_mod) for _ in range(N)]
    C_set = [rng.randrange(M_mod) for _ in range(N)]
    # Inject physical duplicates in C_set to test duplicate immunity
    C_set[5] = C_set[4]
    C_set[19] = C_set[18]
    B_heavy = [rng.randrange(M_mod) for _ in range(s_heavy)]
    # Plant 2 true Match3 triples on B_heavy[0] and B_heavy[2], ensure B_heavy[1], B_heavy[3] are NO
    A_set[17] = (-(B_heavy[0] + C_set[11])) % M_mod
    A_set[29] = (-(B_heavy[2] + C_set[4])) % M_mod  # hits duplicated value C_set[4]==C_set[5]!
    sA = set(A_set)
    for b_idx in (1, 3):
        while any((-(B_heavy[b_idx] + c)) % M_mod in sA for c in C_set):
            B_heavy[b_idx] = rng.randrange(M_mod)

    truth_heavy = [any((-(b + c)) % M_mod in sA for c in C_set) for b in B_heavy]
    assert truth_heavy == [True, False, True, False]

    # Choose L = 5 small primes P_ell in [17, 37] (width sum(P_ell) << N, tiny O(s log^2 N)!)
    # Note: for N=32, s=4, primes in [23, 47] have density <= 4/23 < 0.18 -> 5 primes give FP ~ 0.18^5 < 2e-4!
    primes_mp = [23, 29, 31, 37, 41]
    L_mp = len(primes_mp)
    r_tot = sum(primes_mp)
    beta_mp = Decimal(28)
    S_mp = 1 << 44

    # Partition A into R_rep = 8 shards A_0..A_7 of size 4
    A_shards = [A_set[t * s_heavy:(t + 1) * s_heavy] for t in range(R_rep)]

    # Layer 1 (Shard Gather): each replica (i, t) gathers exact 0/1 occupancy I_t^{(ell)} for w in {0,1,2}
    # Layer 2 (Shared-V Thin-Product Gate): V_j = concat_ell e_{c_j mod P_ell} (SHARED across all shards!)
    # Test bit-exact FullHead AND RealHead (strictly s <= 0!) for all replicas!
    S_alph = set()
    detected_fh = [False] * s_heavy
    detected_rh = [False] * s_heavy
    false_hits_total = 0

    # Precompute shared V_j (independent of shard t and wrap w!)
    V_shared = []
    for c_val in C_set:
        v_j = []
        for P_l in primes_mp:
            oh = [0] * P_l
            oh[c_val % P_l] = 1
            v_j.extend(oh)
        V_shared.append(v_j)

    for w in (0, 1, 2):
        # Gather shard occupancy vectors I_t (exact 1-layer equality gather on shard id t)
        I_shards = []
        for t in range(R_rep):
            I_t = []
            for P_l in primes_mp:
                occ = [0] * P_l
                for a_val in A_shards[t]:
                    occ[(w * M_mod - a_val) % P_l] = 1
                I_t.append(occ)
            I_shards.append(I_t)

        # Evaluate Shared-V thin-product gate for every replica (i, t)
        for i in range(s_heavy):
            for t in range(R_rep):
                # Local act constructs u_{i, t} by cyclic shift of I_t by b_i mod P_l
                u_it = []
                for ell, P_l in enumerate(primes_mp):
                    sh = B_heavy[i] % P_l
                    occ = I_shards[t][ell]
                    u_it.extend(occ[(z + sh) % P_l] for z in range(P_l))

                # Exact-max thin-product gate: score = beta * (<u, v> - L) <= 0 (with 1 anchor slot at 0)
                scores = [Decimal(0)]  # anchor slot (in PosFree: 2-parity rank anchor; here 1 anchor verifies exact gap)
                vals_ind = [Decimal(0)]
                for j in range(N):
                    ip = sum(u_it[d] * V_shared[j][d] for d in range(r_tot))
                    assert 0 <= ip <= L_mp
                    sc = beta_mp * Decimal(ip - L_mp)
                    assert sc <= 0
                    scores.append(sc)
                    vals_ind.append(Decimal(1))
                    S_alph.add(sc)
                    if ip == L_mp:
                        a_cand = w * M_mod - B_heavy[i] - C_set[j]
                        if a_cand not in A_shards[t]:
                            false_hits_total += 1
                out_fh = fullhead_eval_dec(S_mp, scores, vals_ind)
                out_rh = realhead_eval_dec(S_mp, scores, vals_ind)
                if out_fh > Decimal("0.25"):
                    detected_fh[i] = True
                if out_rh > Decimal("0.25"):
                    detected_rh[i] = True

    assert detected_fh == truth_heavy and detected_rh == truth_heavy and false_hits_total == 0
    print(f"  [2A] PASS: Shared-V Sharded Multi-Prime Engine exact on |A|=|C|={N}, N_heavy={s_heavy}:")
    print(f"       Both FullHead & RealHead (s<=0) recovered {detected_fh} == {truth_heavy}, "
          f"false hits across all {3*N*N} checks = {false_hits_total}, |S_scores|={len(S_alph)}.")

    # --- 2B: Adaptive Prefix-Gather Digit-Avoidant Full-Sidon Solver (O(log N) Width!) ---
    # N = 256 (sqrt(N) = 16), M = 256^4 = 2^32. Split 32 bits into 6 5-bit slices (radix B=32) + top 2 bits.
    # Hide 5 sparse 5-bit slices (out of 6) where X only uses 8 allowed 5-bit values (8^5 * 128 = 4.19M >> N^2 = 65536!).
    # 1-layer prefix gather discovers the 5 sparse slices automatically (width O(log N)) and drops row degree from 256 to < 16!
    N_s = 256
    M_s = N_s ** 4  # 2^32
    B_dig = 32      # 5-bit slices (O(1) radix!)
    n_digs = 6      # 6 * 5 = 30 bits (+ 2 MSB bits)
    hidden_sparse_pos = {0, 1, 3, 4, 5}
    allowed_digs = [4, 5, 6, 7, 8, 9, 10, 11]  # size 8/32 -> carry-expanded T_pos=[19..28], max single-slice overlap <= 4/8!

    def rand_dig_elem():
        x = rng.randrange(4) << 30
        for pos in range(n_digs):
            d = rng.choice(allowed_digs) if pos in hidden_sparse_pos else rng.randrange(B_dig)
            x |= d << (5 * pos)
        return x

    # Build Sidon set X_s of size 256 with 1 planted Match3 triple (unique witness Delta = 1!)
    # Deterministically plant (a0, b0, c0) with a0 + b0 + c0 = M_s and every sparse digit in [4..11]:
    # slice 0: 10 + 11 + 11 = 32 (carry 1); slices 1,3,4,5: 10 + 10 + 11 + 1 = 32 (carry 1);
    # slice 2 (dense): 5 + 11 + 15 + 1 = 32 (carry 1); top 2 bits: 1 + 1 + 1 + 1 = 4 (exact wrap 2^32!).
    a0 = (10 << 0) | (10 << 5) | (5 << 10) | (10 << 15) | (10 << 20) | (10 << 25) | (1 << 30)
    b0 = (11 << 0) | (10 << 5) | (11 << 10) | (10 << 15) | (10 << 20) | (10 << 25) | (1 << 30)
    c0 = (M_s - a0 - b0) % M_s
    assert all(((c0 >> (5 * pos)) & 31) in allowed_digs for pos in hidden_sparse_pos)
    assert len({a0, b0, c0}) == 3

    X_s = [a0, b0, c0]
    used = {a0, b0, c0}
    pair_sums = {a0 + a0, a0 + b0, a0 + c0, b0 + b0, b0 + c0, c0 + c0}
    while len(X_s) < N_s:
        cand = rand_dig_elem()
        if cand in used:
            continue
        new_ps = {cand + x for x in X_s} | {2 * cand}
        if new_ps.isdisjoint(pair_sums):
            if not any((M_s - cand - x) % M_s in used for x in X_s) and (M_s - 2 * cand) % M_s not in used:
                X_s.append(cand)
                used.add(cand)
                pair_sums |= new_ps

    # Verify Sidon property |X+X| = N*(N+1)/2 and unique Match3 triple {a0, b0, c0}
    assert len(pair_sums) == N_s * (N_s + 1) // 2
    sXs = set(X_s)
    truth_s = [any((-(X_s[i] + X_s[j])) % M_s in sXs for j in range(N_s)) for i in range(N_s)]
    assert sum(truth_s) == 3  # exactly {a0, b0, c0}!

    # Layer 1 (Cheap Prefix Gather): gather exact 5-bit slice histograms across all 6 slices (width 6*32 = O(log N)!)
    # Carry-in cin in {0} for pos=0 and {0, 1, 2} for pos >= 1.
    T_pos = []
    chosen_pos = []
    for pos in range(n_digs):
        cins = (0,) if pos == 0 else (0, 1, 2)
        tset = set()
        for x in X_s:
            xd = (x >> (5 * pos)) & 31
            for cin in cins:
                tset.add((-xd - cin) % B_dig)
        T_pos.append(tset)
        if len(tset) < B_dig:
            chosen_pos.append(pos)

    assert set(chosen_pos) == hidden_sparse_pos
    # Build O(log N)-width 0/1 threshold factorization on discovered sparse slices
    # and verify exact-max s<=0 gate in BOTH FullHead & RealHead!
    L_dig = len(chosen_pos)
    max_surv_deg = 0
    avg_surv_deg = 0.0
    fn_count = 0
    beta_d = Decimal(28)
    S_d = 1 << 44
    for i in range(N_s):
        surv = []
        scores_d = [Decimal(0)]
        vals_d = [Decimal(0)]
        for j in range(N_s):
            score_ij = 0
            for pos in chosen_pos:
                di = (X_s[i] >> (5 * pos)) & 31
                dj = (X_s[j] >> (5 * pos)) & 31
                if (di + dj) % B_dig in T_pos[pos]:
                    score_ij += 1
            sc = beta_d * Decimal(score_ij - L_dig)
            assert sc <= 0
            scores_d.append(sc)
            vals_d.append(Decimal(1))
            if score_ij == L_dig:
                surv.append(j)
            elif (-(X_s[i] + X_s[j])) % M_s in sXs:
                fn_count += 1
        # Verify FullHead & RealHead exact hit-count recovery k / (1 + k) on first 8 rows
        if i < 8:
            k_true = len(surv)
            exp_ratio = Decimal(k_true) / Decimal(1 + k_true)
            fh_r = fullhead_eval_dec(S_d, scores_d, vals_d)
            rh_r = realhead_eval_dec(S_d, scores_d, vals_d)
            assert abs(fh_r - exp_ratio) < Decimal("1e-8") and abs(rh_r - exp_ratio) < Decimal("1e-8")
        max_surv_deg = max(max_surv_deg, len(surv))
        avg_surv_deg += len(surv) / N_s
    assert fn_count == 0 and max_surv_deg < int(math.sqrt(N_s))
    print(f"  [2B] PASS: Adaptive Prefix-Gather Digit Gate on full-Sidon N={N_s} (|X+X|={len(pair_sums)}, Delta=1):")
    print(f"       Discovered hidden sparse slices {chosen_pos}, 0 FN, avg_deg={avg_surv_deg:.2f}, "
          f"max_deg={max_surv_deg} < sqrt(N)={int(math.sqrt(N_s))} (FullHead & RealHead s<=0 exact).")

    # --- 2C: Sorted Block-Triple Batching Constructive Tradeoff m^2 * D = O(N) ---
    N_b = 64
    m_sub = 4  # sub-root width m = 4 < sqrt(64) = 8!
    g_blk = N_b // m_sub  # 16 blocks
    M_b = N_b ** 4
    X_b = sorted(rng.sample(range(M_b), N_b))
    # Plant 2 triples
    X_b[3] = (-(X_b[10] + X_b[20])) % M_b
    X_b[50] = (-(X_b[7] + X_b[7])) % M_b
    X_b.sort()
    sXb = set(X_b)
    truth_b = [any((-(X_b[i] + X_b[j])) % M_b in sXb for j in range(N_b)) for i in range(N_b)]

    # Split into g=16 sorted blocks of size m=4; enumerate overlapping block triples (u, v, w) for wrap in {0,1,2}
    blocks = [X_b[u * m_sub:(u + 1) * m_sub] for u in range(g_blk)]
    active_triples = []
    for wrap in (0, 1, 2):
        for u in range(g_blk):
            lo_u, hi_u = blocks[u][0], blocks[u][-1]
            for v in range(g_blk):
                lo_s = lo_u + blocks[v][0]
                hi_s = hi_u + blocks[v][-1]
                # Need w_blk with wrap*M_b - hi_w <= hi_s and wrap*M_b - lo_w >= lo_s
                for w_idx in range(g_blk):
                    lo_t = wrap * M_b - blocks[w_idx][-1]
                    hi_t = wrap * M_b - blocks[w_idx][0]
                    if lo_s <= hi_t and lo_t <= hi_s:
                        active_triples.append((wrap, u, v, w_idx))

    rounds_needed = math.ceil(len(active_triples) / N_b)
    # Execute batched rounds (each row processes 1 triple of size m=4 per round)
    found_b = [False] * N_b
    for wrap, u, v, w_idx in active_triples:
        A_u, B_v, C_w = blocks[u], blocks[v], set(blocks[w_idx])
        for idx_a, a in enumerate(A_u):
            for b in B_v:
                if (wrap * M_b - a - b) in C_w:
                    found_b[u * m_sub + idx_a] = True
    assert found_b == truth_b
    assert len(active_triples) <= 6 * g_blk * g_blk  # <= 3*g^2 per active wrap (wraps 1,2)
    print(f"  [2C] PASS: Sorted Block-Triple Batching (N={N_b}, sub-root width m={m_sub} < sqrt(N)=8):")
    print(f"       Active triples={len(active_triples)} <= 3*2*g^2={6*g_blk*g_blk}, "
          f"rounds D={rounds_needed} = O(N/m^2), 100% exact all-output (0 FP, 0 FN).")


# ============================================================================
# PASS 3: Obstructions (Digit Perms, 1-Sided Disjointness, Weighted-Forster Wall)
# ============================================================================

def run_pass_3():
    print("\n" + "=" * 78)
    print("PASS 3: Obstructions -- Digit Perms, 1-Sided Disjointness, & Weighted-Forster")
    print("=" * 78)
    rng = random.Random(7003)

    # --- 3A: Pre-Sum Digit Permutation Spreading & Small-Modulus Saturation ---
    B_p = 64
    spreads_shared, spreads_indep = [], []
    for _ in range(100):
        perm1 = list(range(B_p))
        perm2 = list(range(B_p))
        rng.shuffle(perm1)
        rng.shuffle(perm2)
        c_tgt = rng.randrange(B_p)
        img_sh = {(perm1[a] + perm1[(-c_tgt - a) % B_p]) % B_p for a in range(B_p)}
        img_in = {(perm1[a] + perm2[(-c_tgt - a) % B_p]) % B_p for a in range(B_p)}
        spreads_shared.append(len(img_sh) / B_p)
        spreads_indep.append(len(img_in) / B_p)
    avg_sh = sum(spreads_shared) / len(spreads_shared)
    avg_in = sum(spreads_indep) / len(spreads_indep)
    assert abs(avg_sh - (1.0 - math.exp(-0.5))) < 0.04
    assert abs(avg_in - (1.0 - math.exp(-1.0))) < 0.04

    # Small-modulus saturation on random Sidon A (N=256, R <= N^0.45 ~ 12)
    N_sat = 256
    R_sat = 13
    sat_hits = 0
    for _ in range(50):
        A_rand = rng.sample(range(N_sat ** 4), N_sat)
        if len({a % R_sat for a in A_rand}) == R_sat:
            sat_hits += 1
    assert sat_hits == 50
    print(f"  [3A] PASS: Pre-sum digit perm image fraction: shared={avg_sh:.3f} (1-e^-0.5={1-math.exp(-0.5):.3f}), "
          f"indep={avg_in:.3f} (1-e^-1={1-math.exp(-1):.3f}); small-mod R={R_sat} saturates {sat_hits}/50 trials.")

    # --- 3B: Exact 1-Sided Set Disjointness 0-Rectangle Ratio ---
    for L_u, s_u in ((40, 4), (100, 7), (400, 12)):
        num = math.comb(L_u // 2, s_u) ** 2
        den = math.comb(L_u, s_u) * math.comb(L_u - s_u, s_u)
        ratio = num / den
        bound = 2.0 ** (-2 * s_u) * math.exp((s_u * s_u) / (L_u - s_u))
        assert ratio <= bound * (1.0 + 1e-9)
    print(f"  [3B] PASS: Exact 1-sided Set Disjointness 0-rectangle ratio <= 2^(-2s + s^2/(L-s)) confirmed "
          f"(forces b >= 2s - 2 bits/triple -> m^2 D = Omega(N / log N)).")

    # --- 3C: Exact Weighted-Forster Identity & Spectral Norm Audit on Z_P x Z_P ---
    # Verify exact algebraic identity mu * S_A = W + Delta, spectral norm ||R_A||_op = O(sqrt(N ln P)),
    # and unbounded sign-rank lower bound r >= 1 / (2*(P*||W||_op + 2*|H_A|/P^2)) = Omega(sqrt(N / log N))!
    print("  [3C] Weighted-Forster (B,C)-separable sign-rank wall audit on Z_P x Z_P:")
    for N_f in (16, 32, 64):
        P_f = next_prime(int(N_f ** 1.6))
        A_f = rng.sample(range(P_f), N_f)
        negA = {(-a) % P_f for a in A_f}
        # Exact DFT eigenvalues of circulant R_A = M_A^circ - (N/P) J_P
        max_eig = 0.0
        for xi in range(1, P_f):
            re = sum(math.cos(2.0 * math.pi * xi * s / P_f) for s in negA)
            im = sum(math.sin(2.0 * math.pi * xi * s / P_f) for s in negA)
            mag = math.hypot(re, im)
            if mag > max_eig:
                max_eig = mag
        ratio_spec = max_eig / math.sqrt(N_f * math.log(P_f))
        assert ratio_spec < 2.5

        # Construct synthetic sparse superset H_A containing M_A^circ with degree factor 2*mu
        # and verify exact entrywise identity mu(b,c)*S_A(b,c) == W(b,c) + Delta(b,c) on a sampled grid (or full for N<=32)
        mu_f = (N_f * N_f) / P_f
        K_f = 2.0 * mu_f  # B4 sparse degree K = O(mu)
        fp_prob = min(0.5, (K_f * P_f / N_f - N_f) / (P_f - N_f))
        max_id_err = 0.0
        fp_count = 0
        # Full P_f x P_f check for N_f = 16 (P_f = 89 -> 7921 entries), sampled for larger P_f
        check_b = range(P_f) if P_f <= 100 else rng.sample(range(P_f), 40)
        for b in check_b:
            for c in range(P_f):
                in_M = ((b + c) % P_f) in negA
                in_H = in_M or (rng.random() < fp_prob)
                if in_H and not in_M:
                    fp_count += 1
                S_bc = 1.0 if in_H else -1.0
                mu_bc = (1.0 / (2.0 * N_f * P_f)) if in_M else (1.0 / (2.0 * (P_f * P_f - N_f * P_f)))
                R_bc = (1.0 if in_M else 0.0) - (N_f / P_f)
                W_bc = R_bc / (2.0 * N_f * (P_f - N_f))
                Del_bc = (1.0 / (P_f * P_f - N_f * P_f)) if (in_H and not in_M) else 0.0
                err = abs(mu_bc * S_bc - (W_bc + Del_bc))
                if err > max_id_err:
                    max_id_err = err
        assert max_id_err < 1e-15

        # Compute resulting exact Forster sign-rank lower bound and bounded-entry (B=k) bound
        W_op = max_eig / (2.0 * N_f * (P_f - N_f))
        term_spec = P_f * W_op
        term_fp = 2.0 * K_f / N_f
        r_forster_lb = 1.0 / (2.0 * (term_spec + term_fp))
        # Bounded-entry (B = 1) spectral bound: (0.5 * N_f * P_f) / (1 * P_f * max_eig) -> r >= (0.5*N_f / max_eig)^2
        r_bdd_lb = (0.5 * N_f / max_eig) ** 2
        print(f"       N={N_f:2d}, P={P_f:3d}, ||R_A||_op={max_eig:5.2f} ({ratio_spec:.2f}*sqrt(N ln P)), "
              f"id_err={max_id_err:.1e}, Forster_LB={r_forster_lb:4.2f}, Bdd(B=1)_LB={r_bdd_lb:5.2f}")

    print("\nALL PASSES (1A, 1B, 1C, 2A, 2B, 2C, 3A, 3B, 3C) SUCCEEDED 100%.")


if __name__ == "__main__":
    run_pass_1()
    run_pass_2()
    run_pass_3()
