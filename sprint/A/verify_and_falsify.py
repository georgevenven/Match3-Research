#!/usr/bin/env python3
"""
Verification and adversarial falsification suite for Direction A:
Unrestricted Match3 modulo M = N^4 on N-row position-free softmax transformers.

Part 1: Exact simulation of the 5-layer Base-ceil(sqrt(N)) position-free network
        under BOTH Fixed-Grid attention and Output-Rounded Exact-Softmax attention.
        Achieves H = 28 (O(1)), D = 5, m = O(sqrt(N)), p = O(log N),
        resource product W = m * p * H * D = O(sqrt(N) log N).

Part 2: Adversarial falsification of candidate sub-sqrt(N) routes on Sidon + planted
        witness instances modulo M = N^4:
        (a) Sumset / BSG dichotomy (adversarial |X+X| = binom(N+1,2) - O(N))
        (b) CRT 3-way triangle conservation law: max(|E13|,|E23|,|E12|,#FP) >= N^(3/2)
        (c) Sorted-blocks + modular block-FFT conservation law: (G*U) * #FP ~ N^3
        (d) 2-layer compressed Fourier sketching (Parseval/Welch sidelobe noise)
"""

import math
import random
from collections import Counter
from decimal import Decimal, getcontext
import cmath

# High precision for certified exact-softmax simulation
getcontext().prec = 80


def brute_match3_reuse(x, M):
    """Exact reference oracle for Match3 mod M with reuse allowed."""
    s = set(x)
    N = len(x)
    out = [False] * N
    # Precompute pair sums
    pair_sums = set()
    vals = list(s)
    for a in vals:
        for b in vals:
            pair_sums.add((a + b) % M)
    for i, xi in enumerate(x):
        out[i] = ((-xi) % M) in pair_sums
    return out


# ---------------------------------------------------------------------------
# Attention head primitives (exact simulation of both precision models)
# ---------------------------------------------------------------------------

def grid_floor(val: Decimal, S: int) -> Decimal:
    """q(t) = floor(S * t) / S."""
    return Decimal(math.floor(val * S)) / Decimal(S)


def run_equality_head(queries, keys, payloads, C, S, mode="grid"):
    """
    Simulate one equality head with scores s_{ij} = -C * (q_i - k_j)^2.
    For efficiency when N <= 100 and scores are nonpositive:
      - In 'grid' mode: q(exp(0)) = 1; for any q_i != k_j, s_{ij} <= -C,
        and we verify exp(-C) < 1/S so q(exp(s_{ij})) == 0.
      - In 'exact' mode: we compute exact Decimal exp(s_{ij}) (clamped below 10^-60
        when s_{ij} < -140, verified <= 10^-60 << 1/S) and round the output mean.
    Returns list of lists: out[i][col].
    """
    N = len(queries)
    cols = len(payloads[0])
    S_dec = Decimal(S)

    if mode == "grid":
        # Verify off-class exponential rounds to exactly 0 on grid S
        assert Decimal(-C).exp() * S_dec < 1, f"C={C} too small for grid S={S}"
        # Group indices by key
        by_key = {}
        for j, kj in enumerate(keys):
            by_key.setdefault(kj, []).append(j)
        out = []
        for i, qi in enumerate(queries):
            grp = by_key.get(qi, [])
            assert len(grp) > 0, f"Empty equality class for query {qi}!"
            Z = len(grp)  # since e_j = q(exp(0)) = 1 for all j in grp
            # q(1 / Z)
            w = Decimal(S // Z) / S_dec
            row_out = []
            for col in range(cols):
                acc = Decimal(0)
                for j in grp:
                    v = Decimal(payloads[j][col])
                    # q(w * v)
                    acc += Decimal(math.floor(w * v * S_dec)) / S_dec
                row_out.append(acc)
            out.append(row_out)
        return out

    elif mode == "exact":
        # Exact internal softmax with output rounding q(...)
        # Note: for |q_i - k_j| >= 1, s_{ij} <= -C. We compute exact exp for small diffs
        # and exact Decimal exp for all diffs (fast for N <= 64).
        out = []
        exp_cache = {}
        for i, qi in enumerate(queries):
            weights = []
            Z = Decimal(0)
            for j, kj in enumerate(keys):
                d = abs(qi - kj)
                if d == 0:
                    e = Decimal(1)
                else:
                    s = -C * d * d
                    if s < -160:
                        e = Decimal(0)
                    else:
                        if s not in exp_cache:
                            exp_cache[s] = Decimal(s).exp()
                        e = exp_cache[s]
                weights.append(e)
                Z += e
            assert Z > 0
            row_out = []
            for col in range(cols):
                num = Decimal(0)
                for j in range(N):
                    if weights[j] != 0 and payloads[j][col] != 0:
                        num += weights[j] * Decimal(payloads[j][col])
                mean = num / Z
                row_out.append(Decimal(math.floor(mean * S_dec)) / S_dec)
            out.append(row_out)
        return out
    else:
        raise ValueError(mode)


def run_uniform_head(payloads, S, mode="grid"):
    """All-zero score head: exact uniform average across all N rows."""
    N = len(payloads)
    return run_equality_head([0] * N, [0] * N, payloads, C=100, S=S, mode=mode)


# ---------------------------------------------------------------------------
# 5-Layer Base-ceil(sqrt(N)) Position-Free Match3 Network
# ---------------------------------------------------------------------------

def base_k_digits(val, K, t):
    """Return MSB-first list of t base-K digits of val."""
    digs = [0] * t
    v = val
    for idx in range(t - 1, -1, -1):
        digs[idx] = v % K
        v //= K
    assert v == 0, f"val={val} does not fit in {t} base-{K} digits"
    return digs


def run_5layer_match3(x, M, mode="grid"):
    """
    Simulate the 5-layer Base-ceil(sqrt(N)) position-free network for Match3 mod M.
    Returns (answers, stats_dict).
    """
    N = len(x)
    if N == 1:
        return [(3 * x[0]) % M == 0], {"H": 0, "m": 1, "D": 0, "t": 0, "K": 1}

    K = math.isqrt(N - 1) + 1  # ceil(sqrt(N))
    # Number of base-K digits needed to represent [0, M-1]
    t = 1
    cap = K
    while cap < M:
        cap *= K
        t += 1

    # Precision parameters:
    # Largest payload in Pass 3/4 is x_i * T1 where T1 = N*M + 1 -> ~ N * M^2.
    # To guarantee error < 1/4 after multiplying by N (or P_g <= N),
    # we need N^2 * max_payload / S < 1/4 => S > 4 * N^3 * M^2.
    T1 = N * M + 1
    max_payload = M * T1
    S = 1 << (int(math.ceil(math.log2(max(16, 16 * (N ** 3) * max_payload)))) + 4)
    # Score slope C so exp(-C) < 1 / (16 * N^3 * max_payload * S) for exact mode
    # and exp(-C) < 1 / S for grid mode.
    C = int(math.ceil(math.log(S) + math.log(16 * (N ** 3) * max_payload + 1))) + 4

    # Track actual max heads and width across all 5 layers
    max_H = 0
    max_m = 0

    # ---- PASS 1: Base-K prefix counts -> exact multiplicity n_{x_i} ----
    digs = [base_k_digits(xi, K, t) for xi in x]
    p1_heads = []
    for u in range(t):
        # prefix of length u (0..t-1)
        scale = K ** (t - u)
        prefs = [xi // scale for xi in x]
        payloads = []
        for j in range(N):
            row = [0] * K
            row[digs[j][u]] = 1
            payloads.append(row)
        p1_heads.append(run_equality_head(prefs, prefs, payloads, C, S, mode=mode))
    # Copy head carries x_i (1 col)
    max_H = max(max_H, t + 1)
    max_m = max(max_m, t * K + 1)

    # Local decode after Pass 1
    prefix_counts = []
    mult = []
    for i in range(N):
        c = [N]
        for u in range(t):
            frac = p1_heads[u][i][digs[i][u]]
            c_next = int((Decimal(c[-1]) * frac + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
            c.append(c_next)
        prefix_counts.append(c)  # c[0..t], c[t] == n_{x_i}
        mult.append(c[t])

    # Verify exact multiplicity recovery
    true_cnt = Counter(x)
    for i in range(N):
        assert mult[i] == true_cnt[x[i]], f"Pass 1 multiplicity mismatch at {i}: {mult[i]} vs {true_cnt[x[i]]}"

    # ---- PASS 2: Weighted base-K prefixes -> exact diversity D and rank r(x_i) ----
    p2_heads = []
    for u in range(t):
        scale = K ** (t - u)
        prefs = [xi // scale for xi in x]
        payloads = []
        for j in range(N):
            row = [0] * K
            row[digs[j][u]] = (N + 1) // mult[j]
            payloads.append(row)
        p2_heads.append(run_equality_head(prefs, prefs, payloads, C, S, mode=mode))
    # Copy head carries x_i, mult[i], prefix_counts[i][0..t-1] (t+2 cols)
    max_H = max(max_H, t + 1)
    max_m = max(max_m, t * K + t + 2)

    # Local decode after Pass 2
    D_est = []
    rank_est = []
    for i in range(N):
        D_i = 0
        r_i = 0
        for u in range(t):
            cu = Decimal(prefix_counts[i][u])
            for g in range(K):
                Y = int((cu * p2_heads[u][i][g] + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
                U_ug = (Y + N) // (N + 1)  # ceil(Y / (N+1))
                if u == 0:
                    D_i += U_ug
                if g < digs[i][u]:
                    r_i += U_ug
        D_est.append(D_i)
        rank_est.append(r_i)

    sorted_uniq = sorted(set(x))
    D_true = len(sorted_uniq)
    rank_map = {v: idx for idx, v in enumerate(sorted_uniq)}
    for i in range(N):
        assert D_est[i] == D_true, f"Pass 2 D mismatch: {D_est[i]} vs {D_true}"
        assert rank_est[i] == rank_map[x[i]], f"Pass 2 rank mismatch at {i}"

    # ---- PASS 3: Broadcast block maxima and block physical populations ----
    D = D_est[0]
    G = math.isqrt(D)
    b = (D + G - 1) // G
    G_act = (D + b - 1) // b
    assert G_act <= G and b <= K + 2

    block_id = [r // b for r in rank_est]
    offset_id = [r % b for r in rank_est]
    block_last_rank = [min((g + 1) * b, D) - 1 for g in range(G_act)]

    p3_payloads = []
    for j in range(N):
        row = [0] * (2 * G_act)
        gj = block_id[j]
        if rank_est[j] == block_last_rank[gj]:
            row[gj] = x[j] * (T1 // mult[j])
        row[G_act + gj] = 1
        p3_payloads.append(row)
    p3_out = run_uniform_head(p3_payloads, S, mode=mode)
    # Copy head carries x_i, mult[i], D, rank[i] (4 cols)
    max_H = max(max_H, 2)
    max_m = max(max_m, 2 * G_act + 4)

    # Local decode after Pass 3
    block_max = []
    block_pop = []
    for g in range(G_act):
        # Every row decodes identical values; check row 0
        s_max = int((Decimal(N) * p3_out[0][g] + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
        bmax = (s_max + T1 - 1) // T1
        bpop = int((Decimal(N) * p3_out[0][G_act + g] + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
        block_max.append(bmax)
        block_pop.append(bpop)
    # Verify all rows decoded identical block_max/block_pop
    for i in range(1, N):
        for g in range(G_act):
            s_max = int((Decimal(N) * p3_out[i][g] + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
            assert (s_max + T1 - 1) // T1 == block_max[g]

    # ---- PASS 4: Assign 9 diagonal jobs per rank, fetch candidate blocks ----
    # 9 jobs: (face in {0,1,2}, target_sum in {0, M, 2*M})
    jobs = [(face, tsum) for face in range(3) for tsum in (0, M, 2 * M)]

    def worker_triple(rank_val, face, tsum):
        if rank_val >= G_act * G_act:
            return None
        a = rank_val // G_act
        bp = rank_val % G_act
        if face == 0:
            u0, v0, w0 = 0, a, bp
        elif face == 1:
            if a == 0:
                return None
            u0, v0, w0 = a, 0, bp
        else:
            if a == 0 or bp == 0:
                return None
            u0, v0, w0 = a, bp, 0
        # Walk diagonal s = 0, 1, ...
        s = 0
        while u0 + s < G_act and v0 + s < G_act and w0 + s < G_act:
            if block_max[u0 + s] + block_max[v0 + s] + block_max[w0 + s] >= tsum:
                return (u0 + s, v0 + s, w0 + s)
            s += 1
        return None

    # Every row can compute all active triples locally from block_max!
    worker_triples = []
    for i in range(N):
        triples_i = [worker_triple(rank_est[i], face, tsum) for (face, tsum) in jobs]
        worker_triples.append(triples_i)

    # Block payload matrix for fetching a block: row j puts x_j * (T1 // mult[j]) at offset_id[j]
    block_fetch_payloads = []
    for j in range(N):
        row = [0] * b
        row[offset_id[j]] = x[j] * (T1 // mult[j])
        block_fetch_payloads.append(row)

    # 27 fetch heads (3 per job)
    fetched = [[None] * 9 for _ in range(N)]
    for jidx in range(9):
        q_u = [worker_triples[i][jidx][0] if worker_triples[i][jidx] is not None else 0 for i in range(N)]
        q_v = [worker_triples[i][jidx][1] if worker_triples[i][jidx] is not None else 0 for i in range(N)]
        q_w = [worker_triples[i][jidx][2] if worker_triples[i][jidx] is not None else 0 for i in range(N)]
        out_u = run_equality_head(q_u, block_id, block_fetch_payloads, C, S, mode=mode)
        out_v = run_equality_head(q_v, block_id, block_fetch_payloads, C, S, mode=mode)
        out_w = run_equality_head(q_w, block_id, block_fetch_payloads, C, S, mode=mode)
        for i in range(N):
            tr = worker_triples[i][jidx]
            if tr is None:
                fetched[i][jidx] = None
                continue
            u, v, w = tr
            def decode_block(out_vec, blk_idx):
                pop = Decimal(block_pop[blk_idx])
                sz = min((blk_idx + 1) * b, D) - blk_idx * b
                vals = []
                for o in range(sz):
                    s_val = int((pop * out_vec[o] + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
                    vals.append((s_val + T1 - 1) // T1)
                return vals
            fetched[i][jidx] = (
                decode_block(out_u[i], u),
                decode_block(out_v[i], v),
                decode_block(out_w[i], w),
            )
    # 27 fetch heads + 1 copy head (carrying x_i, rank, block_id, offset_id, block_max[0..G_act-1])
    max_H = max(max_H, 28)
    max_m = max(max_m, 27 * b + G_act + 6)

    # ---- PASS 5: Local 3SUM on each triple + route Boolean hits to target block w ----
    # Precompute locally (from block_max, identical for all rows) which blocks are targeted by each job
    targeted_by_job = [set() for _ in range(9)]
    any_target_for_job = [None] * 9
    for jidx, (face, tsum) in enumerate(jobs):
        for r in range(min(D, G_act * G_act)):
            tr = worker_triple(r, face, tsum)
            if tr is not None:
                targeted_by_job[jidx].add(tr[2])
                if any_target_for_job[jidx] is None:
                    any_target_for_job[jidx] = tr[2]

    ans = [False] * N
    for jidx, (face, tsum) in enumerate(jobs):
        if any_target_for_job[jidx] is None:
            continue
        fallback_w = any_target_for_job[jidx]
        # Keys: worker i publishes w* if active for this job, else -1 (never matched)
        keys = [worker_triples[i][jidx][2] if worker_triples[i][jidx] is not None else -1 for i in range(N)]
        # Queries: row i queries its own block_id[i] if targeted, else fallback_w (ignored locally)
        queries = [block_id[i] if block_id[i] in targeted_by_job[jidx] else fallback_w for i in range(N)]
        payloads = []
        for i in range(N):
            row = [0] * b
            if fetched[i][jidx] is not None:
                Bu, Bv, Bw = fetched[i][jidx]
                ab_sums = set()
                for a_val in Bu:
                    for b_val in Bv:
                        ab_sums.add(a_val + b_val)
                for o, c_val in enumerate(Bw):
                    if (tsum - c_val) in ab_sums:
                        row[o] = 1
            payloads.append(row)
        p5_out = run_equality_head(queries, keys, payloads, C, S, mode=mode)
        thresh = Decimal(1) / Decimal(2 * N)
        for i in range(N):
            if block_id[i] in targeted_by_job[jidx]:
                if p5_out[i][offset_id[i]] >= thresh:
                    ans[i] = True
    max_H = max(max_H, 9)
    max_m = max(max_m, 9 * b)

    stats = {
        "N": N, "M": M, "D": D, "K": K, "t": t, "G": G, "b": b,
        "H": max_H, "m": max_m, "depth": 5, "p_bits": S.bit_length(),
    }
    return ans, stats


# ---------------------------------------------------------------------------
# Adversarial Instance Generators modulo M = N^4
# ---------------------------------------------------------------------------

def gen_sidon_with_planted(N, rng):
    """
    Construct a Sidon-like set of size N in Z / N^4 Z with near-maximal |X+X|
    and arbitrary planted Match3 witnesses for half the rows.
    """
    M = N ** 4
    # Step 1: pick N/2 base values via greedy Sidon-like random sampling
    half = N // 2
    base = []
    pair_sums = set()
    used = set()
    attempts = 0
    while len(base) < half and attempts < 50 * N:
        attempts += 1
        v = rng.randrange(1, M)
        if v in used:
            continue
        # Check no collision in pair sums with existing base (strict Sidon)
        ok = True
        new_sums = []
        for u in base:
            s = (u + v) % M
            if s in pair_sums:
                ok = False
                break
            new_sums.append(s)
        if not ok:
            continue
        s2 = (2 * v) % M
        if s2 in pair_sums:
            continue
        base.append(v)
        used.add(v)
        for s in new_sums:
            pair_sums.add(s)
        pair_sums.add(s2)

    # Step 2: fill remaining N - len(base) elements:
    # Half planted as -(a+b) mod M for random pairs (a,b) in base, half random non-matching
    x = list(base)
    idx = 0
    while len(x) < N:
        if idx % 2 == 0:
            a = base[rng.randrange(len(base))]
            b = base[rng.randrange(len(base))]
            cand = (-(a + b)) % M
            if cand not in used:
                x.append(cand)
                used.add(cand)
        else:
            cand = rng.randrange(1, M)
            if cand not in used and ((-cand) % M) not in pair_sums:
                x.append(cand)
                used.add(cand)
        idx += 1
    rng.shuffle(x)
    return x


def gen_adversarial_suite():
    rng = random.Random(20261213)
    cases = []
    # Small/medium N with M = N^4
    for N in [4, 5, 6, 8, 9, 10, 12, 16, 20, 25]:
        M = N ** 4
        # 1. Sidon + planted
        cases.append((f"sidon_planted_N{N}", gen_sidon_with_planted(N, rng), M))
        # 2. Extreme duplicates + single hidden triple
        x_dup = [rng.randrange(M)] * (N - 3)
        a = rng.randrange(M)
        b = rng.randrange(M)
        c = (-(a + b)) % M
        x_dup += [a, b, c]
        rng.shuffle(x_dup)
        cases.append((f"heavy_dup_N{N}", x_dup, M))
        # 3. Wrap-around boundaries (0, M, 2M) and self-triples
        x_wrap = [0, M - 1, 1, M // 2, M - 2, M - 3]
        while len(x_wrap) < N:
            x_wrap.append(rng.randrange(M))
        x_wrap = x_wrap[:N]
        rng.shuffle(x_wrap)
        cases.append((f"wrap_boundary_N{N}", x_wrap, M))
        # 4. All equal (nonzero, testing 3x = 0 mod M vs != 0)
        v_eq = (M // 3) if (M % 3 == 0) else (M // 3 + 1)
        cases.append((f"all_equal_N{N}", [v_eq] * N, M))
        # 5. Pure random (almost no matches)
        cases.append((f"pure_random_N{N}", [rng.randrange(M) for _ in range(N)], M))
    return cases


# ---------------------------------------------------------------------------
# Part 2: Empirical Falsification of Candidate Sub-sqrt(N) Routes
# ---------------------------------------------------------------------------

def falsify_candidates():
    print("\n=== PART 2: ADVERSARIAL FALSIFICATION OF SUB-SQRT(N) CANDIDATES ===")
    rng = random.Random(42)

    # 2(a) Sumset / BSG Dichotomy on Sidon + planted instances
    print("\n[2a] Sumset / BSG Dichotomy (|X+X| vs binom(N+1,2)):")
    for N in [32, 64, 128]:
        M = N ** 4
        x = gen_sidon_with_planted(N, rng)
        sums = set()
        for i in range(N):
            for j in range(i, N):
                sums.add((x[i] + x[j]) % M)
        max_possible = N * (N + 1) // 2
        ratio = len(sums) / max_possible
        ans = brute_match3_reuse(x, M)
        print(f"  N={N:3d}, M=N^4={M:10d}: |X+X|={len(sums):5d}/{max_possible:5d} ({ratio:.4f}), "
              f"YES-rows={sum(ans)}/{N} (threshold N^(4/3)={int(N**(4/3))})")

    # 2(b) CRT 3-way triangle conservation law: |E13|*|E23|*|E12|*FP ~ N^6
    print("\n[2b] CRT 3-Way Triangle Conservation Law (R = R1*R2*R3) at N=100, M=N^4:")
    N = 100
    M = N ** 4
    x = [rng.randrange(M) for _ in range(N)]
    # Test balanced and lopsided (R1, R2, R3) with pairwise coprime moduli
    configs = [
        ("balanced R=N^1.5", 11, 10, 9),      # R = 990 ~ N^1.5 = 1000
        ("lopsided AVW-like", 47, 5, 4),      # R = 940
        ("large R=N^1.67", 101, 5, 4),        # R = 2020 > N^1.5
        ("small R=N^1.33", 7, 8, 9),          # R = 504 < N^1.5
    ]
    for label, R1, R2, R3 in configs:
        R = R1 * R2 * R3
        # Count actual false positives: x_i + x_j + x_k = 0 mod R (and != 0 mod M)
        cnt_mod = Counter(v % R for v in x)
        fp = 0
        for r1, c1 in cnt_mod.items():
            for r2, c2 in cnt_mod.items():
                r3 = (-(r1 + r2)) % R
                fp += c1 * c2 * cnt_mod.get(r3, 0)
        E12, E23, E13 = N * R1, N * R2, N * R3
        mx = max(E12, E23, E13, fp)
        print(f"  {label:18s} ({R1},{R2},{R3}, R={R:4d}): "
              f"E12={E12:5d}, E23={E23:4d}, E13={E13:4d}, FP={fp:5d} | "
              f"max={mx:5d} vs N^1.5={int(N**1.5)} (max/N^1.5={mx/(N**1.5):.2f})")

    # 2(c) Sorted blocks + Modular Block-FFT conservation law: (G*U) * FP ~ N^3
    print("\n[2c] Sorted-Blocks + Block-FFT Conservation Law at N=100, M=N^4:")
    xs = sorted(x)
    for G, U in [(10, 100), (20, 50), (25, 40), (20, 200), (20, 25)]:
        b = (N + G - 1) // G
        blocks = [xs[g * b : min((g + 1) * b, N)] for g in range(G)]
        bmax = [blk[-1] for blk in blocks]
        # Find active block triples for t in {0, M, 2M}
        active = set()
        for tsum in (0, M, 2 * M):
            for u in range(G):
                for v in range(G):
                    # Any w with min(u)+min(v)+min(w) <= tsum <= max(u)+max(v)+max(w)
                    for w in range(G):
                        if blocks[u][0] + blocks[v][0] + blocks[w][0] <= tsum <= bmax[u] + bmax[v] + bmax[w]:
                            active.add((u, v, w, tsum))
        # Count triples inside active blocks that collide mod U
        fp_blk = 0
        for u, v, w, tsum in active:
            cu = Counter(val % U for val in blocks[u])
            cv = Counter(val % U for val in blocks[v])
            cw = Counter(val % U for val in blocks[w])
            t_mod = tsum % U
            for r1, c1 in cu.items():
                for r2, c2 in cv.items():
                    r3 = (t_mod - r1 - r2) % U
                    fp_blk += c1 * c2 * cw.get(r3, 0)
        table_sz = G * U
        mx = max(table_sz, fp_blk)
        print(f"  G={G:2d}, U={U:3d}: active={len(active):4d}, G*U={table_sz:4d}, "
              f"FP_active={fp_blk:5d} | max={mx:5d} vs N^1.5={int(N**1.5)} (max/N^1.5={mx/(N**1.5):.2f})")

    # 2(d) 2-layer Compressed Fourier Sketching (Parseval/Welch sidelobe noise)
    print("\n[2d] 2-Layer Compressed Fourier Sketching (N=64, M=N^4, L = N*S frequencies):")
    N = 64
    M = N ** 4
    x = gen_sidon_with_planted(N, rng)
    ans_true = brute_match3_reuse(x, M)
    for S_per_row in [4, 8, 16, 32]:  # S = N^(1/3)=4, N^(1/2)=8, 2*N^(1/2)=16, N/2=32
        L = N * S_per_row
        # Random frequency subset Lambda of size L (best case for sidelobe cancellation)
        freqs = [rng.randrange(1, M) for _ in range(L)]
        # Compute F(xi) = sum_j exp(2*pi*i * xi * x_j / M)
        # Estimate g(x_i) = (1/L) * Re sum_{xi in Lambda} exp(2*pi*i * xi * x_i / M) * F(xi)^2
        # Signal for a single witness is 1.0 (or 2.0 for ordered pair); noise std ~ N / sqrt(L).
        F2 = []
        two_pi_over_M = 2.0 * math.pi / M
        for xi in freqs:
            s = 0j
            for xj in x:
                ang = two_pi_over_M * ((xi * xj) % M)
                s += complex(math.cos(ang), math.sin(ang))
            F2.append(s * s)
        yes_vals = []
        no_vals = []
        for i, xi_val in enumerate(x):
            acc = 0.0
            for xi, f2 in zip(freqs, F2):
                ang = two_pi_over_M * ((xi * xi_val) % M)
                acc += (complex(math.cos(ang), math.sin(ang)) * f2).real
            val = acc / L
            if ans_true[i]:
                yes_vals.append(val)
            else:
                no_vals.append(val)
        max_no = max(no_vals) if no_vals else float("-inf")
        min_yes = min(yes_vals) if yes_vals else float("inf")
        std_no = math.sqrt(sum(v * v for v in no_vals) / max(1, len(no_vals)))
        separable = min_yes > max_no
        print(f"  S={S_per_row:2d} (L={L:4d}): min_YES={min_yes:6.2f}, max_NO={max_no:6.2f}, "
              f"rms_NO={std_no:5.2f} (Welch N/sqrt(L)={N/math.sqrt(L):.2f}), separable={separable}")


def main():
    print("=== PART 1: EXACT 5-LAYER BASE-ceil(sqrt(N)) NETWORK VERIFICATION ===")
    cases = gen_adversarial_suite()
    grid_ok = 0
    exact_ok = 0
    for name, x, M in cases:
        oracle = brute_match3_reuse(x, M)
        ans_g, stats_g = run_5layer_match3(x, M, mode="grid")
        assert ans_g == oracle, f"GRID MISMATCH on {name}: got {ans_g} vs {oracle}"
        grid_ok += 1
        # Run exact-softmax mode on N <= 12 (Decimal exp per pair)
        if len(x) <= 12:
            ans_e, stats_e = run_5layer_match3(x, M, mode="exact")
            assert ans_e == oracle, f"EXACT MISMATCH on {name}: got {ans_e} vs {oracle}"
            exact_ok += 1
    print(f"  PASSED fixed-grid mode: {grid_ok}/{len(cases)} adversarial instances (N up to 25, M=N^4 up to 390,625)")
    print(f"  PASSED exact-softmax mode: {exact_ok} adversarial instances (N up to 12, M=N^4 up to 20,736)")
    # Print resource scaling table from N=16, 25
    for N in [9, 16, 25]:
        x = gen_sidon_with_planted(N, random.Random(N))
        _, st = run_5layer_match3(x, N ** 4, mode="grid")
        print(f"  N={N:2d}, M={st['M']:6d}: K={st['K']}, digits t={st['t']}, "
              f"H={st['H']} (const), m={st['m']} (~28*sqrt(N)), depth={st['depth']}, p={st['p_bits']} bits")

    falsify_candidates()


if __name__ == "__main__":
    main()
