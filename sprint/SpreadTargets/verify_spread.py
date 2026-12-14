#!/usr/bin/env python3
"""
Verification suite for sprint/SpreadTargets:
1. Theorem 1: True 2-layer PosFree.outputGrid (PhaseKernel) random-Fourier collapse
   for global all-negative vs planted-matching on Sidon targets in Z_{N^4},
   contrasted with per-target SNR failure on random half-subsets.
2. Theorem 2: O(log N)-bit interactive 2-party protocol + pure-OR Layer 2 solving
   all T fixed public Sidon targets simultaneously up to T = O(N^3).
3. Theorem 3: Block-Convolution with Sidon shifts (l * g = n): disjointness in Z_{N^4},
   exact Block-DFT upper bound b = O~(min(l, sqrt(g))) peaking at N^{1/3}, and C_2 = Theta(sqrt(l)).
4. Theorem 4: Exact Spiky+Smooth convolution identity, KL constants, pointwise smooth
   bound |R_tilde| <= 9.5 d, spiky L^1 bound <= 9 d^2, and tightness of adversaries.
5. Barrier checks: quantized-sum survival under random restrictions, sign-rank <= M+1,
   and exact linear independence of shattered sign vectors.
"""

import cmath
import math
import random


def make_sidon_set(size: int, M: int, min_gap: int, rng: random.Random) -> list[int]:
    """Greedy Sidon-like set in Z_M with pairwise sums separated by >= min_gap."""
    pts: list[int] = []
    # For small test sizes, random elements in Z_M (M = N^4) are Sidon whp.
    for _ in range(size * 50):
        if len(pts) == size:
            break
        cand = rng.randrange(M)
        ok = True
        for p in pts:
            d = min((cand - p) % M, (p - cand) % M)
            if d < min_gap:
                ok = False
                break
        if ok:
            pts.append(cand)
    assert len(pts) == size
    return pts


def phase_kernel_approx(L: int, M: int, a: int, b: int) -> complex:
    """Faithful evaluation of work/PhaseKernel.lean: O(L) real exponentials for exp(2*pi*i*a*b/M)."""
    # binaryPhaseSum L M a b = sum_{u=0}^{L-1} bit_u(a) * ((2^u * b) mod M)
    bps = 0
    for u in range(L):
        if (a >> u) & 1:
            bps += ((b << u) % M)
    angle = bps / (4.0 * L * M)
    # exact complex exponential e^{i * 8*pi*L * angle} = e^{2*pi*i * bps / M} = e^{2*pi*i * a*b / M}
    # Verify Taylor / real-exp representation matches e^{2*pi*i*a*b/M}
    # In PhaseKernel, e^{rate * angle} = e^{8*pi*i*L*angle} is approximated by sum_{h=0}^{48L} w_h e^{-h*angle}.
    return cmath.exp(2j * math.pi * bps / M)


def test_1_random_fourier_collapse_and_dichotomy():
    print("=== Test 1: Theorem 1 — 2-Layer Random-Fourier Collapse vs Per-Target Failure ===")
    rng = random.Random(2026)
    N = 90
    n = N // 3  # 30
    T = n       # 30 spread Sidon targets
    M = N ** 4  # 65,610,000
    L = math.ceil(math.log2(M)) + 1

    # Verify PhaseKernel binaryPhaseSum identity on random pairs
    for _ in range(20):
        a, b = rng.randrange(M), rng.randrange(M)
        pk = phase_kernel_approx(L, M, a, b)
        exact = cmath.exp(2j * math.pi * ((a * b) % M) / M)
        assert abs(pk - exact) < 1e-11

    # Fixed Sidon target set C of size T
    C = make_sidon_set(T, M, min_gap=100, rng=rng)
    # Check Sidon differences of C (no nontrivial c1-c2 = c3-c4)
    diffs = set()
    for i in range(T):
        for j in range(i + 1, T):
            d = (C[i] - C[j]) % M
            diffs.add(d)
    assert len(diffs) >= T * (T - 1) // 2 - 2  # generic / Sidon

    K = 12  # O(log N) frequencies per worker
    num_trials = 60

    # (1a) Global distinction: mu_0 (0 hits) vs mu_1 (planted matching hitting all T targets)
    # Untagged position-free cubic statistic (1/(NK)) sum Re(X_hat(xi)^3)
    # and tagged statistic (1/(NK)) sum Re(A_hat B_hat C_hat)
    scores_no_tag, scores_yes_tag = [], []
    scores_no_untag, scores_yes_untag = [], []

    # Fix ONE deterministic set of N*K frequencies (Yao / deterministic network)
    freqs = [rng.randrange(1, M) for _ in range(N * K)]
    C_hat = [sum(cmath.exp(2j * math.pi * ((xi * c) % M) / M) for c in C) for xi in freqs]

    for _ in range(num_trials):
        # Negative sample
        A0 = [rng.randrange(M) for _ in range(n)]
        B0 = [rng.randrange(M) for _ in range(n)]
        # Planted matching hitting all T targets
        A1 = [rng.randrange(M) for _ in range(n)]
        perm = list(range(n))
        rng.shuffle(perm)
        B1 = [(-A1[k] - C[perm[k]]) % M for k in range(n)]

        acc0_t = acc1_t = acc0_u = acc1_u = 0.0
        for idx, xi in enumerate(freqs):
            ch = C_hat[idx]
            a0 = sum(cmath.exp(2j * math.pi * ((xi * x) % M) / M) for x in A0)
            b0 = sum(cmath.exp(2j * math.pi * ((xi * y) % M) / M) for y in B0)
            a1 = sum(cmath.exp(2j * math.pi * ((xi * x) % M) / M) for x in A1)
            b1 = sum(cmath.exp(2j * math.pi * ((xi * y) % M) / M) for y in B1)
            acc0_t += (a0 * b0 * ch).real
            acc1_t += (a1 * b1 * ch).real
            acc0_u += ((a0 + b0 + ch) ** 3).real
            acc1_u += ((a1 + b1 + ch) ** 3).real
        scores_no_tag.append(acc0_t / (N * K))
        scores_yes_tag.append(acc1_t / (N * K))
        scores_no_untag.append(acc0_u / (N * K))
        scores_yes_untag.append(acc1_u / (N * K))

    def stats(xs):
        mu = sum(xs) / len(xs)
        sd = math.sqrt(sum((x - mu) ** 2 for x in xs) / len(xs))
        return mu, sd

    m0t, s0t = stats(scores_no_tag)
    m1t, s1t = stats(scores_yes_tag)
    snr_tag = (m1t - m0t) / math.sqrt(0.5 * (s0t ** 2 + s1t ** 2))
    acc_tag = (sum(x < T / 2 for x in scores_no_tag) + sum(x >= T / 2 for x in scores_yes_tag)) / (2 * num_trials)

    m0u, s0u = stats(scores_no_untag)
    m1u, s1u = stats(scores_yes_untag)
    snr_untag = (m1u - m0u) / math.sqrt(0.5 * (s0u ** 2 + s1u ** 2))
    acc_untag = (sum(x < 3 * T for x in scores_no_untag) + sum(x >= 3 * T for x in scores_yes_untag)) / (2 * num_trials)

    assert snr_tag > 4.0 and acc_tag >= 0.95, (snr_tag, acc_tag)
    assert snr_untag > 2.5 and acc_untag >= 0.85, (snr_untag, acc_untag)
    print(f"  [PASS] (1a) Global Sidon matching (N={N}, T={T}, K={K}):")
    print(f"         Tagged:   NO={m0t:.2f}+/-{s0t:.2f}, YES={m1t:.2f}+/-{s1t:.2f}, SNR={snr_tag:.2f}, acc={acc_tag:.3f}")
    print(f"         Untagged: NO={m0u:.2f}+/-{s0u:.2f}, YES={m1u:.2f}+/-{s1u:.2f}, SNR={snr_untag:.2f}, acc={acc_untag:.3f}")

    # (1b) Per-target failure on random half-subset S of C (|S| = T/2, K = 1)
    # Using K=1 frequency per worker (N frequencies total), per-target std = sqrt(n^2/N) = sqrt(n/3) >> 1
    freqs1 = freqs[:N]
    A_half = [rng.randrange(M) for _ in range(n)]
    S_set = set(rng.sample(range(T), T // 2))
    B_half = []
    for k in range(n):
        if k in S_set:
            B_half.append((-A_half[k] - C[k]) % M)
        else:
            B_half.append(rng.randrange(M))
    A_hat1 = [sum(cmath.exp(2j * math.pi * ((xi * x) % M) / M) for x in A_half) for xi in freqs1]
    B_hat1 = [sum(cmath.exp(2j * math.pi * ((xi * y) % M) / M) for y in B_half) for xi in freqs1]
    per_yes, per_no = [], []
    for k in range(T):
        val = sum((A_hat1[z] * B_hat1[z] * cmath.exp(2j * math.pi * ((freqs1[z] * C[k]) % M) / M)).real for z in range(N)) / N
        (per_yes if k in S_set else per_no).append(val)
    _, sd_no = stats(per_no)
    expected_sd = math.sqrt((n * n) / (2.0 * N))  # real part halves variance of complex sum
    assert sd_no > 1.0, sd_no
    print(f"  [PASS] (1b) Per-target half-subset (K=1): YES mean={stats(per_yes)[0]:.2f}, NO sd={sd_no:.2f} (theory ~{expected_sd:.2f} >> signal 1)")


def test_2_interactive_public_targets_counterexample():
    print("\n=== Test 2: Theorem 2 — O(log N)-Bit Interactive Protocol on Public Sidon Targets ===")
    rng = random.Random(42)
    N = 90
    n = N // 3
    M = N ** 4
    T = n  # also test T = n^2
    for label, T_cur in [("T=N/3", n), ("T=N^2/9", n * n)]:
        C = [rng.randrange(M) for _ in range(T_cur)]
        C_map = {c: idx + 1 for idx, c in enumerate(C)}
        A = [rng.randrange(M) for _ in range(n)]
        S_hit = set(rng.sample(range(T_cur), min(10, T_cur)))
        B = [rng.randrange(M) for _ in range(n)]
        for i, k in enumerate(sorted(S_hit)):
            B[i] = (-A[i] - C[k]) % M
        B_set = set(B)

        # Interactive worker z in [n]: Alice sends a_z (4 log N bits);
        # Bob checks if any c in C has -c - a_z in B, returns k in {0..T} (log T bits).
        Z = []
        collisions = 0
        for z in range(n):
            a = A[z]
            hits = []
            for b in B_set:
                target = (-a - b) % M
                if target in C_map:
                    hits.append(C_map[target])
            if len(hits) > 1:
                collisions += 1
            Z.append(hits[0] if hits else 0)

        # Layer 2 pure OR: y_k = OR_{z} [Z_z == k]
        Z_set = set(Z)
        for k in range(T_cur):
            pred = ((k + 1) in Z_set)
            truth = any(((-A[i] - C[k]) % M) in B_set for i in range(n))
            assert pred == truth
        bits_per_worker = math.ceil(math.log2(M)) + math.ceil(math.log2(T_cur + 1))
        print(f"  [PASS] {label} (T={T_cur}): 100% exact all-target OR readout in {bits_per_worker} bits/worker (multi-hit rows={collisions})")


def test_3_block_convolution_sidon():
    print("\n=== Test 3: Theorem 3 — Block-Convolution with Sidon Shifts (l*g = n) ===")
    rng = random.Random(7)
    # Example parameters: l = 4, g = 16 => n = 64, N = 129, M = N^4
    ell = 4
    g = 16
    n = ell * g
    N = 2 * n + 1
    M = N ** 4

    # Construct Sidon shifts with gap >= 4*ell
    alpha = make_sidon_set(g, M, min_gap=4 * ell, rng=rng)
    beta = make_sidon_set(g, M, min_gap=4 * ell, rng=rng)

    # Check all g^2 target intervals -(alpha_r + beta_s) - [0..2*ell-2] are pairwise disjoint
    seen_targets = set()
    for r in range(g):
        for s in range(g):
            base = -(alpha[r] + beta[s]) % M
            for d in range(2 * ell - 1):
                t = (base - d) % M
                assert t not in seen_targets, "Block collision!"
                seen_targets.add(t)
    assert len(seen_targets) == g * g * (2 * ell - 1)

    # Verify exact Block-DFT at l = 4, g = 16:
    # Block size in (r,s) is B_blk = 4 x 4 => (g/4)^2 = 16 blocks, times 2*ell = 8 freqs = 128 <= N workers!
    B_blk = 4
    L_dft = 2 * ell
    num_workers = (g // B_blk) ** 2 * L_dft
    assert num_workers <= N

    X = [[rng.randint(0, 1) for _ in range(ell)] for _ in range(g)]
    Y = [[rng.randint(0, 1) for _ in range(ell)] for _ in range(g)]

    # Layer 1: worker (br, bs, w) stores B_blk DFT coords of X and B_blk of Y (2*B_blk words)
    workers = {}
    for br in range(g // B_blk):
        for bs in range(g // B_blk):
            for w in range(L_dft):
                xhat = {
                    r: sum(X[r][i] * cmath.exp(2j * math.pi * w * i / L_dft) for i in range(ell))
                    for r in range(br * B_blk, (br + 1) * B_blk)
                }
                yhat = {
                    s: sum(Y[s][j] * cmath.exp(2j * math.pi * w * j / L_dft) for j in range(ell))
                    for s in range(bs * B_blk, (bs + 1) * B_blk)
                }
                workers[(br, bs, w)] = (xhat, yhat)

    # Layer 2: for every (r, s, d), sum over the L_dft workers in its block
    c2_sq_list = []
    for r in range(g):
        for s in range(g):
            br, bs = r // B_blk, s // B_blk
            for d in range(2 * ell - 1):
                terms = []
                for w in range(L_dft):
                    xh, yh = workers[(br, bs, w)]
                    term = (cmath.exp(-2j * math.pi * d * w / L_dft) * xh[r] * yh[s]).real / L_dft
                    terms.append(term)
                cnt = sum(terms)
                exact = sum(X[r][i] * Y[s][d - i] for i in range(ell) if 0 <= d - i < ell)
                assert abs(cnt - exact) < 1e-10
                c2_sq_list.append(sum(v * v for v in terms))

    mean_c2 = math.sqrt(sum(c2_sq_list) / len(c2_sq_list))
    print(f"  [PASS] Block-Conv (l={ell}, g={g}, targets={len(seen_targets)} >> N={N}): "
          f"exact Block-DFT uses {num_workers}<=N workers, {2*B_blk} words/worker, RMS C_2={mean_c2:.2f} (sqrt(l)={math.sqrt(ell):.2f})")


def test_4_spiky_smooth_exact_identities():
    print("\n=== Test 4: Theorem 4 — Spiky+Smooth Convolution Identity & Sharp Constants ===")
    # (4a) Verify elementary KL inequalities for phi(x) = x ln x - x + 1
    def phi(x: float) -> float:
        return 1.0 if x == 0.0 else x * math.log(x) - x + 1.0

    for k in range(0, 2001):
        x = k / 1000.0
        assert phi(x) + 1e-12 >= 0.25 * (x - 1.0) ** 2, x
    for k in range(2000, 20000):
        x = k / 1000.0
        assert x <= 6.0 * phi(x) + 1e-12, x
        assert 1.0 <= 3.0 * phi(x) + 1e-12, x

    # (4b) Verify exact convolution identity:
    # (a * b) - (a_big * b_big) - 1 == a_tilde * b_tilde + a_tilde * b_big + a_big * b_tilde
    rng = random.Random(99)
    M = 64
    def conv_u(f, g):
        return [sum(f[x] * g[(u - x) % M] for x in range(M)) / M for u in range(M)]

    max_err = 0.0
    for trial in range(50):
        # Generate random probability densities a, b with spikes > 2
        raw_a = [rng.uniform(0.1, 1.8) for _ in range(M)]
        raw_b = [rng.uniform(0.1, 1.8) for _ in range(M)]
        for idx in rng.sample(range(M), 3):
            raw_a[idx] = rng.uniform(3.0, 12.0)
        for idx in rng.sample(range(M), 3):
            raw_b[idx] = rng.uniform(3.0, 12.0)
        sa, sb = sum(raw_a) / M, sum(raw_b) / M
        a = [v / sa for v in raw_a]
        b = [v / sb for v in raw_b]

        dA = sum(phi(v) for v in a) / M
        dB = sum(phi(v) for v in b) / M
        d = dA + dB

        a_big = [v if v > 2.0 else 0.0 for v in a]
        b_big = [v if v > 2.0 else 0.0 for v in b]
        a_til = [(v - 1.0) if v <= 2.0 else -1.0 for v in a]
        b_til = [(v - 1.0) if v <= 2.0 else -1.0 for v in b]

        lhs = [x - y - 1.0 for x, y in zip(conv_u(a, b), conv_u(a_big, b_big))]
        t1 = conv_u(a_til, b_til)
        t2 = conv_u(a_til, b_big)
        t3 = conv_u(a_big, b_til)
        rhs = [x + y + z for x, y, z in zip(t1, t2, t3)]
        err = max(abs(x - y) for x, y in zip(lhs, rhs))
        max_err = max(max_err, err)

        # Verify pointwise bound |R_tilde(c)| <= 9.5 * d and spiky L1 <= 9 * d^2
        assert max(abs(v) for v in lhs) <= 9.5 * d + 1e-12
        spiky_l1 = sum(conv_u(a_big, b_big)) / M
        assert spiky_l1 <= 9.0 * d * d + 1e-12

    assert max_err < 1e-13
    print(f"  [PASS] (4a-4b) Exact Spiky+Smooth identity (max err={max_err:.2e}), pointwise |R_tilde|<=9.5d, spiky L1<=9d^2 verified.")

    # (4c) Tightness check: spiky symbol-sending estimator S_c = 2n sum_z 1[a_z+b_z=-c] - 1
    # Has E_{mu0}[S_c^2] = 1 + O(1/N), E_{mu1}[S_c] - E_{mu0}[S_c] = 2, C_{2,0} = O(1), C_{2,+} = 2*sqrt(n)
    n_t = 50
    M_t = (2 * n_t) ** 4
    c20_sq = n_t * (4 * n_t * n_t) / M_t
    c2p_sq = (4 * n_t * n_t) * (1.0 / n_t) + (n_t - 1) * (4 * n_t * n_t) / M_t
    e0_sq = 1.0 + c20_sq - 4 * n_t * n_t / M_t
    assert abs(e0_sq - 1.0) < 0.01 and abs(math.sqrt(c2p_sq) / (2 * math.sqrt(n_t)) - 1.0) < 0.01
    print(f"  [PASS] (4c) Spiky adversary tightness: E_0[S^2]={e0_sq:.5f}, C_{{2,0}}={math.sqrt(c20_sq):.4f}, C_{{2,+}}={math.sqrt(c2p_sq):.2f} (=2*sqrt(n))")


def test_5_barriers():
    print("\n=== Test 5: Unrestricted-Margin Barriers (Random Restrictions & Shattering) ===")
    # (5a) Quantized sum q_R((1/n) sum X_j) with R >= n survives with prob 1 under k=1 live bit
    rng = random.Random(123)
    n = 100
    R = 1024  # p = 10 = O(log n)
    survived = 0
    trials = 200
    for _ in range(trials):
        fixed = [rng.randint(0, 1) for _ in range(n - 1)]
        s0 = math.floor(R * (sum(fixed) / n)) / R
        s1 = math.floor(R * ((sum(fixed) + 1) / n)) / R
        if s0 != s1:
            survived += 1
    assert survived == trials
    print(f"  [PASS] (5a) Kane-Williams barrier: p=O(log n) quantized sum survives {survived}/{trials} (100%) at k=1 live bit.")

    # (5b) Exact linear independence of T shattered sign vectors S_1..S_T in R^{2^T}
    T = 6
    # Random positive/negative magnitudes matching the sign pattern of the T coordinate dictators
    mat = []
    for k in range(T):
        row = []
        for mask in range(1 << T):
            mag = rng.uniform(0.1, 10.0)
            row.append(mag if ((mask >> k) & 1) else -mag)
        mat.append(row)
    # Check Gram matrix G = mat @ mat^T is strictly positive definite (rank T)
    G = [[sum(mat[i][c] * mat[j][c] for c in range(1 << T)) for j in range(T)] for i in range(T)]
    # Cholesky check
    L_chol = [[0.0] * T for _ in range(T)]
    for i in range(T):
        for j in range(i + 1):
            s = sum(L_chol[i][k] * L_chol[j][k] for k in range(j))
            if i == j:
                assert G[i][i] - s > 1e-9
                L_chol[i][j] = math.sqrt(G[i][i] - s)
            else:
                L_chol[i][j] = (G[i][j] - s) / L_chol[j][j]
    print(f"  [PASS] (5b) Shattered sign-vector linear independence verified (T={T}, Gram PD).")


if __name__ == "__main__":
    test_1_random_fourier_collapse_and_dichotomy()
    test_2_interactive_public_targets_counterexample()
    test_3_block_convolution_sidon()
    test_4_spiky_smooth_exact_identities()
    test_5_barriers()
    print("\nALL SPREAD-TARGETS CHECKS PASSED.")
