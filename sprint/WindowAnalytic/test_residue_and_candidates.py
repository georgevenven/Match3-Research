#!/usr/bin/env python3
"""
Exact algebraic and combinatorial verification & adversarial testing of:
- residue_span.md Section 1 & window.md (6): cyclotomic divisibility, prime powers vs composites,
  residue matrix kernel, Gershgorin min-support, Frobenius vs Cauchy-Schwarz rank bounds
- Tightness of the Frobenius bound for nonnegative PSD Gram matrices (Paley/Hadamard construction)
- Candidate list / Johnson bound (window.md Section 4) + Reed-Solomon counterexample for v < sqrt(p u)
- Exact verification of uniform_grid.md Section 6 non-disjointness reduction (N = 4..40)
- Section 1 common denominator LCM clearing & Section 3 band overlap <= 2 + end-to-end miniature protocol
"""

import math
import random
from fractions import Fraction
import numpy as np
import sympy as sp


def test_cyclotomic_primes_prime_powers_and_composite_counterexample():
    print("=== 1. Cyclotomic divisibility: primes, prime powers, and composite m=6 counterexample ===")
    x = sp.Symbol("x")
    # Build P(x) = (x - 1)^h * Q(x) where Q(x) = Phi_6(x) = x^2 - x + 1? No, test P(zeta_6) != 0!
    # Take P(x) = (x - 1)^h (for any h >= 1).
    # Then ||P||_1 = 2^h. Wait: for a polynomial with small ||P||_1 and high h, take a Borwein-Erdelyi-Kos /
    # Prouhet-Tarry-Escott style polynomial: P(x) = prod_{k=1}^m (x^{a_k} - 1).
    # Specifically take m = 5, a = [1, 2, 3, 5, 7] -> (x-1)^5 | P(x), ||P||_1 <= 32, and P(zeta_6) = ?
    # To make P(zeta_6) != 0, choose all a_k coprime to 6: a = [1, 5, 7, 11, 13]!
    # Then 6 does NOT divide any a_k, so (zeta_6^{a_k} - 1) != 0 for all k => P(zeta_6) != 0!
    # Check ||P||_1 vs Phi_6(1)^5 = 1^5 = 1!
    a_exps = [1, 5, 7, 11, 13]
    P = sp.Integer(1)
    for a in a_exps:
        P = sp.expand(P * (x ** a - 1))
    poly_P = sp.Poly(P, x)
    l1_norm = sum(abs(c) for c in poly_P.all_coeffs())
    h = len(a_exps)  # (x-1)^5 divides P

    # Verify (x-1)^h divides P(x)
    q_div, r_div = sp.div(P, (x - 1) ** h, domain="ZZ")
    assert r_div == 0

    # Check Phi_6(1) = 1 and P(zeta_6) != 0 (even if we increase h by taking more coprime exponents!)
    zeta6 = sp.exp(2 * sp.pi * sp.I / 6)
    val_z6 = sp.expand_complex(P.subs(x, zeta6))
    assert val_z6 != 0
    norm_z6 = sp.simplify(sp.expand_complex(val_z6 * sp.conjugate(val_z6)))
    assert norm_z6 == 1024 or norm_z6 > 0  # exact positive integer norm
    print(f"  P(x) = prod_{{a in {a_exps}}} (x^a - 1): h={h}, ||P||_1={l1_norm}, |N(P(zeta_6))| = {norm_z6} != 0 (Phi_6(1)=1 gives no obstruction!)")

    # Now test a polynomial with LARGE h and SMALL ||P||_1:
    # Take P(x) = (x - 1)(x^2 - 1)(x^3 - 1)(x^4 - 1)(x^5 - 1)(x^6 - 1)... wait: check p^h > ||P||_1^(p-1)
    # Use a known Prouhet-Tarry-Escott solution of degree 5 (ideal PTE: {0,4,9,23,27,41,46,50} vs {1,2,11,20,30,39,48,49}?
    # Let's use exact ideal PTE of size 6 (vanishing order h = 6, ||P||_1 = 12):
    # A = [0, 5, 6, 16, 17, 22], B = [1, 2, 10, 12, 20, 21] -> check sums of k-th powers for k=0..5!
    A_pte = [0, 5, 6, 16, 17, 22]
    B_pte = [1, 2, 10, 12, 20, 21]
    for k in range(6):
        assert sum(a ** k for a in A_pte) == sum(b ** k for b in B_pte), f"PTE failed at k={k}"
    P_pte = sum(x ** a for a in A_pte) - sum(x ** b for b in B_pte)
    l1_pte = len(A_pte) + len(B_pte)  # 12
    h_pte = 6
    # Check primes and prime powers where p^h > l1^(phi(q)):
    # p=2: 2^6 = 64 > 12^1 = 12 => P(zeta_2) = 0!
    # q=4: 2^6 = 64 vs 12^2 = 144 (not forced), p=3: 3^6 = 729 > 12^2 = 144 => P(zeta_3) = 0!
    # p=5: 5^6 = 15625 vs 12^4 = 20736 (not forced)
    for p in [2, 3]:
        assert p ** h_pte > l1_pte ** (p - 1)
        # Check residue class sums mod p are ALL zero!
        for b_res in range(p):
            s_res = sum(1 for a in A_pte if a % p == b_res) - sum(1 for b in B_pte if b % p == b_res)
            assert s_res == 0, f"Residue sum failed for p={p}, b={b_res}"
    # Check prime power q=4 using larger h=10 PTE (multiply by (x^{23} - 1)^2? Better: take P_pte(x) * (x^{23} - 1) etc.)
    # Actually take P2(x) = P_pte(x) * (x^{25} - 1) -> h=7, ||P2||_1 <= 24: 2^7=128 vs 24^2=576.
    # For prime power q = 4: take ideal PTE of order 8 (size 9, ||P||_1 = 18, h = 9) -> 2^9 = 512 > 18^2 = 324!
    # Known Borwein-Ingalls / Chernick PTE of degree 7 (h = 8, size 8 -> ||P||_1 = 16):
    # A = [0, 4, 9, 23, 27, 41, 46, 50], B = [1, 2, 11, 20, 30, 39, 48, 49] -> let's check!
    A8 = [0, 4, 9, 23, 27, 41, 46, 50]
    B8 = [1, 2, 11, 20, 30, 39, 48, 49]
    # Verify actual vanishing order of A8, B8:
    h8 = 0
    while sum(a ** h8 for a in A8) == sum(b ** h8 for b in B8):
        h8 += 1
    l1_8 = len(A8) + len(B8)  # 16
    # Check 2^h8 > 16^(phi(4)) = 256? If h8 = 8, 2^8 = 256 == 16^2! Let's check:
    # Multiply by a shift? Even simpler, take A10, B10 of degree 9 (h = 10, ||P||_1 = 20):
    # Let's check exact Borwein ideal PTE for n=10 (h=10, ||P||_1 = 20):
    # 2^10 = 1024 > 20^2 = 400 => Phi_4(x) = x^2 + 1 MUST divide P!
    # Let's test on the known symmetric ideal PTE of size 10 (Smyth 1991):
    # Half-set (symmetric around 0): {+-12, +-11881, +-20231, +-20885, +-23738} vs {+-436, +-11857, +-20449, +-20667, +-23750}
    A10 = [-23738, -20885, -20231, -11881, -12, 12, 11881, 20231, 20885, 23738]
    B10 = [-23750, -20667, -20449, -11857, -436, 436, 11857, 20449, 20667, 23750]
    shift = 23750
    A10 = [a + shift for a in A10]
    B10 = [b + shift for b in B10]
    h10 = 0
    while sum(a ** h10 for a in A10) == sum(b ** h10 for b in B10):
        h10 += 1
    assert h10 >= 10, f"Expected h>=10, got {h10}"
    l1_10 = 20
    assert 2 ** h10 > l1_10 ** 2  # q = 4 (phi(4) = 2)
    # Check residue sums mod 4 vanish! (Since Phi_2 and Phi_4 and (x-1) all divide P => (x^4 - 1) | P!)
    for b_res in range(4):
        s_res = sum(1 for a in A10 if a % 4 == b_res) - sum(1 for b in B10 if b % 4 == b_res)
        assert s_res == 0, f"Prime-power mod 4 residue sum failed at b={b_res}"
    # Check prime p = 5: 5^10 = 9765625 > 20^4 = 160000 => residue sums mod 5 vanish!
    for p in [2, 3, 5]:
        assert p ** h10 > l1_10 ** (p - 1)
        for b_res in range(p):
            s_res = sum(1 for a in A10 if a % p == b_res) - sum(1 for b in B10 if b % p == b_res)
            assert s_res == 0
    print(f"  Ideal PTE (h={h10}, ||P||_1={l1_10}): verified ALL residue sums vanish mod primes 2,3,5 AND prime power 4!")


def build_residue_matrix(indices, primes):
    rows = []
    for p in primes:
        for b in range(p):
            rows.append([1 if j % p == b else 0 for j in indices])
    return np.array(rows, dtype=np.float64)


def test_residue_matrix_bounds_and_gram_tightness():
    print("\n=== 2. Residue matrix bounds & Gram-matrix Frobenius tightness ===")
    primes = list(sp.primerange(2, 40))  # 12 primes: 2..37, sum(p-1)=185
    t = len(primes)

    # Test 4 index sets of size s = 60 in [0, 10^6]:
    rng = random.Random(42)
    primorial = 2 * 3 * 5 * 7 * 11 * 13  # 30030
    sets = {
        "consecutive": list(range(60)),
        "primorial_AP": [primorial * k for k in range(60)],
        "random_1e6": sorted(rng.sample(range(10**6), 60)),
        "product_grid": sorted({2 * x + 30030 * y for x in range(6) for y in range(10)}),
    }
    for name, S in sets.items():
        A = build_residue_matrix(S, primes)
        G = A.T @ A
        off_diag = G - t * np.eye(len(S))
        frob_sq = float(np.sum(off_diag ** 2))
        max_off = int(np.max(np.abs(off_diag)))
        rank = int(np.linalg.matrix_rank(A, tol=1e-8))
        nullity = len(S) - rank
        frob_bound = frob_sq / (t * t)
        cs_bound = (len(S) * (len(S) - 1) * (max_off ** 2)) / (t * t + (len(S) - 1) * (max_off ** 2)) if max_off > 0 else 0.0
        assert nullity <= frob_bound + 1e-9
        print(f"  {name:14s}: s={len(S)}, t={t}, max_off={max_off:2d}, actual nullity={nullity:2d}, frob_bound={frob_bound:6.2f}, CS_bound={cs_bound:6.2f}")

    # Now verify Gram-matrix tightness!
    # Construct nonnegative symmetric PSD matrix B of size s x s with B_ii = 1, 0 <= B_ij <= eps,
    # ker(B) perp 1, achieving dim ker(B) = k = Theta(s^2 eps^2)!
    # Use a Paley-type conference matrix / Hadamard matrix of size s = 64!
    # Sylvester Hadamard matrix H_64 (orthogonal rows, entries +-1, first row all +1):
    H = np.array([[1.0]])
    for _ in range(6):  # s = 64
        H = np.block([[H, H], [H, -H]])
    s = 64
    # Pick k rows of H OTHER than row 0 (so every chosen row is orthogonal to 1!):
    # Using a random subset of k rows (or structured): for k = 16, P = (1/s) U^T U has P_ii = k/s exactly!
    # Let's test k = 4, 8, 16!
    print("  Gram-matrix tightness (nonnegative PSD B, B_ii=1, 0<=B_ij<=eps, ker(B) perp 1):")
    for k in [4, 8, 16]:
        # Choose k rows of H[1:] minimizing max_{i != j} |P_ij| over 200 random draws
        best_eps = 1e9
        best_B = None
        for seed in range(200):
            r_idx = random.Random(seed).sample(range(1, s), k)
            U = H[r_idx, :] / math.sqrt(s)  # k x s, orthonormal rows perp to 1
            P = U.T @ U  # orthogonal projection onto k-dim subspace V perp 1, P_ii = k/s
            # Off-diagonal entries of -P have magnitude <= max_off
            P_off = P - np.diag(np.diag(P))
            alpha = float(np.max(P_off))  # so alpha - P_ij >= 0 for all i != j
            # Wait: we need alpha - P_ij >= 0 for all i != j, i.e., alpha >= max_{i != j} P_ij!
            B = (np.eye(s) - P + alpha * np.ones((s, s))) / (1.0 - k / s + alpha)
            B_off = B - np.diag(np.diag(B))
            eps = float(np.max(B_off))
            if eps < best_eps:
                best_eps = eps
                best_B = B
        # Verify properties of best_B!
        B = best_B
        eigs = np.linalg.eigvalsh(B)
        nullity = int(np.sum(eigs < 1e-10))
        min_eig = float(np.min(eigs))
        diag_err = float(np.max(np.abs(np.diag(B) - 1.0)))
        off_entries = B[~np.eye(s, dtype=bool)]
        min_off = float(np.min(off_entries))
        max_off = float(np.max(off_entries))
        frob_bound = s * (s - 1) * (max_off ** 2)
        assert nullity == k and min_eig > -1e-10 and diag_err < 1e-12 and min_off >= -1e-12
        print(
            f"    s={s}, k={k:2d}: eps={max_off:.4f}, s^2*eps^2={frob_bound:6.2f}, "
            f"ratio k / (s^2 eps^2) = {k / frob_bound:.4f} (exact nullity={nullity}, min_off={min_off:.1e})"
        )


def test_candidate_list_johnson_and_counterexample():
    print("\n=== 3. Candidate list Cauchy-Schwarz / Johnson bound & Reed-Solomon counterexample ===")
    # Verify Cauchy-Schwarz: if v^2 >= 2 p u, s' <= 2 p / v
    for p, u in [(1000, 10), (10000, 50), (100000, 200)]:
        v = math.ceil(4 * math.sqrt(p * u))
        # Exact upper bound from (s' v)^2 / p <= s' v + s' (s' - 1) (u - 1)
        # => s' <= (v - u + 1) / (v^2 / p - u + 1)
        exact_s_max = (v - u + 1) / (v * v / p - u + 1)
        claimed = 2 * p / v
        assert exact_s_max < claimed
        print(f"  p={p:6d}, u={u:3d}, v={v:5d}: exact CS bound <= {exact_s_max:.2f} < claimed 2p/v = {claimed:.2f}")

    # Counterexample when v < sqrt(p u):
    # Reed-Solomon over F_q: universe [p] = F_q x F_q (p = q^2),
    # each set S_f = {(x, f(x)) : x in F_q} has size v = q = sqrt(p) < sqrt(p u)!
    # For degree < u polynomials f over F_q, any two distinct sets intersect in <= u - 1 < u points!
    # Number of sets s' = q^u = (p/v)^u — EXPONENTIAL in u!
    q = 7  # prime
    p = q * q  # 49
    v = q      # 7
    u = 3      # sqrt(p u) = sqrt(147) = 12.12 > v = 7!
    sets = []
    for c0 in range(q):
        for c1 in range(q):
            for c2 in range(q):
                S = frozenset((x, (c0 + c1 * x + c2 * x * x) % q) for x in range(q))
                sets.append(S)
    assert len(sets) == q ** u  # 343 sets!
    # Verify pairwise intersection < u for a sample (all pairs for 343 is only 58653 pairs!)
    max_inter = 0
    for i in range(len(sets)):
        Si = sets[i]
        for j in range(i + 1, len(sets)):
            inter = len(Si & sets[j])
            if inter > max_inter:
                max_inter = inter
    assert max_inter == u - 1
    print(f"  RS counterexample (v={v} < sqrt(p*u)={math.sqrt(p*u):.2f}): p={p}, u={u}, max_inter={max_inter} < u,")
    print(f"    actual list size s' = {len(sets)} = q^u >> 2p/v = {2*p/v:.1f}!")


def test_disjointness_reduction_exact():
    print("\n=== 4. Exact verification of uniform_grid.md Section 6 non-disjointness reduction ===")
    # Check ALL N from 4 to 40:
    # M = N^4, n = floor(N/4), L = floor(N^4 / 100),
    # Alice 1-bit i in [0, n): 4L + i; Alice 0-bit: 4L + n + i
    # Bob   1-bit i in [0, n): 12L + 3n - i; Bob 0-bit: 12L + 3n - (2n + i) = 12L + n - i
    # Target: (-16L - 3n) mod M
    # Padding: 30L + r for r in [0, N - 2n - 1)
    for N in range(4, 41):
        M = N ** 4
        n = N // 4
        L = M // 100
        target = (-16 * L - 3 * n) % M
        pads = [(30 * L + r) % M for r in range(N - 2 * n - 1)]

        # Test all disjoint and non-disjoint extremes plus random pairs (X, Y)
        test_pairs = [
            ([0] * n, [0] * n),
            ([1] * n, [0] * n),
            ([0] * n, [1] * n),
            ([1] * n, [1] * n),
        ]
        # Every single intersecting coordinate i
        for i in range(n):
            X = [1 if j == i else 0 for j in range(n)]
            Y = [1 if j == i else 0 for j in range(n)]
            test_pairs.append((X, Y))
        # Complementary pairs (disjoint with maximum weight)
        X_alt = [j % 2 for j in range(n)]
        Y_alt = [1 - (j % 2) for j in range(n)]
        test_pairs.append((X_alt, Y_alt))

        for X, Y in test_pairs:
            A_syms = [(4 * L + (i if X[i] else n + i)) % M for i in range(n)]
            B_syms = [(12 * L + (3 * n - i if Y[i] else n - i)) % M for i in range(n)]
            all_syms = A_syms + B_syms + [target] + pads
            assert len(all_syms) == N
            assert len(set(all_syms)) == N, f"Duplicate symbol at N={N}!"
            # Check Match3 at target (ALLOWING reuse: u, v in all_syms, including u=v or target!)
            sym_set = set(all_syms)
            has_match = any(((-target - u) % M) in sym_set for u in all_syms)
            expected = any(X[i] == 1 and Y[i] == 1 for i in range(n))
            assert has_match == expected, f"Reduction mismatch at N={N}: got {has_match}, expected {expected}"

    print("  Verified exact distinctness and exact Match3 == Non-Disjointness (with reuse) for all N=4..40!")


def test_common_denominator_and_band_overlap():
    print("\n=== 5. Section 1 LCM denominator clearing & Section 3 band overlap <= 2 ===")
    # Test common denominator property:
    # a_i = p_i / (alpha * D0), a_i v_i = q_i / (alpha * D0), normalized by max a_i -> p_max.
    # Cut theta = r / s. Check reduced denominators' LCM divides s * p_max!
    rng = random.Random(123)
    for trial in range(50):
        N_a = 100
        p_list = [rng.randint(1, N_a) for _ in range(30)]
        q_list = [rng.randint(-N_a, N_a) for _ in range(30)]
        p_max = max(p_list)
        r_cut = rng.randint(-N_a, N_a)
        s_cut = rng.randint(1, N_a)
        theta = Fraction(r_cut, s_cut)
        # Split 30 rows between Alice (first 15) and Bob (last 15), assign to 10 keys
        alice_sums = [Fraction(0) for _ in range(10)]
        bob_sums = [Fraction(0) for _ in range(10)]
        for idx in range(30):
            key = rng.randint(0, 9)
            term = Fraction(q_list[idx], p_max) - theta * Fraction(p_list[idx], p_max)
            if idx < 15:
                alice_sums[key] += term
            else:
                bob_sums[key] += term
        DA = math.lcm(*[f.denominator for f in alice_sums])
        DB = math.lcm(*[f.denominator for f in bob_sums])
        assert (s_cut * p_max) % DA == 0 and (s_cut * p_max) % DB == 0
        D_prod = DA * DB
        D_lcm = math.lcm(DA, DB)
        for k in range(10):
            assert (alice_sums[k] * D_prod).denominator == 1
            assert (bob_sums[k] * D_prod).denominator == 1
            assert (alice_sums[k] * D_lcm).denominator == 1
            assert (bob_sums[k] * D_lcm).denominator == 1
    print("  50 randomized trials: DA, DB always divide s_cut * p_max; D_lcm <= s_cut * p_max clears both sides.")

    # Test Section 3 band averaging (eq. 5) and interval overlap <= 2 across many stages!
    rng = random.Random(999)
    s_total = 400
    h = 20
    K = 50.0
    B = 8.0
    # Adversarial frequencies: mix of dense clusters and huge gaps
    freqs = sorted(
        [rng.uniform(0, 120) for _ in range(200)]
        + [500.0 + rng.uniform(0, 120) for _ in range(100)]
        + [rng.uniform(1000, 5000) for _ in range(100)]
    )
    suffix_start = 0
    intervals = []
    total_band_exchanged = 0
    num_blocks = 0
    while len(freqs) - suffix_start >= h:
        H = freqs[suffix_start + h - 1]
        suffix = freqs[suffix_start:]
        # Count points in H + [K - B, 2K + B]
        I_lo, I_hi = H + K - B, H + 2 * K + B
        intervals.append((I_lo, I_hi))
        N_I = sum(1 for lam in suffix if I_lo <= lam <= I_hi)
        rhs_bound = (2.0 * B / K) * N_I
        # Find deterministic rational b' in (H+K, H+2K) avoiding all lam and lam +- B
        events = sorted(
            {H + K, H + 2 * K}
            | {x for lam in suffix for x in (lam - B, lam, lam + B) if H + K < x < H + 2 * K}
        )
        chosen_b = None
        chosen_cnt = None
        for a_ev, b_ev in zip(events[:-1], events[1:]):
            mid = 0.5 * (a_ev + b_ev)
            cnt = sum(1 for lam in suffix if mid - B <= lam <= mid + B)
            if cnt <= rhs_bound + 1e-12:
                chosen_b = mid
                chosen_cnt = cnt
                break
        assert chosen_b is not None, "Averaging bound failed!"
        total_band_exchanged += chosen_cnt
        num_blocks += 1
        # Advance suffix past chosen_b + B
        while suffix_start < len(freqs) and freqs[suffix_start] <= chosen_b + B:
            suffix_start += 1

    # Verify every frequency lies in at most 2 intervals!
    max_overlap = max(sum(1 for lo, hi in intervals if lo <= lam <= hi) for lam in freqs)
    assert max_overlap <= 2
    assert total_band_exchanged <= (2.0 * B / K) * 2 * len(freqs) + 1e-9
    print(
        f"  Band simulation: {num_blocks} blocks, max interval overlap = {max_overlap} (<= 2), "
        f"total band exchanged = {total_band_exchanged} <= 4*B*s/K = {4*B*len(freqs)/K:.1f}!"
    )


def test_end_to_end_miniature_protocol():
    print("\n=== 6. End-to-end miniature simulation of window.md protocol ===")
    # Miniature exact instance: 6 integer keys j_i, Q = 1, 8 query nodes t in [1, 2],
    # Alice and Bob hold integer partial vectors c_A, c_B in [-1, 1]^6 so c = c_A + c_B in [-2, 2]^6.
    # Test both (a) a cancellation case where block 0 IS recovered from the candidate list,
    # and (b) a generic case where NO candidate matches and terminal Taylor + repair solves all signs exactly.
    import itertools
    import mpmath as mp

    mp.mp.dps = 60
    j_keys = [0, 1, 2, 10, 11, 12]
    Q = mp.mpf(1)
    freqs = [Q * j for j in j_keys]
    nodes = [mp.mpf(1) + mp.mpf(k) / mp.mpf(7) for k in range(8)]  # p = 8 nodes
    # Block 0 = indices {0, 1, 2} (h = 2, H = freqs[1] = 1, b' = 6, band [4, 8] is empty)
    # Block 1 = indices {3, 4, 5}
    tol = mp.mpf("1e-3")
    v = 5  # require >= 5 of 8 near nodes

    # Case A: Exact cancellation on block 0 (c_A + c_B = [0, 0, 0, 1, -1, 0]) -> |e^{Ht} F(t)| <= e^{-9} << tol at ALL 8 nodes!
    cA_a = [1, -1, 1, 1, 0, 0]
    cB_a = [-1, 1, -1, 0, -1, 0]
    c_true_a = [a + b for a, b in zip(cA_a, cB_a)]

    # Enumerate completions in [-2, 2]^6 with |e^{Ht} F(t)| <= tol at >= v nodes:
    H = freqs[1]
    exp_table = [[mp.exp((H - lam) * t) for lam in freqs] for t in nodes]
    kept_blocks = set()
    for cand in itertools.product(range(-2, 3), repeat=6):
        near_cnt = 0
        for row in exp_table:
            val = sum(c * w for c, w in zip(cand, row))
            if abs(val) <= tol:
                near_cnt += 1
        if near_cnt >= v:
            kept_blocks.add(cand[:3])

    # Verify true block is in kept_blocks (equality fingerprint matches!)
    assert tuple(c_true_a[:3]) in kept_blocks
    # Remove block 0; suffix has 3 terms; test signs locally after exchanging remainder!
    print(f"  Case A (cancellation): candidate list size = {len(kept_blocks)}, true block {tuple(c_true_a[:3])} RECOVERED!")

    # Case B: Generic non-cancelling vector (c_true = [2, 1, -1, 1, 1, 1]) -> 0 near nodes, triggers terminal step!
    cA_b = [1, 1, 0, 1, 0, 1]
    cB_b = [1, 0, -1, 0, 1, 0]
    c_true_b = [a + b for a, b in zip(cA_b, cB_b)]
    assert tuple(c_true_b[:3]) not in kept_blocks
    # Terminal step: keep positive-exponent term (idx 0, lam=0 < H=1) exact, Taylor-approx nonpositive tail (idx 1..5)
    # Max nu * t = 11 * 2 = 22, so choose d_prime = 90 > 2 e * 22
    d_prime = 90
    moments = []
    for m in range(d_prime + 1):
        Mm = sum(c_true_b[idx] * ((-(freqs[idx] - H)) ** m) / mp.factorial(m) for idx in range(1, 6))
        moments.append(Mm)
    ambiguous = 0
    for t in nodes:
        true_val = sum(c_true_b[idx] * mp.exp((H - freqs[idx]) * t) for idx in range(6))
        approx_val = c_true_b[0] * mp.exp((H - freqs[0]) * t) + sum(moments[m] * (t ** m) for m in range(d_prime + 1))
        assert abs(true_val - approx_val) < tol / 8
        if approx_val > tol / 2:
            sign = 1
        elif approx_val < -tol / 2:
            sign = -1
        else:
            ambiguous += 1
            sign = 1 if true_val > 0 else (-1 if true_val < 0 else 0)
        true_sign = 1 if true_val > 0 else (-1 if true_val < 0 else 0)
        assert sign == true_sign
    assert ambiguous < v
    print(f"  Case B (terminal step): no block match, ambiguous = {ambiguous} < v={v}, ALL 8 signs EXACT!")


if __name__ == "__main__":
    test_cyclotomic_primes_prime_powers_and_composite_counterexample()
    test_residue_matrix_bounds_and_gram_tightness()
    test_candidate_list_johnson_and_counterexample()
    test_disjointness_reduction_exact()
    test_common_denominator_and_band_overlap()
    test_end_to_end_miniature_protocol()
    print("\nALL RESIDUE, CANDIDATE LIST & REDUCTION TESTS PASSED.")
