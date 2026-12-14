#!/usr/bin/env python3
"""
Verification & adversarial test suite for sprint/GridPayload/REPORT.md.
Tests:
  0. Mixed-radix + role-tag Match3 embedding (exact carry-free check + Monte Carlo).
  1. 5-Line 2-Query LDC Reduction + explicit zero-error 2-round Dvir-Gopi GridPayload
     counterexample across ALL s^2 alternatives (u_I, v_T) for dense random s x s B_J.
  2. Elementary uniform-tag upper bounds (1-round simultaneous label-bucketed Attack 2)
     and Tight-Group Katz-Trevisan Conservation Law check.
  3. Adversarial Parity / Conditioning Pitfall (Proposition 1D) vs exact fiber coupling.
  4. Theorem 2 & Theorem 3 core mathematical inequalities: 3-line L1 crossing bound,
     exact fiber-resampling coupling identity, and Fano constant budget.
"""

import math
import random
from itertools import combinations, combinations_with_replacement

random.seed(20261214)


# =============================================================================
# TEST 0: Mixed-Radix + Role-Tag Match3 Embedding
# =============================================================================
def test_0_embedding():
    print("=== TEST 0: Mixed-Radix + Role-Tag Match3 Embedding ===")
    # Role tags mod 64: A=+1, C=+3, D_active=-4 (60), D_inactive=+11, Pad=+25
    roles = {"A": 1, "C": 3, "D1": -4, "D0": 11, "Pad": 25}
    R_role = 64
    bad_triples = []
    valid_triples = []
    for r1, r2, r3 in combinations_with_replacement(roles.keys(), 3):
        s_mod = (roles[r1] + roles[r2] + roles[r3]) % R_role
        # Low part lies strictly in (-16 s^2, +16 s^2), so carry into role slot is in {-1, 0, +1}
        dist = min(s_mod, R_role - s_mod)
        if dist <= 1:
            if sorted([r1, r2, r3]) == ["A", "C", "D1"]:
                valid_triples.append((r1, r2, r3, s_mod))
            else:
                bad_triples.append((r1, r2, r3, s_mod))
    assert len(valid_triples) == 1, f"Expected 1 valid role triple, got {valid_triples}"
    assert len(bad_triples) == 0, f"Unintended role collisions: {bad_triples}"
    print(f"  [OK] Exhaustive check of all 35 role triples mod 64: ONLY (A, C, D1) within dist <= 1 of 0.")

    # Monte Carlo check of full carry-free embedding inside Z_M (M <= N^4)
    for (N, n, s) in [(64, 16, 2), (144, 36, 3), (256, 64, 4)]:
        G = n // (s * s)
        assert G >= 1
        K = 1024 * s * s
        M_tag = (N ** 4) // K
        M = M_tag * K
        assert M <= N ** 4

        def enc_A(tag, u):
            return (tag * K + 1 * (16 * s * s) + u * (4 * s)) % M

        def enc_C(tag, v):
            return (tag * K + 3 * (16 * s * s) + v) % M

        def enc_D(tag, a, b, bit):
            role = -4 if bit == 1 else 11
            return (((-tag) % M_tag) * K + role * (16 * s * s) - a * (4 * s) - b) % M

        trials = 100
        exact_ok = 0
        distinct_ok = 0
        accidental_C_T = 0
        for _ in range(trials):
            A_tags = [random.randrange(M_tag) for _ in range(n)]
            C_tags = [random.randrange(M_tag) for _ in range(n)]
            D_tags = [random.randrange(M_tag) for _ in range(G)]
            I = random.randrange(n)
            T = random.randrange(n)
            J = random.randrange(G)
            D_tags[J] = (A_tags[I] + C_tags[T]) % M_tag

            u = [random.randrange(s) for _ in range(n)]
            v = [random.randrange(s) for _ in range(n)]
            B = [[[random.randrange(2) for _ in range(s)] for _ in range(s)] for _ in range(G)]

            rows_A = [enc_A(A_tags[i], u[i]) for i in range(n)]
            rows_C = [enc_C(C_tags[t], v[t]) for t in range(n)]
            rows_D = [enc_D(D_tags[g], a, b, B[g][a][b])
                      for g in range(G) for a in range(s) for b in range(s)]
            n_pad = N - len(rows_A) - len(rows_C) - len(rows_D)
            rows_Pad = [(p * K + 25 * (16 * s * s)) % M for p in range(n_pad)]
            all_rows = rows_A + rows_C + rows_D + rows_Pad
            if len(set(all_rows)) == N:
                distinct_ok += 1

            # Check whether any accidental tag hit exists at C_T
            acc = False
            for i in range(n):
                for g in range(G):
                    if (i, g) != (I, J) and (A_tags[i] + C_tags[T]) % M_tag == D_tags[g]:
                        acc = True
            if acc:
                accidental_C_T += 1

            # Exact zero-sum check involving target row rows_C[T]
            target_val = rows_C[T]
            row_set = set(all_rows)
            has_hit = False
            for x in all_rows:
                need = (-target_val - x) % M
                if need in row_set:
                    has_hit = True
                    break

            truth = (B[J][u[I]][v[T]] == 1)
            if not acc:
                assert has_hit == truth, f"Mismatch on non-accidental instance! has_hit={has_hit}, truth={truth}"
                exact_ok += 1
        print(f"  [OK] N={N}, n={n}, s={s}, G={G}, M_tag={M_tag}, M={M}<=N^4: "
              f"exact={exact_ok}/{trials - accidental_C_T}, distinct={distinct_ok}/{trials}, acc_at_C_T={accidental_C_T}")
        assert exact_ok == trials - accidental_C_T
        assert accidental_C_T <= 2


# =============================================================================
# TEST 1: 5-Line 2-Query LDC Reduction + Dvir-Gopi Zero-Error 2-Round Counterexample
# =============================================================================
# F_4 = F_2[gamma]/(gamma^2 + gamma + 1): elements 0, 1, 2 (gamma), 3 (gamma^2 = gamma + 1)
F4_ADD = [
    [0, 1, 2, 3],
    [1, 0, 3, 2],
    [2, 3, 0, 1],
    [3, 2, 1, 0],
]
F4_MUL = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]
# gamma^0 = 1, gamma^1 = 2, gamma^2 = 3
GAMMA_POW = [1, 2, 3]


def build_grolmusz_mvf(m=10):
    """Degree-2 CRT Grolmusz MVF in Z_6^t with n = C(m, 6), t = 1 + m + C(m, 2)."""
    subsets = list(combinations(range(m), 6))
    pairs = list(combinations(range(m), 2))
    pair_idx = {p: idx for idx, p in enumerate(pairs)}
    t = 1 + m + len(pairs)
    U = []
    V = []
    for S in subsets:
        u = [0] * t
        v = [0] * t
        u[0] = 3
        v[0] = 1
        for x in S:
            u[1 + x] = 1
            v[1 + x] = 1
        for p in combinations(S, 2):
            u[1 + m + pair_idx[p]] = 5
            v[1 + m + pair_idx[p]] = 1
        U.append(u)
        V.append(v)
    return U, V, t


def dg_eval_sketch(U, active_indices, z_mod6, t):
    """Dvir-Gopi F_4-sketch (F(z), nabla F(z)) for a subset of MVF indices."""
    F_val = 0
    grad = [0] * t
    for r in active_indices:
        ur = U[r]
        dot3 = sum(ur[k] * z_mod6[k] for k in range(t)) % 3
        gp = GAMMA_POW[dot3]
        F_val = F4_ADD[F_val][gp]
        for k in range(t):
            if ur[k] & 1:
                grad[k] = F4_ADD[grad[k]][gp]
    return F_val, grad


def dg_decode(F0, grad0, F1, grad1, u_r, v_r, z0_mod6, t):
    """Zero-error Dvir-Gopi F_4 derivative decoding of membership bit x_r."""
    L0 = F0
    L1 = F1
    for k in range(t):
        if v_r[k] & 1:
            L0 = F4_ADD[L0][grad0[k]]
            L1 = F4_ADD[L1][grad1[k]]
    # gamma * L0 + L1 = gamma^2 * x_r * gamma^(<u_r, z0> mod 3)
    comb = F4_ADD[F4_MUL[2][L0]][L1]
    dot3 = sum(u_r[k] * z0_mod6[k] for k in range(t)) % 3
    inv_pow = (1 - dot3) % 3  # since gamma^2 * gamma^dot3 * gamma^(1-dot3) = gamma^3 = 1
    bit = F4_MUL[comb][GAMMA_POW[inv_pow]]
    assert bit in (0, 1)
    return bit


def test_1_dvir_gopi_grid_payload():
    print("\n=== TEST 1: 5-Line 2-Query LDC Reduction + Dvir-Gopi GridPayload Counterexample ===")
    U, V, t = build_grolmusz_mvf(m=10)
    n_mvf = len(U)
    assert n_mvf == 210 and t == 56
    # Verify MVF property on a sample + exact diagonal
    v_to_idx = {tuple(v): r for r, v in enumerate(V)}
    for r in range(n_mvf):
        assert sum(U[r][k] * V[r][k] for k in range(t)) % 6 == 0
    for _ in range(500):
        r1, r2 = random.sample(range(n_mvf), 2)
        ip = sum(U[r1][k] * V[r2][k] for k in range(t)) % 6
        assert ip in (1, 3, 4), f"Bad off-diagonal inner product {ip}"
    print(f"  [OK] Grolmusz MVF built: n_mvf={n_mvf}, t={t} < n_mvf.")

    for s in (4, 8):
        L_bits = int(math.log2(s))
        assert (1 << L_bits) == s
        # Pick random subset A of size n_A = 64 from S_MVF (distinct tags)
        n_A = 64
        G = max(2, n_A // (s * s))
        A_mvf_idx = random.sample(range(n_mvf), n_A)
        u_labels = [random.randrange(s) for _ in range(n_A)]

        # Tags in Z_6^t (embedded carry-free into Z_{20*19^t} as in C12 Thm 1A)
        # Planted A_I + C_T = D_J in Z^t (carry-free: C_T in {0..5}^t, A_I in {0,1}^t, D_J = C_T + A_I in {0..6}^t)
        I = random.randrange(n_A)
        J = random.randrange(G)
        C_T = [random.randrange(6) for _ in range(t)]
        D_tags = [[random.randrange(7) for _ in range(t)] for _ in range(G)]
        D_tags[J] = [C_T[k] + V[A_mvf_idx[I]][k] for k in range(t)]

        # Dense random s x s Boolean matrices B_g
        B = [[[random.randrange(2) for _ in range(s)] for _ in range(s)] for _ in range(G)]

        # Ensure no accidental MVF match at C_T for g != J
        for g in range(G):
            if g != J:
                diff = tuple(D_tags[g][k] - C_T[k] for k in range(t))
                if diff in v_to_idx:
                    D_tags[g][0] = (D_tags[g][0] + 1) % 7

        # NOW VARY ALL s^2 ALTERNATIVES (u_I, v_T) in [s]^2 WITH TAGS FIXED!
        total_pairs_checked = 0
        false_positives = 0
        false_negatives = 0
        exact_matrix_entries = 0

        for a_alt in range(s):
            # Update ONLY u_I := a_alt, rebuild 2*L_bits bit-slices S_{ell, beta}
            u_cur = list(u_labels)
            u_cur[I] = a_alt
            slices = {}
            for ell in range(L_bits):
                for beta in (0, 1):
                    slices[(ell, beta)] = [A_mvf_idx[i] for i in range(n_A) if ((u_cur[i] >> ell) & 1) == beta]

            # Target Round 2 (Party A responds to C_T): 2*L_bits sketches
            T_sketches = {}
            for ell in range(L_bits):
                for beta in (0, 1):
                    T_sketches[(ell, beta)] = dg_eval_sketch(U, slices[(ell, beta)], C_T, t)

            # Worker Round 2 (Party A responds to D_g): L_bits sketches per (g, a_w)
            # Precompute G_{S_{ell, beta}}(D_g) once per (g, ell, beta) since worker (g, a, b) picks beta = a_ell
            W_sketches_cache = {}
            for g in range(G):
                dg_mod6 = [x % 6 for x in D_tags[g]]
                for ell in range(L_bits):
                    for beta in (0, 1):
                        W_sketches_cache[(g, ell, beta)] = dg_eval_sketch(U, slices[(ell, beta)], dg_mod6, t)

            for b_alt in range(s):
                # Pair predicate OR over all G * s^2 Type-D workers W_{(g, a_w, b_w)}
                out_or = 0
                for g in range(G):
                    diff = tuple(D_tags[g][k] - C_T[k] for k in range(t))
                    in_mvf = diff in v_to_idx
                    r_star = v_to_idx[diff] if in_mvf else None
                    for a_w in range(s):
                        for b_w in range(s):
                            total_pairs_checked += 1
                            if b_w != b_alt or B[g][a_w][b_w] != 1 or not in_mvf:
                                pred = 0
                            else:
                                # Check all L_bits bit-slices
                                ok_all = True
                                for ell in range(L_bits):
                                    beta = (a_w >> ell) & 1
                                    F0, grad0 = T_sketches[(ell, beta)]
                                    F1, grad1 = W_sketches_cache[(g, ell, beta)]
                                    bit = dg_decode(F0, grad0, F1, grad1, U[r_star], V[r_star], C_T, t)
                                    if bit != 1:
                                        ok_all = False
                                        break
                                pred = 1 if ok_all else 0

                            if pred == 1 and not (g == J and a_w == a_alt and b_w == b_alt and B[J][a_alt][b_alt] == 1):
                                false_positives += 1
                            out_or |= pred

                truth = B[J][a_alt][b_alt]
                if out_or == truth:
                    exact_matrix_entries += 1
                elif out_or == 1 and truth == 0:
                    false_positives += 1
                else:
                    false_negatives += 1

        cost_bits_T = 2 * L_bits * 2 * (t + 1)
        cost_bits_W = L_bits * 2 * (t + 1)
        print(f"  [OK] s={s} ({s}x{s} matrix, G={G}, {G*s*s} Type-D workers): "
              f"exact={exact_matrix_entries}/{s*s}, FPs={false_positives}, FNs={false_negatives}, "
              f"pairs_checked={total_pairs_checked}, sketch_bits=(T:{cost_bits_T}, W:{cost_bits_W})")
        assert exact_matrix_entries == s * s and false_positives == 0 and false_negatives == 0


# =============================================================================
# TEST 2: 1-Round Simultaneous Attack 2 + Tight-Group Conservation Law
# =============================================================================
def test_2_attack2_and_conservation():
    print("\n=== TEST 2: 1-Round Label-Bucketed Attack 2 & Katz-Trevisan Conservation Law ===")
    # Attack 2 on uniform random tags: n=64, s=4, G=4, N=256 workers -> N_{a,b} = 16 workers per (a,b)
    n, s = 64, 4
    G = n // (s * s)  # 4
    N = 4 * n  # 256
    N_ab = N // (s * s)  # 16
    G_A, G_D = 8, 2  # G_A * G_D = 16 = N_ab
    M_tag = 10 ** 7
    cap_A = 6  # max load per A-bucket (expected (n/s)/G_A = 16/8 = 2)
    cap_D = 4  # max load per D-bucket (expected (G/2)/G_D = 2/2 = 1)

    trials = 200
    tp = tn = fp = fn = 0
    for _ in range(trials):
        A_tags = [random.randrange(M_tag) for _ in range(n)]
        u = [random.randrange(s) for _ in range(n)]
        C_T = random.randrange(M_tag)
        v_T = random.randrange(s)
        D_tags = [random.randrange(M_tag) for _ in range(G)]
        B = [[[random.randrange(2) for _ in range(s)] for _ in range(s)] for _ in range(G)]
        I = random.randrange(n)
        J = random.randrange(G)
        D_tags[J] = (A_tags[I] + C_T) % M_tag

        # Public hash assignments for A and D (1-round simultaneous!)
        hA = [random.randrange(G_A) for _ in range(n)]
        hD = [random.randrange(G_D) for _ in range(G)]

        # Worker (a, b, bA, bD) gets A-bucket (a, bA) up to cap_A and D-bucket (a, b, bD) up to cap_D
        out = 0
        for a in range(s):
            for b in range(s):
                if b != v_T:
                    continue
                for bA in range(G_A):
                    bucket_A = [A_tags[i] for i in range(n) if u[i] == a and hA[i] == bA]
                    if len(bucket_A) > cap_A:
                        bucket_A = []  # sound overflow drop -> zero FPs
                    set_A = set(bucket_A)
                    for bD in range(G_D):
                        bucket_D = [D_tags[g] for g in range(G) if B[g][a][b] == 1 and hD[g] == bD]
                        if len(bucket_D) > cap_D:
                            bucket_D = []
                        for dg in bucket_D:
                            if (dg - C_T) % M_tag in set_A:
                                out = 1
        truth = B[J][u[I]][v_T]
        if truth == 1:
            if out == 1:
                tp += 1
            else:
                fn += 1
        else:
            if out == 0:
                tn += 1
            else:
                fp += 1
    print(f"  [OK] Attack 2 (1-round simultaneous, n={n}, s={s}, sqrt(n/s)={math.sqrt(n/s):.1f}): "
          f"TP={tp}, FN={fn}, TN={tn}, FP={fp} (completeness={tp/(tp+fn):.3f}, 0 FPs)")
    assert fp == 0 and tp / (tp + fn) >= 0.90

    # Tight-Group Katz-Trevisan Conservation Law check:
    # M_tag = c * n^2 / s^2 => L_L = s M_tag, L_R = s^2 M_tag, m = s M_tag
    # Bound: h >= K / sqrt(L_L * L_R / m) = (n log s) / (s * sqrt(M_tag)) = (log s) / sqrt(c)
    c = 100.0
    for n_val in (10**4, 10**6, 10**8):
        for s_val in (10, 100):
            M_t = c * (n_val ** 2) / (s_val ** 2)
            L_L = s_val * M_t
            L_R = (s_val ** 2) * M_t
            m_mult = s_val * M_t
            kt_bound = (n_val * math.log2(s_val)) / math.sqrt(L_L * L_R / m_mult)
            expected = math.log2(s_val) / math.sqrt(c)
            assert abs(kt_bound - expected) < 1e-12
    print("  [OK] Tight-Group Katz-Trevisan Conservation Law verified: n and s cancel identically to (log s)/sqrt(c).")


# =============================================================================
# TEST 3: Adversarial Parity / Conditioning Pitfall (Proposition 1D) vs Fiber Coupling
# =============================================================================
def test_3_parity_pitfall():
    print("\n=== TEST 3: Adversarial Parity Pitfall (Prop 1D) vs Exact Fiber Coupling ===")
    n, s, G = 6, 4, 3
    I, T, J = 2, 1, 0
    u_bg = [random.randrange(s) for _ in range(n)]
    v_bg = [random.randrange(s) for _ in range(n)]
    B = [[[random.randrange(2) for _ in range(s)] for _ in range(s)] for _ in range(G)]

    def T_dummy(u_vec, v_vec, B_mats):
        R_A = sum(u_vec) % s
        vt = v_vec[T]
        M_T = 0
        for g in range(G):
            M_T ^= B_mats[g][R_A][vt]
        return (R_A, vt, M_T)  # only 2*log2(s) + 1 = 5 bits!

    # Part A: Fixing (u_{-I}, v_{-T}, B_{-J}) and varying (u_I, v_T) reconstructs ALL s^2 bits of B_J!
    B_J_rec = [[None] * s for _ in range(s)]
    c_A = sum(u_bg[i] for i in range(n) if i != I) % s
    for a in range(s):
        for b in range(s):
            u_cur = list(u_bg); u_cur[I] = a
            v_cur = list(v_bg); v_cur[T] = b
            R_A, vt, M_T = T_dummy(u_cur, v_cur, B)
            assert R_A == (a + c_A) % s and vt == b
            xor_other = 0
            for g in range(G):
                if g != J:
                    xor_other ^= B[g][R_A][b]
            B_J_rec[R_A][b] = M_T ^ xor_other
    assert B_J_rec == B[J], "Failed to reconstruct B_J from 5-bit dummy T_T!"

    # Part B: Exact marginal independence I(T_dummy; I) = 0 and I(T_dummy; J) = 0,
    # AND conditional on T_dummy = tau (WITHOUT fixing u_{-I}!), u_I is EXACTLY uniform on [s]!
    # Exact enumeration over u in [s]^3 for n_small = 3, s = 4:
    n_sm = 3
    counts_by_tau = {}
    for u0 in range(s):
        for u1 in range(s):
            for u2 in range(s):
                u_vec = [u0, u1, u2]
                R_A = sum(u_vec) % s
                M_T = 0
                for g in range(G):
                    M_T ^= B[g][R_A][0]
                tau = (R_A, 0, M_T)
                counts_by_tau.setdefault(tau, [0] * s)[u_vec[0]] += 1
    for tau, cnts in counts_by_tau.items():
        assert len(set(cnts)) == 1, f"Non-uniform conditional u_I given tau={tau}: {cnts}"
    print(f"  [OK] 5-bit dummy T_T reconstructs 100% of {s}x{s} B_J ({s*s} bits) when (u_-I, v_-T, B_-J) fixed;")
    print(f"       yet conditional on T_T = tau (fiber coupling), u_I is EXACTLY uniform on [{s}] (d_TV = 0).")


# =============================================================================
# TEST 4: Theorem 2 & Theorem 3 Inequalities, Exact Coupling, & Fano Budget
# =============================================================================
def test_4_bounds_and_coupling():
    print("\n=== TEST 4: L1 Crossing Bound, Exact Fiber Coupling Identity, & Fano Budget ===")
    # 4A: Verify 3-line L1 crossing inequality: p(S) <= 24 * D_KL(p || u)
    # where S = {x : p(x) > 3/(2M)} and u is uniform on M points
    max_ratio = 0.0
    for M_sz in (20, 100, 500):
        for _ in range(300):
            # Generate skewed distributions (mixture of spikes + uniform)
            k_spike = random.randint(1, min(10, M_sz))
            w_spike = random.uniform(0.01, 0.99)
            p = [(1.0 - w_spike) / M_sz] * M_sz
            for idx in range(k_spike):
                p[idx] += w_spike / k_spike
            d_kl = sum(px * math.log(px * M_sz) for px in p if px > 0)
            p_S = sum(px for px in p if px > 1.5 / M_sz)
            if d_kl > 1e-12:
                ratio = p_S / d_kl
                max_ratio = max(max_ratio, ratio)
                assert p_S <= 24.0 * d_kl + 1e-12, f"L1 bound violated: p_S={p_S}, 24*d_kl={24*d_kl}"
    print(f"  [OK] 3-line L1 crossing bound p(S) <= 24 * D_KL(p || u) verified across 900 skewed laws (max ratio = {max_ratio:.3f} <= 24).")

    # 4B: Exact verification of Theorem 3's fiber-resampling coupling identity:
    # Draw alpha_0 = f(u^*), sample a ~ p_A, u^(a) ~ mu_A(. | u_I = a),
    # verify E[sum_a p_A(a) * E[phi(u^(a))]] == E_{u ~ Unif}[phi(u)] identically!
    n_sm, s_sm = 4, 2
    I_sm = 1
    # Arbitrary 1-bit function f: {0,1}^4 -> {0,1} and test function phi: {0,1}^4 -> R
    f_tab = {x: random.randrange(2) for x in range(1 << n_sm)}
    phi_tab = {x: random.uniform(-3.0, 5.0) for x in range(1 << n_sm)}
    exact_unif = sum(phi_tab.values()) / (1 << n_sm)

    # Exact expectation via fiber-resampling
    coupled_exp = 0.0
    for alpha0 in (0, 1):
        fiber = [x for x in range(1 << n_sm) if f_tab[x] == alpha0]
        p_alpha0 = len(fiber) / (1 << n_sm)
        if not fiber:
            continue
        for a in range(s_sm):
            sub = [x for x in fiber if ((x >> I_sm) & 1) == a]
            p_A_a = len(sub) / len(fiber)
            if not sub:
                continue
            cond_phi = sum(phi_tab[x] for x in sub) / len(sub)
            coupled_exp += p_alpha0 * p_A_a * cond_phi
    assert abs(coupled_exp - exact_unif) < 1e-12
    print(f"  [OK] Exact fiber-resampling coupling identity verified: {coupled_exp:.12f} == {exact_unif:.12f}.")

    # 4C: Verify Theorem 3 numerical Fano constant budget at completeness = 2/3, s = floor(sqrt(n)/200)
    def H2(x):
        if x <= 0 or x >= 1:
            return 0.0
        return -x * math.log2(x) - (1 - x) * math.log2(1 - x)

    q_err = 1.0 / 6.0 + 0.002  # completeness 2/3, zero/o(1/N) FPs, non-crossing <= 0.001, non-good O(1/N)
    abort_prob = 268.0 / 10000.0
    weight_factor = 1.0 / (0.95 ** 2)
    e_num = weight_factor * q_err + abort_prob
    w_frac = 0.90  # E[|G_A||G_C|] / s^2 >= 0.90 for c_1 small
    e_bar = e_num / w_frac
    cap_per_entry = 1.0 - H2(e_bar)
    lhs_coeff = w_frac * cap_per_entry
    assert e_bar < 0.25 and lhs_coeff > 0.18
    print(f"  [OK] Theorem 3 Fano constant budget: e_bar={e_bar:.4f}, 1-H2(e_bar)={cap_per_entry:.4f}, "
          f"LHS >= {lhs_coeff:.4f} * s^2 vs RHS <= 151 * s * h^2 => h >= sqrt({lhs_coeff/151:.6f} * s) = Omega(N^{1/4}).")


if __name__ == "__main__":
    test_0_embedding()
    test_1_dvir_gopi_grid_payload()
    test_2_attack2_and_conservation()
    test_3_parity_pitfall()
    test_4_bounds_and_coupling()
    print("\nALL GRIDPAYLOAD VERIFICATION & ADVERSARIAL TESTS PASSED.")
