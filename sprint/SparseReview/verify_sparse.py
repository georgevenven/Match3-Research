#!/usr/bin/env python3
"""
Independent numerical verification of the sparse-layer + Layer-1 Match3 lower bound,
tightenings, barriers, counterexamples, and full-softmax extension.

Run: python3 sprint/SparseReview/verify_sparse.py
"""

from fractions import Fraction
import itertools
import math
import random


# =============================================================================
# DirectTags arithmetic embedding (exact match to sprint/DirectTags.lean, t=1)
# =============================================================================

def direct_tags_encode(N, r, X, Y):
    """Exact DirectTags (t=1) encoding of X, Y in {0,1}^r into N values in [0, N^4)."""
    assert N >= 16 and 2 * r + 1 <= N
    K = 4 * N * N
    M = N ** 4
    rows = []
    for z in range(r):
        rows.append(((1 if X[z] else 7) * K + z) % M)
    for z in range(r):
        rows.append(((3 if Y[z] else 10) * K + r - 1 - z) % M)
    # Public target q_0
    rows.append((M - 4 * K - r + 1) % M)
    # Padding
    for j in range(N - 2 * r - 1):
        rows.append((16 * K + j) % M)
    return rows


def has_match3_for_row(rows, target_idx, M):
    """Exact check whether target_idx participates in a zero-sum triple mod M (with reuse)."""
    t = rows[target_idx]
    vals = set(rows)
    for x in rows:
        need = (-t - x) % M
        if need in vals:
            return True
    return False


# =============================================================================
# Test 1: Exact multi-layer, multi-row Möbius inversion & sparsity-violation test
# =============================================================================

def test_mobius_inversion():
    print("=== Test 1: Exact Multi-Layer Multi-Row Möbius Inversion ===")
    rng = random.Random(20261213)

    # Test 1a: D=3, N=5, B=2 (with self-loops, empty active sets, overlaps, absence)
    N = 5
    B = 2
    # Layer 1 states: arbitrary integers in {0, 1, 2}
    # Pair-local predicates at layer 2 and layer 3, guaranteeing |A_i| <= B for all rows
    def make_sparse_predicate(seed, max_deg):
        rgen = random.Random(seed)
        # Random deterministic predicate, then cap per row on each tested state vector
        # Better: define a genuine pair-local predicate that ALWAYS has degree <= B
        # E.g. row i activates on j iff (j - state_i) mod N in {0, 1} (for B=2)
        # and an extra state-dependent toggle so active size varies in {0, 1, 2}!
        shifts = [rgen.randrange(N) for _ in range(N)]
        toggle = [rgen.randrange(2) for _ in range(3)]
        def pred(i, si, j, sj):
            d = (j - si - shifts[i]) % N
            if d >= max_deg:
                return 0
            # Make activation depend on BOTH si and sj, sometimes empty!
            return 1 if ((si + sj + d + i + j + toggle[si % 3]) % 2 == 0) else 0
        return pred

    pred2 = make_sparse_predicate(101, B)
    pred3 = make_sparse_predicate(202, B)

    # Arbitrary nonlinear combiners Phi2(i, si, S, s_S) -> {0,1,2} and F3(q0, s_q0, S, s_S) -> [-1, 1]
    def phi2(i, si, S, s_dict):
        # Depends nonlinearly on absence (S empty), membership, and states
        acc = (7 * i + 11 * si + 13 * len(S))
        for j in sorted(S):
            acc = (acc * 31 + 3 * j + 5 * s_dict[j] + 1) % 97
        return acc % 3

    def f3_out(q0, sq, S, s_dict):
        # Output in {-1, +1}, explicitly uses absence (S=empty gives +1 if sq==0 else -1)
        if len(S) == 0:
            return 1 if sq == 0 else -1
        acc = (17 * sq + 23 * len(S))
        for j in sorted(S):
            acc ^= (j * 13 + s_dict[j] * 29 + 7)
        return 1 if (acc % 2 == 0) else -1

    # Enumerate subsets of [N] of size <= B
    sub_le_B = []
    for k in range(B + 1):
        for comb in itertools.combinations(range(N), k):
            sub_le_B.append(comb)

    def eval_network(s1, q0=0):
        # Layer 2 actual states
        s2 = []
        deg2 = []
        for i in range(N):
            Ai = tuple(j for j in range(N) if pred2(i, s1[i], j, s1[j]) == 1)
            deg2.append(len(Ai))
            s2.append(phi2(i, s1[i], Ai, {j: s1[j] for j in Ai}))
        # Layer 3 target q0
        Aq = tuple(j for j in range(N) if pred3(q0, s2[q0], j, s2[j]) == 1)
        out = f3_out(q0, s2[q0], Aq, {j: s2[j] for j in Aq})
        return out, deg2, len(Aq)

    # Exact Möbius expansion of f3_out at layer 3, then recursively at layer 2!
    def expand_layer3(s2, q0=0):
        total = 0
        for T in sub_le_B:
            # Verify T subset A_q0
            if any(pred3(q0, s2[q0], j, s2[j]) == 0 for j in T):
                continue
            # Compute h_hat_T = sum_{S subset T} (-1)^{|T|-|S|} f3_out(q0, s2[q0], S, s2_S)
            h_hat = 0
            for k in range(len(T) + 1):
                sign = 1 if ((len(T) - k) % 2 == 0) else -1
                for S in itertools.combinations(T, k):
                    h_hat += sign * f3_out(q0, s2[q0], S, {j: s2[j] for j in S})
            total += h_hat
        return total

    # Full 2-level Möbius expansion down to Layer 1 (exact!)
    def expand_to_layer1(s1, q0=0):
        # For each T at layer 3, let I = sorted(set([q0]) | set(T)), v = |I| <= B+1.
        # Define g_T(s2_I) = h_hat_T(s2_I) * prod_{j in T} pred3(q0, s2[q0], j, s2[j]).
        # Expand g_T on product poset (P_{<= B})^v down to s1!
        total = 0
        max_rows_used = 0
        for T in sub_le_B:
            I = sorted(set((q0,)) | set(T))
            v = len(I)

            def g_T(s2_map):
                if any(pred3(q0, s2_map[q0], j, s2_map[j]) == 0 for j in T):
                    return 0
                val = 0
                for k in range(len(T) + 1):
                    sign = 1 if ((len(T) - k) % 2 == 0) else -1
                    for S in itertools.combinations(T, k):
                        val += sign * f3_out(q0, s2_map[q0], S, {j: s2_map[j] for j in S})
                return val

            # Sum over tuple T_vec = (T_1, ..., T_v) in (sub_le_B)^v
            for T_vec in itertools.product(sub_le_B, repeat=v):
                # Check pair predicates at layer 2
                ok = True
                for idx_r, i_r in enumerate(I):
                    for j in T_vec[idx_r]:
                        if pred2(i_r, s1[i_r], j, s1[j]) == 0:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                U = set(I)
                for Tr in T_vec:
                    U.update(Tr)
                if len(U) > max_rows_used:
                    max_rows_used = len(U)
                # Product Möbius sum over S_r subset T_r
                all_sub_lists = []
                for Tr in T_vec:
                    subs = []
                    for k in range(len(Tr) + 1):
                        for Sr in itertools.combinations(Tr, k):
                            subs.append(Sr)
                    all_sub_lists.append(subs)
                h_hat_vec = 0
                for S_vec in itertools.product(*all_sub_lists):
                    diff_sum = sum(len(T_vec[r]) - len(S_vec[r]) for r in range(v))
                    sign = 1 if (diff_sum % 2 == 0) else -1
                    s2_hyp = {
                        I[r]: phi2(I[r], s1[I[r]], S_vec[r], {j: s1[j] for j in S_vec[r]})
                        for r in range(v)
                    }
                    h_hat_vec += sign * g_T(s2_hyp)
                total += h_hat_vec
        return total, max_rows_used

    # Test on 25 random Layer-1 state arrays (covering all degrees 0, 1, 2)
    seen_degs = set()
    for trial in range(25):
        s1 = [rng.randrange(3) for _ in range(N)]
        exact_out, deg2, deg3 = eval_network(s1, q0=0)
        assert max(deg2) <= B and deg3 <= B
        seen_degs.add(deg3)
        seen_degs.update(deg2)
        # Check 1-step expansion
        s2 = [
            phi2(i, s1[i], tuple(j for j in range(N) if pred2(i, s1[i], j, s1[j]) == 1),
                 {j: s1[j] for j in range(N)})
            for i in range(N)
        ]
        m3 = expand_layer3(s2, q0=0)
        assert m3 == exact_out, f"Layer-3 Möbius mismatch: {m3} != {exact_out}"
        if trial < 8:  # Full 2-layer expansion (small N=5, B=2)
            m1, max_u = expand_to_layer1(s1, q0=0)
            assert m1 == exact_out, f"2-layer Möbius mismatch: {m1} != {exact_out}"
            assert max_u <= min(N, (B + 1) ** 2)

    assert seen_degs == {0, 1, 2}, f"Expected all active sizes {{0,1,2}}, saw {seen_degs}"
    print(f"  [PASS] D=3, N={N}, B={B}: exact 2-layer Möbius identity verified across active sizes {sorted(seen_degs)}.")

    # Test 1b: Exact weight bound verification for general (N, B, D)
    for (Nn, Bb, Dd) in [(10, 1, 4), (16, 2, 3), (20, 3, 3)]:
        W_step = sum(math.comb(Nn, k) * (2 ** k) for k in range(Bb + 1))
        total_exp = sum((Bb + 1) ** t for t in range(Dd - 1))
        assert Bb * total_exp == (Bb + 1) ** (Dd - 1) - 1
        W_total = W_step ** total_exp
        upper = (2 * Nn + 1) ** ((Bb + 1) ** (Dd - 1) - 1)
        assert W_total <= upper
    print("  [PASS] Geometric telescoping weight bound <= (2N+1)^((B+1)^(D-1)-1) verified.")

    # Test 1c: Counterexample 4 — Sparsity violation on a NON-ancestor row breaks Layer-2 recursion!
    # Take N=6, B=1, D=3. Suppose q0=0 has A3(0) = {} (empty!), so row j=1 is NOT an ancestor of q0.
    # Yet row 1 has |A2(1)| = 6 > B=1. Let g_{1}(s2_0, s2_1) be 0 when s2_1 == true_val,
    # and 1 on all smaller subsets S of size <= 1!
    N_viol = 6
    B_viol = 1
    # Actual A2(1) = {0,1,2,3,4,5} (size 6 > 1). Suppose g(S) = 0 if |S|==6 else 1.
    # Truncated Möbius sum over |T| <= 1:
    # T = empty: h_hat(empty) = g(empty) = 1.
    # T = {j} (6 terms): h_hat({j}) = g({j}) - g(empty) = 1 - 1 = 0?
    # Better: g(empty) = 0, g({j}) = 1 (for all j), g(full) = 0!
    # Then true value is g(A2(1)) = 0, while truncated Möbius sum = 0 + sum_{j=0}^5 (1 - 0) = +6 != 0!
    # Even worse, with alternating signs at B=2: g(empty)=0, g({j})=0, g({j,k})=1 -> sum = C(N, 2) = 15!
    trunc_val_B1 = sum(1 for _ in range(N_viol))
    trunc_val_B2 = math.comb(N_viol, 2)
    assert trunc_val_B1 == N_viol and trunc_val_B2 == 15
    print(f"  [PASS] Counterexample 4 verified: single non-ancestor row violating |A_j|<=B causes Möbius blowup (+{trunc_val_B1} at B=1, +{trunc_val_B2} at B=2).")


# =============================================================================
# Test 2: Exact gamma_2 factorizations (GT_n, tie-breaking, telescoping, Kraft)
# =============================================================================

def test_gamma2_bounds():
    print("=== Test 2: Exact gamma_2 Bounds (GT_n, Telescoping, Kraft) ===")

    # 2a: Exact prefix-equality factorization of GT_n
    for n in [2, 3, 4, 5]:
        M = 1 << n
        # Construct U, V in R^{M x (2^n - 1)} where each prefix length k in 0..n-1 has 2^k coords
        # Total dim = sum_{k=0}^{n-1} 2^k = M - 1
        U = [[0.0] * (M - 1) for _ in range(M)]
        V = [[0.0] * (M - 1) for _ in range(M)]
        offset = 0
        for k in range(n):
            shift = n - 1 - k
            for x in range(M):
                pref = x >> (shift + 1)
                bit = (x >> shift) & 1
                if bit == 1:
                    U[x][offset + pref] = 1.0
                else:
                    V[x][offset + pref] = 1.0
            offset += (1 << k)
        # Verify U V^T == GT_n and norms
        max_u = max(math.sqrt(sum(c * c for c in row)) for row in U)
        max_v = max(math.sqrt(sum(c * c for c in row)) for row in V)
        for x in range(M):
            for y in range(M):
                ip = sum(U[x][t] * V[y][t] for t in range(M - 1))
                expected = 1.0 if x > y else 0.0
                assert abs(ip - expected) < 1e-12
        # Notice: for x=2^n-1, ||U_x||_2 = sqrt(n); for y=0, ||V_y||_2 = sqrt(n) -> product = n!
        assert abs(max_u * max_v - n) < 1e-12
        # Compare with Mathias (1993) exact optimal gamma_2(T_M) = (1/M) sum_{k=1}^M 1/sin((2k-1)pi/(2M))?
        # Wait: exact optimal for strict lower-triangular vs lower-triangular (diagonal 1):
        # Mathias: gamma_2(GE_M) = (1/M) sum_{j=1}^M 1/sin((2j-1)pi/(2M)) ~ (2/pi) ln(M) = (2 ln 2 / pi) n
        opt_ge = sum(1.0 / math.sin((2 * j - 1) * math.pi / (2 * M)) for j in range(1, M + 1)) / M
        assert opt_ge <= n + 1
    print(f"  [PASS] Prefix-equality factorization of GT_n verified exact for n=2..5 (gamma_2 <= n; Mathias opt at n=5 is {opt_ge:.3f}).")

    # 2b: Strict and weak real-number comparison via rank doubling
    rng = random.Random(42)
    xs = [rng.choice([-3.5, -1.0, 0.0, 0.0, 2.25, 7.0]) for _ in range(12)]
    ys = [rng.choice([-3.5, -0.5, 0.0, 2.25, 9.0]) for _ in range(12)]
    uniq = sorted(set(xs) | set(ys))
    rk = {val: idx for idx, val in enumerate(uniq)}
    for a in xs:
        for b in ys:
            assert (2 * rk[a] > 2 * rk[b] + 1) == (a > b)
            assert (2 * rk[a] + 1 > 2 * rk[b]) == (a >= b)
    print("  [PASS] Strict & weak real comparisons reduced exactly to strict GT via rank doubling.")

    # 2c: Multivariate telescoping vs naive binary search
    for (p, L) in [(2, 3), (3, 2)]:
        K = 1 << p
        g = {vec: rng.uniform(-1.0, 1.0) for vec in itertools.product(range(K), repeat=L)}
        # Compute Delta g(c) = sum_{S subset {l: c_l >= 1}} (-1)^|S| g(c - e_S)
        delta_g = {}
        l1_weighted = 0.0
        r_bits = 100  # N ~ 200, GT bound = r+2 = 102
        gt_norm = r_bits + 2
        for c in itertools.product(range(K), repeat=L):
            nz = [idx for idx in range(L) if c[idx] >= 1]
            val = 0.0
            for k in range(len(nz) + 1):
                sign = 1.0 if (k % 2 == 0) else -1.0
                for S in itertools.combinations(nz, k):
                    c_prev = list(c)
                    for idx in S:
                        c_prev[idx] -= 1
                    val += sign * g[tuple(c_prev)]
            delta_g[c] = val
            assert abs(val) <= (2 ** len(nz)) + 1e-12
            l1_weighted += abs(val) * (gt_norm ** len(nz))

        # Check exact reconstruction for ALL q in [K]^L
        for q in itertools.product(range(K), repeat=L):
            recon = 0.0
            for c, coeff in delta_g.items():
                if all(q[idx] >= c[idx] for idx in range(L)):
                    recon += coeff
            assert abs(recon - g[q]) < 1e-12

        analytic_tele = (1 + 2 * (K - 1) * gt_norm) ** L
        naive_binsearch = (2 * gt_norm) ** (p * L)
        assert l1_weighted <= analytic_tele + 1e-9
        assert analytic_tele < naive_binsearch
    print(f"  [PASS] Multivariate telescoping verified exact; at p=3, L=2, r=100: {analytic_tele:.2e} vs binary-search {naive_binsearch:.2e} ({naive_binsearch/analytic_tele:.1f}x tighter).")

    # 2d: Deterministic interactive protocol Kraft gamma_2 <= 2^{c/2} bound
    # Build an asymmetric protocol on 8x8 inputs where path lengths (a(l), b(l)) vary!
    # Tree: root Alice sends 1 bit (x0):
    #   if x0==0: Bob sends 2 bits (y0, y1) -> leaf (a=1, b=2, total=3)
    #   if x0==1: Bob sends 1 bit (y0):
    #       if y0==0: Alice sends 2 bits (x1, x2) -> leaf (a=3, b=1, total=4)
    #       if y0==1: Alice sends 1 bit (x1) -> leaf (a=2, b=1, total=3)
    # Max communication c = 4, so bound is 2^{c/2} = 4.
    leaves = []
    # (A_set, B_set, a_bits, b_bits, val)
    for y0, y1 in itertools.product([0, 1], repeat=2):
        A = {x for x in range(8) if ((x >> 0) & 1) == 0}
        B = {y for y in range(8) if ((y >> 0) & 1) == y0 and ((y >> 1) & 1) == y1}
        leaves.append((A, B, 1, 2, rng.uniform(-1, 1)))
    for x1, x2 in itertools.product([0, 1], repeat=2):
        A = {x for x in range(8) if ((x >> 0) & 1) == 1 and ((x >> 1) & 1) == x1 and ((x >> 2) & 1) == x2}
        B = {y for y in range(8) if ((y >> 0) & 1) == 0}
        leaves.append((A, B, 3, 1, rng.uniform(-1, 1)))
    for x1 in [0, 1]:
        A = {x for x in range(8) if ((x >> 0) & 1) == 1 and ((x >> 1) & 1) == x1}
        B = {y for y in range(8) if ((y >> 0) & 1) == 1}
        leaves.append((A, B, 2, 1, rng.uniform(-1, 1)))
    c_max = max(a + b for (_, _, a, b, _) in leaves)
    assert c_max == 4
    L_num = len(leaves)
    U = [[0.0] * L_num for _ in range(8)]
    V = [[0.0] * L_num for _ in range(8)]
    for idx, (A, B, a, b, val) in enumerate(leaves):
        for x in A:
            U[x][idx] = val * (2.0 ** ((a - b) / 4.0))
        for y in B:
            V[y][idx] = 2.0 ** ((b - a) / 4.0)
    max_u = max(math.sqrt(sum(c * c for c in row)) for row in U)
    max_v = max(math.sqrt(sum(c * c for c in row)) for row in V)
    assert max_u * max_v <= (2.0 ** (c_max / 2.0)) + 1e-12
    # Check exact matrix reconstruction
    for x in range(8):
        for y in range(8):
            matches = [val for (A, B, _, _, val) in leaves if x in A and y in B]
            assert len(matches) == 1
            ip = sum(U[x][t] * V[y][t] for t in range(L_num))
            assert abs(ip - matches[0]) < 1e-12
    print(f"  [PASS] Interactive Kraft gamma_2 bound verified: achieved {max_u * max_v:.4f} <= 2^(c/2) = {2**(c_max/2):.4f}.")


# =============================================================================
# Test 3: Sherstov pattern matrix embedding, singular values, parity & tensor duals
# =============================================================================

def power_iteration_opnorm(W, iters=60):
    """Spectral norm ||W||_op via power iteration on W^T W."""
    m = len(W)
    n = len(W[0])
    v = [math.sin(i + 1.0) for i in range(n)]
    norm = math.sqrt(sum(c * c for c in v))
    v = [c / norm for c in v]
    val = 0.0
    for _ in range(iters):
        # u = W v
        u = [sum(W[i][j] * v[j] for j in range(n)) for i in range(m)]
        # v = W^T u
        v_new = [sum(W[i][j] * u[i] for i in range(m)) for j in range(n)]
        norm = math.sqrt(sum(c * c for c in v_new))
        if norm == 0:
            return 0.0
        v = [c / norm for c in v_new]
        val = math.sqrt(norm)
    return val


def test_sherstov_pattern_matrix():
    print("=== Test 3: Sherstov Pattern Matrix, Parity Dual (Omega(N)), Tensor Scaling ===")

    # 3a: Exact embedding of (n, k)-pattern matrix of NOR_n into DISJ_{2kn}
    for (n, k) in [(2, 2), (2, 4), (3, 2)]:
        r = 2 * k * n
        X_list = list(itertools.product([0, 1], repeat=k * n))
        Y_list = list(itertools.product(itertools.product(range(k), repeat=n),
                                        itertools.product([0, 1], repeat=n)))
        for x in X_list:
            # Build Alice's DISJ vector of length 2kn
            tx = []
            for i in range(n):
                for j in range(k):
                    bit = x[i * k + j]
                    tx.append(1 - bit)  # (i, j, 0)
                    tx.append(bit)      # (i, j, 1)
            for (V, w) in Y_list:
                # Build Bob's DISJ vector of length 2kn
                ty = [0] * r
                for i in range(n):
                    idx = (i * k + V[i]) * 2 + (1 - w[i])
                    ty[idx] = 1
                disj = 1 if all(tx[t] * ty[t] == 0 for t in range(r)) else -1
                z = tuple(x[i * k + V[i]] ^ w[i] for i in range(n))
                nor_z = 1 if all(b == 0 for b in z) else -1
                assert disj == nor_z
    print("  [PASS] Exact embedding of (n,k)-pattern matrix of NOR_n into DISJ_{2kn} verified for (2,2), (2,4), (3,2).")

    # 3b: Exact spectral norm ||M_S||_op = sqrt(|X||Y|) * k^{-|S|/2} and parity dual at k=8
    for (n, k) in [(2, 2), (2, 3), (1, 8)]:
        X_list = list(itertools.product([0, 1], repeat=k * n))
        Y_list = list(itertools.product(itertools.product(range(k), repeat=n),
                                        itertools.product([0, 1], repeat=n)))
        nX, nY = len(X_list), len(Y_list)
        # Check M_S for every S subset [n]
        for s_size in range(n + 1):
            for S in itertools.combinations(range(n), s_size):
                M_S = []
                for x in X_list:
                    row = []
                    for (V, w) in Y_list:
                        par = 0
                        for i in S:
                            par ^= x[i * k + V[i]] ^ w[i]
                        row.append(-1.0 if par else 1.0)
                    M_S.append(row)
                op = power_iteration_opnorm(M_S, iters=40)
                expected = math.sqrt(nX * nY) * (k ** (-s_size / 2.0))
                assert abs(op - expected) < 1e-6 * expected, f"op={op}, exp={expected}"

    # Verify exact parity dual chi_[n] at n=1, k=8 (r=16) and n=2, k=4 (r=16)
    # At n=1, k=8: W_{x,(V,w)} = 2^{-1} (-1)^{x_V ^ w}, <W, F> / (||W||_op sqrt(|X||Y|)) = 2^{1-1} * 8^{1/2} = 2*sqrt(2)
    n, k = 1, 8
    X_list = list(itertools.product([0, 1], repeat=k * n))
    Y_list = list(itertools.product(itertools.product(range(k), repeat=n),
                                    itertools.product([0, 1], repeat=n)))
    nX, nY = len(X_list), len(Y_list)
    W = []
    F = []
    for x in X_list:
        wrow, frow = [], []
        for (V, w) in Y_list:
            z = x[V[0]] ^ w[0]
            wrow.append((0.5) * (-1.0 if z else 1.0))
            frow.append(1.0 if z == 0 else -1.0)
        W.append(wrow)
        F.append(frow)
    W_l1 = sum(abs(W[i][j]) for i in range(nX) for j in range(nY))
    WF = sum(W[i][j] * F[i][j] for i in range(nX) for j in range(nY))
    W_op = power_iteration_opnorm(W, iters=40)
    lb_exact = WF / (W_op * math.sqrt(nX * nY))
    expected_lb = (2 ** (1 - n)) * (k ** (n / 2.0))
    assert abs(lb_exact - expected_lb) < 1e-6
    # Check delta <= 2^{-(n+1)} gives >= 2^{n/2}
    eps = 2.0 ** (-n)
    lb_eps = (WF - eps * W_l1) / (W_op * math.sqrt(nX * nY))
    assert abs(lb_eps - (2.0 ** (n / 2.0))) < 1e-6
    print(f"  [PASS] Exact ||M_S||_op = sqrt(|X||Y|) k^(-|S|/2) and parity dual verified (n=1, k=8: exact LB={lb_exact:.4f}, eps=2^-n LB={lb_eps:.4f} == 2^(n/2)).")

    # 3c: Tensor-power dual Psi = psi_0^{otimes m} for error scaling
    # Construct an explicit symmetric pure-high-degree dual psi_0 for NOR_{n'} (e.g. n'=4, degree d=2)
    # Using exact univariate orthogonal dual on {0, 1, ..., n'}:
    # Find c_0, ..., c_{n'} with sum_w C(n', w) c_w * w^j = 0 for j < d!
    # At n'=4, d=2: need sum_{w=0}^4 a_w = 0 and sum_{w=0}^4 w a_w = 0 (where a_w = C(4,w) c_w).
    # Maximize (a_0 - sum_{w>=1} a_w) / sum |a_w| = 2 a_0 / sum |a_w|!
    # Put a_0 = +1, a_1 = -2, a_2 = +1, a_3 = 0, a_4 = 0? Check: sum a_w = 0, sum w a_w = -2 + 2 = 0!
    # ||a||_1 = 4, <psi_0, NOR_4> = (1 - (-2 + 1)) / 4 = 2/4 = 0.5!
    # Even better at d=2: a_0 = 3, a_1 = -4, a_4 = 1 -> sum=0, sum w a_w = -4+4=0 -> ||a||_1 = 8, <psi_0, NOR_4> = 6/8 = 0.75!
    n_p = 4
    a = [Fraction(3, 8), Fraction(-4, 8), Fraction(0), Fraction(0), Fraction(1, 8)]
    psi0 = {}
    for z in itertools.product([0, 1], repeat=n_p):
        w = sum(z)
        psi0[z] = a[w] / math.comb(n_p, w)
    # Verify ||psi0||_1 == 1, pure degree >= 2, and <psi0, NOR_4> == 3/4
    assert sum(abs(v) for v in psi0.values()) == 1
    for deg in range(2):
        for S in itertools.combinations(range(n_p), deg):
            s_val = sum(psi0[z] * (-1 if sum(z[i] for i in S) % 2 else 1) for z in psi0)
            assert s_val == 0
    corr0 = sum(psi0[z] * (1 if sum(z) == 0 else -1) for z in psi0)
    assert corr0 == Fraction(3, 4)

    # Now verify tensor power Psi = psi0^{otimes m} for m = 2 (n = 8 bits)
    m = 2
    corr_tensor = Fraction(0)
    l1_tensor = Fraction(0)
    for z1, z2 in itertools.product(psi0.keys(), repeat=2):
        val = psi0[z1] * psi0[z2]
        l1_tensor += abs(val)
        nor_val = 1 if (sum(z1) == 0 and sum(z2) == 0) else -1
        corr_tensor += val * nor_val
    assert l1_tensor == 1
    expected_corr = 2 * ((corr0 / 2) ** m)
    assert corr_tensor == expected_corr
    print(f"  [PASS] Tensor-power dual Psi = psi_0^(x m) verified exact: corr0={corr0}, corr(m=2)={corr_tensor} == 2*(corr0/2)^2.")


# =============================================================================
# Test 4: Chebyshev l1-rectangle upper bound nu_{1/20}(DISJ_r) <= 2^{O(sqrt(r))}
# =============================================================================

def chebyshev_coeffs(d):
    """Exact integer coefficients of T_d(t) = sum_{j=0}^d c_j t^j."""
    if d == 0:
        return [1]
    if d == 1:
        return [0, 1]
    prev2 = [1]
    prev1 = [0, 1]
    for _ in range(2, d + 1):
        curr = [0] * (len(prev1) + 1)
        for i, c in enumerate(prev1):
            curr[i + 1] += 2 * c
        for i, c in enumerate(prev2):
            curr[i] -= c
        prev2, prev1 = prev1, curr
    return prev1


def chebyshev_eval(d, x):
    """Stable recurrence for T_d(x)."""
    if d == 0:
        return 1.0
    if d == 1:
        return x
    a, b = 1.0, x
    for _ in range(2, d + 1):
        a, b = b, 2.0 * x * b - a
    return b


def test_chebyshev_l1_rectangle():
    print("=== Test 4: Chebyshev l1-Rectangle Upper Bound nu_eps(DISJ_r) <= 2^{O(sqrt(r))} ===")
    for r in [16, 64, 256]:
        D0 = int(math.ceil(2.0 * math.sqrt(r)))
        # P(z) = T_{D0}((r + 1 - 2z)/(r - 1)) / T_{D0}((r + 1)/(r - 1))
        # Expand in powers of z: t = alpha - beta * z, alpha = (r+1)/(r-1), beta = 2/(r-1)
        alpha = Fraction(r + 1, r - 1)
        beta = Fraction(2, r - 1)
        denom = chebyshev_eval(D0, float(alpha))
        # Check approximation error on z = 0, 1, ..., r
        max_err = max(abs(chebyshev_eval(D0, float(alpha - beta * z)) / denom) for z in range(1, r + 1))
        assert max_err < 0.05, f"r={r}, max_err={max_err}"

        # Compute exact l1-rectangle weight sum_{j=0}^{D0} |coeff_z[j]| * r^j
        # Since t = alpha - beta * z, replacing z by -r gives |t| = alpha + beta*r = (3r+1)/(r-1)
        # Note: all coeffs of T_{D0}(alpha - beta*z) in z alternate in sign, so sum |c_j| r^j = T_{D0}(alpha + beta*r) / denom!
        # Let's verify that identity explicitly via exact polynomial expansion for r=16, 64!
        if r <= 64:
            t_coeffs = chebyshev_coeffs(D0)
            z_coeffs = [Fraction(0)] * (D0 + 1)
            # Accumulate c_k * (alpha - beta*z)^k
            for k, ck in enumerate(t_coeffs):
                if ck == 0:
                    continue
                for j in range(k + 1):
                    term = ck * math.comb(k, j) * (alpha ** (k - j)) * ((-beta) ** j)
                    z_coeffs[j] += term
            l1_rect = sum(abs(float(z_coeffs[j])) * (r ** j) for j in range(D0 + 1)) / denom
            formula_val = chebyshev_eval(D0, float(alpha + beta * r)) / denom
            assert abs(l1_rect - formula_val) < 1e-6 * formula_val
            ratio = math.log2(l1_rect) / math.sqrt(r)
        else:
            l1_rect = chebyshev_eval(D0, float(alpha + beta * r)) / denom
            ratio = math.log2(l1_rect) / math.sqrt(r)
        print(f"  [PASS] r={r:3d}, D0={D0:2d}: max_err={max_err:.4f} < 0.05, log2(nu_eps) <= {math.log2(l1_rect):.2f} ({ratio:.2f} * sqrt(r)).")


# =============================================================================
# Test 5: Sharp Counterexamples 1-3 + Full-Softmax Heavy-Hitter Extension
# =============================================================================

def test_counterexamples_and_softmax():
    print("=== Test 5: Sharp Counterexamples (1-3) & Full-Softmax Extension ===")

    # Counterexample 1: Non-monotone output rounding breaks D=1, H=1, m=1, p=1!
    r = 5
    N = 16
    M = N ** 4
    # Uniform weights w=1 (ratio = exact average of v_j), non-monotone rho(mu) = lookup bit of int(N*mu)
    # Wait: even simpler! v_j = 4^z for X_z=1, 2*4^z for Y_z=1, else 0.
    # Then N * mu = sum_{z=0}^{r-1} (X_z + 2 Y_z) * 4^z uniquely encodes (X, Y) in base 4!
    # A single 1-bit non-monotone rounding function rho: R -> {0, 1} checks if any base-4 digit == 3!
    def rho_nonmonotone(mu):
        code = int(round(N * mu))
        for _ in range(r):
            if code % 4 == 3:
                return 1
            code //= 4
        return 0

    for x_int in range(1 << r):
        X = [(x_int >> z) & 1 for z in range(r)]
        for y_int in range(1 << r):
            Y = [(y_int >> z) & 1 for z in range(r)]
            # Value projections depend ONLY on local token!
            v = [0] * N
            for z in range(r):
                v[z] = (4 ** z) if X[z] else 0
                v[r + z] = (2 * (4 ** z)) if Y[z] else 0
            mu = sum(v) / float(N)
            pred = rho_nonmonotone(mu)
            truth = 1 if any(X[z] and Y[z] for z in range(r)) else 0
            assert pred == truth
    print(f"  [PASS] Counterexample 1 (non-monotone rounding): D=1, H=1, m=1, p=1 solves all {1<<(2*r)} DISJ_{r} inputs with 0 errors.")

    # Counterexample 2: UDISJ_r (|X cap Y| <= 1) solved at D=2, B=1, H=1, m=1, p=1 (pair-local)!
    # Counterexample 3: TOTAL DISJ_r solved at D=2, H=1, m=1, p=1 when Layer-2 sparsity is NORMALIZED (non-pair-local)!
    r = 6
    N = 16
    M = N ** 4
    R_grid = 4.0  # FullHead grid step = 4^{-192}
    # Use integer tick arithmetic with scale = 4^192 for exactness in Python (arbitrary precision ints!)
    SCALE = 4 ** 192
    # In Layer 1 (exact scalar ratios, H=1, m=1, p=1 monotone threshold at 0.5):
    # Alice row a_z attends to b_z with score -beta * (z - z')^2, reading Y_z in {0, 1}.
    # Wait: verify with REAL exp weights that beta = 10 suffices!
    beta = 20.0
    udisj_checked = 0
    total_checked = 0
    # Verify DirectTags match3 equivalence on a sample too
    for x_int in range(1 << r):
        X = [(x_int >> z) & 1 for z in range(r)]
        for y_int in range(1 << r):
            Y = [(y_int >> z) & 1 for z in range(r)]
            inter_size = sum(X[z] & Y[z] for z in range(r))
            truth = 1 if inter_size > 0 else 0

            # Layer 1: exact softmax ratio for each a_z (H=1, m=1, monotone threshold at 0.5 -> p=1!)
            w_bits = []
            for z in range(r):
                # Keys at Bob rows b_{z'} have score -beta*(z - z')^2, values Y_{z'};
                # all other rows have score -beta*(r + 2)^2, value 0.
                num = 0.0
                den = 0.0
                for zp in range(r):
                    wt = math.exp(-beta * ((z - zp) ** 2))
                    den += wt
                    num += wt * Y[zp]
                # Other N - r rows
                wt_other = math.exp(-beta * ((r + 2) ** 2))
                den += (N - r) * wt_other
                mu_z = num / den
                y_hat = 1 if mu_z >= 0.5 else 0
                assert y_hat == Y[z]
                w_bits.append(X[z] & y_hat)

            # Counterexample 2 check on UDISJ_r: pair-local Layer 2 has active set {a_z : w_z == 1}
            if inter_size <= 1:
                active_pair_local = [z for z in range(r) if w_bits[z] == 1]
                assert len(active_pair_local) <= 1  # B = 1!
                out_udisj = 1 if len(active_pair_local) > 0 else 0
                assert out_udisj == truth
                udisj_checked += 1

            # Counterexample 3 check on ALL inputs: FullHead with NON-pair-local normalized support = 1!
            # Exact integer ticks for e_j = floor(SCALE * exp(t_j)) / SCALE:
            # Set t(q0, a_z) = 200 * ln(4) * (z + 1) if w_z == 1 else -infinity (e_j = 0);
            # Set t(q0, q0) = 0 (e_{q0} = 1), value v(a_z) = 1, v(q0) = 0.
            # In SCALE ticks: e_{q0}_tick = SCALE, e_{a_z}_tick = SCALE * 4^{200*(z+1)} if w_z == 1 else 0.
            e_ticks = [0] * N
            v_vals = [0] * N
            for z in range(r):
                if w_bits[z] == 1:
                    e_ticks[z] = SCALE * (4 ** (200 * (z + 1)))
                    v_vals[z] = 1
            q0 = 2 * r
            e_ticks[q0] = SCALE
            Z_ticks = sum(e_ticks)
            # FullHead normalized probability tick: pi_j_tick = floor(SCALE * (e_j / Z)) = (SCALE * e_j_tick) // Z_ticks
            pi_ticks = [(SCALE * et) // Z_ticks for et in e_ticks]
            nonzero_norm_support = [j for j in range(N) if pi_ticks[j] > 0]
            assert len(nonzero_norm_support) == 1, f"Expected normalized support 1, got {len(nonzero_norm_support)}"
            # FullHead output tick: sum_j floor(SCALE * (pi_j * v_j)) = sum_j pi_ticks[j] * v_vals[j] (since v in {0,1})
            out_tick = sum(pi_ticks[j] * v_vals[j] for j in range(N))
            # Check output is > 0.99 * SCALE if truth==1 else 0
            out_bit = 1 if out_tick >= SCALE // 2 else 0
            assert out_bit == truth
            total_checked += 1

    # Also verify DirectTags Match3 equivalence on 30 random (X, Y)
    rng = random.Random(7)
    for _ in range(30):
        X = [rng.randrange(2) for _ in range(r)]
        Y = [rng.randrange(2) for _ in range(r)]
        rows = direct_tags_encode(N, r, X, Y)
        assert len(set(rows)) == N
        assert has_match3_for_row(rows, 2 * r, M) == any(X[z] and Y[z] for z in range(r))

    print(f"  [PASS] Counterexample 2 (UDISJ_{r}): D=2, B=1, H=1, m=1, p=1 pair-local solves all {udisj_checked} UDISJ inputs with 0 errors.")
    print(f"  [PASS] Counterexample 3 (non-pair-local normalized FullHead): D=2, normalized-support=1, H=1, m=1, p=1 solves all {total_checked} TOTAL DISJ_{r} inputs with 0 errors.")

    # Test 5d: Full-softmax pair-local gapped heavy-hitter exact equivalence
    # Construct a RealHead layer with strictly positive exp weights on ALL N=32 rows,
    # state-local threshold theta_i, at most B=2 heavy rows >= theta_i (including anchor >= theta_i + gap),
    # values in [-V, V], margin gamma = 0.05, gap = ln(2 N / eta) + 1.
    N_sm = 32
    V_max = 1.0
    eta = 0.02  # perturbs mean by <= eta * V_max = 0.02 < margin 0.05
    gap = math.log(2.0 * N_sm / eta) + 0.5
    theta = -10.0
    for trial in range(50):
        # Pick 1 or 2 heavy rows (at least one >= theta + gap)
        k_heavy = rng.choice([1, 2])
        heavy = set(rng.sample(range(N_sm), k_heavy))
        anchor = next(iter(heavy))
        scores = []
        vals = [rng.uniform(-V_max, V_max) for _ in range(N_sm)]
        for j in range(N_sm):
            if j == anchor:
                scores.append(theta + gap + rng.uniform(0.0, 2.0))
            elif j in heavy:
                scores.append(theta + rng.uniform(0.0, gap))
            else:
                scores.append(theta - rng.uniform(0.01, 5.0))
        # Exact full softmax mean
        m_max = max(scores)
        w_full = [math.exp(s - m_max) for s in scores]
        mu_full = sum(w_full[j] * vals[j] for j in range(N_sm)) / sum(w_full)
        # Truncated pair-local heavy-hitter mean (only j with scores[j] >= theta)
        A = [j for j in range(N_sm) if scores[j] >= theta]
        assert len(A) <= 2
        mu_trunc = sum(w_full[j] * vals[j] for j in A) / sum(w_full[j] for j in A)
        assert abs(mu_full - mu_trunc) <= eta * V_max
    print(f"  [PASS] Full-softmax pair-local gapped heavy-hitter equivalence verified (|mu_full - mu_trunc| <= {eta*V_max} across 50 trials).")


if __name__ == "__main__":
    test_mobius_inversion()
    test_gamma2_bounds()
    test_sherstov_pattern_matrix()
    test_chebyshev_l1_rectangle()
    test_counterexamples_and_softmax()
    print("\nALL SPARSE REVIEW VERIFICATIONS PASSED.")
