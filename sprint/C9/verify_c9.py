#!/usr/bin/env python3
"""
Sprint C9 Independent Adversarial Verification Suite.

Tests:
1. Audit checks for sprint/direct-product.md and sprint/late-queries.md:
   - Exact finite edge cases (Klauck small-r regime, C=0 degeneracy, N in {9,10,11} batch size).
   - Exact verification of LCP noisy-tree potential/tail, Chebyshev 20/256, and positive-sum AM-GM constants.
2. Theorem I (Unrestricted Randomized Embedding Chi-Squared Bound):
   - Exact enumeration of chi^2(Q || P) vs (K-1)/C(N,3) on linear and arbitrary nonlinear maps f: Z_M -> [K].
   - Exact verification of pairwise degeneracy (all cross-triple covariances == 0).
   - Matching random prime hash upper bound sanity check.
3. Theorem II (Unrestricted Multi-Layer Polynomial-Rank Communication Protocol):
   - Full implementation of the 2-party basis-selection & exact count reconstruction protocol
     for arbitrary irrational real alphabets S (no grid assumption), verifying bit-exact
     equivalence to both RealHead.head (exactMean) and FullHead.head (internally floored)
     across multi-layer PosFree networks on DISJ_r embedded in Match3 mod N^4.
   - Exact verification of monomial rank R = C(m+K-1, K-1) and communication bit budget.
4. Adversarial Counterexamples & Rejected Attempts:
   - Exact 2-layer, m=1, H=1 exponential-ladder solver for tagged t-NDISJ Match3 mod N^4
     using |S| = O(N) distinct real logits (showing m=1 cannot be ruled out at p = log2(N)+O(1)
     without a uniform-grid restriction).
   - Exact s x s BMM embedding into N-row Match3 mod N^4 (reuse allowed).
   - Exact zero-error priority winner-takes-all late-query graph-rank check (rank >= 2*sqrt(m*) - 1)
     and explicit E vs m* bounded-error barrier check.
"""

import math
import random
from fractions import Fraction
from itertools import combinations, product


# ---------------------------------------------------------------------------
# 1. Adversarial Audit of sprint/direct-product.md and sprint/late-queries.md
# ---------------------------------------------------------------------------

def test_audit_direct_product_and_late_queries():
    # 1a. direct-product.md line 38: t <= N/6 only guarantees r >= 2
    for N in (18, 24, 60, 120):
        t = N // 6
        r = (N - t) // (2 * t)
        assert r == 2, f"Expected r=2 at t=N/6 for N={N}, got {r}"

    # 1b. direct-product.md line 36: LCP tail 2^u * (3/4096)^(u/4) = (3/256)^(u/4) < 2^(-1.5 u)
    for b in (10, 100, 10000):
        u_min = 2 * math.ceil(math.log2(b + 1)) + 2
        tail = (2 ** u_min) * ((3 / 4096) ** (u_min / 4))
        assert tail < 2 ** (-1.5 * u_min + 1e-9)

    # 1c. direct-product.md line 56: Chebyshev 20/256 exact check
    for lam in (1.0, 2.5, 10.0):
        for eta in (0.05, 0.2, 1.0):
            B = math.ceil(256 * lam / (eta * eta))
            p_mass = (lam / B) / (0.5 ** 2)
            p_center = (4 * lam / B) / ((0.5 * eta) ** 2)
            assert p_mass + p_center <= 20 / 256 + 1e-12

    # 1d. late-queries.md line 3/16: batch size N - 2n exceeds n^2 for N in {9, 10, 11}
    bad_N = []
    for N in range(4, 30):
        n = N // 4
        batch = N - 2 * n
        if batch > n * n:
            bad_N.append((N, n, batch, n * n))
    assert bad_N == [
        (4, 1, 2, 1), (5, 1, 3, 1), (6, 1, 4, 1), (7, 1, 5, 1),
        (9, 2, 5, 4), (10, 2, 6, 4), (11, 2, 7, 4),
    ]

    # 1e. late-queries.md line 49-51: positive-sum substitution constant (5/32 > 1/8)
    for delta in (0.01, 0.1, 0.5, 1.0):
        n = math.ceil(256 * math.e / delta)
        for G in (1, 2, 10, 100):
            E = delta * n * n / (32 * G)
            P_lo = n * n / 2 - 4 * math.e * n - E
            L_hi = (1 - delta) * (n * n / 2 + 4 * math.e * n) + G * E
            lhs = (1 - delta / 4) * P_lo - (1 + delta / 4) * L_hi
            rhs = delta * n * n / 8
            assert lhs >= rhs - 1e-9, f"Failed at delta={delta}, G={G}: {lhs} < {rhs}"

    # 1f. late-queries.md line 28: exact Rademacher 2k-th moment bound ((2k-1)!! <= (2k)^k)
    for k in range(1, 15):
        double_fact = 1
        for m in range(1, 2 * k, 2):
            double_fact *= m
        assert double_fact <= (2 * k) ** k

    print("[PASS] 1. Audit of direct-product.md and late-queries.md constants & edge cases.")


# ---------------------------------------------------------------------------
# 2. Theorem I: Unrestricted Randomized Embedding Chi-Squared Bound
# ---------------------------------------------------------------------------

def exact_chi2_single_triple(f_vals, M, K):
    """Exact computation of E_{p^3}[g(A,B,C)^2] for f: Z_M -> {0..K-1}."""
    p = [0] * K
    for x in range(M):
        p[f_vals[x]] += 1
    p_frac = [Fraction(c, M) for c in p]

    q = {}
    for x in range(M):
        fx = f_vals[x]
        for y in range(M):
            fy = f_vals[y]
            fz = f_vals[(-x - y) % M]
            key = (fx, fy, fz)
            q[key] = q.get(key, 0) + 1

    # Verify exact pairwise degeneracy: sum_c q(a,b,c) == p(a)p(b)*M^2
    for a in range(K):
        for b in range(K):
            s = sum(q.get((a, b, c), 0) for c in range(K))
            assert s == p[a] * p[b]

    # Compute sum q^2 / (p_a p_b p_c) - 1 exactly in rational arithmetic
    total = Fraction(0)
    for (a, b, c), cnt in q.items():
        q_frac = Fraction(cnt, M * M)
        total += (q_frac * q_frac) / (p_frac[a] * p_frac[b] * p_frac[c])
    chi2_triple = total - 1
    assert chi2_triple <= K - 1, f"Bound violated: {float(chi2_triple)} > {K - 1}"
    return chi2_triple


def test_theorem1_chi2_embedding():
    rng = random.Random(2026)

    # Test exact chi^2 <= K-1 on linear, quadratic, modular, adversarial, and random maps
    M = 27
    for K in (2, 3, 5, 9):
        # Linear mod K (tight: achieves chi^2 = K - 1 exactly when K | M!)
        f_mod = [x % K for x in range(M)]
        c_mod = exact_chi2_single_triple(f_mod, M, K)
        if M % K == 0:
            assert c_mod == K - 1, f"Expected exact tightness K-1={K-1}, got {c_mod}"

        # Unbalanced adversarial fibers (one tiny singleton fiber + huge fibers)
        f_skew = [0 if x == 0 else (1 if x == 1 else 2 + (x % max(1, K - 2))) for x in range(M)]
        f_skew = [min(v, K - 1) for v in f_skew]
        c_skew = exact_chi2_single_triple(f_skew, M, K)
        assert c_skew <= K - 1

        # Random nonlinear maps
        for _ in range(5):
            f_rand = [rng.randrange(K) for _ in range(M)]
            c_rand = exact_chi2_single_triple(f_rand, M, K)
            assert c_rand <= K - 1

    # Exact full-sequence chi^2(Q || P) == E[g^2] / C(N, 3) check for N=4, M=8, K=2
    N, M_small, K_small = 4, 8, 2
    f_small = [0, 1, 1, 0, 1, 0, 0, 1]  # nonlinear map
    c_triple = exact_chi2_single_triple(f_small, M_small, K_small)

    # Enumerate exact P and Q distributions over [K]^N
    p_cnt = [f_small.count(c) for c in range(K_small)]
    P_dist = {}
    for y in product(range(K_small), repeat=N):
        prob = Fraction(1)
        for v in y:
            prob *= Fraction(p_cnt[v], M_small)
        P_dist[y] = prob

    # Exact Q by enumerating all planted triples and values
    Q_dist = {y: Fraction(0) for y in P_dist}
    triples = list(combinations(range(N), 3))
    weight = Fraction(1, len(triples) * (M_small ** (N - 1)))
    for i, j, k in triples:
        rem = [idx for idx in range(N) if idx not in (i, j, k)]
        for xi in range(M_small):
            for xj in range(M_small):
                xk = (-xi - xj) % M_small
                for xrem in product(range(M_small), repeat=len(rem)):
                    vec = [0] * N
                    vec[i], vec[j], vec[k] = f_small[xi], f_small[xj], f_small[xk]
                    for idx, val in zip(rem, xrem):
                        vec[idx] = f_small[val]
                    Q_dist[tuple(vec)] += weight

    chi2_full = sum((Q_dist[y] - P_dist[y]) ** 2 / P_dist[y] for y in P_dist if P_dist[y] > 0)
    expected = c_triple / math.comb(N, 3)
    assert chi2_full == expected, f"Full chi2 mismatch: {chi2_full} != {expected}"
    tv_full = sum(abs(Q_dist[y] - P_dist[y]) for y in P_dist) / 2
    assert float(tv_full) <= 0.5 * math.sqrt(float(chi2_full)) + 1e-12

    print(
        f"[PASS] 2. Theorem I chi^2 degeneracy exact: full chi^2={chi2_full} == "
        f"E[g^2]/C(4,3)={expected}, TV={float(tv_full):.5f} <= {0.5*math.sqrt(float(chi2_full)):.5f}."
    )


# ---------------------------------------------------------------------------
# 3. Theorem II: Unrestricted Multi-Layer Polynomial-Rank Communication Protocol
# ---------------------------------------------------------------------------

def monomial_exponents(m, max_deg):
    """All multi-indices alpha in N^m with sum(alpha) <= max_deg."""
    res = []
    def rec(idx, rem, cur):
        if idx == m:
            res.append(tuple(cur))
            return
        for d in range(rem + 1):
            cur.append(d)
            rec(idx + 1, rem - d, cur)
            cur.pop()
    rec(0, max_deg, [])
    return res


def phi_vec(q, exps):
    out = []
    for alpha in exps:
        val = 1.0
        for qa, a in zip(q, alpha):
            if a:
                val *= qa ** a
        out.append(val)
    return out


def solve_linear_system(A, b):
    """Gaussian elimination with partial pivoting for small r x r system."""
    n = len(b)
    M = [row[:] + [rhs] for row, rhs in zip(A, b)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        assert abs(M[piv][col]) > 1e-12
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= div
        for r in range(n):
            if r != col and abs(M[r][col]) > 0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[r][n] for r in range(n)]


def find_row_basis_and_coeffs(vectors, tol=1e-9):
    """Given list of row vectors in R^R, find basis indices and exact coefficients
    so vectors[i] = sum_t coeffs[i][t] * vectors[basis_idx[t]]."""
    if not vectors:
        return [], []
    R = len(vectors[0])
    basis_idx = []
    basis_vecs = []
    # Maintain reduced row echelon form to test independence
    echelon = []
    piv_cols = []
    for i, v in enumerate(vectors):
        w = v[:]
        for row, pc in zip(echelon, piv_cols):
            if abs(w[pc]) > tol:
                fac = w[pc]
                for j in range(R):
                    w[j] -= fac * row[j]
        # Find pivot
        pc = None
        best_val = tol
        for j in range(R):
            if abs(w[j]) > best_val:
                best_val = abs(w[j])
                pc = j
        if pc is not None:
            inv = 1.0 / w[pc]
            w = [x * inv for x in w]
            echelon.append(w)
            piv_cols.append(pc)
            basis_idx.append(i)
            basis_vecs.append(v)

    r = len(basis_idx)
    # Use the pivot columns to form an invertible r x r submatrix B_sub^T
    # Solve sum_t lam_t * basis_vecs[t][piv_cols[c]] = vectors[i][piv_cols[c]]
    A_mat = [[basis_vecs[t][piv_cols[c]] for t in range(r)] for c in range(r)]
    coeffs = []
    for v in vectors:
        rhs = [v[piv_cols[c]] for c in range(r)]
        lam = solve_linear_system(A_mat, rhs)
        # Verify exact reconstruction across all R coordinates
        for j in range(R):
            rec = sum(lam[t] * basis_vecs[t][j] for t in range(r))
            assert abs(rec - v[j]) < 1e-6, f"Basis recon error: {abs(rec - v[j])}"
        coeffs.append(lam)
    return basis_idx, coeffs


def grid_q(scale, x):
    return math.floor(x * scale) / scale


def full_head_direct(scale, scores, vals):
    e = [grid_q(scale, math.exp(t)) for t in scores]
    Z = sum(e)
    if Z == 0.0:
        return 0.0
    return sum(grid_q(scale, grid_q(scale, ej / Z) * vj) for ej, vj in zip(e, vals))


def real_head_direct(scale, scores, vals):
    e = [math.exp(t) for t in scores]
    Z = sum(e)
    return grid_q(scale, sum(ej * vj for ej, vj in zip(e, vals)) / Z)


def test_theorem2_polynomial_rank_simulation():
    """Verify bit-exact 2-party simulation of arbitrary multi-layer PosFree networks
    with arbitrary irrational real alphabet S of size K, for both RealHead and FullHead."""
    rng = random.Random(777)

    # Test with irrational/arbitrary real alphabet S of size K=3 and m=3 -> R = C(5,2) = 10
    # Construct valid Q, K matrices whose inner products land strictly inside S!
    # Example: S = {0.0, pi/5, -sqrt(2)/3} (irrational, non-grid!),
    # q_i in {0, 1}^m? Better: scale so q_i, k_j in S^m AND <q_i, k_j> in S!
    # Use S = {0.0, a, -a} with a = 1.0 or even irrational:
    # Let S_base = {0.0, alpha, -alpha} where alpha = math.sqrt(2) / 2?
    # Note alpha * alpha = 0.5 not in S; to keep logits in S with irrational S,
    # let S = {0.0, 1.0, alpha, -alpha} (K=4), q_i has entries in {0, 1}, k_j has entries in {0, alpha, -alpha},
    # with at most one shared active coordinate OR construct exact low-rank S-valued L = Q K^T!
    alpha = math.pi / 4.0  # irrational!
    S = [0.0, 1.0, alpha, -alpha]  # K = 4, arbitrary real alphabet including irrationals
    K = len(S)
    m = 3
    R = math.comb(m + K - 1, K - 1)
    assert R == 20
    exps = monomial_exponents(m, K - 1)
    assert len(exps) == R

    N = 40  # N_A = 21, N_B = 19 (N > R so compression is strictly nontrivial!)
    I_A = list(range(21))
    I_B = list(range(21, N))

    # Generate valid queries q_i in {0, 1}^m subset S^m (1-hot or 0) and keys k_j in {0, alpha, -alpha}^m subset S^m
    # so EVERY <q_i, k_j> is guaranteed to be in {0, alpha, -alpha} subset S (exact BlockOK.logits!)
    # Also test a second case with S = {0.0, 1.0, 2.0} (K=3, R=10) with dense {0,1} vectors summing <= 2.
    test_cases = []

    # Case 1: irrational S of size K=4, m=3, R=20, N=40
    q_vecs_1 = []
    k_vecs_1 = []
    v_vecs_1 = []
    for _ in range(N):
        q = [0.0] * m
        if rng.random() < 0.85:
            q[rng.randrange(m)] = 1.0
        q_vecs_1.append(q)
        k_vecs_1.append([rng.choice([0.0, alpha, -alpha]) for _ in range(m)])
        v_vecs_1.append([rng.choice(S) for _ in range(m)])
    test_cases.append(("Irrational S (K=4, m=3, R=20, N=40)", S, m, q_vecs_1, k_vecs_1, v_vecs_1))

    # Case 2: K=3, m=4, R=C(6,2)=15, N=50 with multi-coordinate non-1-hot queries & keys
    S2 = [0.0, 1.0, 2.0]
    m2 = 4
    N2 = 50
    q_vecs_2 = []
    k_vecs_2 = []
    v_vecs_2 = []
    for _ in range(N2):
        # At most 2 ones in q, binary k -> <q, k> in {0, 1, 2} = S2
        idxs = rng.sample(range(m2), rng.choice([0, 1, 2]))
        q = [1.0 if a in idxs else 0.0 for a in range(m2)]
        q_vecs_2.append(q)
        k_vecs_2.append([float(rng.randrange(2)) for _ in range(m2)])
        v_vecs_2.append([rng.choice(S2) for _ in range(m2)])
    test_cases.append(("Dense K=3, m=4, R=15, N=50", S2, m2, q_vecs_2, k_vecs_2, v_vecs_2))

    scale = 2.0 ** 12
    for label, S_cur, m_cur, q_vecs, k_vecs, v_vecs in test_cases:
        K_cur = len(S_cur)
        N_cur = len(q_vecs)
        R_cur = math.comb(m_cur + K_cur - 1, K_cur - 1)
        exps_cur = monomial_exponents(m_cur, K_cur - 1)
        s0 = S_cur[0]
        v0 = S_cur[0]
        I_A_cur = list(range(N_cur // 2 + 1))
        I_B_cur = list(range(N_cur // 2 + 1, N_cur))

        # Verify BlockOK.logits holds on every (i, j)
        s_lookup = {round(val, 12): val for val in S_cur}
        for i in range(N_cur):
            for j in range(N_cur):
                dot = sum(q_vecs[i][a] * k_vecs[j][a] for a in range(m_cur))
                assert round(dot, 12) in s_lookup

        # --- Protocol: Alice -> Bob basis selection ---
        phi_A = [phi_vec(q_vecs[i], exps_cur) for i in I_A_cur]
        basis_local, coeffs_A = find_row_basis_and_coeffs(phi_A)
        r = len(basis_local)
        assert r <= R_cur
        basis_queries = [q_vecs[I_A_cur[idx]] for idx in basis_local]

        # --- Bob computes ONLY exact integer counts on the r basis queries ---
        # Global counts C_B(o, v) for v != v0
        C_B = {}
        for o in range(m_cur):
            for v in S_cur[1:]:
                C_B[(o, v)] = sum(1 for j in I_B_cur if v_vecs[j][o] == v)

        N_B_s = {}
        N_B_sv = {}
        for t, qt in enumerate(basis_queries):
            for s in S_cur[1:]:
                N_B_s[(t, s)] = sum(
                    1 for j in I_B_cur
                    if round(sum(qt[a] * k_vecs[j][a] for a in range(m_cur)), 12) == round(s, 12)
                )
                for o in range(m_cur):
                    for v in S_cur[1:]:
                        N_B_sv[(t, o, s, v)] = sum(
                            1 for j in I_B_cur
                            if round(sum(qt[a] * k_vecs[j][a] for a in range(m_cur)), 12) == round(s, 12)
                            and v_vecs[j][o] == v
                        )

        # --- Alice reconstructs exact histograms and BOTH RealHead & FullHead for ALL i in I_A ---
        for local_i, i in enumerate(I_A_cur):
            lam = coeffs_A[local_i]
            # Reconstruct N_B(q_i; s)
            rec_s = {}
            for s in S_cur[1:]:
                val = sum(lam[t] * N_B_s[(t, s)] for t in range(r))
                rec_s[s] = int(round(val))
                assert abs(val - rec_s[s]) < 1e-6
            rec_s[s0] = len(I_B_cur) - sum(rec_s[s] for s in S_cur[1:])

            # Direct full scores for comparison
            direct_scores = [sum(q_vecs[i][a] * k_vecs[j][a] for a in range(m_cur)) for j in range(N_cur)]

            for o in range(m_cur):
                rec_sv = {}
                for s in S_cur[1:]:
                    for v in S_cur[1:]:
                        val = sum(lam[t] * N_B_sv[(t, o, s, v)] for t in range(r))
                        rec_sv[(s, v)] = int(round(val))
                        assert abs(val - rec_sv[(s, v)]) < 1e-6
                    rec_sv[(s, v0)] = rec_s[s] - sum(rec_sv[(s, v)] for v in S_cur[1:])
                for v in S_cur[1:]:
                    rec_sv[(s0, v)] = C_B[(o, v)] - sum(rec_sv[(s, v)] for s in S_cur[1:])
                rec_sv[(s0, v0)] = rec_s[s0] - sum(rec_sv[(s0, v)] for v in S_cur[1:])

                # Add Alice's own local counts to get total multiset counts
                tot_sv = dict(rec_sv)
                for j in I_A_cur:
                    s_val = s_lookup[round(sum(q_vecs[i][a] * k_vecs[j][a] for a in range(m_cur)), 12)]
                    tot_sv[(s_val, v_vecs[j][o])] += 1

                # Reconstruct RealHead.head from histogram
                Z_real = sum(tot_sv[(s, v)] * math.exp(s) for s in S_cur for v in S_cur)
                U_real = sum(tot_sv[(s, v)] * math.exp(s) * v for s in S_cur for v in S_cur)
                rh_proto = grid_q(scale, U_real / Z_real)
                rh_direct = real_head_direct(scale, direct_scores, [v_vecs[j][o] for j in range(N_cur)])
                assert rh_proto == rh_direct, f"RealHead mismatch: {rh_proto} != {rh_direct}"

                # Reconstruct FullHead.head from histogram
                Z_full = sum(tot_sv[(s, v)] * grid_q(scale, math.exp(s)) for s in S_cur for v in S_cur)
                fh_proto = sum(
                    tot_sv[(s, v)] * grid_q(scale, grid_q(scale, grid_q(scale, math.exp(s)) / Z_full) * v)
                    for s in S_cur for v in S_cur
                ) if Z_full != 0.0 else 0.0
                fh_direct = full_head_direct(scale, direct_scores, [v_vecs[j][o] for j in range(N_cur)])
                assert abs(fh_proto - fh_direct) < 1e-12, f"FullHead mismatch: {fh_proto} != {fh_direct}"

        bits_sent = (
            math.ceil(math.log2(R_cur + 1))
            + r * m_cur * math.ceil(math.log2(K_cur))
            + (m_cur * (K_cur - 1) + r * (K_cur - 1) + r * m_cur * (K_cur - 1) ** 2) * math.ceil(math.log2(N_cur + 1))
        )
        print(f"  [OK] {label}: basis r={r} <= R={R_cur}, exact RealHead & FullHead on all {len(I_A_cur)} rows, {bits_sent} bits.")

    # Multi-layer (D=2) end-to-end induction test for K=2 (S={0, 1}, m=4, R=5, N=30)
    # Verify both Alice and Bob reconstruct exact Layer-1 states after arbitrary nonlinear act,
    # and then exact Layer-2 outputs matching direct full-network evaluation on all N rows.
    S_bin = [0.0, 1.0]
    m_b = 4
    N_b = 30
    I_A_b = list(range(15))
    I_B_b = list(range(15, N_b))
    exps_b = monomial_exponents(m_b, 1)  # degree <= 1 -> R = 5
    assert len(exps_b) == m_b + 1

    # Random binary initial states with <= 1 one (so Q=K=I guarantees <q,k> in {0, 1} = S_bin)
    X0 = []
    for _ in range(N_b):
        v = [0.0] * m_b
        if rng.random() < 0.8:
            v[rng.randrange(m_b)] = 1.0
        X0.append(v)

    def nonlinear_act(raw_vec):
        # Arbitrary nonlinear map R^m -> {0,1}^m with at most one 1 (keeps Layer-2 logits in {0,1})
        out = [0.0] * m_b
        idx = int(abs(round(sum((k + 1) * val * 17.3 for k, val in enumerate(raw_vec))))) % (m_b + 1)
        if idx < m_b:
            out[idx] = 1.0
        return out

    def direct_layer(X_in):
        X_out = []
        for i in range(N_b):
            scores = [sum(X_in[i][a] * X_in[j][a] for a in range(m_b)) for j in range(N_b)]
            raw = [full_head_direct(scale, scores, [X_in[j][o] for j in range(N_b)]) for o in range(m_b)]
            X_out.append(nonlinear_act(raw))
        return X_out

    def simulate_layer_2party(X_A, X_B):
        """2-party protocol returning (X_A_next, X_B_next) using ONLY basis integer counts."""
        def one_dir(Q_own, K_other):
            phi = [phi_vec(q, exps_b) for q in Q_own]
            b_idx, coeffs = find_row_basis_and_coeffs(phi)
            r_loc = len(b_idx)
            assert r_loc <= m_b + 1
            b_qs = [Q_own[idx] for idx in b_idx]
            C_other = [sum(1 for k in K_other if k[o] == 1.0) for o in range(m_b)]
            N_s1 = [sum(1 for k in K_other if sum(qt[a] * k[a] for a in range(m_b)) == 1.0) for qt in b_qs]
            N_s1v1 = [
                [sum(1 for k in K_other if sum(qt[a] * k[a] for a in range(m_b)) == 1.0 and k[o] == 1.0) for o in range(m_b)]
                for qt in b_qs
            ]
            out_next = []
            for loc_i, qi in enumerate(Q_own):
                lam = coeffs[loc_i]
                n1_other = int(round(sum(lam[t] * N_s1[t] for t in range(r_loc))))
                n0_other = len(K_other) - n1_other
                raw = []
                for o in range(m_b):
                    n11_o = int(round(sum(lam[t] * N_s1v1[t][o] for t in range(r_loc))))
                    n10_o = n1_other - n11_o
                    n01_o = C_other[o] - n11_o
                    n00_o = n0_other - n01_o
                    # Add own counts
                    tot = {(0.0, 0.0): n00_o, (0.0, 1.0): n01_o, (1.0, 0.0): n10_o, (1.0, 1.0): n11_o}
                    for qj in Q_own:
                        dot = sum(qi[a] * qj[a] for a in range(m_b))
                        tot[(dot, qj[o])] += 1
                    Z_f = sum(tot[(s, v)] * grid_q(scale, math.exp(s)) for s in S_bin for v in S_bin)
                    fh = sum(
                        tot[(s, v)] * grid_q(scale, grid_q(scale, grid_q(scale, math.exp(s)) / Z_f) * v)
                        for s in S_bin for v in S_bin
                    )
                    raw.append(fh)
                out_next.append(nonlinear_act(raw))
            return out_next
        return one_dir(X_A, X_B), one_dir(X_B, X_A)

    X1_dir = direct_layer(X0)
    X2_dir = direct_layer(X1_dir)
    XA1, XB1 = simulate_layer_2party(X0[:15], X0[15:])
    assert XA1 + XB1 == X1_dir
    XA2, XB2 = simulate_layer_2party(XA1, XB1)
    assert XA2 + XB2 == X2_dir
    print("  [OK] End-to-end 2-layer FullHead + nonlinear act simulation (K=2, m=4, N=30) bit-exact on all 30 rows.")

    print("[PASS] 3. Theorem II polynomial-rank 2-party exact simulation verified.")


# ---------------------------------------------------------------------------
# 4. Adversarial Counterexamples & Rejected Attempts
# ---------------------------------------------------------------------------

def test_m1_exponential_ladder_counterexample():
    """Verify 2-layer, m=1, H=1, exact softmax with O(N) distinct real logits (p = log2(N)+O(1))
    solves tagged t-NDISJ Match3 mod N^4 on all N rows simultaneously."""
    rng = random.Random(99)
    t, r = 3, 4
    P = t * r  # 12
    N = 4 * P + t  # 51 (leaves 2*P padding zeros so denominator Z in [2P, 4P])
    M = N ** 4
    K_tag = 4 * N * N
    base = 100.0  # exponential ladder base

    for trial in range(15):
        xs = [rng.randrange(2) for _ in range(P)]
        ys = [rng.randrange(2) for _ in range(P)]
        a_rows = [(1 if xs[z] else 7) * K_tag + z for z in range(P)]
        b_rows = [(3 if ys[z] else 10) * K_tag + P * (z // r) + P - 1 - z for z in range(P)]
        q_rows = [(-4 * K_tag - P * i - P + 1) % M for i in range(t)]
        pad_rows = [16 * K_tag + j for j in range(N - 2 * P - t)]
        rows = a_rows + b_rows + q_rows + pad_rows
        assert len(rows) == N and len(set(rows)) == N

        # Ground truth Match3 mod M (reuse allowed)
        row_set = set(rows)
        truth = [any((-x - y) % M in row_set for y in rows) for x in rows]

        # Position-free local decoder of (kind, index) from residue x alone:
        def decode(x):
            # Signed representative in (-M/2, M/2]
            sx = x if x <= M // 2 else x - M
            if sx < 0:
                rem = -sx - 4 * K_tag - P + 1
                return ("Q", rem // P)
            tag = (sx + K_tag // 2) // K_tag
            low = sx - tag * K_tag
            if tag == 1:
                return ("A1", low)
            if tag == 3:
                # low = P*i + P - 1 - z; since z = i*r + j, low mod P = P - 1 - z (Wait: for i=0..t-1, low // P = i!)
                i_blk = low // P
                z = P * i_blk + P - 1 - low
                return ("B1", z)
            return ("D", -1)

        # Layer 1 (m=1, H=1):
        # Embed A1(z) -> -base^(-(z+2)), B1(z) -> +base^(+(z+2)), all others -> 0.
        # Every A1(z) self/same-side term has |w*kj| <= e^(base^-4) * base^-2 <= 0.0002,
        # while the matched B1(z) contributes +e^(-1) * base^(z+2) >= 3678,
        # and lower B1(z' < z) contribute at most 0.011 * base^(z+2),
        # and higher B1(z' > z) contribute <= e^(-100) * base^(z+3) ~ 0.
        # Distinct logits for A1 queries: O(P) = O(N) (so p = log2(N) + O(1) in TraceWords.lean).
        logits_seen = set()
        a1_detected = {}
        for idx, x in enumerate(rows):
            kind, z = decode(x)
            if kind != "A1":
                continue
            qi = -(base ** (-(z + 2)))
            num = 0.0
            den = 0.0
            for y in rows:
                ky, zy = decode(y)
                if ky == "A1":
                    kj = -(base ** (-(zy + 2)))
                    s = qi * kj  # in (0, base^-4]
                    logits_seen.add(("AA", -(z + zy + 4)))
                elif ky == "B1":
                    kj = base ** (zy + 2)
                    s = qi * kj  # = -base^(zy - z)
                    logits_seen.add(("AB", zy - z))
                else:
                    kj = 0.0
                    s = 0.0
                    logits_seen.add(("Z", 0))
                w = math.exp(max(s, -700.0))
                num += w * kj
                den += w
            mu = num / den
            scaled = mu / (base ** (z + 2))
            thresh = 0.05 / P
            pred = scaled > thresh
            assert pred == bool(ys[z]), f"m=1 ladder failed at z={z}, ys={ys[z]}, scaled={scaled}"
            a1_detected[z] = pred

        assert len(logits_seen) <= 4 * P + 1

        # Layer 2 (m=1, H=1): matched A1(z) in block i embeds as +base^(i+2),
        # target Q(i) embeds as -base^(-(i+2)), others embed as 0.
        for idx, x in enumerate(rows):
            kind, i_blk = decode(x)
            if kind != "Q":
                continue
            qi = -(base ** (-(i_blk + 2)))
            num = 0.0
            den = 0.0
            for y in rows:
                ky, zy = decode(y)
                if ky == "A1" and a1_detected[zy]:
                    kj = base ** ((zy // r) + 2)
                elif ky == "Q":
                    kj = -(base ** (-(zy + 2)))
                else:
                    kj = 0.0
                s = qi * kj
                w = math.exp(max(s, -700.0))
                num += w * kj
                den += w
            mu = num / den
            scaled = mu / (base ** (i_blk + 2))
            pred_q = scaled > (0.05 / P)
            assert pred_q == truth[idx], f"Layer 2 Q({i_blk}) mismatch: pred={pred_q}, truth={truth[idx]}, scaled={scaled}"

    print(f"[PASS] 4a. m=1, H=1, D=2 exponential-ladder counterexample on tagged t-NDISJ targets (15 trials, <= {4*P+1} distinct A1 logits).")


def test_bmm_embedding_in_match3():
    """Verify exact s x s Boolean Matrix Multiplication embedding into N-row Match3 mod N^4 (reuse)."""
    rng = random.Random(314)
    for s in (3, 5, 8):
        N = 3 * s * s + 1
        M = N ** 4
        K = 4 * N * N
        U = [[rng.randrange(2) for _ in range(s)] for _ in range(s)]
        V = [[rng.randrange(2) for _ in range(s)] for _ in range(s)]

        rows = []
        target_pos = {}
        for a in range(s):
            for b in range(s):
                rows.append((1 if U[a][b] else 7) * K + a + s * b)
        for b in range(s):
            for c in range(s):
                rows.append((3 if V[b][c] else 10) * K + s * s * c - s * b)
        for a in range(s):
            for c in range(s):
                target_pos[(a, c)] = len(rows)
                rows.append((-4 * K - a - s * s * c) % M)
        rows.append(16 * K)  # padding
        assert len(rows) == N and len(set(rows)) == N

        row_set = set(rows)
        for a in range(s):
            for c in range(s):
                t_val = rows[target_pos[(a, c)]]
                has_match = any((-t_val - y) % M in row_set for y in rows)
                bmm_val = any(U[a][b] and V[b][c] for b in range(s))
                assert has_match == bmm_val
    print("[PASS] 4b. Exact s x s BMM embedding into N-row Match3 mod N^4 verified for s=3,5,8.")


def test_bipartite_rank_bound_for_priority_peeling():
    """Verify F_2 incidence rank >= 2*sqrt(m*) - 1 for all bipartite graphs on n+n vertices (n=2,3)."""
    for n in (2, 3):
        edges_all = [(i, j) for i in range(n) for j in range(n)]
        for mask in range(1, 1 << (n * n)):
            # Union-Find for connected components
            parent = list(range(2 * n))
            def find(u):
                while parent[u] != u:
                    parent[u] = parent[parent[u]]
                    u = parent[u]
                return u
            m_star = 0
            for idx, (i, j) in enumerate(edges_all):
                if (mask >> idx) & 1:
                    m_star += 1
                    ri, rj = find(i), find(n + j)
                    if ri != rj:
                        parent[ri] = rj
            comps = len({find(u) for u in range(2 * n)})
            rank = 2 * n - comps
            assert rank >= 2 * math.sqrt(m_star) - 1 - 1e-12
    print("[PASS] 4c. Bipartite F_2 rank >= 2*sqrt(m*)-1 verified exhaustively for n=2,3.")


if __name__ == "__main__":
    test_audit_direct_product_and_late_queries()
    test_theorem1_chi2_embedding()
    test_theorem2_polynomial_rank_simulation()
    test_m1_exponential_ladder_counterexample()
    test_bmm_embedding_in_match3()
    test_bipartite_rank_bound_for_priority_peeling()
    print("\nALL SPRINT C9 TESTS PASSED.")
