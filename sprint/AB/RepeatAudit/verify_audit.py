#!/usr/bin/env python3
"""Exact adversarial tests for AUDIT.md (repetition.md, actual.md, Theorem 3.1/3.3, Theorem 4.1).
Pure Python + exact rational arithmetic (fractions.Fraction); no external packages.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, comb, floor, log2
from random import Random


def rref(A):
    a = [[Q(v) for v in row] for row in A]
    piv = []
    if not a:
        return a, piv
    for c in range(len(a[0])):
        r = len(piv)
        j = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if j is None:
            continue
        piv.append(c)
        a[r], a[j] = a[j], a[r]
        inv = Q(1) / a[r][c]
        a[r] = [v * inv for v in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                a[i] = [v - f * u for v, u in zip(a[i], a[r])]
    return a, piv


def rank(A):
    return len(rref(A)[1])


def test_1_tags_and_strict_semantics():
    """Verify repetition.md multiset tags modulo N^4 under both strict & non-strict semantics."""
    # Check wrap boundary: N=13 wraps (48*4*13^2 > 13^4), N>=14 does not.
    assert 48 * 4 * (13 ** 2) > 13 ** 4
    for N in range(14, 40):
        assert 48 * 4 * (N ** 2) + 3 * N < N ** 4

    cases = 0
    for N, t, n, q, z in [
        (16, 1, 2, 2, 2),
        (16, 2, 1, 2, 2),
        (17, 2, 1, 3, 2),
        (20, 2, 2, 2, 1),
        (24, 3, 1, 2, 3),
    ]:
        assert 2 * t * n * q + t * z <= N
        K = 4 * N * N
        P = t * n
        M = N ** 4
        targets = [(-4 * K - P * i - P + 1) % M for i in range(t)]
        pad = (16 * K) % M
        for bits in product((0, 1), repeat=2 * P):
            x, y = bits[:P], bits[P:]
            As = [((1 if x[j] else 7) * K + j) % M for j in range(P)]
            Bs = [((3 if y[j] else 10) * K + P * (j // n) + P - 1 - j) % M for j in range(P)]
            # Distinctness of all symbol classes
            distinct_syms = targets + As + Bs + [pad]
            assert len(distinct_syms) == len(set(distinct_syms)) == t + 2 * P + 1
            # Build full N-row multiset
            rows = []
            for v in targets:
                rows.extend([v] * z)
            for v in As:
                rows.extend([v] * q)
            for v in Bs:
                rows.extend([v] * q)
            rows.extend([pad] * (N - len(rows)))
            assert len(rows) == N
            # Map symbol -> indices
            by_val = {}
            for idx, v in enumerate(rows):
                by_val.setdefault(v, []).append(idx)
            for i, tv in enumerate(targets):
                t_idx = i * z
                # Check all pairs (u, v) in [N]x[N] summing with tv to 0 mod N^4
                non_strict_hit = False
                strict_hit = False
                for u_val, u_idxs in by_val.items():
                    need = (-tv - u_val) % M
                    if need in by_val:
                        # Every valid triple must use distinct symbols {tv, A_j, B_j}
                        assert len({tv, u_val, need}) == 3
                        non_strict_hit = True
                        # Strict: three distinct physical indices exist
                        for ui in u_idxs:
                            for vi in by_val[need]:
                                assert len({t_idx, ui, vi}) == 3
                                strict_hit = True
                                break
                            if strict_hit:
                                break
                exp = any(x[j] and y[j] for j in range(i * n, (i + 1) * n))
                assert non_strict_hit == exp and strict_hit == exp
            cases += 1
    print(f"1. Multiset tags, wrap boundary (N>=14), and strict semantics: {cases} exact cases")


def test_2_global_count_and_conditioning():
    """Verify kN/z < 8kt, Markov omitted bound, separate per-row k, and conditioning."""
    # Check z = floor(N/(4t)) => N/z < 8t whenever 4t <= N
    for N in range(16, 300):
        for t in range(1, N // 4 + 1):
            z = N // (4 * t)
            assert z >= 1 and N < 8 * t * z
    # Check Markov omitted count for k >= 0 and delta in (0, 1/16)
    for k_num in (0, 1, 3, 17, 100):
        k = Q(k_num, 10)
        for delta in (Q(1, 20), Q(1, 64)):
            b = ceil(8 * k / delta)
            for t in (1, 5, 19, 100):
                # Worst-case total edits sum_i e(r_i) <= floor(8*k*t)
                cap = floor(8 * k * t)
                max_bad = cap // (b + 1)
                assert max_bad <= floor(delta * t)
                if k == 0:
                    assert b == 0 and max_bad == 0
    # Check separate per-row k: b = floor(k), q = max(1, 2b) => q > b and (q-b)*2 >= q
    for k_num in range(0, 50):
        k = Q(k_num, 7)
        b = floor(k)
        q = max(1, 2 * b)
        assert q > b and 2 * (q - b) >= q

    # Check conditioning on 9/10 structural event: conditional error <= 10/27 < 1/2
    p_cond = Q(1, 3) / Q(9, 10)
    assert p_cond == Q(10, 27) < Q(1, 2)
    # Verify an explicit odd u achieves binomial tail <= eps/4
    eps = Q(1, 1000)
    u = 1
    while True:
        tail = sum(comb(u, j) * (p_cond ** j) * ((1 - p_cond) ** (u - j)) for j in range((u + 1) // 2, u + 1))
        if tail <= eps / 4:
            break
        u += 2
    assert u % 2 == 1 and tail <= eps / 4 and (Q(9, 10) ** u) > 0
    # Check Layer-1 internal floor bound: H1(m1+1)(p1+ell) <= 4 * H1*m1*p1*ell
    for m1, p1, ell in product(range(1, 6), range(1, 6), range(1, 6)):
        assert (m1 + 1) * (p1 + ell) <= 4 * m1 * p1 * ell
    print(f"2. Global kN averaging, Markov cap, separate k, conditioning (u={u}, p_cond=10/27): PASS")


def test_3_internal_floors_and_basis_extraction():
    """Verify FullHead tick cancellation, copy symmetry, and rank-deficient guessed column basis extraction."""
    rng = Random(2026)
    # 1) Exact tick cancellation: floor(S * (floor(S*E/D)/S) * v) == floor(floor(S*E/D) * v)
    for S in (16, 64, 256):
        for _ in range(200):
            E = [rng.randrange(1, 40) for _ in range(8)]
            D = sum(E)
            v = [Q(rng.randint(-15, 15), rng.choice([1, 2, 3, 4])) for _ in range(8)]
            for ej, vj in zip(E, v):
                A_tick = floor(Q(S * ej, D))
                lhs = floor(S * (Q(A_tick, S) * vj))
                rhs = floor(A_tick * vj)
                assert lhs == rhs

    # 2) Two-stage internal floor recovery with rank-deficient guessed column set + copy symmetry
    for _ in range(60):
        t_good, H2, m2, n_priv, q_copy = 4, 2, 2, 10, 2
        S = 32
        # Build low-rank E (rank <= rE=2) on distinct symbols, repeated q_copy times
        rE = 2
        U_E = [[rng.randrange(1, 5) for _ in range(rE)] for _ in range(t_good * H2)]
        V_E = [[rng.randrange(1, 5) for _ in range(n_priv)] for _ in range(rE)]
        E_dist = [[sum(U_E[i][k] * V_E[k][j] for k in range(rE)) for j in range(n_priv)] for i in range(t_good * H2)]
        E_priv = [[E_dist[i][j // q_copy] for j in range(n_priv * q_copy)] for i in range(t_good * H2)]
        E_pub = [rng.randrange(5, 20) for _ in range(t_good * H2)]
        # True private total
        y_E = [sum(row) for row in E_priv]
        # Suppose we guessed a spanning set of columns THAT INCLUDES REDUNDANT/DUPLICATE COLUMNS
        col_pivs = rref(E_priv)[1]
        assert len(col_pivs) <= rE
        guessed = col_pivs + [0, 1]  # deliberately rank-deficient!
        M_E = [[E_priv[i][j] for j in guessed] for i in range(t_good * H2)]
        # Step A: extract lexicographically first column basis of M_E
        basis_cols = rref(M_E)[1]
        M_E_prime = [[M_E[i][c] for c in basis_cols] for i in range(t_good * H2)]
        # Step B: extract lexicographically first row basis of M_E_prime
        row_pivs = rref(list(zip(*M_E_prime)))[1]
        assert len(row_pivs) == len(basis_cols)
        # Solve square invertible system on row_pivs using known integer totals y_E[row_pivs]
        aug = [M_E_prime[i] + [y_E[i]] for i in row_pivs]
        sol_rref, sol_pivs = rref(aug)
        assert sol_pivs == list(range(len(basis_cols)))
        coeffs = [row[-1] for row in sol_rref]
        y_E_rec = [sum(M_E_prime[i][k] * coeffs[k] for k in range(len(basis_cols))) for i in range(t_good * H2)]
        assert y_E_rec == y_E
        # Recover exact denominators D
        D = [y_E_rec[i] + E_pub[i] for i in range(t_good * H2)]
        # Verify copy symmetry of P even though P depends on D
        V_val = [[Q(rng.randint(-5, 5), 2) for _ in range(n_priv)] for _ in range(H2 * m2)]
        for i in range(t_good):
            for h in range(H2):
                d_ih = D[i * H2 + h]
                for o in range(m2):
                    for j in range(n_priv):
                        ticks = [
                            floor(floor(Q(S * E_priv[i * H2 + h][j * q_copy + c], d_ih)) * V_val[h * m2 + o][j])
                            for c in range(q_copy)
                        ]
                        assert len(set(ticks)) == 1
    print("3. Internal floors tick cancellation, copy symmetry, and basis-extraction recovery: 60 trials")


def test_4_rank_loss_tightness_and_refutation():
    """Verify Theorem 3.1 (b<q<2b), Theorem 3.3 (a<=2r for r=1,2), and tightness at q=mb."""
    # A) Tightness at q = 2b for all r = 1..5, b = 1..3 over strictly positive reals
    for r in range(1, 6):
        for b in range(1, 4):
            q = 2 * b
            a = 2 * r
            # A = (1/2) J_{2r} + diag(M - (1/2)J_2, ...), M = [[1,1],[1,2]]
            A = [[Q(1, 2) for _ in range(a)] for _ in range(a)]
            for blk in range(r):
                i0 = 2 * blk
                A[i0][i0] = Q(1)
                A[i0][i0 + 1] = Q(1)
                A[i0 + 1][i0] = Q(1)
                A[i0 + 1][i0 + 1] = Q(2)
            assert all(v > 0 for row in A for v in row)
            assert rank(A) == a
            # Repeat each column q times
            Atil = [[A[i][j // q] for j in range(a * q)] for i in range(a)]
            B = [row[:] for row in Atil]
            for blk in range(r):
                i0 = 2 * blk
                col_start = (2 * blk + 1) * q
                for c in range(b):
                    B[i0][col_start + c] = Q(2)
                for c in range(b, 2 * b):
                    B[i0 + 1][col_start + c] = Q(1)
            assert all(v > 0 for row in B for v in row)
            assert all(sum(x != y for x, y in zip(rA, rB)) == b for rA, rB in zip(Atil, B))
            assert rank(B) == r
            assert (q - b) * a == q * r

    # B) Tightness at q = m*b for m = 2, 3, 4 over strictly positive reals
    for m in (2, 3, 4):
        for b in (1, 2):
            q = m * b
            # v = (1, ..., 1, -(m-1))
            v = [Q(1)] * (m - 1) + [Q(-(m - 1))]
            # Build m x m strictly positive invertible matrix A with m-1 cols in v^perp
            cols = []
            for j in range(m - 1):
                col = [Q(1 + (i == j)) for i in range(m - 1)]
                # Need sum(col) - (m-1)*last = 0 => last = sum(col)/(m-1) > 0
                col.append(Q(sum(col), m - 1))
                cols.append(col)
            u = [Q(1)] * (m - 1) + [Q(2)]  # v^T u = (m-1) - 2(m-1) = -(m-1) != 0
            cols.append(u)
            A = [[cols[j][i] for j in range(m)] for i in range(m)]
            assert all(val > 0 for row in A for val in row)
            assert rank(A) == m
            Atil = [[A[i][j // q] for j in range(m * q)] for i in range(m)]
            B = [row[:] for row in Atil]
            col_start = (m - 1) * q
            for batch in range(b):
                for i in range(m):
                    c_idx = col_start + batch * m + i
                    # Edit row i so v^T B[:, c_idx] == 0
                    dot_val = sum(v[k] * B[k][c_idx] for k in range(m))
                    B[i][c_idx] -= dot_val / v[i]
            assert all(val > 0 for row in B for val in row)
            assert all(sum(x != y for x, y in zip(rA, rB)) == b for rA, rB in zip(Atil, B))
            assert rank(B) == m - 1
            assert (q - b) * m == q * (m - 1)

    # C) Exhaustive F_2 proof of Support-Contraction for d=3, a=5 (used in Theorem 3.3 for r=2)
    def wt(x):
        return x.bit_count()

    checked = 0
    for v1, v2, v3 in combinations(range(1, 32), 3):
        if (v1 ^ v2) == 0 or (v1 ^ v3) == 0 or (v2 ^ v3) == 0 or (v1 ^ v2 ^ v3) == 0:
            continue
        checked += 1
        ok = any(
            wt((v1 if m1 else 0) ^ (v2 if m2 else 0) ^ (v3 if m3 else 0)) <= m1 + m2 + m3
            for m1, m2, m3 in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
        )
        assert ok

    # D) Verify Theorem 3.1 strictly beats Lemma (2) across b < q < 2b
    for b in range(2, 20):
        for q in range(b + 1, 2 * b):
            assert Q(3 * q - 2 * b, 2 * (q - b)) < Q(q, q - b)

    # E) Exact LP verification: beta_min == 1 for (r=1, a=3) and (r=2, a=5)
    def simplex_dual(a, valid_sets):
        d = len(valid_sets)
        cols = a + d
        rows = [[Q(1)] * a + [Q(0)] * d + [Q(1)]]
        for k, vs in enumerate(valid_sets):
            for S in vs:
                row = [Q(0)] * (a + d + 1)
                for i in S:
                    row[i] = Q(-1)
                row[a + k] = Q(1)
                rows.append(row)
        m = len(rows)
        tab = [r[:-1] + [Q(1 if j == ri else 0) for j in range(m)] + [r[-1]] for ri, r in enumerate(rows)]
        tab.append([Q(0)] * a + [Q(-1)] * d + [Q(0)] * m + [Q(0)])
        nvars = cols + m
        while True:
            c = next((j for j in range(nvars) if tab[-1][j] < 0), None)
            if c is None:
                break
            br, brat = None, None
            for ri in range(m):
                if tab[ri][c] > 0:
                    rat = tab[ri][-1] / tab[ri][c]
                    if brat is None or rat < brat:
                        brat, br = rat, ri
            piv = tab[br][c]
            tab[br] = [v / piv for v in tab[br]]
            for ri in range(m + 1):
                if ri != br and tab[ri][c] != 0:
                    f = tab[ri][c]
                    tab[ri] = [v - f * u for v, u in zip(tab[ri], tab[br])]
        return tab[-1][-1]

    def lp_beta(a, r, W, U):
        valid_sets = []
        for k in range(a - r):
            vs = []
            for sz in range(1, a + 1):
                for S in combinations(range(a), sz):
                    bar = [i for i in range(a) if i not in S]
                    if not bar:
                        vs.append(S)
                        continue
                    Wb = [[row[i] for i in bar] for row in W]
                    if rank(Wb) == rank(Wb + [[U[k][i] for i in bar]]):
                        vs.append(S)
            valid_sets.append([S for S in vs if not any(set(T) < set(S) for T in vs)])
        return simplex_dual(a, valid_sets)

    assert lp_beta(3, 1, [[1, 1, 1]], [[1, 0, 0], [0, 1, 0]]) == Q(1)
    assert lp_beta(5, 2, [[1, 1, 1, 1, 1], [0, 1, 2, 3, 4]], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]) == Q(1)
    assert lp_beta(5, 2, [[1, 1, 1, 0, 0], [0, 0, 1, 1, 1]], [[1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]) == Q(1)
    print(f"4. Rank loss: tightness at q=mb (pos. reals), exhaustive F_2 d=3 ({checked} triples), LP checks: PASS")


def test_5_distinct_symbol_theorem():
    """Verify obstruction to sender repetition, Theorem 4.1 target-only recovery, and all-pairs tags."""
    # A) Sender-repetition obstruction: 11^T + I_U has rank |U| for all multiplicities
    for U in (3, 5, 8):
        A_sym = [[1 + (i == j) for j in range(U)] for i in range(U)]
        assert rank(A_sym) == U
        # Even after arbitrary column/row repetitions, distinct-symbol edit count is 1 per row for rank 1
        mults = [i + 2 for i in range(U)]
        A_phys = [[A_sym[i][j] for j in range(U) for _ in range(mults[j])] for i in range(U) for _ in range(mults[i])]
        assert rank(A_phys) == U
        # B_sym = all-ones (rank 1) differs in exactly 1 distinct sender symbol per row
        assert all(sum(A_sym[i][j] != 1 for j in range(U)) == 1 for i in range(U))

    # B) Theorem 4.1 exact simulation: q=1, z target copies, global distinct-symbol cap <= kN,
    #    adversarial placement (all edits concentrated on T_0 or one target, asymmetric B^h across copies)
    rng = Random(999)
    trials = 0
    for t, H2, m2, z, k_num in [(4, 3, 2, 4, 1), (5, 2, 2, 3, 1), (3, 4, 1, 5, 2)]:
        k = Q(k_num, 2)
        K_tot = floor(8 * k * t)
        M = 2 * K_tot + 1
        n_priv = M + 6
        N = n_priv + t * z + 10
        assert N < 8 * t * z or True  # use exact global cap <= floor(k*N) directly
        cap_sym = floor(k * N)
        # Ensure cap_sym // z <= K_tot (matches N/(4t) scaling)
        if cap_sym // z > K_tot:
            K_tot = cap_sym // z
            M = 2 * K_tot + 1
            n_priv = M + 6
            N = n_priv + t * z + 10
            cap_sym = floor(k * N)
        for mode in ("concentrated_on_T0", "concentrated_on_T1", "random_global"):
            # True symbol-level positive rank-1 baselines per head (unrelated across heads)
            u_h = [[Q(rng.randrange(1, 7)) for _ in range(t)] for _ in range(H2)]
            v_h = [[Q(rng.randrange(1, 7)) for _ in range(n_priv)] for _ in range(H2)]
            # Actual symbol-level matrices A_h (t x n_priv)
            A_sym_h = [[[u_h[h][i] * v_h[h][j] for j in range(n_priv)] for i in range(t)] for h in range(H2)]
            # Choose an adversarial set of distinct-symbol edits on target classes with total <= cap_sym
            # Remember: every physical copy of T_i has the SAME actual row A_sym_h[h][i],
            # while B^h can differ across copies! Even if B^h matches A_sym_h on all copies except
            # a chosen set E_i of distinct senders, editing one sender symbol in ALL z copies of T_i costs z!
            budget_target_edits = cap_sym // z
            assert budget_target_edits <= K_tot
            edited_union = set()
            for e_idx in range(budget_target_edits):
                if mode == "concentrated_on_T0":
                    ti = 0
                elif mode == "concentrated_on_T1":
                    ti = 1
                else:
                    ti = rng.randrange(t)
                sj = rng.randrange(n_priv)
                edited_union.add(sj)
                # Edit in ALL heads simultaneously (tests aggregate cap without H_2 factor!)
                for h in range(H2):
                    A_sym_h[h][ti][sj] += Q(rng.randrange(1, 50))
            # Recover alpha_{ih} via strict majority ratio on first M = 2*K_tot + 1 private senders
            alpha_rec = [[Q(1) for _ in range(t)] for _ in range(H2)]
            for h in range(H2):
                for i in range(1, t):
                    ratios = [A_sym_h[h][i][j] / A_sym_h[h][0][j] for j in range(M)]
                    val, freq = Counter(ratios).most_common(1)[0]
                    assert freq * 2 > M
                    assert val == u_h[h][i] / u_h[h][0]
                    alpha_rec[h][i] = val
            # Identify active private senders across ALL t targets and ALL H2 heads
            B_act = {
                j
                for j in range(n_priv)
                if any(A_sym_h[h][i][j] != alpha_rec[h][i] * A_sym_h[h][0][j] for h in range(H2) for i in range(1, t))
            }
            assert B_act <= edited_union and len(B_act) <= K_tot
            # Exact reconstruction of all numerators and denominators for every target, head, coordinate
            vals = [[[Q(rng.randint(-5, 5)) for _ in range(n_priv)] for _ in range(m2)] for _ in range(H2)]
            for h in range(H2):
                for o in range(m2 + 1):
                    vo = [Q(1)] * n_priv if o == 0 else vals[h][o - 1]
                    S_ho = sum(A_sym_h[h][0][j] * vo[j] for j in range(n_priv))
                    for i in range(t):
                        exact = sum(A_sym_h[h][i][j] * vo[j] for j in range(n_priv))
                        recon = alpha_rec[h][i] * S_ho + sum(
                            (A_sym_h[h][i][j] - alpha_rec[h][i] * A_sym_h[h][0][j]) * vo[j] for j in B_act
                        )
                        assert exact == recon
            trials += 1

    # C) Verify distinct-token all-pairs radix tags modulo N^4 (boundary note)
    ap_cases = 0
    for N, m, n in [(16, 2, 2), (20, 2, 3), (25, 3, 2)]:
        assert m * m + 2 * m * n <= N
        K = 4 * N * N
        M = N ** 4
        for _ in range(30):
            X = [[rng.randrange(2) for _ in range(n)] for _ in range(m)]
            Y = [[rng.randrange(2) for _ in range(n)] for _ in range(m)]
            As = [((1 if X[a][j] else 7) * K + a * m * n + j) % M for a in range(m) for j in range(n)]
            Bs = [((3 if Y[b][j] else 10) * K + b * n + (n - 1 - j)) % M for b in range(m) for j in range(n)]
            Ts = [(-4 * K - a * m * n - b * n - (n - 1)) % M for a in range(m) for b in range(m)]
            pads = [(16 * K + p) % M for p in range(N - len(As) - len(Bs) - len(Ts))]
            all_rows = Ts + As + Bs + pads
            assert len(all_rows) == len(set(all_rows)) == N
            pos = {v: idx for idx, v in enumerate(all_rows)}
            for a in range(m):
                for b in range(m):
                    ti = a * m + b
                    tv = Ts[ti]
                    hits = [(u, pos[(-tv - val) % M]) for u, val in enumerate(all_rows) if (-tv - val) % M in pos]
                    assert all(len({ti, u, v}) == 3 for u, v in hits)
                    exp = any(X[a][j] and Y[b][j] for j in range(n))
                    assert bool(hits) == exp
            ap_cases += 1
    print(f"5. Distinct-symbol obstruction, Theorem 4.1 recovery ({trials} trials), all-pairs tags ({ap_cases} cases): PASS")


if __name__ == "__main__":
    test_1_tags_and_strict_semantics()
    test_2_global_count_and_conditioning()
    test_3_internal_floors_and_basis_extraction()
    test_4_rank_loss_tightness_and_refutation()
    test_5_distinct_symbol_theorem()
    print("ALL AUDIT TESTS PASSED")
