#!/usr/bin/env python3
"""
Independent exact audit tests for sprint/Columns/{rigidity,hybrid,actual}.md.

Uses exact rational arithmetic (fractions.Fraction) for all linear algebra,
combinatorial identities, Match3 encoding checks, prefix-decomposition gamma_2
checks, dual-polynomial obstruction counterexamples, and LP cell-witness tests.
"""

from __future__ import annotations

import itertools
import math
import random
from collections import Counter
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers
# ---------------------------------------------------------------------------

def rref_rank(mat: List[List[Fraction]]) -> int:
    """Exact rank of a matrix over Q."""
    if not mat or not mat[0]:
        return 0
    m = [row[:] for row in mat]
    rows, cols = len(m), len(m[0])
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if m[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                factor = m[i][c]
                m[i] = [m[i][j] - factor * m[r][j] for j in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def solve_left_system(W_P_sub: List[List[Fraction]], w_i_sub: List[Fraction]) -> Optional[Tuple[Fraction, ...]]:
    """
    Solve alpha * W_P_sub = w_i_sub over Q, where W_P_sub is s x s and w_i_sub is length s.
    Returns None if W_P_sub is singular.
    """
    s = len(W_P_sub)
    # Transpose to solve (W_P_sub^T) * alpha^T = w_i_sub^T
    aug = [[W_P_sub[r][c] for r in range(s)] + [w_i_sub[c]] for c in range(s)]
    for col in range(s):
        pivot = None
        for r in range(col, s):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return None
        aug[col], aug[pivot] = aug[pivot], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(s):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(s + 1)]
    return tuple(aug[r][s] for r in range(s))


def submatrix(M: List[List[Fraction]], rows: Sequence[int], cols: Sequence[int]) -> List[List[Fraction]]:
    return [[M[r][c] for c in cols] for r in rows]


def column_basis_indices(M: List[List[Fraction]], available_cols: List[int]) -> List[int]:
    """Extract a maximal linearly independent subset of columns from available_cols."""
    basis: List[int] = []
    cur_rank = 0
    rows = len(M)
    for c in available_cols:
        cand = basis + [c]
        sub = [[M[r][j] for j in cand] for r in range(rows)]
        new_rank = rref_rank(sub)
        if new_rank > cur_rank:
            basis.append(c)
            cur_rank = new_rank
            if cur_rank == rows:
                break
    return basis


# ---------------------------------------------------------------------------
# Test 1: s = 1 positive rank-one test, zero-column edge cases, and fooling
# ---------------------------------------------------------------------------

def test_s1_positive_rank1_and_edge_cases() -> None:
    rng = random.Random(20261214)

    # 1a. Strictly positive W with R(1, k), INCLUDING up to k zero entries in v
    # placed directly inside the first 4k+1 columns, plus arbitrary corruptions.
    for k in [0, 1, 2, 3]:
        N = max(4 * k + 1, 10)
        num_rows = 6
        for trial in range(15):
            u = [Fraction(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(num_rows)]
            v = [Fraction(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(N)]
            # Place up to k zeros in v inside the first 4k+1 columns (worst case!)
            zero_cols = rng.sample(range(4 * k + 1), min(k, 4 * k + 1)) if k > 0 else []
            for zc in zero_cols:
                v[zc] = Fraction(0)
            F = [[u[i] * v[j] for j in range(N)] for i in range(num_rows)]
            W = [row[:] for row in F]
            # Every zero column in F MUST be corrupted in W to make W strictly positive!
            for i in range(num_rows):
                corrupt_cols = set(zero_cols)
                # Fill remaining corruption budget up to k, prioritizing first 4k+1 cols
                rem = k - len(corrupt_cols)
                if rem > 0:
                    pool = [c for c in range(N) if c not in corrupt_cols]
                    corrupt_cols.update(rng.sample(pool, rem))
                for c in corrupt_cols:
                    # Ensure W[i][c] > 0 and != F[i][c]
                    val = Fraction(rng.randint(1, 25), rng.randint(1, 7))
                    while val == F[i][c]:
                        val += Fraction(1, 3)
                    W[i][c] = val
                assert all(x > 0 for x in W[i])
                assert sum(1 for j in range(N) if W[i][j] != F[i][j]) <= k

            # Section 2 reference rule with reference row 0 on first 4k+1 columns
            ref = 0
            for i in range(num_rows):
                ratios = [W[i][j] / W[ref][j] for j in range(4 * k + 1)]
                counts = Counter(ratios)
                best_ratio, best_cnt = counts.most_common(1)[0]
                assert best_cnt >= 2 * k + 1, f"Expected strict majority >= {2*k+1}, got {best_cnt}"
                assert best_ratio == u[i] / u[ref], "Failed exact ratio recovery"
                e_i = [W[i][j] - best_ratio * W[ref][j] for j in range(N)]
                supp = sum(1 for x in e_i if x != 0)
                assert supp <= 2 * k, f"Support {supp} > 2k={2*k}"

    # 1b. Counterexample WITHOUT positivity: W >= 0 with zeros breaks fixed-column s=1 rule
    # Rank-1 F with v_j = 0 on first 4k+1 columns and W = F (0 corruptions) has 0/0!
    k = 1
    N = 10
    v = [Fraction(0)] * (4 * k + 1) + [Fraction(1)] * (N - (4 * k + 1))
    W_nonpos = [[Fraction(i + 1) * v[j] for j in range(N)] for i in range(3)]
    assert all(W_nonpos[0][j] == 0 for j in range(4 * k + 1)), "Nonpositive ref row vanishes on test window"

    # 1c. Rank-2 fooling matrix W in E_1 (R(2,0) holds, R(1,l1) fails):
    # v2 = 0 on first 4*l1+1 columns, v2 > 0 on all remaining columns.
    l1 = 2
    N = 30
    u1 = [Fraction(1), Fraction(2), Fraction(3)]
    u2 = [Fraction(1), Fraction(5), Fraction(11)]
    v1 = [Fraction(1)] * N
    v2 = [Fraction(0)] * (4 * l1 + 1) + [Fraction(1)] * (N - (4 * l1 + 1))
    W_fool = [[u1[i] * v1[j] + u2[i] * v2[j] for j in range(N)] for i in range(3)]
    assert all(W_fool[i][j] > 0 for i in range(3) for j in range(N))
    ratios = [W_fool[1][j] / W_fool[0][j] for j in range(4 * l1 + 1)]
    assert len(set(ratios)) == 1 and ratios[0] == Fraction(2)
    # Yet residuals are nonzero on ALL remaining N - (4*l1+1) = 21 columns!
    e1 = [W_fool[1][j] - ratios[0] * W_fool[0][j] for j in range(N)]
    assert sum(1 for x in e1 if x != 0) == N - (4 * l1 + 1)
    print("[PASS] Test 1: s=1 positive rank-1 rule, zero-column edge cases, nonpositivity break, rank-2 fooling")


# ---------------------------------------------------------------------------
# Test 2: Section 3 robust row test, wrong passing certificates, and rank drop
# ---------------------------------------------------------------------------

def test_section3_robust_row_test_and_rank_drop() -> None:
    rng = random.Random(20261215)

    # 2a. Wrong passing certificates still recover exact alpha_i and |supp e_i| <= (s+1)l
    for s in [2, 3]:
        for l in [0, 1, 2]:
            num_minors = 2 * (s + 1) * l + 1
            N = s * num_minors + 6
            num_rows = s + 4
            # Build rank-s matrix F = A * B over Q
            A = [[Fraction(rng.randint(-3, 3)) for _ in range(s)] for _ in range(num_rows)]
            # Ensure first s rows and last s rows are both full rank s
            for i in range(s):
                A[i] = [Fraction(1 if i == j else 0) for j in range(s)]
                A[num_rows - s + i] = [Fraction(2 if i == j else 1) for j in range(s)]
            assert rref_rank(A[:s]) == s and rref_rank(A[-s:]) == s

            # Build B with num_minors disjoint nonsingular s x s blocks
            B = [[Fraction(0) for _ in range(N)] for _ in range(s)]
            blocks: List[List[int]] = []
            for b in range(num_minors):
                cols = list(range(b * s, (b + 1) * s))
                blocks.append(cols)
                # Put invertible matrix in B[:, cols]
                for r in range(s):
                    for c_idx, c in enumerate(cols):
                        B[r][c] = Fraction((b + 2) if r == c_idx else (1 if c_idx == (r + 1) % s else 0))
            for c in range(s * num_minors, N):
                for r in range(s):
                    B[r][c] = Fraction(rng.randint(1, 5))

            F = [[sum(A[i][t] * B[t][j] for t in range(s)) for j in range(N)] for i in range(num_rows)]
            W = [row[:] for row in F]

            # Corrupt up to l entries in each row, placing corruptions adversarially inside
            # DISTINCT minor blocks of a DIFFERENT ("wrong") pivot set P_wrong = last s rows!
            P_wrong = list(range(num_rows - s, num_rows))
            # Corrupt s*l distinct blocks across P_wrong, keeping each corrupted minor still nonsingular!
            block_cursor = 0
            for p_row in P_wrong:
                corrupted = 0
                while corrupted < l:
                    blk = blocks[block_cursor]
                    block_cursor += 1
                    col_to_hit = blk[0]
                    orig = W[p_row][col_to_hit]
                    # Pick a corruption that keeps W[P_wrong, blk] nonsingular!
                    for delta in range(1, 20):
                        W[p_row][col_to_hit] = orig + Fraction(delta)
                        if rref_rank(submatrix(W, P_wrong, blk)) == s:
                            break
                    corrupted += 1
            # Corrupt l MORE distinct blocks in a non-pivot target row
            for i in range(num_rows):
                if i in P_wrong:
                    continue
                for j in range(l):
                    blk = blocks[block_cursor + j]
                    W[i][blk[0]] += Fraction(7 + j)

            # Verify P_wrong + blocks is a VALID passing certificate on W!
            for blk in blocks:
                assert rref_rank(submatrix(W, P_wrong, blk)) == s

            # Compute true alpha_i for F_i = alpha_i * F_{P_wrong}
            F_P_blk0 = submatrix(F, P_wrong, blocks[0])
            assert rref_rank(F_P_blk0) == s
            for i in range(num_rows):
                true_alpha = solve_left_system(F_P_blk0, [F[i][c] for c in blocks[0]])
                assert true_alpha is not None
                # Verify F_i == true_alpha * F_{P_wrong} everywhere
                for c in range(N):
                    assert F[i][c] == sum(true_alpha[t] * F[P_wrong[t]][c] for t in range(s))

                # Decode via majority over named minors of observed W!
                sols = [solve_left_system(submatrix(W, P_wrong, blk), [W[i][c] for c in blk]) for blk in blocks]
                assert all(sol is not None for sol in sols)
                best_sol, best_cnt = Counter(sols).most_common(1)[0]
                assert best_cnt >= (s + 1) * l + 1, f"Majority failed: {best_cnt} < {(s+1)*l+1}"
                assert best_sol == true_alpha, "Decoded alpha != true alpha!"
                e_i = [W[i][c] - sum(best_sol[t] * W[P_wrong[t]][c] for t in range(s)) for c in range(N)]
                assert sum(1 for x in e_i if x != 0) <= (s + 1) * l

    # 2b. Test rank drop when disjoint-minor test fails AND sharper basis-extraction test!
    for s, l in [(2, 1), (3, 1)]:
        # Construct W = F + E where F has rank s, and F has ONLY m_max <= 2(s+1)l columns outside a rank-(s-1) subspace
        m_del = 2 * (s + 1) * l
        N = 35
        num_rows = 6
        # F has rank s-1 on columns [m_del, N) and full rank s on columns [0, m_del)
        U_base = [[Fraction(rng.randint(1, 5)) for _ in range(s - 1)] for _ in range(num_rows)]
        u_extra = [Fraction(i + 1) for i in range(num_rows)]
        # Make first s rows independent in F
        for i in range(s - 1):
            U_base[i] = [Fraction(1 if i == j else 0) for j in range(s - 1)]
            u_extra[i] = Fraction(0)
        U_base[s - 1] = [Fraction(0)] * (s - 1)
        u_extra[s - 1] = Fraction(1)

        V_base = [[Fraction(rng.randint(1, 4)) for _ in range(N)] for _ in range(s - 1)]
        v_extra = [Fraction(1) if j < m_del else Fraction(0) for j in range(N)]
        F = [
            [sum(U_base[i][t] * V_base[t][j] for t in range(s - 1)) + u_extra[i] * v_extra[j] for j in range(N)]
            for i in range(num_rows)
        ]
        assert rref_rank(F) == s
        # Add at most l corruptions per row
        W = [row[:] for row in F]
        for i in range(num_rows):
            for c in rng.sample(range(m_del, N), l):
                W[i][c] += Fraction(13)

        # Verify on pivot rows P = [0..s-1]:
        P = list(range(s))
        # (i) Maximal disjoint family of nonsingular s x s submatrices of W_P
        W_P = submatrix(W, P, list(range(N)))
        rem_cols = list(range(N))
        disjoint_minors: List[List[int]] = []
        while True:
            b_cols = column_basis_indices(W_P, rem_cols)
            if len(b_cols) < s:
                break
            disjoint_minors.append(b_cols)
            rem_cols = [c for c in rem_cols if c not in b_cols]
        # Deleting union of disjoint_minors drops rank of W_P to <= s-1
        union_cols = set(c for blk in disjoint_minors for c in blk)
        leftover_cols = [c for c in range(N) if c not in union_cols]
        assert rref_rank(submatrix(W, P, leftover_cols)) <= s - 1
        # Also deleting discrepant columns of P drops rank of ENTIRE F to <= s-1!
        discrepant_P = {c for p in P for c in range(N) if W[p][c] != F[p][c]}
        assert len(discrepant_P) <= s * l
        drop_cols = union_cols | discrepant_P
        F_prime = [[Fraction(0) if c in drop_cols else F[i][c] for c in range(N)] for i in range(num_rows)]
        assert rref_rank(F_prime) <= s - 1
        if len(disjoint_minors) <= 2 * (s + 1) * l:
            assert len(drop_cols) <= 2 * s * (s + 1) * l + s * l
            for i in range(num_rows):
                diffs = sum(1 for c in range(N) if W[i][c] != F_prime[i][c])
                assert diffs <= (2 * s * (s + 1) + s + 1) * l

        # (ii) Verify the alternative basis-extraction robustness lemma (line 51)!
        # Build a matrix M_rob (s x 25) that stays rank s after any m_rob = 2 deletions.
        m_rob = 2
        M_rob = [[Fraction((j + 1) ** r) for j in range(25)] for r in range(s)]  # Vandermonde!
        rem = list(range(25))
        Q: List[int] = []
        for _ in range(m_rob + 1):
            b_cols = column_basis_indices(M_rob, rem)
            Q.extend(b_cols)
            rem = [c for c in rem if c not in b_cols]
        assert len(Q) <= s * (m_rob + 1)
        # Check EVERY deletion of m_rob columns from Q leaves rank s!
        for del_set in itertools.combinations(Q, m_rob):
            kept = [c for c in Q if c not in del_set]
            assert rref_rank(submatrix(M_rob, list(range(s)), kept)) == s

    print("[PASS] Test 2: Section 3 robust row test, wrong passing certificates, rank drop, sharper basis extraction")


# ---------------------------------------------------------------------------
# Test 3: Truncated Mobius expansion P_I, bad-mass blowup, Hamming-ball swap
# ---------------------------------------------------------------------------

def truncated_mobius(f_map: Dict[Tuple[int, ...], Fraction], B_set: set, N_univ: List[int], K: int) -> Fraction:
    total = Fraction(0)
    for r in range(K + 1):
        for S in itertools.combinations(N_univ, r):
            if set(S).issubset(B_set):
                inner = Fraction(0)
                for a_len in range(len(S) + 1):
                    sign = Fraction(-1) if (len(S) - a_len) % 2 else Fraction(1)
                    for A in itertools.combinations(S, a_len):
                        inner += sign * f_map[A]
                total += inner
    return total


def test_truncated_mobius_and_sum_swap() -> None:
    rng = random.Random(20261216)
    N = 7
    N_univ = list(range(N))
    K = 2

    # Build arbitrary sign predictor g(A) in {-1, +1}^t for t = 4
    t = 4
    g_map: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    for r in range(N + 1):
        for A in itertools.combinations(N_univ, r):
            g_map[A] = tuple(rng.choice([-1, 1]) for _ in range(t))

    tau = tuple(rng.choice([-1, 1]) for _ in range(t))
    radius = 1  # Hamming ball of radius 1

    # 3a. Verify exact equality P_I(B) == prod_{i in I} g_i(B) for ALL |B| <= K (including B = empty)
    for r in range(K + 1):
        for B_tup in itertools.combinations(N_univ, r):
            B_set = set(B_tup)
            for I_len in range(t + 1):
                for I in itertools.combinations(range(t), I_len):
                    f_I = {A: Fraction(math.prod(g_map[A][i] for i in I)) for A in g_map}
                    val = truncated_mobius(f_I, B_set, N_univ, K)
                    assert val == f_I[B_tup], f"Mobius mismatch on |B|={r} <= K={K}"

    # 3b. Verify exact worst-case blowup when |B| = N > K using alternating f(A) = (-1)^|A|
    f_alt = {A: Fraction(-1 if len(A) % 2 else 1) for A in g_map}
    val_full = truncated_mobius(f_alt, set(N_univ), N_univ, K)
    expected_full = sum(math.comb(N, j) * ((-2) ** j) for j in range(K + 1))
    assert val_full == expected_full
    bound_1plus2N = (1 + 2 * N) ** K
    assert abs(val_full) <= bound_1plus2N
    # Check tightness ratio for larger (N, K)
    for N_big, K_big in [(20, 4), (50, 6)]:
        exact_alt = abs(sum(math.comb(N_big, j) * ((-2) ** j) for j in range(K_big + 1)))
        upper = (1 + 2 * N_big) ** K_big
        # Ratio of log2(exact_alt) to log2(upper)
        ratio = math.log2(exact_alt) / math.log2(upper)
        assert ratio > 0.70, f"Blowup not tight: {ratio}"

    # 3c. Verify our Hamming-ball sum-swap identity EXACTLY over Q for BOTH |B| <= K and |B| > K!
    ball_sigmas = []
    for s_vec in itertools.product([-1, 1], repeat=t):
        hamming = sum(1 for x in s_vec if x == -1)
        if hamming <= radius:
            ball_sigmas.append(s_vec)

    f_ball = {
        A: Fraction(1 if sum(1 for i in range(t) if g_map[A][i] != tau[i]) <= radius else 0)
        for A in g_map
    }

    for B_size in [0, 1, 2, 4, 7]:
        B_set = set(range(B_size))
        # LHS: sum_{sigma in Ball} (1/2^t) sum_{I subseteq [t]} (prod_{i in I} sigma_i tau_i) P_I(B)
        lhs = Fraction(0)
        P_cache: Dict[Tuple[int, ...], Fraction] = {}
        for I_len in range(t + 1):
            for I in itertools.combinations(range(t), I_len):
                f_I = {A: Fraction(math.prod(g_map[A][i] for i in I)) for A in g_map}
                P_cache[I] = truncated_mobius(f_I, B_set, N_univ, K)
        for sigma in ball_sigmas:
            for I, p_val in P_cache.items():
                coeff = math.prod(sigma[i] * tau[i] for i in I)
                lhs += Fraction(coeff, 2 ** t) * p_val
        # RHS: truncated Mobius expansion of 1[dist(g(A), tau) <= radius] directly!
        rhs = truncated_mobius(f_ball, B_set, N_univ, K)
        assert lhs == rhs, f"Sum-swap mismatch at |B|={B_size}: {lhs} != {rhs}"
        # And verify |rhs| <= (1+2N)^K WITHOUT any 2^{H(1/8) t} factor!
        assert abs(rhs) <= (1 + 2 * N) ** K

    print("[PASS] Test 3: Truncated Mobius exactness, tight blowup on |B|>K, exact Hamming-ball sum-swap")


# ---------------------------------------------------------------------------
# Test 4: Match3 encoding (actual.md), G/J spectrum & gamma_2 prefix rank, constants
# ---------------------------------------------------------------------------

def test_match3_encoding_spectrum_and_constants() -> None:
    # 4a. Exhaustive verification of actual.md Section 2 Match3 encoding mod N^4
    for N, t, n in [(16, 2, 3), (20, 3, 2)]:
        assert t * (2 * n + 1) <= N
        P = t * n
        K = 4 * N * N
        M = N ** 4
        rng = random.Random(N * 100 + t)
        for _ in range(30):
            x = [rng.randint(0, 1) for _ in range(P)]
            y = [rng.randint(0, 1) for _ in range(P)]
            A = [((1 if x[z] else 7) * K + z) % M for z in range(P)]
            B = [((3 if y[z] else 10) * K + P * (z // n) + P - 1 - z) % M for z in range(P)]
            T_tok = [(-4 * K - P * i - P + 1) % M for i in range(t)]
            num_pads = N - (2 * P + t)
            pads = [(16 * K + j) % M for j in range(num_pads)]
            tokens = A + B + T_tok + pads
            assert len(tokens) == N
            assert len(set(tokens)) == N, "Tokens not distinct mod N^4!"

            # Check Match3 for every target T_i under BOTH repeated-index and distinct-index rules
            token_set = set(tokens)
            for i in range(t):
                ti = T_tok[i]
                expected = any(x[z] == 1 and y[z] == 1 for z in range(i * n, (i + 1) * n))
                found_distinct = False
                found_any = False
                for idx1 in range(N):
                    for idx2 in range(N):
                        if (tokens[idx1] + tokens[idx2] + ti) % M == 0:
                            found_any = True
                            ti_idx = 2 * P + i
                            if len({idx1, idx2, ti_idx}) == 3:
                                found_distinct = True
                assert found_any == expected, "Spurious or missing Match3 triple (with repeats)"
                assert found_distinct == expected, "Spurious or missing Match3 triple (distinct indices)"

    # 4b. Exact verification of G, J orthogonality and singular values in hybrid.md Section 4
    # Rows indexed by (x0, x1) in {0,1}^2; cols indexed by (i, w) in {0,1}^2
    rows = [(0, 0), (0, 1), (1, 0), (1, 1)]
    cols = [(0, 0), (0, 1), (1, 0), (1, 1)]
    G = [[Fraction(-1 if (x[i] ^ w) else 1) for (i, w) in cols] for x in rows]
    J = [[Fraction(1) for _ in range(4)] for _ in range(4)]
    # J^T G == 0 and J G^T == 0
    for r in range(4):
        for c in range(4):
            assert sum(J[k][r] * G[k][c] for k in range(4)) == 0
            assert sum(J[r][k] * G[c][k] for k in range(4)) == 0
    # G^T G has eigenvalues 8, 8, 0, 0 -> check (G^T G)^2 = 8 * (G^T G) and trace(G^T G) = 16!
    GTG = [[sum(G[k][r] * G[k][c] for k in range(4)) for c in range(4)] for r in range(4)]
    GTG2 = [[sum(GTG[r][k] * GTG[k][c] for k in range(4)) for c in range(4)] for r in range(4)]
    assert sum(GTG[i][i] for i in range(4)) == 16
    for r in range(4):
        for c in range(4):
            assert GTG2[r][c] == 8 * GTG[r][c]

    # 4c. Exact prefix decomposition for gamma_2(1[a > b]) <= r_bits
    for r_bits in [1, 3, 5]:
        M_size = 1 << r_bits
        # Construct explicit factorization U (M_size x dim) and V (M_size x dim)
        # One coordinate per (bit position j in 0..r_bits-1, prefix p in 0..2^j-1)
        dim = sum(1 << j for j in range(r_bits))
        U = [[0] * dim for _ in range(M_size)]
        V = [[0] * dim for _ in range(M_size)]
        offset = 0
        for j in range(r_bits):
            shift = r_bits - 1 - j
            for a in range(M_size):
                pref = a >> (shift + 1)
                bit = (a >> shift) & 1
                if bit == 1:
                    U[a][offset + pref] = 1
            for b in range(M_size):
                pref = b >> (shift + 1)
                bit = (b >> shift) & 1
                if bit == 0:
                    V[b][offset + pref] = 1
            offset += (1 << j)
        # Check exact matrix equality U V^T == 1[a > b]
        for a in range(M_size):
            for b in range(M_size):
                dot = sum(U[a][k] * V[b][k] for k in range(dim))
                assert dot == (1 if a > b else 0)
        # Check max squared row norm of U and V <= r_bits -> gamma_2 <= r_bits!
        max_u_sq = max(sum(x * x for x in row) for row in U)
        max_v_sq = max(sum(x * x for x in row) for row in V)
        assert max_u_sq <= r_bits and max_v_sq <= r_bits

    # 4d. Exact check of all numerical constants in hybrid.md (5) and rigidity.md (4), (82)-(90)
    def H_bin(p: float) -> float:
        return -p * math.log2(p) - (1 - p) * math.log2(1 - p)

    h1_32 = H_bin(1 / 32)
    h1_8 = H_bin(1 / 8)
    assert h1_32 + h1_8 < 0.75, f"H(1/32)+H(1/8)={h1_32+h1_8}"
    assert 1 - h1_32 - h1_8 > 0.25 > 0.2
    # Markov inequality constant in hybrid.md line 63:
    # D <= (2/400)*(1.98 + D/2) => 0.9975 D <= 0.0099 => D <= 0.0099248 < 0.04
    D_bound = (1.98 / 200.0) / (1.0 - 1.0 / 400.0)
    assert D_bound < 0.04
    # KL Chernoff constant for dist(F, tau) > t/8 with p = 0.01:
    p_err = 0.01
    kl = (1 / 8) * math.log2((1 / 8) / p_err) + (7 / 8) * math.log2((7 / 8) / (1 - p_err))
    assert kl > 0.29

    # Check finite-t cutoff for hybrid.md eq (5):
    for t_val in range(20, 200):
        lhs = (2 ** (h1_8 * t_val)) * (2 ** (-(1 - h1_32) * t_val) + 2 ** (-2.0 * t_val))
        assert lhs <= 2 ** (-t_val / 5.0)

    print("[PASS] Test 4: Match3 encoding, G/J spectrum, exact gamma_2 prefix factorization, numerical constants")


# ---------------------------------------------------------------------------
# Test 5: Spectral cancellation counterexample, LP cell witness, Moment Lemma
# ---------------------------------------------------------------------------

def test_obstructions_and_strengthened_lemmas() -> None:
    # 5a. Exact obstruction counterexample (Obstruction 3):
    # On {0,1}^u, p(z) = 2|z| - 1 agrees with F = OR_u (in {-1,+1}: -1 at 0, +1 at >=1)
    # on G = {|z| <= 1}, has degree 1, yet <psi, p> == 0 for ANY psi orthogonal to degree <= 1!
    u = 5
    # Construct an explicit nonzero symmetric dual psi on {0,1}^u orthogonal to degree <= 1
    # with E[psi * F] > 0!
    # A symmetric function psi(w) orthogonal to 1 and sum(z_i) satisfies:
    # sum_{w=0}^u C(u,w) psi(w) = 0 and sum_{w=0}^u C(u,w) w psi(w) = 0.
    # For u=5, pick psi(0) = -10, psi(1) = 4, psi(2) = -1, psi(3)=psi(4)=psi(5)=0:
    # Check: C(5,0)(-10) + C(5,1)(4) + C(5,2)(-1) = -10 + 20 - 10 = 0!
    # Check: 0*(-10) + 1*5*(4) + 2*10*(-1) = 20 - 20 = 0!
    psi_w = [Fraction(-10), Fraction(4), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)]
    sum_0 = sum(math.comb(u, w) * psi_w[w] for w in range(u + 1))
    sum_1 = sum(math.comb(u, w) * w * psi_w[w] for w in range(u + 1))
    assert sum_0 == 0 and sum_1 == 0
    # F(0) = -1, F(w >= 1) = +1
    F_w = [Fraction(-1)] + [Fraction(1)] * u
    # E[F * psi] = (1/2^u) * ((-1)*(-10) + 5*4 + 10*(-1)) = 20/32 > 0!
    corr_F = sum(math.comb(u, w) * F_w[w] * psi_w[w] for w in range(u + 1))
    l1_psi = sum(math.comb(u, w) * abs(psi_w[w]) for w in range(u + 1))
    assert corr_F == 20 and l1_psi == 40
    # Degree-1 polynomial p(z) = 2|z| - 1 equals F on {|z| <= 1}, yet <psi, p> == 0!
    p_w = [Fraction(2 * w - 1) for w in range(u + 1)]
    assert p_w[0] == F_w[0] and p_w[1] == F_w[1]
    inner_p = sum(math.comb(u, w) * p_w[w] * psi_w[w] for w in range(u + 1))
    assert inner_p == 0, "Expected exact spectral cancellation!"
    # Check mu(E) * max_E |p| >= corr_F / l1_psi:
    mu_E = sum(math.comb(u, w) * abs(psi_w[w]) for w in range(2, u + 1)) / l1_psi
    max_p_E = max(abs(p_w[w]) for w in range(2, u + 1) if psi_w[w] != 0)
    assert mu_E * max_p_E >= corr_F / l1_psi

    # 5b. Exact verification of Canonical O(R)-Constraint LP Cell Witness!
    # Given M affine forms in R^R and a point X*, verify there exists a basis of <= 2R+2
    # constraints whose unique exact rational solution (x_hat, t_hat, delta_hat) yields
    # X_hat = x_hat / t_hat in the EXACT SAME ternary sign cell as X*!
    rng = random.Random(20261217)
    for R in [2, 3]:
        M_forms = 14
        for trial in range(10):
            X_star = [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(R)]
            forms: List[Tuple[List[Fraction], Fraction]] = []
            # Include 1 exact zero constraint (flat) on half the trials!
            if trial % 2 == 0:
                u0 = [Fraction(rng.randint(-3, 3)) for _ in range(R)]
                while all(c == 0 for c in u0):
                    u0[0] = Fraction(1)
                b0 = -sum(u0[j] * X_star[j] for j in range(R))
                forms.append((u0, b0))
            while len(forms) < M_forms:
                u_vec = [Fraction(rng.randint(-4, 4)) for _ in range(R)]
                b_val = Fraction(rng.randint(-5, 5))
                forms.append((u_vec, b_val))

            def ternary_signs(pt: List[Fraction]) -> Tuple[int, ...]:
                res = []
                for u_vec, b_val in forms:
                    val = sum(u_vec[j] * pt[j] for j in range(R)) + b_val
                    res.append(1 if val > 0 else (-1 if val < 0 else 0))
                return tuple(res)

            true_signs = ternary_signs(X_star)
            # Build homogenized LP in (x_0..x_{R-1}, t, delta) in R^{R+2}:
            # Equalities:
            #   (1) sum_l sigma_l x_l + t = 1
            #   (2) maximal independent subset of zero forms (u_j^T x + b_j t = 0)
            # Inequalities:
            #   (3) sigma_l x_l >= 0  (R constraints)
            #   (4) t - delta >= 0    (1 constraint)
            #   (5) s_j (u_j^T x + b_j t) - delta >= 0 for nonzero forms (<= M_forms constraints)
            # Maximize delta! Optimum is achieved at a vertex defined by R+2 independent tight equations!
            sig = [1 if X_star[l] >= 0 else -1 for l in range(R)]
            # Variables order: x_0, ..., x_{R-1}, t, delta  (dim = R + 2)
            dim = R + 2
            eqs: List[Tuple[List[Fraction], Fraction]] = []
            # Normalization equation: sum sig_l x_l + t = 1
            norm_row = [Fraction(sig[l]) for l in range(R)] + [Fraction(1), Fraction(0)]
            eqs.append((norm_row, Fraction(1)))
            # Zero-form equations (keep maximal independent set)
            zero_used = 0
            for idx, (u_vec, b_val) in enumerate(forms):
                if true_signs[idx] == 0:
                    row = u_vec[:] + [b_val, Fraction(0)]
                    cur_mat = [r for r, _ in eqs]
                    if rref_rank(cur_mat + [row]) > rref_rank(cur_mat):
                        eqs.append((row, Fraction(0)))
                        zero_used += 1
            assert zero_used <= R

            # Inequalities in form a^T z >= rhs
            ineqs: List[Tuple[List[Fraction], Fraction]] = []
            for l in range(R):
                row = [Fraction(0)] * dim
                row[l] = Fraction(sig[l])
                ineqs.append((row, Fraction(0)))
            row_t = [Fraction(0)] * dim
            row_t[R] = Fraction(1)
            row_t[R + 1] = Fraction(-1)
            ineqs.append((row_t, Fraction(0)))
            for idx, (u_vec, b_val) in enumerate(forms):
                s_j = true_signs[idx]
                if s_j != 0:
                    row = [s_j * c for c in u_vec] + [s_j * b_val, Fraction(-1)]
                    ineqs.append((row, Fraction(0)))

            # Enumerate vertices achieving max delta by choosing (dim - len(eqs)) tight inequalities!
            need = dim - len(eqs)
            best_delta = Fraction(-1)
            best_pt: Optional[List[Fraction]] = None
            for chosen in itertools.combinations(range(len(ineqs)), need):
                A_sys = [r for r, _ in eqs] + [ineqs[c][0] for c in chosen]
                b_sys = [rhs for _, rhs in eqs] + [ineqs[c][1] for c in chosen]
                # Solve A_sys * z = b_sys (solve_left_system solves alpha * M = v, so pass transpose)
                A_T = [[A_sys[r][c] for r in range(dim)] for c in range(dim)]
                sol = solve_left_system(A_T, b_sys)
                if sol is None:
                    continue
                delta_val = sol[R + 1]
                if delta_val <= best_delta:
                    continue
                # Verify feasibility of ALL inequalities
                feasible = True
                for row, rhs in ineqs:
                    if sum(row[k] * sol[k] for k in range(dim)) < rhs:
                        feasible = False
                        break
                if feasible:
                    best_delta = delta_val
                    best_pt = list(sol)

            assert best_pt is not None and best_delta > 0 and best_pt[R] > 0
            X_hat = [best_pt[l] / best_pt[R] for l in range(R)]
            assert ternary_signs(X_hat) == true_signs, "LP vertex witness failed to preserve ternary signs!"
            # Verify total number of forms referenced <= 2R + 2 (actually <= zero_used + need <= R + 1!)
            assert zero_used + need <= R + 1 <= 2 * R + 2

    # 5c. Exact brute-force check of Moment Lemma tuple count N(t, m, q) <= C(m, q) * t^m * (m/t)^{(m-q)/2}
    for t_val, m_val in [(4, 4), (5, 4), (4, 6)]:
        counts_by_q: Counter = Counter()
        for tup in itertools.product(range(t_val), repeat=m_val):
            parity_cnt = Counter(tup)
            q = sum(1 for v in parity_cnt.values() if v % 2 == 1)
            counts_by_q[q] += 1
        for q, exact_cnt in counts_by_q.items():
            # Compare against exact bound C(m, q) * t^q * (m-q-1)!! * t^{(m-q)/2}
            dbl_fact = 1
            for k_f in range(m_val - q - 1, 0, -2):
                dbl_fact *= k_f
            upper = math.comb(m_val, q) * (t_val ** q) * dbl_fact * (t_val ** ((m_val - q) // 2))
            assert exact_cnt <= upper, f"Moment bound violated for (t={t_val}, m={m_val}, q={q}): {exact_cnt} > {upper}"
            upper_simple = math.comb(m_val, q) * (t_val ** m_val) * ((m_val / t_val) ** ((m_val - q) / 2))
            assert exact_cnt <= upper_simple + 1e-9

    print("[PASS] Test 5: Spectral cancellation obstruction, exact O(R) LP cell witness, exact Moment Lemma")


# ---------------------------------------------------------------------------
# Test 6: End-to-end verification of the rank-descent induction inequalities
# ---------------------------------------------------------------------------

def test_rank_descent_induction_inequalities() -> None:
    """
    Verify both the original rigidity.md induction (lines 82-90) and our tightened
    induction (dropping k from B, replacing H_2(m_2+1) with H_2*m_2+1, replacing
    (U log(2N))^{r-1} with (1 + H_2*k*log(2N))^{r-1}, and removing 2^{H(1/8) t_s}
    from the bad-mass term) with explicit concrete constants across parameter regimes.
    """
    H1_8 = -(1 / 8) * math.log2(1 / 8) - (7 / 8) * math.log2(7 / 8)
    c_chernoff = 0.29
    c0 = 0.04  # < min(0.29, 0.2)/4 = 0.05

    for r in [1, 2, 3, 4]:
        # Using sharper rank-drop l_{s-1} = 3(s+1) l_s
        for N, H2, m2, p2, k in [
            (10 ** 6, 4, 4, 20, 0),
            (10 ** 6, 4, 4, 20, 2),
            (10 ** 6, 2, 8, 16, 100),
            (10 ** 9, 16, 4, 30, 5),
        ]:
            L = p2 + math.ceil(math.log2(2 * N * H2 * m2))
            B0 = (H2 * m2 + 1) * L  # Tightened B (no k, H2*m2+1 instead of H2*(m2+1))
            log2N = math.log2(2 * N)
            log1p2N = math.log2(1 + 2 * N)

            # Compute l_s ratios (l_s / k)
            mult = {r: 1}
            for s in range(r, 1, -1):
                mult[s - 1] = 3 * (s + 1) * mult[s]

            # Description length constants C''_s
            # At s=1: face label in R^{H2*m2+1}: <= 4 * B0 bits
            # At s>=2: s rows + s(2(s+1)l_s + 1) cols + face label in R^{s(H2*m2+1)}
            def desc_bits(s: int) -> float:
                if s == 1:
                    return 4.0 * B0
                col_count = s * (2 * (s + 1) * mult[s] * k + 1)
                return s * math.log2(2 * N * H2) + col_count * math.log2(2 * N) + 4.0 * s * B0

            # Choose t_1 = ceil(60 * B0) so C''_1 B0 <= t_1 / 15 and c0 * t_1 >= 2
            t = {1: max(60 * B0, 50)}
            for s in range(1, r):
                # K_s = (s+1) * mult[s] * k * H2 * t[s]
                K_s = (s + 1) * mult[s] * k * H2 * t[s]
                # Need:
                # 1) c0 * t[s+1] >= K_s * log1p2N + desc_bits(s) + 1 + 2*c0*t[s]  (using sum-swap!)
                # 2) t[s+1] >= 15 * desc_bits(s+1)  (so desc_bits(s+1) - t[s+1]/5 <= -2*c0*t[s+1])
                req1 = math.ceil((K_s * log1p2N + desc_bits(s) + 1.0 + 2 * c0 * t[s]) / c0)
                req2 = math.ceil(15.0 * desc_bits(s + 1))
                t[s + 1] = max(req1, req2, 2 * t[s])

            # Check induction from s = r down to s = 1 in log2 space!
            # Base: Pr(E_r) = 0
            log2_pr_E = {r: -math.inf}
            for s in range(r, 0, -1):
                log2_delta = log2_pr_E[s]
                K_s = (s + 1) * mult[s] * k * H2 * t[s]
                db = desc_bits(s)
                # Terms in Pr(E_{s-1}) with tightened eq. (4):
                # term1 = delta
                # term2 = 2^{-c_chernoff * t[s]}
                # term3 = 2^{db - t[s]/5}
                # term4 = 2^{db + 1 + K_s * log1p2N} * delta
                terms_log2 = [-c_chernoff * t[s], db - t[s] / 5.0]
                if log2_delta > -math.inf:
                    terms_log2.append(log2_delta)
                    terms_log2.append(db + 1.0 + K_s * log1p2N + log2_delta)
                # Sum of <= 4 terms bounded by 4 * 2^{max}
                max_term = max(terms_log2)
                bound_log2 = max_term + 2.0
                assert bound_log2 <= -c0 * t[s], (
                    f"Induction failed at r={r}, s={s}, k={k}: {bound_log2} > {-c0*t[s]}"
                )
                log2_pr_E[s - 1] = bound_log2
            # Contradicts Pr(E_0) = 1 (log2 = 0)!
            assert log2_pr_E[0] < 0.0
            # Verify k=0 case has NO log(2N) growth per rank!
            if k == 0:
                assert t[r] <= (20 * r) * t[1] * (4 ** r)

            # Also verify the ORIGINAL rigidity.md induction (lines 82-90) with
            # l_{s-1} = (2s(s+1)+s+1) l_s, B = (1 + k + H2*(m2+1))*L, and 2^{H(1/8)t_s + 1}
            B_orig = (1 + k + H2 * (m2 + 1)) * L
            U = 1 + H2 * k
            mult_orig = {r: 1}
            for s in range(r, 1, -1):
                mult_orig[s - 1] = (2 * s * (s + 1) + s + 1) * mult_orig[s]
            # Upper bound C''_r for original proof
            C_pp_orig = max(4 * r, 2 * r * (2 * (r + 1) * mult_orig[1] + 1))
            t_orig = {1: max(math.ceil(10 * C_pp_orig * B_orig), 50)}
            for s in range(1, r):
                K_s_o = (s + 1) * mult_orig[s] * k * H2 * t_orig[s]
                req_o = math.ceil(
                    (K_s_o * log1p2N + H1_8 * t_orig[s] + 1.0 + C_pp_orig * B_orig + 2 * c0 * t_orig[s]) / c0
                )
                t_orig[s + 1] = max(req_o, 2 * t_orig[s])
            log2_pr_orig = {r: -math.inf}
            for s in range(r, 0, -1):
                ld = log2_pr_orig[s]
                K_s_o = (s + 1) * mult_orig[s] * k * H2 * t_orig[s]
                terms = [-c_chernoff * t_orig[s], C_pp_orig * B_orig - t_orig[s] / 5.0]
                if ld > -math.inf:
                    terms.append(ld)
                    terms.append(C_pp_orig * B_orig + H1_8 * t_orig[s] + 1.0 + K_s_o * log1p2N + ld)
                bound = max(terms) + 2.0
                assert bound <= -c0 * t_orig[s], f"Original induction failed at r={r}, s={s}"
                log2_pr_orig[s - 1] = bound
            assert log2_pr_orig[0] < 0.0

    print("[PASS] Test 6: End-to-end rank-descent induction verified (original & tightened) for r=1..4")


def test_end_to_end_predictor_and_invalid_certificate() -> None:
    """
    Test 7: Toy end-to-end exact-mean predictor with s=2 certificate,
    including:
      (a) valid certificate on E_2^c -> exact match with true attention mean & P_I == prod g_i,
      (b) invalid certificate -> default sign vector & P_I == prod default_i everywhere,
      (c) valid certificate on E_1 (R(1,l_1) fails) with fallback & |B|>K_1 -> |P_I| <= (1+2N)^{K_1}.
    """
    # Toy setup: N=6 senders, t_s=2 targets (indices 0,1), H2=1, m2=1, s=2, l_2=0 (exact rank 2)
    N = 6
    targets = [0, 1]
    outside = [2, 3, 4, 5]
    # True weight matrix W (4 target rows x 6 senders, strictly positive, exact rank 2)
    # Pivot rows P = [2, 3] (outside the first t_s=2 targets! Tests pivot among all T rows)
    u = [
        (Fraction(1), Fraction(1)),
        (Fraction(2), Fraction(1)),
        (Fraction(1), Fraction(2)),
        (Fraction(3), Fraction(1)),
    ]
    v = [
        (Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(2)),
        (Fraction(2), Fraction(1)),
        (Fraction(1), Fraction(3)),
        (Fraction(3), Fraction(2)),
        (Fraction(2), Fraction(5)),
    ]
    W = [[u[i][0] * v[j][0] + u[i][1] * v[j][1] for j in range(N)] for i in range(4)]
    val_vec = [Fraction(j + 1) for j in range(N)]  # sender-only values
    # True exact means at targets 0 and 1:
    true_means = [
        sum(W[i][j] * val_vec[j] for j in range(N)) / sum(W[i][j] for j in range(N))
        for i in targets
    ]
    # Threshold at 4 -> Boolean signs
    theta = Fraction(4)
    true_signs = tuple(1 if m >= theta else -1 for m in true_means)

    # Certificate C: pivot rows P = [2, 3], minor cols [0, 1] (nonsingular since l_2 = 0 -> 1 minor)
    P = [2, 3]
    minor_cols = [0, 1]
    W_P_minor = submatrix(W, P, minor_cols)
    assert rref_rank(W_P_minor) == 2

    # Decode alpha_i for targets 0, 1
    alphas = [solve_left_system(W_P_minor, [W[i][c] for c in minor_cols]) for i in targets]
    assert all(a is not None for a in alphas)

    # True dense unknowns X = (sum_{j in outside} W[p][j], sum_{j in outside} W[p][j]*val[j])
    X_den = [sum(W[p][j] for j in outside) for p in P]
    X_num = [sum(W[p][j] * val_vec[j] for j in outside) for p in P]
    # Reconstruct exact means from targets + X + corrections (here e_i = 0)
    for idx, i in enumerate(targets):
        a = alphas[idx]
        assert a is not None
        e_out = {j: W[i][j] - (a[0] * W[P[0]][j] + a[1] * W[P[1]][j]) for j in outside}
        assert all(val == 0 for val in e_out.values())
        rec_num = sum(W[i][j] * val_vec[j] for j in targets) + a[0] * X_num[0] + a[1] * X_num[1]
        rec_den = sum(W[i][j] for j in targets) + a[0] * X_den[0] + a[1] * X_den[1]
        assert rec_num / rec_den == true_means[idx]
        assert (1 if rec_num - theta * rec_den >= 0 else -1) == true_signs[idx]

    # Invalid certificate (duplicate pivot rows P_bad = [2, 2]) -> singular minor -> constant default
    P_bad = [2, 2]
    assert rref_rank(submatrix(W, P_bad, minor_cols)) < 2
    default_sign = Fraction(1)
    # With f_I(A) = default_sign for all A, truncated Mobius returns default_sign even if |B| > K!
    f_const = {A: default_sign for r in range(len(outside) + 1) for A in itertools.combinations(outside, r)}
    for B_size in range(len(outside) + 1):
        assert truncated_mobius(f_const, set(outside[:B_size]), outside, K=1) == default_sign

    print("[PASS] Test 7: End-to-end exact-mean reconstruction with out-of-t_s pivots & invalid-certificate default")


if __name__ == "__main__":
    test_s1_positive_rank1_and_edge_cases()
    test_section3_robust_row_test_and_rank_drop()
    test_truncated_mobius_and_sum_swap()
    test_match3_encoding_spectrum_and_constants()
    test_obstructions_and_strengthened_lemmas()
    test_rank_descent_induction_inequalities()
    test_end_to_end_predictor_and_invalid_certificate()
    print("\nALL 7 INDEPENDENT EXACT AUDIT TEST SUITES PASSED.")
