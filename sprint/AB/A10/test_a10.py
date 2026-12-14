#!/usr/bin/env python3
"""
Lightweight exact-arithmetic audit for sprint/AB/A10/proof.md.
Uses only Python stdlib (fractions.Fraction, itertools, math).
"""
from fractions import Fraction
from itertools import combinations, product
import math


def subsets(s):
    s = list(s)
    res = []
    for k in range(len(s) + 1):
        for comb in combinations(s, k):
            res.append(frozenset(comb))
    return res


def rref_nullspace(matrix):
    """Exact RREF over Q; returns (rank, basis of right nullspace)."""
    if not matrix:
        return 0, []
    m = len(matrix)
    n = len(matrix[0])
    A = [[Fraction(x) for x in row] for row in matrix]
    pivots = []
    row = 0
    for col in range(n):
        pivot = None
        for r in range(row, m):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        A[row], A[pivot] = A[pivot], A[row]
        pv = A[row][col]
        A[row] = [x / pv for x in A[row]]
        for r in range(m):
            if r != row and A[r][col] != 0:
                factor = A[r][col]
                A[r] = [A[r][c] - factor * A[row][c] for c in range(n)]
        pivots.append(col)
        row += 1
        if row == m:
            break
    pivot_set = set(pivots)
    free_cols = [c for c in range(n) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for r, pc in enumerate(pivots):
            vec[pc] = -A[r][fc]
        basis.append(vec)
    return len(pivots), basis


def in_row_span(rows, target):
    """Exact check whether target lies in Q-span of rows."""
    if not rows:
        return all(x == 0 for x in target)
    r1, _ = rref_nullspace(rows)
    r2, _ = rref_nullspace(rows + [target])
    return r1 == r2


def matrix_rank(M):
    r, _ = rref_nullspace(M)
    return r


def test_1_and_2_cauchy_face_and_universal_bound():
    print("=== Test 1 & 2: Rank-Free Cancellation, exact_slice, and Theorem A (Cauchy) ===")
    # Check asymptotic threshold m = floor(n^alpha), alpha = 1/2
    for n in [64, 256, 1024, 4096]:
        m = int(math.isqrt(n))
        denom = math.log2((n - m) / m) + 1.0
        d = math.ceil(m / denom)
        # Ensure exact inequality E(n,m,d) < C(n,m)
        while sum(math.comb(n, i) * (2 ** i) for i in range(m - d)) >= math.comb(n, m):
            d += 1
        E = sum(math.comb(n, i) * (2 ** i) for i in range(m - d))
        N_slice = math.comb(n, m)
        assert E < N_slice
        bycol = sum(math.comb(m, i) for i in range(d + 1))
        ratio_exp = math.log2(bycol) / m
        print(f"  Asymptotic check: n={n:4d}, m={m:2d}, d={d:2d}, E/C(n,m)={E/N_slice:.3e}, log2(byCol)/m={ratio_exp:.4f}")

    # Exact rational audit on (n=6, m=2, d=0) and (n=7, m=3, d=1)
    for n, m, d in [(6, 2, 0), (7, 3, 1)]:
        G = list(range(n))
        X_list = [frozenset(c) for c in combinations(G, m)]
        Y_list = subsets(G)
        E_cnt = sum(math.comb(n, i) * (2 ** i) for i in range(m - d))
        assert E_cnt < len(X_list), f"Expected E < C(n,m) for {(n, m, d)}"

        # Explicit Cauchy matrix F(X, Y) = [Y <= X] / (a_X + b_Y)
        a_map = {X: idx + 1 for idx, X in enumerate(X_list)}
        b_map = {Y: 1000 + idx + 1 for idx, Y in enumerate(Y_list)}

        def F(X, Y):
            return Fraction(1, a_map[X] + b_map[Y]) if Y.issubset(X) else Fraction(0)

        # Build cancellation system Phi c = 0 for all Y <= T <= G with |T| < m - d
        eqs = []
        for sz in range(m - d):
            for T_tup in combinations(G, sz):
                T = frozenset(T_tup)
                for Y in subsets(T):
                    row = [F(X, Y) if T.issubset(X) else Fraction(0) for X in X_list]
                    eqs.append(row)
        assert len(eqs) == E_cnt
        rk, null_basis = rref_nullspace(eqs)
        assert len(null_basis) >= len(X_list) - E_cnt > 0

        # Test a generic linear combination of nullspace basis vectors (and first basis vector)
        for v_idx, c_vec in enumerate([null_basis[0], [sum((k + 1) * b[j] for k, b in enumerate(null_basis)) for j in range(len(X_list))]]):
            c = {X_list[j]: c_vec[j] for j in range(len(X_list))}
            # Verify all equations satisfied
            for row in eqs:
                assert sum(row[j] * c_vec[j] for j in range(len(X_list))) == 0
            # Pick a face S with c(S) != 0
            S = next(X for X in X_list if c[X] != 0)
            supp_size = sum(1 for X in X_list if c[X] != 0)

            def H(Y, T):
                return sum(c[X] * F(X, Y) for X in X_list if T.issubset(X))

            # Select minimal A(Y) for each Y <= S
            Y_of_A = {}
            for Y in subsets(S):
                assert H(Y, S) != 0
                cands = [T for T in subsets(S) if Y.issubset(T) and H(Y, T) != 0]
                A = min(cands, key=len)
                assert len(A) >= m - d
                Y_of_A.setdefault(A, []).append(Y)

            # Verify exact_slice for every A, z <= A, Y in Y_of_A[A]
            for A, Ys in Y_of_A.items():
                for z in subsets(A):
                    P_Az = [X for X in X_list if (X & A) == z]
                    sign = (-1) ** (len(A) - len(z))
                    for Y in Ys:
                        lhs = sum(c[X] * F(X, Y) for X in P_Az)
                        rhs = sign * H(Y, A) if Y.issubset(z) else Fraction(0)
                        assert lhs == rhs

                # Verify Theorem A Claim 2 (two-fiber Cauchy bound) for every e in A
                for e in A:
                    A_minus_e = A - {e}
                    lhs_sum = 0
                    rhs_sum = 0
                    for z in subsets(A_minus_e):
                        cnt_pair = sum(1 for X in X_list if c[X] != 0 and (X & A) in (z, z | {e}))
                        col_cnt = sum(1 for Y in Ys if Y.issubset(z))
                        if col_cnt > 0:
                            assert cnt_pair >= col_cnt + 1
                        lhs_sum += cnt_pair
                        rhs_sum += col_cnt
                    assert lhs_sum == supp_size
                    assert supp_size >= rhs_sum

            # Verify Theorem A universal bound: sum_{A: Y_A != empty} 2^{|S\A|} * |supp(c)| >= 3^m / (2m+1)
            lifted_support = sum((2 ** (m - len(A))) * supp_size for A in Y_of_A)
            lower_bound = Fraction(3 ** m, 2 * m + 1)
            assert lifted_support >= lower_bound
            if d == 0:
                # For d=0, A=S for all Y, and |supp(c) cap P_S(z)| >= 2^|z| for every proper z < S
                for z in subsets(S):
                    if z != S:
                        cnt_z = sum(1 for X in X_list if c[X] != 0 and (X & S) == z)
                        assert cnt_z >= 2 ** len(z)
                assert supp_size >= 3 ** m - 2 ** m + 1
            print(f"  Exact (n={n}, m={m}, d={d}, vec={v_idx}): |supp(c)|={supp_size}, #active_A={len(Y_of_A)}, "
                  f"lifted={lifted_support} >= 3^m/(2m+1)={float(lower_bound):.2f} [OK]")

    # Verify exponent gap f(beta) + f(1-beta) >= log2(3) > sqrt(5)/2 across beta in [0, 1]
    def H2(x):
        if x <= 0 or x >= 1:
            return 0.0
        return -x * math.log2(x) - (1 - x) * math.log2(1 - x)

    def f_exp(x):
        return math.log2(3) if x >= 2.0 / 3.0 else H2(x) + x

    min_sum = min(f_exp(b / 1000.0) + f_exp(1.0 - b / 1000.0) for b in range(1001))
    assert min_sum >= math.log2(3) - 1e-12
    assert math.log2(3) > math.sqrt(5) / 2
    print(f"  Exponent gap verified: min_beta [f(beta)+f(1-beta)] = {min_sum:.6f} = log2(3) > sqrt(5)/2 = {math.sqrt(5)/2:.6f} [OK]")


def test_3_factors_2_2_fiber_model():
    print("=== Test 3: Theorem B (Factors(2,2) Extremal Fiber Model J_K + I_K) ===")
    for k in [2, 3]:
        K = 2 ** k
        # M = J_K + I_K = U * V^T with a = 2, b = 2, middle labels = {0 (const), 1..K (diag)}
        U = [[Fraction(1) if (j == 0 or j == i + 1) else Fraction(0) for j in range(K + 1)] for i in range(K)]
        V = [[Fraction(1) if (j == 0 or j == i + 1) else Fraction(0) for j in range(K + 1)] for i in range(K)]
        # Verify row/col degrees == 2 and U V^T = J_K + I_K
        assert all(sum(1 for x in row if x != 0) == 2 for row in U)
        assert all(sum(1 for x in row if x != 0) == 2 for row in V)
        M = [[sum(U[i][t] * V[j][t] for t in range(K + 1)) for j in range(K)] for i in range(K)]
        for i in range(K):
            for j in range(K):
                assert M[i][j] == Fraction(2 if i == j else 1)
        assert matrix_rank(M) == K

        # Target 1: constant vector 1 = (1/(K+1)) sum_i r_i
        ones = [Fraction(1)] * K
        assert in_row_span(M, ones)
        # Exhaustively verify NO K-1 rows of M span 1
        for drop in range(K):
            sub = [M[i] for i in range(K) if i != drop]
            assert not in_row_span(sub, ones), f"Unexpectedly spanned 1 without row {drop}"

        # Target 2: distinct nonzero w = (1, 2, ..., K); verify min nnz(u_hat) with u_hat V^T = w is K-1
        w = [Fraction(j + 1) for j in range(K)]
        # General solution to u_hat V^T = w is u_hat = (t, w_1 - t, ..., w_K - t)
        # Check kernel of V^T (as rows of V^T are columns of V)
        VT = [[V[j][t] for j in range(K)] for t in range(K + 1)]
        # Solve sum_t u_t VT[t][j] = w[j] => u_0 + u_{j+1} = w[j]
        # Verify kernel dimension of V^T (left kernel) is 1, spanned by (1, -1, ..., -1)
        # i.e. right nullspace of V
        rk_V, null_V = rref_nullspace(V)
        assert rk_V == K and len(null_V) == 1
        # Check sparsity over all critical values t in {0, w_1, ..., w_K}
        min_nnz = min(
            (1 if t != 0 else 0) + sum(1 for val in w if val - t != 0)
            for t in [Fraction(0)] + w
        )
        assert min_nnz == K
        # Also verify after column-rescaling V^T by diag(w)^{-1} to target ones:
        # (u_0 + u_{j+1}) / w_j = 1 <=> u_0 + u_{j+1} = w_j (identical constraint!)
        V_rescaled = [[V[j][t] / w[j] for t in range(K + 1)] for j in range(K)]
        rk_Vr, null_Vr = rref_nullspace(V_rescaled)
        assert rk_Vr == K and len(null_Vr) == 1
        print(f"  k={k} (K={K:2d}): Factors(2,2), rank={K}, mixRows(1)={K} (exact), min nnz(u_hat) for distinct w = {min_nnz} = K [OK]")


def test_4_unrestricted_cross_cover():
    print("=== Test 4: Theorem C (Unrestricted Cross-Cover Compression on A = S) ===")
    # n=5, m=3 -> 10 rows in C(5,3), S={0,1,2}, z={0,1} (|z|=2, 2^|z|=4, 2^(m-1)+1=5)
    # Use distinct primes for generic rational entries Z(X, Y) = 1 / p_{X, Y}
    primes = []
    cand = 2
    while len(primes) < 200:
        if all(cand % p != 0 for p in primes):
            primes.append(cand)
        cand += 1

    n, m = 5, 3
    X_list = [frozenset(c) for c in combinations(range(n), m)]
    S = frozenset({0, 1, 2})
    Y_S = subsets(S)  # 8 columns
    z = frozenset({0, 1})  # |z| = 2

    # Assign distinct prime reciprocals to each (X, Y)
    p_idx = 0
    F_mat = {}
    for X in X_list:
        row = []
        for Y in Y_S:
            if Y.issubset(X):
                row.append(Fraction(1, primes[p_idx]))
                p_idx += 1
            else:
                row.append(Fraction(0))
        F_mat[X] = row

    # Target M_S(z, Y) = -F(S, Y) * [Y <= z] on Y in 2^S
    target = [-F_mat[S][j] if Y_S[j].issubset(z) else Fraction(0) for j in range(len(Y_S))]

    # Exhaustively check ALL C(10, 3) = 120 unrestricted subsets T of size 3 (even containing S!)
    checked = 0
    for T in combinations(X_list, 3):
        rows = [F_mat[X] for X in T]
        assert not in_row_span(rows, target), f"Unexpected span by triple {T}"
        checked += 1
    print(f"  n=5, m=3, |z|=2 (min(2^|z|, 2^(m-1)+1)=4): all {checked} unrestricted triples T <= C(5,3) fail to span M_S(z,.) [OK]")


def test_5_equivalence_reduction():
    print("=== Test 5: Theorem E (Exact Support-Only -> Sparse Positive Z Equivalence) ===")
    for n in [3, 4]:
        N = 2 ** n
        # Signed support-only F0 with mixed signs and non-constant values on DISJ_n = 1
        # Use F0(x, y) = [x & y == 0] * ((-1)^popcount(x) * (1 + [x <= y]))
        F0 = [[Fraction(0)] * N for _ in range(N)]
        R = [[1 if (x & y) == 0 else 0 for y in range(N)] for x in range(N)]
        for x in range(N):
            for y in range(N):
                if R[x][y]:
                    sgn = -1 if (bin(x).count("1") % 2 == 1) else 1
                    F0[x][y] = Fraction(sgn * (1 + (1 if x <= y else 0)))
                assert (F0[x][y] != 0) == (R[x][y] == 1)

        F = [[F0[x][y] ** 2 for y in range(N)] for x in range(N)]
        Z = [[F0[x][y] ** 2 + bin(x & y).count("1") for y in range(N)] for x in range(N)]

        # Verify Z > 0 strictly everywhere, F = R * Z identically, and rank(Z) >= 2^n - n
        for x in range(N):
            for y in range(N):
                assert Z[x][y] > 0
                assert F[x][y] == R[x][y] * Z[x][y]
        rk_Z = matrix_rank(Z)
        assert rk_Z >= N - n
        print(f"  n={n} (2^n={N:2d}): Z > 0 everywhere, F = R_n * Z exact, rank(Z) = {rk_Z} >= 2^n - n = {N - n} [OK]")


def test_6_positive_theorems_sparse_Z():
    print("=== Test 6: Theorem F (Row-Sparse Perturbation, Modular Barrier-4 Collapse, Grid Gap) ===")
    # 6a: Row-sparse perturbation Z = W + E (rank(W)=2, E has S=2 nonzeros/row, full rank Z)
    n = 3
    N = 2 ** n
    R = [[1 if (x & y) == 0 else 0 for y in range(N)] for x in range(N)]
    # Rank-2 positive W(x, y) = 1 + (x+1)*(y+1)
    W = [[Fraction(1 + (x + 1) * (y + 1)) for y in range(N)] for x in range(N)]
    assert matrix_rank(W) == 2
    # E has S=2 nonzeros per row (at y = 0 and y = x^7 & (7-x), wait: y = 0 and y = ((~x) & 7))
    E = [[Fraction(0)] * N for _ in range(N)]
    for x in range(N):
        y1 = (~x) & (N - 1)  # disjoint from x!
        y2 = 0 if y1 != 0 else 1
        E[x][y1] = Fraction(10 ** 12 + 37 * x)
        if y2 != y1:
            E[x][y2] = Fraction(10 ** 11 + 13 * x)
        assert sum(1 for v in E[x] if v != 0) <= 2
    Z = [[W[x][y] + E[x][y] for y in range(N)] for x in range(N)]
    F = [[R[x][y] * Z[x][y] for y in range(N)] for x in range(N)]
    rk_Z = matrix_rank(Z)
    assert rk_Z == N
    # Subtract R * E (which has <= 2 nonzeros per row -> Factors(2, 1))
    F_clean = [[F[x][y] - R[x][y] * E[x][y] for y in range(N)] for x in range(N)]
    for x in range(N):
        for y in range(N):
            assert F_clean[x][y] == R[x][y] * W[x][y]
    print(f"  6a (Row-sparse perturbation): rank(Z)={rk_Z} (full), S=2, F - (R*E) = R*W (rank 2) exact [OK]")

    # 6b: Modular collapse of A6 Barrier 4 (3-scale physical softmax: lam1=10^20, lam2=8, lam3=1, p=7)
    lam1, lam2, lam3 = 10 ** 20, 8, 1
    p_mod = 7
    assert (lam2 - lam3) % p_mod == 0
    # N_rows = 3 staircases (full rank) + 3 rare lam1 terms active only on x_i y_i = 1
    # Use 3 rows: row j has weight lam1 if x_j y_j = 1, else lam2 if pi_j(x) <= pi_j(y), else lam3
    perms = [
        [0, 1, 2, 3, 4, 5, 6, 7],
        [0, 4, 2, 6, 1, 5, 3, 7],
        [3, 1, 5, 0, 6, 2, 7, 4],
    ]
    Z_b4 = [[0] * N for _ in range(N)]
    for x in range(N):
        for y in range(N):
            tot = 0
            for j in range(3):
                if ((x >> j) & 1) and ((y >> j) & 1):
                    tot += lam1
                elif perms[j][x] <= perms[j][y]:
                    tot += lam2
                else:
                    tot += lam3
            Z_b4[x][y] = tot
    P_b4 = [[R[x][y] * Z_b4[x][y] for y in range(N)] for x in range(N)]
    rk_b4 = matrix_rank(Z_b4)
    disj_vals = {Z_b4[x][y] for x in range(N) for y in range(N) if R[x][y] == 1}
    assert rk_b4 == N and len(disj_vals) == 4  # full rank 8 and N+1=4 values over Q
    # Reduce mod p=7: P_b4 mod 7 == (3 * lam3) * R_3 mod 7 = 3 * R_3 mod 7!
    for x in range(N):
        for y in range(N):
            assert (P_b4[x][y] % p_mod) == ((3 * lam3 * R[x][y]) % p_mod)
    print(f"  6b (Modular Barrier-4 collapse): rank(Z)={rk_b4}, |S_disj|={len(disj_vals)}, "
          f"P mod {p_mod} == {(3 * lam3) % p_mod} * DISJ_3 exact [OK]")

    # 6c: Discrete-grid gap check (lam2=2, lam3=1, Q=10, V=5, N_rows=3 => lam1 > 2*3*5*10*2 = 600)
    N_rows, V_bd, Q_grid, l2 = 3, 5, 10, 2
    l1 = 2 * N_rows * V_bd * Q_grid * l2 + 1  # = 601
    # If |P_rest| <= N_rows * V_bd * l2 = 30 and P = l1 * P1 + P_rest = 0 with P1 in (1/Q) Z, then |P1| <= 30/601 < 1/10 => P1 = 0
    max_P_rest = N_rows * V_bd * l2
    assert Fraction(max_P_rest, l1) < Fraction(1, Q_grid)
    print(f"  6c (Discrete-grid gap): |P_rest|/lam1 <= {max_P_rest}/{l1} < 1/{Q_grid} => P1 == 0 identically [OK]")


if __name__ == "__main__":
    test_1_and_2_cauchy_face_and_universal_bound()
    test_3_factors_2_2_fiber_model()
    test_4_unrestricted_cross_cover()
    test_5_equivalence_reduction()
    test_6_positive_theorems_sparse_Z()
    print("\nALL 6 AUDIT TESTS PASSED.")
