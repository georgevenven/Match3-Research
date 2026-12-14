#!/usr/bin/env python3
"""Adversarial verification and sharp-barrier tests for sprint/binary.md and imports (pure stdlib)."""

from __future__ import annotations

import itertools
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80


def H2(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def D2(u: float, v: float) -> float:
    return u * math.log2(u / v) + (1.0 - u) * math.log2((1.0 - u) / (1.0 - v))


def T_binom(m: int, j: int) -> int:
    return sum(math.comb(m, i) for i in range(min(j, m) + 1))


def mat_rank_float(A: list[list[float]], tol: float = 1e-9) -> int:
    """Gaussian elimination with partial pivoting."""
    if not A or not A[0]:
        return 0
    M = [row[:] for row in A]
    m, n = len(M), len(M[0])
    rank = 0
    col = 0
    while rank < m and col < n:
        piv = max(range(rank, m), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) <= tol:
            col += 1
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        for r in range(rank + 1, m):
            f = M[r][col] / pv
            if f != 0.0:
                for c in range(col, n):
                    M[r][c] -= f * M[rank][c]
        rank += 1
        col += 1
    return rank


def mat_det_float(A: list[list[float]]) -> float:
    n = len(A)
    M = [row[:] for row in A]
    sign = 1.0
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(M[r][i]))
        if abs(M[piv][i]) == 0.0:
            return 0.0
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            sign = -sign
        pv = M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / pv
            for c in range(i, n):
                M[r][c] -= f * M[i][c]
    det = sign
    for i in range(n):
        det *= M[i][i]
    return det


def mat_det_exact(A: list[list[Fraction]]) -> Fraction:
    n = len(A)
    M = [row[:] for row in A]
    sign = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if M[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            sign = -sign
        pv = M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / pv
            if f != 0:
                for c in range(i, n):
                    M[r][c] -= f * M[i][c]
    det = sign
    for i in range(n):
        det *= M[i][i]
    return det


def solve_linear_system(B: list[list[float]], rhs_cols: list[list[float]]) -> list[list[float]]:
    """Solve B * X = rhs_cols where B is k x k and rhs_cols is k x n."""
    k = len(B)
    n = len(rhs_cols[0])
    aug = [B[i][:] + rhs_cols[i][:] for i in range(k)]
    for i in range(k):
        piv = max(range(i, k), key=lambda r: abs(aug[r][i]))
        aug[i], aug[piv] = aug[piv], aug[i]
        pv = aug[i][i]
        for c in range(i, k + n):
            aug[i][c] /= pv
        for r in range(k):
            if r != i and aug[r][i] != 0.0:
                f = aug[r][i]
                for c in range(i, k + n):
                    aug[r][c] -= f * aug[i][c]
    return [row[k:] for row in aug]


def max_volume_basis(cols: list[list[float]], tol: float = 1e-12) -> tuple[list[int], list[list[float]]]:
    """Select a max-volume column basis (every column has coordinates |c_j| <= 1)."""
    m = len(cols)
    n = len(cols[0])
    # Pick maximal independent row subset via greedy Gram-Schmidt
    chosen_rows: list[int] = []
    basis_vecs: list[list[float]] = []
    while True:
        best_r = -1
        best_nrm = tol
        best_v: list[float] | None = None
        for r in range(m):
            if r in chosen_rows:
                continue
            v = cols[r][:]
            for bv in basis_vecs:
                dot = sum(x * y for x, y in zip(v, bv))
                v = [x - dot * y for x, y in zip(v, bv)]
            nrm = math.sqrt(sum(x * x for x in v))
            if nrm > best_nrm:
                best_nrm = nrm
                best_r = r
                best_v = v
        if best_r == -1 or best_v is None:
            break
        chosen_rows.append(best_r)
        basis_vecs.append([x / best_nrm for x in best_v])

    k = len(chosen_rows)
    if k == 0:
        return [], []
    sub = [cols[r][:] for r in chosen_rows]  # k x n

    if math.comb(n, k) <= 4000:
        best_cols: list[int] = []
        best_det = -1.0
        for comb in itertools.combinations(range(n), k):
            B = [[sub[r][c] for c in comb] for r in range(k)]
            d = abs(mat_det_float(B))
            if d > best_det:
                best_det = d
                best_cols = list(comb)
    else:
        # Greedy init + swap maximization until |coords| <= 1
        best_cols = []
        cbvs: list[list[float]] = []
        for _ in range(k):
            bc = -1
            bn = -1.0
            bv_best: list[float] = []
            for c_idx in range(n):
                if c_idx in best_cols:
                    continue
                v = [sub[r][c_idx] for r in range(k)]
                for bv in cbvs:
                    dot = sum(x * y for x, y in zip(v, bv))
                    v = [x - dot * y for x, y in zip(v, bv)]
                nrm = math.sqrt(sum(x * x for x in v))
                if nrm > bn:
                    bn = nrm
                    bc = c_idx
                    bv_best = v
            best_cols.append(bc)
            cbvs.append([x / bn for x in bv_best])
        for _ in range(300):
            B = [[sub[r][c] for c in best_cols] for r in range(k)]
            C = solve_linear_system(B, sub)
            max_val = 0.0
            max_rc = (0, 0)
            for r in range(k):
                for c in range(n):
                    if abs(C[r][c]) > max_val:
                        max_val = abs(C[r][c])
                        max_rc = (r, c)
            if max_val <= 1.0 + 1e-10:
                break
            best_cols[max_rc[0]] = max_rc[1]

    B = [[sub[r][c] for c in best_cols] for r in range(k)]
    C = solve_linear_system(B, sub)
    return best_cols, C


def test_1_arithmetic_embedding() -> None:
    """Verify exact carry-free complementary matching and exclusion of all 5 unwanted pair types."""
    for N in [6, 8, 10]:
        M = N**4
        l = int(math.floor(math.log2(M / 100.0)))
        L = 1 << l
        assert 100 * L <= M < 200 * L
        rng = random.Random(1000 + N)
        for trial in range(5):
            m0 = max(2, min(l, 4))
            J = sorted(rng.sample(range(l), m0))
            outside = [i for i in range(l) if i not in J]
            cA = sum((rng.randint(0, 1) << i) for i in outside)
            cB = sum((rng.randint(0, 1) << i) for i in outside)
            D0 = sum((1 << i) for i in J)
            S_star = 16 * L + cA + cB + D0
            target = (-S_star) % M

            A_sub = []
            B_sub = []
            for mask in range(1 << m0):
                off_a = cA
                off_b = cB
                for bit_idx, pos in enumerate(J):
                    b = (mask >> bit_idx) & 1
                    off_a |= b << pos
                    off_b |= (1 - b) << pos
                A_sub.append(4 * L + off_a)
                B_sub.append(12 * L + off_b)

            pool = A_sub + B_sub + [target]
            assert len(set(pool)) == len(pool)

            expected_matches = set()
            for a, b in zip(A_sub, B_sub):
                expected_matches.add((a, b))
                expected_matches.add((b, a))

            found_matches = {(u, v) for u in pool for v in pool if (u + v + target) % M == 0}
            assert found_matches == expected_matches, f"Mismatch for N={N}, trial={trial}"
    print("PASS test_1_arithmetic_embedding")


def test_2_conditional_digit_distribution_and_hypergeom() -> None:
    """Exact enumeration verifying J is independent of each endpoint a_k, b_k, plus Maclaurin tail."""
    l = 5
    m0 = 2
    sample_len = 3
    all_J = list(itertools.combinations(range(l), m0))

    joint_a: list[dict[tuple[tuple[int, ...], int], int]] = [{} for _ in range(sample_len)]
    joint_b: list[dict[tuple[tuple[int, ...], int], int]] = [{} for _ in range(sample_len)]
    total_outcomes = 0

    for J in all_J:
        outside = [i for i in range(l) if i not in J]
        for cA_bits in range(1 << (l - m0)):
            cA = sum(((cA_bits >> idx) & 1) << pos for idx, pos in enumerate(outside))
            for cB_bits in range(1 << (l - m0)):
                cB = sum(((cB_bits >> idx) & 1) << pos for idx, pos in enumerate(outside))
                for tup in itertools.permutations(range(1 << m0), sample_len):
                    total_outcomes += 1
                    for k, u in enumerate(tup):
                        a_k = cA + sum(((u >> idx) & 1) << pos for idx, pos in enumerate(J))
                        b_k = cB + sum(((1 - ((u >> idx) & 1)) << pos) for idx, pos in enumerate(J))
                        joint_a[k][(J, a_k)] = joint_a[k].get((J, a_k), 0) + 1
                        joint_b[k][(J, b_k)] = joint_b[k].get((J, b_k), 0) + 1

    expected_count = total_outcomes // (len(all_J) * (1 << l))
    assert expected_count * len(all_J) * (1 << l) == total_outcomes
    for k in range(sample_len):
        assert len(joint_a[k]) == len(all_J) * (1 << l)
        assert len(joint_b[k]) == len(all_J) * (1 << l)
        assert all(cnt == expected_count for cnt in joint_a[k].values())
        assert all(cnt == expected_count for cnt in joint_b[k].values())

    for l_val in [20, 40, 64]:
        for p0 in [0.1, 0.25, 0.4, 0.48]:
            K_max = int(math.floor(p0 * l_val))
            for K in [K_max, max(1, K_max - 3)]:
                for m0_val in [5, 10, l_val // 2, l_val - 3]:
                    for beta in [p0 + 0.01, (p0 + 0.5) / 2.0, 0.499]:
                        if beta <= p0 or beta >= 1.0:
                            continue
                        s = int(math.floor(beta * m0_val))
                        denom = math.comb(l_val, m0_val)
                        tail_num = sum(
                            math.comb(K, t) * math.comb(l_val - K, m0_val - t)
                            for t in range(s + 1, min(K, m0_val) + 1)
                        )
                        tail = tail_num / denom
                        bound = 2.0 ** (-m0_val * D2(beta, p0))
                        assert tail <= bound * (1.0 + 1e-12)
                        lam = math.log((beta * (1.0 - p0)) / ((1.0 - beta) * p0))
                        mgf_hyp = sum(
                            math.exp(lam * t) * math.comb(K, t) * math.comb(l_val - K, m0_val - t)
                            for t in range(max(0, m0_val - (l_val - K)), min(K, m0_val) + 1)
                        ) / denom
                        mgf_bin = (1.0 - p0 + p0 * math.exp(lam)) ** m0_val
                        assert mgf_hyp <= mgf_bin * (1.0 + 1e-12)
    print("PASS test_2_conditional_digit_distribution_and_hypergeom")


def test_3_taylor_rank_and_exponents() -> None:
    """Verify Taylor relative bound, multilinear reduction rank <= T_{m0}(s+bt), and exponents (4)."""
    rng = random.Random(42)
    m0 = 6
    s = 2
    b = 1
    B0 = 1.5
    t = 12
    rel_bound = math.exp(B0) * ((math.e * B0) / (t + 1)) ** (t + 1)

    Y = list(itertools.product([0, 1], repeat=m0))
    n_rows = 45
    S_mat: list[list[float]] = []
    P_small: list[list[float]] = []
    t_small = 1
    R_small = T_binom(m0, s + b * t_small)
    assert R_small < (1 << m0)

    for _ in range(n_rows):
        Ix = rng.sample(range(m0), s)
        table = {bits: rng.uniform(-40.0, 40.0) for bits in itertools.product([0, 1], repeat=s)}
        g_vals = [table[tuple(y[i] for i in Ix)] for y in Y]
        coeffs = [rng.uniform(-1.0, 1.0) for _ in range(m0)]
        u_vals = [sum(y[i] * coeffs[i] for i in range(m0)) for y in Y]
        osc = max(u_vals) - min(u_vals)
        if osc > 0:
            u_vals = [u * (B0 / osc) for u in u_vals]
        u_max = max(u_vals)
        u_shift = [u - u_max for u in u_vals]

        S_mat.append([g + u for g, u in zip(g_vals, u_vals)])
        for us in u_shift:
            w_n = math.exp(us)
            p_n = sum((us**k) / math.factorial(k) for k in range(t + 1))
            assert abs(p_n - w_n) / w_n <= rel_bound * (1.0 + 1e-12)

        g_mod = {bits: rng.uniform(-2.0, 2.0) for bits in itertools.product([0, 1], repeat=s)}
        P_small.append([
            math.exp(g_mod[tuple(y[i] for i in Ix)] + u_max) * (1.0 + us)
            for y, us in zip(Y, u_shift)
        ])

    assert mat_rank_float(P_small, tol=1e-8) <= R_small
    assert mat_rank_float(S_mat, tol=1e-8) <= R_small

    for p0 in [0.05, 0.2, 0.35, 0.45, 0.49]:
        beta = (p0 + 0.5) / 2.0
        c = 0.5
        exp4 = min((1.0 - c * H2(beta)) / 2.0, c * (1.0 - H2(beta)), c * D2(beta, p0))
        assert exp4 > 0.0
    print("PASS test_3_taylor_rank_and_exponents")


def test_4_tiny_spreads_and_cross_rank_branch2() -> None:
    """Adversarial test of cross_rank.md Section 3 (Branch 2: tiny U_0, mixed rho, exact ties)."""
    rng = random.Random(123)
    n_bob = 12
    n_alice_cand = 6
    d_rank = 3

    for scenario in ["tiny_spread", "zero_spread", "mixed_large_rho_tiny_U0", "constant_v_tie"]:
        L_fac = [[rng.uniform(-1, 1) for _ in range(d_rank)] for _ in range(n_alice_cand)]
        R_fac = [[rng.uniform(-1, 1) for _ in range(d_rank)] for _ in range(n_bob)]
        raw_S = [
            [sum(L_fac[x][k] * R_fac[y][k] for k in range(d_rank)) for y in range(n_bob)]
            for x in range(n_alice_cand)
        ]
        if scenario == "tiny_spread":
            scale, S_base = 1e-10, 1e5
            S = [[S_base + scale * raw_S[x][y] for y in range(n_bob)] for x in range(n_alice_cand)]
            extra_scores = [S_base + scale * 0.5]
        elif scenario == "zero_spread":
            S = [[500.0 for _ in range(n_bob)] for _ in range(n_alice_cand)]
            extra_scores = [500.0]
        elif scenario == "mixed_large_rho_tiny_U0":
            scale = 1e-11
            S = [[10.0 + scale * raw_S[x][y] for y in range(n_bob)] for x in range(n_alice_cand)]
            extra_scores = [5.0]  # forces global rho > 0.99 while U0 <= 1e-10
        else:
            S = [[3.0 + 1e-9 * raw_S[x][y] for y in range(n_bob)] for x in range(n_alice_cand)]
            extra_scores = [3.0]

        v_bob = [0.42] * n_bob if scenario == "constant_v_tie" else [rng.uniform(0.0, 1.0) for _ in range(n_bob)]
        m_bob = [rng.randint(1, 5) for _ in range(n_bob)]
        z = 0
        U = [[S[x][y] - S[x][z] for y in range(n_bob)] for x in range(n_alice_cand)]

        feats: list[list[float]] = [
            [1.0] * n_bob,
            v_bob[:],
        ]
        feats.extend(U)
        feats.extend([[U[x][y] * v_bob[y] for y in range(n_bob)] for x in range(n_alice_cand)])
        basis_cols, coords = max_volume_basis(feats, tol=1e-14)
        b1 = len(basis_cols)
        assert max(abs(c) for row in coords for c in row) <= 1.0 + 1e-7

        for x in range(n_alice_cand):
            U0 = max(abs(U[x][j]) for j in basis_cols)
            assert max(abs(u) for u in U[x]) <= b1 * U0 + 1e-15

            all_S = S[x] + extra_scores
            rho = 1.0 - math.exp(min(all_S) - max(all_S))
            for j in basis_cols:
                u_val = U[x][j]
                assert math.exp(-u_val) * abs(u_val) <= 4.0 * rho + 1e-15

            for theta in [0.42, 0.0, 0.5, sum(v_bob) / len(v_bob)]:
                B2 = max(abs(U[x][j] * (v_bob[j] - theta)) for j in basis_cols)
                rem = sum(
                    m_bob[y] * (math.exp(U[x][y]) - 1.0 - U[x][y]) * (v_bob[y] - theta)
                    for y in range(n_bob)
                )
                rem_bound = 2.0 * sum(m_bob) * (b1**2) * U0 * B2
                assert abs(rem) <= rem_bound + 1e-24
                if scenario in ("zero_spread", "constant_v_tie") and theta == 0.42:
                    assert B2 == 0.0 and abs(rem) == 0.0
    print("PASS test_4_tiny_spreads_and_cross_rank_branch2")


def test_5_five_directions_and_integer_rigidity() -> None:
    """Verify five-direction curvature bounds and 4x4 integer determinant rigidity at tiny rho, G."""
    rng = random.Random(77)
    N = 4000
    S0 = 15
    b = N // S0 - 1

    w = [1.0 - rng.uniform(0.0, 1e-7) for _ in range(S0)]
    w[0] = 1.0
    w[1] = 1.0 - 1e-7
    v = [1.234 + rng.uniform(0.0, 1e-6) for _ in range(S0)]
    v[2] = 1.234 + 1e-6
    v[0] = 1.234

    rho = 1.0 - min(w)
    G = max(w[i] * abs(v[i] - v[0]) for i in range(S0))
    assert 0 < rho < 2e-7 and 0 < G < 2e-6

    pairs = [(i, j) for i in range(S0) for j in range(i + 1, S0)]
    vecs = [
        [w[i] - w[j] for i, j in pairs],
        [w[i] * v[i] - w[j] * v[j] for i, j in pairs],
    ]
    basis_idx, coords = max_volume_basis(vecs, tol=1e-18)
    assert len(basis_idx) in (1, 2)
    assert max(abs(c) for row in coords for c in row) <= 1.0 + 1e-6

    i_max = max(range(S0), key=lambda i: w[i])
    i_min = min(range(S0), key=lambda i: w[i])
    p = [0] * S0
    p[i_max] = 1
    p[i_min] = -1

    dirs = [p]
    for bi in basis_idx:
        i, j = pairs[bi]
        q = [0] * S0
        q[i] = 1
        q[j] = -1
        dirs.append([p[k] + q[k] for k in range(S0)])
        dirs.append([p[k] - q[k] for k in range(S0)])

    for u in dirs:
        assert sum(u) == 0 and sum(abs(x) for x in u) <= 4

    for _ in range(200):
        c = [rng.randint(0, b) for _ in range(S0)]
        m = [1 + ci for ci in c]
        filler = N - sum(m)
        assert filler >= 0
        m_eff = [float(mi) for mi in m]
        m_eff[-1] += filler
        Z = sum(m_eff[i] * w[i] for i in range(S0))
        f = sum(m_eff[i] * w[i] * v[i] for i in range(S0)) / Z
        g = [w[i] * (v[i] - f) for i in range(S0)]

        ok = False
        for u in dirs:
            uw = sum(u[i] * w[i] for i in range(S0))
            ug = sum(u[i] * g[i] for i in range(S0))
            if abs(uw) >= rho / 2.0 - 1e-18 and abs(ug) >= G / 8.0 - 1e-18:
                ok = True
                j_vals = [
                    j for j in range(-b, b + 1)
                    if all(0 <= c[k] + j * u[k] <= b for k in range(S0))
                ]
                if len(j_vals) >= 3:
                    w_dec = [Decimal(str(wi)) for wi in w]
                    v_dec = [Decimal(str(vi)) for vi in v]
                    f_map: dict[int, Decimal] = {}
                    for j in j_vals[:5]:
                        m2 = [1 + c[k] + j * u[k] for k in range(S0)]
                        assert N - sum(m2) == filler
                        m2_dec = [Decimal(mi) for mi in m2]
                        m2_dec[-1] += Decimal(filler)
                        f_map[j] = (
                            sum(m2_dec[i] * w_dec[i] * v_dec[i] for i in range(S0))
                            / sum(m2_dec[i] * w_dec[i] for i in range(S0))
                        )
                    j0, j1, j2 = j_vals[0], j_vals[1], j_vals[2]
                    d1 = (f_map[j1] - f_map[j0]) / Decimal(j1 - j0)
                    d1_b = (f_map[j2] - f_map[j1]) / Decimal(j2 - j1)
                    d2 = (d1_b - d1) / Decimal(j2 - j0)
                    rho_dec = Decimal(1) - min(w_dec)
                    G_dec = max(w_dec[i] * abs(v_dec[i] - v_dec[0]) for i in range(S0))
                    assert abs(d1) >= G_dec / Decimal(8 * N * N) * Decimal("0.999999")
                    assert abs(d2) >= rho_dec * G_dec / Decimal(16 * N**3) * Decimal("0.999999")
                break
        assert ok

    # 4x4 integer determinant rigidity check (exact rational + tiny perturbation)
    js = [1, 2, 3, 4]
    zs = [70, 40, 30, 25]  # z_j = 10 + 60/j
    M_z = [[Fraction(1), Fraction(j), Fraction(z), Fraction(j * z)] for j, z in zip(js, zs)]
    assert mat_det_exact(M_z) == 0
    ys = [z + rng.uniform(-1e-12, 1e-12) for z in zs]
    M_y = [[1.0, float(j), y, j * y] for j, y in zip(js, ys)]
    assert abs(mat_det_float(M_y)) < 1e-6
    print("PASS test_5_five_directions_and_integer_rigidity")


def test_6_ranked_real_comparison_and_two_binary_searches() -> None:
    """Verify exact ternary signs (including ties and 1e-15 gaps) via two binary searches + GF(2) ranks."""
    rng = random.Random(999)
    n = 6
    V_B = {Y: Fraction(rng.randint(-10, 10), 7) + Fraction(Y % 5, 10**15) for Y in range(1 << n)}
    M_list = 20
    L_A = {}
    for X in range(1 << n):
        base_vals = [Fraction(rng.randint(-10, 10), 7) for _ in range(M_list - 4)]
        target_v = V_B[X % (1 << n)]
        base_vals += [target_v, target_v, target_v - Fraction(1, 10**15), target_v + Fraction(1, 10**15)]
        base_vals.sort()
        L_A[X] = base_vals

    def ranked_compare(a_fn, b_fn, X_true: int, Y_true: int) -> int:
        U = sorted(set(a_fn.values()) | set(b_fn.values()))
        assert len(U) <= (1 << (n + 1))
        rk = {val: i for i, val in enumerate(U)}
        A = rk[a_fn[X_true]]
        B = rk[b_fn[Y_true]]
        bitlen = n + 2

        def prefix_eq(pref_len: int) -> bool:
            a_p = A >> (bitlen - pref_len)
            b_p = B >> (bitlen - pref_len)
            for _ in range(60):
                r_vec = rng.getrandbits(pref_len)
                if ((a_p & r_vec).bit_count() & 1) != ((b_p & r_vec).bit_count() & 1):
                    return False
            return True

        if prefix_eq(bitlen):
            return 0
        lo, hi = 1, bitlen
        while lo < hi:
            mid = (lo + hi) // 2
            if prefix_eq(mid):
                lo = mid + 1
            else:
                hi = mid
        bit_pos = bitlen - lo
        a_bit = (A >> bit_pos) & 1
        b_bit = (B >> bit_pos) & 1
        return -1 if a_bit < b_bit else 1

    for _ in range(25):
        X = rng.randrange(1 << n)
        Y = rng.randrange(1 << n)

        lo, hi = 0, M_list
        while lo < hi:
            mid = (lo + hi) // 2
            a_fn = {x: L_A[x][mid] for x in range(1 << n)}
            if ranked_compare(a_fn, V_B, X, Y) < 0:
                lo = mid + 1
            else:
                hi = mid
        i1 = lo

        lo, hi = 0, M_list
        while lo < hi:
            mid = (lo + hi) // 2
            a_fn = {x: L_A[x][mid] for x in range(1 << n)}
            if ranked_compare(a_fn, V_B, X, Y) <= 0:
                lo = mid + 1
            else:
                hi = mid
        i2 = lo - 1

        for j in range(M_list):
            pred = 1 if j < i1 else (0 if j <= i2 else -1)
            diff = V_B[Y] - L_A[X][j]
            truth = 1 if diff > 0 else (-1 if diff < 0 else 0)
            assert pred == truth
    print("PASS test_6_ranked_real_comparison_and_two_binary_searches")


def grid_q(val: Decimal, inv_eps: Decimal) -> Decimal:
    """Exact PosFree.outputGrid rounding: floor(val / eps) * eps."""
    return (val * inv_eps).to_integral_value(rounding="ROUND_FLOOR") / inv_eps


def test_7_sharp_barrier_1_posfree_solver_at_p_half() -> None:
    """
    Exact 2-layer PosFree.outputGrid Match3 solver at p0 = 1/2
    (|I_x| <= floor(l/2), u_x = 0, linear literal bit keys, H=1, r=l+1, deterministic zero error).
    """
    for l in [7, 8]:
        L = 1 << l
        M = 128 * L
        N = 30
        inv_eps = Decimal(2 * N)
        Lam = Decimal(int(math.ceil(10.0 * math.log(2 * N))))
        rng = random.Random(2026 + l)
        t0 = rng.randint(L // 2, 3 * L // 2)
        target = (-16 * L - t0) % M

        def get_score(x_sym: int, y_sym: int) -> Decimal:
            if y_sym == target:
                return Lam / Decimal(2)
            if not (12 * L <= y_sym < 13 * L):
                return Decimal(0)
            x_off = x_sym - 4 * L
            partner_off = t0 - x_off
            if not (0 <= partner_off < L):
                return Decimal(0)
            y_off = y_sym - 12 * L
            hw = partner_off.bit_count()
            if hw <= l // 2:
                dot = (partner_off & y_off).bit_count()
                return Lam * Decimal(1 - hw + dot)
            else:
                comp = ((1 << l) - 1) ^ partner_off
                assert comp.bit_count() <= l // 2
                dot = (comp & y_off).bit_count()
                return Lam * Decimal(1 - dot)

        # Exhaustively verify |I_x| <= floor(l/2) on all x in A
        for x_off in range(L):
            partner_off = t0 - x_off
            if 0 <= partner_off < L:
                hw = partner_off.bit_count()
                assert min(hw, l - hw) <= l // 2

        valid_a_offs = [x_off for x_off in range(L) if 0 <= t0 - x_off < L]
        for trial in range(60):
            rows = [target]
            if trial % 3 == 0:
                x_off = rng.choice(valid_a_offs)
                p_off = t0 - x_off
                rows.extend([4 * L + x_off, 12 * L + p_off])
                hw = p_off.bit_count()
                decoys = (
                    [y for y in range(L) if y != p_off and (y & p_off) == p_off]
                    if hw <= l // 2
                    else [y for y in range(L) if y != p_off and (y & p_off) == y]
                )
                while len(rows) < N:
                    rows.append(12 * L + (rng.choice(decoys) if decoys else rng.randrange(L)))
            elif trial % 3 == 1:
                x_off = rng.choice(valid_a_offs)
                p_off = t0 - x_off
                rows.append(4 * L + x_off)
                hw = p_off.bit_count()
                decoys = (
                    [y for y in range(L) if y != p_off and (y & p_off) == p_off]
                    if hw <= l // 2
                    else [y for y in range(L) if y != p_off and (y & p_off) == y]
                )
                while len(rows) < N:
                    if decoys:
                        rows.append(12 * L + rng.choice(decoys))
                    else:
                        cand = rng.randrange(L)
                        if cand != p_off:
                            rows.append(12 * L + cand)
            else:
                while len(rows) < N:
                    side = rng.choice([0, 1, 2])
                    if side == 0:
                        rows.append(4 * L + rng.randrange(L))
                    elif side == 1:
                        rows.append(12 * L + rng.randrange(L))
                    else:
                        rows.append(target)

            truth_reuse = any((rows[0] + rows[i] + rows[j]) % M == 0 for i in range(N) for j in range(N))
            truth_distinct = any(
                (rows[0] + rows[i] + rows[j]) % M == 0
                for i in range(1, N)
                for j in range(1, N)
                if i != j
            )
            assert truth_reuse == truth_distinct

            layer1_flags = []
            for sym_i in rows:
                if not (4 * L <= sym_i < 5 * L):
                    layer1_flags.append(Decimal(0))
                    continue
                x_off = sym_i - 4 * L
                p_off = t0 - x_off
                if not (0 <= p_off < L):
                    layer1_flags.append(Decimal(0))
                    continue
                weights = [get_score(sym_i, sym_j).exp() for sym_j in rows]
                denom = sum(weights)
                k_target = p_off.bit_count()
                num = sum(
                    w for w, sym_j in zip(weights, rows)
                    if (12 * L <= sym_j < 13 * L) and ((sym_j - 12 * L).bit_count() == k_target)
                )
                out_k = grid_q(num / denom, inv_eps)
                layer1_flags.append(Decimal(1) if out_k >= Decimal(1) / inv_eps else Decimal(0))

            out_l2 = grid_q(sum(layer1_flags) / Decimal(N), inv_eps)
            pred = out_l2 >= Decimal(1) / inv_eps
            assert pred == truth_reuse
    print("PASS test_7_sharp_barrier_1_posfree_solver_at_p_half")


def test_8_sharp_barrier_2_subcube_rank_at_p_half() -> None:
    """
    Verify target-independent subcube-rank barrier at p0 = 1/2 for BOTH:
    (a) Linear literal bit keys S_{xy} = Lam * sum_{i in I_x} y_i -> rank(P) >= Omega(2^{m0}/sqrt(m0))
    (b) Bounded +/-1 parity S_{xy} = chi_{I_x}(y) -> rank(P) >= Omega(2^{m0}) even after dropping 20% rows.
    """
    rng = random.Random(31415)
    l = 12
    m0 = 6
    half_l = l // 2
    half_m0 = m0 // 2
    delta = 0.05

    I_map = [tuple(sorted(rng.sample(range(l), half_l))) for _ in range(1 << l)]

    lin_ratios = []
    par_ratios = []
    for _ in range(15):
        J = sorted(rng.sample(range(l), m0))
        J_pos = {pos: idx for idx, pos in enumerate(J)}
        outside = [i for i in range(l) if i not in J]
        cA = sum((rng.randint(0, 1) << i) for i in outside)
        cB = sum((rng.randint(0, 1) << i) for i in outside)

        Sx_list = []
        sign_list = []
        for u in range(1 << m0):
            x = cA + sum(((u >> idx) & 1) << pos for idx, pos in enumerate(J))
            Ix = I_map[x]
            Sx = frozenset(J_pos[pos] for pos in Ix if pos in J_pos)
            out_parity = sum(((cB >> pos) & 1) for pos in Ix if pos not in J_pos) & 1
            Sx_list.append(Sx)
            sign_list.append(-1.0 if out_parity else 1.0)

        # (a) Linear bit keys: middle slice |S_x| = m0/2 -> strictly diagonally dominant
        mid_subsets = sorted({S for S in Sx_list if len(S) == half_m0}, key=lambda s: tuple(sorted(s)))
        K_mid = len(mid_subsets)
        lin_ratios.append(K_mid / math.comb(m0, half_m0))

        Lam = math.log(10.0 * max(1, K_mid) + 10.0)
        P_mid = [
            [
                math.exp(Lam * (len(S & T) - half_m0)) * ((1.0 - delta) if i == j else (1.0 + delta))
                for j, T in enumerate(mid_subsets)
            ]
            for i, S in enumerate(mid_subsets)
        ]
        for i in range(K_mid):
            off_sum = sum(abs(P_mid[i][j]) for j in range(K_mid) if j != i)
            assert abs(P_mid[i][i]) > off_sum
        assert mat_rank_float(P_mid, tol=1e-9) == K_mid

        # (b) Bounded parity S_{xy} = chi_{I_x}(y): orthogonal Walsh rows after dropping 20% of rows
        seen = {}
        for idx, S in enumerate(Sx_list):
            if len(S) > 0 and S not in seen:
                seen[S] = (idx, sign_list[idx])
        unique_S = list(seen.keys())
        drop = int(0.2 * (1 << m0))
        surviving = unique_S[min(drop, len(unique_S) // 2):]
        K_par = len(surviving)
        par_ratios.append(K_par / (1 << m0))

        V = list(itertools.product([0, 1], repeat=m0))
        A_walsh = []
        for S in surviving:
            sgn = seen[S][1]
            idx_list = list(S)
            row = [sgn * (-1.0 if (sum(v[k] for k in idx_list) & 1) else 1.0) for v in V]
            A_walsh.append(row)
        # Verify A A^T = 2^{m0} I
        for i in range(K_par):
            for j in range(i, K_par):
                ip = sum(A_walsh[i][c] * A_walsh[j][c] for c in range(1 << m0))
                target_ip = float(1 << m0) if i == j else 0.0
                assert abs(ip - target_ip) < 1e-10
        C0 = math.e / math.sinh(1.0)
        ey_rank_lb = (1.0 - (C0 * delta) ** 2) * K_par - 1.0
        assert ey_rank_lb > 0.3 * K_par

    mean_lin = sum(lin_ratios) / len(lin_ratios)
    mean_par = sum(par_ratios) / len(par_ratios)
    assert mean_lin > 0.5 and mean_par > 0.3
    print(
        f"PASS test_8_sharp_barrier_2_subcube_rank_at_p_half "
        f"(mean mid-slice={mean_lin:.3f}, parity-surviving={mean_par:.3f})"
    )


def test_9_posfree_value_range_sensitivity() -> None:
    """Verify why violating max v - min v <= N^a eps breaks integer determinant rigidity."""
    js = [1, 2, 3, 4]
    ys = [70.1, 39.9, 30.1, 24.9]
    M_y = [[1.0, float(j), y, j * y] for j, y in zip(js, ys)]
    det_err = abs(mat_det_float(M_y))
    assert det_err > 1.0
    print(f"PASS test_9_posfree_value_range_sensitivity (det_err={det_err:.2f} > 1)")


if __name__ == "__main__":
    test_1_arithmetic_embedding()
    test_2_conditional_digit_distribution_and_hypergeom()
    test_3_taylor_rank_and_exponents()
    test_4_tiny_spreads_and_cross_rank_branch2()
    test_5_five_directions_and_integer_rigidity()
    test_6_ranked_real_comparison_and_two_binary_searches()
    test_7_sharp_barrier_1_posfree_solver_at_p_half()
    test_8_sharp_barrier_2_subcube_rank_at_p_half()
    test_9_posfree_value_range_sensitivity()
    print("ALL 9 ADVERSARIAL TESTS PASSED")
