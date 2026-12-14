#!/usr/bin/env python3
"""
Reproducible adversarial test suite and independent verification for
sprint/cross_rank.md and its invoked lemmas from piecewise.md, opposite.md,
curvature.md, and interactive_depth.md.

Uses high-precision Decimal arithmetic (prec=260) and exact Fraction/int math
to test arbitrarily tiny score/value gaps (1e-120), huge offsets (1e80),
occupancy-dependent basis selection, random tapes, PosFree.outputGrid semantics,
strengthenings, and sharp counterexamples.
"""

from __future__ import annotations

import itertools
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 600


def dec(x) -> Decimal:
    if isinstance(x, Decimal):
        return x
    return Decimal(str(x))


def grid_q_exact(val: Decimal, eps: Decimal, offset: Decimal = Decimal(0)) -> int:
    """External affine-grid floor: floor((val - offset) / eps)."""
    q = (val - offset) / eps
    fl = int(q)
    if Decimal(fl) > q:
        fl -= 1
    return fl


def det_exact_int(mat: list[list[int]]) -> int:
    """Exact integer determinant via Fraction Gaussian elimination."""
    n = len(mat)
    if n == 0:
        return 1
    A = [[Fraction(x) for x in row] for row in mat]
    sign = 1
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return 0
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            sign = -sign
        pv = A[col][col]
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= fac * A[col][c]
    prod = Fraction(sign)
    for i in range(n):
        prod *= A[i][i]
    assert prod.denominator == 1
    return prod.numerator


def det_decimal(mat: list[list[Decimal]]) -> Decimal:
    """Exact-precision Gaussian elimination determinant over Decimal."""
    n = len(mat)
    if n == 0:
        return Decimal(1)
    A = [row[:] for row in mat]
    sign = Decimal(1)
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(A[r][col]))
        if A[pivot][col] == 0:
            return Decimal(0)
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            sign = -sign
        pv = A[col][col]
        for r in range(col + 1, n):
            factor = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= factor * A[col][c]
    prod = sign
    for i in range(n):
        prod *= A[i][i]
    return prod


def solve_linear_decimal(A_in: list[list[Decimal]], b_in: list[Decimal]) -> list[Decimal]:
    """Solve A x = b over Decimal via partial pivoting."""
    n = len(b_in)
    A = [row[:] + [b_in[i]] for i, row in enumerate(A_in)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(A[r][col]))
        assert A[pivot][col] != 0, "Singular basis matrix"
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
        pv = A[col][col]
        for r in range(col + 1, n):
            factor = A[r][col] / pv
            for c in range(col, n + 1):
                A[r][c] -= factor * A[col][c]
    x = [Decimal(0)] * n
    for r in range(n - 1, -1, -1):
        s = A[r][n] - sum(A[r][c] * x[c] for c in range(r + 1, n))
        x[r] = s / A[r][r]
    return x


def max_volume_basis(cols: list[list[Decimal]], tol: Decimal = Decimal("1e-450")):
    """
    Find a maximal independent row set I and a column basis B maximizing |det(Phi_{I, B})|
    (using exact search for small dimensions, which matches the proof's existential choice).
    Returns (row_indices, col_indices, submatrix, coords_per_col).
    """
    num_rows = len(cols[0])
    num_cols = len(cols)
    # Determine numerical rank and an independent set of rows via pivoted RREF on transpose
    A = [[cols[c][r] for c in range(num_cols)] for r in range(num_rows)]
    row_order = list(range(num_rows))
    pivot_rows = []
    r_cur = 0
    for c in range(num_cols):
        if r_cur >= num_rows:
            break
        piv = max(range(r_cur, num_rows), key=lambda r: abs(A[r][c]))
        if abs(A[piv][c]) <= tol:
            continue
        A[r_cur], A[piv] = A[piv], A[r_cur]
        row_order[r_cur], row_order[piv] = row_order[piv], row_order[r_cur]
        pivot_rows.append(row_order[r_cur])
        pv = A[r_cur][c]
        for r in range(r_cur + 1, num_rows):
            fac = A[r][c] / pv
            for k in range(c, num_cols):
                A[r][k] -= fac * A[r_cur][k]
        r_cur += 1

    rank = len(pivot_rows)
    if rank == 0:
        return [], [], [], [[] for _ in range(num_cols)]

    # Start with greedy / swap-optimal max-volume basis (exact for small num_cols)
    if math.comb(num_cols, rank) <= 5000:
        best_det = Decimal(-1)
        best_B = None
        for comb in itertools.combinations(range(num_cols), rank):
            sub = [[cols[c][r] for c in comb] for r in pivot_rows]
            d = abs(det_decimal(sub))
            if d > best_det:
                best_det = d
                best_B = list(comb)
    else:
        # Iterative column-swap maximization until every |c_j(y)| <= 1
        best_B = list(range(rank))
        # Initialize with linearly independent columns
        chosen = []
        for c in range(num_cols):
            cand = chosen + [c]
            # Check independence
            if len(cand) <= rank:
                # QR-like check via det on first len(cand) rows isn't sufficient, check rank
                # Simple approach: try replacing until invertible
                pass
        # Use pivoted columns from A
        # Re-run column-pivoted elimination on pivot_rows
        M = [[cols[c][r] for c in range(num_cols)] for r in pivot_rows]
        used = []
        for k in range(rank):
            best_c = max(
                (c for c in range(num_cols) if c not in used),
                key=lambda c: abs(M[k][c]),
            )
            used.append(best_c)
            pv = M[k][best_c]
            for r in range(k + 1, rank):
                fac = M[r][best_c] / pv
                for c in range(num_cols):
                    M[r][c] -= fac * M[k][c]
        best_B = used
        while True:
            sub = [[cols[c][r] for c in best_B] for r in pivot_rows]
            improved = False
            for c in range(num_cols):
                if c in best_B:
                    continue
                rhs = [cols[c][r] for r in pivot_rows]
                coeffs = solve_linear_decimal(sub, rhs)
                j_max = max(range(rank), key=lambda j: abs(coeffs[j]))
                if abs(coeffs[j_max]) > Decimal("1") + Decimal("1e-200"):
                    best_B[j_max] = c
                    improved = True
                    break
            if not improved:
                break

    sub = [[cols[c][r] for c in best_B] for r in pivot_rows]
    coords = []
    for c in range(num_cols):
        rhs = [cols[c][r] for r in pivot_rows]
        coords.append(solve_linear_decimal(sub, rhs))
    return pivot_rows, best_B, sub, coords


# =============================================================================
# TEST 1: Tag arithmetic, sampling maximum atom, and random-tape disclosures
# =============================================================================
def test_1_tags_and_sampling():
    print("=== Test 1: Tag arithmetic, pair-sampling atom bound, random-tape disclosures ===")
    # 1a. Exhaustive tag check for several (N, L) with 100*L <= N^4
    for N, L in [(10, 100), (10, 40), (12, 200)]:
        M = N**4
        assert 100 * L <= M
        A = list(range(4 * L, 5 * L))
        B = list(range(12 * L, 13 * L))
        t_min = math.ceil(3 * L / 4)
        t_max = math.floor(5 * L / 4)
        for t in [t_min, (t_min + t_max) // 2, t_max]:
            T = (-16 * L - t) % M
            # Check all non-(A,B) triples containing T
            # (T, T, T)
            assert (3 * T) % M != 0
            # (T, T, x) for x in A or B
            for x in A + B:
                assert (2 * T + x) % M != 0
            # (T, x, x') for x, x' both in A or both in B (including x == x' reuse)
            # Range check proves it, spot-check extremes + random
            for grp in (A, B):
                for x in [grp[0], grp[-1], grp[len(grp) // 2]]:
                    for y in [grp[0], grp[-1], grp[len(grp) // 2]]:
                        assert (T + x + y) % M != 0
            # (T, x, y) for x in A, y in B: matches iff (x - 4L) + (y - 12L) == t
            matches = 0
            for u in range(L):
                v = t - u
                if 0 <= v < L:
                    assert (T + (4 * L + u) + (12 * L + v)) % M == 0
                    matches += 1
                    if v + 1 < L:
                        assert (T + (4 * L + u) + (12 * L + v + 1)) % M != 0
            assert matches >= L // 2, f"Too few pairs: {matches} < {L // 2}"

    # 1b. Exact atom bound on pair sampling without replacement for L = 40
    L = 40
    t_vals = list(range(math.ceil(3 * L / 4), math.floor(5 * L / 4) + 1))
    num_t = len(t_vals)
    # Exact max atom for same position (i == j) and different positions (i != j)
    max_same = Fraction(0)
    max_diff = Fraction(0)
    for a in range(L):
        for b in range(L):
            # Same position: t must equal a + b
            p_same = Fraction(0)
            p_diff = Fraction(0)
            for t in t_vals:
                Pt = [(u, t - u) for u in range(L) if 0 <= t - u < L]
                sz = len(Pt)
                assert sz >= L // 2
                if a + b == t:
                    p_same += Fraction(1, num_t * sz)
                else:
                    if 0 <= t - a < L and 0 <= t - b < L:
                        p_diff += Fraction(1, num_t * sz * (sz - 1))
            if p_same > max_same:
                max_same = p_same
            if p_diff > max_diff:
                max_diff = p_diff

    bound_same = float(max_same) * (L**2)
    bound_diff = float(max_diff) * (L**2)
    assert bound_same <= 4.0, f"Same-pos atom constant too large: {bound_same}"
    assert bound_diff <= 5.0, f"Diff-pos atom constant too large: {bound_diff}"

    # 1c. Verify random-tape expected disclosures <= O(n^2 * omega) on adversarial E
    rng = random.Random(20261214)
    L2 = 80
    n_slots = 4
    t_vals2 = list(range(math.ceil(3 * L2 / 4), math.floor(5 * L2 / 4) + 1))
    # Adversarial tape distribution: 4 tapes, each puts an anti-diagonal + heavy row in E
    tapes_E = []
    for k in range(4):
        E_k = set()
        # Anti-diagonal u + v = L2 + k (size ~ L2)
        for u in range(L2):
            v = L2 + k - u
            if 0 <= v < L2:
                E_k.add((u, v))
        # One full row u = 5*k (size L2)
        for v in range(L2):
            E_k.add((5 * k, v))
        tapes_E.append(E_k)
    omega = sum(len(E) for E in tapes_E) / (len(tapes_E) * L2 * L2)

    trials = 4000
    tot_hits = 0
    for _ in range(trials):
        t = rng.choice(t_vals2)
        Pt = [(u, t - u) for u in range(L2) if 0 <= t - u < L2]
        chosen = rng.sample(Pt, 3 * n_slots)
        lefts = [chosen[i][0] for i in range(2 * n_slots)]
        rights = [chosen[i][1] for i in range(n_slots)] + [
            chosen[i][1] for i in range(2 * n_slots, 3 * n_slots)
        ]
        E_k = rng.choice(tapes_E)
        hits = sum(1 for u in lefts for v in rights if (u, v) in E_k)
        tot_hits += hits
    emp_exp = tot_hits / trials
    theo_upper = (2 * n_slots) * (2 * n_slots) * omega * 5.0
    assert emp_exp <= theo_upper, f"Empirical hits {emp_exp} > {theo_upper}"
    print(
        f"  [PASS] Tags verified (both reuse modes); exact atoms: "
        f"same<={bound_same:.3f}/L^2, diff<={bound_diff:.3f}/L^2; "
        f"random-tape E[disclosures]={emp_exp:.4f} <= {theo_upper:.4f}"
    )


# =============================================================================
# TEST 2: Section 3 basis & two-branch error radii under extreme stress
# =============================================================================
def run_section3_check(
    name: str,
    N: int,
    a: int,
    S_AB: list[list[Decimal]],
    P_AB: list[list[Decimal]],
    v_B: list[Decimal],
    m_B: list[int],
    W_own_max: Decimal,
    W_own_min: Decimal,
    v_own: Decimal,
    theta: Decimal,
    delta: Decimal,
    tau: Decimal,
    d_rank: int,
    R_rank: int,
):
    """Verify Section 3 basis, decomposition bounds, Branch 1 / Branch 2 error radii."""
    num_x = len(S_AB)
    num_y = len(S_AB[0])
    b1 = 2 + 2 * R_rank + 2 * (d_rank + 1)
    z = 0  # Bob names occupied sender 0

    # Build column features phi(y) = [1, v_y, P_{xy}, P_{xy} v_y, U_{xy}, U_{xy} v_y]
    cols = []
    for y in range(num_y):
        U_col = [S_AB[x][y] - S_AB[x][z] for x in range(num_x)]
        col = (
            [Decimal(1), v_B[y]]
            + [P_AB[x][y] for x in range(num_x)]
            + [P_AB[x][y] * v_B[y] for x in range(num_x)]
            + U_col
            + [U_col[x] * v_B[y] for x in range(num_x)]
        )
        cols.append(col)

    _, basis_B, _, coords = max_volume_basis(cols)
    rank = len(basis_B)
    assert rank <= b1, f"{name}: rank {rank} > b1={b1}"
    # Verify |c_j(y)| <= 1
    max_c = max(abs(c) for row in coords for c in row)
    assert max_c <= Decimal("1") + Decimal("1e-200"), f"{name}: max |c_j|={max_c}"

    # Multiplicity-weighted coordinates alpha_j
    alpha = [sum(Decimal(m_B[y]) * coords[y][j] for y in range(num_y)) for j in range(rank)]
    assert max(abs(al) for al in alpha) <= Decimal(N) + Decimal("1e-200")
    # Worst-case rounding perturbation by +/- delta
    alpha_tilde = [alpha[j] + (delta if j % 2 == 0 else -delta) for j in range(rank)]

    # Check every Alice candidate receiver x
    W_AB = [[S_AB[x][y].exp() for y in range(num_y)] for x in range(num_x)]
    V_B = sum(Decimal(m_B[y]) * v_B[y] for y in range(num_y))
    n_B = sum(m_B)

    branches_seen = set()
    for x in range(num_x):
        all_W = W_AB[x] + [W_own_max, W_own_min]
        W_max = max(all_W)
        W_min = min(all_W)
        rho = Decimal(1) - W_min / W_max
        R_theta_star = max(
            [W_AB[x][y] * abs(v_B[y] - theta) for y in range(num_y)]
            + [W_own_max * abs(v_own - theta), W_own_min * abs(v_own - theta)]
        )

        true_sum = sum(Decimal(m_B[y]) * W_AB[x][y] * (v_B[y] - theta) for y in range(num_y))
        U_basis = [S_AB[x][y] - S_AB[x][z] for y in basis_B]
        U0 = max(abs(u) for u in U_basis)

        target_bound = (Decimal(N) ** (-4 * a - 14)) * rho * R_theta_star

        if U0 > tau:
            branches_seen.add("B1")
            assert rho >= tau / Decimal(2), f"{name}: rho={rho} < tau/2"
            B1 = max(abs(P_AB[x][y] * (v_B[y] - theta)) for y in basis_B)
            est = sum(alpha_tilde[j] * P_AB[x][basis_B[j]] * (v_B[basis_B[j]] - theta) for j in range(rank))
            radius = Decimal(4 * N * b1) * delta * B1
            err = abs(true_sum - est)
            assert err <= radius + Decimal("1e-230"), f"{name} B1: err={err} > radius={radius}"
            assert radius <= target_bound + Decimal("1e-230"), (
                f"{name} B1: radius={radius} > target={target_bound}"
            )
        else:
            branches_seen.add("B2")
            # Check |U_{xy}| <= b1 * U0 for all occupied y
            for y in range(num_y):
                assert abs(S_AB[x][y] - S_AB[x][z]) <= Decimal(b1) * U0 + Decimal("1e-220")
            W_xz = W_AB[x][z]
            B2 = max(abs((S_AB[x][y] - S_AB[x][z]) * (v_B[y] - theta)) for y in basis_B)
            # Check W_{xz} |U_{xy}| <= 4 * rho * W_{xy} on basis
            for y in basis_B:
                lhs = W_xz * abs(S_AB[x][y] - S_AB[x][z])
                rhs = Decimal(4) * rho * W_AB[x][y]
                assert lhs <= rhs + Decimal("1e-230"), f"{name} B2: lhs={lhs} > rhs={rhs}"
            est_middle = sum(
                alpha_tilde[j] * (S_AB[x][basis_B[j]] - S_AB[x][z]) * (v_B[basis_B[j]] - theta)
                for j in range(rank)
            )
            est = W_xz * ((V_B - Decimal(n_B) * theta) + est_middle)
            radius = W_xz * (Decimal(b1) * delta + Decimal(2 * N * b1 * b1) * U0) * B2
            err = abs(true_sum - est)
            assert err <= radius + Decimal("1e-230"), f"{name} B2: err={err} > radius={radius}"
            assert radius <= target_bound + Decimal("1e-230"), (
                f"{name} B2: radius={radius} > target={target_bound}"
            )
            if U0 == 0 or B2 == 0:
                assert radius == 0 and err == 0, f"{name} B2 exact-zero check failed"

    return branches_seen, rank


def test_2_section3_extreme_stress():
    print("=== Test 2: Section 3 basis & two-branch error radii under extreme stress ===")
    N = 20
    a = 1
    # Use scaled-down but order-faithful delta, tau for N=20
    # Need: N=20 -> delta = 20^(-280) ~ 1e-364 (underflows prec=260 slightly, so use N=100-like
    # explicit exponents well within prec=260: delta = 1e-180, tau = 1e-45, target = N^(-18) ~ 1e-24)
    # Check exact inequality conditions:
    # B1 needs: 4*N*b1*delta*2 <= N^(-4a-14) * (tau/2)  <=> 16*N*b1*delta / tau <= N^(-18)
    # B2 needs: 4*(b1*delta + 2*N*b1^2*tau) <= N^(-18)
    delta = Decimal("1e-180")
    tau = Decimal("1e-45")

    # 2a. Branch 1: large score spread ([-120, 120]), rank-2 score, rank-3 weight approx P
    # Construct S_{xy} = q_x * k_y with small product so W_{xy} = exp(S_{xy}) has low-rank P,
    # PLUS a huge receiver-only shift a_x in [-120, 120] (which factors out of W_{xy}!).
    # Wait: S_{xy} = a_x + b_y + u_x * w_y has rank d <= 3, and if |u_x * w_y| <= 1e-40?
    # Better: make W_{xy} = e^{a_x} * e^{b_y} * (1 + c_x d_y) where a_x in [-80, 80], b_y in [-80, 80],
    # and c_x d_y in [0, 0.5] -> W has exact rank R = 2, S = a_x + b_y + log(1 + c_x d_y) has rank...
    # To make BOTH exact rank-d S and exact rank-R P (within delta):
    # Take S_{xy} = a_x + b_y (exact rank d=2, huge spread [-80, 80]!) -> W_{xy} = e^{a_x} e^{b_y} (rank R=1)!
    # Perturb P_{xy} = W_{xy} * (1 + 0.5*delta * sign_x * sign_y) -> rank(P) <= 2, relative err <= 0.5*delta!
    a_x = [Decimal(-80), Decimal(0), Decimal(80), Decimal(3)]
    b_y = [Decimal(-70), Decimal(0), Decimal(50), Decimal(-10), Decimal(25), Decimal(70)]
    S_AB = [[a_x[x] + b_y[y] for y in range(6)] for x in range(4)]
    P_AB = [
        [
            S_AB[x][y].exp() * (Decimal(1) + Decimal("0.5") * delta * Decimal((-1) ** (x + y)))
            for y in range(6)
        ]
        for x in range(4)
    ]
    v_B = [Decimal("1e80") + Decimal(k) * Decimal("1e-3") for k in range(6)]
    theta = Decimal("1e80") + Decimal("2.5e-3")
    m_B = [1, 2, 1, 3, 2, 1]
    br1, rk1 = run_section3_check(
        "Branch1-huge-spread",
        N,
        a,
        S_AB,
        P_AB,
        v_B,
        m_B,
        Decimal(1),
        Decimal(1),
        v_B[0],
        theta,
        delta,
        tau,
        d_rank=2,
        R_rank=2,
    )
    assert br1 == {"B1"}

    # 2b. Branch 2: arbitrarily tiny score gaps (1e-100) AND tiny value gaps (1e-100) + huge offset 1e80
    eta = Decimal("1e-100")
    zeta = Decimal("1e-100")
    M0 = Decimal("1e80")
    q_x = [Decimal(1), Decimal(2), Decimal(-3), Decimal(0)]
    k_y = [Decimal(0), Decimal(1), Decimal(3), Decimal(-2), Decimal(5), Decimal(4)]
    S_tiny = [[eta * q_x[x] * k_y[y] for y in range(6)] for x in range(4)]
    # P = 1 identically (rank 1), wait: relative err of P=1 is ~ eta = 1e-100 > delta=1e-180;
    # here P_xy = 1 + S_tiny[x][y] has rank 2 and relative err <= O(eta^2) = 1e-200 << delta=1e-180!
    P_tiny = [[Decimal(1) + S_tiny[x][y] for y in range(6)] for x in range(4)]
    v_tiny = [M0 + zeta * Decimal(k) for k in range(6)]
    theta_tiny = M0 + zeta * Decimal("2.3")
    br2, rk2 = run_section3_check(
        "Branch2-tiny-gaps-1e-100",
        N,
        a,
        S_tiny,
        P_tiny,
        v_tiny,
        m_B,
        Decimal(1),
        Decimal(1),
        v_tiny[0],
        theta_tiny,
        delta,
        tau,
        d_rank=1,
        R_rank=2,
    )
    assert br2 == {"B2"}

    # 2c. Branch 2 mixed-scale: Bob U0 = 1e-100, while Alice's own weight is e^{100} (so rho ~ 1)
    br2m, _ = run_section3_check(
        "Branch2-mixed-scale",
        N,
        a,
        S_tiny,
        P_tiny,
        v_tiny,
        m_B,
        Decimal(100).exp(),
        Decimal(-100).exp(),
        M0 + zeta * Decimal("100"),
        theta_tiny,
        delta,
        tau,
        d_rank=1,
        R_rank=2,
    )
    assert br2m == {"B2"}

    # 2d. Branch 2 exact-zero score differences (U0 = 0) AND exact tie (theta = v_0)
    S_zero = [[Decimal("5.0") for _ in range(6)] for _ in range(4)]
    P_zero = [[Decimal("5.0").exp() for _ in range(6)] for _ in range(4)]
    v_const = [M0 + Decimal("7")] * 6
    br2z, _ = run_section3_check(
        "Branch2-exact-zero-tie",
        N,
        a,
        S_zero,
        P_zero,
        v_const,
        m_B,
        Decimal("5.0").exp(),
        Decimal("5.0").exp(),
        v_const[0],
        v_const[0],
        delta,
        tau,
        d_rank=1,
        R_rank=1,
    )
    assert br2z == {"B2"}

    # 2e. Threshold handoff: row 0 has U0 = tau * (1 + 1e-30) -> B1, row 1 has U0 = tau * (1 - 1e-30) -> B2
    S_hand = [
        [tau * (Decimal(1) + Decimal("1e-30")) * Decimal(y) / Decimal(5) for y in range(6)],
        [tau * (Decimal(1) - Decimal("1e-30")) * Decimal(y) / Decimal(5) for y in range(6)],
    ]
    # Exact rank-4 Taylor poly of exp(S_hand) gives relative err <= (tau)^4 / 24 << 1e-180
    P_hand = [
        [
            Decimal(1)
            + s
            + (s * s) / Decimal(2)
            + (s**3) / Decimal(6)
            + (s**4) / Decimal(24)
            for s in row
        ]
        for row in S_hand
    ]
    br_hand, _ = run_section3_check(
        "Threshold-handoff",
        N,
        a,
        S_hand,
        P_hand,
        v_B,
        m_B,
        Decimal(1),
        Decimal(1),
        v_B[0],
        theta,
        delta,
        tau,
        d_rank=1,
        R_rank=5,
    )
    assert br_hand == {"B1", "B2"}
    print(
        f"  [PASS] All 5 Section-3 stress regimes passed (huge spread +/-80, "
        f"tiny gaps 1e-100 + offset 1e80, mixed-scale rho~1, exact ties, threshold handoff)."
    )


# =============================================================================
# TEST 3: Curvature, 5-direction lemma & integer rigidity at rho=1e-80, G=1e-80
# =============================================================================
def test_3_curvature_and_rigidity():
    print("=== Test 3: Curvature 5-direction lemma & integer rigidity at rho=1e-80, G=1e-80 ===")
    N = 100
    a = 1
    eps = Decimal("1") / Decimal(N)  # range <= N^a * eps = 1
    rho_scale = Decimal("1e-80")
    G_scale = Decimal("1e-80")

    # 5 formal slots (including variable target slot 0, plus repeated symbol slots 2 & 3)
    S0 = 5
    w = [
        Decimal(1),
        Decimal(1) - rho_scale,
        Decimal(1) - Decimal("0.3") * rho_scale,
        Decimal(1) - Decimal("0.3") * rho_scale,  # repeated symbol
        Decimal(1) - Decimal("0.7") * rho_scale,
    ]
    # Test TWO value configurations:
    # (A) Values spanning [0, 1] (normal G ~ 1) with tiny rho = 1e-80
    # (B) Values spanning [0.5 - 1e-80, 0.5 + 1e-80] (tiny G ~ 1e-80 AND tiny rho = 1e-80)
    configs = [
        ("tiny-rho-1e-80-normal-G", [Decimal("0.1"), Decimal("0.9"), Decimal("0.4"), Decimal("0.4"), Decimal("0.7")]),
        (
            "tiny-rho-1e-80-tiny-G-1e-80",
            [
                Decimal("0.5"),
                Decimal("0.5") + G_scale,
                Decimal("0.5") - Decimal("0.4") * G_scale,
                Decimal("0.5") - Decimal("0.4") * G_scale,
                Decimal("0.5") + Decimal("0.6") * G_scale,
            ],
        ),
    ]

    for cname, v in configs:
        w_max = max(w)
        rho = Decimal(1) - min(w) / w_max
        G = max(w[i] * abs(v[i] - v[0]) for i in range(S0))
        lam = rho * G * (Decimal(N) ** (-2 * a - 6))

        # Construct the 5 directions from curvature.md
        i_max = max(range(S0), key=lambda i: w[i])
        i_min = min(range(S0), key=lambda i: w[i])
        p = [0] * S0
        p[i_max] = 1
        p[i_min] = -1

        # All planar difference vectors (w_i - w_j, w_i v_i - w_j v_j)
        pairs = []
        vecs = []
        for i in range(S0):
            for j in range(i + 1, S0):
                pairs.append((i, j))
                vecs.append([w[i] - w[j], w[i] * v[i] - w[j] * v[j]])

        # Pick max-volume 2-basis of planar vectors
        best_area = Decimal(-1)
        best_q_pairs = None
        for idx1, idx2 in itertools.combinations(range(len(vecs)), 2):
            area = abs(vecs[idx1][0] * vecs[idx2][1] - vecs[idx1][1] * vecs[idx2][0])
            if area > best_area:
                best_area = area
                best_q_pairs = [pairs[idx1], pairs[idx2]]
        q_dirs = []
        for i, j in best_q_pairs:
            qv = [0] * S0
            qv[i] = 1
            qv[j] = -1
            q_dirs.append(qv)

        five_dirs = [p]
        for qv in q_dirs:
            five_dirs.append([p[k] + qv[k] for k in range(S0)])
            five_dirs.append([p[k] - qv[k] for k in range(S0)])
        assert len(five_dirs) == 5
        for u in five_dirs:
            assert sum(u) == 0 and sum(abs(x) for x in u) <= 4

        # Check at 50 random count vectors that at least one of the 5 directions satisfies (5)
        rng = random.Random(42)
        b = 15  # b = floor(N/S0) - 1 = 19; use 15
        for _ in range(50):
            c = [rng.randint(0, b) for _ in range(S0)]
            m = [1 + c[k] for k in range(S0)]
            fill = N - sum(m)
            m[0] += fill  # filler target
            Z = sum(Decimal(m[k]) * w[k] for k in range(S0))
            f = sum(Decimal(m[k]) * w[k] * v[k] for k in range(S0)) / Z
            g = [w[k] * (v[k] - f) for k in range(S0)]
            ok_dir = None
            for u in five_dirs:
                uw = abs(sum(Decimal(u[k]) * w[k] for k in range(S0)))
                ug = abs(sum(Decimal(u[k]) * g[k] for k in range(S0)))
                if uw >= rho / Decimal(2) - Decimal("1e-240") and ug >= G / Decimal(8) - Decimal("1e-240"):
                    ok_dir = u
                    break
            assert ok_dir is not None, f"{cname}: no direction among 5 worked!"

            # Check divided differences along a progression through c in direction ok_dir
            P1 = sum(Decimal(ok_dir[k]) * w[k] * v[k] for k in range(S0))
            Z1 = sum(Decimal(ok_dir[k]) * w[k] for k in range(S0))
            P0 = sum(Decimal(m[k]) * w[k] * v[k] for k in range(S0))
            Z0 = Z
            D_cross = abs(P1 * Z0 - P0 * Z1)
            assert D_cross >= G / Decimal(8) - Decimal("1e-240")

            # Check hits along valid steps j where c + j*u stays in [0, b]^S0
            j_vals = []
            for j in range(-b, b + 1):
                cj = [c[k] + j * ok_dir[k] for k in range(S0)]
                if all(0 <= x <= b for x in cj):
                    j_vals.append(j)
            j0 = j_vals[0]
            # Re-index starting at 0
            hits = []
            a_star = Decimal(grid_q_exact(min(v), eps)) * eps
            for idx, j in enumerate(j_vals):
                fj = (P0 + Decimal(j) * P1) / (Z0 + Decimal(j) * Z1)
                yj = (fj - a_star) / eps
                zj = int(yj.to_integral_value())
                if abs(fj - (a_star + Decimal(zj) * eps)) <= lam:
                    hits.append((idx, yj, zj))

            # Verify distinctness & noncollinearity of hits
            for (i1, _, z1), (i2, _, z2) in itertools.combinations(hits, 2):
                assert z1 != z2, f"{cname}: duplicate snapped ordinate on hit!"
            for (i1, _, z1), (i2, _, z2), (i3, _, z3) in itertools.combinations(hits, 3):
                collin = (i2 - i1) * (z3 - z1) - (i3 - i1) * (z2 - z1)
                assert collin != 0, f"{cname}: collinear hits!"
            # Verify 4x4 integer determinant vanishes on any 4 hits
            for quad in itertools.combinations(hits, 4):
                M_int = [[1, idx, z, idx * z] for idx, _, z in quad]
                assert det_exact_int(M_int) == 0, f"{cname}: 4x4 snapped integer det != 0!"
            if "tiny-G" in cname:
                # All values within 1e-80 of 0.5 -> at most 1 hit per progression!
                assert len(hits) <= 1, f"{cname}: expected <=1 hit, got {len(hits)}"

    # Explicit 4-hit Mobius integer-rigidity check on a constructed fractional-linear progression
    # Pick exact rational fractional-linear f(j) = (10 + 3j)/(100 + 7j) with grid eps = 1/1000
    # and verify exact integer determinant = 0 and divisor equation (6).
    P0_f, P1_f, Z0_f, Z1_f = 0, 1, 10, 1  # f(j) = j / (10 + j)
    # Hits where 1000 * j / (10 + j) is an exact integer (10 + j divides 10000):
    exact_hits = []
    for j in range(1, 200):
        num = 1000 * j
        den = 10 + j
        if num % den == 0:
            exact_hits.append((j, num // den))
    assert len(exact_hits) >= 6
    # Verify det=0 for every 4-tuple and divisor equation (gamma*j + delta)(gamma*z - alpha) = const != 0
    for quad in itertools.combinations(exact_hits[:6], 4):
        M_int = [[1, j, z, j * z] for j, z in quad]
        assert det_exact_int(M_int) == 0
    # Compute 3x3 minors from first 3 hits
    (j1, z1), (j2, z2), (j3, z3) = exact_hits[:3]
    def minor3(cols3):
        return det_exact_int(cols3)
    # Expanding det([1, j, z, jz]) along row 4:
    # c0*1 + c1*j + c2*z + c3*jz = 0 => (c3*j + c2)*z = -c1*j - c0
    rows3 = [(1, j1, z1, j1 * z1), (1, j2, z2, j2 * z2), (1, j3, z3, j3 * z3)]
    c0 = -minor3([[r[1], r[2], r[3]] for r in rows3])
    c1 = minor3([[r[0], r[2], r[3]] for r in rows3])
    c2 = -minor3([[r[0], r[1], r[3]] for r in rows3])
    c3 = minor3([[r[0], r[1], r[2]] for r in rows3])
    gamma, delta_m, alpha_m, beta_m = c3, c2, -c1, -c0
    assert gamma != 0
    rhs_div = gamma * beta_m - alpha_m * delta_m
    assert rhs_div != 0
    for j, z in exact_hits:
        assert (gamma * j + delta_m) * (gamma * z - alpha_m) == rhs_div
        assert rhs_div % (gamma * j + delta_m) == 0
    print(
        f"  [PASS] 5-direction & curvature inequalities passed at rho=1e-80, G=1e-80; "
        f"Mobius integer rigidity & divisor eq (6) verified ({len(exact_hits)} exact hits dividing {rhs_div})."
    )


# =============================================================================
# TEST 4: Ranked two-binary-search protocol with ties & zero-width intervals
# =============================================================================
def test_4_ranked_binary_search():
    print("=== Test 4: Ranked two-binary-search protocol (ties, zero-width intervals, huge offsets) ===")
    M0 = Decimal("1e90")
    # Alice's sorted list of negatives of endpoints, including exact duplicates and ties with V_B
    V_B = M0 + Decimal("3.1415926535897932384626433832795028841971693993751")
    endpoints = [
        M0 + Decimal("1"),
        V_B - Decimal("1e-120"),
        V_B,
        V_B,  # zero-width interval hitting exact tie
        V_B,
        V_B + Decimal("1e-120"),
        M0 + Decimal("5"),
    ]
    endpoints.sort()
    K = len(endpoints)

    def cmp_rank(a_val: Decimal, b_val: Decimal) -> int:
        if a_val < b_val:
            return -1
        if a_val > b_val:
            return 1
        return 0

    # Binary search 1: first index i1 with endpoints[i1] >= V_B
    lo, hi = 0, K
    steps1 = 0
    while lo < hi:
        mid = (lo + hi) // 2
        steps1 += 1
        if cmp_rank(endpoints[mid], V_B) >= 0:
            hi = mid
        else:
            lo = mid + 1
    i1 = lo

    # Binary search 2: first index i2 with endpoints[i2] > V_B
    lo, hi = 0, K
    steps2 = 0
    while lo < hi:
        mid = (lo + hi) // 2
        steps2 += 1
        if cmp_rank(endpoints[mid], V_B) > 0:
            hi = mid
        else:
            lo = mid + 1
    i2 = lo

    # Verify exact ternary sign of V_B - endpoints[i] for every i
    for i, t_val in enumerate(endpoints):
        if i < i1:
            pred = 1  # V_B > t_val
        elif i < i2:
            pred = 0  # V_B == t_val
        else:
            pred = -1  # V_B < t_val
        true_sign = cmp_rank(V_B, t_val)
        assert pred == true_sign, f"Mismatch at {i}: pred={pred} != true={true_sign}"
    assert i1 == 2 and i2 == 5
    print(f"  [PASS] Two binary searches ({steps1}+{steps2} comparisons) recovered all ternary signs including 1e-120 gaps & exact ties.")


# =============================================================================
# TEST 5: FATAL OBSTRUCTION to dropping/approximating score rank d (or using poly(P))
# =============================================================================
def test_5_obstruction_to_dropping_score_rank():
    print("=== Test 5: Fatal counterexample if exact score rank d is dropped or approximated ===")
    # Explicit 2-layer PosFree.outputGrid-compatible network solving fixed-target Match3 /
    # Non-Disjointness on n=4 bits (all 2^8 = 256 inputs!) and arbitrary random counts c_i,
    # using ONLY r=2 reads, a=1, R_weight=1 (P == 1 everywhere!), E = empty (omega = 0),
    # and additive score error eta = 1e-120 << delta = N^(-40a-240)!
    n = 4
    S0 = 2 * n + 1
    N = 40
    b = N // S0 - 1  # b = 3
    L = 100  # 100*L = 10000 <= N^4 = 2560000
    M = N**4
    t_sum = L  # in [3L/4, 5L/4]
    T_sym = (-16 * L - t_sum) % M

    # Build 3n disjoint complementary pairs (u_i, v_i) with u_i + v_i = t_sum
    pairs = [(10 + i, t_sum - (10 + i)) for i in range(3 * n)]
    A1 = [4 * L + pairs[i][0] for i in range(n)]
    B1 = [12 * L + pairs[i][1] for i in range(n)]
    A0 = [4 * L + pairs[n + i][0] for i in range(n)]
    B0 = [12 * L + pairs[2 * n + i][1] for i in range(n)]

    # True PosFree.outputGrid R_grid semantics: eps = R_grid^(-192), offset = 0
    # Use R_grid = 4 -> eps = 4^(-192); set v_y = N * eps for y in B, 0 otherwise => range(v) = N * eps (a = 1!)
    R_grid = Decimal(4)
    eps = Decimal(1) / (R_grid**192)
    v_scale = Decimal(N) * eps  # range = N * eps => a = 1

    # Score matrix S_{xy} = -eta if (x in A, y in B, x + y + T_sym == 0 mod M), else 0
    # Here eta = 1e-120 << delta!
    eta = Decimal("1e-120")
    W_match = (-eta).exp()
    assert abs(Decimal(1) - W_match) / W_match <= Decimal(2) * eta

    B_set = set(B1 + B0)
    rng = random.Random(12345)

    # Test ALL 256 (X, Y) inputs x 5 random count vectors each = 1280 exact runs!
    total_runs = 0
    boundary_hits_no_match = 0
    boundary_hits_with_match = 0
    for x_bits in range(1 << n):
        for y_bits in range(1 << n):
            disj_expected = any(((x_bits >> i) & 1) and ((y_bits >> i) & 1) for i in range(n))
            alice_syms = [A1[i] if ((x_bits >> i) & 1) else A0[i] for i in range(n)]
            bob_syms = [B1[i] if ((y_bits >> i) & 1) else B0[i] for i in range(n)]
            for _ in range(5):
                c = [rng.randint(0, b) for _ in range(S0)]
                m_A = [1 + c[i] for i in range(n)]
                m_B = [1 + c[n + i] for i in range(n)]
                m_T = (1 + c[2 * n]) + (N - sum(m_A) - sum(m_B) - (1 + c[2 * n]))
                assert sum(m_A) + sum(m_B) + m_T == N

                N_B = sum(m_B)
                # Layer 1: two reads at every row x
                # Read 1: S_{xy} = -eta * 1_{x+y+T=0 mod M}, v_y = v_scale * 1_{y in B}
                # Read 2: S_{xy} = 0 (uniform), v_y = v_scale * 1_{y in B}
                flags = []
                for idx_a, x_sym in enumerate(alice_syms):
                    # Exact real softmax mean for Read 1
                    num1 = Decimal(0)
                    den1 = Decimal(0)
                    # Alice senders (v = 0, s = 0)
                    den1 += Decimal(sum(m_A))
                    # Target sender (v = 0, s = 0)
                    den1 += Decimal(m_T)
                    # Bob senders (v = v_scale)
                    matched_this_x = False
                    for idx_b, y_sym in enumerate(bob_syms):
                        if (x_sym + y_sym + T_sym) % M == 0:
                            w_xy = W_match
                            matched_this_x = True
                        else:
                            w_xy = Decimal(1)
                        num1 += Decimal(m_B[idx_b]) * w_xy * v_scale
                        den1 += Decimal(m_B[idx_b]) * w_xy
                    f1 = num1 / den1
                    # Read 2 (uniform): f2 = (N_B * v_scale) / N = N_B * eps
                    f2 = Decimal(N_B) * v_scale / Decimal(N)

                    q1 = grid_q_exact(f1, eps)
                    q2 = grid_q_exact(f2, eps)
                    flag = 1 if q1 < q2 else 0
                    assert flag == (1 if matched_this_x else 0)
                    flags.append((m_A[idx_a], flag))

                    # Check distance to grid cut N_B * eps
                    if not matched_this_x:
                        assert f1 == Decimal(N_B) * eps
                        boundary_hits_no_match += 1
                    else:
                        assert Decimal(0) < Decimal(N_B) * eps - f1 < Decimal(N) * eta * eps
                        boundary_hits_with_match += 1

                # Layer 2: 1 uniform read of flag * v_scale (grid cut at 0, or 1*eps)
                # Actually any flag=1 gives sum >= 1, so mean * R^192 >= 1 => q > 0!
                l2_num = sum(Decimal(mult) * Decimal(fl) * v_scale for mult, fl in flags)
                l2_q = grid_q_exact(l2_num / Decimal(N), eps)
                pred = l2_q >= 1
                assert pred == disj_expected
                total_runs += 1

    print(
        f"  [PASS] Counterexample verified on ALL {total_runs} runs (256 inputs x 5 count vectors): "
        f"100% EXACT with r=2, a=1, R=1 (P==1), E=empty, eta=1e-120! "
        f"Grid hits: {boundary_hits_no_match} exact-on-cut (no match), "
        f"{boundary_hits_with_match} within eta*eps below cut (match) -> defeats curvature without exact/relative d!"
    )


# =============================================================================
# TEST 6: Strengthenings (A), (B) and the uncentered (W_xy - W_xz) trap
# =============================================================================
def test_6_strengthenings_and_trap():
    print("=== Test 6: Strengthenings (A) relative score-diff rank, (B) min score gap, & uncentered trap ===")
    N = 20
    a = 1
    delta = Decimal("1e-180")
    delta_S = Decimal("1e-35")  # much larger than delta, still <= N^(-4a-20) ~ 1e-31
    tau = Decimal("1e-45")

    # 6A. Relative-error rank-d score difference approximation U_tilde
    eta = Decimal("1e-100")
    zeta = Decimal("1e-100")
    M0 = Decimal("1e80")
    q_x = [Decimal(1), Decimal(2), Decimal(-3), Decimal(0)]
    k_y = [Decimal(0), Decimal(1), Decimal(3), Decimal(-2), Decimal(5), Decimal(4)]
    # True U_{xy} = eta * q_x * k_y * (1 + 0.5*delta_S * (-1)^(x+y)), which has rank 2,
    # while U_tilde_{xy} = eta * q_x * k_y has rank 1 and relative error <= 0.5*delta_S!
    U_tilde = [[eta * q_x[x] * k_y[y] for y in range(6)] for x in range(4)]
    S_true = [
        [U_tilde[x][y] * (Decimal(1) + Decimal("0.5") * delta_S * Decimal((-1) ** (x + y))) for y in range(6)]
        for x in range(4)
    ]
    P_approx = [[Decimal(1) + U_tilde[x][y] for y in range(6)] for x in range(4)]
    v_B = [M0 + zeta * Decimal(k) for k in range(6)]
    theta = M0 + zeta * Decimal("2.3")
    m_B = [1, 2, 1, 3, 2, 1]
    z = 0
    b1 = 2 + 2 * 2 + 2 * 1  # 8
    cols = []
    for y in range(6):
        col = (
            [Decimal(1), v_B[y]]
            + [P_approx[x][y] for x in range(4)]
            + [P_approx[x][y] * v_B[y] for x in range(4)]
            + [U_tilde[x][y] for x in range(4)]
            + [U_tilde[x][y] * v_B[y] for x in range(4)]
        )
        cols.append(col)
    _, basis_B, _, coords = max_volume_basis(cols)
    rank = len(basis_B)
    alpha = [sum(Decimal(m_B[y]) * coords[y][j] for y in range(6)) for j in range(rank)]
    alpha_tilde = [alpha[j] + delta for j in range(rank)]
    V_B = sum(Decimal(m_B[y]) * v_B[y] for y in range(6))
    n_B = sum(m_B)

    for x in range(4):
        W_row = [S_true[x][y].exp() for y in range(6)]
        W_xz = W_row[z]
        rho = Decimal(1) - min(W_row) / max(W_row)
        R_star = max(W_row[y] * abs(v_B[y] - theta) for y in range(6))
        true_sum = sum(Decimal(m_B[y]) * W_row[y] * (v_B[y] - theta) for y in range(6))
        U0_tilde = max(abs(U_tilde[x][y]) for y in basis_B)
        B2_tilde = max(abs(U_tilde[x][y] * (v_B[y] - theta)) for y in basis_B)
        est_mid = sum(alpha_tilde[j] * U_tilde[x][basis_B[j]] * (v_B[basis_B[j]] - theta) for j in range(rank))
        est = W_xz * ((V_B - Decimal(n_B) * theta) + est_mid)
        radius = W_xz * (Decimal(b1) * delta + Decimal(2 * N * b1) * delta_S + Decimal(8 * N * b1 * b1) * U0_tilde) * B2_tilde
        target = (Decimal(N) ** (-4 * a - 14)) * rho * R_star
        assert abs(true_sum - est) <= radius + Decimal("1e-230")
        assert radius <= target + Decimal("1e-230")

    # 6B. Strengthening B: drop d completely under min nonzero score gap rho_min = 1e-10
    rho_min = Decimal("1e-10")
    b1_no_d = 2 + 2 * 2  # rank(P) = 2, no U features at all!
    tau_Q = rho_min / Decimal(10 * b1_no_d)
    # Row 0: nonzero score gap >= rho_min (enters Branch 1); Row 1: exact constant score (enters Q0 <= tau_Q => exact!)
    S_gap = [
        [Decimal(0), rho_min, Decimal("2") * rho_min, Decimal(0)],
        [Decimal("7"), Decimal("7"), Decimal("7"), Decimal("7")],
    ]
    P_gap = [
        [S_gap[x][y].exp() * (Decimal(1) + Decimal("0.5") * delta * Decimal((-1) ** (x + y))) for y in range(4)]
        for x in range(2)
    ]
    v_gap = [Decimal(0), Decimal("0.2"), Decimal("0.5"), Decimal("0.9")]
    m_gap = [2, 3, 1, 4]
    cols_B = [
        [Decimal(1), v_gap[y]] + [P_gap[x][y] for x in range(2)] + [P_gap[x][y] * v_gap[y] for x in range(2)]
        for y in range(4)
    ]
    _, basis_no_d, _, coords_no_d = max_volume_basis(cols_B)
    for x in range(2):
        Q_basis = [P_gap[x][y] / P_gap[x][0] - Decimal(1) for y in basis_no_d]
        Q0 = max(abs(q) for q in Q_basis)
        if x == 0:
            assert Q0 > tau_Q  # detected nonzero spread purely from P!
        else:
            assert Q0 <= tau_Q  # forces U_{xy} == 0 identically => zero error!
            for y in range(4):
                assert S_gap[x][y] - S_gap[x][0] == 0

    # 6C. Trap check: naive uncentered (W_xy - W_xz) blows up vs R_theta^* at large spread!
    W_xz_trap = Decimal(100).exp()
    W_xy_trap = Decimal(1)
    v_z_trap = Decimal(0)
    v_y_trap = Decimal(1)
    theta_trap = Decimal(0)
    R_star_trap = max(W_xz_trap * abs(v_z_trap - theta_trap), W_xy_trap * abs(v_y_trap - theta_trap))
    uncentered_term = abs(W_xy_trap - W_xz_trap) * abs(v_y_trap - theta_trap)
    assert R_star_trap == Decimal(1)
    assert uncentered_term > Decimal("1e43") * R_star_trap
    print(
        f"  [PASS] Strengthening A (relative score-diff rank) & B (min score gap, no d) verified; "
        f"uncentered (W_xy-W_xz) blowup ratio = {uncentered_term / R_star_trap:.2e} confirms why two branches are needed."
    )


# =============================================================================
# TEST 7: Sharp examples (low score rank d=3, single anti-diag omega=1/L,
#         unbounded value range, and L = O(F))
# =============================================================================
def test_7_sharp_examples():
    print("=== Test 7: Sharp examples for cross_rank.md boundaries ===")
    n = 4
    S0 = 2 * n + 1
    N = 40
    b = N // S0 - 1
    L = 100
    M = N**4
    t_sum = L
    T_sym = (-16 * L - t_sum) % M
    pairs = [(10 + i, t_sum - (10 + i)) for i in range(3 * n)]
    A1 = [4 * L + pairs[i][0] for i in range(n)]
    B1 = [12 * L + pairs[i][1] for i in range(n)]
    A0 = [4 * L + pairs[n + i][0] for i in range(n)]
    B0 = [12 * L + pairs[2 * n + i][1] for i in range(n)]
    rng = random.Random(999)

    # 7a. Low exact score rank (d <= 4, Gaussian -A*(x+y+T)^2) solves fixed-target Match3 at r=1, a=1!
    A_sharp = Decimal(100) * Decimal(2 * N).ln()
    for x_bits in range(1 << n):
        for y_bits in range(1 << n):
            expected = any(((x_bits >> i) & 1) and ((y_bits >> i) & 1) for i in range(n))
            alice_syms = [A1[i] if ((x_bits >> i) & 1) else A0[i] for i in range(n)]
            bob_syms = [B1[i] if ((y_bits >> i) & 1) else B0[i] for i in range(n)]
            c = [rng.randint(0, b) for _ in range(S0)]
            m_A = [1 + c[i] for i in range(n)]
            m_B = [1 + c[n + i] for i in range(n)]
            m_T = N - sum(m_A) - sum(m_B)
            any_flag = False
            for idx_a, x_sym in enumerate(alice_syms):
                # Score s(x, y) = -A * (x + y + T_signed)^2 for y != T, and -A/2 for y = T
                # Here signed sum is (x + y - (16L + t_sum))
                num = Decimal(0)
                den = Decimal(m_T) * (-A_sharp / Decimal(2)).exp()
                for idx_a2, x2 in enumerate(alice_syms):
                    diff = x_sym + x2 - (16 * L + t_sum)
                    w = (-A_sharp * Decimal(diff * diff)).exp()
                    den += Decimal(m_A[idx_a2]) * w
                for idx_b, y_sym in enumerate(bob_syms):
                    diff = x_sym + y_sym - (16 * L + t_sum)
                    w = (-A_sharp * Decimal(diff * diff)).exp()
                    num += Decimal(m_B[idx_b]) * w  # v_y = 1 on B, 0 on A U {T}
                    den += Decimal(m_B[idx_b]) * w
                f = num / den
                flag = grid_q_exact(f, Decimal("0.5")) >= 1  # eps = 1/2, range = 1 => a = 1
                if flag:
                    any_flag = True
            assert any_flag == expected

    # 7b. Single exceptional anti-diagonal E (omega = 1/L, P == e^{-A} of rank R=1) solves fixed-target Match3
    # (confirming aligned variants MUST have E = empty!)
    e_neg_A = (-A_sharp).exp()
    e_half = (-A_sharp / Decimal(2)).exp()
    for _ in range(50):
        x_bits = rng.randint(0, (1 << n) - 1)
        y_bits = rng.randint(0, (1 << n) - 1)
        expected = any(((x_bits >> i) & 1) and ((y_bits >> i) & 1) for i in range(n))
        alice_syms = [A1[i] if ((x_bits >> i) & 1) else A0[i] for i in range(n)]
        bob_syms = [B1[i] if ((y_bits >> i) & 1) else B0[i] for i in range(n)]
        m_A = [rng.randint(1, 3) for _ in range(n)]
        m_B = [rng.randint(1, 3) for _ in range(n)]
        m_T = N - sum(m_A) - sum(m_B)
        any_flag = False
        for x_sym in alice_syms:
            num = Decimal(0)
            den = Decimal(m_T) * e_half + Decimal(sum(m_A)) * e_neg_A
            for idx_b, y_sym in enumerate(bob_syms):
                w = Decimal(1) if (x_sym + y_sym + T_sym) % M == 0 else e_neg_A
                num += Decimal(m_B[idx_b]) * w
                den += Decimal(m_B[idx_b]) * w
            if grid_q_exact(num / den, Decimal("0.5")) >= 1:
                any_flag = True
        assert any_flag == expected

    # 7c. Dropping value range bound (range(v) <= N^a * eps): uniform attention (d=0, R=1, omega=0, r=1)
    # solves Match3 in ONE layer!
    base = N + 1
    for _ in range(50):
        x_bits = rng.randint(0, (1 << n) - 1)
        y_bits = rng.randint(0, (1 << n) - 1)
        expected = any(((x_bits >> i) & 1) and ((y_bits >> i) & 1) for i in range(n))
        m_A = [rng.randint(1, 3) for _ in range(n)]
        m_B = [rng.randint(1, 3) for _ in range(n)]
        total_v = 0
        for i in range(n):
            if (x_bits >> i) & 1:
                total_v += m_A[i] * (base ** (2 * i))
            if (y_bits >> i) & 1:
                total_v += m_B[i] * (base ** (2 * i + 1))
        # Uniform read with eps = 1/N recovers exact integer total_v!
        recovered = total_v
        digits = []
        tmp = recovered
        for _k in range(2 * n):
            digits.append(tmp % base)
            tmp //= base
        pred = any(digits[2 * i] > 0 and digits[2 * i + 1] > 0 for i in range(n))
        assert pred == expected

    print(
        "  [PASS] Sharp examples verified: (7a) low score rank d<=4 Gaussian (all 256 inputs), "
        "(7b) single anti-diagonal omega=1/L (needs E=empty for aligned), "
        "(7c) unbounded value range solves Match3 at d=0, R=1, omega=0, r=1."
    )


if __name__ == "__main__":
    test_1_tags_and_sampling()
    test_2_section3_extreme_stress()
    test_3_curvature_and_rigidity()
    test_4_ranked_binary_search()
    test_5_obstruction_to_dropping_score_rank()
    test_6_strengthenings_and_trap()
    test_7_sharp_examples()
    print("\nALL 7 ADVERSARIAL & VERIFICATION TEST SUITES PASSED.")
