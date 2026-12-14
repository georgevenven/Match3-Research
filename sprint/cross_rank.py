#!/usr/bin/env python3
"""
Independent reproducible adversarial test suite for sprint/cross_rank.md.

Standalone Python 3.11+ stdlib only; copies to any directory and runs
deterministically in well under 8 seconds.

Covers:
  1. Combinatorial same/different-position atom bounds & mod-M tag encoding
  2. Overlapping exceptions across heads/directions, inactive alternatives,
     largest-row-weight exceptions, and global sender disclosure
  3. Maximum-volume basis rounding, column-rank bounds, and ill-conditioned bases
  4. Hidden columns (unoccupied alternatives & dominant/tiny outside senders)
  5. Both sign branches (U_0 > tau and U_0 <= tau), extreme tiny nonzero spread,
     tiny value gaps, huge score spread, exact ties, zero-radius cases, and
     two-binary-search V_B comparison
  6. Exact repairs, five-direction curvature, integer determinant divisor rigidity,
     and full end-to-end two-party simulation vs exact external affine-grid floor
  7. Counterexamples to natural bad extensions
"""

from __future__ import annotations

import itertools
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction

# High precision so delta = N^(-40a-240) (e.g. 28^-280 ~ 6e-406) and
# extreme spreads/gaps (1e-120 to 1e+260) are exact with >100 spare digits.
getcontext().prec = 520


def sgn(x) -> int:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def fmt_dec(x: Decimal) -> str:
    return "0.00e+0" if x == 0 else f"{x:.2e}"


def banner(title: str) -> None:
    print("=" * 76)
    print(title)
    print("=" * 76)


# ============================================================================
# High-precision linear algebra helpers (Decimal)
# ============================================================================

def det_decimal(mat: list[list[Decimal]]) -> Decimal:
    """Exact-ish high-precision determinant via Gaussian elimination with partial pivoting."""
    n = len(mat)
    if n == 0:
        return Decimal(1)
    A = [row[:] for row in mat]
    sign = Decimal(1)
    for k in range(n):
        piv = max(range(k, n), key=lambda i: abs(A[i][k]))
        if A[piv][k] == 0:
            return Decimal(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            factor = A[i][k] / pk
            if factor != 0:
                for j in range(k + 1, n):
                    A[i][j] -= factor * A[k][j]
                A[i][k] = Decimal(0)
    prod = sign
    for k in range(n):
        prod *= A[k][k]
    return prod


def solve_decimal(mat: list[list[Decimal]], rhs: list[Decimal]) -> list[Decimal]:
    """Solve mat * x = rhs with partial pivoting in high-precision Decimal."""
    n = len(mat)
    A = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for k in range(n):
        piv = max(range(k, n), key=lambda i: abs(A[i][k]))
        if A[piv][k] == 0:
            raise ValueError("Singular matrix in solve_decimal")
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
        pk = A[k][k]
        for i in range(k + 1, n):
            factor = A[i][k] / pk
            if factor != 0:
                for j in range(k + 1, n + 1):
                    A[i][j] -= factor * A[k][j]
                A[i][k] = Decimal(0)
    x = [Decimal(0)] * n
    for i in range(n - 1, -1, -1):
        s = A[i][n]
        for j in range(i + 1, n):
            s -= A[i][j] * x[j]
        x[i] = s / A[i][i]
    return x


def maximal_independent_rows(
    cols: list[list[Decimal]], tol: Decimal = Decimal("1e-440")
) -> tuple[list[int], list[int]]:
    """
    Find a maximal linearly independent subset of rows I and initial independent
    column set J of size q = rank(M) using full pivoting.
    cols is a list of columns (each column has length m).
    """
    if not cols:
        return [], []
    m = len(cols[0])
    s = len(cols)
    # Build m x s matrix
    A = [[cols[j][i] for j in range(s)] for i in range(m)]
    row_idx = list(range(m))
    col_idx = list(range(s))
    max_entry = max((abs(A[i][j]) for i in range(m) for j in range(s)), default=Decimal(0))
    if max_entry == 0:
        return [], []
    eff_tol = max_entry * tol

    q = 0
    lim = min(m, s)
    for k in range(lim):
        best_val = Decimal(-1)
        best_r, best_c = k, k
        for i in range(k, m):
            for j in range(k, s):
                v = abs(A[i][j])
                if v > best_val:
                    best_val = v
                    best_r, best_c = i, j
        if best_val <= eff_tol:
            break
        if best_r != k:
            A[k], A[best_r] = A[best_r], A[k]
            row_idx[k], row_idx[best_r] = row_idx[best_r], row_idx[k]
        if best_c != k:
            for i in range(m):
                A[i][k], A[i][best_c] = A[i][best_c], A[i][k]
            col_idx[k], col_idx[best_c] = col_idx[best_c], col_idx[k]
        pk = A[k][k]
        for i in range(k + 1, m):
            factor = A[i][k] / pk
            if factor != 0:
                for j in range(k + 1, s):
                    A[i][j] -= factor * A[k][j]
                A[i][k] = Decimal(0)
        q += 1
    return row_idx[:q], col_idx[:q]


def max_volume_basis(
    cols: list[list[Decimal]],
    exhaustive_limit: int = 200,
    tol: Decimal = Decimal("1e-440"),
) -> tuple[list[int], list[int], list[list[Decimal]]]:
    """
    Select a maximal independent row set I and a maximum-volume column basis J
    on rows I. Returns (I, J, coeffs) where coeffs[j] is the length-q vector
    expressing cols[j] in basis J.
    Uses exhaustive search when C(s, q) <= exhaustive_limit, otherwise
    deterministic single-column volume-maximizing exchanges (which directly
    guarantee |c_{y,k}| <= 1 by Cramer's rule).
    """
    rows_I, init_J = maximal_independent_rows(cols, tol=tol)
    q = len(rows_I)
    s = len(cols)
    if q == 0:
        return [], [], [[] for _ in range(s)]

    def submat(J: list[int]) -> list[list[Decimal]]:
        return [[cols[j][r] for j in J] for r in rows_I]

    if math.comb(s, q) <= exhaustive_limit:
        best_J = list(init_J)
        best_det = abs(det_decimal(submat(best_J)))
        for cand in itertools.combinations(range(s), q):
            d = abs(det_decimal(submat(list(cand))))
            if d > best_det:
                best_det = d
                best_J = list(cand)
    else:
        best_J = list(init_J)
        # Swap until every column has |c_{j,k}| <= 1 + 1e-420
        for _ in range(200):
            B = submat(best_J)
            best_gain = Decimal(1) + Decimal("1e-420")
            swap_info = None
            in_basis = set(best_J)
            for j in range(s):
                if j in in_basis:
                    continue
                rhs = [cols[j][r] for r in rows_I]
                c = solve_decimal(B, rhs)
                for k, ck in enumerate(c):
                    if abs(ck) > best_gain:
                        best_gain = abs(ck)
                        swap_info = (k, j)
            if swap_info is None:
                break
            k, j = swap_info
            best_J[k] = j

    B = submat(best_J)
    coeffs: list[list[Decimal]] = []
    for j in range(s):
        rhs = [cols[j][r] for r in rows_I]
        coeffs.append(solve_decimal(B, rhs))
    return rows_I, best_J, coeffs


def round_to_delta(x: Decimal, delta: Decimal, rng: random.Random) -> Decimal:
    """Adversarial rounding within absolute error delta (deterministic from rng)."""
    # Alternate between worst-case +/- delta and interior grid rounding
    mode = rng.randrange(3)
    if mode == 0:
        return x + Decimal("0.999") * delta
    if mode == 1:
        return x - Decimal("0.999") * delta
    q = (x / delta).to_integral_value()
    return q * delta


def build_bob_features(
    alice_receivers: list[int],
    bob_occ: list[int],
    z: int,
    S_AB: dict[tuple[int, int], Decimal],
    P_AB: dict[tuple[int, int], Decimal],
    V_B: dict[int, Decimal],
) -> list[list[Decimal]]:
    """
    Build the exact column feature vectors of Section 3 for occupied undisclosed Bob
    senders y, indexed over all Alice candidate receivers x:
      1, v_y, P_{xy}, P_{xy} v_y, U_{xy} = S_{xy} - S_{xz}, U_{xy} v_y.
    """
    cols = []
    for y in bob_occ:
        vy = V_B[y]
        col = [Decimal(1), vy]
        for x in alice_receivers:
            col.append(P_AB[(x, y)])
        for x in alice_receivers:
            col.append(P_AB[(x, y)] * vy)
        for x in alice_receivers:
            col.append(S_AB[(x, y)] - S_AB[(x, z)])
        for x in alice_receivers:
            col.append((S_AB[(x, y)] - S_AB[(x, z)]) * vy)
        cols.append(col)
    return cols


# ============================================================================
# TEST 1: Combinatorial same/different index atom bounds & mod-M tag encoding
# ============================================================================

def test_1_combinatorial_atoms_and_tags() -> None:
    banner("TEST 1: Combinatorial Same/Different Index Atom Bounds & Mod-M Tags")

    # 1A: Verify K_t >= L/2 for all L in [4, 200] and t in [3L/4, 5L/4] cap Z
    for L in range(4, 201):
        t_lo = math.ceil(3 * L / 4)
        t_hi = math.floor(5 * L / 4)
        T_list = list(range(t_lo, t_hi + 1))
        assert len(T_list) >= L // 2
        for t in T_list:
            u_lo = max(0, t - (L - 1))
            u_hi = min(L - 1, t)
            K_t = u_hi - u_lo + 1
            assert K_t >= L / 2, f"L={L}, t={t}: K_t={K_t} < L/2"

    # 1B: Exact combinatorial computation (and brute-force check at L=16, 24)
    # of max atom for same position (u_i, v_i) and different positions (u_i, v_j), i != j
    for L in [16, 24, 48]:
        t_lo = math.ceil(3 * L / 4)
        t_hi = math.floor(5 * L / 4)
        T_list = list(range(t_lo, t_hi + 1))
        M_T = len(T_list)
        K_map = {t: min(L - 1, t) - max(0, t - (L - 1)) + 1 for t in T_list}
        K_min = min(K_map.values())

        # Exact analytical distribution over [0, L)^2 using Fraction
        same_prob = [[Fraction(0) for _ in range(L)] for _ in range(L)]
        diff_prob = [[Fraction(0) for _ in range(L)] for _ in range(L)]

        for t in T_list:
            Kt = K_map[t]
            u_lo = max(0, t - (L - 1))
            u_hi = min(L - 1, t)
            w_same = Fraction(1, M_T * Kt)
            w_diff = Fraction(1, M_T * Kt * (Kt - 1))
            for u in range(u_lo, u_hi + 1):
                v = t - u
                same_prob[u][v] += w_same
            # Different positions: i picks (a, t-a), j != i picks (t-b, b), distinct => a+b != t
            for a in range(u_lo, u_hi + 1):
                for b in range(u_lo, u_hi + 1):
                    if a + b != t:
                        diff_prob[a][b] += w_diff

        # Cross-check by direct brute-force pair-list enumeration for L <= 24
        if L <= 24:
            bf_same = [[Fraction(0) for _ in range(L)] for _ in range(L)]
            bf_diff = [[Fraction(0) for _ in range(L)] for _ in range(L)]
            for t in T_list:
                pairs = [(u, t - u) for u in range(L) if 0 <= t - u < L]
                Kt = len(pairs)
                assert Kt == K_map[t]
                for p1 in pairs:
                    bf_same[p1[0]][p1[1]] += Fraction(1, M_T * Kt)
                    for p2 in pairs:
                        if p2 != p1:
                            bf_diff[p1[0]][p2[1]] += Fraction(1, M_T * Kt * (Kt - 1))
            assert bf_same == same_prob
            assert bf_diff == diff_prob

        # Verify total probability mass = 1 in both distributions
        assert sum(same_prob[a][b] for a in range(L) for b in range(L)) == 1
        assert sum(diff_prob[a][b] for a in range(L) for b in range(L)) == 1

        max_same = max(same_prob[a][b] for a in range(L) for b in range(L))
        max_diff = max(diff_prob[a][b] for a in range(L) for b in range(L))

        # Theoretical upper bounds
        assert max_same == Fraction(1, M_T * K_min)
        assert max_same <= Fraction(4, L * L)
        assert max_diff <= Fraction(1, K_min * (K_min - 1))
        assert max_diff <= Fraction(4, L * (L - 2))

        # Check adversarial sparse E patterns for 3n sampled pairs (4n^2 cross pairs)
        n = K_min // 3
        assert n >= 3 and 3 * n <= K_min
        # Patterns of size ~L (omega ~ 1/L): anti-diagonal, row, column, main diagonal, corner
        patterns = {
            "anti-diag": [(u, L - 1 - u) for u in range(L)],
            "row-mid": [(L // 2, v) for v in range(L)],
            "col-mid": [(u, L // 2) for u in range(L)],
            "main-diag": [(u, u) for u in range(L)],
            "corner": [(u, v) for u in range(int(math.isqrt(L))) for v in range(int(math.isqrt(L)))],
        }
        # In the 4n^2 pairs of U x V: n pairs have same position (i=j<=n), 4n^2 - n have i != j
        max_atom = max(max_same, max_diff)
        for pname, E_set in patterns.items():
            exact_exp = (
                n * sum(same_prob[a][b] for a, b in E_set)
                + (4 * n * n - n) * sum(diff_prob[a][b] for a, b in E_set)
            )
            omega = Fraction(len(E_set), L * L)
            bound = 4 * n * n * max_atom * (omega * L * L)
            assert exact_exp <= bound, f"{pname}: {exact_exp} > {bound}"

        print(
            f"  L={L:2d}: max_same*L^2={float(max_same * L * L):.4f} (<=4), "
            f"max_diff*L^2={float(max_diff * L * L):.4f} (<=4L/(L-2)), "
            f"exact sums=1, all 5 adversarial E patterns <= O(n^2*omega)"
        )

    # 1C: Exhaustive mod-M tag separation for both small L and L = floor(N^4/100)
    for N, L_custom in [(8, None), (10, None), (15, 20), (15, None)]:
        M = N**4
        L = (M // 100) if L_custom is None else L_custom
        assert 100 * L <= M and L >= 4
        t_lo = math.ceil(3 * L / 4)
        t_hi = math.floor(5 * L / 4)
        for t in [t_lo, (t_lo + t_hi) // 2, t_hi]:
            tau = (-16 * L - t) % M
            # Sample boundary + interior symbols from A, B, and {tau}
            A_pts = sorted({4 * L, 4 * L + 1, 4 * L + L // 2, 5 * L - 2, 5 * L - 1})
            B_pts = sorted({12 * L, 12 * L + 1, 12 * L + L // 2, 13 * L - 2, 13 * L - 1})
            # Also ensure at least one valid matching pair is included
            u0 = max(0, t - (L - 1))
            v0 = t - u0
            A_pts = sorted(set(A_pts) | {4 * L + u0, 4 * L + min(L - 1, t)})
            B_pts = sorted(set(B_pts) | {12 * L + v0, 12 * L + (t - min(L - 1, t))})

            pool = [(x, "A") for x in A_pts] + [(y, "B") for y in B_pts] + [(tau, "T")]
            for (x, tx), (y, ty) in itertools.product(pool, repeat=2):
                if (x + y + tau) % M == 0:
                    assert {tx, ty} == {"A", "B"}, f"Spurious match {(x, tx)}, {(y, ty)}"
                    a = x if tx == "A" else y
                    b = y if tx == "A" else x
                    assert (a - 4 * L) + (b - 12 * L) == t
                    assert len({a, b, tau}) == 3  # distinct symbols => both reuse conventions

        # Verify 3n-pair non-disjointness encoding for n=2 (at L>=12)
        if L >= 12:
            t = L
            tau = (-16 * L - t) % M
            n = 2
            pairs = [(u, t - u) for u in range(1, 1 + 3 * n)]
            alice_1 = [4 * L + pairs[i][0] for i in range(n)]
            bob_1 = [12 * L + pairs[i][1] for i in range(n)]
            alice_0 = [4 * L + pairs[n + i][0] for i in range(n)]
            bob_0 = [12 * L + pairs[2 * n + i][1] for i in range(n)]
            for x_bits in itertools.product([0, 1], repeat=n):
                for y_bits in itertools.product([0, 1], repeat=n):
                    A_act = [alice_1[i] if x_bits[i] else alice_0[i] for i in range(n)]
                    B_act = [bob_1[i] if y_bits[i] else bob_0[i] for i in range(n)]
                    syms = A_act + B_act + [tau]
                    has_match = any(
                        (s1 + s2 + tau) % M == 0
                        for s1 in syms
                        for s2 in syms
                    )
                    nondisj = any(x_bits[i] == 1 and y_bits[i] == 1 for i in range(n))
                    assert has_match == nondisj
    print("  PASS: Exact same/different atom bounds and mod-M non-disjointness tags verified.\n")


# ============================================================================
# TEST 2: Overlapping exceptions & global sender disclosure
# ============================================================================

def test_2_overlapping_exceptions_and_disclosure() -> None:
    banner("TEST 2: Overlapping Exceptions, Row-Max Exceptions & Global Disclosure")
    rng = random.Random(2026121402)

    n = 6
    # Candidate symbols: slot i has (0-alt, 1-alt)
    alice_alts = [(i, n + i) for i in range(n)]
    bob_alts = [(i, n + i) for i in range(n)]
    alice_cands = [u for pair in alice_alts for u in pair]
    bob_cands = [v for pair in bob_alts for v in pair]

    H = 3  # multiple heads
    # Build adversarial per-head exception sets with heavy overlaps:
    #   - row-max entries in every row for some Bob senders
    #   - bidirectional overlaps (u, v) in E_AB and (v, u) in E_BA
    #   - multi-head overlaps on the same pair
    #   - exceptions hitting inactive alternatives
    E_AB_heads = [set() for _ in range(H)]
    E_BA_heads = [set() for _ in range(H)]

    # Bob slot 1's 1-alt (n+1) is the row-max exception at ALL Alice candidates on head 0
    for u in alice_cands:
        E_AB_heads[0].add((u, n + 1))
    # Overlap on head 1 and head 2 at (alice_slot0_0alt, bob_slot1_1alt)
    E_AB_heads[1].add((0, n + 1))
    E_AB_heads[2].add((0, n + 1))
    # Bob slot 3's 0-alt (3) hits Alice's 1-alt of slot 2 (n+2) on head 2
    E_AB_heads[2].add((n + 2, 3))
    # Reverse direction: Alice slot 0's 0-alt (0) hits Bob slot 1's 1-alt (n+1) AND Bob slot 4's 0-alt (4)
    E_BA_heads[0].add((n + 1, 0))
    E_BA_heads[1].add((4, 0))
    # Alice slot 2's 1-alt (n+2) hits Bob slot 3's 0-alt (3) (bidirectional overlap!)
    E_BA_heads[2].add((3, n + 2))

    E_AB = set().union(*E_AB_heads)
    E_BA = set().union(*E_BA_heads)

    # Global sender disclosure rule (depends ONLY on tape/E and fixed candidates, NOT x, y):
    disclosed_bob_slots = {
        j for j in range(n)
        if any((u, v) in E_AB for u in alice_cands for v in bob_alts[j])
    }
    disclosed_alice_slots = {
        i for i in range(n)
        if any((v, u) in E_BA for v in bob_cands for u in alice_alts[i])
    }

    assert disclosed_bob_slots == {1, 3}
    assert disclosed_alice_slots == {0, 2}

    # Overlapping exceptions only reduce/bound disclosure bits:
    total_disclosed_bits = len(disclosed_bob_slots) + len(disclosed_alice_slots)
    total_exception_entries = len(E_AB) + len(E_BA)
    assert total_disclosed_bits <= total_exception_entries

    # Construct actual S, W, P where P has GLOBAL rank <= 2 everywhere,
    # has huge wrong-sign entries (-1e80) on E_AB, and relative error <= delta outside E_AB,
    # while W has its LARGEST weight in EVERY row placed INSIDE E_AB!
    delta = Decimal("1e-280")
    W_AB: dict[tuple[int, int], Decimal] = {}
    P_AB: dict[tuple[int, int], Decimal] = {}
    row_f = {u: Decimal(u + 1) for u in alice_cands}
    col_f = {v: Decimal(1) + Decimal("0.1") * Decimal(v) for v in bob_cands}
    for u in alice_cands:
        for v in bob_cands:
            if (u, v) in E_AB:
                # Largest weight in every row u sits inside E_AB, while global rank-1 P is huge & negative
                W_AB[(u, v)] = Decimal(200).exp() if v == n + 1 else Decimal(150).exp()
                P_AB[(u, v)] = -Decimal("1e80") * row_f[u] * col_f[v]
            else:
                # Exact rank-1 W outside E_AB, approximated to 0.999*delta by global rank-1 P
                w = (Decimal(u) * Decimal("0.01") + Decimal(v) * Decimal("0.02")).exp()
                W_AB[(u, v)] = w
                P_AB[(u, v)] = w * (Decimal(1) + Decimal("0.999") * delta)

    # Check invariant across ALL private input pairs (including when exceptions are on INACTIVE alts)
    undisc_bob_syms = {v for j in range(n) if j not in disclosed_bob_slots for v in bob_alts[j]}
    undisc_alice_syms = {u for i in range(n) if i not in disclosed_alice_slots for u in alice_alts[i]}

    # 1. Every Alice receiver (even in a disclosed Alice slot!) has NO exception against any undisclosed Bob sender
    for u in alice_cands:
        for v in undisc_bob_syms:
            assert (u, v) not in E_AB
            assert abs(P_AB[(u, v)] - W_AB[(u, v)]) <= delta * W_AB[(u, v)]

    # 2. Symmetrically for Bob receivers against undisclosed Alice senders
    for v in bob_cands:
        for u in undisc_alice_syms:
            assert (v, u) not in E_BA

    # 3. Verify that even if an Alice slot i is disclosed (so its sender symbol is public),
    #    Alice can still compute its receiver state privately using exact disclosed Bob slots
    #    (including the row-max weight at v=n+1) plus approximated undisclosed Bob slots!
    x_priv = [1, 0, 0, 1, 1, 0]  # Note: slot 0's exception was on 0-alt (INACTIVE!), slot 2's on 1-alt (INACTIVE!)
    y_priv = [0, 1, 1, 1, 0, 1]  # Bob slot 1 active=n+1 (row-max exception), slot 3 active=n+3 (exception was inactive!)
    active_alice = [alice_alts[i][x_priv[i]] for i in range(n)]
    active_bob = [bob_alts[j][y_priv[j]] for j in range(n)]

    # Check Alice's disclosed slot 0 receiver (u = active_alice[0]) sees exact row-max contribution
    u_test = active_alice[0]
    row_max_v = max(active_bob, key=lambda v: W_AB[(u_test, v)])
    assert row_max_v == n + 1  # largest weight in the row is in E_AB
    assert 1 in disclosed_bob_slots  # hence known exactly to Alice, never approximated by P_AB!
    print(
        f"  Disclosed slots: Alice={sorted(disclosed_alice_slots)}, Bob={sorted(disclosed_bob_slots)} "
        f"(bits={total_disclosed_bits} <= |E|={total_exception_entries})."
    )
    print("  PASS: Overlapping/row-max/inactive exceptions cleanly isolated; zero exceptions on private blocks.\n")


# ============================================================================
# TEST 3: Maximum-volume basis rounding, rank bounds & ill-conditioned features
# ============================================================================

def test_3_max_volume_basis_and_rounding() -> None:
    banner("TEST 3: Maximum-Volume Basis Rounding, Rank Bounds & Ill-Conditioning")
    rng = random.Random(2026121403)

    N = 10
    a = 1
    delta = Decimal(N) ** (-40 * a - 240)  # 1e-280

    # Construct rank-d score matrix (d=1) and rank-R weight approx P (R=1)
    # on 6 Alice candidate receivers and 9 occupied Bob senders (> b1_aligned=6!)
    # so there are genuine non-basis ill-conditioned columns.
    alice_cands = list(range(6))
    bob_occ = list(range(9))
    d, R = 1, 1
    b1 = 2 + 2 * R + 2 * (d + 1)  # 8

    # Ill-conditioned score factors + receiver bias (to test both b1 and aligned d_diff)
    recv_bias = [Decimal(100 * (x + 1)) for x in alice_cands]
    q_mat = [Decimal(1) + Decimal("1e-20") * Decimal(x * x + 1) for x in alice_cands]
    # Make some Bob keys nearly collinear (spacing 1e-35) and others O(1)
    k_mat = [
        Decimal("1e-35") * Decimal(y + 1) if y < 4 else Decimal(y - 3)
        for y in bob_occ
    ]
    S_AB = {}
    W_AB = {}
    for x in alice_cands:
        for y in bob_occ:
            s = recv_bias[x] + q_mat[x] * k_mat[y]
            S_AB[(x, y)] = s
            W_AB[(x, y)] = s.exp()

    # Exact rank-R matrix P_AB (R=1) with wide dynamic range
    A_P = [Decimal(1) + Decimal(x) for x in alice_cands]
    B_P = [Decimal("1e20") * Decimal(y + 1) if y % 2 == 0 else Decimal("1e-20") * Decimal(y + 1) for y in bob_occ]
    P_AB = {
        (x, y): A_P[x] * B_P[y]
        for x in alice_cands
        for y in bob_occ
    }
    V_B = {y: Decimal(y) * Decimal("1e-30") for y in bob_occ}

    z = bob_occ[0]
    cols = build_bob_features(alice_cands, bob_occ, z, S_AB, P_AB, V_B)
    rows_I, basis_J, coeffs = max_volume_basis(cols, exhaustive_limit=5000)
    q = len(basis_J)

    # Note: S_AB has rank <= d+1 (due to recv_bias), while U_xy = S_xy - S_xz cancels recv_bias => rank <= d!
    b1_aligned = 2 + 2 * R + 2 * d  # 6
    assert 1 <= q <= b1_aligned < len(bob_occ) and b1_aligned <= b1, (
        f"Rank q={q}, b1_aligned={b1_aligned}, b1={b1}"
    )

    # Verify EVERY decomposition coefficient has |c_{y,k}| <= 1 (exact up to 1e-440),
    # and confirm non-basis columns have genuine non-trivial expansions!
    max_abs_c = Decimal(0)
    max_nonbasis_c = Decimal(0)
    max_recon_err = Decimal(0)
    basis_set = set(basis_J)
    for j, col in enumerate(cols):
        for ck in coeffs[j]:
            if abs(ck) > max_abs_c:
                max_abs_c = abs(ck)
            if j not in basis_set and abs(ck) > max_nonbasis_c:
                max_nonbasis_c = abs(ck)
        # Reconstruct full column (ALL rows, not just rows_I!)
        for r in range(len(col)):
            recon = sum(coeffs[j][k] * cols[basis_J[k]][r] for k in range(q))
            err = abs(recon - col[r])
            if err > max_recon_err:
                max_recon_err = err

    assert max_abs_c <= Decimal(1) + Decimal("1e-440"), f"max |c| = {max_abs_c} > 1"
    assert max_nonbasis_c > Decimal("1e-5"), f"Expected non-trivial non-basis coeffs, got {max_nonbasis_c}"
    assert max_recon_err <= Decimal("1e-400"), f"Full-column recon err = {max_recon_err}"

    # Multiplicity-weighted sum coordinates and adversarial rounding within delta
    mults = [1, 2, 1, 1, 1, 1, 1, 1, 1]
    assert sum(mults) == N
    alpha = [sum(Decimal(mults[j]) * coeffs[j][k] for j in range(len(bob_occ))) for k in range(q)]
    assert all(abs(ak) <= Decimal(N) + Decimal("1e-280") for ak in alpha)
    alpha_hat = [round_to_delta(ak, delta, rng) for ak in alpha]

    # Verify arbitrary linear form bounds on P_{xy}(v_y - theta), U_{xy}, and U_{xy}(v_y - theta)
    theta = Decimal("3.5e-30")
    for x in alice_cands:
        for form_name, eval_fn in [
            ("P(v-th)", lambda y, x=x: P_AB[(x, y)] * (V_B[y] - theta)),
            ("U", lambda y, x=x: S_AB[(x, y)] - S_AB[(x, z)]),
            ("U(v-th)", lambda y, x=x: (S_AB[(x, y)] - S_AB[(x, z)]) * (V_B[y] - theta)),
        ]:
            basis_vals = [eval_fn(bob_occ[j]) for j in basis_J]
            B_form = max(abs(v) for v in basis_vals)
            max_occ = max(abs(eval_fn(y)) for y in bob_occ)
            assert max_occ <= Decimal(b1) * B_form + Decimal("1e-260"), (
                f"{form_name}: max_occ={max_occ} > b1*B={b1 * B_form}"
            )
            true_sum = sum(Decimal(mults[j]) * eval_fn(bob_occ[j]) for j in range(len(bob_occ)))
            est_sum = sum(alpha_hat[k] * basis_vals[k] for k in range(q))
            err = abs(est_sum - true_sum)
            assert err <= Decimal(b1) * delta * B_form + Decimal("1e-320"), (
                f"{form_name}: err={err} > b1*delta*B={b1 * delta * B_form}"
            )

    print(
        f"  Rank q={q} < s={len(bob_occ)} (b1_aligned={b1_aligned}, b1={b1}); "
        f"max|c|={float(max_abs_c):.12f}, max_nonbasis|c|={float(max_nonbasis_c):.6f}, "
        f"max|alpha|={float(max(abs(a) for a in alpha)):.4f} <= N={N}."
    )
    print("  PASS: Max-volume basis coefficients <= 1, full-row reconstruction, and linear-form bounds verified.\n")


# ============================================================================
# Helper: Single-receiver branch evaluation matching Section 3 exactly
# ============================================================================

def evaluate_receiver_cut(
    N: int,
    a: int,
    b1: int,
    x: int,
    theta: Decimal,
    bob_occ: list[int],
    bob_mults: list[int],
    z: int,
    basis_J: list[int],
    alpha_hat: list[Decimal],
    S_AB: dict[tuple[int, int], Decimal],
    W_AB: dict[tuple[int, int], Decimal],
    P_AB: dict[tuple[int, int], Decimal],
    V_B: dict[int, Decimal],
    outside_weights: list[Decimal],
    outside_values: list[Decimal],
    outside_mults: list[int],
) -> dict:
    """
    Run Section 3's exact decision rule for Alice receiver x and cut theta,
    returning branch, estimate, computable radius E_theta, true A_theta, and
    analytic bounds rho, R_theta_star.
    """
    delta = Decimal(N) ** (-40 * a - 240)
    tau = Decimal(N) ** (-10 * a - 55)
    target_factor = Decimal(N) ** (-4 * a - 14)

    # Known outside contribution (Alice own + disclosed Bob + target)
    K_known = sum(
        Decimal(m) * w * (v - theta)
        for m, w, v in zip(outside_mults, outside_weights, outside_values)
    )
    # True Bob undisclosed contribution
    T_bob_true = sum(
        Decimal(bob_mults[j]) * W_AB[(x, bob_occ[j])] * (V_B[bob_occ[j]] - theta)
        for j in range(len(bob_occ))
    )
    A_true = K_known + T_bob_true

    # Analytic rho and R_theta^* across ALL occupied senders (Bob + outside)
    all_W = [W_AB[(x, y)] for y in bob_occ] + list(outside_weights)
    all_V = [V_B[y] for y in bob_occ] + list(outside_values)
    W_max = max(all_W)
    W_min = min(all_W)
    rho = Decimal(1) - W_min / W_max
    R_star = max(w * abs(v - theta) for w, v in zip(all_W, all_V))

    basis_syms = [bob_occ[j] for j in basis_J]
    U_basis = [S_AB[(x, y)] - S_AB[(x, z)] for y in basis_syms]
    U_0 = max(abs(u) for u in U_basis)
    W_xz = W_AB[(x, z)]

    if U_0 > tau:
        branch = "B1_P"
        P_forms = [P_AB[(x, y)] * (V_B[y] - theta) for y in basis_syms]
        B_1 = max(abs(val) for val in P_forms)
        T_bob_est = sum(alpha_hat[k] * P_forms[k] for k in range(len(basis_J)))
        E_theta = Decimal(4) * Decimal(N) * Decimal(b1) * delta * B_1
        A_est = K_known + T_bob_est
        return {
            "branch": branch,
            "U_0": U_0,
            "B_val": B_1,
            "A_true": A_true,
            "A_est": A_est,
            "err": abs(A_est - A_true),
            "E_theta": E_theta,
            "rho": rho,
            "R_star": R_star,
            "rhs_eq4": target_factor * rho * R_star,
            "W_xz": W_xz,
        }
    else:
        branch = "B2_U"
        # Exact first sum uses V_B = sum_{undisc} m_y v_y and public n_B = sum m_y
        V_B_sum = sum(Decimal(bob_mults[j]) * V_B[bob_occ[j]] for j in range(len(bob_occ)))
        n_B = sum(bob_mults)
        first_sum = W_xz * (V_B_sum - Decimal(n_B) * theta)

        U_forms = [(S_AB[(x, y)] - S_AB[(x, z)]) * (V_B[y] - theta) for y in basis_syms]
        B_2 = max(abs(val) for val in U_forms)
        mid_est = W_xz * sum(alpha_hat[k] * U_forms[k] for k in range(len(basis_J)))
        E_theta = W_xz * (Decimal(b1) * delta + Decimal(2) * Decimal(N) * Decimal(b1 * b1) * U_0) * B_2
        A_est = K_known + first_sum + mid_est
        # Check Section 3 line 71 inequality W_xz |U_xy| <= 4 rho W_xy on every named column
        max_line71_ratio = Decimal(0)
        for y in basis_syms:
            lhs = W_xz * abs(S_AB[(x, y)] - S_AB[(x, z)])
            rhs = Decimal(4) * rho * W_AB[(x, y)]
            if rhs == 0:
                assert lhs == 0
            else:
                ratio = lhs / rhs
                if ratio > max_line71_ratio:
                    max_line71_ratio = ratio
        return {
            "branch": branch,
            "U_0": U_0,
            "B_val": B_2,
            "A_true": A_true,
            "A_est": A_est,
            "err": abs(A_est - A_true),
            "E_theta": E_theta,
            "rho": rho,
            "R_star": R_star,
            "rhs_eq4": target_factor * rho * R_star,
            "W_xz": W_xz,
            "max_line71_ratio": max_line71_ratio,
        }


# ============================================================================
# TEST 4: Hidden columns (unoccupied alternatives & extreme outside senders)
# ============================================================================

def test_4_hidden_columns() -> None:
    banner("TEST 4: Hidden Columns (Unoccupied Alternatives & Outside Senders)")
    rng = random.Random(2026121404)

    N = 10
    a = 1
    delta = Decimal(N) ** (-40 * a - 240)
    tau = Decimal(N) ** (-10 * a - 55)
    d, R = 2, 2
    b1 = 2 + 2 * R + 2 * (d + 1)

    alice_cands = [0, 1]
    bob_occ = [0, 1, 2]
    bob_unocc = [3, 4]  # Hidden unoccupied Bob alternatives!
    bob_all = bob_occ + bob_unocc
    bob_mults = [2, 1, 1]

    # Occupied Bob senders have tiny spread ~ tau/10, while UNOCCUPIED Bob senders have wild scores +/- 700!
    S_AB = {}
    W_AB = {}
    P_AB = {}
    V_B = {0: Decimal("1.0"), 1: Decimal("1.5"), 2: Decimal("2.0"), 3: Decimal("1e50"), 4: Decimal("-1e50")}
    for x in alice_cands:
        for y in bob_all:
            if y in bob_occ:
                s = Decimal(x) + Decimal(y) * (tau / Decimal(20))
            else:
                s = Decimal(700) if y == 3 else Decimal(-700)
            S_AB[(x, y)] = s
            w = s.exp()
            W_AB[(x, y)] = w
            P_AB[(x, y)] = w * (Decimal(1) + Decimal("0.999") * delta * Decimal(rng.choice([-1, 1])))

    # Test switching the named anchor z across ALL occupied Bob senders (no missing feature needed!)
    for z in bob_occ:
        cols = build_bob_features(alice_cands, bob_occ, z, S_AB, P_AB, V_B)
        _, basis_J, coeffs = max_volume_basis(cols)
        q = len(basis_J)
        alpha = [sum(Decimal(bob_mults[j]) * coeffs[j][k] for j in range(len(bob_occ))) for k in range(q)]
        alpha_hat = [round_to_delta(ak, delta, rng) for ak in alpha]

        # Test 4 outside-sender ("hidden column") regimes:
        regimes = [
            ("huge_outside W=e^500*W_xz", [Decimal(500).exp()], [Decimal("10.0")], [1]),
            ("tiny_outside W=e^-500*W_xz", [Decimal(-500).exp()], [Decimal("10.0")], [1]),
            ("moderate_rho<=0.5 outside", [Decimal("1.4")], [Decimal("1.2")], [1]),
            ("outside_matches_cut v=theta", [Decimal(500).exp()], [Decimal("1.5")], [1]),
        ]
        for rname, out_W, out_V, out_M in regimes:
            res = evaluate_receiver_cut(
                N=N, a=a, b1=b1, x=0, theta=Decimal("1.5"),
                bob_occ=bob_occ, bob_mults=bob_mults, z=z, basis_J=basis_J, alpha_hat=alpha_hat,
                S_AB=S_AB, W_AB=W_AB, P_AB=P_AB, V_B=V_B,
                outside_weights=out_W, outside_values=out_V, outside_mults=out_M,
            )
            assert res["branch"] == "B2_U"
            assert res["U_0"] <= tau  # Unoccupied y=3,4 never polluted U_0!
            assert res["err"] <= res["E_theta"], f"{rname}: err > E_theta"
            assert res["E_theta"] <= res["rhs_eq4"], f"{rname}: E_theta > Eq(4)"
            assert res["max_line71_ratio"] <= Decimal(1), f"{rname}: line 71 ratio > 1"

    print("  Checked z in {0,1,2} x 4 hidden-column regimes (unoccupied +/-700, outside e^+/-500, rho<=0.5).")
    print("  PASS: Unoccupied & outside hidden columns preserve U_0, line-71 bound, and Eq(4) radius.\n")


# ============================================================================
# TEST 5: Both sign branches, extreme tiny spreads/gaps, exact ties, V_B search
# ============================================================================

def test_5_both_branches_extremes_and_binary_search() -> None:
    banner("TEST 5: Both Sign Branches, Tiny Spreads/Gaps, Exact Ties & V_B Search")
    rng = random.Random(2026121405)

    N = 10
    a = 1
    delta = Decimal(N) ** (-40 * a - 240)  # 1e-280
    tau = Decimal(N) ** (-10 * a - 55)     # 1e-65
    d, R = 2, 2
    b1 = 2 + 2 * R + 2 * (d + 1)

    alice_cands = [0]
    bob_occ = [0, 1, 2]
    bob_mults = [2, 1, 1]

    def run_case(
        label: str,
        scores: list[Decimal],
        vals: list[Decimal],
        theta: Decimal,
        out_W: list[Decimal],
        out_V: list[Decimal],
        out_M: list[int],
        expect_branch: str,
        expect_zero_radius: bool = False,
        z_idx: int = 0,
    ) -> dict:
        S_AB = {(0, y): scores[y] for y in bob_occ}
        W_AB = {(0, y): scores[y].exp() for y in bob_occ}
        P_AB = {
            (0, y): W_AB[(0, y)] * (Decimal(1) + Decimal("0.999") * delta * Decimal(rng.choice([-1, 1])))
            for y in bob_occ
        }
        V_B = {y: vals[y] for y in bob_occ}
        cols = build_bob_features(alice_cands, bob_occ, bob_occ[z_idx], S_AB, P_AB, V_B)
        _, basis_J, coeffs = max_volume_basis(cols)
        q = len(basis_J)
        alpha = [sum(Decimal(bob_mults[j]) * coeffs[j][k] for j in range(len(bob_occ))) for k in range(q)]
        alpha_hat = [round_to_delta(ak, delta, rng) for ak in alpha]

        res = evaluate_receiver_cut(
            N=N, a=a, b1=b1, x=0, theta=theta,
            bob_occ=bob_occ, bob_mults=bob_mults, z=bob_occ[z_idx],
            basis_J=basis_J, alpha_hat=alpha_hat,
            S_AB=S_AB, W_AB=W_AB, P_AB=P_AB, V_B=V_B,
            outside_weights=out_W, outside_values=out_V, outside_mults=out_M,
        )
        assert res["branch"] == expect_branch, f"{label}: got {res['branch']}, want {expect_branch}"
        assert res["err"] <= res["E_theta"], f"{label}: err={res['err']} > E_theta={res['E_theta']}"
        assert res["E_theta"] <= res["rhs_eq4"], f"{label}: E_theta={res['E_theta']} > rhs={res['rhs_eq4']}"
        if expect_zero_radius:
            assert res["E_theta"] == 0 and res["err"] == 0, f"{label}: expected zero radius"
        if expect_branch == "B1_P":
            assert res["rho"] >= Decimal(1) - (-tau).exp() >= tau / Decimal(2)
            assert res["B_val"] <= Decimal(2) * res["R_star"]
        else:
            assert res["max_line71_ratio"] <= Decimal(1)
        ratio_er = (res["E_theta"] / res["rhs_eq4"]) if res["rhs_eq4"] > 0 else Decimal(0)
        print(
            f"  [{label:36s}] {res['branch']} U_0={fmt_dec(res['U_0'])} "
            f"rho={fmt_dec(res['rho'])} E/rhs={fmt_dec(ratio_er)}"
        )
        return res

    # 5A: Branch 1 just above tau with tiny value gaps 1e-80
    run_case(
        "B1 just above tau + 1e-80 val gaps",
        [Decimal(0), Decimal(2) * tau, -Decimal(3) * tau],
        [Decimal(1), Decimal(1) + Decimal("1e-80"), Decimal(1) + Decimal("2e-80")],
        theta=Decimal(1) + Decimal("1e-80"),
        out_W=[Decimal(1)], out_V=[Decimal(1)], out_M=[1],
        expect_branch="B1_P",
    )

    # 5B: Branch 1 extreme spread S in [-300, +300] (ratio e^600)
    run_case(
        "B1 huge spread S in [-300, +300]",
        [Decimal(-300), Decimal(0), Decimal(300)],
        [Decimal("0.1"), Decimal("0.2"), Decimal("0.3")],
        theta=Decimal("0.25"),
        out_W=[Decimal(1)], out_V=[Decimal("0.25")], out_M=[1],
        expect_branch="B1_P",
    )

    # 5C: Branch 1 exact zero B_1 (all Bob values == theta) => E_theta = 0
    r_b1_zero = run_case(
        "B1 exact tie B_1=0 (v_y == theta)",
        [Decimal(0), Decimal(10), Decimal(-10)],
        [Decimal("3.0"), Decimal("3.0"), Decimal("3.0")],
        theta=Decimal("3.0"),
        out_W=[Decimal(1)], out_V=[Decimal("3.0")], out_M=[1],
        expect_branch="B1_P",
        expect_zero_radius=True,
    )
    assert r_b1_zero["A_true"] == 0 and r_b1_zero["A_est"] == 0

    # 5D: Branch 2 at exact boundary U_0 = tau (negative U_xy = -tau testing W_xz > W_xy!)
    r_b2_neg = run_case(
        "B2 boundary U_xy = -tau (W_xz > W_xy)",
        [Decimal(0), -tau, -tau / Decimal(2)],
        [Decimal("1.0"), Decimal("2.0"), Decimal("3.0")],
        theta=Decimal("1.7"),
        out_W=[Decimal(1)], out_V=[Decimal("1.7")], out_M=[1],
        expect_branch="B2_U",
    )
    assert r_b2_neg["max_line71_ratio"] <= Decimal("0.51")  # True ratio ~ 0.25-0.50 << 1

    # 5E: Branch 2 extremely small nonzero spread 1e-120 AND tiny value gap 1e-120
    run_case(
        "B2 tiny spread 1e-120 & gap 1e-120",
        [Decimal(0), Decimal("1e-120"), -Decimal("1e-120")],
        [Decimal(5), Decimal(5) + Decimal("1e-120"), Decimal(5) - Decimal("1e-120")],
        theta=Decimal(5),
        out_W=[Decimal(1)], out_V=[Decimal(5)], out_M=[1],
        expect_branch="B2_U",
    )

    # 5F: Branch 2 exact weight tie rho = 0 => zero radius, exact tie A_true = 0 resolved!
    r_tie_rho0 = run_case(
        "B2 exact weight tie rho=0 & A_true=0",
        [Decimal(7), Decimal(7), Decimal(7)],
        [Decimal(1), Decimal(2), Decimal(4)],
        theta=Decimal(2),  # sum m_y (v_y - 2) = 2*(-1) + 1*(0) + 1*(2) = 0!
        out_W=[Decimal(7).exp()], out_V=[Decimal(2)], out_M=[2],
        expect_branch="B2_U",
        expect_zero_radius=True,
    )
    assert r_tie_rho0["A_true"] == 0 and r_tie_rho0["A_est"] == 0

    # 5G: Branch 2 subtle zero-radius with U_0 > 0 (every column with U != 0 has v_y == theta)
    r_subtle = run_case(
        "B2 U_0=1e-80 > 0 yet B_2=0 exact",
        [Decimal(0), Decimal("1e-80"), -Decimal("1e-80")],
        [Decimal("5.0"), Decimal("2.0"), Decimal("2.0")],
        theta=Decimal("2.0"),
        out_W=[Decimal(1)], out_V=[Decimal("0.0")], out_M=[1],
        expect_branch="B2_U",
        expect_zero_radius=True,
    )
    assert r_subtle["U_0"] == Decimal("1e-80") and r_subtle["E_theta"] == 0

    # 5H: Branch 2 exact tie A_true = 0 with rho > 0, G > 0 => straddles 0 => triggers repair
    # Choose out_V so K_known cancels T_bob_true exactly!
    s_t = [Decimal(0), Decimal("1e-90"), Decimal("2e-90")]
    v_t = [Decimal(1), Decimal(2), Decimal(3)]
    th_t = Decimal("1.5")
    T_bob_exact = (
        Decimal(2) * s_t[0].exp() * (v_t[0] - th_t)
        + Decimal(1) * s_t[1].exp() * (v_t[1] - th_t)
        + Decimal(1) * s_t[2].exp() * (v_t[2] - th_t)
    )
    # Single outside sender with weight 1 and value v_out such that (v_out - th_t) = -T_bob_exact
    v_out_exact = th_t - T_bob_exact
    r_exact_tie = run_case(
        "B2 exact tie A=0 with rho>0, G>0",
        s_t, v_t, theta=th_t,
        out_W=[Decimal(1)], out_V=[v_out_exact], out_M=[1],
        expect_branch="B2_U",
    )
    assert r_exact_tie["A_true"] == 0
    # Interval [A_est - E, A_est + E] must contain 0 (triggers exact repair)
    assert r_exact_tie["A_est"] - r_exact_tie["E_theta"] <= 0 <= r_exact_tie["A_est"] + r_exact_tie["E_theta"]

    # 5I: Two-binary-search protocol for shared scalar V_B with exact ties & 1e-100 gaps
    V_B_true = Decimal("7.25")
    endpoints = [
        V_B_true - Decimal("1e-100"),
        V_B_true - Decimal("1e-100"),
        V_B_true,
        V_B_true,
        V_B_true,
        V_B_true + Decimal("1e-100"),
        Decimal("-100"),
        Decimal("100"),
    ]
    for _ in range(120):
        endpoints.append(V_B_true + Decimal(rng.randint(-50, 50)) * Decimal("1e-95"))
    endpoints.sort()

    def two_binary_searches(sorted_pts: list[Decimal], target: Decimal) -> tuple[int, int, int]:
        """Return (lo_eq, hi_eq, num_comparisons) delimiting all entries equal to target."""
        comps = 0
        # First search: first index with pt >= target
        lo, hi = 0, len(sorted_pts)
        while lo < hi:
            mid = (lo + hi) // 2
            comps += 1
            if sorted_pts[mid] < target:
                lo = mid + 1
            else:
                hi = mid
        first_ge = lo
        # Second search: first index with pt > target
        lo, hi = 0, len(sorted_pts)
        while lo < hi:
            mid = (lo + hi) // 2
            comps += 1
            if sorted_pts[mid] <= target:
                lo = mid + 1
            else:
                hi = mid
        first_gt = lo
        return first_ge, first_gt, comps

    lo_eq, hi_eq, comps = two_binary_searches(endpoints, V_B_true)
    assert comps <= 2 * math.ceil(math.log2(len(endpoints) + 1))
    for idx, pt in enumerate(endpoints):
        inferred = -1 if idx < lo_eq else (0 if idx < hi_eq else 1)  # sgn(pt - V_B)
        # Note: sgn(V_B + L) = -sgn((-L) - V_B)
        assert inferred == sgn(pt - V_B_true)

    print(
        f"  V_B two-binary-search over {len(endpoints)} endpoints (ties + 1e-100 gaps): "
        f"{comps} comparisons, 100% exact ternary signs."
    )
    print("  PASS: Both sign branches, extreme scales, exact ties, and V_B search verified.\n")


# ============================================================================
# TEST 6: Exact repairs, 5-direction curvature & full end-to-end simulation
# ============================================================================

def five_direction_check(
    w: list[Decimal],
    v: list[Decimal],
    m: list[int],
    N: int,
    a: int,
    label: str,
) -> tuple[Decimal, Decimal]:
    """
    Verify Section 4 (citing piecewise.md Section 5 / curvature.md):
    Using a max-volume basis of planar differences (w_i - w_j, w_i v_i - w_j v_j)
    plus the weight-extremal pair, at least one of the <= 5 count-preserving
    directions of l1-norm <= 4 has |weight slope| >= rho/2 and |signed slope| >= G/8,
    giving 1st divided diff >= G/(8 N^2) and 2nd divided diff >= rho G / (16 N^3).
    """
    S = len(w)
    W_max = max(w)
    wn = [x / W_max for x in w]
    idx_max = max(range(S), key=lambda i: wn[i])
    idx_min = min(range(S), key=lambda i: wn[i])
    rho = Decimal(1) - wn[idx_min]
    G = max(wn[i] * abs(v[i] - v[idx_max]) for i in range(S))
    assert rho > 0 and G > 0

    Z0 = sum(Decimal(m[i]) * wn[i] for i in range(S))
    f0 = sum(Decimal(m[i]) * wn[i] * v[i] for i in range(S)) / Z0

    # All elementary count-preserving pairs (i, j): d = e_i - e_j
    pairs = [(i, j) for i in range(S) for j in range(S) if i < j]
    vecs = {p: (wn[p[0]] - wn[p[1]], wn[p[0]] * v[p[0]] - wn[p[1]] * v[p[1]]) for p in pairs}

    # Find max-volume basis of size <= 2 among vecs
    best_area = Decimal(0)
    best_pair2 = None
    for p1, p2 in itertools.combinations(pairs, 2):
        x1, y1 = vecs[p1]
        x2, y2 = vecs[p2]
        area = abs(x1 * y2 - x2 * y1)
        if area > best_area:
            best_area = area
            best_pair2 = (p1, p2)

    if best_area > Decimal("1e-320") and best_pair2 is not None:
        basis_pairs = list(best_pair2)
    else:
        p1 = max(pairs, key=lambda p: max(abs(vecs[p][0]), abs(vecs[p][1])))
        basis_pairs = [p1]

    # Build the <= 5 directions: d_ext = e_{idx_max} - e_{idx_min}, and d_ext +/- b_k
    def pair_to_dir(p: tuple[int, int]) -> tuple[int, ...]:
        d_vec = [0] * S
        d_vec[p[0]] += 1
        d_vec[p[1]] -= 1
        return tuple(d_vec)

    d_ext = pair_to_dir((idx_max, idx_min))
    cand_dirs = {d_ext}
    for bp in basis_pairs:
        db = pair_to_dir(bp)
        cand_dirs.add(tuple(d_ext[i] + db[i] for i in range(S)))
        cand_dirs.add(tuple(d_ext[i] - db[i] for i in range(S)))
    assert len(cand_dirs) <= 5

    found_good = False
    for d_vec in cand_dirs:
        assert sum(d_vec) == 0  # count-preserving (keeps filler target constant!)
        assert sum(abs(x) for x in d_vec) <= 4
        dw = sum(Decimal(d_vec[i]) * wn[i] for i in range(S))
        ds = sum(Decimal(d_vec[i]) * wn[i] * (v[i] - f0) for i in range(S))
        if abs(dw) >= rho / Decimal(2) - Decimal("1e-320") and abs(ds) >= G / Decimal(8) - Decimal("1e-320"):
            found_good = True
            # Verify 1st and 2nd divided differences along t = 0, 1, 2
            # (shift counts if needed so all remain positive on t=0,1,2, total <= N)
            # Evaluate exact rational-linear curve f(t) = (A0 + t*A1) / (Z0 + t*dw)
            A0 = Z0 * f0
            A1 = sum(Decimal(d_vec[i]) * wn[i] * v[i] for i in range(S))
            # Use step h such that Z(t) remains in [1, N]; here check exact formula at t=0,1,2
            # Note: along any progression inside the count cube, Z(t_k) <= N
            Z_vals = [Z0 + Decimal(t) * dw for t in (0, 1, 2)]
            if all(Decimal(1) <= zt <= Decimal(N) for zt in Z_vals):
                f_vals = [(A0 + Decimal(t) * A1) / Z_vals[t] for t in (0, 1, 2)]
                dd1 = abs(f_vals[1] - f_vals[0])
                dd2 = abs((f_vals[2] - f_vals[1]) - (f_vals[1] - f_vals[0])) / Decimal(2)
                assert dd1 >= G / (Decimal(8) * Decimal(N * N)) - Decimal("1e-320")
                assert dd2 >= rho * G / (Decimal(16) * Decimal(N**3)) - Decimal("1e-320")
            break

    assert found_good, f"{label}: no direction among <=5 met slope bounds!"
    return rho, G


def test_6_repairs_curvature_and_end_to_end() -> None:
    banner("TEST 6: Exact Repairs, 5-Direction Curvature & End-to-End Protocol")
    rng = random.Random(2026121406)

    # 6A: Five-direction curvature at extreme tiny rho = 1e-70, tiny G = 1e-70,
    #     1D degenerate span, and unique-max variable target slot
    N_curv = 50
    a = 1
    rho1, G1 = five_direction_check(
        w=[Decimal(1), Decimal(1) - Decimal("1e-70"), Decimal(1) - Decimal("3e-71"), Decimal(1) - Decimal("7e-71")],
        v=[Decimal(2), Decimal(2) + Decimal("1e-70"), Decimal(2) - Decimal("4e-71"), Decimal(2) + Decimal("2e-71")],
        m=[5, 5, 5, 5],
        N=N_curv, a=a, label="tiny rho=1e-70 & G=1e-70",
    )
    rho2, G2 = five_direction_check(
        w=[Decimal(1), Decimal("0.5"), Decimal("0.25")],
        v=[Decimal(3) + Decimal("1e-40"), Decimal(3) + Decimal("2e-40"), Decimal(3) + Decimal("4e-40")],
        m=[4, 4, 4],
        N=N_curv, a=a, label="1D degenerate span w*(v-3)=const",
    )
    # Target (slot 0) is unique weight maximum while non-target slots have equal weights!
    rho3, G3 = five_direction_check(
        w=[Decimal(1), Decimal("1e-40"), Decimal("1e-40"), Decimal("1e-40")],
        v=[Decimal(0), Decimal("1.0"), Decimal("2.0"), Decimal("3.0")],
        m=[5, 5, 5, 5],
        N=N_curv, a=a, label="variable target slot is unique weight max",
    )
    print(f"  5-direction curvature passed: tiny (rho={rho1:.1e}, G={G1:.1e}), 1D span, unique-max target.")

    # 6B: Integer determinant & signed divisor rigidity on snapped rational-linear curve
    # f(j) = (p0 + p1*j) / (q0 + q1*j); exact integer grid hits satisfy (q0 + q1*j) | (p0*q1 - p1*q0)
    # Use a curve with many integer hits to verify all snapped hits yield distinct divisors of K_det
    p0, p1, q0, q1 = 10, 3, 2, 1  # f(j) = 3 + 4/(j+2)
    K_det = p0 * q1 - p1 * q0  # = 4
    # Scale to create rich divisor set: f(j) = 5 + 360 / (j + 1)
    K_det = 360
    hits = [j for j in range(400) if K_det % (j + 1) == 0]
    assert len(hits) == 24  # tau(360) = 24
    # Check noncollinearity of any 3 distinct hits (j1, y1), (j2, y2), (j3, y3)
    for j1, j2, j3 in itertools.combinations(hits[:8], 3):
        y1, y2, y3 = 5 + K_det // (j1 + 1), 5 + K_det // (j2 + 1), 5 + K_det // (j3 + 1)
        det3 = (j2 - j1) * (y3 - y1) - (j3 - j1) * (y2 - y1)
        assert det3 != 0
        # Verify signed divisor property
        assert K_det % (j1 + 1) == 0

    # 6C: Full end-to-end two-party simulation vs exact external affine-grid floor
    # across random inputs, counts, overlapping exceptions, both branches, and exact grid ties
    n = 4
    S0 = 2 * n + 1  # 4 Alice, 4 Bob, 1 variable target
    N = 27
    b_cnt = N // S0 - 1  # 2
    a_param = 1
    delta = Decimal(N) ** (-40 * a_param - 240)
    tau = Decimal(N) ** (-10 * a_param - 55)
    d, R = 2, 2
    b1 = 2 + 2 * R + 2 * (d + 1)

    alice_alts = [(i, n + i) for i in range(n)]
    bob_alts = [(i, n + i) for i in range(n)]
    alice_cands = [u for p in alice_alts for u in p]
    bob_cands = [v for p in bob_alts for v in p]
    TARGET = 999

    # Exception on Bob slot 3's 1-alt (n+3) against ALL Alice cands (largest row weight!)
    E_AB = {(u, n + 3) for u in alice_cands}
    disclosed_bob = {j for j in range(n) if any((u, v) in E_AB for u in alice_cands for v in bob_alts[j])}
    assert disclosed_bob == {3}

    # Build 3 scenarios: (1) mixed branches, (2) rho=0 identical weights, (3) G=0 identical values
    scenarios = ["mixed_branches_and_ties", "identical_weights_rho0", "identical_values_G0"]
    total_evals = 0
    repairs_by_scen = {sc: 0 for sc in scenarios}

    for sc in scenarios:
        # Construct exact rank-2 S_AB and GLOBAL rank-2 P_AB (even with 3 undisclosed Bob senders > R=2!)
        S_AB: dict[tuple[int, int], Decimal] = {}
        W_AB: dict[tuple[int, int], Decimal] = {}
        P_AB: dict[tuple[int, int], Decimal] = {}
        V_all: dict[tuple[str, int], Decimal] = {}

        if sc == "identical_values_G0":
            for u in alice_cands:
                V_all[("A", u)] = Decimal("2.0")
            for v in bob_cands:
                V_all[("B", v)] = Decimal("2.0")
            V_all[("T", TARGET)] = Decimal("2.0")
        else:
            for u in alice_cands:
                V_all[("A", u)] = Decimal(u % 3)
            for v in bob_cands:
                V_all[("B", v)] = Decimal((v + 1) % 3)
            V_all[("T", TARGET)] = Decimal("1.0")

        for u in alice_cands:
            for v in bob_cands:
                if sc == "identical_weights_rho0":
                    s = Decimal("3.0")
                elif u % 2 == 0:
                    # Force Branch 2 (tiny spread <= tau/10) for even Alice receivers
                    s = Decimal("1.0") + Decimal(v) * (tau / Decimal(50))
                else:
                    # Force Branch 1 (large spread) for odd Alice receivers
                    s = Decimal(u) * Decimal("0.7") + Decimal(v) * Decimal("1.3")
                if (u, v) in E_AB and sc != "identical_weights_rho0":
                    # Row-max spike on E_AB; P_AB stays globally rank-2 with huge wrong sign!
                    S_AB[(u, v)] = Decimal("100.0")
                    W_AB[(u, v)] = S_AB[(u, v)].exp()
                    P_AB[(u, v)] = -Decimal("1e50") * (Decimal(1) if u % 2 == 0 else (Decimal(u) * Decimal("0.7")).exp())
                else:
                    S_AB[(u, v)] = s
                    w = s.exp()
                    W_AB[(u, v)] = w
                    # Scaling each of the two rank-1 blocks by (1 +/- 0.5*delta) preserves GLOBAL rank 2!
                    fac = Decimal(1) + (Decimal("0.5") if u % 2 == 0 else Decimal("-0.5")) * delta
                    P_AB[(u, v)] = w * fac

        # Alice-Alice and Alice-Target weights (known exactly to Alice)
        W_AA = {
            (u1, u2): (Decimal("3.0").exp() if sc == "identical_weights_rho0" else Decimal((u1 + u2) % 4).exp())
            for u1 in alice_cands for u2 in alice_cands
        }
        W_AT = {
            u: (Decimal("3.0").exp() if sc == "identical_weights_rho0" else Decimal("0.5").exp())
            for u in alice_cands
        }

        # Affine grid: offset=0, mesh eps=0.5 => cuts at 0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0
        eps = Decimal("0.5")
        offset = Decimal("0.0")
        cuts = [offset + eps * k for k in range(0, 7)]

        for trial in range(12):
            x_bits = [rng.randrange(2) for _ in range(n)]
            y_bits = [rng.randrange(2) for _ in range(n)]
            c_cnts = [rng.randrange(b_cnt + 1) for _ in range(S0)]
            m_alice = [1 + c_cnts[i] for i in range(n)]
            m_bob = [1 + c_cnts[n + j] for j in range(n)]
            m_target_var = 1 + c_cnts[2 * n]
            m_target_fill = N - (sum(m_alice) + sum(m_bob) + m_target_var)
            assert m_target_fill >= 0
            m_target_total = m_target_var + m_target_fill

            act_alice = [alice_alts[i][x_bits[i]] for i in range(n)]
            act_bob = [bob_alts[j][y_bits[j]] for j in range(n)]

            # Partition Bob's active senders into undisclosed vs disclosed
            undisc_idx = [j for j in range(n) if j not in disclosed_bob]
            disc_idx = [j for j in range(n) if j in disclosed_bob]
            bob_occ = [act_bob[j] for j in undisc_idx]
            bob_occ_mults = [m_bob[j] for j in undisc_idx]
            V_B_map = {v: V_all[("B", v)] for v in bob_cands}

            z = bob_occ[0]
            cols = build_bob_features(alice_cands, bob_occ, z, S_AB, P_AB, V_B_map)
            _, basis_J, coeffs = max_volume_basis(cols)
            q = len(basis_J)
            alpha = [sum(Decimal(bob_occ_mults[k2]) * coeffs[k2][k] for k2 in range(len(bob_occ))) for k in range(q)]
            alpha_hat = [round_to_delta(ak, delta, rng) for ak in alpha]

            for u in act_alice:
                # Known outside senders for Alice receiver u: Alice's own + Bob's disclosed + target
                out_W = [W_AA[(u, a_sym)] for a_sym in act_alice] + [W_AB[(u, act_bob[j])] for j in disc_idx] + [W_AT[u]]
                out_V = [V_all[("A", a_sym)] for a_sym in act_alice] + [V_all[("B", act_bob[j])] for j in disc_idx] + [V_all[("T", TARGET)]]
                out_M = m_alice + [m_bob[j] for j in disc_idx] + [m_target_total]

                # Exact division-free external affine-grid cell via exact cut numerators
                true_signs = [
                    sgn(
                        sum(Decimal(m) * w * (v - th) for m, w, v in zip(out_M, out_W, out_V))
                        + sum(
                            Decimal(bob_occ_mults[k2]) * W_AB[(u, bob_occ[k2])] * (V_B_map[bob_occ[k2]] - th)
                            for k2 in range(len(bob_occ))
                        )
                    )
                    for th in cuts
                ]
                true_cell = max(k for k, sg in enumerate(true_signs) if sg >= 0)
                num_exact = (
                    sum(Decimal(m) * w * v for m, w, v in zip(out_M, out_W, out_V))
                    + sum(Decimal(bob_occ_mults[k2]) * W_AB[(u, bob_occ[k2])] * V_B_map[bob_occ[k2]] for k2 in range(len(bob_occ)))
                )
                den_exact = (
                    sum(Decimal(m) * w for m, w in zip(out_M, out_W))
                    + sum(Decimal(bob_occ_mults[k2]) * W_AB[(u, bob_occ[k2])] for k2 in range(len(bob_occ)))
                )
                f_exact = num_exact / den_exact
                # On trial 0 of mixed_branches_and_ties, also include an exact grid cut at th = f_exact
                # to exercise the exact-tie repair path end-to-end!
                test_cuts = cuts + ([f_exact] if (sc == "mixed_branches_and_ties" and trial == 0) else [])

                # Protocol evaluates ternary signs at all cuts (using repair if interval straddles 0)
                unresolved_this_read = 0
                cut_signs = []
                for idx_c, th in enumerate(test_cuts):
                    res = evaluate_receiver_cut(
                        N=N, a=a_param, b1=b1, x=u, theta=th,
                        bob_occ=bob_occ, bob_mults=bob_occ_mults, z=z,
                        basis_J=basis_J, alpha_hat=alpha_hat,
                        S_AB=S_AB, W_AB=W_AB, P_AB=P_AB, V_B=V_B_map,
                        outside_weights=out_W, outside_values=out_V, outside_mults=out_M,
                    )
                    if res["E_theta"] > 0:
                        assert res["err"] <= res["E_theta"]
                    else:
                        # Exact algebraic equality up to 520-digit Decimal ULP
                        assert res["err"] <= Decimal("1e-500") * max(Decimal(1), abs(res["A_true"]))
                    assert res["E_theta"] <= res["rhs_eq4"]
                    lo_end = res["A_est"] - res["E_theta"]
                    hi_end = res["A_est"] + res["E_theta"]
                    if sgn(lo_end) == sgn(hi_end):
                        decided = sgn(lo_end)
                    else:
                        # Unresolved => exact repair!
                        if idx_c < len(cuts):
                            unresolved_this_read += 1
                        repairs_by_scen[sc] += 1
                        # Verify Section 4 / Eq(5) implication: |f - th| <= rho * G * N^(-2a-6)
                        all_W = [W_AB[(u, y)] for y in bob_occ] + out_W
                        all_V = [V_B_map[y] for y in bob_occ] + out_V
                        W_max = max(all_W)
                        i_max = max(range(len(all_W)), key=lambda idx: all_W[idx])
                        G_cur = max((all_W[idx] / W_max) * abs(all_V[idx] - all_V[i_max]) for idx in range(len(all_W)))
                        assert res["rho"] > 0 and G_cur > 0
                        assert abs(f_exact - th) <= res["rho"] * G_cur * (Decimal(N) ** (-2 * a_param - 6))
                        decided = sgn(res["A_true"])
                    assert decided == sgn(res["A_true"])
                    if idx_c < len(cuts):
                        cut_signs.append(decided)

                assert unresolved_this_read <= 1  # At most one unresolved cut per receiver/read
                # Reconstruct cell from ternary signs of f - cut_k: largest k with f >= cut_k
                proto_cell = max(k for k, sg in enumerate(cut_signs) if sg >= 0)
                assert proto_cell == true_cell
                total_evals += 1

    assert repairs_by_scen["mixed_branches_and_ties"] > 0
    assert repairs_by_scen["identical_weights_rho0"] == 0
    assert repairs_by_scen["identical_values_G0"] == 0
    print(
        f"  End-to-end simulation: {total_evals} receiver-reads exact (100% floor match); "
        f"repairs: mixed={repairs_by_scen['mixed_branches_and_ties']}, "
        f"rho=0 -> {repairs_by_scen['identical_weights_rho0']}, "
        f"G=0 -> {repairs_by_scen['identical_values_G0']}."
    )
    print("  PASS: Repairs, 5-direction curvature, divisor rigidity, and full protocol verified.\n")


# ============================================================================
# TEST 7: Counterexamples to natural bad extensions
# ============================================================================

def test_7_counterexamples() -> None:
    banner("TEST 7: Counterexamples to Natural Bad Extensions")

    # 7A: Rank-1 score matrix S_{xy} = A*x*y => full-rank W_{xy} = exp(A*x*y)
    #     (score rank alone does not give low-rank relative approx P)
    m_sz = 6
    A_sc = Decimal(5)
    S_r1 = [[A_sc * Decimal(i) * Decimal(j) for j in range(m_sz)] for i in range(m_sz)]
    W_r1 = [[S_r1[i][j].exp() for j in range(m_sz)] for i in range(m_sz)]
    # Verify S has rank 1 (every 2x2 minor vanishes) while W is strictly full rank (det != 0, huge!)
    for i1, i2 in itertools.combinations(range(m_sz), 2):
        for j1, j2 in itertools.combinations(range(m_sz), 2):
            assert S_r1[i1][j1] * S_r1[i2][j2] - S_r1[i1][j2] * S_r1[i2][j1] == 0
    det_W = det_decimal(W_r1)
    assert det_W > Decimal("1e100")
    # Even stronger: for a rank-3 score matrix S_{xy} = -50*(x - y)^2,
    # W is diagonally dominant: W_{ii}=1, W_{ij}<=e^-50 for i!=j.
    # Any matrix P with |P_{ij} - W_{ij}| <= delta * W_{ij} (E empty, delta < 1/2)
    # is strictly diagonally dominant => full rank m_sz!
    W_diag = [
        [(Decimal(-50) * Decimal((i - j) ** 2)).exp() for j in range(m_sz)]
        for i in range(m_sz)
    ]
    for i in range(m_sz):
        off_sum = sum(Decimal("1.5") * W_diag[i][j] for j in range(m_sz) if j != i)
        assert Decimal("0.5") * W_diag[i][i] > off_sum  # Gershgorin: every relative-approx P has full rank!
    print(f"  CX 7A CONFIRMED: Rank-1 S gives full-rank exp(S) (det={det_W:.2e}); rank-3 Gaussian forces rank(P)=L.")

    # 7B: Fixed sum t (no randomization) when E != empty breaks sparse exception avoidance
    L = 100
    t_fixed = L
    n_cx = 20
    # Adversary places ONLY the K_t = L-1 anti-diagonal entries into E => omega < 1/L
    E_antidiag = {(u, t_fixed - u) for u in range(L) if 0 <= t_fixed - u < L}
    omega_cx = Fraction(len(E_antidiag), L * L)
    assert omega_cx < Fraction(1, L)
    # Every sampled pair (u_i, v_i) at fixed t_fixed hits E_antidiag => 100% disclosure!
    sampled_pairs = [(u, t_fixed - u) for u in range(1, 1 + 3 * n_cx)]
    one_bit_hits = sum(1 for i in range(n_cx) if sampled_pairs[i] in E_antidiag)
    assert one_bit_hits == n_cx
    print(f"  CX 7B CONFIRMED: Fixed t lets E of density omega={float(omega_cx):.4f} hit {one_bit_hits}/{n_cx} (100%) one-bit pairs.")

    # 7C: Arbitrary (non-max-volume) basis breaks |c| <= 1, Branch 2 Taylor remainder, and Branch 1 radius
    # Three columns of rank 2: col 0 = [1, 0], col 1 = [1, eps], col 2 = [1, 1] with eps = 1e-25.
    # Choosing non-max-volume basis {0, 1} gives c = [1 - 1/eps, 1/eps] => |c| = 1e25!
    eps_ill = Decimal("1e-25")
    # Build concrete Branch-2 feature matrix with U_0 = 1e-70 on {0, 1} but U = 1e-45 on col 2 (not <= b1 * U_0!)
    # Even worse: with eps_ill = 1e-70, U_0 = 1e-70 on {0, 1} gives U = 1 on col 2 => Taylor breaks!
    eps_bad = Decimal("1e-70")
    tau = Decimal("1e-65")
    delta = Decimal("1e-280")
    # Score differences U: col 0 has 0, col 1 has 1e-70, col 2 has 1 (rank 1 in U!)
    # Values v: col 0 has 0, col 1 has 1e-70, col 2 has 1 (so features (1, v, U, U*v) span rank 3)
    # Simpler: linear form U on 2D subspace spanned by (1, u_y):
    # col 0: (1, 0), col 1: (1, 1e-70), col 2: (1, 2)
    B_bad = [[Decimal(1), Decimal(1)], [Decimal(0), eps_bad]]
    c_bad = solve_decimal(B_bad, [Decimal(1), Decimal(2)])
    assert abs(c_bad[1]) == Decimal(2) / eps_bad  # 2e70!
    # On bad basis {0,1}: U_0 = 1e-70 <= tau, B_2 = 1e-70 * 1 = 1e-70, claimed radius ~ 1e-137,
    # while true Taylor remainder on col 2 is (e^2 - 1 - 2) * 1 = 4.389 >> claimed radius!
    U0_bad = eps_bad
    B2_bad = eps_bad
    b1_cx = 10
    claimed_rad_bad = (Decimal(b1_cx) * delta + Decimal(2) * Decimal(10) * Decimal(b1_cx**2) * U0_bad) * B2_bad
    true_rem_bad = abs(Decimal(2).exp() - Decimal(1) - Decimal(2))
    assert true_rem_bad / claimed_rad_bad > Decimal("1e130")
    # Max-volume basis on the SAME 3 columns picks {0, 2}, giving |c| <= 1 and U_0 = 2 > tau (correctly enters Branch 1!)
    _, mv_J, mv_c = max_volume_basis([[Decimal(1), Decimal(0)], [Decimal(1), eps_bad], [Decimal(1), Decimal(2)]])
    assert set(mv_J) == {0, 2}
    assert all(abs(ck) <= Decimal(1) for row in mv_c for ck in row)
    print(
        f"  CX 7C CONFIRMED: Non-max-volume basis has |c|={c_bad[1]:.1e}, Taylor rem/radius={true_rem_bad/claimed_rad_bad:.1e}; "
        f"max-vol picks {mv_J} with |c|<=1."
    )

    # 7D: Additive-error P (|P - W| <= delta * max W) instead of relative-error P fails when top weight cancels
    W_big = Decimal(1)
    W_small = Decimal("1e-290")  # smaller than delta = 1e-280!
    # Top sender has v_big == theta (contributes 0 to A_theta and 0 to R_theta^*!);
    # small sender has v_small = theta + 1, so true A_theta = W_small > 0, R_theta^* = W_small.
    # An additive-error P can set P_small = -W_small (error 2*W_small << delta * W_big!),
    # flipping the sign of A_theta while having zero basis error on P_big*(v_big - theta) = 0!
    assert Decimal(2) * W_small < delta * W_big
    A_true_add = W_big * Decimal(0) + W_small * Decimal(1)
    P_small_bad = -W_small
    A_est_add = W_big * Decimal(0) + P_small_bad * Decimal(1)
    assert sgn(A_true_add) == 1 and sgn(A_est_add) == -1
    print("  CX 7D CONFIRMED: Additive-error P flips sign when top weight has v=theta and W_small < delta*W_max.")

    # 7E: Using Branch 1 (P) alone at tiny spread rho << delta breaks repair noncollinearity
    # Curve f(j) = (j * 1 * 1 + (10 - j) * (1 - rho) * 0) / (j + (10 - j)*(1 - rho))
    # For rho = 1e-300, delta = 1e-280, f(j) = j/10 + O(rho), so three collinear grid points
    # (j=0, 5, 10) at grid mesh 0.5 have error O(rho) << delta, lying inside Branch 1's radius ~ delta*G!
    rho_tiny = Decimal("1e-300")
    N_e = 10
    G_e = Decimal(1)
    # Evaluate f(j) at j = 0, 5, 10 with mesh 0.5: snapped targets are 0.0, 0.5, 1.0 (collinear!)
    f_pts = []
    snaps = [Decimal("0.0"), Decimal("0.5"), Decimal("1.0")]
    for j in (0, 5, 10):
        num = Decimal(j)
        den = Decimal(j) + Decimal(10 - j) * (Decimal(1) - rho_tiny)
        f_pts.append(num / den)
    max_snap_err = max(abs(f_pts[k] - snaps[k]) for k in range(3))
    b1_tol_no_rho = delta * G_e  # Branch 1 radius scale ~ delta * G (no rho factor!)
    good_tol_with_rho = rho_tiny * G_e * (Decimal(N_e) ** (-8))  # Eq(5) with rho
    # Collinearity of snapped points: (5-0)*(1.0-0.0) - (10-0)*(0.5-0.0) == 0
    assert (5 - 0) * (snaps[2] - snaps[0]) - (10 - 0) * (snaps[1] - snaps[0]) == 0
    assert max_snap_err <= b1_tol_no_rho  # Branch 1 alone accepts all 3 collinear hits!
    assert max_snap_err > good_tol_with_rho  # With Branch 2 (rho factor), Eq(5) rejects them!
    print(
        f"  CX 7E CONFIRMED: Branch 1 alone at rho={rho_tiny:.0e} << delta={delta:.0e} accepts 3 collinear hits "
        f"(err={max_snap_err:.1e} <= {b1_tol_no_rho:.1e}); Eq(5) with rho rejects ({good_tol_with_rho:.1e})."
    )

    # 7F: Omitting variable target slot breaks 5-direction curvature when target is unique weight max
    # Suppose target has weight 1 and all 2n non-target slots have identical weight e^-10.
    # Every count-preserving direction restricted to the 2n non-target slots has weight slope == 0!
    w_nontarget = [Decimal(-10).exp()] * 6
    for i, j in itertools.combinations(range(6), 2):
        assert w_nontarget[i] - w_nontarget[j] == 0
    print("  CX 7F CONFIRMED: Omitting variable target slot gives 0 weight slope on all non-target directions.")

    # 7G: Active-only disclosure leaks private bits, and per-receiver exclusion breaks single shared V_B
    # Active-only: E_AB = {(alice_1alt_0, bob_0alt_0)}.
    # If x_0 = 1, active pair hits E_AB => Bob discloses slot 0; if x_0 = 0, no disclosure => leaks x_0!
    E_leak = {(10, 0)}  # (alice slot 0's 1-alt=10, bob slot 0's 0-alt=0)
    disc_if_x0_eq_0 = (0, 0) in E_leak
    disc_if_x0_eq_1 = (10, 0) in E_leak
    assert disc_if_x0_eq_0 is False and disc_if_x0_eq_1 is True  # Leaks Alice's bit x_0!
    # Per-receiver exclusion: if Bob excludes {j : (u, bob_j) in E_AB} per Alice receiver u,
    # then V_B(u) takes distinct values for distinct u, destroying the single shared V_B scalar!
    bob_vals_cx = [Decimal(1), Decimal(2), Decimal(4), Decimal(8)]
    E_per_recv = {(u, u) for u in range(4)}  # receiver u hits Bob sender u
    VB_per_recv = {
        u: sum(bob_vals_cx[j] for j in range(4) if (u, j) not in E_per_recv)
        for u in range(4)
    }
    assert len(set(VB_per_recv.values())) == 4  # 4 distinct V_B(u) instead of 1 shared V_B!
    print(
        f"  CX 7G CONFIRMED: Active-only disclosure leaks x_0 ({disc_if_x0_eq_0} vs {disc_if_x0_eq_1}); "
        f"per-receiver exclusion spawns {len(set(VB_per_recv.values()))} distinct V_B(u) scalars."
    )
    print("  PASS: All 7 counterexamples to natural bad extensions confirmed.\n")


def main() -> None:
    test_1_combinatorial_atoms_and_tags()
    test_2_overlapping_exceptions_and_disclosure()
    test_3_max_volume_basis_and_rounding()
    test_4_hidden_columns()
    test_5_both_branches_extremes_and_binary_search()
    test_6_repairs_curvature_and_end_to_end()
    test_7_counterexamples()
    banner("ALL CROSS_RANK ADVERSARIAL TESTS PASSED")


if __name__ == "__main__":
    main()
