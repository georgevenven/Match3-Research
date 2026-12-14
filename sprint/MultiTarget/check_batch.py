#!/usr/bin/env python3
"""Independent brute-force verification of sprint/MultiTarget/BatchTags.lean.

Standard-library-only enumeration testing:
1. Auxiliary arithmetic bounds and match_code bijection (low, high, want, modulus, proper).
2. Exhaustive enumeration over ALL pairs of n x n Boolean matrices for n = 1, 2
   with selected padding counts d, at M = N^4 and at minimal modulus M = 48*n^3 + 1.
3. Near-boundary structured cases for n >= 3 (n = 3, 4, 5, 6, 7) at M = N^4 and
   M = 48*n^3 + 1 (base-n carry near-misses, corner extremes, all-zero/all-one,
   dense zero products, triangular/permutation asymmetric matrices, etc.).
4. Deterministic random examples for n = 3, 4, 5, 6 across densities and paddings.
5. Exact verification at every designated query target(d, z) that:
   - Modulus N^4 > 48*n^3 and all tokens lie strictly in (0, M).
   - No reused indices (u != t, v != t, u != v) occur in any matching triple.
   - No spurious matches occur (every matching pair is an exact X/Y witness pair
     summing to M, never 2*M, never using padding/target/inactive/same-side rows).
   - Both Match3 index conventions agree identically: strict=False (reused indices
     allowed) and strict=True (three distinct indices).
   - Both matrix query-index conventions hold:
       * Lean BatchTags / matrixCoefficients convention: target(d, (j, i))
         computes (X * Y)[i][j] (Boolean) with ordered pair count 2 * (X_Z * Y_Z)[i][j].
       * Direct (i, j) target coordinate: target(d, (i, j)) computes ((X * Y)^T)[i][j]
         = (Y^T * X^T)[i][j] with count 2 * ((X_Z * Y_Z)^T)[i][j]; equivalently,
         feeding (Y^T, X^T) puts (X * Y)[i][j] at target(d, (i, j)).
   - Total ordered pair counts per designated output equal twice the ordinary
     integer matrix product counts.
6. Below-threshold negative boundary checks confirming the brute-force oracle detects
   spurious / reused-index matches when M violates the modulus bound, plus caveat checks.
"""

from __future__ import annotations

import itertools
import random
import sys
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

Matrix = List[List[int]]
RowTag = Tuple[str, object]


# ---------------------------------------------------------------------------
# Independent re-implementation of BatchTags.lean definitions
# ---------------------------------------------------------------------------

def pack(n: int, a: int, b: int, c: int) -> int:
    return n * (n * a + b) + c


def low(n: int, x1: int, x2: int) -> int:
    return 2 * (n ** 3) + pack(n, x1, 0, x2)


def high(n: int, y1: int, y2: int) -> int:
    return 6 * (n ** 3) + pack(n, 0, y2, n - 1 - y1)


def want(n: int, z1: int, z2: int) -> int:
    return 8 * (n ** 3) + pack(n, z2, z1, n - 1)


def good(x: Tuple[int, int], y: Tuple[int, int], z: Tuple[int, int]) -> bool:
    return x[1] == y[0] and y[1] == z[0] and z[1] == x[0]


def build_rows_and_tokens(
    n: int, d: int, M: int, X: Matrix, Y: Matrix
) -> Tuple[List[RowTag], List[int], Dict[Tuple[int, int], int], Dict[Tuple[int, int], int], Dict[Tuple[int, int], int]]:
    """Construct Rows n d = Edge n ⊕ (Edge n ⊕ (Edge n ⊕ Fin d)) and tokens."""
    rows: List[RowTag] = []
    weights: List[int] = []
    x_idx: Dict[Tuple[int, int], int] = {}
    y_idx: Dict[Tuple[int, int], int] = {}
    t_idx: Dict[Tuple[int, int], int] = {}
    dummy = 20 * (n ** 3)

    for i in range(n):
        for j in range(n):
            x_idx[(i, j)] = len(rows)
            rows.append(("X", (i, j)))
            weights.append(low(n, i, j) if X[i][j] else dummy)

    for i in range(n):
        for j in range(n):
            y_idx[(i, j)] = len(rows)
            rows.append(("Y", (i, j)))
            weights.append(high(n, i, j) if Y[i][j] else dummy)

    for z1 in range(n):
        for z2 in range(n):
            t_idx[(z1, z2)] = len(rows)
            rows.append(("T", (z1, z2)))
            weights.append(M - want(n, z1, z2))

    for p in range(d):
        rows.append(("P", p))
        weights.append(dummy)

    assert len(rows) == 3 * n * n + d
    return rows, weights, x_idx, y_idx, t_idx


def int_matmul(X: Matrix, Y: Matrix) -> Matrix:
    n = len(X)
    return [
        [sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def transpose(A: Matrix) -> Matrix:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def is_symmetric(A: Matrix) -> bool:
    n = len(A)
    return all(A[i][j] == A[j][i] for i in range(n) for j in range(n))


# ---------------------------------------------------------------------------
# Brute-force oracle for a single instance (n, d, X, Y, M)
# ---------------------------------------------------------------------------

def verify_instance(
    n: int,
    d: int,
    X: Matrix,
    Y: Matrix,
    M: int,
    label: str = "",
) -> Dict[str, int]:
    """Run direct brute-force enumeration over all designated queries and all ordered pairs."""
    N = 3 * n * n + d
    rows, w, x_idx, y_idx, t_idx = build_rows_and_tokens(n, d, M, X, Y)

    # Check BatchTags.proper: 0 < w[u] < M for all u
    for u, val in enumerate(w):
        if not (0 < val < M):
            raise AssertionError(
                f"[{label}] proper failed at n={n}, d={d}, M={M}, row={rows[u]}: w={val}"
            )

    P = int_matmul(X, Y)
    PT = int_matmul(transpose(Y), transpose(X))  # equals P^T

    total_triples_checked = 0
    total_matches = 0
    designated_true = 0
    designated_false = 0
    max_pair_count = 0

    # Brute-force oracle: for every designated target z = (z1, z2),
    # scan every ordered pair (u, v) in [0..N) x [0..N).
    for z1 in range(n):
        for z2 in range(n):
            t = t_idx[(z1, z2)]
            wt = w[t]

            nonstrict_pairs: List[Tuple[int, int]] = []
            strict_pairs: List[Tuple[int, int]] = []

            for u in range(N):
                wtu = wt + w[u]
                for v in range(N):
                    total_triples_checked += 1
                    if (wtu + w[v]) % M == 0:
                        nonstrict_pairs.append((u, v))
                        if u != t and v != t and u != v:
                            strict_pairs.append((u, v))

            # 1. No reused indices; strict=False and strict=True produce the exact same pairs
            if len(nonstrict_pairs) != len(strict_pairs):
                reused = [p for p in nonstrict_pairs if p not in set(strict_pairs)]
                raise AssertionError(
                    f"[{label}] Reused index at z=({z1},{z2}), n={n}, d={d}, M={M}: "
                    f"t={t}, reused={reused}"
                )

            # 2. Exact expected witness set under Lean convention:
            #    product X Y (z1, z2) = exists k, X (z2, k) and Y (k, z1) = (X * Y)[z2][z1]
            expected_pairs = set()
            for k in range(n):
                if X[z2][k] and Y[k][z1]:
                    ux = x_idx[(z2, k)]
                    vy = y_idx[(k, z1)]
                    expected_pairs.add((ux, vy))
                    expected_pairs.add((vy, ux))

            found_set = set(nonstrict_pairs)
            if len(found_set) != len(nonstrict_pairs):
                raise AssertionError(f"[{label}] Duplicate pair encountered unexpectedly")

            if found_set != expected_pairs:
                spurious = found_set - expected_pairs
                missing = expected_pairs - found_set
                raise AssertionError(
                    f"[{label}] Witness mismatch at z=({z1},{z2}), n={n}, d={d}, M={M}: "
                    f"spurious={[(rows[u], rows[v]) for u, v in spurious]}, "
                    f"missing={[(rows[u], rows[v]) for u, v in missing]}"
                )

            # 3. Verify every matching triple sums to exactly M (not 2*M or 0)
            for u, v in nonstrict_pairs:
                s = wt + w[u] + w[v]
                if s != M:
                    raise AssertionError(
                        f"[{label}] Unexpected wrap multiple at z=({z1},{z2}): "
                        f"sum={s}, M={M}, pair=({rows[u]}, {rows[v]})"
                    )

            # 4. Verify ordered pair counts equal 2 * ordinary integer matrix product
            #    Convention A (BatchTags / matrixCoefficients): target(j, i) <-> (X * Y)[i][j]
            i_coord, j_coord = z2, z1
            expected_int_count = P[i_coord][j_coord]
            if len(nonstrict_pairs) != 2 * expected_int_count:
                raise AssertionError(
                    f"[{label}] Count mismatch at target({z1},{z2}) for (X*Y)[{i_coord}][{j_coord}]: "
                    f"got {len(nonstrict_pairs)}, expected {2 * expected_int_count}"
                )

            #    Convention B (direct (i, j) target coordinate): target(i, j) <-> (X*Y)^T[i][j] = (Y^T * X^T)[i][j]
            if len(nonstrict_pairs) != 2 * PT[z1][z2]:
                raise AssertionError(
                    f"[{label}] Transposed convention mismatch at target({z1},{z2}): "
                    f"got {len(nonstrict_pairs)}, expected {2 * PT[z1][z2]}"
                )

            # 5. Verify Accept(M, strict=False) == Accept(M, strict=True) == Boolean product
            accept_nonstrict = len(nonstrict_pairs) > 0
            accept_strict = len(strict_pairs) > 0
            expected_bool = expected_int_count > 0
            if accept_nonstrict != expected_bool or accept_strict != expected_bool:
                raise AssertionError(
                    f"[{label}] Accept mismatch at z=({z1},{z2}): "
                    f"nonstrict={accept_nonstrict}, strict={accept_strict}, expected={expected_bool}"
                )

            total_matches += len(nonstrict_pairs)
            if expected_bool:
                designated_true += 1
            else:
                designated_false += 1
            if len(nonstrict_pairs) > max_pair_count:
                max_pair_count = len(nonstrict_pairs)

    return {
        "triples_checked": total_triples_checked,
        "matches": total_matches,
        "designated_true": designated_true,
        "designated_false": designated_false,
        "max_pair_count": max_pair_count,
        "asymmetric_product": int(not is_symmetric(P)),
    }


def brute_force_find_violations(
    n: int, d: int, X: Matrix, Y: Matrix, M: int
) -> Dict[str, object]:
    """Diagnostic brute-force check that reports spurious / reused matches instead of raising."""
    N = 3 * n * n + d
    rows, w, x_idx, y_idx, t_idx = build_rows_and_tokens(n, d, M, X, Y)
    proper_ok = all(0 < val < M for val in w)
    spurious_nonstrict = []
    spurious_strict = []
    reused_matches = []

    for z1 in range(n):
        for z2 in range(n):
            t = t_idx[(z1, z2)]
            wt = w[t]
            expected = set()
            for k in range(n):
                if X[z2][k] and Y[k][z1]:
                    ux = x_idx[(z2, k)]
                    vy = y_idx[(k, z1)]
                    expected.add((ux, vy))
                    expected.add((vy, ux))
            for u in range(N):
                for v in range(N):
                    if (wt + w[u] + w[v]) % M == 0:
                        is_strict = (u != t and v != t and u != v)
                        if not is_strict:
                            reused_matches.append(((z1, z2), rows[u], rows[v], wt + w[u] + w[v]))
                        if (u, v) not in expected:
                            rec = ((z1, z2), rows[u], rows[v], wt + w[u] + w[v])
                            spurious_nonstrict.append(rec)
                            if is_strict:
                                spurious_strict.append(rec)

    return {
        "proper_ok": proper_ok,
        "n_spurious_nonstrict": len(spurious_nonstrict),
        "n_spurious_strict": len(spurious_strict),
        "n_reused": len(reused_matches),
        "sample_spurious": spurious_nonstrict[:3],
        "sample_reused": reused_matches[:3],
    }


# ---------------------------------------------------------------------------
# Matrix generators
# ---------------------------------------------------------------------------

def all_bool_matrices(n: int) -> List[Matrix]:
    mats: List[Matrix] = []
    for bits in itertools.product((0, 1), repeat=n * n):
        mat = [list(bits[i * n : (i + 1) * n]) for i in range(n)]
        mats.append(mat)
    return mats


def zeros(n: int) -> Matrix:
    return [[0] * n for _ in range(n)]


def ones(n: int) -> Matrix:
    return [[1] * n for _ in range(n)]


def eye(n: int) -> Matrix:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def anti_eye(n: int) -> Matrix:
    return [[1 if i + j == n - 1 else 0 for j in range(n)] for i in range(n)]


def shift_matrix(n: int, shift: int = 1) -> Matrix:
    return [[1 if (i + shift) % n == j else 0 for j in range(n)] for i in range(n)]


def upper_tri(n: int) -> Matrix:
    return [[1 if i <= j else 0 for j in range(n)] for i in range(n)]


def lower_tri(n: int) -> Matrix:
    return [[1 if i >= j else 0 for j in range(n)] for i in range(n)]


def single_entry(n: int, r: int, c: int) -> Matrix:
    M = zeros(n)
    M[r][c] = 1
    return M


def corners_matrix(n: int) -> Matrix:
    M = zeros(n)
    for r in (0, n - 1):
        for c in (0, n - 1):
            M[r][c] = 1
    return M


def near_boundary_pairs(n: int) -> List[Tuple[str, Matrix, Matrix]]:
    """Structured near-boundary pairs targeting digit carries, extremes, density, and asymmetry."""
    J = ones(n)
    Z = zeros(n)
    I = eye(n)
    AI = anti_eye(n)
    U = upper_tri(n)
    L = lower_tri(n)
    S1 = shift_matrix(n, 1)
    C = corners_matrix(n)

    # Carry-boundary near-miss 1: X has col (n-1) active, Y has row 0 active.
    # X @ Y = 0, while low(i, n-1) + high(0, j) has units sum 2n-2 (carries into n place,
    # missing want(j+1, i) or want(0, i+1) by exactly 1!).
    X_last_col = [[1 if j == n - 1 else 0 for j in range(n)] for _ in range(n)]
    Y_first_row = [[1 if i == 0 else 0 for _ in range(n)] for i in range(n)]

    # Carry-boundary near-miss 2: X has col 0 active, Y has row (n-1) active (units sum 0).
    X_first_col = [[1 if j == 0 else 0 for j in range(n)] for _ in range(n)]
    Y_last_row = [[1 if i == n - 1 else 0 for _ in range(n)] for i in range(n)]

    # Maximally dense zero product: X active on even columns, Y active on odd rows.
    X_even_cols = [[1 if j % 2 == 0 else 0 for j in range(n)] for _ in range(n)]
    Y_odd_rows = [[1 if i % 2 == 1 else 0 for _ in range(n)] for i in range(n)]

    # Complement dense zero product: X active everywhere except last col, Y active only on last row.
    X_no_last_col = [[0 if j == n - 1 else 1 for j in range(n)] for _ in range(n)]

    # Off-by-1 shift mismatch: X = I, Y = S1 (non-zero shifted), and X = J - E_{0,0}, Y = J - E_{n-1,n-1}
    J_minus_00 = [[0 if (i == 0 and j == 0) else 1 for j in range(n)] for i in range(n)]
    J_minus_nn = [[0 if (i == n - 1 and j == n - 1) else 1 for j in range(n)] for i in range(n)]

    # Asymmetric product with varied integer multiplicities 0..n
    X_asym = [[1 if (i + 2 * j) % n < (n + 1) // 2 else 0 for j in range(n)] for i in range(n)]
    Y_asym = [[1 if (3 * i + j) % n < max(1, n // 2) else 0 for j in range(n)] for i in range(n)]

    return [
        ("all_zeros", Z, Z),
        ("all_ones", J, J),
        ("ones_times_zeros", J, Z),
        ("zeros_times_ones", Z, J),
        ("identity_pair", I, I),
        ("anti_diag_pair", AI, AI),
        ("shift_times_upper_asym", S1, U),
        ("upper_times_lower_sym", U, L),
        ("upper_times_upper_asym", U, U),
        ("corners_pair", C, C),
        ("carry_nearmiss_lastcol_firstrow", X_last_col, Y_first_row),
        ("carry_nearmiss_firstcol_lastrow", X_first_col, Y_last_row),
        ("dense_zero_even_odd", X_even_cols, Y_odd_rows),
        ("dense_zero_complement", X_no_last_col, Y_last_row),
        ("single_extreme_00", single_entry(n, 0, 0), single_entry(n, 0, 0)),
        ("single_extreme_nn", single_entry(n, n - 1, n - 1), single_entry(n, n - 1, n - 1)),
        ("single_cross_0n_n0", single_entry(n, 0, n - 1), single_entry(n, n - 1, 0)),
        ("almost_full_minus_corners", J_minus_00, J_minus_nn),
        ("asymmetric_multiplicity", X_asym, Y_asym),
    ]


def random_matrix(rng: random.Random, n: int, density: float) -> Matrix:
    return [[1 if rng.random() < density else 0 for _ in range(n)] for _ in range(n)]


# ---------------------------------------------------------------------------
# Test suites
# ---------------------------------------------------------------------------

def run_all_tests() -> str:
    t0 = time.perf_counter()
    lines: List[str] = []

    def log(msg: str = "") -> None:
        lines.append(msg)
        print(msg)

    log("=" * 78)
    log("INDEPENDENT BRUTE-FORCE VERIFICATION OF sprint/MultiTarget/BatchTags.lean")
    log("=" * 78)
    log(f"Python: {sys.version.split()[0]} (standard library only)")
    log()

    grand_instances = 0
    grand_triples = 0
    grand_asymmetric = 0

    # -----------------------------------------------------------------------
    # 1. Core arithmetic bounds, match_code, and modulus lemma
    # -----------------------------------------------------------------------
    log("[1] Core encoding bounds, match_code equivalence, and modulus N^4 > 48*n^3")
    match_code_triples = 0
    for n in range(1, 7):
        # low, high, want bounds and injectivity
        lows = {}
        highs = {}
        wants = {}
        for a in range(n):
            for b in range(n):
                lv = low(n, a, b)
                hv = high(n, a, b)
                wv = want(n, a, b)
                assert 2 * n**3 <= lv < 3 * n**3
                assert 6 * n**3 <= hv < 7 * n**3
                assert 8 * n**3 <= wv < 9 * n**3
                assert lv not in lows and hv not in highs and wv not in wants
                lows[lv] = (a, b)
                highs[hv] = (a, b)
                wants[wv] = (a, b)

        # Exhaustive match_code over all n^6 triples (x, y, z)
        edges = [(a, b) for a in range(n) for b in range(n)]
        good_count = 0
        for x in edges:
            lx = low(n, x[0], x[1])
            for y in edges:
                hy = high(n, y[0], y[1])
                s = lx + hy
                for z in edges:
                    match_code_triples += 1
                    eq = (s == want(n, z[0], z[1]))
                    gd = good(x, y, z)
                    assert eq == gd, f"match_code failed at n={n}, x={x}, y={y}, z={z}"
                    if gd:
                        good_count += 1
        assert good_count == n**3  # exactly n^3 valid triples (i, k), (k, j), (j, i)

    modulus_checks = 0
    for n in range(1, 51):
        for d in range(0, 21):
            N = 3 * n * n + d
            assert 48 * (n ** 3) < N ** 4, f"modulus failed at n={n}, d={d}"
            modulus_checks += 1

    log(f"  PASS: low/high/want range & injectivity verified for n = 1..6")
    log(f"  PASS: match_code verified exhaustively on all {match_code_triples:,} triples for n = 1..6")
    log(f"  PASS: modulus 48*n^3 < (3*n^2 + d)^4 verified for n = 1..50, d = 0..20 ({modulus_checks:,} pairs)")
    log(f"        Tightest N^4 case (n=1, d=0): 48*1^3 = 48 < 3^4 = 81")
    log()

    # -----------------------------------------------------------------------
    # 2. Exhaustive enumeration at n = 1 and n = 2
    # -----------------------------------------------------------------------
    log("[2] Exhaustive enumeration of ALL Boolean matrix pairs at n = 1 and n = 2")
    for n, d_list, min_m_d_list in [
        (1, [0, 1, 2, 5, 10], [0, 1, 2]),
        (2, [0, 1, 2, 5], [0, 1]),
    ]:
        mats = all_bool_matrices(n)
        n_pairs = len(mats) * len(mats)

        # 2a. Quartic modulus M = N^4
        inst_cnt = 0
        trip_cnt = 0
        asym_cnt = 0
        max_cnt = 0
        for d in d_list:
            N = 3 * n * n + d
            M = N ** 4
            assert 48 * (n ** 3) < M
            for X in mats:
                for Y in mats:
                    res = verify_instance(n, d, X, Y, M, label=f"exh-n{n}-d{d}-N4")
                    inst_cnt += 1
                    trip_cnt += res["triples_checked"]
                    asym_cnt += res["asymmetric_product"]
                    max_cnt = max(max_cnt, res["max_pair_count"])
        grand_instances += inst_cnt
        grand_triples += trip_cnt
        grand_asymmetric += asym_cnt
        log(
            f"  PASS: n={n}, ALL {n_pairs} pairs x d in {d_list} at M = N^4: "
            f"{inst_cnt} instances, {trip_cnt:,} triples checked, "
            f"asymmetric instances={asym_cnt}, max ordered-pair count={max_cnt} (= 2*{n})"
        )

        # 2b. Minimal theorem modulus M = 48*n^3 + 1
        inst_cnt_m = 0
        trip_cnt_m = 0
        M_min = 48 * (n ** 3) + 1
        for d in min_m_d_list:
            for X in mats:
                for Y in mats:
                    res = verify_instance(n, d, X, Y, M_min, label=f"exh-n{n}-d{d}-Mmin")
                    inst_cnt_m += 1
                    trip_cnt_m += res["triples_checked"]
        grand_instances += inst_cnt_m
        grand_triples += trip_cnt_m
        log(
            f"  PASS: n={n}, ALL {n_pairs} pairs x d in {min_m_d_list} at M = 48*n^3 + 1 = {M_min}: "
            f"{inst_cnt_m} instances, {trip_cnt_m:,} triples checked"
        )

    # Explicit transpose-input convention check on all 256 pairs at n=2, d=0
    mats2 = all_bool_matrices(2)
    trans_ok = 0
    for X in mats2:
        for Y in mats2:
            # Feeding (Y^T, X^T) puts (X * Y)[i][j] directly at target(d, (i, j))
            P = int_matmul(X, Y)
            YT, XT = transpose(Y), transpose(X)
            N = 12
            M = N ** 4
            _, w, _, _, t_idx = build_rows_and_tokens(2, 0, M, YT, XT)
            for i in range(2):
                for j in range(2):
                    t = t_idx[(i, j)]
                    wt = w[t]
                    cnt = sum(
                        1
                        for u in range(N)
                        for v in range(N)
                        if (wt + w[u] + w[v]) % M == 0
                    )
                    assert cnt == 2 * P[i][j]
            trans_ok += 1
    log(
        f"  PASS: Both query-index conventions explicitly cross-checked on all {trans_ok} n=2 pairs: "
        f"target(j,i) on (X,Y) == target(i,j) on (Y^T,X^T) == 2*(X*Y)[i][j]"
    )
    log()

    # -----------------------------------------------------------------------
    # 3. Near-boundary structured cases for n >= 3
    # -----------------------------------------------------------------------
    log("[3] Near-boundary structured cases for n >= 3 (n = 3, 4, 5, 6, 7)")
    boundary_configs = [
        (3, [0, 1, 5], [0, 2], None),       # all 18 structured pairs
        (4, [0, 2], [0], None),             # all 18 structured pairs
        (5, [0, 3], [0], None),             # all 18 structured pairs
        (6, [0, 2], [0], [
            "all_zeros",
            "all_ones",
            "upper_times_upper_asym",
            "carry_nearmiss_lastcol_firstrow",
            "carry_nearmiss_firstcol_lastrow",
            "dense_zero_even_odd",
            "almost_full_minus_corners",
            "asymmetric_multiplicity",
        ]),
        (7, [0], [], [
            "all_zeros",
            "all_ones",
            "carry_nearmiss_lastcol_firstrow",
            "upper_times_upper_asym",
        ]),
    ]

    for n, d_n4, d_min, subset_names in boundary_configs:
        pairs = near_boundary_pairs(n)
        if subset_names is not None:
            keep = set(subset_names)
            pairs = [p for p in pairs if p[0] in keep]

        inst_cnt = 0
        trip_cnt = 0
        asym_cnt = 0
        for d in d_n4:
            N = 3 * n * n + d
            M = N ** 4
            assert 48 * (n ** 3) < M
            for name, X, Y in pairs:
                res = verify_instance(n, d, X, Y, M, label=f"nb-n{n}-d{d}-N4-{name}")
                inst_cnt += 1
                trip_cnt += res["triples_checked"]
                asym_cnt += res["asymmetric_product"]

        M_min = 48 * (n ** 3) + 1
        inst_min = 0
        for d in d_min:
            for name, X, Y in pairs:
                res = verify_instance(n, d, X, Y, M_min, label=f"nb-n{n}-d{d}-Mmin-{name}")
                inst_min += 1
                trip_cnt += res["triples_checked"]
                asym_cnt += res["asymmetric_product"]

        grand_instances += inst_cnt + inst_min
        grand_triples += trip_cnt
        grand_asymmetric += asym_cnt
        log(
            f"  PASS: n={n} ({len(pairs)} structured cases): "
            f"M=N^4 (d in {d_n4}, {inst_cnt} inst), "
            f"M=48*n^3+1={M_min} (d in {d_min}, {inst_min} inst), "
            f"{trip_cnt:,} triples checked, asymmetric={asym_cnt}"
        )
    log()

    # -----------------------------------------------------------------------
    # 4. Deterministic random examples for n >= 3
    # -----------------------------------------------------------------------
    log("[4] Deterministic random examples for n >= 3 (seed = 20261214)")
    rng = random.Random(20261214)
    densities = [0.15, 0.30, 0.50, 0.70, 0.85]
    random_configs = [
        (3, 50, [0, 1, 3, 7], True),
        (4, 20, [0, 1, 3, 7], True),
        (5, 8, [0, 1, 4], True),
        (6, 4, [0, 2], False),
    ]

    for n, count, d_choices, also_check_mmin in random_configs:
        inst_cnt = 0
        trip_cnt = 0
        asym_cnt = 0
        mmin_cnt = 0
        for idx in range(count):
            d = d_choices[idx % len(d_choices)]
            pX = densities[idx % len(densities)]
            pY = densities[(idx * 2 + 1) % len(densities)]
            X = random_matrix(rng, n, pX)
            Y = random_matrix(rng, n, pY)
            N = 3 * n * n + d
            M = N ** 4
            res = verify_instance(n, d, X, Y, M, label=f"rand-n{n}-#{idx}-d{d}-N4")
            inst_cnt += 1
            trip_cnt += res["triples_checked"]
            asym_cnt += res["asymmetric_product"]

            if also_check_mmin and idx < 4:
                M_min = 48 * (n ** 3) + 1
                res_m = verify_instance(n, d, X, Y, M_min, label=f"rand-n{n}-#{idx}-d{d}-Mmin")
                mmin_cnt += 1
                trip_cnt += res_m["triples_checked"]

        grand_instances += inst_cnt + mmin_cnt
        grand_triples += trip_cnt
        grand_asymmetric += asym_cnt
        log(
            f"  PASS: n={n}: {inst_cnt} random instances at M=N^4 (d in {d_choices}) "
            f"+ {mmin_cnt} at M=48*n^3+1, {trip_cnt:,} triples checked, asymmetric={asym_cnt}"
        )
    log()

    # -----------------------------------------------------------------------
    # 5. Below-threshold negative boundary checks & oracle sensitivity
    # -----------------------------------------------------------------------
    log("[5] Below-threshold modulus boundary checks (confirming oracle detects failures)")
    for n in (1, 2, 3, 4):
        # 5a. Dummy + dummy collision at M = 40*n^3 - want(0, 0) = 32*n^3 - (n - 1)
        M_dd = 40 * (n ** 3) - want(n, 0, 0)
        diag_dd = brute_force_find_violations(n, 0, zeros(n), zeros(n), M_dd)
        assert diag_dd["proper_ok"] is True
        assert diag_dd["n_spurious_nonstrict"] > 0 and diag_dd["n_spurious_strict"] > 0
        assert diag_dd["n_reused"] > 0

        # 5b. Target + target self-reused collision at M = 3 * want(n-1, n-1) = 27*n^3 - 3
        #     even when X = J, Y = J, d = 0 (zero dummy rows in the entire table!).
        M_tt = 3 * want(n, n - 1, n - 1)
        diag_tt = brute_force_find_violations(n, 0, ones(n), ones(n), M_tt)
        assert diag_tt["proper_ok"] is True
        assert diag_tt["n_spurious_nonstrict"] > 0
        assert diag_tt["n_reused"] > 0  # u = v = target(n-1, n-1)

        # 5c. Right at M = 48*n^3 (boundary of strict inequality 48*n^3 < M): still clean
        #     because the true collision ceiling is 32*n^3 - (n - 1) < 48*n^3.
        diag_48 = brute_force_find_violations(n, 1, zeros(n), zeros(n), 48 * (n ** 3))
        assert diag_48["proper_ok"] is True
        assert diag_48["n_spurious_nonstrict"] == 0 and diag_48["n_reused"] == 0

        log(
            f"  PASS: n={n}: M_dd={M_dd} triggers dummy+dummy spurious matches "
            f"(nonstrict={diag_dd['n_spurious_nonstrict']}, strict={diag_dd['n_spurious_strict']}, "
            f"reused={diag_dd['n_reused']}); "
            f"M_tt={M_tt} (all-ones, d=0) triggers target+target reused match "
            f"(reused={diag_tt['n_reused']}, strict_spurious={diag_tt['n_spurious_strict']}); "
            f"M=48*n^3={48*n**3} clean (0 spurious)"
        )
    log()

    # -----------------------------------------------------------------------
    # 6. Caveat / scope checks
    # -----------------------------------------------------------------------
    log("[6] Scope & caveat checks")
    # 6a. Non-designated queries participate in valid 3-sums (by symmetry of addition)
    n_cav = 2
    X_c = [[1, 0], [0, 0]]
    Y_c = [[1, 0], [0, 0]]
    N_c = 3 * n_cav**2
    M_c = N_c ** 4
    rows_c, w_c, x_idx_c, y_idx_c, t_idx_c = build_rows_and_tokens(n_cav, 0, M_c, X_c, Y_c)
    ux = x_idx_c[(0, 0)]
    vy = y_idx_c[(0, 0)]
    tz = t_idx_c[(0, 0)]
    assert (w_c[ux] + w_c[vy] + w_c[tz]) % M_c == 0
    log(
        "  NOTE 1 (Designated queries only): Only target rows target(d, z) = .inr(.inr(.inl z)) "
        "carry query semantics; active X/Y rows naturally form 3-sums with their matching "
        "partner and target (verified on n=2)."
    )

    # 6b. Transposed query coordinate convention
    X_as = [[1, 0], [0, 0]]
    Y_as = [[0, 1], [0, 0]]  # X @ Y = [[0, 1], [0, 0]], so (X@Y)[0][1]=1, (X@Y)[1][0]=0
    P_as = int_matmul(X_as, Y_as)
    assert P_as[0][1] == 1 and P_as[1][0] == 0
    _, w_as, _, _, t_as = build_rows_and_tokens(2, 0, 12**4, X_as, Y_as)
    c_10 = sum(1 for u in range(12) for v in range(12) if (w_as[t_as[(1, 0)]] + w_as[u] + w_as[v]) % (12**4) == 0)
    c_01 = sum(1 for u in range(12) for v in range(12) if (w_as[t_as[(0, 1)]] + w_as[u] + w_as[v]) % (12**4) == 0)
    assert c_10 == 2 and c_01 == 0
    log(
        "  NOTE 2 (Query index transposition): Per BatchTags.lean, target(d, (j, i)) queries "
        "(X * Y)[i][j] (e.g. for X=E_{0,0}, Y=E_{0,1}: (X*Y)[0][1]=1 gives count 2 at "
        "target(1, 0) and count 0 at target(0, 1)). Passing (Y^T, X^T) places (X*Y)[i][j] "
        "at target(i, j)."
    )

    # 6c. n = 0 edge case
    log(
        "  NOTE 3 (n = 0 boundary): BatchTags.modulus and BatchTags.proper explicitly require "
        "hn : 0 < n (at n=0, d=0: N=0, M=0); BatchTags.quartic_batch is vacuously true at n=0 "
        "because Edge 0 = Fin 0 x Fin 0 is empty."
    )
    log()

    elapsed = time.perf_counter() - t0
    log("=" * 78)
    log("SUMMARY")
    log("=" * 78)
    log(f"Status:                      ALL CHECKS PASSED (0 errors)")
    log(f"Total full instances tested: {grand_instances:,}")
    log(f"Total ordered triples tested:{grand_triples:,}")
    log(f"Asymmetric product instances:{grand_asymmetric:,}")
    log(f"Reused-index matches found:  0 (strict=False == strict=True on every query)")
    log(f"Spurious matches found:      0 (every ordered pair is an exact X/Y witness)")
    log(f"Count identity verified:     ordered_pairs(target(j, i)) == 2 * (X_Z * Y_Z)[i][j]")
    log(f"Elapsed wall time:           {elapsed:.3f} s")
    log("=" * 78)

    return "\n".join(lines) + "\n"


def main() -> int:
    summary = run_all_tests()
    if "--no-write" not in sys.argv:
        out_path = Path(__file__).resolve().parent / "batch_results.txt"
        out_path.write_text(summary, encoding="utf-8")
        print(f"Saved summary to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
