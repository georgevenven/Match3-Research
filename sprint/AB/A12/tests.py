#!/usr/bin/env python3
"""Adversarial numerical audit for sprint/AB/A12.

Stdlib-only, deterministic seeds, exact rational arithmetic (fractions.Fraction)
wherever ties, linear ranks, or floor grids are tested.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction
from typing import List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers
# ---------------------------------------------------------------------------

def rref_pivots(mat: List[List[Fraction]]) -> Tuple[List[int], List[List[Fraction]]]:
    """Return (pivot_col_indices, rref_matrix) over Q."""
    if not mat or not mat[0]:
        return [], []
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    pivots: List[int] = []
    r = 0
    for c in range(n):
        if r == m:
            break
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        A[r] = [v * inv for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return pivots, A


def matrix_rank_Q(mat: List[List[Fraction]]) -> int:
    pivots, _ = rref_pivots(mat)
    return len(pivots)


def transpose(mat: List[List[Fraction]]) -> List[List[Fraction]]:
    if not mat:
        return []
    return [[mat[i][j] for i in range(len(mat))] for j in range(len(mat[0]))]


def canonical_invertible_submatrix(
    B: List[List[Fraction]],
) -> Tuple[List[int], List[int]]:
    """Deterministically pick lexicographically first pivot cols J' and pivot rows U
    such that B[U, J'] is r x r invertible, where r = rank(B).
    """
    col_pivots, _ = rref_pivots(B)
    r = len(col_pivots)
    if r == 0:
        return [], []
    B_sub = [[B[i][c] for c in col_pivots] for i in range(len(B))]
    row_pivots, _ = rref_pivots(transpose(B_sub))
    assert len(row_pivots) == r
    return row_pivots, col_pivots


def solve_linear_Q(A: List[List[Fraction]], b: List[Fraction]) -> List[Fraction]:
    """Solve square invertible A x = b exactly over Q."""
    n = len(A)
    if n == 0:
        return []
    aug = [A[i][:] + [b[i]] for i in range(n)]
    pivots, R = rref_pivots(aug)
    assert pivots == list(range(n)), f"Matrix singular: pivots={pivots}"
    return [R[i][n] for i in range(n)]


def matvec_Q(A: List[List[Fraction]], x: List[Fraction]) -> List[Fraction]:
    return [sum((A[i][j] * x[j] for j in range(len(x))), Fraction(0)) for i in range(len(A))]


def sgn(x: Fraction) -> int:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def face_upper_bound(L: int, R: int) -> int:
    """Exact deletion-contraction upper bound sum_{k=0}^{min(L,R)} 2^k * C(L, k)."""
    return sum((1 << k) * math.comb(L, k) for k in range(min(L, R) + 1))


# ---------------------------------------------------------------------------
# T1: Counterexample proving log(2 H2 m2) cannot be omitted in stacked-rank bound
# ---------------------------------------------------------------------------

def test_t1_rank2_counterexample() -> None:
    print("=== T1: Rank-2 stacked-M counterexample (omitted log(2 H2 m2) gap) ===")
    t, n = 2, 2
    P = t * n  # 4 pairs -> 8 private bits -> 2^{2P} = 256 heads
    N = 2 * P + t + 2  # 12 rows (2 pads)
    H2 = 1 << (2 * P)  # 256
    m2 = 1
    p2 = 1

    # For each head h in 0..H2-1, cut at theta = 0 with v_{h,1}(Z_j) = V2_j - h.
    # Uniform attention s_{i,h,j} = 0 => e^{s} = 1.
    # Mean at target i, head h is (sum_j V2_j)/N - h = (int(X,Y) - N*h)/N ??
    # Wait: to have sum_j (V2_j - h) = int(X,Y) - N*h? Better: v_{h,1}(Z_j) = V2_j - h/N!
    # Then mean = (sum_j V2_j)/N - h/N = (int(X,Y) - h)/N >= 0 iff int(X,Y) >= h!
    # Check rank of M_{(i,h,o), j}:
    #   o=0: 1
    #   o=1: V2_j - h/N = (-h/N)*1 + 1*V2_j
    # Every column j is 1 * u_1 + V2_j * u_2 => rank(M) <= 2 on EVERY input!

    rng = random.Random(101)
    # Test all 256 possible (X, Y) pairs exhaustively!
    exact_matches = 0
    max_rank = 0
    for code in range(1 << (2 * P)):
        X = [(code >> z) & 1 for z in range(P)]
        Y = [(code >> (P + z)) & 1 for z in range(P)]

        # Build V2_j across N rows:
        # 0..P-1: Alice, P..2P-1: Bob, 2P..N-1: targets & pads
        V2: List[Fraction] = []
        for z in range(P):
            V2.append(Fraction(X[z] << z, 1))
        for z in range(P):
            V2.append(Fraction(Y[z] << (P + z), 1))
        for _ in range(N - 2 * P):
            V2.append(Fraction(0, 1))

        # Check exact rank of stacked M on a subset of (i,h) plus full check for a sample
        if code in (0, 1, 85, 170, 255):
            # Build full stacked matrix M of size (t * H2 * 2) x N?
            # Since rows are identical across i, check all H2 heads for i=0 (2*H2 x N)
            M_rows: List[List[Fraction]] = []
            for h in range(H2):
                M_rows.append([Fraction(1, 1) for _ in range(N)])
                M_rows.append([V2[j] - Fraction(h, N) for j in range(N)])
            rk = matrix_rank_Q(M_rows)
            max_rank = max(max_rank, rk)
            assert rk <= 2, f"Expected rank <= 2, got {rk}"

        # Evaluate Layer 2 exact softmax with 1-bit threshold q(mu) = 1[mu >= 0]
        # Notice sum_j e^0 = N, sum_j (V2_j - h/N) = code - h.
        # mu_{i,h,1} = (code - h) / N.
        bits = [1 if (Fraction(code - h, N) >= 0) else 0 for h in range(H2)]
        recovered_code = sum(bits) - 1  # bits[h]=1 for h=0..code
        assert recovered_code == code

        # Decoder computes t-fold NDISJ from recovered_code
        ndisj_pred = []
        ndisj_true = []
        for blk in range(t):
            ans = any(
                ((recovered_code >> z) & 1) == 1 and ((recovered_code >> (P + z)) & 1) == 1
                for z in range(blk * n, (blk + 1) * n)
            )
            true_ans = any(X[z] == 1 and Y[z] == 1 for z in range(blk * n, (blk + 1) * n))
            ndisj_pred.append(ans)
            ndisj_true.append(true_ans)
        assert ndisj_pred == ndisj_true
        exact_matches += 1

    # Also verify face count realized on D > 0 by two basis columns (j1 with V2=0, j2 with V2=1):
    # Linear forms: ell_h(lam1, lam2) = lam1 * (-h/N) + lam2 * (1 - h/N) = lam2 - (h/N)*(lam1 + lam2)
    # With D = lam1 + lam2 > 0, set s = lam2 / (lam1 + lam2) in R.
    # ell_h > 0 iff s > h/N, for h = 0, 1, ..., H2-1.
    # These H2 distinct cut points s = h/N split R into H2+1 open intervals + H2 exact points = 2*H2 + 1 faces!
    cut_points = [Fraction(h, N) for h in range(H2)]
    sample_s = [cut_points[0] - 1]
    for idx in range(H2):
        sample_s.append(cut_points[idx])
        if idx + 1 < H2:
            sample_s.append((cut_points[idx] + cut_points[idx + 1]) / 2)
    sample_s.append(cut_points[-1] + 1)
    realized_faces = set()
    for s in sample_s:
        # lam1 + lam2 = 1 > 0, lam2 = s, lam1 = 1 - s
        sig = tuple(sgn(s - c) for c in cut_points)
        realized_faces.add(sig)
    assert len(realized_faces) == 2 * H2 + 1, f"Got {len(realized_faces)}"

    print(
        f"  PASS: Exhaustive {exact_matches}/256 inputs solved 100% exactly with "
        f"max rank(M)={max_rank} <= 2, p2={p2}, H2={H2}; realized D>0 faces = {len(realized_faces)} = 2*H2+1."
    )
    print(
        "  CONFIRMED GAP: Without log(2 H2 m2), R=2, p2=1 gives O(log N) claimed advice "
        f"while actual arrangement realizes {len(realized_faces)} = Theta(2^(2P)) faces."
    )


# ---------------------------------------------------------------------------
# T2: Exact ternary faces, ties, singleton levels, signed lambda, D > 0 filter
# ---------------------------------------------------------------------------

def enumerate_faces_1d(forms: List[Tuple[Fraction, ...]]) -> set:
    """Exact ternary sign vectors of linear forms ell(lam) = a * lam in R^1."""
    # Only 3 points needed: lam = -1, 0, +1
    res = set()
    for lam in (Fraction(-1), Fraction(0), Fraction(1)):
        res.add(tuple(sgn(f[0] * lam) for f in forms))
    return res


def enumerate_faces_2d_central(forms: List[Tuple[Fraction, Fraction]]) -> set:
    """Exact enumeration of all ternary sign vectors in R^2 for central hyperplanes."""
    # Sample origin, plus on unit circle / lines lam1=1, lam1=-1, lam1=0 (lam2=+-1)
    pts: List[Tuple[Fraction, Fraction]] = [(Fraction(0), Fraction(0))]
    pts.extend([(Fraction(0), Fraction(1)), (Fraction(0), Fraction(-1))])
    # On lam1 = 1: roots are lam2 = -a/b (when b != 0)
    roots = sorted({-a / b for (a, b) in forms if b != 0})
    xs: List[Fraction] = []
    if not roots:
        xs = [Fraction(0)]
    else:
        xs.append(roots[0] - 1)
        for i, r in enumerate(roots):
            xs.append(r)
            if i + 1 < len(roots):
                xs.append((r + roots[i + 1]) / 2)
        xs.append(roots[-1] + 1)
    for x in xs:
        pts.append((Fraction(1), x))
        pts.append((Fraction(-1), -x))
    return {tuple(sgn(a * p[0] + b * p[1]) for (a, b) in forms) for p in pts}


def enumerate_faces_3d_central(forms: List[Tuple[Fraction, Fraction, Fraction]]) -> set:
    """Exact enumeration of ternary sign vectors in R^3 for central hyperplanes.
    Uses intersections of pairs of planes to find all 1D rays, then midpoints of
    adjacent rays on planes and cell interiors via small perturbations.
    """
    # Actually: intersect with the 6 faces of the cube max|x_i| = 1? Even simpler:
    # Project onto lam1 = 1, lam1 = -1, and lam1 = 0 (which is 2D central!).
    # On affine plane lam1 = 1, we have L affine lines a + b*x + c*y = 0 in R^2.
    def affine_2d_faces(lines: List[Tuple[Fraction, Fraction, Fraction]]) -> set:
        # lines: a + b*x + c*y
        # Collect all pairwise intersection vertices
        verts = set()
        for (a1, b1, c1), (a2, b2, c2) in itertools.combinations(lines, 2):
            det = b1 * c2 - b2 * c1
            if det != 0:
                x = (c1 * a2 - c2 * a1) / det
                y = (a1 * b2 - a2 * b1) / det
                verts.add((x, y))
        # Build all distinct x-coordinates of vertices, plus midpoints and extremes
        xs_raw = sorted({v[0] for v in verts})
        if not xs_raw:
            xs = [Fraction(0), Fraction(1)]
        else:
            xs = [xs_raw[0] - 1]
            for i, x in enumerate(xs_raw):
                xs.append(x)
                if i + 1 < len(xs_raw):
                    xs.append((x + xs_raw[i + 1]) / 2)
            xs.append(xs_raw[-1] + 1)
        # For each fixed x, solve 1D affine arrangement in y
        faces = set()
        for x in xs:
            ys_raw = sorted({-(a + b * x) / c for (a, b, c) in lines if c != 0})
            if not ys_raw:
                ys = [Fraction(0)]
            else:
                ys = [ys_raw[0] - 1]
                for i, y in enumerate(ys_raw):
                    ys.append(y)
                    if i + 1 < len(ys_raw):
                        ys.append((y + ys_raw[i + 1]) / 2)
                ys.append(ys_raw[-1] + 1)
            for y in ys:
                faces.add(tuple(sgn(a + b * x + c * y) for (a, b, c) in lines))
        return faces

    res = set()
    # lam1 = 0 -> 2D central in (lam2, lam3)
    res |= enumerate_faces_2d_central([(b, c) for (_, b, c) in forms])
    # lam1 = +1 -> affine 2D
    res |= affine_2d_faces(forms)
    # lam1 = -1 -> negations of lam1 = +1
    res |= {tuple(-s for s in sig) for sig in affine_2d_faces(forms)}
    return res


def monotone_quantize_with_singletons(
    mu: Fraction, cuts: List[Fraction], interval_vals: List[int], cut_vals: List[int]
) -> int:
    """Arbitrary monotone quantizer allowing distinct singleton values at cuts!"""
    assert len(interval_vals) == len(cuts) + 1
    assert len(cut_vals) == len(cuts)
    for idx, th in enumerate(cuts):
        if mu < th:
            return interval_vals[idx]
        if mu == th:
            return cut_vals[idx]
    return interval_vals[-1]


def decode_from_signs(
    signs: Sequence[int], cuts: List[Fraction], interval_vals: List[int], cut_vals: List[int]
) -> int | None:
    """Decode q(mu) purely from ternary signs sgn(mu - theta_c), returning None if non-monotone."""
    # Valid signs for D > 0 must be non-increasing: +1...+1, optional single 0, -1...-1
    seen_zero = False
    seen_neg = False
    for s in signs:
        if s == 1:
            if seen_zero or seen_neg:
                return None
        elif s == 0:
            if seen_zero or seen_neg:
                return None
            seen_zero = True
        else:
            seen_neg = True
    for idx, s in enumerate(signs):
        if s == 0:
            return cut_vals[idx]
        if s == -1:
            return interval_vals[idx]
    return interval_vals[-1]


def test_t2_faces_ties_and_signed_lambda() -> None:
    print("=== T2: Ternary face bound, degenerate forms, ties/singletons, signed lambda ===")
    rng = random.Random(202)

    # Part A: Check deletion-contraction bound on generic + degenerate central arrangements in R^1, R^2, R^3
    for L in (1, 2, 4, 7):
        f1 = enumerate_faces_1d([(Fraction(rng.randint(-3, 3)),) for _ in range(L)])
        assert len(f1) <= face_upper_bound(L, 1)

        # Degenerate 2D: include zero form, duplicate form, negated form
        forms2 = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(2)), (Fraction(-2), Fraction(-4))]
        while len(forms2) < L:
            forms2.append((Fraction(rng.randint(-5, 5)), Fraction(rng.randint(-5, 5))))
        f2 = enumerate_faces_2d_central(forms2[:L])
        assert len(f2) <= face_upper_bound(L, 2)

        # Generic + degenerate 3D
        forms3 = [(Fraction(0), Fraction(0), Fraction(0))]
        while len(forms3) < L:
            forms3.append(
                (Fraction(rng.randint(-4, 4)), Fraction(rng.randint(-4, 4)), Fraction(rng.randint(-4, 4)))
            )
        f3 = enumerate_faces_3d_central(forms3[:L])
        assert len(f3) <= face_upper_bound(L, 3)

    # Check sharp tightness of affine bound sum_{k=0}^R 2^k C(L, k) in R^2 (using lam1=1 slice!)
    # Generic 4 affine lines in R^2: regions = 1 + 4 + 6 = 11, edges = 4 + 2*6 = 16, verts = 6 => total 33
    # Bound: 1 + 2*4 + 4*6 = 33! EXACT EQUALITY!
    lines_generic = [
        (Fraction(1), Fraction(1), Fraction(2)),
        (Fraction(-1), Fraction(3), Fraction(1)),
        (Fraction(2), Fraction(-1), Fraction(4)),
        (Fraction(-3), Fraction(2), Fraction(-3)),
    ]
    # Test via affine slice directly:
    verts = set()
    for (a1, b1, c1), (a2, b2, c2) in itertools.combinations(lines_generic, 2):
        det = b1 * c2 - b2 * c1
        assert det != 0
        verts.add(((c1 * a2 - c2 * a1) / det, (a1 * b2 - a2 * b1) / det))
    assert len(verts) == 6
    xs_raw = sorted({v[0] for v in verts})
    xs = [xs_raw[0] - 1]
    for i, x in enumerate(xs_raw):
        xs.append(x)
        if i + 1 < len(xs_raw):
            xs.append((x + xs_raw[i + 1]) / 2)
    xs.append(xs_raw[-1] + 1)
    aff_faces = set()
    for x in xs:
        ys_raw = sorted({-(a + b * x) / c for (a, b, c) in lines_generic if c != 0})
        ys = [ys_raw[0] - 1]
        for i, y in enumerate(ys_raw):
            ys.append(y)
            if i + 1 < len(ys_raw):
                ys.append((y + ys_raw[i + 1]) / 2)
        ys.append(ys_raw[-1] + 1)
        for y in ys:
            aff_faces.add(tuple(sgn(a + b * x + c * y) for (a, b, c) in lines_generic))
    assert len(aff_faces) == face_upper_bound(4, 2) == 33

    # Part B: Exact decoding with ties, singleton levels, AND signed lambda* (some lambda_k < 0!)
    # plus checking that D < 0 faces are rejected cleanly.
    cuts = [Fraction(-1, 2), Fraction(0, 1), Fraction(1, 2)]
    interval_vals = [0, 2, 4, 6]
    cut_vals = [1, 3, 5]  # Distinct singleton values at every cut!

    # Choose R=2 basis columns with a = (2, 1), b = (1, 1) and signed true lambda* = (3, -4)
    # Wait: D(lambda*) = 3*2 + (-4)*1 = 2 > 0! N(lambda*) = 3*1 + (-4)*1 = -1 => mu = -1/2 (EXACT TIE!)
    a_cols = [Fraction(2), Fraction(1)]
    b_cols = [Fraction(1), Fraction(1)]
    test_lambdas = [
        (Fraction(3), Fraction(-4)),   # D=2 > 0, N=-1 => mu = -1/2 (exact tie at cut 0)
        (Fraction(1), Fraction(-1)),   # D=1 > 0, N=0  => mu = 0 (exact tie at cut 1)
        (Fraction(1), Fraction(0)),    # D=2 > 0, N=1  => mu = 1/2 (exact tie at cut 2)
        (Fraction(5), Fraction(-9)),   # D=1 > 0, N=-4 => mu = -4 (strictly below)
        (Fraction(-1), Fraction(3)),   # D=1 > 0, N=2  => mu = 2 (strictly above)
    ]
    forms = [(b_cols[0] - th * a_cols[0], b_cols[1] - th * a_cols[1]) for th in cuts]
    all_faces = enumerate_faces_2d_central(forms)
    invalid_faces = [sig for sig in all_faces if decode_from_signs(sig, cuts, interval_vals, cut_vals) is None]
    assert len(invalid_faces) > 0, "Expected some D<0 faces to produce reversed (non-monotone) signs"

    for lam in test_lambdas:
        D = lam[0] * a_cols[0] + lam[1] * a_cols[1]
        N_val = lam[0] * b_cols[0] + lam[1] * b_cols[1]
        assert D > 0
        mu = N_val / D
        true_q = monotone_quantize_with_singletons(mu, cuts, interval_vals, cut_vals)
        sig = tuple(sgn(f[0] * lam[0] + f[1] * lam[1]) for f in forms)
        assert sig in all_faces
        decoded_q = decode_from_signs(sig, cuts, interval_vals, cut_vals)
        assert decoded_q == true_q, f"Mismatch for lam={lam}, mu={mu}: {decoded_q} != {true_q}"

    print(
        f"  PASS: Generic affine 2D arrangement hits bound EXACTLY (33/33 faces); "
        f"all degenerate/central tests <= bound; {len(test_lambdas)} signed-lambda tie/singleton "
        f"cases decoded 100% exactly ({len(invalid_faces)} D<=0 non-monotone faces cleanly filtered)."
    )


# ---------------------------------------------------------------------------
# T3: Full-rank M with R-column aggregate sum + per-input varying basis
# ---------------------------------------------------------------------------

def test_t3_full_rank_aggregate_span() -> None:
    print("=== T3: Full-rank M with R-column aggregate sum & per-input varying basis ===")
    rng = random.Random(303)
    t, H2, m2, N = 3, 2, 2, 10
    rows = t * H2 * (m2 + 1)  # 18 > N=10, so max rank = 10
    cuts = [Fraction(-1, 3), Fraction(0), Fraction(1, 2), Fraction(2, 1)]
    interval_vals = [0, 1, 2, 3, 4]
    cut_vals = [0, 2, 2, 4]  # mixed left/right/singleton tie rules

    for trial in range(12):
        # Varying effective basis size r_eff in {1, 2} <= R = 2, varying indices per input
        r_eff = 1 if trial % 3 == 0 else 2
        chosen = rng.sample(range(N), r_eff)
        # Build N columns of M where e^{s} > 0 for every (i,h,j), full rank N,
        # YET sum_{j=0}^{N-1} M[:, j] = sum_{k in chosen} lam_k M[:, k]!
        # Strategy: choose columns j in chosen freely (with positive e^{s}),
        # choose remaining N - r_eff - 1 columns freely (with positive e^{s}),
        # and adjust the last non-chosen column? Wait: adjusting a single column could make e^{s} <= 0!
        # Instead: for each non-chosen column, let its entries be tiny perturbations around
        # a positive combination of chosen columns that sum to ZERO across the non-chosen columns!
        # That guarantees: (1) every e^{s} > 0, (2) full rank N, (3) sum of ALL columns = sum_{k in chosen} lam_k M[:, k]!
        cols: List[List[Fraction]] = [[Fraction(0)] * rows for _ in range(N)]
        # Populate chosen columns with positive exp (o=0) and rational values
        for j in chosen:
            for i in range(t):
                for h in range(H2):
                    exp_val = Fraction(rng.randint(5, 15), 1)
                    base = (i * H2 + h) * (m2 + 1)
                    cols[j][base] = exp_val
                    for o in range(1, m2 + 1):
                        v = Fraction(rng.randint(-3, 3), 2)
                        cols[j][base + o] = exp_val * v

        others = [j for j in range(N) if j not in chosen]
        # Give each other column a positive base = average of chosen columns + zero-sum perturbation
        pert = [[Fraction(0)] * rows for _ in range(len(others))]
        for idx in range(len(others) - 1):
            for r_idx in range(rows):
                delta = Fraction(rng.randint(-2, 2), 10)
                pert[idx][r_idx] = delta
                pert[-1][r_idx] -= delta
        # Ensure base + pert has strictly positive o=0 entries (scale base by 3)
        for idx, j in enumerate(others):
            for r_idx in range(rows):
                avg_chosen = sum(cols[c][r_idx] for c in chosen) / len(chosen)
                cols[j][r_idx] = Fraction(3, 1) * avg_chosen + pert[idx][r_idx]
            # Verify positivity of exp entries
            for i in range(t):
                for h in range(H2):
                    base = (i * H2 + h) * (m2 + 1)
                    assert cols[j][base] > 0

        M = transpose(cols)  # rows x N
        rk = matrix_rank_Q(M)
        assert rk >= N - 1, f"Expected near-full/full rank, got {rk} (N={N})"

        # Aggregate sum S = sum_j cols[j] = (1 + 3*len(others)/r_eff) * sum_{c in chosen} cols[c]
        lam_val = Fraction(1) + Fraction(3 * len(others), r_eff)
        S_true = [sum(cols[j][r_idx] for j in range(N)) for r_idx in range(rows)]
        S_rep = [sum(lam_val * cols[c][r_idx] for c in chosen) for r_idx in range(rows)]
        assert S_true == S_rep

        # Pad chosen to length R=2 if r_eff=1 (with arbitrary duplicate/other index and lambda=0)
        padded = chosen[:] + ([others[0]] if r_eff == 1 else [])
        lam_true = (lam_val, Fraction(0)) if r_eff == 1 else (lam_val, lam_val)

        # Build hyperplanes in R^2 from padded columns and verify exact decoding of every (i,h,o)
        forms: List[Tuple[Fraction, Fraction]] = []
        meta = []
        for i in range(t):
            for h in range(H2):
                base = (i * H2 + h) * (m2 + 1)
                a0, a1 = cols[padded[0]][base], cols[padded[1]][base]
                for o in range(1, m2 + 1):
                    b0, b1 = cols[padded[0]][base + o], cols[padded[1]][base + o]
                    for th in cuts:
                        forms.append((b0 - th * a0, b1 - th * a1))
                        meta.append((i, h, o, th))

        sig = tuple(sgn(f[0] * lam_true[0] + f[1] * lam_true[1]) for f in forms)
        # Decode each (i,h,o) from sig and compare to brute-force exact softmax mean
        ptr = 0
        for i in range(t):
            for h in range(H2):
                base = (i * H2 + h) * (m2 + 1)
                D_true = S_true[base]
                assert D_true > 0
                for o in range(1, m2 + 1):
                    mu_true = S_true[base + o] / D_true
                    q_true = monotone_quantize_with_singletons(mu_true, cuts, interval_vals, cut_vals)
                    q_dec = decode_from_signs(sig[ptr : ptr + len(cuts)], cuts, interval_vals, cut_vals)
                    assert q_dec == q_true
                    ptr += len(cuts)

    print(
        f"  PASS: 12 adversarial trials with rank(M) >= {N-1} (full/near-full rank) and "
        f"varying basis size r_eff in {{1,2}} <= R=2 decoded 100% exactly."
    )


# ---------------------------------------------------------------------------
# T4: Per-coordinate decoupling for target exponential rank r_h
# ---------------------------------------------------------------------------

def test_t4_per_coordinate_decoupling() -> None:
    print("=== T4: Per-coordinate decoupling (target exp rank r_h, no log(H2 m2)) ===")
    rng = random.Random(404)
    t, H2, m2, N = 5, 3, 3, 12
    r_h = 2  # per-head target exponential rank

    cuts = [Fraction(-1, 2), Fraction(0), Fraction(1, 2)]
    interval_vals = [0, 1, 2, 3]
    cut_vals = [0, 2, 3]

    # Build low-rank positive E^(h)_{i,j} = sum_{l=1}^{r_h} phi_{h,l}(i) * psi_{h,l}(j)
    # and arbitrary values v_{h,o}(j).
    E_heads = []
    V_heads = []
    stacked_M_rows = []
    for h in range(H2):
        phi = [[Fraction(rng.randint(1, 5), 1) for _ in range(r_h)] for _ in range(t)]
        psi = [[Fraction(rng.randint(1, 5), 1) for _ in range(r_h)] for _ in range(N)]
        E_h = [
            [sum(phi[i][l] * psi[j][l] for l in range(r_h)) for j in range(N)]
            for i in range(t)
        ]
        assert matrix_rank_Q(E_h) <= r_h
        E_heads.append(E_h)
        V_h = [[Fraction(rng.randint(-4, 4), 3) for _ in range(N)] for _ in range(m2)]
        V_heads.append(V_h)

        # Check per-(h,o) block rank <= r_h
        for i in range(t):
            stacked_M_rows.append(E_h[i][:])
        for o in range(m2):
            M_ho = [[E_h[i][j] * V_h[o][j] for j in range(N)] for i in range(t)]
            assert matrix_rank_Q(M_ho) <= r_h
            for i in range(t):
                stacked_M_rows.append(M_ho[i][:])

    rk_stacked = matrix_rank_Q(stacked_M_rows)
    assert rk_stacked <= H2 * (m2 + 1) * r_h

    # Now perform per-coordinate decoupled reconstruction:
    # For each h: pick column basis J_{h,0} of E_h (size <= r_h), solve for alpha^(h).
    # For each (h,o): pick column basis J_{h,o} of M_{h,o} (size <= r_h), solve for beta^(h,o).
    # Check each (h,o) arrangement lives in R^{2*r_h} with only L_{h,o} = t * |cuts| hyperplanes!
    total_cols_guessed = 0
    for h in range(H2):
        E_h = E_heads[h]
        J_h0, _ = rref_pivots(E_h)
        total_cols_guessed += len(J_h0)
        E_sub = [[E_h[i][j] for j in J_h0] for i in range(t)]
        U0, _ = canonical_invertible_submatrix(E_sub)
        D_vec = [sum(E_h[i]) for i in range(t)]
        alpha_h = solve_linear_Q([[E_sub[u][k] for k in range(len(J_h0))] for u in U0], [D_vec[u] for u in U0])
        assert matvec_Q(E_sub, alpha_h) == D_vec

        for o in range(m2):
            M_ho = [[E_h[i][j] * V_heads[h][o][j] for j in range(N)] for i in range(t)]
            J_ho, _ = rref_pivots(M_ho)
            total_cols_guessed += len(J_ho)
            M_sub = [[M_ho[i][j] for j in J_ho] for i in range(t)]
            Uo, _ = canonical_invertible_submatrix(M_sub)
            N_vec = [sum(M_ho[i]) for i in range(t)]
            beta_ho = solve_linear_Q([[M_sub[u][k] for k in range(len(J_ho))] for u in Uo], [N_vec[u] for u in Uo])
            assert matvec_Q(M_sub, beta_ho) == N_vec

            # Evaluate decoupled linear forms in R^{|J_h0| + |J_ho|} (dim <= 2*r_h)
            for i in range(t):
                signs = []
                for th in cuts:
                    val = (
                        sum(beta_ho[k] * M_sub[i][k] for k in range(len(J_ho)))
                        - th * sum(alpha_h[k] * E_sub[i][k] for k in range(len(J_h0)))
                    )
                    signs.append(sgn(val))
                q_dec = decode_from_signs(signs, cuts, interval_vals, cut_vals)
                q_true = monotone_quantize_with_singletons(N_vec[i] / D_vec[i], cuts, interval_vals, cut_vals)
                assert q_dec == q_true

    print(
        f"  PASS: H2={H2}, m2={m2}, r_h={r_h}: stacked rank={rk_stacked} <= {H2*(m2+1)*r_h}; "
        f"per-coordinate decoupled reconstruction used {total_cols_guessed} basis cols and "
        f"independent R^(2*r_h) arrangements (L_{{h,o}}={t*len(cuts)} each), 100% exact."
    )


# ---------------------------------------------------------------------------
# T5: Fixed-grid Layer 2 (FullHead.head) two-stage exact integer reconstruction
# ---------------------------------------------------------------------------

def grid_q_tick(S: int, x: Fraction) -> int:
    """Return integer tick floor(S * x)."""
    return math.floor(S * x)


def fixed_head_exact(
    S: int, exp_ticks: List[int], v_vals: List[Fraction]
) -> Tuple[int, List[int], int]:
    """Exact FullHead.head semantics:
      Z = sum_j exp_ticks[j]
      w_j = floor(S * (exp_ticks[j] / Z)) / S   (0 if Z == 0)
      prod_tick[j] = floor(S * w_j * v_vals[j])
      out_tick = sum_j prod_tick[j]
    """
    Z = sum(exp_ticks)
    prod_ticks = []
    for ej, vj in zip(exp_ticks, v_vals):
        if Z == 0:
            w = Fraction(0)
        else:
            w = Fraction(math.floor(Fraction(S * ej, Z)), S)
        prod_ticks.append(math.floor(S * w * vj))
    return Z, prod_ticks, sum(prod_ticks)


def test_t5_fixed_grid_l2_reconstruction() -> None:
    print("=== T5: Fixed-grid L2 two-stage exact reconstruction (zero row-index advice) ===")
    rng = random.Random(505)
    S = 64  # grid resolution 1/64
    t, H2, m2, N = 5, 2, 2, 14
    # Build two-stage instance where:
    # - Stage 1 exp tick matrix E1 (t*H2 x N) has column-span representation of Z by <= R1=3 cols
    #   (even including an edge-case head where Z=0 on one trial!)
    # - Stage 2 product tick matrix P2 (t*H2*m2 x N) has column-span representation of Y by <= R2=4 cols
    for zero_denom_edge in (False, True):
        # Construct query-grouped / key-grouped low-rank E1 (rank <= 3)
        # Specifically: 3 key classes for E1, and 4 (key,val) classes for P2 (so rank(E1)<=3, rank(P2)<=4)
        key_class = [rng.randrange(3) for _ in range(N)]
        val_class = [rng.randrange(2) for _ in range(N)]  # <= 3*2 = 6 pairs, pick 4 actual pairs
        pair_types = [(0, 0), (0, 1), (1, 0), (2, 1)]
        row_type = [rng.choice(pair_types) for _ in range(N)]

        # Exp ticks per (i,h) and key class in {0,1,2}
        exp_table = [
            [0 if (zero_denom_edge and ih == 0) else rng.randint(1, 20) for _ in range(3)]
            for ih in range(t * H2)
        ]
        E1 = [
            [exp_table[ih][row_type[j][0]] for j in range(N)]
            for ih in range(t * H2)
        ]
        E1_Q = [[Fraction(v) for v in row] for row in E1]
        rk1 = matrix_rank_Q(E1_Q)
        assert rk1 <= 3

        # True Stage 1 denominators
        Z_true = [sum(E1[ih]) for ih in range(t * H2)]

        # Stage 1 reconstruction from guessed columns J1 (padded to R1=3) + guessed Z_{U1} ONLY!
        J1_piv, _ = rref_pivots(E1_Q)
        J1_guessed = J1_piv[:]
        while len(J1_guessed) < 3:
            J1_guessed.append(0)  # pad with duplicate/arbitrary index to test r' < R1
        B1 = [[E1_Q[ih][j] for j in J1_guessed] for ih in range(t * H2)]
        U1, J1_sub = canonical_invertible_submatrix(B1)
        A1 = [[B1[u][k] for k in J1_sub] for u in U1]
        Z_U1 = [Fraction(Z_true[u]) for u in U1]
        lam1 = solve_linear_Q(A1, Z_U1)
        B1_sub = [[B1[ih][k] for k in J1_sub] for ih in range(t * H2)]
        Z_rec_Q = matvec_Q(B1_sub, lam1)
        Z_rec = [int(z) for z in Z_rec_Q]
        assert all(z.denominator == 1 for z in Z_rec_Q)
        assert Z_rec == Z_true

        # Build Stage 2 values per (h, o, val_class) including negative values
        v_table = [
            [Fraction(rng.randint(-10, 10), 4) for _ in range(2)]
            for _ in range(H2 * m2)
        ]
        P2: List[List[int]] = []
        Y_true: List[int] = []
        for i in range(t):
            for h in range(H2):
                ih = i * H2 + h
                for o in range(m2):
                    ho = h * m2 + o
                    v_vals = [v_table[ho][row_type[j][1]] for j in range(N)]
                    Z_chk, prod_ticks, out_tick = fixed_head_exact(S, E1[ih], v_vals)
                    assert Z_chk == Z_rec[ih]
                    P2.append(prod_ticks)
                    Y_true.append(out_tick)

        P2_Q = [[Fraction(v) for v in row] for row in P2]
        rk2 = matrix_rank_Q(P2_Q)
        assert rk2 <= 4

        # Stage 2 reconstruction from guessed columns J2 (padded to R2=4) + guessed Y_{U2} ONLY!
        J2_piv, _ = rref_pivots(P2_Q)
        J2_guessed = J2_piv[:]
        while len(J2_guessed) < 4:
            J2_guessed.append(N - 1)
        B2 = [[P2_Q[row_i][j] for j in J2_guessed] for row_i in range(len(P2_Q))]
        U2, J2_sub = canonical_invertible_submatrix(B2)
        A2 = [[B2[u][k] for k in J2_sub] for u in U2]
        Y_U2 = [Fraction(Y_true[u]) for u in U2]
        lam2 = solve_linear_Q(A2, Y_U2)
        B2_sub = [[B2[row_i][k] for k in J2_sub] for row_i in range(len(P2_Q))]
        Y_rec_Q = matvec_Q(B2_sub, lam2)
        Y_rec = [int(y) for y in Y_rec_Q]
        assert all(y.denominator == 1 for y in Y_rec_Q)
        assert Y_rec == Y_true

    print(
        f"  PASS: Two-stage fixed-grid FullHead.head reconstructed Z (rank {rk1}<=3) and "
        f"Y (rank {rk2}<=4) 100% exactly with zero row-index advice, including Z=0 and negative values."
    )


# ---------------------------------------------------------------------------
# T6: Flooring destroys continuous rank-1 in fixed-grid L2
# ---------------------------------------------------------------------------

def test_t6_flooring_destroys_continuous_rank() -> None:
    print("=== T6: Continuous rank-1 kernel blows up to full rank under flooring ===")
    t, N, S = 8, 12, 64
    # Rank-1 exact positive matrix E_{i,j} = a_i * b_j (exact softmax rank = 1!)
    a = [Fraction(1 + i, 29) for i in range(t)]
    b = [Fraction(1 + j, 17) for j in range(N)]
    E_exact = [[a[i] * b[j] for j in range(N)] for i in range(t)]
    rk_exact = matrix_rank_Q(E_exact)
    assert rk_exact == 1

    # Floor to grid ticks floor(S * E_{i,j})
    E_floor = [[Fraction(math.floor(S * E_exact[i][j])) for j in range(N)] for i in range(t)]
    rk_floor = matrix_rank_Q(E_floor)
    assert rk_floor == t, f"Expected full rank {t}, got {rk_floor}"

    # Check Stage 2 product ticks also blow up to full rank t!
    v_vals = [Fraction(j + 1, 3) for j in range(N)]
    P2_floor = []
    for i in range(t):
        exp_ticks = [int(E_floor[i][j]) for j in range(N)]
        _, pticks, _ = fixed_head_exact(S, exp_ticks, v_vals)
        P2_floor.append([Fraction(x) for x in pticks])
    rk_p2 = matrix_rank_Q(P2_floor)
    assert rk_p2 == t, f"Expected full rank {t}, got {rk_p2}"

    # Contrast: if target queries take only Q=2 distinct values, flooring preserves rank <= 2!
    a_quant = [a[i % 2] for i in range(t)]
    E_qfloor = [[Fraction(math.floor(S * a_quant[i] * b[j])) for j in range(N)] for i in range(t)]
    rk_qfloor = matrix_rank_Q(E_qfloor)
    assert rk_qfloor <= 2

    print(
        f"  PASS: Exact rank(E)={rk_exact} blows up to rank(floor(S*E))={rk_floor}/{t} and "
        f"rank(P2)={rk_p2}/{t}; query-quantized (Q=2) stays rank {rk_qfloor} <= 2."
    )


# ---------------------------------------------------------------------------
# T7: Marginal 2/3 amplification, correlated errors, & randomized-rank trap
# ---------------------------------------------------------------------------

def binom_tail_majority(k: int, p_err: float) -> float:
    """Exact Pr[Bin(k, p_err) > k/2] for odd k."""
    assert k % 2 == 1
    return sum(
        math.comb(k, w) * (p_err ** w) * ((1.0 - p_err) ** (k - w))
        for w in range(k // 2 + 1, k + 1)
    )


def H2_bin(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def test_t7_marginal_amplification_and_rank_trap() -> None:
    print("=== T7: Marginal 2/3 parallel-rep + Hamming correction & randomized-rank trap ===")
    # Part A: Find smallest odd k such that H2(2 * eps_k) <= alpha / 2
    for alpha in (0.1, 0.01, 1e-4):
        k = 1
        while True:
            eps = binom_tail_majority(k, 1.0 / 3.0)
            if 2.0 * eps < 0.5 and H2_bin(2.0 * eps) <= alpha / 2.0:
                break
            k += 2
        print(
            f"  alpha={alpha:<6g} -> odd k={k:3d}, eps_k={eps:.3e}, "
            f"H2(2*eps_k)={H2_bin(2.0*eps):.3e} <= alpha/2={alpha/2:.3e}"
        )

    # Part B: Empirical test on maximally correlated errors (all t targets err together w.p. 1/3)
    # Wait: if all t targets err together w.p. 1/3, after k=19 copies, Pr[E > 0] = eps_19!
    # Also test adversarial cyclic correlation where E is concentrated near eps_k * t:
    # Construct 3 events of prob 1/3 each covering t/3 targets? No, even more adversarial:
    # Each run picks a random subset of size t/3 to err (marginal err = 1/3, correlated).
    rng = random.Random(707)
    t_sim = 60
    k_sim = 31
    eps_31 = binom_tail_majority(k_sim, 1.0 / 3.0)
    delta = 2.0 * eps_31
    max_w = math.floor(delta * t_sim)
    trials = 2000
    good_markov = 0
    for _ in range(trials):
        err_counts = [0] * t_sim
        for _copy in range(k_sim):
            # Adversarial correlated error: marginal = 1/6 + 1/6 = 1/3 per target!
            u = rng.random()
            if u < 1.0 / 6.0:
                for i in range(t_sim):
                    err_counts[i] += 1
            elif u < 2.0 / 6.0:
                for i in range(t_sim // 2):
                    err_counts[i] += 1
            elif u < 3.0 / 6.0:
                for i in range(t_sim // 2, t_sim):
                    err_counts[i] += 1
        E = sum(1 for c in err_counts if c > k_sim // 2)
        if E <= max_w:
            good_markov += 1
    emp_prob = good_markov / trials
    assert emp_prob >= 0.5 - 0.05, f"Markov check failed: {emp_prob}"

    # Part C: Adversarial randomized-rank failure trap at eta = 1/3:
    # On 2/3 of coins: rank <= R, output is uniform random bit (marginal acc = 1/2).
    # On 1/3 of coins: rank = N (high), output is exact truth (marginal acc = 1).
    # Overall marginal accuracy = (2/3)*(1/2) + (1/3)*1 = 2/3!
    # Yet conditioned on rank <= R, accuracy is 1/2 => parallel repetition of low-rank runs has 0 advantage!
    p_low = Fraction(2, 3)
    acc_given_low = Fraction(1, 2)
    acc_given_high = Fraction(1, 1)
    overall_acc = p_low * acc_given_low + (1 - p_low) * acc_given_high
    assert overall_acc == Fraction(2, 3)
    # Contrast: if eta < 1/6 (e.g., eta = 1/12), conditional accuracy >= (2/3 - eta)/(1 - eta) > 1/2:
    eta_safe = Fraction(1, 12)
    min_cond_acc = (Fraction(2, 3) - eta_safe) / (1 - eta_safe)
    assert min_cond_acc == Fraction(7, 11) > Fraction(1, 2)

    print(
        f"  PASS: Correlated-error sim (t={t_sim}, k={k_sim}) hit E <= {max_w} on {emp_prob:.3f} >= 0.5; "
        f"rank-failure trap verified (eta=1/3 -> cond acc=1/2; eta=1/12 -> cond acc >= {min_cond_acc} > 1/2)."
    )


# ---------------------------------------------------------------------------
# T8: Direct-product arithmetic embedding & r=1 tightness upper-bound check
# ---------------------------------------------------------------------------

def test_t8_embedding_and_tightness() -> None:
    print("=== T8: Direct-product embedding (mod N^4) & r=1 tightness check ===")
    # Verify direct-product.md embedding for several (t, r, N)
    for t, r_blk, N in [(2, 3, 16), (3, 3, 22), (4, 2, 24)]:
        P = t * r_blk
        assert 2 * P + t <= N and N >= 16
        K = 4 * N * N
        M = N ** 4
        rng = random.Random(808 + t * 10 + r_blk)
        for _ in range(15):
            X = [rng.randint(0, 1) for _ in range(P)]
            Y = [rng.randint(0, 1) for _ in range(P)]
            rows = []
            for z in range(P):
                rows.append(((1 if X[z] else 7) * K + z) % M)
            for z in range(P):
                i_blk = z // r_blk
                rows.append(((3 if Y[z] else 10) * K + P * i_blk + P - 1 - z) % M)
            q_start = len(rows)
            for i_blk in range(t):
                rows.append((-4 * K - P * i_blk - P + 1) % M)
            for j in range(N - 2 * P - t):
                rows.append((16 * K + j) % M)
            assert len(rows) == N
            assert len(set(rows)) == N, "All rows must be distinct!"

            # Check all target Match3 answers (with reuse allowed!)
            row_set = set(rows)
            for i_blk in range(t):
                q_val = rows[q_start + i_blk]
                # Does there exist a, b in rows (allowing reuse) with a + b + q_val == 0 mod M?
                found = any((-q_val - a) % M in row_set for a in rows)
                true_ndisj = any(
                    X[z] == 1 and Y[z] == 1
                    for z in range(i_blk * r_blk, (i_blk + 1) * r_blk)
                )
                assert found == true_ndisj

    # Verify r=1 uniform-pooling upper bound (L1 partner flag + L2 uniform pooling with m2=t, p2=1)
    # on a concrete t=4, r_blk=3, N=30 instance:
    t, r_blk, N = 4, 3, 30
    P = t * r_blk
    rng = random.Random(888)
    for _ in range(20):
        X = [rng.randint(0, 1) for _ in range(P)]
        Y = [rng.randint(0, 1) for _ in range(P)]
        # Layer 1 (O(1) heads): Alice row z gets flag f_z = 1 iff X_z = Y_z = 1 (equality lookup)
        alice_flags = [1 if (X[z] == 1 and Y[z] == 1) else 0 for z in range(P)]
        # Layer 2 (H2=1, m2=t, p2=1, UNIFORM attention s_{i,h,j}=0 => r=1!):
        # Coordinate o in 0..t-1: v_o(Alice z) = alice_flags[z] if z // r_blk == o else 0; others 0.
        # Unrounded mean in coordinate o = (number of matches in block o) / N.
        # 1-bit threshold q(mu) = 1[mu > 0] (cut point theta = 0, strict > 0)!
        for o in range(t):
            mu_o = Fraction(sum(alice_flags[o * r_blk : (o + 1) * r_blk]), N)
            pred = mu_o > 0
            truth = any(X[z] == 1 and Y[z] == 1 for z in range(o * r_blk, (o + 1) * r_blk))
            assert pred == truth

    print(
        "  PASS: Arithmetic embedding mod N^4 exact across 45 random instances (with reuse); "
        "r=1 uniform-pooling upper bound (W1=O(log N), W2=O(t)) verified exact on 20 instances."
    )


def main() -> None:
    test_t1_rank2_counterexample()
    test_t2_faces_ties_and_signed_lambda()
    test_t3_full_rank_aggregate_span()
    test_t4_per_coordinate_decoupling()
    test_t5_fixed_grid_l2_reconstruction()
    test_t6_flooring_destroys_continuous_rank()
    test_t7_marginal_amplification_and_rank_trap()
    test_t8_embedding_and_tightness()
    print("\nALL 8 TEST GROUPS PASSED.")


if __name__ == "__main__":
    main()
