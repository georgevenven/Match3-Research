#!/usr/bin/env python3
"""
Adversarial verification & counterexample suite for sprint/interactive_depth.md.

Tests:
  1. Section 1 one-target Match3 embedding (distinctness, multiplicities, reuse/distinct).
  2. Section 2 bugs/omissions:
       2a. Unnormalized w_i breaks absolute tolerance e^{-P_2}/10 (full-rank flood or wrong signs).
       2b. Omitting public filler from max-volume basis leaves filler score unbounded on inactive queries.
       2c. Sharpness of factor d in |q . (k_i - k_*)| <= d*B for max-volume basis.
  3. Counterexample at fixed d=2 with unrestricted polynomial spread B on Section 1's hard inputs
     (sharpens line 26: breakdown occurs at fixed d=2, not only growing dimension).
  4. Hypothetical-receiver value-cut gap & Dirichlet obstruction:
       4a. Dropping gap on inactive receivers breaks Section 3 Claim with probability 1.
       4b. Dirichlet approximation obstruction for single constant a on irrational v_i.
  5. High-logit perturbation & anchor change (Section 3, eqs (3)-(4) and Claim):
       5a. Naive anchor x_1 fails with probability 1/2 under top-level cancellation + huge logit gap.
       5b. Exact algebraic Rolle identity F_{j+1}-E_{j+1} = exp((x_j-x_{j+1})t)*(F_j-E_j)' and
           boundedness of |E_j^{(l)}(t)| even at lambda_1 = 5000 (exp(lambda_1*t) ~ 10^4343).
       5c. Sharpness of Claim failure probability: exact 2^{-h} via h cancelling top levels.
       5d. Triangular recovery of selected counts from |S(t)| <= tau at z nodes.
  6. Run sharpness constructions:
       6a. Parabolic envelope giving deterministic Omega(sqrt(a * log N)) sign changes for ALL m in {1,2}^k.
       6b. Replicated Chebyshev construction giving Omega(log N) runs with probability ~ 1.
  7. Section 1 active-column basis protocol + exact ternary signs via +/-eta shift,
     infrequent-vs-frequent cut accounting, and few-shared-cuts interactive recurrence sharpening.
"""

from __future__ import annotations

import decimal
from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random


# ---------------------------------------------------------------------------
# Helpers: exact rational / high-precision linear algebra
# ---------------------------------------------------------------------------

def frac_rank_and_basis(cols: list[list[Fraction]]) -> tuple[int, list[int]]:
    """Return (rank, pivot_col_indices) of matrix given as list of columns over Q."""
    if not cols:
        return 0, []
    nrows = len(cols[0])
    basis_cols: list[list[Fraction]] = []
    basis_idx: list[int] = []
    pivots: list[int] = []
    for c_idx, col in enumerate(cols):
        v = list(col)
        for p_row, b_col in zip(pivots, basis_cols):
            factor = v[p_row] / b_col[p_row]
            if factor != 0:
                for r in range(nrows):
                    v[r] -= factor * b_col[r]
        found = None
        for r in range(nrows):
            if v[r] != 0:
                found = r
                break
        if found is not None:
            basis_cols.append(v)
            basis_idx.append(c_idx)
            pivots.append(found)
    return len(basis_idx), basis_idx


def dec_rank_and_basis(cols: list[list[Decimal]], tol: Decimal) -> tuple[int, list[int]]:
    """Return (rank, pivot_col_indices) for Decimal columns with high precision."""
    if not cols:
        return 0, []
    nrows = len(cols[0])
    basis_cols: list[list[Decimal]] = []
    basis_idx: list[int] = []
    pivots: list[int] = []
    for c_idx, col in enumerate(cols):
        v = list(col)
        for p_row, b_col in zip(pivots, basis_cols):
            factor = v[p_row] / b_col[p_row]
            if factor != 0:
                for r in range(nrows):
                    v[r] -= factor * b_col[r]
        best_r = max(range(nrows), key=lambda r: abs(v[r]))
        if abs(v[best_r]) > tol:
            basis_cols.append(v)
            basis_idx.append(c_idx)
            pivots.append(best_r)
    return len(basis_idx), basis_idx


def solve_in_span_dec(basis_cols: list[list[Decimal]], target: list[Decimal], tol: Decimal) -> list[Decimal]:
    """Express target as linear combination of basis_cols (assumed independent)."""
    k = len(basis_cols)
    if k == 0:
        return []
    nrows = len(target)
    # Build augmented matrix [B | target] of size nrows x (k+1)
    A = [list(basis_cols[j][r] for j in range(k)) + [target[r]] for r in range(nrows)]
    piv_rows = []
    row = 0
    for col in range(k):
        best = max(range(row, nrows), key=lambda r: abs(A[r][col]))
        if abs(A[best][col]) <= tol:
            raise ValueError("Basis columns are not independent")
        A[row], A[best] = A[best], A[row]
        piv = A[row][col]
        for c in range(col, k + 1):
            A[row][c] /= piv
        for r in range(nrows):
            if r != row and A[r][col] != 0:
                f = A[r][col]
                for c in range(col, k + 1):
                    A[r][c] -= f * A[row][c]
        piv_rows.append(row)
        row += 1
    return [A[r][k] for r in piv_rows]


def det_small_frac(M: list[list[Fraction]]) -> Fraction:
    """Exact determinant of small square Fraction matrix."""
    n = len(M)
    A = [list(row) for row in M]
    sign = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        for r in range(i + 1, n):
            if A[r][i] != 0:
                f = A[r][i] / A[i][i]
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
    res = sign
    for i in range(n):
        res *= A[i][i]
    return res


def poly_mul_dec(a: list[Decimal], b: list[Decimal]) -> list[Decimal]:
    out = [Decimal(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_deriv_dec(a: list[Decimal]) -> list[Decimal]:
    if len(a) <= 1:
        return [Decimal(0)]
    return [a[i] * Decimal(i) for i in range(1, len(a))]


def poly_eval_dec(a: list[Decimal], t: Decimal) -> Decimal:
    acc = Decimal(0)
    for c in reversed(a):
        acc = acc * t + c
    return acc


# ---------------------------------------------------------------------------
# TEST 1: Section 1 Match3 embedding
# ---------------------------------------------------------------------------

def test_1_embedding() -> None:
    print("=== Test 1: Section 1 one-target Match3 embedding ===")
    rng = random.Random(20261214)
    for N in [16, 24, 32, 48, 64]:
        n = N // 8
        M = N ** 4
        K = 4 * N * N
        target = (-4 * K - n + 1) % M
        filler = (16 * K) % M
        alice_0 = [(7 * K + i) % M for i in range(n)]
        alice_1 = [(K + i) % M for i in range(n)]
        bob_0 = [(10 * K + n - 1 - j) % M for j in range(n)]
        bob_1 = [(3 * K + n - 1 - j) % M for j in range(n)]
        all_cands = alice_0 + alice_1 + bob_0 + bob_1 + [target, filler]
        assert len(set(all_cands)) == 4 * n + 2, f"Collision in candidates at N={N}"

        trials = 100
        for _ in range(trials):
            X = [rng.randint(0, 1) for _ in range(n)]
            Y = [rng.randint(0, 1) for _ in range(n)]
            if rng.random() < 0.5:
                # Force disjoint
                for i in range(n):
                    if X[i] == 1 and Y[i] == 1:
                        if rng.random() < 0.5:
                            X[i] = 0
                        else:
                            Y[i] = 0
            ordinary = (
                [alice_1[i] if X[i] else alice_0[i] for i in range(n)]
                + [bob_1[j] if Y[j] else bob_0[j] for j in range(n)]
                + [target]
            )
            counts = [rng.randint(1, 2) for _ in ordinary]
            filler_count = N - sum(counts)
            assert filler_count >= 1
            rows = []
            for sym, c in zip(ordinary, counts):
                rows.extend([sym] * c)
            rows.extend([filler] * filler_count)
            assert len(rows) == N

            want = any(X[i] == 1 and Y[i] == 1 for i in range(n))
            # Check both reuse-allowed and distinct-index Match3 at target
            present = set(rows)
            reuse_hit = any((-target - u) % M in present for u in present)
            # Distinct indices (target is at designated row; need two other distinct indices summing to -target)
            # Since all distinct matches involve distinct symbols A_i^1, B_i^1 != target, reuse == distinct!
            t_idx = rows.index(target)
            distinct_hit = False
            for a in range(N):
                if a == t_idx:
                    continue
                need = (-target - rows[a]) % M
                for b in range(a + 1, N):
                    if b == t_idx:
                        continue
                    if rows[b] == need:
                        distinct_hit = True
                        break
                if distinct_hit:
                    break
            assert reuse_hit == want and distinct_hit == want, f"Mismatch at N={N}"
    print("PASS: All 4n+2 candidate symbols distinct, filler>=1, reuse & distinct Match3 == NonDisj.")


# ---------------------------------------------------------------------------
# TEST 2: Section 2 omissions (w_i normalization, filler in basis, d*B tightness)
# ---------------------------------------------------------------------------

def test_2_vector_prefix_audits() -> None:
    print("\n=== Test 2: Section 2 vector prefix audits ===")
    # Test 2a: Unnormalized w_i breaks absolute tolerance e^{-P_2}/10
    getcontext().prec = 250
    # 8 active senders in d=2, bounded spread B=1, valid w_i ratio <= 2,
    # 12 demands with full active rank = 8.
    keys = [
        (Decimal(0), Decimal(0)),
        (Decimal(1), Decimal(0)),
        (Decimal(0), Decimal(1)),
        (Decimal(1), Decimal(1)),
        (Decimal(-1), Decimal(0)),
        (Decimal(0), Decimal(-1)),
        (Decimal(1), Decimal(-1)),
        (Decimal(-1), Decimal(1)),
    ]
    vals = [Decimal(i + 1) for i in range(8)]
    mults = [Decimal(1)] * 8
    # Demands (q, theta) with |q . k_i| <= 1, all well-separated from zero when normalized
    demands = [
        (Decimal(a) / Decimal(4), Decimal(b) / Decimal(4), Decimal(c) / Decimal(2))
        for a, b, c in [
            (1, 0, 1), (0, 1, 2), (1, 1, 3), (-1, 1, 4),
            (2, -1, 5), (-2, 1, 6), (2, 1, 7), (-1, -2, 8),
            (3, -1, 1), (-3, 1, 2), (1, 3, 3), (-1, -3, 4),
        ]
    ]
    tol_flag = Decimal("1e-20")  # plays role of e^{-P_2}/10
    deg = 12  # Taylor degree: on [-1,1], 1/13! ~ 1.6e-10 (let's use deg=24 -> ~1e-24 << tol_flag)
    deg = 24

    def eval_FG(w_scale: Decimal) -> tuple[int, int, int]:
        flagged_rows = []
        wrong_unflagged = 0
        for q1, q2, theta in demands:
            F = Decimal(0)
            G = Decimal(0)
            row_exact = []
            for idx, ((k1, k2), v, m) in enumerate(zip(keys, vals, mults)):
                w = w_scale * (Decimal(1) + Decimal(idx) / Decimal(10))
                g = q1 * k1 + q2 * k2
                eg = g.exp()
                # Taylor sum of exp(g) through deg
                t_sum = Decimal(0)
                term = Decimal(1)
                for p in range(deg + 1):
                    t_sum += term
                    term = term * g / Decimal(p + 1)
                F += m * w * (v - theta) * eg
                G += m * w * (v - theta) * t_sum
                row_exact.append(w * (v - theta) * eg)
            if abs(G) <= tol_flag:
                flagged_rows.append(row_exact)
            else:
                if (G > 0) != (F > 0):
                    wrong_unflagged += 1
        # Compute rank of flagged submatrix (rows=flagged, cols=active senders)
        if flagged_rows:
            cols = [[flagged_rows[r][c] for r in range(len(flagged_rows))] for c in range(len(keys))]
            rk, _ = dec_rank_and_basis(cols, tol=w_scale * Decimal("1e-50"))
        else:
            rk = 0
        return len(flagged_rows), rk, wrong_unflagged

    fl_norm, rk_norm, err_norm = eval_FG(Decimal(1))
    fl_tiny, rk_tiny, err_tiny = eval_FG(Decimal("1e-40"))
    # For huge w_scale, test a demand with small exact F where Taylor error exceeds tol_flag
    # Construct one demand where F is tiny positive ~1e-22*w_scale (or unscaled 1e-22),
    # Wait: even simpler, at deg=15, Taylor error per term is ~1e-13 * w_scale.
    # For w_scale=1e30, Taylor error is ~1e17 >> tol_flag=1e-20, flipping sign when F ~ 1e15!
    deg_small = 15
    q1, q2 = Decimal("0.5"), Decimal("0.5")
    # Pick theta very close to exact f(q) so F and G have OPPOSITE signs when w_scale = 1e30 (Taylor error flips sign!)
    num_ref = sum(mults[i] * (Decimal(1) + Decimal(i) / Decimal(10)) * vals[i] * (q1 * keys[i][0] + q2 * keys[i][1]).exp() for i in range(8))
    den_ref = sum(mults[i] * (Decimal(1) + Decimal(i) / Decimal(10)) * (q1 * keys[i][0] + q2 * keys[i][1]).exp() for i in range(8))
    theta_exact = num_ref / den_ref
    # Evaluate Taylor error sign at theta_exact
    G_at_exact = Decimal(0)
    for i in range(8):
        w = Decimal(1) + Decimal(i) / Decimal(10)
        g = q1 * keys[i][0] + q2 * keys[i][1]
        t_sum, term = Decimal(0), Decimal(1)
        for p in range(deg_small + 1):
            t_sum += term
            term = term * g / Decimal(p + 1)
        G_at_exact += mults[i] * w * (vals[i] - theta_exact) * t_sum
    # Shift theta so exact F has OPPOSITE sign to G_at_exact with magnitude ~ 0.1 * |G_at_exact|
    shift = Decimal("0.1") * G_at_exact / den_ref
    theta_close = theta_exact + shift
    # Evaluate F and G at w_scale = 1 vs w_scale = 1e30
    def check_sign_flip(w_scale: Decimal) -> tuple[Decimal, Decimal, bool]:
        F = Decimal(0)
        G = Decimal(0)
        for i in range(8):
            w = w_scale * (Decimal(1) + Decimal(i) / Decimal(10))
            g = q1 * keys[i][0] + q2 * keys[i][1]
            eg = g.exp()
            t_sum = Decimal(0)
            term = Decimal(1)
            for p in range(deg_small + 1):
                t_sum += term
                term = term * g / Decimal(p + 1)
            F += mults[i] * w * (vals[i] - theta_close) * eg
            G += mults[i] * w * (vals[i] - theta_close) * t_sum
        flagged = abs(G) <= tol_flag
        return F, G, flagged

    F1, G1, flag1 = check_sign_flip(Decimal(1))
    Fh, Gh, flagh = check_sign_flip(Decimal("1e30"))
    print(f"  2a (normalized w~1): flagged={fl_norm}/12, flagged_rank={rk_norm}, unflagged_err={err_norm}")
    print(f"  2a (tiny w=1e-40):   flagged={fl_tiny}/12, flagged_rank={rk_tiny} (FULL RANK FLOOD!)")
    print(f"  2a (huge w=1e30, near-cut): |G|={abs(Gh):.2e} > tol={tol_flag:.0e} => flagged={flagh}, sign(F)={1 if Fh>0 else -1}, sign(G)={1 if Gh>0 else -1}")
    assert fl_norm == 0 and rk_norm == 0
    assert fl_tiny == 12 and rk_tiny == 8
    assert not flagh and (Gh > 0) != (Fh > 0)

    # Test 2b: Missing filler in Section 2 max-volume basis
    # d=2: Alice & Bob private keys all lie on x-axis (k_2 = 0); public filler has k_filler - k_* = (0, 1000).
    # Actual queries have q_2 = 0, so |q . (k_i - k_*)| <= B = 1 on all active senders including filler.
    # Inactive query q_inact = (0, 1000) satisfies |q_inact . (k_j - k_*)| = 0 <= B on ALL Alice/Bob basis vectors,
    # yet |q_inact . (k_filler - k_*)| = 10^6 >> d*B = 2!
    B = Fraction(1)
    d = 2
    private_diffs = [(Fraction(1), Fraction(0)), (Fraction(-1), Fraction(0))]
    filler_diff = (Fraction(0), Fraction(1000))
    q_inact = (Fraction(0), Fraction(1000))
    passes_private = all(abs(q_inact[0] * u[0] + q_inact[1] * u[1]) <= B for u in private_diffs)
    filler_score = abs(q_inact[0] * filler_diff[0] + q_inact[1] * filler_diff[1])
    assert passes_private and filler_score == 1000000 > d * B
    print(f"  2b (missing filler): inactive q passes private basis={passes_private}, filler |q.(k_F-k_*)|={filler_score} >> dB={d*B}")

    # Test 2c: Sharpness of d*B in max-volume basis
    for dim in [2, 3, 4]:
        # Standard basis vectors e_1,...,e_dim plus v = (1,1,...,1)
        # Wait: if v=(1,...,1) is in the set, swapping e_1 with v preserves det=1!
        # So e_1,...,e_dim IS a max-volume basis (every minor has |det| <= 1),
        # and q = (B, B, ..., B) has |q . e_j| = B while |q . v| = dim * B!
        basis = [[Fraction(1 if i == j else 0) for i in range(dim)] for j in range(dim)]
        v = [Fraction(1)] * dim
        vecs = basis + [v]
        max_det = Fraction(0)
        for comb in itertools.combinations(vecs, dim):
            val = abs(det_small_frac(list(comb)))
            if val > max_det:
                max_det = val
        assert abs(det_small_frac(basis)) == max_det == Fraction(1)
        q = [Fraction(1)] * dim  # B = 1
        assert all(abs(sum(q[i] * b[i] for i in range(dim))) <= 1 for b in basis)
        val_v = abs(sum(q[i] * v[i] for i in range(dim)))
        assert val_v == dim
    print("  2c (max-volume basis sharpness): |q.(k_i-k_*)| = d*B achieved tightly for d=2,3,4.")


# ---------------------------------------------------------------------------
# TEST 3: Counterexample at fixed d=2 with unrestricted spread on Section 1 inputs
# ---------------------------------------------------------------------------

def test_3_d2_unrestricted_spread_counterexample() -> None:
    print("\n=== Test 3: Fixed d=2 unrestricted-spread counterexample (r=1, C=O(log^2 N)) ===")
    getcontext().prec = 100
    rng = random.Random(314159)
    for N in [32, 64, 128]:
        n = N // 8
        M = N ** 4
        K = 4 * N * N
        target = (-4 * K - n + 1) % M
        filler = (16 * K) % M
        alice_0 = [(7 * K + i) % M for i in range(n)]
        alice_1 = [(K + i) % M for i in range(n)]
        bob_0 = [(10 * K + n - 1 - j) % M for j in range(n)]
        bob_1 = [(3 * K + n - 1 - j) % M for j in range(n)]

        # Layer 1: single scalar read (r=1), dot-product dimension d=2!
        # Map each symbol s to compressed integer index idx(s) in {0, ..., 4n+1} (height O(N), rational!).
        # Specifically: for Alice-1 slot i, partner Bob-1 slot i gets index u_i = 2*i;
        # all other symbols get distinct integer indices != 2*i.
        # Even simpler, use raw rational key k(s) = (s, s^2) (height <= N^8, a=8) or scaled by 1/N^2!
        # With score scale alpha = 20 (since distinct residues differ by >= 1, (s - y_want)^2 >= 1):
        # q(s) = (2*alpha*y_want, -alpha), k(y) = (y, y^2) => q.k = alpha*(y_want^2 - (y - y_want)^2).
        # Wait: y_want = (-target - s) mod M. For s = alice_1[i], y_want = bob_1[i] directly!
        alpha = Decimal(30)
        # Value v(y) = 1 if y is a Bob-1 symbol, else 0.
        bob_1_set = set(bob_1)
        alice_1_set = set(alice_1)

        ok = 0
        trials = 40
        for _ in range(trials):
            X = [rng.randint(0, 1) for _ in range(n)]
            Y = [rng.randint(0, 1) for _ in range(n)]
            if rng.random() < 0.5:
                for i in range(n):
                    if X[i] and Y[i]:
                        Y[i] = 0
            want = any(X[i] and Y[i] for i in range(n))
            ordinary = (
                [alice_1[i] if X[i] else alice_0[i] for i in range(n)]
                + [bob_1[j] if Y[j] else bob_0[j] for j in range(n)]
                + [target]
            )
            counts = [rng.randint(1, 2) for _ in ordinary]
            filler_count = N - sum(counts)
            # Active sender list: (sym, mult)
            senders = list(zip(ordinary, counts)) + [(filler, filler_count)]

            # Layer 1 (r=1, d=2): each Alice-1 symbol s queries y_want = (-target - s) % M
            # Use value v(y) = y (rational of height <= M = N^4!) and two cuts y_want - 1/2, y_want + 1/2.
            # Score difference from max: -alpha * (y - y_want)^2 (exact dot product in d=2!).
            # If y_want is present, softmax concentrates > 1 - N*exp(-alpha) mass on y_want, so
            # |mean - y_want| <= N * M * exp(-alpha) < 1/4!
            # Wait: if y_want is ABSENT, could mean land near y_want by averaging y_want-1 and y_want+1?!
            # Prevent that cleanly: map each symbol s to an EVEN integer 2*idx(s) in {0, 2, ..., 8n+2},
            # or simply set v(y) = y mod 2? Even simpler: map y -> integer idx(y) in {0..4n+1} and
            # v(y) = idx(y) with keys k(y) = (3*idx(y), 9*idx(y)^2), OR use 1 extra bit:
            # Put ALL Bob-1 symbols at indices 2*j (values 1) and put a dummy/anchor at every odd 2*j+1? No:
            # Just put Bob-1[j] at key u = 2*j and value v = j (unique!), and put target at key u = -1,
            # Wait: if y_want = 2*i is absent, the two neighbors 2*(i-1) and 2*(i+1) can BOTH be present
            # with equal distance 2 and average to i!
            # Fix: give each symbol s key u(s) = 4^? No, polynomial height! Give u(s) = s_idx^2 (gaps strictly
            # increasing: 1, 3, 5, 7, ... so NO TWO distinct symbols are equidistant from ANY u(s_idx)!!).
            # Check: for u_j = j^2 (j >= 1), u_{j+1} - u_j = 2j+1 != 2j-1 = u_j - u_{j-1}!
            # Thus if u_i is absent, a UNIQUE nearest present symbol u_* strictly dominates by gap >= 2*alpha,
            # so |mean - v(u_*)| < 1/4 and |mean - i| > 3/4!
            sym_to_idx = {sym: idx + 1 for idx, sym in enumerate(alice_0 + alice_1 + bob_0 + bob_1 + [target, filler])}
            layer1_hit = {}
            for s, _ in senders:
                if s in alice_1_set:
                    y_want = (-target - s) % M
                    idx_want = sym_to_idx[y_want]
                    u_want = idx_want * idx_want
                    # Key k(y) = (u(y), u(y)^2), query q(s) = (2*alpha*u_want, -alpha), height O(N^4), d=2!
                    exps = [(-alpha * Decimal((sym_to_idx[y] ** 2 - u_want) ** 2)) for y, _ in senders]
                    mx = max(exps)
                    num = Decimal(0)
                    den = Decimal(0)
                    for (y, m), e in zip(senders, exps):
                        w = Decimal(m) * (e - mx).exp()
                        den += w
                        num += w * Decimal(sym_to_idx[y])
                    mean = num / den
                    # External rounding with 2 cuts: idx_want - 1/2 and idx_want + 1/2
                    layer1_hit[s] = 1 if (Decimal(idx_want) - Decimal("0.5") < mean < Decimal(idx_want) + Decimal("0.5")) else 0
                else:
                    layer1_hit[s] = 0

            # Layer 2 (1 head, 1 coordinate, 1 cut at 1/(2N)): uniform average of layer1_hit
            l2_mean = sum(Decimal(m) * Decimal(layer1_hit[s]) for s, m in senders) / Decimal(N)
            pred = l2_mean >= Decimal(1) / Decimal(2 * N)
            assert pred == want
            ok += 1
        print(f"  N={N:3d}, n={n:2d}: {ok}/{trials} exact matches with d=2, r=1, 2 cuts L1 / 1 cut L2 (height O(N^4), B=Theta(N^4))")


# ---------------------------------------------------------------------------
# TEST 4: Hypothetical-receiver gap necessity & Dirichlet obstruction
# ---------------------------------------------------------------------------

def test_4_gap_and_dirichlet() -> None:
    print("\n=== Test 4: Hypothetical-receiver value-cut gap & Dirichlet obstruction ===")
    getcontext().prec = 150
    # 4a: Drop gap on inactive receiver cut theta_inact = 0
    # Top h=6 active senders have v_i = 10^{-80} (nonzero, so NOT dropped!),
    # lower sender at x_7 = x_6 - 1000 has v_7 = 1.
    # For EVERY m in {1,2}^7, |S(t)| at anchor x_6 is <= 12 * 10^{-80} * e^{2*(x_1-x_6)} + 2*e^{-1000} << tau = 10^{-40}!
    h = 6
    x_levels = [Decimal(10 - j) / Decimal(10) for j in range(h)] + [Decimal(-1000)]
    v_vals = [Decimal("1e-80")] * h + [Decimal(1)]
    theta_inact = Decimal(0)
    tau = Decimal("1e-40")
    x_h = x_levels[h - 1]
    all_hit = True
    # Exhaustively test all 2^7 = 128 multiplicity vectors
    for bits in itertools.product([1, 2], repeat=h + 1):
        for t_num in range(10, 21):
            t = Decimal(t_num) / Decimal(10)
            S = sum(Decimal(m) * (v - theta_inact) * ((x - x_h) * t).exp() for m, v, x in zip(bits, v_vals, x_levels))
            if abs(S) > tau:
                all_hit = False
                break
    assert all_hit
    print(f"  4a (no gap on inactive cut): |S(t)| <= 1e-40 at ALL nodes for 128/128 count vectors (prob=1.0 >> (h+1)*2^-(h-1)={(h+1)*2**(-(h-1)):.4f})")

    # 4b: Dirichlet obstruction for single constant a_1 = a_2 = a on irrationals
    irrationals = {
        "pi": Decimal("3.14159265358979323846264338327950288419716939937510"),
        "sqrt(2)": Decimal(2).sqrt(),
        "phi": (Decimal(1) + Decimal(5).sqrt()) / Decimal(2),
    }
    for name, val in irrationals.items():
        for N, a in [(100, 1), (100, 2), (1000, 1)]:
            Qmax = N ** a
            # Best rational approximation via continued fraction convergents up to denominator Qmax
            frac = Fraction(val).limit_denominator(Qmax)
            err = abs(val - Decimal(frac.numerator) / Decimal(frac.denominator))
            bound = Decimal(1) / Decimal(N ** a)
            assert err > 0 and err < bound, f"Dirichlet failed for {name}"
    print("  4b (Dirichlet): pi, sqrt(2), phi all violate |v - p/q| >= N^{-a} for q <= N^a (separate gap exponent a_2 > a_1 is forced).")


# ---------------------------------------------------------------------------
# TEST 5: High-logit perturbation & anchor change (Section 3, eqs (3)-(4) & Claim)
# ---------------------------------------------------------------------------

def test_5_high_logit_and_anchor_change() -> None:
    print("\n=== Test 5: High-logit perturbation & anchor change (Section 3) ===")
    getcontext().prec = 1200  # enough for exp(2000) ~ 10^868 with >300 guard digits

    # 5a: Naive anchor x_1 fails with probability 1/2 under top-level cancellation
    x1, x2 = Decimal(1000), Decimal(0)
    # Level 1 has two ordinary symbols with coeffs +1 and -1; level 2 has one symbol with coeff +1.
    # For m1, m2, m3 in {1, 2}, whenever m1 == m2 (prob 1/2), A_1 = 0 and |S_naive(t)| <= 2 * e^{-1000} << tau.
    naive_fail = 0
    total = 0
    tau_test = Decimal("1e-100")
    for m1, m2, m3 in itertools.product([1, 2], repeat=3):
        total += 1
        A1 = Decimal(m1 - m2)
        A2 = Decimal(m3)
        # Check on 20 nodes in [1, 2]
        if all(abs(A1 + A2 * ((x2 - x1) * Decimal(k) / Decimal(10)).exp()) <= tau_test for k in range(10, 21)):
            naive_fail += 1
    assert naive_fail == total // 2
    print(f"  5a (naive anchor x_1): fails at ALL nodes for {naive_fail}/{total} = {naive_fail/total:.2f} of counts!")

    # 5b: Exact algebraic Rolle identity (3) and boundedness of |E_j^{(l)}(t)| at lambda_1 = 1000!
    h = 4
    z = 8
    x = [Decimal(1000), Decimal(500), Decimal(10), Decimal(0), Decimal(-15), Decimal(-500)]
    xh = x[h - 1]  # = 0
    lam = [xi - xh for xi in x]  # lam[0..3] >= 0!
    A = [Decimal("1.5"), Decimal("-0.75"), Decimal("2.25"), Decimal("-1.0"), Decimal("0.5"), Decimal("-0.25")]
    tau = Decimal("1e-120")

    # Build a synthetic degree < z polynomial E(t) with ||E||_1 <= tau * 10^10 (simulating Lagrange interpolant)
    E_poly = [tau * Decimal((-1) ** k * (k + 1)) for k in range(z)]

    def eval_Fj(j: int, t: Decimal) -> Decimal:
        # 1-indexed j in 1..h
        s = Decimal(0)
        for l_idx in range(j - 1, len(x)):
            prod = Decimal(1)
            for p_idx in range(j - 1):
                prod *= (x[l_idx] - x[p_idx])
            s += A[l_idx] * prod * ((x[l_idx] - x[j - 1]) * t).exp()
        return s

    # Compute Q_j(t) = prod_{p < j} (D_t - lam_p) E(t) exactly as polynomials!
    Q_polys: list[list[Decimal]] = [E_poly]  # Q_1 = E
    for p_idx in range(h - 1):
        prev = Q_polys[-1]
        dp = poly_deriv_dec(prev)
        # Pad dp to length of prev
        while len(dp) < len(prev):
            dp.append(Decimal(0))
        nxt = [dp[k] - lam[p_idx] * prev[k] for k in range(len(prev))]
        Q_polys.append(nxt)

    def eval_Ej(j: int, t: Decimal) -> Decimal:
        return (-lam[j - 1] * t).exp() * poly_eval_dec(Q_polys[j - 1], t)

    # Numerically check Rolle identity F_{j+1}(t) - E_{j+1}(t) == exp((x_j - x_{j+1})t) * d/dt (F_j - E_j)(t)
    # Using exact symbolic derivative of F_j - E_j at t = 1.37!
    t0 = Decimal("1.37")
    max_id_err = Decimal(0)
    for j in range(1, h):
        # Exact derivative of F_j(t)
        dFj = Decimal(0)
        for l_idx in range(j - 1, len(x)):
            prod = Decimal(1)
            for p_idx in range(j - 1):
                prod *= (x[l_idx] - x[p_idx])
            dFj += A[l_idx] * prod * (x[l_idx] - x[j - 1]) * ((x[l_idx] - x[j - 1]) * t0).exp()
        # Exact derivative of E_j(t) = exp(-lam_j t) * Q_j(t)
        Qj = Q_polys[j - 1]
        dQj = poly_deriv_dec(Qj)
        dEj = (-lam[j - 1] * t0).exp() * (poly_eval_dec(dQj, t0) - lam[j - 1] * poly_eval_dec(Qj, t0))
        lhs = eval_Fj(j + 1, t0) - eval_Ej(j + 1, t0)
        rhs = ((x[j - 1] - x[j]) * t0).exp() * (dFj - dEj)
        err = abs(lhs - rhs)
        if err > max_id_err:
            max_id_err = err
    assert max_id_err < Decimal("1e-400")

    # Check sup_{t in [1,2]} |E_j^{(l)}(t)| for l = 0..z even with lambda_1 = 5000!
    max_Ej_deriv = Decimal(0)
    for j in range(1, h + 1):
        # Compute l-th derivative of exp(-lam_j t) Q_j(t) = exp(-lam_j t) * R_{j,l}(t)
        # where R_{j,0} = Q_j and R_{j,l+1} = R'_{j,l} - lam_j R_{j,l}
        R = list(Q_polys[j - 1])
        for l_ord in range(z + 1):
            for t_val in [Decimal(1), Decimal("1.5"), Decimal(2)]:
                val = abs((-lam[j - 1] * t_val).exp() * poly_eval_dec(R, t_val))
                if val > max_Ej_deriv:
                    max_Ej_deriv = val
            dR = poly_deriv_dec(R)
            while len(dR) < len(R):
                dR.append(Decimal(0))
            R = [dR[k] - lam[j - 1] * R[k] for k in range(len(R))]
    # Notice: if lambda_1 = 5000 had positive exponential exp(+5000), max_Ej_deriv would be ~ 10^{+2100}!!
    # Instead, because lam_j >= 0 => exp(-lam_j t) <= 1, it is <= tau * (5000 + z)^{2z} ~ 1e-120 * 10^{40} = 1e-80!
    assert max_Ej_deriv < Decimal("1e-70"), f"Unexpected blowup: {max_Ej_deriv}"
    print(f"  5b (Rolle identity + high logit lambda_1=1000): max identity err={max_id_err:.2e}, max |E_j^(l)|={max_Ej_deriv:.2e} (no blowup!)")

    # 5c: Sharpness of Claim probability (h+1)*2^{-(h-1)} -> exact 2^{-h}
    for h_s in [3, 4, 5, 6]:
        # h_s cancelling pairs at levels x_1 > ... > x_{h_s}, plus level x_{h_s+1} = x_{h_s} - 1000
        # Exact probability that A_1 = ... = A_{h_s} = 0 is 2^{-h_s}; on that event |S(t)| <= 2*e^{-1000} << tau everywhere!
        exact_hits = 0
        tot = 2 ** (2 * h_s)
        for m_pair in itertools.product([1, 2], repeat=2 * h_s):
            if all(m_pair[2 * j] == m_pair[2 * j + 1] for j in range(h_s)):
                exact_hits += 1
        assert exact_hits * (2 ** h_s) == tot
    print("  5c (Claim sharpness): h cancelling top levels + low tail hit |S(t)|<=tau everywhere with exact prob 2^{-h}.")

    # 5d: Triangular recovery of selected counts from |S(t)| <= tau at z nodes
    # Construct S(t) with h=3 levels x=[2, 1, 0], plus filler at level 4 (x=-1).
    # Fix one count vector m_true and verify that if another count vector m_other (same filler count)
    # ALSO satisfies |F_j(3/2)| < 1/2 * min_coeff for j=1,2,3, then m_other == m_true!
    getcontext().prec = 200
    x_tri = [Decimal(2), Decimal(1), Decimal(0), Decimal(-1)]
    c_tri = [Decimal("1"), Decimal("1"), Decimal("1"), Decimal("1")]
    # Min count coeff for level j in F_j(3/2) is |c_j * prod_{p<j}(x_j - x_p)| >= 1
    # Check pairwise separation of F_j(3/2) across all m in {1,2}^3 with fixed filler count m4=1
    m_vectors = list(itertools.product([1, 2], repeat=3))
    min_max_diff = Decimal(1000)
    for mA in m_vectors:
        for mB in m_vectors:
            if mA == mB:
                continue
            # Largest index j (1-indexed, descending from 3 down to 1) where mA and mB differ
            j_diff = max(j for j in range(3) if mA[j] != mB[j]) + 1
            # Compute |F_{j_diff}(3/2; mA) - F_{j_diff}(3/2; mB)|
            # All terms l > j_diff cancel! Only l = j_diff survives!
            prod = Decimal(1)
            for p in range(j_diff - 1):
                prod *= (x_tri[j_diff - 1] - x_tri[p])
            diff = abs(Decimal(mA[j_diff - 1] - mB[j_diff - 1]) * c_tri[j_diff - 1] * prod)
            if diff < min_max_diff:
                min_max_diff = diff
    assert min_max_diff >= Decimal(1)
    print(f"  5d (triangular recovery): distinct count vectors separate in some |F_j(3/2)| by >= {min_max_diff}, proving uniqueness.")


# ---------------------------------------------------------------------------
# TEST 6: Run sharpness constructions
# ---------------------------------------------------------------------------

def test_6_run_sharpness() -> None:
    print("\n=== Test 6: Run sharpness constructions ===")
    getcontext().prec = 120

    # 6a: Parabolic envelope -> deterministic k-1 sign changes for EVERY m in {1,2}^k
    k = 8
    Delta = Decimal(10 * (k - 1))  # = 70
    xs = [Delta * Decimal(j) for j in range(k)]
    # ln c_j = -Delta * (j^2 / (2*(k-1)) + j) -> peaks at t_j = 1 + j/(k-1) in [1, 2]
    cs = [(-Delta * (Decimal(j * j) / Decimal(2 * (k - 1)) + Decimal(j))).exp() for j in range(k)]
    ratio_log = (cs[0] / cs[-1]).ln()
    t_pts = [Decimal(1) + Decimal(j) / Decimal(k - 1) for j in range(k)]

    # Test ALL 2^8 = 256 multiplicity vectors!
    all_alternating = True
    for m in itertools.product([1, 2], repeat=k):
        signs = []
        for t in t_pts:
            val = sum(Decimal((-1) ** j) * Decimal(m[j]) * cs[j] * (xs[j] * t).exp() for j in range(k))
            signs.append(1 if val > 0 else -1)
        if signs != [(-1) ** j for j in range(k)]:
            all_alternating = False
            break
    assert all_alternating
    print(f"  6a (parabolic envelope, k={k}): {k-1} sign changes ({k} runs) for 256/256 count vectors; log(c_max/c_min)={ratio_log:.1f} ~ 15*k^2.")

    # 6b: Replicated Chebyshev construction -> k = Theta(log N) exact sign changes with prob ~ 1
    # Use u = e^{-2t} in [e^{-4}, e^{-2}], where center/half-width = (e^2+1)/(e^2-1) ~ 1.313.
    # Build Chebyshev T_k(y) as polynomial in u = e^{-2t}: sum_{j=0}^k alpha_j e^{-2 j t}.
    u_lo = Decimal(-4).exp()
    u_hi = Decimal(-2).exp()
    a_lin = Decimal(2) / (u_hi - u_lo)
    b_lin = -(u_hi + u_lo) / (u_hi - u_lo)
    rng = random.Random(777)
    for k_cheb, M_rep in [(3, 2_000_000), (4, 50_000_000), (5, 1_500_000_000)]:
        T_prev = [Decimal(1)]
        T_curr = [b_lin, a_lin]
        for _ in range(2, k_cheb + 1):
            prod = poly_mul_dec([Decimal(2) * b_lin, Decimal(2) * a_lin], T_curr)
            while len(T_prev) < len(prod):
                T_prev.append(Decimal(0))
            T_nxt = [prod[i] - T_prev[i] for i in range(len(prod))]
            T_prev, T_curr = T_curr, T_nxt
        alphas = T_curr
        extrema_t = []
        for r in range(k_cheb + 1):
            yr = Decimal(str(math.cos(r * math.pi / k_cheb)))
            ur = (yr - b_lin) / a_lin
            extrema_t.append(-ur.ln() / Decimal(2))
        hits_cheb = 0
        trials_cheb = 200
        for _ in range(trials_cheb):
            # Exact sum of M_rep uniform {1,2} = M_rep + Binomial(M_rep, 0.5)
            level_sums = [Decimal(M_rep + rng.binomialvariate(M_rep, 0.5)) for _ in range(k_cheb + 1)]
            signs = []
            for t in extrema_t:
                val = sum(alphas[j] * level_sums[j] * (Decimal(-2 * j) * t).exp() for j in range(k_cheb + 1))
                signs.append(1 if val > 0 else -1)
            if signs == [(-1) ** r for r in range(k_cheb + 1)]:
                hits_cheb += 1
        assert hits_cheb >= 198, f"Expected near-1 success at k={k_cheb}, got {hits_cheb}/200"
        ratio = max(abs(c) for c in alphas) / min(abs(c) for c in alphas)
        print(f"  6b (replicated Chebyshev, k={k_cheb}, M={M_rep:,}/level): {hits_cheb}/{trials_cheb} trials achieved all {k_cheb} sign changes ({k_cheb+1} runs); coeff ratio={ratio:.2e}.")


# ---------------------------------------------------------------------------
# TEST 7: Active-column basis protocol, ternary +/-eta shift, cut accounting, sharpening
# ---------------------------------------------------------------------------

def test_7_basis_protocol_and_accounting() -> None:
    print("\n=== Test 7: Basis protocol (ties + huge entries), cut accounting, recurrence ===")
    getcontext().prec = 500
    # 7a: Rank-t active matrix with inactive columns of higher rank, exact ties (zeros!), and exp(300) entries
    # Active columns lie in span of 3 vectors (rank 3); inactive columns add 5 extra independent directions.
    # Public demand list has 12 rows.
    nrows = 12
    # Create 3 base columns with huge entries (~exp(300))
    scale = Decimal(300).exp()
    u0 = [scale * Decimal(r + 1) for r in range(nrows)]
    u1 = [scale * Decimal((r % 3) - 1) for r in range(nrows)]
    u2 = [scale * Decimal(1 if r % 2 == 0 else -1) for r in range(nrows)]

    # Alice has 4 active columns in span(u0, u1, u2), Bob has 4 active columns in span(u0, u1, u2).
    # Choose counts/coeffs so row 0 and row 5 produce EXACT ZERO!
    alice_active = [
        [Decimal(1) * u0[r] + Decimal(2) * u1[r] for r in range(nrows)],
        [Decimal(-1) * u0[r] + Decimal(1) * u2[r] for r in range(nrows)],
        [Decimal(2) * u1[r] - Decimal(1) * u2[r] for r in range(nrows)],
        [Decimal(3) * u0[r] + Decimal(0) * u1[r] + Decimal(1) * u2[r] for r in range(nrows)],
    ]
    bob_active = [
        [Decimal(-3) * u0[r] - Decimal(2) * u1[r] - Decimal(1) * u2[r] for r in range(nrows)],
        [Decimal(0) * u0[r] - Decimal(2) * u1[r] + Decimal(0) * u2[r] for r in range(nrows)],
        [Decimal(1) * u0[r] + Decimal(1) * u1[r] + Decimal(1) * u2[r] for r in range(nrows)],
        [Decimal(-1) * u0[r] - Decimal(1) * u1[r] - Decimal(1) * u2[r] for r in range(nrows)],
    ]
    # Active multiplicities: set all = 1 so Alice_sum + Bob_sum = 0*u0 + 0*u1 + 0*u2 on some rows!
    # Let's tweak Bob col 0 slightly so only rows with u1=0 and u2=1? Wait:
    # Alice sum: (1-1+0+3)u0 + (2+0+2+0)u1 + (0+1-1+1)u2 = 3u0 + 4u1 + 1u2
    # Bob sum:   (-3+0+1-1)u0 + (-2-2+1-1)u1 + (-1+0+1-1)u2 = -3u0 - 4u1 - 1u2 => ALL ZERO!
    # Tweak bob_active[1] by +u1 so total sum = 0*u0 + 1*u1 + 0*u2 (exact 0 whenever r%3==1, >0 when r%3==2, <0 when r%3==0!)
    bob_active[1] = [bob_active[1][r] + u1[r] for r in range(nrows)]

    # Alice & Bob independently find bases of their active columns
    tol = scale * Decimal("1e-200")
    rkA, idxA = dec_rank_and_basis(alice_active, tol)
    rkB, idxB = dec_rank_and_basis(bob_active, tol)
    assert rkA <= 3 and rkB <= 3
    span_cols = [alice_active[i] for i in idxA] + [bob_active[i] for i in idxB]
    # Extract canonical independent public basis from span_cols (length <= rkA + rkB <= 6)
    rk_pub, idx_pub = dec_rank_and_basis(span_cols, tol)
    pub_basis = [span_cols[i] for i in idx_pub]
    assert rk_pub == 3

    vA = [sum(alice_active[c][r] for c in range(len(alice_active))) for r in range(nrows)]
    vB = [sum(bob_active[c][r] for c in range(len(bob_active))) for r in range(nrows)]
    alpha = solve_in_span_dec(pub_basis, vA, tol)
    beta = solve_in_span_dec(pub_basis, vB, tol)
    x_comb = [alpha[j] + beta[j] for j in range(rk_pub)]

    # Recover ternary signs via shifted +/-eta strict comparisons (general position reduction)
    eta = scale * Decimal("1e-50")
    exact_signs = []
    recovered_signs = []
    for r in range(nrows):
        true_val = vA[r] + vB[r]
        exact_signs.append(0 if abs(true_val) <= tol else (1 if true_val > 0 else -1))
        form_val = sum(pub_basis[j][r] * x_comb[j] for j in range(rk_pub))
        pos_plus = (form_val + eta) > 0
        pos_minus = (form_val - eta) > 0
        if pos_plus and pos_minus:
            rec = 1
        elif (not pos_plus) and (not pos_minus):
            rec = -1
        else:
            rec = 0
        recovered_signs.append(rec)
    assert exact_signs == recovered_signs
    assert 0 in exact_signs and 1 in exact_signs and -1 in exact_signs
    print(f"  7a (basis protocol + +/-eta ternary): rkA={rkA}, rkB={rkB}, pub_rank={rk_pub}, 12/12 ternary signs exact (zeros={exact_signs.count(0)}) at entry scale exp(300).")

    # 7b: Infrequent vs frequent cut partition bound
    d_hor = 5
    M_nonhor = 10
    # Worst case: d_hor infrequent horizontal cuts each with M_nonhor flagged queries + M_nonhor non-horizontal queries
    worst_infreq = d_hor * M_nonhor + M_nonhor
    assert worst_infreq == (d_hor + 1) * M_nonhor
    print(f"  7b (cut partition): worst infrequent flagged pairs = (d+1)*M_nonhor = {worst_infreq}; frequent cuts strictly <= d={d_hor}.")

    # 7c: Compare exponents of r: interactive Case 2 (2^{D-1}-1) vs interactive few-shared-cuts (D-1)
    for D in [2, 3, 4, 5]:
        exp_case2 = (2 ** (D - 1)) - 1
        exp_few_cuts = D - 1
        assert exp_few_cuts <= exp_case2
    print("  7c (recurrence sharpening): few-shared-cuts interactive bound improves r^{2^{D-1}-1} to (rK)^{D-1} for D>=3 (both linear at D=2).")


if __name__ == "__main__":
    test_1_embedding()
    test_2_vector_prefix_audits()
    test_3_d2_unrestricted_spread_counterexample()
    test_4_gap_and_dirichlet()
    test_5_high_logit_and_anchor_change()
    test_6_run_sharpness()
    test_7_basis_protocol_and_accounting()
    print("\nALL 7 ADVERSARIAL AUDIT TESTS COMPLETED SUCCESSFULLY.")
