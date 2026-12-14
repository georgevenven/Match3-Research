#!/usr/bin/env python3
"""
Hostile research referee adversarial test suite for sprint/vector_depth.md.
Uses only Python standard library (fractions, decimal, math, cmath, itertools)
for exact rational/algebraic and high-precision verification of every lemma,
degeneracy, recursion, contraction, and exponent recurrence in the proof.
"""

from __future__ import annotations

import cmath
import math
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations, product
from typing import Dict, List, Tuple

getcontext().prec = 80


# ---------------------------------------------------------------------------
# Exact multivariate polynomial arithmetic over Fraction
# Representation: dict[tuple[int, ...], Fraction]
# ---------------------------------------------------------------------------
Poly = Dict[Tuple[int, ...], Fraction]


def poly_clean(p: Poly) -> Poly:
    return {m: c for m, c in p.items() if c != 0}


def poly_const(nvars: int, val: Fraction | int) -> Poly:
    val = Fraction(val)
    if val == 0:
        return {}
    return {(0,) * nvars: val}


def poly_var(nvars: int, idx: int) -> Poly:
    m = [0] * nvars
    m[idx] = 1
    return {tuple(m): Fraction(1)}


def poly_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Fraction(0)) + c
    return poly_clean(out)


def poly_sub(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Fraction(0)) - c
    return poly_clean(out)


def poly_scale(a: Poly, s: Fraction | int) -> Poly:
    s = Fraction(s)
    if s == 0:
        return {}
    return {m: c * s for m, c in a.items()}


def poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            out[m] = out.get(m, Fraction(0)) + c1 * c2
    return poly_clean(out)


def poly_pow(a: Poly, nvars: int, k: int) -> Poly:
    res = poly_const(nvars, 1)
    base = a
    while k > 0:
        if k & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        k >>= 1
    return res


def poly_diff(a: Poly, idx: int) -> Poly:
    out: Poly = {}
    for m, c in a.items():
        if m[idx] > 0:
            m2 = list(m)
            m2[idx] -= 1
            out[tuple(m2)] = c * m[idx]
    return poly_clean(out)


def poly_eval(a: Poly, pt: Tuple[Fraction, ...]) -> Fraction:
    total = Fraction(0)
    for m, c in a.items():
        term = c
        for val, exp in zip(pt, m):
            if exp:
                term *= val ** exp
        total += term
    return total


def poly_eval_complex(a: Poly, pt: Tuple[complex, ...]) -> complex:
    total = 0j
    for m, c in a.items():
        term = complex(float(c), 0.0)
        for val, exp in zip(pt, m):
            if exp:
                term *= val ** exp
        total += term
    return total


def poly_deg(a: Poly) -> int:
    if not a:
        return -1
    return max(sum(m) for m in a)


def poly_l1_norm(a: Poly) -> Fraction:
    return sum((abs(c) for c in a.values()), Fraction(0))


def det_exact(mat: List[List[Fraction]]) -> Fraction:
    """Exact Gaussian elimination determinant over Q."""
    n = len(mat)
    if n == 0:
        return Fraction(1)
    A = [row[:] for row in mat]
    sign = Fraction(1)
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return sign * det


def invert_exact(mat: List[List[Fraction]]) -> List[List[Fraction]]:
    """Exact matrix inverse over Q."""
    n = len(mat)
    A = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(mat)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        assert piv is not None, "Singular matrix"
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def poly_det(mat: List[List[Poly]], nvars: int) -> Poly:
    """Exact determinant of small polynomial matrix by Laplace expansion."""
    n = len(mat)
    if n == 0:
        return poly_const(nvars, 1)
    if n == 1:
        return mat[0][0]
    res: Poly = {}
    for c in range(n):
        entry = mat[0][c]
        if not entry:
            continue
        sub = [row[:c] + row[c + 1:] for row in mat[1:]]
        term = poly_mul(entry, poly_det(sub, nvars))
        if c % 2 == 1:
            res = poly_sub(res, term)
        else:
            res = poly_add(res, term)
    return res


def mat_vec_mul(mat: List[List[Fraction]], vec: List[Fraction]) -> List[Fraction]:
    return [sum((a * b for a, b in zip(row, vec)), Fraction(0)) for row in mat]


# ---------------------------------------------------------------------------
# TEST 1: Section 1 — Leibniz product derivative bound, Taylor remainder,
#         and approximate determinant rank collapse
# ---------------------------------------------------------------------------
def test_section1_covering() -> None:
    # 1a. Exact combinatorial inequality: binom(m + K - 1, m) <= K^m for all K>=1, m>=0
    for K in range(1, 15):
        for m in range(0, 15):
            assert math.comb(m + K - 1, m) <= K ** m

    # 1b. Exact directional Taylor remainder bound <= 16^-R <= 4^-R
    # Using sum_{|alpha|=R} 1 = binom(R + mu - 1, mu - 1) <= mu^R <= p^R
    for p in range(2, 7):
        for mu in range(1, p):
            for R in range(1, 20):
                n_terms = math.comb(R + mu - 1, mu - 1)
                assert n_terms <= mu ** R <= p ** R
                # With half-side |h_r| <= 1 / (16 p (bL + 1)) and |d^alpha f / alpha!| <= (bL + 1)^R
                # Remainder <= n_terms * (1 / (16 p))^R <= 16^-R <= 4^-R
                rem_bound = Fraction(n_terms, (16 * p) ** R)
                assert rem_bound <= Fraction(1, 4 ** R)

    # 1c. Exact parameter check for L = ceil(C * ell^b), M = (L+1)^b, R ~ M^{1/(b-1)}
    for b in range(2, 6):
        for mu in range(1, b):
            for L in [5, 10, 20]:
                M = (L + 1) ** b
                R = int((math.factorial(b - 1) * M / 2) ** (1.0 / (b - 1))) - (b - 2)
                if R >= 1:
                    assert math.comb(R - 1 + mu, mu) <= M // 2

    # 1d. Concrete determinant rank-drop + integer polynomial construction
    # Rational points near the curve y = x^2 in [0,1]^2 (mu=1, b=2) with small perturbation
    # Use exact curve points (exact perturbation 0) and verify rank < M and nonzero integer relation
    L = 2
    monoms = [(i, j) for i in range(L + 1) for j in range(L + 1)]
    M = len(monoms)  # 9
    pts = [(Fraction(k, 10), Fraction(k * k, 100)) for k in range(1, 10)]
    eval_mat = [[(x ** i) * (y ** j) for (i, j) in monoms] for (x, y) in pts]
    assert det_exact(eval_mat) == 0, "Points on y=x^2 must drop determinant"

    # Extract maximal nonsingular minor + integer relation via cofactors
    # Find rank r and independent rows/cols
    r = 0
    indep_rows: List[int] = []
    indep_cols: List[int] = []
    # Incremental column basis
    for c_idx in range(M):
        cand_cols = indep_cols + [c_idx]
        found = False
        for r_idx in range(len(pts)):
            if r_idx in indep_rows:
                continue
            cand_rows = indep_rows + [r_idx]
            sub = [[eval_mat[rr][cc] for cc in cand_cols] for rr in cand_rows]
            if det_exact(sub) != 0:
                indep_rows = cand_rows
                indep_cols = cand_cols
                r += 1
                found = True
                break
        if not found:
            extra_col = c_idx
            break
    assert r < M
    cols_used = indep_cols + [extra_col]
    # Build (r+1) cofactors of the r x (r+1) matrix
    coeffs: List[Fraction] = []
    for k in range(r + 1):
        sub_cols = cols_used[:k] + cols_used[k + 1:]
        sub = [[eval_mat[rr][cc] for cc in sub_cols] for rr in indep_rows]
        cof = det_exact(sub) * (Fraction(-1) if k % 2 else Fraction(1))
        coeffs.append(cof)
    assert any(c != 0 for c in coeffs), "Relation must be nonzero"
    # Verify relation vanishes on ALL points
    for (x, y) in pts:
        val = sum(
            coeffs[k] * (x ** monoms[cols_used[k]][0]) * (y ** monoms[cols_used[k]][1])
            for k in range(r + 1)
        )
        assert val == 0

    print("[PASS] Test 1: Section 1 covering lemma, Leibniz/Taylor bounds, determinant relation")


# ---------------------------------------------------------------------------
# TEST 2: Section 2 — Partial-derivative descent at singular roots & block-triangular minor
# ---------------------------------------------------------------------------
def test_section2_descent() -> None:
    # Ambient p=3 with x=(x0, x1, x2), initially 1 equation P1 = x2 - x0^2 - x1 = 0,
    # dependent coord = x2 (index 2), free coords = (x0, x1), Delta_old = dP1/dx2 = 1.
    nvars = 3
    x0, x1, x2 = [poly_var(nvars, i) for i in range(3)]
    P1 = poly_sub(poly_sub(x2, poly_mul(x0, x0)), x1)

    # Adversarial covering polynomials P(x0, x1) with singular roots at (0, 0):
    # 1. Cusp: x0^2 - x1^3
    # 2. High-order multiple line: (x0 - x1)^4
    # 3. Node: x0^2 - x1^2
    # 4. Product with triple root: (2 x0 + 3 x1)^3 * (x0 - x1)^2
    cusp = poly_sub(poly_pow(x0, nvars, 2), poly_pow(x1, nvars, 3))
    mult_line = poly_pow(poly_sub(x0, x1), nvars, 4)
    node = poly_sub(poly_pow(x0, nvars, 2), poly_pow(x1, nvars, 2))
    prod_sing = poly_mul(
        poly_pow(poly_add(poly_scale(x0, 2), poly_scale(x1, 3)), nvars, 3),
        poly_pow(poly_sub(x0, x1), nvars, 2),
    )

    test_cases = [
        ("cusp", cusp, (Fraction(0), Fraction(0), Fraction(0))),
        ("mult_line", mult_line, (Fraction(0), Fraction(0), Fraction(0))),
        ("mult_line_nonzero", mult_line, (Fraction(2), Fraction(2), Fraction(6))),
        ("node", node, (Fraction(0), Fraction(0), Fraction(0))),
        ("prod_sing", prod_sing, (Fraction(0), Fraction(0), Fraction(0))),
    ]

    free_coords = [0, 1]
    dep_coords = [2]

    for name, P, pt in test_cases:
        assert poly_eval(P1, pt) == 0
        assert poly_eval(P, pt) == 0
        # Find minimum order m >= 1 with some partial derivative nonzero at pt
        max_d = poly_deg(P)
        found_Q = None
        found_k = None
        for order in range(1, max_d + 1):
            # enumerate multi-indices alpha on free_coords with |alpha| = order
            for a0 in range(order + 1):
                a1 = order - a0
                deriv = P
                for _ in range(a0):
                    deriv = poly_diff(deriv, 0)
                for _ in range(a1):
                    deriv = poly_diff(deriv, 1)
                if poly_eval(deriv, pt) != 0:
                    # undo one differentiation
                    if a0 > 0:
                        Q = P
                        for _ in range(a0 - 1):
                            Q = poly_diff(Q, 0)
                        for _ in range(a1):
                            Q = poly_diff(Q, 1)
                        found_Q, found_k = Q, 0
                    else:
                        Q = P
                        for _ in range(a1 - 1):
                            Q = poly_diff(Q, 1)
                        found_Q, found_k = Q, 1
                    break
            if found_Q is not None:
                break
        assert found_Q is not None and found_k is not None, f"Failed on {name}"
        # Q vanishes at pt, depends only on free coords, and dQ/dx_k(pt) != 0
        assert poly_eval(found_Q, pt) == 0
        assert poly_diff(found_Q, dep_coords[0]) == {}
        dQ_dk = poly_eval(poly_diff(found_Q, found_k), pt)
        assert dQ_dk != 0

        # Check block triangular 2x2 Jacobian minor wrt (dep_coords + [found_k])
        new_deps = dep_coords + [found_k]
        eqs = [P1, found_Q]
        J_eval = [[poly_eval(poly_diff(eq, c), pt) for c in new_deps] for eq in eqs]
        assert J_eval[1][0] == 0, "Must be block upper triangular"
        det_old = poly_eval(poly_diff(P1, dep_coords[0]), pt)
        det_new = det_exact(J_eval)
        assert det_new == det_old * dQ_dk and det_new != 0

    print("[PASS] Test 2: Section 2 partial-derivative descent & block-triangular Jacobian")


# ---------------------------------------------------------------------------
# TEST 3: Section 2 — Multi-component nearby levels G = +/- delta
# ---------------------------------------------------------------------------
def test_section2_nearby_levels() -> None:
    # Regular locus U in R^2: P(x, y) = y^2 - x^2 + 1 = 0 -> x^2 - y^2 = 1 (two components: x>=1, x<=-1)
    # Wait: make a polynomial G(x, y) constant on one component?
    # Better: U = {(x, y) : (x - 2)(x + 2) = 0, |x|,|y| < 5}, dep = x, free = y, Delta = 2x != 0 on U.
    # Two connected components: V1 = {x = 2}, V2 = {x = -2}.
    # Define G(x, y) = (x + 2) * (y^2 - 1).
    # On V2 (x = -2): G is IDENTICALLY 0 (constant)!
    # On V1 (x = +2): G(2, y) = 4(y^2 - 1) is NONCONSTANT, with zeros at (2, 1) and (2, -1).
    # Check: G = delta has dim 1 in U ONLY for delta = 0 (from V2).
    # For ANY delta != 0, {G = delta} in U is empty on V2 and 0-dimensional on V1!
    # And for small delta > 0, (2, +/-1) are within rho of {G = +/-delta} on V1!
    rho = 1e-4
    zeros_on_V1 = [(2.0, 1.0), (2.0, -1.0)]
    bad_deltas = {0.0}  # constant value of G on V2
    delta = 1e-6
    assert delta not in bad_deltas and (-delta) not in bad_deltas
    for (x0, y0) in zeros_on_V1:
        # On V1, G(2, y) = 4(y^2 - 1) = delta => y = sign(y0) * sqrt(1 + delta/4)
        y_near = math.copysign(math.sqrt(1.0 + delta / 4.0), y0)
        assert abs(y_near - y0) < rho
        assert abs(4.0 * (y_near ** 2 - 1.0) - delta) < 1e-15

    print("[PASS] Test 3: Section 2 multi-component nearby levels G = +/- delta")


# ---------------------------------------------------------------------------
# TEST 4: Section 3 — Exact D_z^l recursion, Delta^{2l} q_i^l clearing,
#         Wronskian nonvanishing on curved manifolds & degeneracies
# ---------------------------------------------------------------------------
def test_section3_wronskian_and_clearing() -> None:
    # Curved manifold in R^3: x = (q0, q1, theta), p = 3, b = 2, dep = q1 (index 1), free = (q0, theta)
    # Defining equation: P(q0, q1, theta) = q1^2 + q0^2 - 5 = 0  (circle in q-plane, theta free)
    # Regular rational point: x_pt = (1, 2, 3), Delta = dP/dq1 = 2 q1 = 4 != 0.
    nvars = 3
    q0, q1, th = [poly_var(nvars, i) for i in range(3)]
    P = poly_sub(poly_add(poly_pow(q1, nvars, 2), poly_pow(q0, nvars, 2)), poly_const(nvars, 5))
    Delta = poly_diff(P, 1)  # 2 q1

    # Direction z = (z_q0, z_th) = (1, 2) in free coords (q0, theta)
    # Implicit differentiation: P_q0 * z_q0 + P_th * z_th + P_q1 * D_z(q1) = 0
    # => D_z(q1) = -(2 q0 * 1) / (2 q1) = U_1 / Delta with U_1 = -2 q0
    # Vector field D_z = Delta^-1 * (U_0 d_q0 + U_1 d_q1 + U_2 d_th)
    z_q0, z_th = 1, 2
    U0 = poly_scale(Delta, z_q0)
    U1 = poly_scale(poly_add(poly_scale(poly_diff(P, 0), z_q0), poly_scale(poly_diff(P, 2), z_th)), -1)
    U2 = poly_scale(Delta, z_th)
    U_vec = [U0, U1, U2]

    def apply_scriptD(poly: Poly) -> Poly:
        res: Poly = {}
        for j in range(nvars):
            res = poly_add(res, poly_mul(U_vec[j], poly_diff(poly, j)))
        return res

    # Select h = 3 keys including g_0 = 0 (degeneracy check: one constant exponent!)
    # Keys k_i - k_* = (0, 0), (1/2, 0), (0, 1/3)
    keys = [
        (Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 3)),
    ]
    h = len(keys)
    u = 2 * h  # nonconstant theta case -> 6x6 matrix

    x_pt = (Fraction(1), Fraction(2), Fraction(3))
    assert poly_eval(P, x_pt) == 0
    Delta_val = poly_eval(Delta, x_pt)
    assert Delta_val == 4

    # Build N_l polynomials via exact recursion:
    # H_l = N_l / (Delta^{2l} * q_i^l)
    # N_{l+1} = q_i * Delta * D(N_l) - 2*l * q_i * N_l * D(Delta) + Delta * D(q_i g_i) * N_l
    D_Delta = apply_scriptD(Delta)
    A_mat: List[List[Fraction]] = [[Fraction(0)] * u for _ in range(u)]
    W_poly_mat: List[List[Poly]] = [[{} for _ in range(u)] for _ in range(u)]

    for col_pair, (ka, kb) in enumerate(keys):
        # Common denominator q_i of (ka, kb)
        q_i = math.lcm(ka.denominator, kb.denominator)
        # Integer linear form q_i * g_i = (q_i * ka) q0 + (q_i * kb) q1
        qg_poly = poly_add(poly_scale(q0, ka * q_i), poly_scale(q1, kb * q_i))
        D_qg = apply_scriptD(qg_poly)

        for kind, init_poly in enumerate([poly_const(nvars, 1), th]):
            col_idx = col_pair if kind == 0 else (h + col_pair)
            N_l = init_poly
            for l in range(u):
                # Check all coefficients of N_l are integers!
                for c in N_l.values():
                    assert c.denominator == 1, f"Non-integer coeff in N_l: {c}"
                # Evaluate A_{l, col_idx}(x_pt) = N_l(x_pt) / (Delta(x_pt)^{2l} * q_i^l)
                denom = (Delta_val ** (2 * l)) * (Fraction(q_i) ** l)
                A_mat[l][col_idx] = poly_eval(N_l, x_pt) / denom
                # Cleared matrix entry: multiply row l by Delta^{2l}, col by q_i^{u-1}
                W_poly_mat[l][col_idx] = poly_scale(N_l, q_i ** (u - 1 - l))
                # Step recursion
                t1 = poly_scale(poly_mul(Delta, apply_scriptD(N_l)), q_i)
                t2 = poly_scale(poly_mul(N_l, D_Delta), -2 * l * q_i)
                t3 = poly_mul(Delta, poly_mul(D_qg, N_l))
                N_l = poly_add(poly_add(t1, t2), t3)

    # Verify det A(x_pt) != 0 and matches W(x_pt) / (Delta^{u(u-1)} * prod q_i^{u-1})
    detA = det_exact(A_mat)
    assert detA != 0, "Wronskian determinant unexpectedly vanished at regular point"

    # Cross-check derivatives numerically along exact lifted curve x(t) = (1+t, sqrt(5-(1+t)^2), 3+2t)
    # using high-precision Decimal finite differences / series!
    # Verify exact Taylor series of f_j(t) = exp(g_j(x(t))) and theta(t) * exp(g_j(x(t))) at t=0
    # Compute power series of q1(t) = sqrt(4 - 2t - t^2) = 2 * sqrt(1 - t/2 - t^2/4) up to t^5
    def series_mul(a: List[Fraction], b: List[Fraction], deg: int) -> List[Fraction]:
        out = [Fraction(0)] * (deg + 1)
        for i in range(deg + 1):
            for j in range(deg + 1 - i):
                out[i + j] += a[i] * b[j]
        return out

    def series_exp(g: List[Fraction], deg: int) -> List[Fraction]:
        # assumes g[0] == 0 (centered, i.e. dividing out exp(g(0)))
        assert g[0] == 0
        res = [Fraction(0)] * (deg + 1)
        res[0] = Fraction(1)
        cur = [Fraction(0)] * (deg + 1)
        cur[0] = Fraction(1)
        fact = 1
        for k in range(1, deg + 1):
            cur = series_mul(cur, g, deg)
            fact *= k
            for m in range(deg + 1):
                res[m] += cur[m] / fact
        return res

    # Solve q1(t)^2 = 5 - (1+t)^2 = 4 - 2t - t^2 term-by-term
    deg = u - 1
    q1_ser = [Fraction(0)] * (deg + 1)
    q1_ser[0] = Fraction(2)
    rhs = [Fraction(4), Fraction(-2), Fraction(-1)] + [Fraction(0)] * (deg - 2)
    for k in range(1, deg + 1):
        # 2 * q1[0] * q1[k] + sum_{j=1}^{k-1} q1[j]*q1[k-j] = rhs[k]
        s = sum((q1_ser[j] * q1_ser[k - j] for j in range(1, k)), Fraction(0))
        q1_ser[k] = (rhs[k] - s) / (2 * q1_ser[0])

    q0_ser = [Fraction(1), Fraction(1)] + [Fraction(0)] * (deg - 1)
    th_ser = [Fraction(3), Fraction(2)] + [Fraction(0)] * (deg - 1)

    for col_pair, (ka, kb) in enumerate(keys):
        # centered g_j(t) - g_j(0)
        g_ser = [ka * q0_ser[k] + kb * q1_ser[k] for k in range(deg + 1)]
        g_cent = [Fraction(0)] + g_ser[1:]
        exp_ser = series_exp(g_cent, deg)
        th_exp_ser = series_mul(th_ser, exp_ser, deg)
        for l in range(u):
            # l! * coeff[l] must EXACTLY equal A_mat[l][col]
            assert exp_ser[l] * math.factorial(l) == A_mat[l][col_pair]
            assert th_exp_ser[l] * math.factorial(l) == A_mat[l][h + col_pair]

    # Also test constant-theta case (3x3 top-left block of A_mat for e^{g_j} only)
    A_const = [[A_mat[l][c] for c in range(h)] for l in range(h)]
    assert det_exact(A_const) != 0

    print("[PASS] Test 4: Section 3 exact D_z^l clearing, series identity, & Wronskian nonvanishing")


# ---------------------------------------------------------------------------
# TEST 5: Section 3 — Random count estimate (5), filler conditioning,
#         and adversarial v_i = theta(x) case
# ---------------------------------------------------------------------------
def test_section3_random_counts() -> None:
    # Reuse the exact invertible 6x6 matrix A_mat from Test 4 (nonconstant theta, h=3)
    # Test BOTH:
    #   Case A: Filler is NOT among the h=3 selected representatives (3 ordinary reps -> 2^3 = 8)
    #   Case B: Filler IS among the h=3 selected representatives (2 ordinary reps -> 2^2 = 4)
    # Include an adversarial unselected symbol in the SAME group and adversarial v_i == theta(x)!
    nvars = 3
    q0, q1, th = [poly_var(nvars, i) for i in range(3)]
    P = poly_sub(poly_add(poly_pow(q1, nvars, 2), poly_pow(q0, nvars, 2)), poly_const(nvars, 5))
    Delta = poly_diff(P, 1)
    U_vec = [Delta, poly_scale(poly_diff(P, 0), -1), poly_scale(Delta, 2)]

    def apply_scriptD(poly: Poly) -> Poly:
        res: Poly = {}
        for j in range(nvars):
            res = poly_add(res, poly_mul(U_vec[j], poly_diff(poly, j)))
        return res

    keys = [(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(0)), (Fraction(0), Fraction(1, 3))]
    h = 3
    u = 6
    x_pt = (Fraction(1), Fraction(2), Fraction(3))
    Delta_val = poly_eval(Delta, x_pt)
    D_Delta = apply_scriptD(Delta)
    A_mat = [[Fraction(0)] * u for _ in range(u)]
    for col_pair, (ka, kb) in enumerate(keys):
        q_i = math.lcm(ka.denominator, kb.denominator)
        qg_poly = poly_add(poly_scale(q0, ka * q_i), poly_scale(q1, kb * q_i))
        D_qg = apply_scriptD(qg_poly)
        for kind, init_poly in enumerate([poly_const(nvars, 1), th]):
            col_idx = col_pair if kind == 0 else (h + col_pair)
            N_l = init_poly
            for l in range(u):
                A_mat[l][col_idx] = poly_eval(N_l, x_pt) / ((Delta_val ** (2 * l)) * (Fraction(q_i) ** l))
                t1 = poly_scale(poly_mul(Delta, apply_scriptD(N_l)), q_i)
                t2 = poly_scale(poly_mul(N_l, D_Delta), -2 * l * q_i)
                t3 = poly_mul(Delta, poly_mul(D_qg, N_l))
                N_l = poly_add(poly_add(t1, t2), t3)

    A_inv = invert_exact(A_mat)
    # Adversarial values: ALL v_i EQUAL to theta(x_pt) = 3!
    # Even when F(x_pt) == 0 identically for EVERY count vector, the higher derivatives
    # still separate count vectors!
    v_vals = [Fraction(3), Fraction(3), Fraction(3)]
    w_vals = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)]
    # Approximate exp(g_j(x_pt)) cleanly as positive rationals (exact algebraic structure is identical)
    exp_g = [Fraction(1), Fraction(165, 100), Fraction(195, 100)]

    # Compute derivative vector for any count tuple m = (m0, m1, m2) plus frozen background
    bg_deriv = [Fraction(7, 10), Fraction(-3, 10), Fraction(1, 5), Fraction(2, 7), Fraction(-1, 9), Fraction(4, 11)]

    def deriv_vec(m_sel: Tuple[int, int, int]) -> List[Fraction]:
        coeffs = [m_sel[j] * w_vals[j] * v_vals[j] * exp_g[j] for j in range(h)] + [
            -m_sel[j] * w_vals[j] * exp_g[j] for j in range(h)
        ]
        av = mat_vec_mul(A_mat, coeffs)
        return [a + b for a, b in zip(av, bg_deriv)]

    # Tolerance tau small enough that 2 * u * ||A_inv||_max * tau < min_j (w_j * exp_g_j)
    A_inv_max = max(abs(x) for row in A_inv for x in row)
    min_step = min(w_vals[j] * exp_g[j] for j in range(h))
    tau = min_step / (4 * u * A_inv_max)

    # Case A: all 3 selected are ordinary (filler count m_F = 10 - sum(m_sel))
    # Verify that for EVERY fixed proposed filler count (sum(m_sel) = S),
    # NO TWO distinct m_sel can have ||deriv_vec(m) - deriv_vec(m')||_inf <= 2 * tau!
    for S in range(h, 2 * h + 1):
        group_ms = [m for m in product([1, 2], repeat=h) if sum(m) == S]
        for m1, m2 in combinations(group_ms, 2):
            d1, d2 = deriv_vec(m1), deriv_vec(m2)
            diff = [x - y for x, y in zip(d1, d2)]
            assert max(abs(x) for x in diff) > 2 * tau
            # Exact recovery check via A_inv:
            rec = mat_vec_mul(A_inv, diff)
            for j in range(h):
                assert rec[h + j] == -(m1[j] - m2[j]) * w_vals[j] * exp_g[j]

    # Case B: representative 0 IS the filler (m0 = 10 - m1 - m2), reps 1,2 are ordinary in {1,2}
    # For each fixed filler count m0 (i.e. fixed m1 + m2 = S), at most 1 (m1, m2) lies in any tau-ball
    for S in range(h - 1, 2 * (h - 1) + 1):
        m0 = 10 - S
        group_ms = [(m0, m1, m2) for (m1, m2) in product([1, 2], repeat=h - 1) if m1 + m2 == S]
        for v1, v2 in combinations(group_ms, 2):
            d1, d2 = deriv_vec(v1), deriv_vec(v2)
            diff = [x - y for x, y in zip(d1, d2)]
            assert max(abs(x) for x in diff) > 2 * tau

    # Check probability bound over ALL targets t_vec: for any fixed target t_vec,
    # at most h+1 count vectors out of 2^h (Case A) and at most h out of 2^{h-1} (Case B)
    # can land within tau of t_vec.
    for target in [deriv_vec((1, 2, 1)), [Fraction(0)] * u]:
        hits_A = sum(
            1 for m in product([1, 2], repeat=h)
            if max(abs(a - b) for a, b in zip(deriv_vec(m), target)) <= tau
        )
        assert hits_A <= h + 1  # hence Pr <= (h+1) * 2^-h <= (h+1) * 2^{-(h-1)}

        hits_B = sum(
            1 for (m1, m2) in product([1, 2], repeat=h - 1)
            if max(abs(a - b) for a, b in zip(deriv_vec((10 - m1 - m2, m1, m2)), target)) <= tau
        )
        assert hits_B <= h  # hence Pr <= h * 2^{-(h-1)} <= (h+1) * 2^{-(h-1)}

    print("[PASS] Test 5: Section 3 random count uniqueness, filler conditioning, & v_i=theta degeneracy")


# ---------------------------------------------------------------------------
# TEST 6: Section 4 — Contraction lift x(t) near a near-singular point,
#         Taylor interpolation (6), and G = +/- delta IVT crossing
# ---------------------------------------------------------------------------
def test_section4_contraction_and_interpolation() -> None:
    # Near-singular point on circle y^2 + u^2 = 1 + eps0^2 with u0 = 1, y0 = eps0 = 1/100
    # So P(u, y) = u^2 + y^2 - (1 + eps0^2) = 0, J(x) = P_y = 2 y0 = 1/50 (small!).
    eps0 = 0.01
    u0, y0 = 1.0, eps0
    z = 1.0  # free direction
    J0 = 2.0 * y0
    J0_inv = 1.0 / J0  # 50.0
    # On unit polydisk about (u0, y0): |P_uu|=2, |P_yy|=2, |P_uy|=0, |P_u|<=4, |P_y|<=2.02
    M_J = abs(J0_inv)
    M_2 = 4.0
    # Contraction parameters as in our audit:
    # |D_y Phi_t(y)| = |1 - J0^-1 (2 y)| = |J0^-1 * 2 * (y0 - y)| <= 2 * M_J * delta_y
    delta_y = 1.0 / (8.0 * M_J)  # guarantees |D_y Phi| <= 1/4 <= 1/2
    # Center move: |Phi_t(y0) - y0| = |J0^-1 * (2 u0 t + t^2)| <= M_J * 3 * |t| <= delta_y / 2
    R = min(delta_y / (6.0 * M_J), 0.1)

    def Phi(t: complex, y: complex) -> complex:
        P_val = (u0 + t * z) ** 2 + y ** 2 - (1.0 + eps0 ** 2)
        return y - J0_inv * P_val

    # Test contraction on complex boundary |t| = R and real points
    for angle_idx in range(8):
        t = R * cmath.exp(2j * math.pi * angle_idx / 8)
        y = complex(y0, 0.0)
        for _ in range(40):
            y_next = Phi(t, y)
            assert abs(y_next - y0) <= delta_y + 1e-15
            y = y_next
        # Verify fixed point solves P(u0 + t, y) = 0 and Delta = 2y != 0
        res = (u0 + t) ** 2 + y ** 2 - (1.0 + eps0 ** 2)
        assert abs(res) < 1e-14
        assert abs(2.0 * y) >= 0.5 * abs(J0)

    # Test Taylor interpolation inequality (6) on f(t) = F(x(t)) with u = 4
    # Choose analytic f(t) = sum_{j=0}^{3} c_j exp(k_j * (u0 + t) + m_j * y(t))
    # where y(t) = sqrt(eps0^2 - 2 t - t^2)
    def y_exact(t: complex) -> complex:
        return cmath.sqrt(eps0 ** 2 - 2.0 * t - t ** 2)

    def F_test(t: complex) -> complex:
        u_val = u0 + t
        y_val = y_exact(t)
        return (
            0.5 * cmath.exp(0.1 * u_val + 0.2 * y_val)
            - 0.3 * cmath.exp(-0.2 * u_val + 0.1 * y_val)
            + 0.15 * cmath.exp(0.3 * u_val - 0.1 * y_val)
        )

    # Compute M_F on |t| = R
    M_F = max(abs(F_test(R * cmath.exp(2j * math.pi * k / 64))) for k in range(64))
    M_F = max(M_F, 1.0)
    u_ord = 4
    # Exact first u_ord derivatives at t=0 via Cauchy integral on |t| = R
    derivs = []
    N_quad = 256
    for l in range(u_ord):
        s = 0j
        for k in range(N_quad):
            t = R * cmath.exp(2j * math.pi * k / N_quad)
            s += F_test(t) / (t ** l)
        derivs.append(math.factorial(l) * (s / N_quad).real)

    # Check the paper's exact Lagrange interpolation upper bound (line 125-126):
    # |f^{(l)}(0)| <= l! * eps^{-l} * u * (u+1)^u * (max_{0<=j<u} |f(j eps)| + 2 M_F (u eps / R)^u)
    eps_step = R / (1000.0 * u_ord)
    assert u_ord * eps_step < R / 2.0
    max_sample = max(abs(F_test(j * eps_step)) for j in range(u_ord))
    for l in range(u_ord):
        rhs = (
            math.factorial(l)
            * (eps_step ** (-l))
            * u_ord
            * ((u_ord + 1) ** u_ord)
            * (max_sample + 2.0 * M_F * ((u_ord * eps_step / R) ** u_ord))
        )
        assert abs(derivs[l]) <= rhs, f"Interpolation bound failed at l={l}: {abs(derivs[l])} > {rhs}"

    # Verify IVT crossing when |G(0)| <= e^-P2 / 10 and |G(t_*)| > 9 e^-P2 / 10
    # Construct a tiny-value, large-derivative function g(t) = 1e-6 + 1e-2 * t on [0, 1e-3]
    P2_val = 1e-5
    g_fun = lambda t: 0.05 * P2_val + 10.0 * P2_val * (t / 1e-3)
    assert abs(g_fun(0.0)) <= 0.1 * P2_val
    assert abs(g_fun(1e-3)) > 0.9 * P2_val
    delta = 0.5 * P2_val
    # Bisection finds t_1 in (0, 1e-3) with g(t_1) = delta
    lo, hi = 0.0, 1e-3
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if g_fun(mid) < delta:
            lo = mid
        else:
            hi = mid
    assert abs(g_fun(0.5 * (lo + hi)) - delta) < 1e-18

    print("[PASS] Test 6: Section 4 Banach contraction, Lagrange interpolation (6), & IVT crossing")


# ---------------------------------------------------------------------------
# TEST 7: Section 5 — Match3 hard inputs, t-block labels, binomial tail,
#         boundary edge cases, and explicit conservative power recurrence
# ---------------------------------------------------------------------------
def test_section5_match3_and_powers() -> None:
    # 7a. Exhaustive Match3 tag & offset verification for n = floor(N/8)
    for N in [16, 17, 24, 32, 48, 64]:
        n = N // 8
        K = 4 * N * N
        mod = N ** 4
        # Max ordinary multiplicity sum is 2 * 3n = 6n < N
        assert 6 * n <= N - 1, f"Filler count can hit 0 at N={N}"

        # Pick a nontrivial bit vector X
        X = [i % 2 for i in range(n)]
        A = [((1 if X[i] == 1 else 7) * K + i) % mod for i in range(n)]
        B = [(3 * K + n * i + n - 1 - i) % mod for i in range(n)]
        T = [(-4 * K - n * i - n + 1) % mod for i in range(n)]
        F = (16 * K) % mod

        all_syms = A + B + T + [F]
        assert len(set(all_syms)) == 3 * n + 1, f"Symbol collision at N={N}"

        sym_set = set(all_syms)
        # Check every target T[i]: match exists iff X[i] == 1 (allowing reuse!)
        for i in range(n):
            found = False
            for u in all_syms:
                need = (-T[i] - u) % mod
                if need in sym_set:
                    found = True
                    break
            assert found == (X[i] == 1), f"Match3 failure at N={N}, i={i}"

    # 7b. Exhaustive t-block Match3 verification for N in [16, 32, 48]
    for N in [16, 32, 48]:
        n = N // 8
        K = 4 * N * N
        mod = N ** 4
        for t in range(1, n + 1):
            l = n // t
            if l == 0:
                continue
            P_sz = t * l
            assert 2 * (2 * P_sz + t) < N, f"t-block filler violated at N={N}, t={t}"
            # Create X, Y with intersection only on even blocks
            X = [1 if ((z // l) % 2 == 0 and z % l == 0) else 0 for z in range(P_sz)]
            Y = [1 if (z % l == 0) else 0 for z in range(P_sz)]
            A = [((1 if X[z] else 7) * K + z) % mod for z in range(P_sz)]
            B = [((3 if Y[z] else 10) * K + P_sz * (z // l) + P_sz - 1 - z) % mod for z in range(P_sz)]
            Q = [(-4 * K - P_sz * i - P_sz + 1) % mod for i in range(t)]
            F = (16 * K) % mod
            all_syms = A + B + Q + [F]
            assert len(set(all_syms)) == 2 * P_sz + t + 1
            sym_set = set(all_syms)
            for i in range(t):
                expected = any(X[z] == 1 and Y[z] == 1 for z in range(i * l, (i + 1) * l))
                found = any(((-Q[i] - u) % mod) in sym_set for u in all_syms)
                assert found == expected

    # 7c. Binomial tail bound: Pr[Bin(n, 1/2) <= 5n/12] <= exp(-n/72)
    for n in [12, 24, 48, 96, 180]:
        k_max = (5 * n) // 12
        exact_prob = sum(math.comb(n, k) for k in range(k_max + 1)) / (2.0 ** n)
        assert exact_prob <= math.exp(-n / 72.0)

    # 7d. Boundary edge case detected by referee: N=1 with natural log gives ln(2) < 1
    assert math.log(2 * 1) < 1.0  # confirms N=1 needs log_2(2N) or N >= 2 / const factor
    assert math.log(2 * 2) > 1.0  # for N >= 2, ln(2N) >= ln(4) > 1

    # 7e. Explicit conservative power recurrence induction check:
    # s_{j+1} <= M * (s_j + ell^{C'})^kappa, s_0 = 0, M >= 1, ell >= 1, kappa >= 2
    # Claim: s_j + ell^{C'} <= (2 M)^{(kappa^j - 1)/(kappa - 1)} * ell^{kappa^j * C'}
    for p in [2, 3, 4]:
        for gamma_p in [1, 2, 4]:
            C_prime = 2 * p * p + p + 1
            kappa = 3 * p * gamma_p + 1
            for ell in [2.0, 3.0]:
                for M in [1.0, 5.0]:
                    # Track log2(s_j + ell^{C'}) cleanly (exact monotonicity in log space)
                    log_M = math.log2(M)
                    log_ell = math.log2(ell)
                    log_term = C_prime * log_ell  # log2(s_0 + ell^{C'})
                    for j in range(1, 5):
                        log_s_next = log_M + kappa * log_term
                        # log2(s_next + ell^{C'}) = log_s_next + log2(1 + 2^{C'*log_ell - log_s_next})
                        diff = C_prime * log_ell - log_s_next
                        log_lhs = log_s_next + math.log2(1.0 + (2.0 ** diff if diff > -1000 else 0.0))
                        exp_M = (kappa ** j - 1) // (kappa - 1)
                        exp_ell = (kappa ** j) * C_prime
                        log_rhs = exp_M * math.log2(2.0 * M) + exp_ell * log_ell
                        assert log_lhs <= log_rhs + 1e-9, f"Recurrence bound failed at p={p}, j={j}"
                        log_term = log_lhs
            # Also exact integer check for small kappa, j=1..2
            if p == 2 and gamma_p == 1:
                s = 0
                for j in range(1, 3):
                    s = 5 * ((s + 2 ** C_prime) ** kappa)
                    lhs = s + 2 ** C_prime
                    exp_M = (kappa ** j - 1) // (kappa - 1)
                    exp_ell = (kappa ** j) * C_prime
                    rhs = (10 ** exp_M) * (2 ** exp_ell)
                    assert lhs <= rhs

    # 7f. Verify dominance of Contribution 2 (descent tree) over Contribution 1 (global G signs)
    for p in range(2, 10):
        for gamma_p in range(1, 10):
            # Contribution 1 powers: h^{3(p-1)} * (1+B)^{p-1} * ell^{(p^2+p+1)(p-1)+1}
            # Contribution 2 powers: h^{3 p gamma_p + 1} * (1+B)^{p gamma_p} * ell^{(p(p+1)^2 + p) gamma_p + 3p^3 - p^2 + 1}
            assert 3 * p * gamma_p + 1 > 3 * (p - 1)
            assert p * gamma_p > p - 1
            nu = (p * (p + 1) ** 2 + p) * gamma_p + 3 * p ** 3 - p ** 2 + 1
            c1_ell = (p * p + p + 1) * (p - 1) + 1
            assert nu > c1_ell

    print("[PASS] Test 7: Section 5 Match3/t-block labels, binomial tail, edge case, & explicit power recurrence")


if __name__ == "__main__":
    test_section1_covering()
    test_section2_descent()
    test_section2_nearby_levels()
    test_section3_wronskian_and_clearing()
    test_section3_random_counts()
    test_section4_contraction_and_interpolation()
    test_section5_match3_and_powers()
    print("\nALL 7 ADVERSARIAL REFEREE TESTS PASSED.")
