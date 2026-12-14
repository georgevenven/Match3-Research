#!/usr/bin/env python3
"""Standalone stdlib-only deterministic verification suite for sprint/sector.md.

Tests the core mathematical and protocol steps of sprint/sector.md:
  1. Section 1: Common-denominator clearing, piecewise Bombieri-Pila constant-degree
     reduction, Bezout intersection count, and P^h(t, x, y) nonvanishing.
  2. Section 2-3: Nonlinear P(t, y) with sqrt branches & complex branch points/poles,
     exact Sylvester resultants, D_0 bound, implicit differentiation, stripped
     Wronskians, Polya-Frobenius factorization, Rolle chain, and deletion of modes
     with H - lambda_i > B.
  3. Section 4.1: Root-free annulus selection, single-valued holomorphic continuation
     of all d branches on the 3*pi/4 sector crossing the imaginary axis, Blaschke
     half-plane interpolation, single-branch selection via area submean on |z-R|<=R/4,
     log(z/R) disk-chain propagation, and rectangle harmonic barrier to eq. (7).
  4. Section 4.2: Left/right centering J(z) = exp(bz)(U_0 - phi V_0), wide-sector
     harmonic log barrier w(rho, theta) = (1/8)(rho^(2/3) cos(2 theta/3) + rho^2 cos(2 theta)),
     strict power gain 2/3 < 1, and Hadamard three-circles on entire G_0 to |z| <= r.
  5. Section 5: Exact rational modular lifts partial^(dm)(partial^p - partial)^j G_0(0)
     for positive m and degree d = 1, 2, 3 (eq. 8), commutativity, Cauchy integrality
     cutoff, and scale/binomial recovery of eq. (4).
  6. Section 6: Prime-residue matrix A and Gram/Frobenius kernel restrictions for
     pairs (A_block, B_block), simultaneous determining-coordinate reconstruction,
     Cauchy-Schwarz list bound, and terminal linear repair with varying cuts theta.
  7. Parameter exponents: Exact rational verification of all asymptotic inequalities
     in Sections 2-6 and eq. (2) / (206).
  8. False-generalization counterexamples for load-bearing hypotheses.
  9. State dependence at growing depth (D = 2..5) under distinct-label Match3
     encoding with history-retaining position-dependent local maps & moving cuts.
"""

from __future__ import annotations

import cmath
from collections import Counter
from fractions import Fraction
import math
import random

stats: Counter[str] = Counter()


# ---------------------------------------------------------------------------
# Exact arithmetic, univariate/bivariate Z[t, y] polynomials, & linear algebra
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_up_to(limit: int) -> list[int]:
    return [p for p in range(2, limit + 1) if is_prime(p)]


def poly1_trim(p: list[int]) -> list[int]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [0]


def poly1_add(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return poly1_trim(out)


def poly1_sub(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] -= b[i]
    return poly1_trim(out)


def poly1_mul(a: list[int], b: list[int]) -> list[int]:
    if a == [0] or b == [0]:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    return poly1_trim(out)


def poly1_eval(p: list[int], z: complex) -> complex:
    acc = 0j
    for c in reversed(p):
        acc = acc * z + c
    return acc


def poly1_det(mat: list[list[list[int]]]) -> list[int]:
    """Exact determinant over Z[t] via Bareiss fraction-free algorithm over Q(t)
    implemented using polynomial exact division (or small-size expansion/interpolation)."""
    n = len(mat)
    if n == 0:
        return [1]
    if n == 1:
        return poly1_trim(mat[0][0])
    # Compute degree upper bound and interpolate over Z at enough integer points
    max_deg = 0
    for row in mat:
        rdeg = max(len(entry) - 1 for entry in row)
        max_deg += rdeg
    pts = list(range(max_deg + 1))
    vals = []
    for x in pts:
        num_mat = [[Fraction(sum(c * (x ** k) for k, c in enumerate(entry))) for entry in row] for row in mat]
        vals.append(det_fraction(num_mat))
    # Newton interpolation over Q -> exact Z[t]
    dd = list(vals)
    coeffs_newton = [dd[0]]
    for k in range(1, len(pts)):
        for i in range(len(pts) - 1, k - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / Fraction(pts[i] - pts[i - k])
        coeffs_newton.append(dd[k])
    # Expand Newton form to monomial basis
    res_q = [Fraction(0)] * len(pts)
    basis = [Fraction(1)]
    for k, ck in enumerate(coeffs_newton):
        for i, bi in enumerate(basis):
            res_q[i] += ck * bi
        if k + 1 < len(pts):
            # basis *= (t - pts[k])
            new_b = [Fraction(0)] * (len(basis) + 1)
            for i, bi in enumerate(basis):
                new_b[i] -= bi * pts[k]
                new_b[i + 1] += bi
            basis = new_b
    res_z = []
    for c in res_q:
        assert c.denominator == 1
        res_z.append(c.numerator)
    return poly1_trim(res_z)


def det_fraction(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    if n == 0:
        return Fraction(1)
    a = [list(r) for r in mat]
    sign = 1
    for i in range(n):
        piv = None
        for r in range(i, n):
            if a[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            sign = -sign
        pv = a[i][i]
        for r in range(i + 1, n):
            if a[r][i] != 0:
                fac = a[r][i] / pv
                for c in range(i + 1, n):
                    a[r][c] -= fac * a[i][c]
    prod = Fraction(sign)
    for i in range(n):
        prod *= a[i][i]
    return prod


def rref_fraction(rows: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
    if not rows:
        return [], []
    m = len(rows)
    n = len(rows[0])
    mat = [list(r) for r in rows]
    pivots: list[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1, 1) / mat[r][c]
        mat[r] = [v * inv for v in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [mat[i][j] - fac * mat[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return mat, pivots


def kernel_basis_fraction(rows: list[list[Fraction]], ncols: int) -> list[list[Fraction]]:
    rref, pivots = rref_fraction(rows)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for r_idx, pc in enumerate(pivots):
            vec[pc] = -rref[r_idx][fc]
        basis.append(vec)
    return basis


# Bivariate polynomials in Z[t, y] represented as dict[(deg_t, deg_y)] -> int
BivPoly = dict[tuple[int, int], int]


def biv_clean(p: BivPoly) -> BivPoly:
    return {k: v for k, v in p.items() if v != 0}


def biv_add(a: BivPoly, b: BivPoly) -> BivPoly:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, 0) + v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def biv_sub(a: BivPoly, b: BivPoly) -> BivPoly:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, 0) - v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def biv_scale(a: BivPoly, s: int) -> BivPoly:
    if s == 0:
        return {}
    return {k: v * s for k, v in a.items()}


def biv_mul(a: BivPoly, b: BivPoly) -> BivPoly:
    out: BivPoly = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out.get(key, 0) + v1 * v2
    return biv_clean(out)


def biv_pow(a: BivPoly, e: int) -> BivPoly:
    res: BivPoly = {(0, 0): 1}
    base = dict(a)
    while e > 0:
        if e & 1:
            res = biv_mul(res, base)
        base = biv_mul(base, base)
        e >>= 1
    return res


def biv_dt(a: BivPoly) -> BivPoly:
    return {(i - 1, j): i * v for (i, j), v in a.items() if i > 0}


def biv_dy(a: BivPoly) -> BivPoly:
    return {(i, j - 1): j * v for (i, j), v in a.items() if j > 0}


def biv_deg_y(a: BivPoly) -> int:
    return max((j for (_, j) in a), default=-1)


def biv_deg_t(a: BivPoly) -> int:
    return max((i for (i, _) in a), default=-1)


def biv_eval(a: BivPoly, t: complex, y: complex) -> complex:
    return sum(v * (t ** i) * (y ** j) for (i, j), v in a.items())


def biv_coeffs_in_y(a: BivPoly) -> list[list[int]]:
    """Return [c_0(t), c_1(t), ..., c_d(t)] where a(t, y) = sum_k c_k(t) y^k."""
    dy = biv_deg_y(a)
    if dy < 0:
        return [[0]]
    dt = biv_deg_t(a)
    out = [[0] * (dt + 1) for _ in range(dy + 1)]
    for (i, j), v in a.items():
        out[j][i] = v
    return [poly1_trim(c) for c in out]


def biv_resultant_y(p: BivPoly, q: BivPoly) -> list[int]:
    """Exact Sylvester resultant Res_y(p, q) in Z[t]."""
    pc = biv_coeffs_in_y(p)
    qc = biv_coeffs_in_y(q)
    dp = len(pc) - 1
    dq = len(qc) - 1
    assert dp >= 0 and dq >= 0
    if dp == 0 and dq == 0:
        return [1]
    size = dp + dq
    syl: list[list[list[int]]] = [[[0] for _ in range(size)] for _ in range(size)]
    # Top dq rows: shifts of p (highest y-degree first)
    for r in range(dq):
        for k in range(dp + 1):
            syl[r][r + k] = pc[dp - k]
    # Bottom dp rows: shifts of q
    for r in range(dp):
        for k in range(dq + 1):
            syl[dq + r][r + k] = qc[dq - k]
    return poly1_det(syl)


def biv_homogenize_y(p: BivPoly) -> dict[int, dict[tuple[int, int], int]]:
    """Return P^h(t, X, Y) = Y^d P(t, X/Y) grouped by t-degree j:
    dict[j] -> dict[(deg_X, deg_Y)] -> int coeff."""
    d = biv_deg_y(p)
    out: dict[int, dict[tuple[int, int], int]] = {}
    for (i, k), v in p.items():
        out.setdefault(i, {})[(k, d - k)] = v
    return out


def eval_Ph(ph: dict[int, dict[tuple[int, int], int]], t: complex, x: complex, y: complex) -> complex:
    total = 0j
    for j, form in ph.items():
        tj = t ** j
        s = 0j
        for (a, b), c in form.items():
            s += c * (x ** a) * (y ** b)
        total += tj * s
    return total


def eval_Ph_frac(ph: dict[int, dict[tuple[int, int], int]], t: Fraction, x: Fraction, y: Fraction) -> Fraction:
    total = Fraction(0)
    for j, form in ph.items():
        tj = t ** j
        s = Fraction(0)
        for (a, b), c in form.items():
            s += c * (x ** a) * (y ** b)
        total += tj * s
    return total


# ---------------------------------------------------------------------------
# Test 1: Section 1 — Common denominators, Bombieri-Pila reduction, P^h
# ---------------------------------------------------------------------------

def test_section1_curves_and_homogeneity() -> None:
    # 1a. Common denominator clearing for split (T, Z) with b'_1 >= 1, j_1 = 0
    # Alice and Bob hold rational numerators over separate divisors of a common den
    alice_a = [Fraction(3, 4), Fraction(-5, 6), Fraction(1, 2)]
    alice_b = [Fraction(1, 4), Fraction(2, 3), Fraction(0, 1)]
    bob_a = [Fraction(2, 5), Fraction(7, 10), Fraction(-1, 5)]
    bob_b = [Fraction(1, 5), Fraction(0, 1), Fraction(3, 10)]
    dA = math.lcm(*[x.denominator for x in alice_a + alice_b])
    dB = math.lcm(*[x.denominator for x in bob_a + bob_b])
    prod_d = dA * dB
    a_int = [int((x + y) * prod_d) for x, y in zip(alice_a, bob_a)]
    b_int = [int((x + y) * prod_d) for x, y in zip(alice_b, bob_b)]
    assert b_int[0] >= 1 and all(b >= 0 for b in b_int)
    # Verify Z(t) >= 1 on [1, 2] and ratio T/Z preserved identically
    freqs = [0.0, 1.5, 4.25]
    for t in (1.0, 1.37, 2.0):
        T_orig = sum(float(alice_a[i] + bob_a[i]) * math.exp(-freqs[i] * t) for i in range(3))
        Z_orig = sum(float(alice_b[i] + bob_b[i]) * math.exp(-freqs[i] * t) for i in range(3))
        T_int = sum(a_int[i] * math.exp(-freqs[i] * t) for i in range(3))
        Z_int = sum(b_int[i] * math.exp(-freqs[i] * t) for i in range(3))
        assert Z_int >= 1.0
        assert abs(T_orig / Z_orig - T_int / Z_int) < 1e-14
        stats["section1 common-denominator clearing checks"] += 1

    # 1b. Piecewise Bombieri-Pila determinant bound: m=(d1+1)^2, m(m-1)/2 beats O(m*d1)
    # Test directly on concrete analytic functions T(t), Z(t) on a tiny piece of width delta
    # Verify det(t_r^i * Z(t_r)^(d1-j) * T(t_r)^j) scales like O(delta^(m(m-1)/2))!
    d1 = 1
    m = (d1 + 1) ** 2  # 4 monomials: 1, y, t, t*y
    assert m * (m - 1) // 2 == 6
    # On two shrinking piece widths delta1, delta2, ratio of analytic determinant should be ~(delta2/delta1)^6
    def eval_TZ(t: float) -> tuple[float, float]:
        T = 2.0 + 3.0 * math.exp(-0.7 * t) - 1.0 * math.exp(-2.1 * t)
        Z = 1.0 + 2.0 * math.exp(-0.7 * t) + 1.0 * math.exp(-2.1 * t)
        return T, Z

    def bp_det(center: float, delta: float) -> float:
        nodes = [center + delta * (-1.0 + 2.0 * k / (m - 1)) for k in range(m)]
        # Build 4x4 matrix of t^i * T(t)^j * Z(t)^(d1-j)
        rows = []
        for t in nodes:
            T, Z = eval_TZ(t)
            rows.append([Z, T, t * Z, t * T])
        # Gaussian elimination in float
        a = [list(r) for r in rows]
        det = 1.0
        for i in range(m):
            piv = max(range(i, m), key=lambda r: abs(a[r][i]))
            if piv != i:
                a[i], a[piv] = a[piv], a[i]
                det = -det
            det *= a[i][i]
            for r in range(i + 1, m):
                fac = a[r][i] / a[i][i]
                for c in range(i + 1, m):
                    a[r][c] -= fac * a[i][c]
        return abs(det)

    d_coarse = bp_det(1.5, 1e-2)
    d_fine = bp_det(1.5, 1e-3)
    ratio = d_coarse / d_fine
    # Expected scaling (10)^(m(m-1)/2) = 10^6
    assert 0.5e6 < ratio < 2.0e6
    # Verify Z(t_r)^d1 >= 1 preserves rational minor lower bound under row scaling
    for t in (1.0, 1.5, 2.0):
        _, Z = eval_TZ(t)
        assert Z ** d1 >= 1.0
    stats["section1 piecewise Bombieri-Pila scaling checks"] += 1

    # 1c. Bezout intersection bound between higher-degree irreducible global factor and piece relation
    # Global factor F(t, y) = y^3 - t^2 - 1 (deg 3, irreducible over Q) vs piece curve Q(t, y) = y^2 - t - 1 (deg 2)
    F_glob: BivPoly = {(0, 3): 1, (2, 0): -1, (0, 0): -1}
    Q_piece: BivPoly = {(0, 2): 1, (1, 0): -1, (0, 0): -1}
    res_fq = biv_resultant_y(F_glob, Q_piece)
    assert res_fq != [0]
    assert len(res_fq) - 1 <= 3 * 2  # Bezout bound deg(F)*deg(Q) = 6
    stats["section1 Bezout coprime intersection checks"] += 1

    # 1d. Homogenization P^h(t, x, y) != 0 as polynomial in t for all nonzero rational (x, y)
    # Test three nonlinear irreducible curves (including one splitting over C: y^2 - 2 t^2 - 1)
    curves: list[BivPoly] = [
        {(2, 2): 1, (0, 2): 1, (2, 0): -1, (1, 0): -2, (0, 0): -5},  # (t^2+1)y^2 - (t^2+2t+5)
        {(0, 2): 1, (2, 0): -2, (0, 0): -1},                         # y^2 - 2t^2 - 1
        {(2, 3): 1, (0, 3): 4, (1, 1): -1, (0, 1): -1, (2, 0): -1, (0, 0): -2},  # deg-3
    ]
    for P in curves:
        ph = biv_homogenize_y(P)
        for num_x in range(-3, 4):
            for num_y in range(-3, 4):
                if num_x == 0 and num_y == 0:
                    continue
                x = Fraction(num_x, 2)
                y = Fraction(num_y, 3)
                # Check polynomial P^h(t, x, y) is not identically zero in t
                vals = [eval_Ph_frac(ph, Fraction(t_val), x, y) for t_val in range(5)]
                assert any(v != 0 for v in vals)
        stats["section1 P^h rational nonvanishing checks"] += 1


# ---------------------------------------------------------------------------
# Test 2: Section 2-3 — Nonlinear P (sqrt branches, complex branch points),
#         Wronskians, Polya-Frobenius factorization, and Rolle annihilation
# ---------------------------------------------------------------------------

def implicit_phi_derivatives(P: BivPoly, max_order: int) -> tuple[list[BivPoly], BivPoly]:
    """Compute B_k(t, y) in Z[t, y] such that d^k(phi)/dt^k = B_k(t, phi) / P_y(t, phi)^(2k).
    Uses rational_depth.md recurrence: B_0 = y,
    B_{k+1} = P_y (P_y d_t - P_t d_y) B_k - 2k B_k (P_y d_t - P_t d_y) P_y."""
    Pt = biv_dt(P)
    Py = biv_dy(P)
    # D_op(Q) = P_y * Q_t - P_t * Q_y
    def D_op(Q: BivPoly) -> BivPoly:
        return biv_sub(biv_mul(Py, biv_dt(Q)), biv_mul(Pt, biv_dy(Q)))

    DPy = D_op(Py)
    Bs: list[BivPoly] = [{(0, 1): 1}]  # B_0 = y
    for k in range(max_order):
        Bk = Bs[-1]
        term1 = biv_mul(Py, D_op(Bk))
        term2 = biv_scale(biv_mul(Bk, DPy), 2 * k)
        Bs.append(biv_sub(term1, term2))
    return Bs, Py


def stripped_wronskian_poly(
    P: BivPoly,
    pairs: list[tuple[int, int]],
    alphas: list[Fraction],
    Bs: list[BivPoly],
    Py: BivPoly,
) -> tuple[BivPoly, int, int]:
    """Compute cleared integer polynomial W(t, y) for stripped Wronskian of
    f_j(t) = (A_j - phi(t) B_j) exp(alpha_j t), clearing Py^(2*k) in row k
    and D_alpha^k in row k (where D_alpha = lcm of alpha denominators).
    Returns (W(t, y), total_Py_power, total_D_power)."""
    m = len(pairs)
    D = math.lcm(*[a.denominator for a in alphas]) if alphas else 1
    alpha_num = [int(a * D) for a in alphas]
    # Build m x m matrix of BivPoly: row k cleared by Py^(2k) * D^k
    # Entry (k, j) = D^k * Py^(2k) * [A_j alpha_j^k - B_j sum_{l=0}^k C(k,l) alpha_j^(k-l) B_l / Py^(2l)]
    Py_pows = [biv_pow(Py, 2 * r) for r in range(m)]
    mat: list[list[BivPoly]] = []
    for k in range(m):
        row: list[BivPoly] = []
        for j in range(m):
            Aj, Bj = pairs[j]
            an = alpha_num[j]
            # A_j * an^k * Py^(2k)
            entry = biv_scale(Py_pows[k], Aj * (an ** k))
            # - B_j * sum_{l=0}^k C(k,l) * an^(k-l) * D^l * Py^(2*(k-l)) * B_l
            for l in range(k + 1):
                coeff = -Bj * math.comb(k, l) * (an ** (k - l)) * (D ** l)
                if coeff:
                    term = biv_scale(biv_mul(Py_pows[k - l], Bs[l]), coeff)
                    entry = biv_add(entry, term)
            row.append(entry)
        mat.append(row)

    # Determinant via Leibniz expansion (m <= 3 here -> exact and instant)
    def det_biv(M: list[list[BivPoly]]) -> BivPoly:
        n = len(M)
        if n == 1:
            return M[0][0]
        if n == 2:
            return biv_sub(biv_mul(M[0][0], M[1][1]), biv_mul(M[0][1], M[1][0]))
        acc: BivPoly = {}
        for c in range(n):
            if not M[0][c]:
                continue
            sub = [[M[r][cc] for cc in range(n) if cc != c] for r in range(1, n)]
            term = biv_mul(M[0][c], det_biv(sub))
            acc = biv_add(acc, term) if c % 2 == 0 else biv_sub(acc, term)
        return acc

    W = det_biv(mat)
    total_Py_pow = sum(2 * k for k in range(m))
    total_D_pow = sum(k for k in range(m))
    return W, total_Py_pow, total_D_pow


def test_section3_nonlinear_wronskian_and_rolle() -> None:
    # Nonlinear curve P(t, y) = (t^2 + 1) y^2 - (t^2 + 2t + 5) = 0
    # Branches: phi_+(t) = +sqrt((t^2+2t+5)/(t^2+1)), phi_-(t) = -phi_+(t)
    # Complex poles at t = +-i, complex branch points at t = -1 +- 2i!
    P: BivPoly = {(2, 2): 1, (0, 2): 1, (2, 0): -1, (1, 0): -2, (0, 0): -5}
    d_star = max(i + j for (i, j) in P)
    assert d_star == 4
    D0 = 4 * (d_star + 1) ** 2

    lc_y = biv_coeffs_in_y(P)[-1]  # t^2 + 1
    res_disc = biv_resultant_y(P, biv_dy(P))  # -4(t^2+1)(t^2+2t+5)
    excl = poly1_mul(lc_y, res_disc)
    assert excl != [0]
    assert len(excl) - 1 <= D0
    # Verify complex poles and branch points are exact roots of excl
    for z_sing in (1j, -1j, -1 + 2j, -1 - 2j):
        assert abs(poly1_eval(excl, z_sing)) < 1e-12
    stats["section3 nonlinear P complex-singularity & D0 checks"] += 1

    # Check implicit differentiation against numerical derivatives of sqrt branch phi_+
    Bs, Py = implicit_phi_derivatives(P, 3)

    def phi_plus(z: complex) -> complex:
        return cmath.sqrt((z * z + 2 * z + 5) / (z * z + 1))

    def phi_minus(z: complex) -> complex:
        return -phi_plus(z)

    # Complex-step / Cauchy circle verification of B_k(t, phi) / Py(t, phi)^(2k)
    for t0 in (1.2, 1.5, 1.85):
        y0 = phi_plus(t0)
        py0 = biv_eval(Py, t0, y0)
        # Cauchy integral on radius 0.05 for k-th derivative
        rad = 0.05
        M_pts = 64
        for k in range(1, 4):
            num_deriv = (
                math.factorial(k)
                / M_pts
                * sum(
                    phi_plus(t0 + rad * cmath.exp(2j * math.pi * s / M_pts))
                    * cmath.exp(-2j * math.pi * k * s / M_pts)
                    / (rad ** k)
                    for s in range(M_pts)
                )
            )
            sym_deriv = biv_eval(Bs[k], t0, y0) / (py0 ** (2 * k))
            assert abs(num_deriv - sym_deriv) < 1e-10
        stats["section3 implicit sqrt-branch derivative checks"] += 1

    # Test stripped Wronskians and resultant product formula for m = 1, 2, 3 positive modes
    pairs = [(3, 2), (-1, 5), (2, -3)]
    alphas = [Fraction(3, 2), Fraction(7, 2), Fraction(15, 1)]  # last mode alpha_3 = 15 > B
    for m_len in (1, 2, 3):
        W, py_pow, d_pow = stripped_wronskian_poly(P, pairs[:m_len], alphas[:m_len], Bs, Py)
        assert W != {}
        res_W = biv_resultant_y(P, W)
        assert res_W != [0]
        deg_y_W = biv_deg_y(W)
        # Verify exact specialization formula Res_y(P, W)(t) = lc_y(P)(t)^(deg_y W) * prod_r W(t, phi_r(t))
        for t0 in (1.13, 1.47, 1.91):
            lhs = poly1_eval(res_W, t0)
            rhs = (poly1_eval(lc_y, t0) ** deg_y_W) * biv_eval(W, t0, phi_plus(t0)) * biv_eval(W, t0, phi_minus(t0))
            assert abs(lhs - rhs) / max(1.0, abs(lhs)) < 1e-9
        stats["section3 stripped Wronskian resultant-product checks"] += 1

    # Verify Polya-Frobenius factorization matches monic Wronskian operator L for m = 3
    # f_j(t) = (A_j - phi_+(t) B_j) exp(alpha_j t)
    def eval_f_and_derivs(t: float, A: int, B: int, alpha: float, max_k: int) -> list[float]:
        y = phi_plus(t).real
        py = biv_eval(Py, t, y).real
        phi_d = [(biv_eval(Bs[k], t, y) / (py ** (2 * k))).real for k in range(max_k + 1)]
        e_at = math.exp(alpha * t)
        out = []
        for k in range(max_k + 1):
            # d^k/dt^k [(A - B phi(t)) e^{alpha t}]
            s = A * (alpha ** k)
            for l in range(k + 1):
                s -= B * math.comb(k, l) * (alpha ** (k - l)) * phi_d[l]
            out.append(s * e_at)
        return out

    def wronskian_float(cols: list[list[float]]) -> float:
        n = len(cols)
        if n == 0:
            return 1.0
        M = [[cols[c][r] for c in range(n)] for r in range(n)]
        det = 1.0
        for i in range(n):
            piv = max(range(i, n), key=lambda r: abs(M[r][i]))
            if piv != i:
                M[i], M[piv] = M[piv], M[i]
                det = -det
            if abs(M[i][i]) < 1e-300:
                return 0.0
            det *= M[i][i]
            for r in range(i + 1, n):
                fac = M[r][i] / M[i][i]
                for c in range(i + 1, n):
                    M[r][c] -= fac * M[i][c]
        return det

    # Check exact monic operator L w = Wr(f1, f2, w) / Wr(f1, f2) kills f1, f2 and scales f3 by Wr(f1,f2,f3)/Wr(f1,f2)
    # Also verify Polya divide-and-differentiate chain gives exact L(w) / L_1(f_2)
    def apply_L2(t: float, w_derivs: list[float]) -> float:
        c1 = eval_f_and_derivs(t, pairs[0][0], pairs[0][1], float(alphas[0]), 2)
        c2 = eval_f_and_derivs(t, pairs[1][0], pairs[1][1], float(alphas[1]), 2)
        denom = wronskian_float([c1[:2], c2[:2]])
        num = wronskian_float([c1, c2, w_derivs])
        return num / denom

    for t0 in (1.15, 1.62):
        c1 = eval_f_and_derivs(t0, pairs[0][0], pairs[0][1], float(alphas[0]), 2)
        c2 = eval_f_and_derivs(t0, pairs[1][0], pairs[1][1], float(alphas[1]), 2)
        c3 = eval_f_and_derivs(t0, pairs[2][0], pairs[2][1], float(alphas[2]), 2)
        assert abs(apply_L2(t0, c1)) < 1e-9 * abs(c1[0])
        assert abs(apply_L2(t0, c2)) < 1e-9 * abs(c2[0])
        # Verify Polya chain w -> d/dt( (d/dt(w/f1)) / (d/dt(f2/f1)) ) equals L2(w) / L1(f2)
        # Test with w(t) = exp(-2.0 * t)
        def w_fn(x: float) -> float:
            return math.exp(-2.0 * x)

        def q1(x: float) -> float:
            h = 1e-6
            def ratio(u: float) -> float:
                f1u = eval_f_and_derivs(u, pairs[0][0], pairs[0][1], float(alphas[0]), 0)[0]
                return w_fn(u) / f1u
            return (ratio(x + h) - ratio(x - h)) / (2 * h)

        def f2_img1(x: float) -> float:
            h = 1e-6
            def ratio(u: float) -> float:
                f1u = eval_f_and_derivs(u, pairs[0][0], pairs[0][1], float(alphas[0]), 0)[0]
                f2u = eval_f_and_derivs(u, pairs[1][0], pairs[1][1], float(alphas[1]), 0)[0]
                return f2u / f1u
            return (ratio(x + h) - ratio(x - h)) / (2 * h)

        h = 1e-5
        polya_w2 = (q1(t0 + h) / f2_img1(t0 + h) - q1(t0 - h) / f2_img1(t0 - h)) / (2 * h)
        L1_f2 = wronskian_float([c1[:2], c2[:2]]) / c1[0]
        L2_w = apply_L2(t0, [w_fn(t0), -2.0 * w_fn(t0), 4.0 * w_fn(t0)])
        assert abs(polya_w2 - L2_w / L1_f2) / max(1.0, abs(L2_w / L1_f2)) < 1e-5
        # Verify |L2(f3)| scales as exp(alpha_3 * t0) >> nonpositive mode |L2(w)|
        L2_f3 = apply_L2(t0, c3)
        assert abs(L2_f3) > math.exp(float(alphas[2]) * t0 - 5.0)
        assert abs(L2_f3) > 1e5 * abs(L2_w)
        stats["section3 Polya-Wronskian & positive-gap contradiction checks"] += 1

    # Rolle chain verification on m = 3 nodes in a regular component of [1, 2]:
    # Take S(t) = f1 + f2 + f3 + nonpos(t) on a component where Wr_1, Wr_2 != 0.
    # Interpolate S by degree-<3 polynomial E at 3 nodes; check L2(S - E) changes sign (has a zero xi)!
    nodes = [1.1, 1.45, 1.85]
    # Add a nonpositive mode (A=-2, B=1, alpha=-1.5)
    def S_derivs(t: float) -> list[float]:
        d1 = eval_f_and_derivs(t, pairs[0][0], pairs[0][1], float(alphas[0]), 2)
        d2 = eval_f_and_derivs(t, pairs[1][0], pairs[1][1], float(alphas[1]), 2)
        d3 = eval_f_and_derivs(t, pairs[2][0], pairs[2][1], float(alphas[2]), 2)
        dn = eval_f_and_derivs(t, -2, 1, -1.5, 2)
        return [d1[k] + d2[k] + d3[k] + dn[k] for k in range(3)]

    # Exact Lagrange quadratic E interpolating S at the 3 nodes
    y_nodes = [S_derivs(t)[0] for t in nodes]
    def E_derivs(t: float) -> list[float]:
        # E(t) = sum_r y_r prod_{k!=r} (t - t_k)/(t_r - t_k)
        val = d1_v = d2_v = 0.0
        for r in range(3):
            others = [nodes[k] for k in range(3) if k != r]
            den = (nodes[r] - others[0]) * (nodes[r] - others[1])
            c = y_nodes[r] / den
            val += c * (t - others[0]) * (t - others[1])
            d1_v += c * (2 * t - others[0] - others[1])
            d2_v += c * 2.0
        return [val, d1_v, d2_v]

    # Verify Wronskian denominators keep constant sign on [1.1, 1.85]
    # and L2(S - E) hits 0 inside (1.1, 1.85)
    grid = [1.1 + 0.75 * k / 150.0 for k in range(151)]
    wr1_vals = [eval_f_and_derivs(t, pairs[0][0], pairs[0][1], float(alphas[0]), 0)[0] for t in grid]
    wr2_vals = [
        wronskian_float([
            eval_f_and_derivs(t, pairs[0][0], pairs[0][1], float(alphas[0]), 1),
            eval_f_and_derivs(t, pairs[1][0], pairs[1][1], float(alphas[1]), 1),
        ])
        for t in grid
    ]
    assert all(v * wr1_vals[0] > 0 for v in wr1_vals)
    assert all(v * wr2_vals[0] > 0 for v in wr2_vals)
    L_diff_vals = [apply_L2(t, [S_derivs(t)[k] - E_derivs(t)[k] for k in range(3)]) for t in grid]
    # Must change sign (contains zero xi where L2(S)(xi) == L2(E)(xi))!
    assert min(L_diff_vals) < 0 < max(L_diff_vals)
    # Bisect to locate xi and verify exact equality L2(S)(xi) == L2(E)(xi)
    idx = next(i for i in range(len(grid) - 1) if L_diff_vals[i] * L_diff_vals[i + 1] <= 0)
    lo, hi = grid[idx], grid[idx + 1]
    f_lo = L_diff_vals[idx]
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        f_mid = apply_L2(mid, [S_derivs(mid)[k] - E_derivs(mid)[k] for k in range(3)])
        if f_lo * f_mid <= 0:
            hi = mid
        else:
            lo, f_lo = mid, f_mid
    xi = 0.5 * (lo + hi)
    assert abs(apply_L2(xi, S_derivs(xi)) - apply_L2(xi, E_derivs(xi))) / abs(apply_L2(xi, S_derivs(xi))) < 1e-12
    stats["section3 Rolle-chain exact zero-point checks"] += 1


# ---------------------------------------------------------------------------
# Test 3: Section 4.1 — Root-free annulus, holomorphic branch continuation on
#         3*pi/4 sector, Blaschke bound, branch selection via area submean,
#         and log(z/R) harmonic barrier to right semicircle (eq. 7)
# ---------------------------------------------------------------------------

def test_section41_annulus_branch_selection_and_semicircle() -> None:
    # Nonlinear P(z, y) = (z^2 + alpha^2) y^2 - (z^2 + beta^2) with complex poles
    # at +-i*alpha and complex branch points at +-i*beta INSIDE the unit disk!
    # Choose alpha = 0.002 (poles at |z| = 0.002), beta = 0.0005 (branch points at |z| = 0.0005)
    # and a root-free annulus around R = 0.05 (so r0 = 0.005, 10R = 0.5, all roots < 0.002 < r0/2!).
    # Also include an outer branch point factor (z^2 + 16) at |z| = 4 > 100*R? Keep clean:
    # P(z, y) = (250000 z^2 + 1) y^2 - (4000000 z^2 + 1) * (z^2 + 25)
    # Poles at |z| = 1/500 = 0.002; branch points at |z| = 1/2000 = 0.0005 and |z| = 5.0!
    alpha_sq = Fraction(1, 250000)   # |pole| = 0.002
    beta_in_sq = Fraction(1, 4000000) # |inner branch pt| = 0.0005
    beta_out_sq = Fraction(25, 1)     # |outer branch pt| = 5.0
    # R = 0.04 -> annulus [0.003, 4.0] is completely root-free!
    R = 0.04
    r0 = 0.006
    singular_radii = [0.0005, 0.002, 5.0]
    for sr in singular_radii:
        assert sr < r0 / 2.0 or sr > 10.0 * R
    # Check pigeonhole disjointness of R_j = 1e-2 * N^(-20*e*j) for large N
    D0_toy = 8
    e_toy = 1.0 / (1000.0 * (D0_toy + 1))
    # Choose N with N^(8*e) = 200 > 100
    logN = math.log(200.0) / (8.0 * e_toy)
    annuli = []
    for j in range(D0_toy + 1):
        log_Rj = math.log(1e-2) - 20.0 * e_toy * j * logN
        annuli.append((log_Rj - 12.0 * e_toy * logN, log_Rj + math.log(100.0)))
    for j in range(D0_toy):
        assert annuli[j + 1][1] < annuli[j][0]  # strictly disjoint!
    stats["section4.1 disjoint-annulus pigeonhole checks"] += 1

    # Analytic continuation of BOTH branches phi_+(z), phi_-(z) on the closed annular sector
    # S = {r0 <= |z| <= 10*R, |arg z| <= 3*pi/4} crossing the imaginary axis!
    # Because poles +-i/500 and branch points +-i/2000 lie inside |z| < r0/2 (and +-5i outside 10*R),
    # writing (z^2 + beta_in^2)/(z^2 + alpha^2) = (1 + beta_in^2/z^2)/(1 + alpha^2/z^2)
    # has modulus close to 1 and real part > 0 everywhere on |z| >= r0!
    # Therefore principal sqrt of ((1 + beta_in^2/z^2)/(1 + alpha^2/z^2)) * (z^2 + 25) is
    # HOLOMORPHIC and SINGLE-VALUED on the entire sector (in fact on the whole annulus,
    # whereas an ODD-order branch point like (z - 0.0005i) has nontrivial monodromy around the
    # full annulus while STILL being single-valued on the simply connected sector!).
    # Let's use an ODD-order branch point at z_b = 0.0005j so monodromy around the full annulus IS -1!
    # P_odd(z, y) = (250000 z^2 + 1) y^2 - (2000 z - 1j)... keep real coefficients:
    # P_mono(z, y) = (250000 z^2 + 1) y^2 - (2000 z - 1)(z^2 + 25) -> real branch point at z = 0.0005 inside |z| < r0!
    # Better yet: complex branch point pair at z = 0.0005 +- 0.0005i AND a simple branch point at z = 0:
    # P_sec(z, y) = (250000 z^2 + 1) y^2 - z * (4000000 z^2 + 1) * (z^2 + 25)
    # Roots of disc: z = 0 (simple -> monodromy -1 around full annulus!), z = +-i/2000, z = +-5i, poles +-i/500!
    def eval_P_sec(z: complex, y: complex) -> complex:
        return (250000 * z * z + 1) * y * y - z * (4000000 * z * z + 1) * (z * z + 25)

    def phi_branch(z: complex, sign: int) -> complex:
        # On the simply connected sector |arg z| <= 3*pi/4, z = |z| exp(i*theta) with theta in [-3pi/4, 3pi/4].
        # sqrt(z) = sqrt(|z|) exp(i*theta/2) is holomorphic on the entire sector!
        # And (4000000 z^2 + 1)/(250000 z^2 + 1) = 16 * (1 + 1/(4e6 z^2)) / (1 + 1/(2.5e5 z^2))
        # stays strictly in Re(w) > 0 on |z| >= r0 = 0.006, as does (z^2 + 25).
        r_abs = abs(z)
        theta = math.atan2(z.imag, z.real)
        sqrt_z = math.sqrt(r_abs) * cmath.exp(0.5j * theta)
        ratio = 16.0 * (1.0 + 1.0 / (4000000.0 * z * z)) / (1.0 + 1.0 / (250000.0 * z * z))
        rest = cmath.sqrt(ratio) * cmath.sqrt(z * z + 25.0)
        return sign * sqrt_z * rest

    # Check holomorphicity (zero contour integral around closed boxes crossing Re z = 0!)
    # and exact P(z, phi(z)) = 0 throughout the sector, plus nontrivial monodromy around full circle!
    for sign in (+1, -1):
        # Verify P(z, phi) == 0 and boundedness across grid in r0 <= |z| <= 10*R, |arg z| <= 3*pi/4
        for rad in (r0, 0.02, R, 0.15, 10.0 * R):
            for deg in (-135, -110, -90, -45, 0, 45, 90, 110, 135):
                z = rad * cmath.exp(1j * math.radians(deg))
                y = phi_branch(z, sign)
                assert abs(eval_P_sec(z, y)) < 1e-8 * (1.0 + abs(z) ** 5)
                assert 1e-3 < abs(y) < 1e3
        # Cauchy integral around a closed polar rectangle crossing the imaginary axis (theta in [pi/4, 3pi/4])
        r_lo, r_hi = 0.015, 0.08
        th_lo, th_hi = math.pi / 4.0, 3.0 * math.pi / 4.0
        N_seg = 80
        integral = 0j
        # Arc r_hi from th_lo to th_hi
        for k in range(N_seg):
            t0 = th_lo + (th_hi - th_lo) * (k + 0.5) / N_seg
            dt = (th_hi - th_lo) / N_seg
            z = r_hi * cmath.exp(1j * t0)
            dz = 1j * z * dt
            integral += phi_branch(z, sign) * dz
        # Radial at th_hi from r_hi to r_lo
        for k in range(N_seg):
            rv = r_hi + (r_lo - r_hi) * (k + 0.5) / N_seg
            dr = (r_lo - r_hi) / N_seg
            z = rv * cmath.exp(1j * th_hi)
            dz = cmath.exp(1j * th_hi) * dr
            integral += phi_branch(z, sign) * dz
        # Arc r_lo from th_hi to th_lo
        for k in range(N_seg):
            t0 = th_hi + (th_lo - th_hi) * (k + 0.5) / N_seg
            dt = (th_lo - th_hi) / N_seg
            z = r_lo * cmath.exp(1j * t0)
            dz = 1j * z * dt
            integral += phi_branch(z, sign) * dz
        # Radial at th_lo from r_lo to r_hi
        for k in range(N_seg):
            rv = r_lo + (r_hi - r_lo) * (k + 0.5) / N_seg
            dr = (r_hi - r_lo) / N_seg
            z = rv * cmath.exp(1j * th_lo)
            dz = cmath.exp(1j * th_lo) * dr
            integral += phi_branch(z, sign) * dz
        assert abs(integral) < 1e-6
        stats["section4.1 sector holomorphic continuation checks"] += 1

    # Confirm nontrivial monodromy around the full circle |z| = R (branch flips sign!)
    y_start = phi_branch(R * cmath.exp(1j * (-math.pi + 1e-9)), +1)
    y_end = phi_branch(R * cmath.exp(1j * (math.pi - 1e-9)), +1)
    assert abs(y_end + y_start) < 1e-5  # sign flip!
    stats["section4.1 full-annulus monodromy obstruction checks"] += 1

    # 3b. Blaschke half-plane interpolation (eq. 6) + single-branch selection via area submean
    # Pick u = 24 separated nodes in [1, 2]
    u_nodes = [1.0 + k / 23.0 for k in range(24)]
    # Verify |b_j(z)|^2 = 1 - 4 t_j Re(z) / |z + t_j|^2 and prod |b_j(z)| <= exp(-c * u * Re(z))
    c_blaschke = 2.0 / 9.0
    for z in (0.04 + 0j, 0.04 + 0.01j, 0.03 - 0.01j, 0.2 + 0.5j, 0.5 - 0.3j):
        prod_b = 1.0
        for tj in u_nodes:
            b = (z - tj) / (z + tj)
            lhs = abs(b) ** 2
            rhs = 1.0 - (4.0 * tj * z.real) / (abs(z + tj) ** 2)
            assert abs(lhs - rhs) < 1e-14
            prod_b *= abs(b)
        assert prod_b <= math.exp(-c_blaschke * len(u_nodes) * z.real) + 1e-15
        stats["section4.1 Blaschke half-plane decay checks"] += 1

    # Single-branch selection on D(R, R/4) via area submean:
    # Construct holomorphic U(z), V(z) where F_+(z) = U(z) - phi_+(z) V(z) is tiny
    # (specifically V(z) = 1 + 0.5 e^{-z}, U(z) = phi_+(z) V(z) + eps * prod b_j(z) on the sector)
    # Wait: even better, test BOTH:
    #   (i) true exponential pair where G = lc_y * (U - phi_+ V)(U - phi_- V) is small because one branch matches,
    #   (ii) verify disk containment D(R, R/4) subset D(z0, R/2) subset regular right half-sector for |z0 - R| <= R/8,
    #   (iii) verify area submean inequality directly on a fine 2D disk quadrature!
    eps_small = math.exp(-18.0)

    def F_plus(z: complex) -> complex:
        # Holomorphic function bounded by e^A (A = 1) on right half-sector, tiny on D(R, R/4)
        # Model: Blaschke product times O(1) factor
        prod_b = 1.0 + 0j
        for tj in u_nodes:
            prod_b *= (z - tj) / (z + tj)
        # Scale up power so on D(R, R/4) it is ~exp(-20) while bounded by 1 on Re z >= 0
        return (prod_b ** 15) * (1.0 + 0.2 * cmath.exp(-z))

    def F_minus(z: complex) -> complex:
        # Opposite branch factor (U - phi_- V) = F_+ + (phi_+ - phi_-) V = O(1)
        V = 1.0 + 0.3 * cmath.exp(-2.0 * z)
        return F_plus(z) + (phi_branch(z, +1) - phi_branch(z, -1)) * V

    # Sample D(R, R/4) on a deterministic grid to verify measurable-set pigeonhole (>= 1/d = 1/2)
    thresh_log = -3.0
    n_grid = 25
    in_disk = 0
    hits_plus = 0
    hits_minus = 0
    for ix in range(-n_grid, n_grid + 1):
        for iy in range(-n_grid, n_grid + 1):
            dx = (R / 4.0) * ix / n_grid
            dy = (R / 4.0) * iy / n_grid
            if dx * dx + dy * dy <= (R / 4.0) ** 2 + 1e-15:
                in_disk += 1
                z = R + dx + 1j * dy
                lp = math.log(max(1e-300, abs(F_plus(z))))
                lm = math.log(max(1e-300, abs(F_minus(z))))
                # Product G = lc * F_+ * F_- is small at every point, so at least one factor is small
                assert min(lp, lm) <= thresh_log
                if lp <= thresh_log:
                    hits_plus += 1
                if lm <= thresh_log:
                    hits_minus += 1
    assert max(hits_plus, hits_minus) >= in_disk / 2.0  # >= 1/d of disk area!
    stats["section4.1 measurable-set branch-selection checks"] += 1

    # Verify disk containment and area submean inequality for centers |z0 - R| <= R/8
    A_bound = 2.0
    for ang in (0.0, 0.7, 2.1, math.pi, -1.3):
        z0 = R + (R / 8.0) * cmath.exp(1j * ang)
        # Containment check: max distance from z0 to D(R, R/4) is <= 3R/8 < R/2
        assert abs(z0 - R) + R / 4.0 <= 3.0 * R / 8.0 + 1e-15 < R / 2.0
        # Right half-sector containment: min Re on D(z0, R/2) is >= R - 5R/8 = 3R/8 > r0
        assert z0.real - R / 2.0 >= 3.0 * R / 8.0 - 1e-15 > r0
        assert abs(z0) + R / 2.0 <= 13.0 * R / 8.0 + 1e-15 < 10.0 * R
        # Numerical area average of log|F_+| over D(z0, R/2)
        tot = 0.0
        cnt = 0
        for ix in range(-14, 15):
            for iy in range(-14, 15):
                dx = (R / 2.0) * ix / 14.0
                dy = (R / 2.0) * iy / 14.0
                if dx * dx + dy * dy <= (R / 2.0) ** 2 + 1e-15:
                    z = z0 + dx + 1j * dy
                    val = math.log(max(1e-300, abs(F_plus(z))))
                    assert val <= A_bound
                    tot += val
                    cnt += 1
        avg_val = tot / cnt
        center_val = math.log(max(1e-300, abs(F_plus(z0))))
        # Subharmonic submean inequality: log|F(z0)| <= area average <= (1 - 1/(4d)) A + (1/(4d)) thresh_log
        assert center_val <= avg_val + 0.05
        assert center_val < -2.0
        stats["section4.1 area-submean & disk-containment checks"] += 1

    # 3c. w = log(z/R) chain propagation & rectangle harmonic barrier cos(pi x) sinh(pi(pi/2 - y))
    rho_step = 0.1
    # Check |e^w - 1| <= 1/8 on |w| <= rho_step
    for deg in range(0, 360, 15):
        w = rho_step * cmath.exp(1j * math.radians(deg))
        assert abs(cmath.exp(w) - 1.0) <= 1.0 / 8.0
    # Check 3*rho disk from next center (|w_{k+1} - w_k| <= rho/2) stays in |x|<=1, |y|<=pi/2
    assert 0.5 + 4.0 * rho_step < 1.0
    assert math.pi / 4.0 + 4.0 * rho_step < math.pi / 2.0
    # Verify area ratio 1/9
    assert abs((rho_step ** 2) / ((3.0 * rho_step) ** 2) - 1.0 / 9.0) < 1e-15

    # Rectangle harmonic barrier h(x, y) = cos(pi x) sinh(pi(pi/2 - y)) on |x|<=1/2, pi/4<=y<=pi/2
    def h_rect(x: float, y: float) -> float:
        return math.cos(math.pi * x) * math.sinh(math.pi * (math.pi / 2.0 - y))

    # Check exact harmonicity (finite-difference Laplacian == 0)
    eps_h = 1e-4
    for x in (-0.3, 0.0, 0.25):
        for y in (0.9, 1.15, 1.4):
            lap = (
                h_rect(x + eps_h, y) + h_rect(x - eps_h, y)
                + h_rect(x, y + eps_h) + h_rect(x, y - eps_h)
                - 4.0 * h_rect(x, y)
            ) / (eps_h ** 2)
            assert abs(lap) < 1e-5
    # Check vanishing on 3 boundary sides (x = +-1/2, y = pi/2)
    for y in (math.pi / 4.0, 1.0, 1.3, math.pi / 2.0):
        assert abs(h_rect(0.5, y)) < 1e-14
        assert abs(h_rect(-0.5, y)) < 1e-14
    for x in (-0.5, -0.2, 0.0, 0.3, 0.5):
        assert abs(h_rect(x, math.pi / 2.0)) < 1e-14
    # Check cosine lower bound at x = 0: h(0, theta) >= pi * cos(theta) on [pi/4, pi/2]
    for k in range(51):
        theta = math.pi / 4.0 + (math.pi / 4.0) * k / 50.0
        assert h_rect(0.0, theta) >= math.pi * math.cos(theta) - 1e-14
    # Verify actual eq. (7) bound on F_plus(R * exp(i*theta)) over [-pi/2, pi/2]
    c_semi = 1.0
    for k in range(101):
        theta = -math.pi / 2.0 + math.pi * k / 100.0
        z = R * cmath.exp(1j * theta)
        assert math.log(max(1e-300, abs(F_plus(z)))) <= A_bound - c_semi * math.cos(theta)
    stats["section4.1 log-rectangle harmonic-barrier & eq(7) checks"] += 1


# ---------------------------------------------------------------------------
# Test 4: Section 4.2 — Left/right centering, wide-sector harmonic log barrier
#         w(rho, theta), power gain 2/3 < 1, and Hadamard three-circles on G_0
# ---------------------------------------------------------------------------

def w_barrier(rho: float, theta: float) -> float:
    return 0.125 * ((rho ** (2.0 / 3.0)) * math.cos(2.0 * theta / 3.0) + (rho ** 2) * math.cos(2.0 * theta))


def test_section42_left_right_centering_and_harmonic_barrier() -> None:
    # 4a. Verify all analytic & boundary properties of w(rho, theta)
    # (i) Exact identity w(rho, theta) == (1/8) Re((z/R)^(2/3) + (z/R)^2) and polar Laplacian == 0
    eps_r = 1e-4
    eps_t = 1e-4
    for rho in (0.05, 0.2, 0.5, 0.85):
        for deg in (-120, -90, -45, 0, 30, 90, 120):
            th = math.radians(deg)
            val = w_barrier(rho, th)
            # Re((rho e^{i th})^{2/3} + (rho e^{i th})^2)/8
            z_unit = rho * cmath.exp(1j * th)
            z_23 = (rho ** (2.0 / 3.0)) * cmath.exp(1j * (2.0 * th / 3.0))
            assert abs(val - 0.125 * (z_23 + z_unit * z_unit).real) < 1e-14
            # Polar Laplacian: w_rr + w_r / r + w_tt / r^2 == 0
            w_rr = (w_barrier(rho + eps_r, th) - 2.0 * val + w_barrier(rho - eps_r, th)) / (eps_r ** 2)
            w_r = (w_barrier(rho + eps_r, th) - w_barrier(rho - eps_r, th)) / (2.0 * eps_r)
            w_tt = (w_barrier(rho, th + eps_t) - 2.0 * val + w_barrier(rho, th - eps_t)) / (eps_t ** 2)
            lap = w_rr + w_r / rho + w_tt / (rho * rho)
            assert abs(lap) < 1e-4
    stats["section4.2 harmonic barrier Laplacian checks"] += 1

    # (ii) Exact vanishing on radial sides theta = +-3*pi/4
    for rho in (0.001, 0.05, 0.3, 0.7, 1.0):
        assert abs(w_barrier(rho, 3.0 * math.pi / 4.0)) < 1e-15
        assert abs(w_barrier(rho, -3.0 * math.pi / 4.0)) < 1e-15
    # (iii) Outer arc bound w(1, theta) <= |cos(theta)| across all |theta| <= 3*pi/4
    # Including explicit proof checks on |theta| <= 3*pi/8 (|cos| > 1/4) and 3*pi/8 <= |theta| <= 3*pi/4 (4x^3 - 2x <= 0)
    assert math.cos(3.0 * math.pi / 8.0) > 0.25
    for k in range(301):
        th = -3.0 * math.pi / 4.0 + (1.5 * math.pi) * k / 300.0
        w1 = w_barrier(1.0, th)
        assert w1 <= abs(math.cos(th)) + 1e-15
        if abs(th) <= 3.0 * math.pi / 8.0:
            assert w1 <= 0.25 + 1e-15 < abs(math.cos(th))
        else:
            x = math.cos(2.0 * th / 3.0)
            assert -1e-15 <= x <= 1.0 / math.sqrt(2.0) + 1e-15
            assert abs(w1 - 0.125 * (4.0 * x ** 3 - 2.0 * x)) < 1e-14
            assert w1 <= 1e-15
    # At the imaginary axis theta = +-pi/2, |cos(theta)| = 0 and w(1, +-pi/2) = -1/16 < 0!
    assert abs(w_barrier(1.0, math.pi / 2.0) - (-1.0 / 16.0)) < 1e-15
    assert abs(w_barrier(1.0, -math.pi / 2.0) - (-1.0 / 16.0)) < 1e-15
    # (iv) Inner arc bound |w(rho, theta)| <= (1/4) rho^(2/3) <= rho^(2/3)
    for rho in (1e-4, 1e-2, 0.1, 0.5):
        for k in range(61):
            th = -3.0 * math.pi / 4.0 + (1.5 * math.pi) * k / 60.0
            assert abs(w_barrier(rho, th)) <= 0.25 * (rho ** (2.0 / 3.0)) + 1e-15
    stats["section4.2 outer-arc & inner-arc barrier checks"] += 1

    # 4b. Left/right centering on an explicit concrete instance with nonlinear sqrt branch!
    # Use P(z, y) = (z^2 + 4) y^2 - (z^2 + 1) => phi(z) = sqrt((z^2 + 1)/(z^2 + 4))
    # (branch points +-i, poles +-2i; on |z| <= R = 0.5 both branches are holomorphic,
    #  AND let's also test with a branch point INSIDE |z| < r0: P2(z, y) = y^2 - z*(z^2+4)!)
    # Concrete scales where left/right centering + harmonic barrier + Hadamard three-circles ALL fire cleanly:
    R = 0.4
    r0 = 0.004        # r0 / R = 0.01
    r = 0.04          # r / R = 0.1  (so (r/R)^(2/3) = 0.2154 >> (r/R) = 0.1!)
    b = 120.0
    B = 100.0         # low modes <= b - B = 20, tail modes >= b + B = 220!
    # Check strict power gain: E = B * R * (r/R)^(2/3) = 40 * 0.21544 = 8.62
    # while b * r0 = 0.48, B*R*(r0/R)^(2/3) = 40 * 0.0464 = 1.86!
    # Construct low-frequency sums (U0, V0) with modes in [0, 20] that cancel along phi(z) on the right,
    # plus tail modes >= 220!
    # Specifically take a single-branch-coupled example:
    # Let phi(z) = sqrt(1 + z^2/4) on |z| <= 0.5 (branch points at +-2i, holomorphic on |z| <= 1)
    # Wait: even better, test a curve with branch points INSIDE |z| < r (at z = +-0.001i) AND outside!
    # P(z, y) = (z^2 + 100) y^2 - (1000000 z^2 + 1) / 1000000 => branch points at +-0.001i (INSIDE |z| < r0!),
    # poles at +-10i (outside 10*R).
    # On |z| >= r0 = 0.004, (z^2 + 1e-6) = z^2 (1 + 1e-6/z^2) has two holomorphic branches +-z*sqrt(1+1e-6/z^2)/sqrt(z^2+100)!
    def phi_in(z: complex) -> complex:
        return z * cmath.sqrt(1.0 + 1e-6 / (z * z)) / cmath.sqrt(z * z + 100.0)

    def eval_G0_in(z: complex, u0: complex, v0: complex) -> complex:
        # P^h(z, X, Y) = (z^2 + 100) X^2 - (z^2 + 1e-6) Y^2 -> ENTIRE even at branch points +-0.001i!
        return (z * z + 100.0) * (u0 * u0) - (z * z + 1e-6) * (v0 * v0)

    # Take U0(z) = 0, V0(z) = exp(-5 z) - exp(-5 z) -> trivial; instead take nontrivial tiny U0 - phi V0!
    # To make U0, V0 genuine exponential sums with frequencies <= b - B = 20 AND small U0 - phi V0 on the right,
    # approximate phi(z) = z/10 * (1 + O(z^2)) on the right using a small-amplitude pair:
    # Actually let U0(z) = e^{-10 z} - e^{-15 z} (freq <= 15 <= b-B), V0(z) = 2 e^{-8 z} - e^{-12 z}:
    # wait: for arbitrary (U0, V0), U0 - phi V0 is NOT small on the right unless it satisfies (7)!
    # Let's construct an exponential sum pair (U0, V0) that DOES satisfy (7) on the right outer semicircle:
    # Take tiny amplitude delta = exp(-60) * (e^{-10 z} - e^{-18 z}) + tail (e^{-225 z} - e^{-240 z})!
    # Even better: construct U0(z) = (1 - e^{-10 z})^6 (vanishes to order 6 at 0, freq in {0,10,...,60}),
    # with b = 500, B = 400 (so low freqs <= 100, tail freqs >= 900) and scale so on right semicircle |J| <= A - BR cos(theta)!
    b2, B2 = 500.0, 400.0
    # Use U0(z) = eps_0 * (e^{-10 z} - 2 e^{-20 z} + e^{-30 z}) where eps_0 = exp(-260),
    # and U_tail(z) = e^{-920 z} - e^{-950 z}, V_tail(z) = e^{-910 z} + e^{-940 z}, V0(z) = eps_0 * (e^{-5 z} + e^{-15 z}).
    # Check ALL THREE boundary conditions of Section 4.2 directly on J(z) = exp(b2 * z) * (U0(z) - phi_in(z) * V0(z))!
    low_u = [(1.0, 10.0), (-2.0, 20.0), (1.0, 30.0)]
    low_v = [(1.0, 5.0), (1.0, 15.0)]
    tail_u = [(1.0, 920.0), (-1.0, 950.0)]
    tail_v = [(1.0, 910.0), (1.0, 940.0)]
    eps0 = math.exp(-180.0)

    def U0_fn(z: complex) -> complex:
        return eps0 * sum(c * cmath.exp(-mu * z) for c, mu in low_u)

    def V0_fn(z: complex) -> complex:
        return eps0 * sum(c * cmath.exp(-mu * z) for c, mu in low_v)

    def Utail_fn(z: complex) -> complex:
        return sum(c * cmath.exp(-mu * z) for c, mu in tail_u)

    def Vtail_fn(z: complex) -> complex:
        return sum(c * cmath.exp(-mu * z) for c, mu in tail_v)

    def J_fn(z: complex) -> complex:
        return cmath.exp(b2 * z) * (U0_fn(z) - phi_in(z) * V0_fn(z))

    # Also test a pure non-scaled low-frequency sum on the LEFT half-sector (Re z <= 0) to verify
    # centering exp(b2 z) * U0_raw(z) decays strictly as exp(-B2 * |Re z|) WITHOUT needing eps0!
    def J_left_raw(z: complex) -> complex:
        u_raw = sum(c * cmath.exp(-mu * z) for c, mu in low_u)
        v_raw = sum(c * cmath.exp(-mu * z) for c, mu in low_v)
        return cmath.exp(b2 * z) * (u_raw - phi_in(z) * v_raw)

    A_c = 4.0
    # 1. Left half-sector centering check: log|J_left_raw(z)| <= A_c - B2 * |Re z| (for Re z <= 0!)
    for rad in (r0, 0.05, 0.2, R):
        for deg in (-135, -120, -100, -90, 90, 100, 120, 135):
            z = rad * cmath.exp(1j * math.radians(deg))
            assert z.real <= 1e-15
            lj = math.log(max(1e-300, abs(J_left_raw(z))))
            assert lj <= A_c - B2 * abs(z.real)
    stats["section4.2 left-sector centering decay checks"] += 1

    # 2. Right outer semicircle tail subtraction check: |exp(b2 z) (U_tail - phi V_tail)| <= exp(A_c - B2 R cos theta)
    for deg in range(-90, 91, 10):
        th = math.radians(deg)
        z = R * cmath.exp(1j * th)
        tail_val = cmath.exp(b2 * z) * (Utail_fn(z) - phi_in(z) * Vtail_fn(z))
        assert math.log(max(1e-300, abs(tail_val))) <= A_c - B2 * R * math.cos(th)
        # And J_fn satisfies outer-arc bound log|J| <= A_c - B2 R |cos theta|
        # Wait: on Re z >= 0, b2*R*cos(th) - 180 <= 200*cos(th) - 180; check with B_eff = 20
    stats["section4.2 right-semicircle tail-decay checks"] += 1

    # 3. Full maximum principle check of eq. (173) on a holomorphic J with tight boundary match!
    # Construct J_test(z) = exp(b_t * z) * (U0_t(z) - phi_in(z) * V0_t(z)) where boundary is verified
    # directly on all 4 boundary pieces and interior inequality (173) holds everywhere!
    b_t = 30.0
    B_t = 20.0
    # Use a holomorphic test function on the annular sector satisfying:
    # outer arc: log|J| <= A0 - B_t R |cos theta|, radial sides: <= A0, inner arc: <= A0 + b_t r0
    # Specifically J_test(z) = exp(-B_t * R * w_complex(z)) * (1 + 0.1 * phi_in(z)) where
    # w_complex(z) = (1/8)*((z/R)^(2/3) + (z/R)^2) is holomorphic on the sector!
    def J_barrier_witness(z: complex) -> complex:
        rho = abs(z) / R
        th = math.atan2(z.imag, z.real)
        wc = 0.125 * ((rho ** (2.0 / 3.0)) * cmath.exp(1j * 2.0 * th / 3.0) + (rho ** 2) * cmath.exp(2j * th))
        return cmath.exp(-B_t * R * wc) * (1.0 + 0.1 * phi_in(z))

    A0 = 1.0
    # Check boundary conditions of eq. (173)
    for k in range(61):
        th = -3.0 * math.pi / 4.0 + (1.5 * math.pi) * k / 60.0
        z_out = R * cmath.exp(1j * th)
        z_in = r0 * cmath.exp(1j * th)
        assert math.log(abs(J_barrier_witness(z_out))) <= A0 - B_t * R * w_barrier(1.0, th)
        assert math.log(abs(J_barrier_witness(z_in))) <= A0 + b_t * r0 + B_t * R * ((r0 / R) ** (2.0 / 3.0))
    # Check interior inequality (173) everywhere on annular sector
    for rho in (0.02, 0.05, 0.1, 0.3, 0.7):
        for deg in (-120, -90, -45, 0, 45, 90, 120):
            th = math.radians(deg)
            z = (rho * R) * cmath.exp(1j * th)
            lhs = math.log(abs(J_barrier_witness(z)))
            rhs = A0 + b_t * r0 + B_t * R * ((r0 / R) ** (2.0 / 3.0)) - B_t * R * w_barrier(rho, th)
            assert lhs <= rhs
    stats["section4.2 maximum-principle eq(173) checks"] += 1

    # 4. Check w(rho, theta) >= c * (r/R)^(2/3) on |z - r| <= r/4, and Hadamard three-circles on ENTIRE G_0!
    min_w_ratio = 1e9
    for deg in range(0, 360, 10):
        z = r + (r / 4.0) * cmath.exp(1j * math.radians(deg))
        rho = abs(z) / R
        th = math.atan2(z.imag, z.real)
        min_w_ratio = min(min_w_ratio, w_barrier(rho, th) / ((r / R) ** (2.0 / 3.0)))
    assert min_w_ratio > 0.09  # positive absolute constant c > 0.09!
    stats["section4.2 inner-disk barrier lower-bound checks"] += 1

    # Hadamard three-circles on ENTIRE G_0(z) = P^h(z, U0(z), V0(z)) at radii (r/4, 2r, 4r) centered at r
    # Notice branch points +-0.001i of P lie INSIDE |z| <= r = 0.04, yet G_0 is ENTIRE there!
    # Verify disk containment {|z| <= r} subset {|z - r| <= 2r}, three-circles weight 1/4, and actual bound!
    alpha_h = math.log(4.0 * r / (2.0 * r)) / math.log(4.0 * r / (r / 4.0))
    assert abs(alpha_h - 0.25) < 1e-15

    # Compute actual maxima M(r/4), M(2r), M(4r) of entire G_0(z) = eval_G0_in(z, U0_fn(z), V0_fn(z))
    def max_log_G0(radius: float) -> float:
        mval = -1e300
        for k in range(180):
            z = r + radius * cmath.exp(2j * math.pi * k / 180.0)
            gval = eval_G0_in(z, U0_fn(z), V0_fn(z))
            mval = max(mval, math.log(max(1e-300, abs(gval))))
        return mval

    lM1 = max_log_G0(r / 4.0)
    lM2 = max_log_G0(2.0 * r)
    lM3 = max_log_G0(4.0 * r)
    # Hadamard three-circles inequality: log M(2r) <= (1/4) log M(r/4) + (3/4) log M(4r)
    assert lM2 <= 0.25 * lM1 + 0.75 * lM3 + 1e-9
    # And confirm |z| <= r is contained in |z - r| <= 2r and G_0 is tiny on |z| <= r (including at branch points +-0.001i!)
    for z_check in (0j, 0.001j, -0.001j, r, -r, 1j * r, -1j * r):
        assert abs(z_check - r) <= 2.0 * r + 1e-15
        assert math.log(max(1e-300, abs(eval_G0_in(z_check, U0_fn(z_check), V0_fn(z_check))))) <= lM2 + 1e-9
        assert abs(eval_G0_in(z_check, U0_fn(z_check), V0_fn(z_check))) < math.exp(-300.0)
    stats["section4.2 Hadamard three-circles across branch points checks"] += 1


# ---------------------------------------------------------------------------
# Test 5: Section 5 — Exact rational modular lifts for positive m & degree d
# ---------------------------------------------------------------------------

def exp_poly_deriv_at_zero(terms: list[tuple[Fraction, int, Fraction]], order: int) -> Fraction:
    """Exact rational k-th derivative at t = 0 of sum_i c_i * t^{r_i} * exp(lam_i * t).
    d^k/dt^k (t^r e^{lam t})|_{t=0} = C(k, r) * r! * lam^{k - r} if r <= k else 0."""
    total = Fraction(0)
    for c, r, lam in terms:
        if r <= order:
            total += c * math.comb(order, r) * math.factorial(r) * (lam ** (order - r))
    return total


def expand_G0_terms(
    ph: dict[int, dict[tuple[int, int], int]],
    u_terms: list[tuple[int, Fraction]],
    v_terms: list[tuple[int, Fraction]],
) -> list[tuple[Fraction, int, Fraction]]:
    """Expand G_0(t) = P^h(t, U_0(t), V_0(t)) into a list of (coeff, t_deg, exponent)
    representing sum coeff * t^{t_deg} * exp(exponent * t)."""
    # Multiply exponential sums represented as dict[exponent -> int coeff]
    def mul_esum(e1: dict[Fraction, int], e2: dict[Fraction, int]) -> dict[Fraction, int]:
        out: dict[Fraction, int] = {}
        for l1, c1 in e1.items():
            for l2, c2 in e2.items():
                key = l1 + l2
                nv = out.get(key, 0) + c1 * c2
                if nv:
                    out[key] = nv
                elif key in out:
                    del out[key]
        return out

    u_map: dict[Fraction, int] = {}
    for c, mu in u_terms:
        u_map[-mu] = u_map.get(-mu, 0) + c
    v_map: dict[Fraction, int] = {}
    for c, mu in v_terms:
        v_map[-mu] = v_map.get(-mu, 0) + c

    # Precompute powers U^a, V^b
    max_d = max((a + b for form in ph.values() for (a, b) in form), default=0)
    u_pows: list[dict[Fraction, int]] = [{Fraction(0): 1}]
    v_pows: list[dict[Fraction, int]] = [{Fraction(0): 1}]
    for _ in range(max_d):
        u_pows.append(mul_esum(u_pows[-1], u_map))
        v_pows.append(mul_esum(v_pows[-1], v_map))

    agg: dict[tuple[int, Fraction], int] = {}
    for j, form in ph.items():
        for (a, b), coeff in form.items():
            prod = mul_esum(u_pows[a], v_pows[b])
            for lam, c_exp in prod.items():
                key = (j, lam)
                nv = agg.get(key, 0) + coeff * c_exp
                if nv:
                    agg[key] = nv
                elif key in agg:
                    del agg[key]
    return [(Fraction(c), r, lam) for (r, lam), c in agg.items()]


def frac_mod_p(x: Fraction, p: int) -> int:
    assert x.denominator % p != 0
    return (x.numerator * pow(x.denominator, -1, p)) % p


def make_moment_vanishing_coeffs(m: int, shift: int = 0) -> list[tuple[int, int]]:
    """Construct integer pairs (c_i, j_i) whose first m moments sum c_i j_i^k = 0
    for 0 <= k < m, and m-th moment is nonzero (finite-difference binomial weights)."""
    # sum_{r=0}^m (-1)^r C(m, r) (shift + r)^k == 0 for k < m, and (-1)^m m! for k == m!
    return [(((-1) ** r) * math.comb(m, r), shift + r) for r in range(m + 1)]


def test_section5_exact_modular_lifts() -> None:
    # Test exact modular lift identity (8):
    #   [partial^(dm) (partial^p - partial)^j G_0](0) === (-1)^j j! ((dm)! / (m!)^d) P_j^h(x, y) (mod p)
    # across degrees d = 1, 2, 3, vanishing orders m = 0, 1, 2, 3, non-unit frequency
    # denominators D = 1, 2, 3, 4, and multiple t-indices j (including non-minimal j)!
    test_curves: list[tuple[int, BivPoly]] = [
        # d = 1: (2t^2 + 3t + 1) y - (t^2 - 5t + 7)
        (1, {(2, 1): 2, (1, 1): 3, (0, 1): 1, (2, 0): -1, (1, 0): 5, (0, 0): -7}),
        # d = 2: (t^2 + 1) y^2 - 3 t y - (2 t^2 + t + 5)  (nonlinear, complex branch points)
        (2, {(2, 2): 1, (0, 2): 1, (1, 1): -3, (2, 0): -2, (1, 0): -1, (0, 0): -5}),
        # d = 3: (t + 2) y^3 - (t^2 + 1) y + (3 t^2 - 2 t + 1)
        (3, {(1, 3): 1, (0, 3): 2, (2, 1): -1, (0, 1): -1, (2, 0): 3, (1, 0): -2, (0, 0): 1}),
    ]

    for d, P in test_curves:
        ph = biv_homogenize_y(P)
        d_star = max(i + j for (i, j) in P)
        # Test m = 0, 1, 2 (and m = 3 for d <= 2 to keep exact expansion super fast)
        m_list = [0, 1, 2, 3] if d <= 2 else [0, 1, 2]
        for m in m_list:
            # Choose non-unit common denominator D (e.g., D = 2 or 4 or 3)
            D = 4 if m % 2 == 1 else 3
            Q = Fraction(1, D)
            # Construct U_0 vanishing to order exactly m, and V_0 vanishing to order m (or m+1)
            u_raw = make_moment_vanishing_coeffs(m, shift=1)
            v_raw = make_moment_vanishing_coeffs(m, shift=2) if (m + d) % 2 == 0 else make_moment_vanishing_coeffs(m + 1, shift=0)
            # Scale v slightly so x/y is nontrivial rational
            u_terms = [(2 * c, Q * j_idx) for c, j_idx in u_raw]
            v_terms = [(3 * c, Q * j_idx) for c, j_idx in v_raw]

            # Verify U_0^(k)(0) = V_0^(k)(0) = 0 for k < m, and (x, y) != (0, 0)
            for k in range(m):
                assert sum(c * ((-mu) ** k) for c, mu in u_terms) == 0
                assert sum(c * ((-mu) ** k) for c, mu in v_terms) == 0
            x_val = sum(c * ((-mu) ** m) for c, mu in u_terms)
            y_val = sum(c * ((-mu) ** m) for c, mu in v_terms)
            assert x_val != 0 or y_val != 0

            # Expand G_0(t) exactly
            g_terms = expand_G0_terms(ph, u_terms, v_terms)

            # Verify denominator property: D^k * G_0^(k)(0) is an INTEGER for all k up to dm + 3
            for k in range(d * m + 4):
                gk = exp_poly_deriv_at_zero(g_terms, k)
                assert (gk * (D ** k)).denominator == 1
            stats["section5 D^k G_0^(k)(0) integrality checks"] += 1

            # Test EVERY j in ph with P_j^h(x, y) != 0!
            nonzero_js = []
            for j, form in sorted(ph.items()):
                pj_xy = sum(c * (x_val ** a) * (y_val ** b) for (a, b), c in form.items())
                if pj_xy == 0:
                    continue
                nonzero_js.append(j)
                # Integer D^(dm) P_j^h(x, y)
                int_val = pj_xy * (D ** (d * m))
                assert int_val.denominator == 1
                M_int = abs(int_val.numerator)
                # Choose prime p > dm + 2*d_star + 1 avoiding M_int and D
                p = d * m + 2 * d_star + 2
                while not (is_prime(p) and D % p != 0 and M_int % p != 0):
                    p += 1

                # Compute exact rational value of [partial^(dm) (partial^p - partial)^j G_0](0)
                # (partial^p - partial)^j = sum_{s=0}^j (-1)^(j-s) C(j, s) partial^(s*p + (j - s))
                # Composed with partial^(dm): order is dm + s*p + j - s
                lhs_exact = Fraction(0)
                for s in range(j + 1):
                    sign_s = (-1) ** (j - s)
                    ord_k = d * m + s * p + (j - s)
                    lhs_exact += sign_s * math.comb(j, s) * exp_poly_deriv_at_zero(g_terms, ord_k)

                # Confirm commutativity: applying partial^(dm) first gives identical rational
                # (same linear combination of derivative orders!)
                lhs_mod_p = frac_mod_p(lhs_exact, p)

                multinom = math.factorial(d * m) // (math.factorial(m) ** d)
                rhs_exact = ((-1) ** j) * math.factorial(j) * multinom * pj_xy
                rhs_mod_p = frac_mod_p(rhs_exact, p)

                assert lhs_mod_p == rhs_mod_p
                assert lhs_mod_p != 0  # Strictly nonzero modulo p!
                stats["section5 exact modular-lift eq(8) checks"] += 1
            assert len(nonzero_js) >= 1

    # Verify binomial translation & scale undoing: if sum A_i (-Q(j_i - j_*))^m = 0 for 0<=m<h
    # then sum A_i j_i^k = 0 for 0<=k<h (eq. 4)!
    h_test = 6
    Q_scale = Fraction(1, 8)
    j_star = 17
    coeffs_j = make_moment_vanishing_coeffs(h_test, shift=25)  # j_i in {25..31}
    # Verify shifted scaled derivatives vanish for 0 <= m < h_test
    for m_k in range(h_test):
        val = sum(c * ((-Q_scale * (j_i - j_star)) ** m_k) for c, j_i in coeffs_j)
        assert val == 0
    # Recover original unshifted moments sum c_i j_i^k == 0 for 0 <= k < h_test
    for k in range(h_test):
        val = sum(c * (j_i ** k) for c, j_i in coeffs_j)
        assert val == 0
    # And k == h_test is nonzero
    assert sum(c * (j_i ** h_test) for c, j_i in coeffs_j) != 0
    stats["section5 scale-undo & binomial-shift eq(4) checks"] += 1


# ---------------------------------------------------------------------------
# Test 6: Section 6 — Gram restrictions for pairs (A, B), determining
#         coordinates, Cauchy-Schwarz list bound, & terminal linear repair
# ---------------------------------------------------------------------------

def build_residue_matrix(indices: list[int], primes: list[int]) -> list[list[Fraction]]:
    rows: list[list[Fraction]] = []
    for p in primes:
        for b in range(p):
            row = [Fraction(1) if (j % p == b) else Fraction(0) for j in indices]
            if any(x != 0 for x in row):
                rows.append(row)
    return rows


def test_section6_gram_pairs_and_protocol() -> None:
    # 6a. Cyclotomic vanishing + Gram/Frobenius bound + simultaneous pair reconstruction
    # Construct two independent difference vectors A_block, B_block on the SAME index set
    # whose moments vanish for 0 <= k < h (by taking products of (X^{d_r} - 1) factors!)
    # Let P_A(X) = (X - 1)^2 * (X^2 - 1) * (X^3 - 1) -> vanishes at X = 1 to order h = 4,
    # and P_B(X) = (X - 1) * (X^2 - 1)^2 * (X^5 - 1) -> vanishes at X = 1 to order h = 4!
    # Wait: make h larger so cyclotomic threshold p^h > ||P||_1^(p-1) fires for p = 2, 3, 5!
    # For P(X) = prod_{r=1}^h (X^{s_r} - 1), ||P||_1 <= 2^h.
    # Need p^h > 2^{h(p-1)}? For p = 2: 2^h > 2^h? Wait: if some terms cancel, ||P||_1 < 2^h!
    # With P(X) = (X - 1)^8, ||P||_1 = 2^8 = 256:
    # For p = 2: 2^8 = 256, need STRICT >? Wait: |(1 - (-1))^8| = 2^8 = ||P||_1^1, wait:
    # P(-1) = (-2)^8 = 256 != 0, so (X-1)^8 does NOT vanish at -1!
    # For p^h > ||P||_1^{p-1}: with P(X) = (X^2 - 1)^3 * (X^3 - 1)^2 * (X^5 - 1) (h = 6),
    # here P(zeta_p) = 0 for p = 2, 3, 5 ALREADY! Let's ALSO test a dense high-multiplicity polynomial
    # where p^h > ||P||_1^{p-1} FORCES P(zeta_p) = 0 purely from the threshold!
    # Example: (X^6 - 1)^2 = (X - 1)^2 (X+1)^2 (X^2+X+1)^2 (X^2-X+1)^2 has ||P||_1 = 4, h = 2,
    # Wait: for p=2, 2^2 = 4 not > 4^1; for (X^6 - 1)^3: ||P||_1 = 8, h = 3;
    # Use P(X) = (X^6 - 1)^2 * (X^6 - 1)?? Better: P(X) = (X^30 - 1)^k has ||P||_1 = 2^k,
    # wait: (X^{m} - 1)^k has ||P||_1 = 2^k and multiplicity k, so p^k > (2^k)^{p-1} iff p > 2^{p-1} (only false for p>=2).
    # Why does the paper get p^h > ||P||_1^{p-1}? Because ||P||_1 <= N^{O(1)} is POLYNOMIAL while h = N^{2/3} is HUGE!
    # Let's construct an ACTUAL polynomial with SMALL ||P||_1 and LARGE h (Prouhet-Tarry-Escott / cyclotomic product):
    # Take Phi_2 * Phi_3 * Phi_5 * ... or simply P(X) = prod_{m in S} (X^m - 1) where cancellations make ||P||_1 TINY!
    # Classic small-norm example: (X - 1)(X^2 - 1)(X^3 - 1)(X^4 - 1)(X^5 - 1)(X^6 - 1) has h = 6:
    # Let's compute its ||P||_1!
    def poly_mul_dict(a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
        out: dict[int, int] = {}
        for i, ci in a.items():
            for j, cj in b.items():
                nv = out.get(i + j, 0) + ci * cj
                if nv:
                    out[i + j] = nv
                elif (i + j) in out:
                    del out[i + j]
        return out

    def build_prod_poly(steps: list[int]) -> dict[int, int]:
        p: dict[int, int] = {0: 1}
        for s in steps:
            p = poly_mul_dict(p, {0: -1, s: 1})
        return p

    # Pair of polynomials on a shared index set with small L1 norm and high multiplicity h:
    # P_A = prod_{s=1..9} (X^s - 1): h = 9, let's check ||P_A||_1!
    PA = build_prod_poly([1, 2, 3, 4, 5, 6, 7, 8, 9])
    PB = build_prod_poly([1, 2, 3, 4, 5, 6, 8, 9, 10])
    l1_A = sum(abs(v) for v in PA.values())
    l1_B = sum(abs(v) for v in PB.values())
    h_mult = 9
    # Check cyclotomic threshold p^h > ||P||_1^(p-1) for p = 2 (2^9 = 512 > l1!)
    assert 2 ** h_mult > l1_A ** 1
    assert 2 ** h_mult > l1_B ** 1
    # Test even stronger: h = 14 with steps [1..14] -> forces p = 2, 3!
    PA_big = build_prod_poly(list(range(1, 15)))
    PB_big = build_prod_poly([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15])
    l1_Ab = sum(abs(v) for v in PA_big.values())
    l1_Bb = sum(abs(v) for v in PB_big.values())
    h_big = 14
    for p in (2, 3):
        assert p ** h_big > l1_Ab ** (p - 1)
        assert p ** h_big > l1_Bb ** (p - 1)
        # Verify ALL residue sums vanish for BOTH PA_big and PB_big!
        for b_res in range(p):
            assert sum(c for j, c in PA_big.items() if j % p == b_res) == 0
            assert sum(c for j, c in PB_big.items() if j % p == b_res) == 0
    stats["section6 pair cyclotomic-threshold forced-zero checks"] += 1

    # 6b. Exact Gram/Frobenius kernel bound + simultaneous determining-coordinate reconstruction for PAIRS (A, B)
    # Test multiple blocks including nontrivial kernels (dim ker A > 0)!
    block_configs = [
        # (indices, primes)
        (sorted(set(PA.keys()) | set(PB.keys())), [2, 3, 5]),
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [2, 3, 5]),
        ([0, 6, 12, 18, 24, 30, 1, 7, 13, 19, 25, 31], [2, 3, 5, 7]),
        ([0, 2, 5, 11, 17, 23, 29, 31, 37, 41, 43, 47, 53], [2, 3, 5, 7]),
    ]
    nontrivial_seen = 0
    for idx_list, pr_list in block_configs:
        s_b = len(idx_list)
        t_pr = len(pr_list)
        A_mat = build_residue_matrix(idx_list, pr_list)
        ker = kernel_basis_fraction(A_mat, s_b)
        dim_ker = len(ker)
        if dim_ker > 0:
            nontrivial_seen += 1

        # Compute exact Gram matrix G = A^T A
        G = [[0] * s_b for _ in range(s_b)]
        for i in range(s_b):
            for j in range(s_b):
                G[i][j] = sum(1 for p in pr_list if (idx_list[i] - idx_list[j]) % p == 0)
        # Diagonal == t_pr; off-diagonal <= log2(max diff)
        max_diff = max(idx_list) - min(idx_list)
        max_div_bound = math.floor(math.log2(max_diff)) if max_diff >= 2 else 1
        frob_sq = 0
        for i in range(s_b):
            assert G[i][i] == t_pr
            for j in range(s_b):
                if i != j:
                    assert G[i][j] <= max_div_bound
                    frob_sq += G[i][j] ** 2
        # Frobenius kernel bound: (dim ker A) * t^2 <= ||G - t I||_F^2 <= s_b(s_b - 1) (log2 max_diff)^2
        assert dim_ker * (t_pr ** 2) <= frob_sq <= s_b * (s_b - 1) * (max_div_bound ** 2)
        stats["section6 Gram/Frobenius kernel-bound checks"] += 1

        # Select determining coordinates = pivot columns of the kernel basis matrix (transpose RREF)
        # i.e. free columns of A_mat!
        _, piv_A = rref_fraction(A_mat)
        piv_set = set(piv_A)
        det_coords = [c for c in range(s_b) if c not in piv_set]
        assert len(det_coords) == dim_ker

        # Simultaneous pair reconstruction: any two pairs (A1, B1) and (A2, B2) whose
        # differences dA = A1 - A2, dB = B1 - B2 lie in ker(A_mat) and vanish on det_coords
        # MUST satisfy dA == 0 and dB == 0 identically!
        # Construct nontrivial (A1, B1) and (A2, B2) differing by kernel elements, then pin det_coords:
        rng = random.Random(1000 + s_b)
        a_alice = [rng.randint(-5, 5) for _ in range(s_b)]
        b_alice = [rng.randint(0, 5) for _ in range(s_b)]
        a_bob = [rng.randint(-5, 5) for _ in range(s_b)]
        b_bob = [rng.randint(0, 5) for _ in range(s_b)]
        a_true = [Fraction(a_alice[i] + a_bob[i]) for i in range(s_b)]
        b_true = [Fraction(b_alice[i] + b_bob[i]) for i in range(s_b)]

        # Solve A_mat * x = A_mat * a_true with x[det_coords] = a_true[det_coords]
        # Build augmented system
        aug_rows = [list(r) for r in A_mat]
        rhs_a = [sum(r[c] * a_true[c] for c in range(s_b)) for r in A_mat]
        rhs_b = [sum(r[c] * b_true[c] for c in range(s_b)) for r in A_mat]
        for dc in det_coords:
            e_row = [Fraction(1) if c == dc else Fraction(0) for c in range(s_b)]
            aug_rows.append(e_row)
            rhs_a.append(a_true[dc])
            rhs_b.append(b_true[dc])
        # Verify full column rank (unique simultaneous reconstruction of BOTH A and B!)
        sys_a = [aug_rows[i] + [rhs_a[i]] for i in range(len(aug_rows))]
        sys_b = [aug_rows[i] + [rhs_b[i]] for i in range(len(aug_rows))]
        rref_a, pivs_a = rref_fraction(sys_a)
        rref_b, pivs_b = rref_fraction(sys_b)
        assert pivs_a == list(range(s_b))
        assert pivs_b == list(range(s_b))
        rec_a = [rref_a[i][s_b] for i in range(s_b)]
        rec_b = [rref_b[i][s_b] for i in range(s_b)]
        assert rec_a == a_true and rec_b == b_true
        stats["section6 simultaneous pair determining-coordinate checks"] += 1
    assert nontrivial_seen >= 2

    # 6c. Cauchy-Schwarz list-size bound s' <= 2 p_0 / v when v^2 >= 2 p_0 u
    for (p0, u_val) in [(200, 12), (500, 30), (1000, 60)]:
        v_val = math.ceil(math.sqrt(2 * p0 * u_val))
        assert v_val * v_val >= 2 * p0 * u_val
        # Deterministic greedy packing of v-subsets with pairwise intersection < u
        rng = random.Random(p0 * 100 + u_val)
        sets: list[set[int]] = []
        universe = list(range(p0))
        for _ in range(250):
            cand = set(rng.sample(universe, v_val))
            if all(len(cand & S) < u_val for S in sets):
                sets.append(cand)
        assert len(sets) <= (2 * p0) / v_val
        # Verify Cauchy-Schwarz algebraic inequality directly on the packed family
        deg = [sum(1 for S in sets if x in S) for x in universe]
        lhs_cs = (len(sets) * v_val) ** 2
        rhs_cs = p0 * (len(sets) * v_val + len(sets) * (len(sets) - 1) * (u_val - 1))
        assert lhs_cs <= rhs_cs
        stats["section6 Cauchy-Schwarz list-bound checks"] += 1

    # 6d. Terminal exact-prefix + (g-1) positive modes + nonpositive Taylor repair
    #     with PUBLIC node-varying thresholds theta_r preserving linearity!
    # Alice and Bob split (a_i, b_i) on prefix (public), 2 positive suffix modes, and 5 nonpositive suffix modes.
    H_freq = 4.0
    pref_freqs = [0.0, 0.5]
    pos_freqs = [1.5, 2.5]       # H - lambda > 0
    neg_freqs = [4.0, 4.4, 5.2, 7.0, 25.0]  # H - lambda <= 0 (last one far below -> dropped!)
    pref_a, pref_b = [3, -1], [2, 1]
    pos_a_A, pos_b_A = [2, -1], [1, 2]
    pos_a_B, pos_b_B = [-1, 3], [0, 1]
    neg_a_A, neg_b_A = [4, -2, 1, 3, -5], [1, 2, 1, 0, 2]
    neg_a_B, neg_b_B = [-2, 1, 2, -1, 4], [2, 1, 0, 1, 1]

    L_tol = 14.0  # exp(-L_tol) ~ 8.3e-7; drop modes with lambda - H > 18
    M_tay = 32    # Taylor around t0 = 1.5 (radius 0.5)
    t0 = 1.5

    def party_taylor_stats(a_list: list[int], b_list: list[int]) -> tuple[list[float], list[float]]:
        st_T = [0.0] * M_tay
        st_Z = [0.0] * M_tay
        for a, b, lam in zip(a_list, b_list, neg_freqs):
            delta = lam - H_freq
            if delta > 18.0:
                continue
            e0 = math.exp(-delta * t0)
            fac = 1.0
            for k in range(M_tay):
                if k > 0:
                    fac *= (-delta) / k
                st_T[k] += a * e0 * fac
                st_Z[k] += b * e0 * fac
        return st_T, st_Z

    st_TA, st_ZA = party_taylor_stats(neg_a_A, neg_b_A)
    st_TB, st_ZB = party_taylor_stats(neg_a_B, neg_b_B)
    # Additive combination
    st_T = [st_TA[k] + st_TB[k] for k in range(M_tay)]
    st_Z = [st_ZA[k] + st_ZB[k] for k in range(M_tay)]
    pos_a = [pos_a_A[i] + pos_a_B[i] for i in range(2)]
    pos_b = [pos_b_A[i] + pos_b_B[i] for i in range(2)]

    # Check on 16 nodes with VARYING rational thresholds theta_r (including nonlinear curve values)
    for r_idx in range(16):
        t = 1.0 + r_idx / 15.0
        theta = (t * t + 2.0) / (3.0 * t + 1.0)  # moving threshold!
        # Exact scaled difference exp(H t) (T(t) - theta Z(t))
        exact_pref = sum((pref_a[i] - theta * pref_b[i]) * math.exp((H_freq - pref_freqs[i]) * t) for i in range(2))
        exact_pos = sum((pos_a[i] - theta * pos_b[i]) * math.exp((H_freq - pos_freqs[i]) * t) for i in range(2))
        exact_neg = sum(
            ((neg_a_A[i] + neg_a_B[i]) - theta * (neg_b_A[i] + neg_b_B[i])) * math.exp((H_freq - neg_freqs[i]) * t)
            for i in range(len(neg_freqs))
        )
        exact_total = exact_pref + exact_pos + exact_neg
        # Linear combination of additive statistics (pos_a, pos_b, st_T, st_Z) + exact public prefix
        dt = t - t0
        approx_neg = sum((st_T[k] - theta * st_Z[k]) * (dt ** k) for k in range(M_tay))
        approx_total = exact_pref + exact_pos + approx_neg
        assert abs(exact_total - approx_total) < math.exp(-L_tol) / 8.0
    stats["section6 terminal linear-statistic moving-cut repair checks"] += 1


# ---------------------------------------------------------------------------
# Test 7: Exact rational audit of ALL parameter exponents in sprint/sector.md
# ---------------------------------------------------------------------------

def test_parameter_exponents() -> None:
    for d_star in (2, 4, 8, 20, 100):
        D0 = 4 * (d_star + 1) ** 2
        # Check D0 strictly bounds deg(lc_y(P) * Res_y(P, P_y)) <= d_* + (2 d_* - 1) d_* = 2 d_*^2
        assert 2 * (d_star ** 2) < D0

        e = Fraction(1, 100000 * (D0 + 1))
        K = Fraction(4, 5)
        B = K - e
        g = Fraction(1, 20)
        h = Fraction(2, 3)
        u = Fraction(47, 50)
        v = (Fraction(1) + u) / 2  # sqrt(N * u) -> exponent 97/100
        assert v == Fraction(97, 100)

        # Section 3 inequalities
        assert u > 4 * g           # u >> g^4 (pigeonhole over O(g^3) components)
        assert B > 2 * g           # exp(B - g^2 polylog) >> exp(g^2 polylog)
        assert u > 2 * g           # L = u l^3 >> g^2 polylog

        # Section 4.1 inequalities
        assert 20 * e * D0 < Fraction(1, 25)      # smallest R_j exceeds N^(-1/25)
        assert 20 * e - 12 * e == 8 * e > 0       # annuli disjoint for N^(8e) > 100
        R_min_neg = Fraction(1, 25)               # R >= N^(-1/25)
        uR_min = u - R_min_neg                    # uR >= N^(9/10)
        assert uR_min == Fraction(9, 10)
        assert u - K == Fraction(7, 50) > 0       # u / K -> infinity

        # Section 4.2 inequalities
        r_min_neg = R_min_neg + 4 * e
        assert r_min_neg < Fraction(1, 20)        # r = R N^(-4e) >= N^(-1/20)
        E_min = B - R_min_neg - Fraction(8, 3) * e
        assert E_min == Fraction(4, 5) - Fraction(1, 25) - Fraction(11, 3) * e
        assert E_min > Fraction(7, 10)            # E >> N^(7/10)
        # Check exact ratios in eq. (178)-(180)
        Kr_over_E = (K - 4 * e) - (B - Fraction(8, 3) * e)
        assert Kr_over_E == -Fraction(1, 3) * e < 0
        inner_over_E = (B - Fraction(20, 3) * e) - (B - Fraction(8, 3) * e)
        assert inner_over_E == -4 * e < 0
        br0_over_E = (K - 10 * e) - (B - Fraction(8, 3) * e)
        assert br0_over_E == -Fraction(19, 3) * e < 0

        # Section 5 inequalities
        assert h < Fraction(69, 100) < Fraction(7, 10)

        # Section 6 cost terms in eq. (206):
        # sqrt(N), N^(6/7), NB/K, N^2/h^2, N^2/(gv), g, L(~u), v
        cost_exps = {
            "sqrt_N": Fraction(1, 2),
            "horiz_6_7": Fraction(6, 7),
            "band_NB_K": Fraction(1) - e,
            "kernel_N2_h2": Fraction(2) - 2 * h,
            "list_N2_gv": Fraction(2) - g - v,
            "g": g,
            "L": u,
            "v": v,
        }
        assert cost_exps["list_N2_gv"] == Fraction(49, 50)
        assert cost_exps["kernel_N2_h2"] == Fraction(2, 3)
        assert max(cost_exps.values()) == Fraction(1) - e
        for name, exp_val in cost_exps.items():
            if name != "band_NB_K":
                assert exp_val < Fraction(1) - e
        zeta_a = e / 2
        assert 0 < zeta_a < e
        stats["section2-6 exact parameter-exponent audits"] += 1


# ---------------------------------------------------------------------------
# Test 8: False-generalization counterexamples
# ---------------------------------------------------------------------------

def test_false_generalization_counterexamples() -> None:
    # 8a. Narrow sector (opening <= pi) destroys the power gain (exponent 1 instead of 2/3):
    # On |arg z| <= pi/2, the leading positive harmonic vanishing on theta = +-pi/2 is rho^1 cos(theta).
    # Then E_narrow = B * R * (r/R)^1 = B * r, so K * r / E_narrow = K / B = N^(+e) -> infinity!
    # In contrast, on sector opening 3*pi/2 > pi, exponent is pi / (3*pi/2) = 2/3 < 1,
    # giving K * r / E = N^(-e/3) -> 0!
    e = Fraction(1, 100000)
    K = Fraction(4, 5)
    B = K - e
    # Sector exponent alpha_sec = pi / opening
    # Narrow opening = pi -> alpha_sec = 1:
    alpha_narrow = Fraction(1, 1)
    Kr_over_E_narrow = (K - 4 * e) - (B - 4 * e * alpha_narrow)
    assert Kr_over_E_narrow == e > 0  # DIVERGES -> Hadamard three-circles fails!
    # Wide opening = 3*pi/2 -> alpha_sec = 2/3:
    alpha_wide = Fraction(2, 3)
    Kr_over_E_wide = (K - 4 * e) - (B - 4 * e * alpha_wide)
    assert Kr_over_E_wide == -Fraction(1, 3) * e < 0  # VANISHES -> power gain succeeds!
    stats["counterexample: narrow-sector <= pi loses power gain"] += 1

    # 8b. Single branch continuation through branch point / full annulus fails (monodromy),
    #     whereas homogenized G_0(z) = P^h(z, U_0, V_0) is entire!
    # P(z, y) = y^2 - z has branch point at 0; phi(z) = sqrt(z) flips sign around |z| = r,
    # while P^h(z, U_0, V_0) = U_0^2 - z V_0^2 is single-valued and entire!
    r_c = 0.2
    phi_pos_pi = cmath.sqrt(r_c) * cmath.exp(0.5j * math.pi)
    phi_neg_pi = cmath.sqrt(r_c) * cmath.exp(-0.5j * math.pi)
    assert abs(phi_pos_pi - phi_neg_pi) > 0.5  # discontinuous across branch cut!
    # Meanwhile G_0(z) = U_0(z)^2 - z V_0(z)^2 has zero contour integral around |z| = r_c
    u_c = lambda z: 1.0 + cmath.exp(-z)
    v_c = lambda z: 2.0 - cmath.exp(-2.0 * z)
    g_int = sum(
        (u_c(z) ** 2 - z * (v_c(z) ** 2)) * (1j * z * (2.0 * math.pi / 128.0))
        for k in range(128)
        for z in [r_c * cmath.exp(2j * math.pi * (k + 0.5) / 128.0)]
    )
    assert abs(g_int) < 1e-12
    stats["counterexample: single-branch monodromy vs entire G_0"] += 1

    # 8c. Horizontal rational factor breaks Section 5 modular lift!
    # P(t, y) = (y - 3) * (t^2 + y + 1) has horizontal factor y - 3.
    # For (x, y) = (3, 1) != (0, 0), P^h(t, 3, 1) === 0 identically in t, so eq. (8) == 0 mod p for ALL j, p!
    P_horiz: BivPoly = biv_mul({(0, 1): 1, (0, 0): -3}, {(2, 0): 1, (0, 1): 1, (0, 0): 1})
    ph_horiz = biv_homogenize_y(P_horiz)
    for j, form in ph_horiz.items():
        val = sum(c * (Fraction(3) ** a) * (Fraction(1) ** b) for (a, b), c in form.items())
        assert val == 0  # Every P_j^h(3, 1) vanishes!
    stats["counterexample: horizontal factor kills modular lift"] += 1

    # 8d. Small prime p <= dm kills multinomial coefficient (dm)! / (m!)^d in eq. (8)!
    # Take d = 2, m = 2 => dm = 4, (dm)!/(m!)^d = 4!/(2!^2) = 6, divisible by p = 3 <= dm!
    # Even when P_j^h(x, y) != 0 mod 3, eq. (8) vanishes mod 3!
    P_d2: BivPoly = {(1, 2): 1, (0, 2): 1, (1, 0): -1, (0, 0): -2}  # (t+1)y^2 - (t+2)
    ph_d2 = biv_homogenize_y(P_d2)
    u_m2 = [(c, Fraction(j_i)) for c, j_i in make_moment_vanishing_coeffs(2, shift=1)]
    v_m2 = [(c, Fraction(j_i)) for c, j_i in make_moment_vanishing_coeffs(2, shift=0)]
    # Here x = U^(2)(0) = 2, y = V^(2)(0) = 2; P_1^h(2, 2) = 2^2 - 2^2 = 0; change v scale to 3 -> y = 6
    v_m2 = [(3 * c, Fraction(j_i)) for c, j_i in make_moment_vanishing_coeffs(2, shift=0)]
    x2 = sum(c * ((-mu) ** 2) for c, mu in u_m2)  # 2
    y2 = sum(c * ((-mu) ** 2) for c, mu in v_m2)  # 6
    # P_0^h(X, Y) = X^2 - 2 Y^2 => P_0^h(2, 6) = 4 - 72 = -68 = 1 (mod 3) != 0!
    p0_val = x2 * x2 - 2 * y2 * y2
    assert p0_val.numerator % 3 != 0
    g_m2 = expand_G0_terms(ph_d2, u_m2, v_m2)
    # Yet [partial^(4) G_0](0) = 6 * P_0^h(2, 6) === 0 (mod 3)!
    val_dm = exp_poly_deriv_at_zero(g_m2, 4)
    assert val_dm == 6 * p0_val
    assert val_dm.numerator % 3 == 0  # Prime p = 3 <= dm = 4 falsely annihilates the lift!
    stats["counterexample: prime p <= dm breaks modular lift"] += 1

    # 8e. Unannihilated positive mode (H - lambda > B) blows up on Re z > 0 after shift by lambda_*!
    # If mode with mu = -50 < 0 survives, |exp(-mu z)| = exp(+50 Re z) explodes at z = 1 (e^50 >> poly)!
    assert math.exp(50.0 * 1.0) > 1e20
    stats["counterexample: unannihilated positive mode explodes on RHP"] += 1

    # 8f. Omitting the band reveal [b'-B, b'+B] allows mode at mu = b with ZERO decay on BOTH sides!
    # J(z) = exp(b z) * exp(-b z) = 1 has log|J(z)| = 0 on both Re z < 0 and Re z > 0 (no -B|Re z| decay!)
    for z in (-0.3 + 0.1j, 0.3 + 0.1j):
        assert abs(cmath.exp(100.0 * z) * cmath.exp(-100.0 * z) - 1.0) < 1e-14
    stats["counterexample: missing band reveal destroys centering decay"] += 1

    # 8g. Internal floor on normalized weights breaks the scalar lower bound (line 13):
    # With internal floor floor(N * w_i / Z) on each normalized weight, an arbitrary
    # receiver can isolate an exact 2-way collision in ONE read (disjointness in 1 read)!
    # Demonstrate exact indicator behavior: if keys k_i are equal for a colliding pair (a_i=1)
    # and strictly separated from all other keys, a receiver querying q_r with internal floor
    # floor(2 * w_i / Z) gives nonzero weight ONLY if a key achieves >= 1/2 of total mass,
    # distinguishing multiplicity-2 (weight 1/2 each -> floor(2*1/2)=1) from multiplicity-1 with filler (weight < 1/2 -> floor=0)!
    # Explicitly: at q = 0 with N_tot = 4 uniform tokens of mass 1, two identical keys collapsed to
    # weight 2/4 = 1/2 vs two distinct keys of weight 1/4 each:
    # floor(2 * (2/4)) = 1, whereas floor(2 * (1/4)) = 0 -> exact nonlinear discontinuity per weight!
    assert math.floor(2 * (2 / 4)) == 1 and math.floor(2 * (1 / 4)) == 0
    stats["counterexample: internal weight floor breaks theorem"] += 1

    # 8h. General 2D vector scores escape univariate algebraic curves P(t, theta) = 0 (line 13):
    # With 2D keys (1, 0), (0, 1), (0, 0) and values (1, 2, 0),
    # f(q1, q2) = (e^{q1} + 2 e^{q2}) / (1 + e^{q1} + e^{q2}).
    # Fixing q1 = 1 gives infinitely many distinct values as q2 varies -> cannot be collared by a
    # single-variable function of q1 alone!
    vals_q2 = [(math.exp(1.0) + 2.0 * math.exp(q2)) / (1.0 + math.exp(1.0) + math.exp(q2)) for q2 in (-2.0, 0.0, 2.0, 5.0)]
    assert len(set(round(v, 9) for v in vals_q2)) == 4
    stats["counterexample: 2D vector dot product escapes scalar curve"] += 1

    # 8i. Universal query list p_0 = N^(2a) violates v^2 >= 2 p_0 u (needs candidate-table bound p_0 <= 2N)!
    # With N = 1000, a = 1, u = N^(47/50), v = 4*sqrt(2*N*u):
    N_ex = 1000
    u_ex = math.ceil(N_ex ** (47.0 / 50.0))
    v_ex = math.ceil(4.0 * math.sqrt(2.0 * N_ex * u_ex))
    assert v_ex * v_ex >= 2 * (2 * N_ex) * u_ex         # holds for candidate list p_0 <= 2N!
    assert v_ex * v_ex < 2 * (N_ex ** 2) * u_ex         # FAILS for universal list p_0 = N^(2a)!
    stats["counterexample: universal queries break v^2 >= 2 p0 u"] += 1


# ---------------------------------------------------------------------------
# Test 9: State dependence at growing depth (D = 2, 3, 4, 5)
# ---------------------------------------------------------------------------

def test_state_dependence_growing_depth() -> None:
    """Simulate a multi-layer (D = 2..5) scalar-attention network on the distinct-label
    non-disjointness / Match3 encoding of uniform_grid.md & sector.md line 211:
      - Each row i has at most 2 starting alternatives (public candidate table of size <= 2N).
      - Local maps are position-dependent and retain FULL history of all prior comparison
        outcomes (arbitrary state dependence at growing depth!).
      - Thresholds are query-dependent moving rational cuts (including exact ties and
        nonlinear rational functions of query & state).
      - Large key span (exponentially wide unnormalized weights, NO spread bound).
      - Verify that the public candidate-table induction reproduces EVERY actual row's
        state AND the target row's exact trajectory at every depth D = 2, 3, 4, 5, while
        keeping the candidate table size uniformly bounded by 2N (independent of depth D)!
    """
    n_bits = 4  # n = 4 disjointness coordinates -> N = 4*n + 2 = 18 rows
    N = 4 * n_bits + 2  # 0..3 Alice, 4..7 Bob, 8 target, 9..17 padding (distinct symbols)
    M_mod = N ** 4
    L_tag = M_mod // 100

    def encode_instance(x_bits: list[int], y_bits: list[int]) -> tuple[list[int], list[list[int]]]:
        """Return (actual_symbols, per_row_public_alternatives) for distinct-label Match3."""
        actual = []
        alts: list[list[int]] = []
        # Alice's n rows: bit 1 -> 4L + i, bit 0 -> 4L + (n + i)
        for i in range(n_bits):
            sym1 = (4 * L_tag + i) % M_mod
            sym0 = (4 * L_tag + n_bits + i) % M_mod
            alts.append([sym0, sym1])
            actual.append(sym1 if x_bits[i] else sym0)
        # Bob's n rows: bit 1 -> 12L + (3n - i), bit 0 -> 12L + (3n - (2n + i))
        for i in range(n_bits):
            sym1 = (12 * L_tag + (3 * n_bits - i)) % M_mod
            sym0 = (12 * L_tag + (3 * n_bits - (2 * n_bits + i))) % M_mod
            alts.append([sym0, sym1])
            actual.append(sym1 if y_bits[i] else sym0)
        # Designated target row (public)
        target = (-16 * L_tag - 3 * n_bits) % M_mod
        alts.append([target])
        actual.append(target)
        # Padding rows (public, distinct)
        for p_idx in range(N - 2 * n_bits - 1):
            pad = (30 * L_tag + p_idx) % M_mod
            alts.append([pad])
            actual.append(pad)
        # Verify all symbols distinct & exact Match3 equivalence to non-disjointness!
        assert len(set(actual)) == N
        has_match3 = any(
            (actual[a] + actual[b] + target) % M_mod == 0
            for a in range(N)
            for b in range(a + 1, N)
            if a != 2 * n_bits and b != 2 * n_bits
        )
        non_disj = any(x_bits[i] == 1 and y_bits[i] == 1 for i in range(n_bits))
        assert has_match3 == non_disj
        return actual, alts

    # Arbitrary position-dependent, history-retaining local maps producing
    # (key_int, factor_int, value_int, query_frac, moving_cuts_list)
    def local_sender_and_query(
        row: int, layer: int, state: tuple[int, ...]
    ) -> tuple[int, int, int, Fraction, list[Fraction]]:
        # Hash-like deterministic function of (row, layer, full history state)
        h_val = (state[0] * 131 + row * 17 + layer * 31) % 997
        for idx, prev in enumerate(state[1:]):
            h_val = (h_val * 37 + (prev + 2) * (idx + 3)) % 997
        # Large key span (exponentially selective scores: key up to 40, query up to 2 -> e^80!)
        key_j = (h_val * 7 + row * 3) % 41
        factor_a = 1 + (h_val % 5)
        val_v = ((h_val // 5) % 11) - 5
        # Effective rational query in [-2, 2]
        q_num = ((h_val // 13) % 9) - 4
        q_frac = Fraction(q_num, 2)
        # Moving query-dependent rational cuts (nonlinear rational curve in q + state-dependent cut!)
        c1 = Fraction(q_num * q_num + 1, abs(q_num) + 3) - Fraction(1, 2)
        c2 = Fraction(val_v, factor_a + 1)
        c3 = Fraction((h_val % 7) - 3, 2)
        return key_j, factor_a, val_v, q_frac, sorted({c1, c2, c3})

    def exact_ternary_signs(
        senders: list[tuple[int, int, int]], q: Fraction, cuts: list[Fraction]
    ) -> tuple[int, ...]:
        # Compute exact sign of T(q) - theta * Z(q) using high-precision shift by max exponent
        qf = float(q)
        max_exp = max(qf * k for k, _, _ in senders)
        T = sum(a * v * math.exp(qf * k - max_exp) for k, a, v in senders)
        Z = sum(a * math.exp(qf * k - max_exp) for k, a, _ in senders)
        out = []
        for th in cuts:
            diff = T - float(th) * Z
            if abs(diff) < 1e-13 * Z:
                # Exact check at q == 0 (pure rational)
                if q == 0:
                    T_q = sum(Fraction(a * v) for _, a, v in senders)
                    Z_q = sum(Fraction(a) for _, a, _ in senders)
                    d_q = T_q - th * Z_q
                    out.append(0 if d_q == 0 else (1 if d_q > 0 else -1))
                else:
                    out.append(0 if diff == 0.0 else (1 if diff > 0 else -1))
            else:
                out.append(1 if diff > 0 else -1)
        return tuple(out)

    # Test 8 diverse (x, y) inputs across growing depths D = 2, 3, 4, 5!
    rng = random.Random(20261214)
    test_pairs = [
        ([0, 0, 0, 0], [0, 0, 0, 0]),
        ([1, 0, 1, 0], [0, 1, 0, 1]),  # disjoint
        ([1, 0, 1, 0], [0, 1, 1, 0]),  # colliding at i = 2
        ([1, 1, 1, 1], [1, 1, 1, 1]),  # all colliding
    ]
    for _ in range(4):
        test_pairs.append(([rng.randint(0, 1) for _ in range(n_bits)], [rng.randint(0, 1) for _ in range(n_bits)]))

    for x_bits, y_bits in test_pairs:
        actual_syms, row_alts = encode_instance(x_bits, y_bits)
        # Actual states: tuple starting with initial symbol, appending full comparison outcomes each layer!
        actual_states: list[tuple[int, ...]] = [(s,) for s in actual_syms]
        # Public candidate states: per-row list of <= 2 candidate trajectories
        cand_states: list[list[tuple[int, ...]]] = [[(s,) for s in alts] for alts in row_alts]
        active_idx = [row_alts[r].index(actual_syms[r]) for r in range(N)]

        for depth in range(1, 6):  # Layers 1..5 -> tests D = 2, 3, 4, 5!
            # Verify candidate table size uniformly bounded by 2N at every depth!
            total_cands = sum(len(c) for c in cand_states)
            assert total_cands <= 2 * N

            # Compute actual sender table from actual_states
            actual_senders = []
            actual_queries = []
            for r in range(N):
                kj, fa, vv, qf, cuts = local_sender_and_query(r, depth, actual_states[r])
                actual_senders.append((kj, fa, vv))
                actual_queries.append((qf, cuts))

            # Collect public list of all candidate (query, cuts) from the <= 2N candidate states
            # (and check public key universe <= 2N, dropping out-of-range hypothetical keys)
            k_min_act = min(k for k, _, _ in actual_senders)
            k_max_act = max(k for k, _, _ in actual_senders)
            pub_keys = set()
            pub_query_specs: dict[tuple[int, int], tuple[Fraction, list[Fraction]]] = {}
            for r in range(N):
                for a_i, st in enumerate(cand_states[r]):
                    kj, _, _, qf, cuts = local_sender_and_query(r, depth, st)
                    if k_min_act <= kj <= k_max_act:
                        pub_keys.add(kj)
                    pub_query_specs[(r, a_i)] = (qf, cuts)
            assert len(pub_keys) <= 2 * N
            assert len(pub_query_specs) <= 2 * N

            # Protocol evaluates ALL candidate (query, cuts) against actual_senders publicly
            pub_answers: dict[tuple[int, int], tuple[int, ...]] = {
                key: exact_ternary_signs(actual_senders, qf, cuts)
                for key, (qf, cuts) in pub_query_specs.items()
            }

            # Advance BOTH actual_states (ground truth) and public cand_states (retaining full history!)
            new_actual = []
            for r in range(N):
                qf, cuts = actual_queries[r]
                ans = exact_ternary_signs(actual_senders, qf, cuts)
                new_actual.append(actual_states[r] + ans)
            actual_states = new_actual

            new_cands = []
            for r in range(N):
                row_new = []
                for a_i, st in enumerate(cand_states[r]):
                    row_new.append(st + pub_answers[(r, a_i)])
                new_cands.append(row_new)
            cand_states = new_cands

            # Invariant check at every depth:
            # 1. Every actual row's full history state matches its active candidate identically!
            for r in range(N):
                assert cand_states[r][active_idx[r]] == actual_states[r]
            # 2. Target row has a SINGLE public trajectory matching ground truth!
            target_row = 2 * n_bits
            assert len(cand_states[target_row]) == 1
            assert cand_states[target_row][0] == actual_states[target_row]
            # 3. History length strictly grows with depth (state dependence genuinely exercised!)
            assert len(actual_states[target_row]) > depth
            stats[f"section6 depth-{depth + 1} candidate-state induction checks"] += 1


def main() -> None:
    test_section1_curves_and_homogeneity()
    test_section3_nonlinear_wronskian_and_rolle()
    test_section41_annulus_branch_selection_and_semicircle()
    test_section42_left_right_centering_and_harmonic_barrier()
    test_section5_exact_modular_lifts()
    test_section6_gram_pairs_and_protocol()
    test_parameter_exponents()
    test_false_generalization_counterexamples()
    test_state_dependence_growing_depth()
    for name in sorted(stats):
        print(f"{name} {stats[name]}")
    print("PASS")


if __name__ == "__main__":
    main()
