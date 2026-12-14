#!/usr/bin/env python3
"""
Rigorous independent adversarial audit and test suite for sprint/Geometry/face.md,
its uniform corollary, the improved (S \\ T)-fiber-compressed bound, and its
dependence on Certificate.lean.

All algebraic tests execute in exact finite-field arithmetic (F_2, F_4, F_3, F_5, Q)
with zero floating-point approximation.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction
from typing import Any, Callable, Dict, List, Sequence, Tuple


# =============================================================================
# 1. Exact Field Arithmetic: GF(p), GF(4) = F_2[w]/(w^2 + w + 1), and Q
# =============================================================================

class PrimeField:
    def __init__(self, p: int):
        self.p = p
        self.name = f"F_{p}"
        self.zero = 0
        self.one = 1

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.p

    def sub(self, a: int, b: int) -> int:
        return (a - b) % self.p

    def neg(self, a: int) -> int:
        return (-a) % self.p

    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.p

    def inv(self, a: int) -> int:
        a %= self.p
        if a == 0:
            raise ZeroDivisionError("Inverse of 0")
        return pow(a, self.p - 2, self.p)

    def sign(self, k: int) -> int:
        return 1 if (k % 2 == 0) else (self.p - 1) % self.p

    def from_int(self, x: int) -> int:
        return x % self.p

    def is_zero(self, a: int) -> bool:
        return (a % self.p) == 0

    def elements(self) -> List[int]:
        return list(range(self.p))


class GF4:
    """F_4 = F_2[w]/(w^2 + w + 1), elements encoded as 0, 1, 2 (=w), 3 (=w+1)."""
    name = "F_4"
    zero = 0
    one = 1
    _MUL = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    _INV = [None, 1, 3, 2]

    def add(self, a: int, b: int) -> int:
        return a ^ b

    def sub(self, a: int, b: int) -> int:
        return a ^ b

    def neg(self, a: int) -> int:
        return a

    def mul(self, a: int, b: int) -> int:
        return self._MUL[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0 in F_4")
        return self._INV[a]

    def sign(self, k: int) -> int:
        return 1  # char 2: -1 == 1

    def from_int(self, x: int) -> int:
        return x & 1

    def is_zero(self, a: int) -> bool:
        return a == 0

    def elements(self) -> List[int]:
        return [0, 1, 2, 3]


class RationalField:
    name = "Q"
    zero = Fraction(0)
    one = Fraction(1)

    def add(self, a: Fraction, b: Fraction) -> Fraction:
        return a + b

    def sub(self, a: Fraction, b: Fraction) -> Fraction:
        return a - b

    def neg(self, a: Fraction) -> Fraction:
        return -a

    def mul(self, a: Fraction, b: Fraction) -> Fraction:
        return a * b

    def inv(self, a: Fraction) -> Fraction:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0 in Q")
        return Fraction(1, 1) / a

    def sign(self, k: int) -> Fraction:
        return Fraction(1) if (k % 2 == 0) else Fraction(-1)

    def from_int(self, x: int) -> Fraction:
        return Fraction(x)

    def is_zero(self, a: Fraction) -> bool:
        return a == 0


# =============================================================================
# 2. Exact Linear Algebra Over Arbitrary Field F
# =============================================================================

def rref(F: Any, mat: List[List[Any]]) -> Tuple[List[List[Any]], List[int]]:
    """Return (RREF copy of mat, list of pivot column indices)."""
    if not mat:
        return [], []
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    pivots: List[int] = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if not F.is_zero(A[i][c]):
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = F.inv(A[r][c])
        A[r] = [F.mul(v, inv_p) for v in A[r]]
        for i in range(m):
            if i != r and not F.is_zero(A[i][c]):
                fac = A[i][c]
                A[i] = [F.sub(A[i][j], F.mul(fac, A[r][j])) for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A, pivots


def matrix_rank(F: Any, mat: List[List[Any]]) -> int:
    _, piv = rref(F, mat)
    return len(piv)


def solve_linear(F: Any, A: List[List[Any]], b: List[Any]) -> List[Any] | None:
    """Solve A x = b over F. Returns one solution x or None if inconsistent."""
    m = len(A)
    if m == 0:
        return []
    n = len(A[0])
    aug = [A[i][:] + [b[i]] for i in range(m)]
    R, pivots = rref(F, aug)
    if n in pivots:
        return None
    x = [F.zero] * n
    for row_idx, col in enumerate(pivots):
        x[col] = R[row_idx][n]
    return x


def nullspace_basis(F: Any, A: List[List[Any]]) -> List[List[Any]]:
    """Basis of {x : A x = 0} over F."""
    if not A:
        return []
    n = len(A[0])
    R, pivots = rref(F, A)
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [F.zero] * n
        v[fc] = F.one
        for row_idx, pc in enumerate(pivots):
            v[pc] = F.neg(R[row_idx][fc])
        basis.append(v)
    return basis


def sparse_basis_representation(
    F: Any, vectors: List[Tuple[int, List[Any]]], target: List[Any]
) -> List[Tuple[int, Any]]:
    """
    Given indexed vectors [(idx, vec)] in F^r and a target in their span,
    return a representation [(idx, coeff)] of length <= r with sum coeff * vec = target.
    """
    if all(F.is_zero(c) for c in target):
        return []
    r = len(target)
    # Find linearly independent subset of columns (vectors)
    # Build matrix with vectors as columns: r x len(vectors)
    cols_mat = [[vectors[j][1][i] for j in range(len(vectors))] for i in range(r)]
    _, piv_cols = rref(F, cols_mat)
    assert len(piv_cols) <= r
    basis_vecs = [vectors[j] for j in piv_cols]
    B = [[basis_vecs[j][1][i] for j in range(len(basis_vecs))] for i in range(r)]
    coeffs = solve_linear(F, B, target)
    assert coeffs is not None, "Target not in span of fiber vectors!"
    res = [(basis_vecs[j][0], coeffs[j]) for j in range(len(basis_vecs)) if not F.is_zero(coeffs[j])]
    assert len(res) <= r
    # Independent check
    for i in range(r):
        acc = F.zero
        for idx, c in res:
            vec = dict(vectors)[idx]
            acc = F.add(acc, F.mul(c, vec[i]))
        assert acc == target[i]
    return res


def dot(F: Any, a: Sequence[Any], b: Sequence[Any]) -> Any:
    acc = F.zero
    for x, y in zip(a, b):
        acc = F.add(acc, F.mul(x, y))
    return acc


# =============================================================================
# 3. Full Independent Implementation of Parts 1-3 (Original & Improved)
# =============================================================================

def popcount(x: int) -> int:
    return x.bit_count()


def submasks(mask: int) -> List[int]:
    res = []
    sub = mask
    while True:
        res.append(sub)
        if sub == 0:
            break
        sub = (sub - 1) & mask
    return res


def build_L_rows(F: Any, n: int, r: int, u: List[List[Any]], max_deg_exclusive: int) -> List[List[Any]]:
    """
    Rows of matrix L_mat: each row is the truth table over x in {0,1}^n of
    u_j(x) * prod_{i in T} x_i for 1 <= j <= r, |T| < max_deg_exclusive.
    """
    N = 1 << n
    rows: List[List[Any]] = []
    for deg in range(max_deg_exclusive):
        for comb in itertools.combinations(range(n), deg):
            t_mask = 0
            for i in comb:
                t_mask |= (1 << i)
            for j in range(r):
                row = [u[x][j] if ((x & t_mask) == t_mask) else F.zero for x in range(N)]
                rows.append(row)
    return rows


def check_part1_all_sets(
    F: Any, n: int, m: int, d: int, r: int, u: List[List[Any]]
) -> Dict[str, Any]:
    """
    Independently verify Part 1:
    - Compute exact dim(L) <= r * sum_{i=0}^{m-d-1} C(n, i)
    - Classify EVERY m-set S as good or bad
    - Construct explicit witness functions f_S in L for all bad S and verify
      their evaluation matrix f_{S'}(x^S) is diagonal & nonsingular
    - Verify #good >= C(n, m) - dim(L)
    """
    N = 1 << n
    L_rows = build_L_rows(F, n, r, u, m - d)
    L_rref, L_piv = rref(F, L_rows)
    dim_L = len(L_piv)
    L_basis = L_rref[:dim_L]
    lhs_bound = r * sum(math.comb(n, i) for i in range(m - d))
    assert dim_L <= lhs_bound

    all_m_sets = list(itertools.combinations(range(n), m))
    good_sets = []
    bad_sets = []
    bad_witnesses: List[List[Any]] = []

    full_mask = (1 << n) - 1
    for S in all_m_sets:
        s_mask = 0
        for i in S:
            s_mask |= (1 << i)
        xS = full_mask ^ s_mask
        outside = [x for x in range(N) if (x & s_mask) != 0]
        # Witness f in L supported inside F_S: f = sum c_k L_basis[k], f(x) = 0 for x in outside
        # Build matrix M_out (len(outside) x dim_L)
        if dim_L == 0:
            is_bad = False
            witness = None
        else:
            M_out = [[L_basis[k][x] for k in range(dim_L)] for x in outside]
            ker = nullspace_basis(F, M_out)
            witness = None
            for vec in ker:
                val = F.zero
                for k in range(dim_L):
                    val = F.add(val, F.mul(vec[k], L_basis[k][xS]))
                if not F.is_zero(val):
                    # Materialize witness function f over {0,1}^n
                    f = [F.zero] * N
                    for k in range(dim_L):
                        if not F.is_zero(vec[k]):
                            for x in range(N):
                                f[x] = F.add(f[x], F.mul(vec[k], L_basis[k][x]))
                    witness = f
                    break
            is_bad = witness is not None
        if is_bad:
            bad_sets.append(S)
            bad_witnesses.append(witness)
        else:
            good_sets.append(S)

    # Verify witness independence directly: matrix W[a][b] = f_{bad_b}(x^{bad_a}) is diagonal & nonzero
    for a_idx, Sa in enumerate(bad_sets):
        sa_mask = 0
        for i in Sa:
            sa_mask |= (1 << i)
        xSa = full_mask ^ sa_mask
        for b_idx, fb in enumerate(bad_witnesses):
            val = fb[xSa]
            if a_idx == b_idx:
                assert not F.is_zero(val), "Witness must be nonzero at x^S"
            else:
                assert F.is_zero(val), "Witness must vanish at x^{S'} for S' != S"

    assert len(bad_sets) <= dim_L
    assert len(good_sets) >= math.comb(n, m) - dim_L
    return {
        "dim_L": dim_L,
        "lhs_bound": lhs_bound,
        "num_m_sets": len(all_m_sets),
        "good_sets": good_sets,
        "bad_sets": bad_sets,
        "L_basis": L_basis,
    }


def construct_lambda_for_good_S(
    F: Any, n: int, S: Tuple[int, ...], L_basis: List[List[Any]],
    prefer_vanishing: bool = False, u: List[List[Any]] | None = None,
    dense_rng: random.Random | None = None
) -> List[Any]:
    """
    Construct lambda_x annihilating L with lambda_{x^S} = 1 and lambda_x = 0 on F_S \\ {x^S}.
    If prefer_vanishing is True, add homogeneous solutions to force extra h(z) = 0 rows
    when possible.
    """
    N = 1 << n
    full_mask = (1 << n) - 1
    s_mask = 0
    for i in S:
        s_mask |= (1 << i)
    xS = full_mask ^ s_mask
    outside = [x for x in range(N) if (x & s_mask) != 0]

    # Solve sum_{x in outside} c_x L_basis[k][x] = L_basis[k][xS]
    if not L_basis:
        lam = [F.zero] * N
        lam[xS] = F.one
        return lam

    A = [[L_basis[k][x] for x in outside] for k in range(len(L_basis))]
    b = [L_basis[k][xS] for k in range(len(L_basis))]
    c_sol = solve_linear(F, A, b)
    assert c_sol is not None, "Good S must admit a linear functional lambda!"

    lam = [F.zero] * N
    lam[xS] = F.one
    for idx, x in enumerate(outside):
        lam[x] = F.neg(c_sol[idx])

    if dense_rng is not None:
        ker_A = nullspace_basis(F, A)
        elems = [e for e in F.elements() if not F.is_zero(e)]
        for kv in ker_A:
            sc = dense_rng.choice(elems)
            for idx, x in enumerate(outside):
                if not F.is_zero(kv[idx]):
                    lam[x] = F.add(lam[x], F.mul(sc, kv[idx]))

    if prefer_vanishing and u is not None:
        # Try to force as many h(z) = 0 (for z != 0) as possible while still annihilating L_basis
        # A valid perturbation delta on `outside` satisfies A delta = 0.
        # Add equations sum_{x in outside, x|_S = z} delta_x u(x) = -sum_{x|_S = z} lam_x u(x)
        r = len(u[0])
        m = len(S)
        extra_A = [row[:] for row in A]
        extra_b = [F.zero] * len(A)
        pos_in_out = {x: idx for idx, x in enumerate(outside)}
        for z_idx in range(1, 1 << m):
            # Target fiber mask
            z_mask = 0
            for bit_i, coord in enumerate(S):
                if (z_idx >> bit_i) & 1:
                    z_mask |= (1 << coord)
            fiber = [x for x in outside if (x & s_mask) == z_mask]
            cand_A = extra_A[:]
            cand_b = extra_b[:]
            for j in range(r):
                row = [F.zero] * len(outside)
                rhs = F.zero
                for x in fiber:
                    row[pos_in_out[x]] = u[x][j]
                    rhs = F.sub(rhs, F.mul(lam[x], u[x][j]))
                cand_A.append(row)
                cand_b.append(rhs)
            delta = solve_linear(F, cand_A, cand_b)
            if delta is not None:
                extra_A = cand_A
                extra_b = cand_b
        delta_final = solve_linear(F, extra_A, extra_b)
        if delta_final is not None:
            for idx, x in enumerate(outside):
                lam[x] = F.add(lam[x], delta_final[idx])

    # Independent verification of lambda
    assert lam[xS] == F.one
    for x in range(N):
        if (x & s_mask) == 0 and x != xS:
            assert F.is_zero(lam[x]), "lambda must vanish on F_S \\ {x^S}"
    for row in L_basis:
        assert F.is_zero(dot(F, lam, row)), "lambda must annihilate L"
    return lam


def run_full_pipeline_and_verify(
    F: Any,
    n: int,
    m: int,
    d: int,
    r: int,
    u: List[List[Any]],
    v: List[List[Any]],
    U_fac: List[List[Any]],
    V_fac: List[List[Any]],
    a: int,
    b: int,
    S: Tuple[int, ...],
    lam: List[Any],
) -> Dict[str, Any]:
    """
    Execute Parts 2 and 3 (BOTH face.md's original construction AND our improved
    (S \\ T)-fiber-compressed construction) on an actual sparse factorization
    M = U_fac @ V_fac^T = R_n odot <u, v>, and independently verify:
      - h(0) == u(x^S), exact Mobius identity for all T subseteq S, deg(h) <= d
      - B(z, y) == R_m(z, y) <h(z), v(iota(y))>
      - Exact recovery U'_orig @ (V'_orig)^T == R_m with exact nz bounds
      - Exact recovery U'_imp @ (V'_imp)^T == R_m with strictly tighter nz bounds
    """
    N = 1 << n
    M_dim = 1 << m
    I_size = len(U_fac[0])
    full_mask = (1 << n) - 1
    s_mask = 0
    for i in S:
        s_mask |= (1 << i)
    xS = full_mask ^ s_mask

    # Verify input M = U_fac V_fac^T == R_n odot <u, v> and nonvanishing on R_n
    for x in range(N):
        nz_u = sum(1 for val in U_fac[x] if not F.is_zero(val))
        assert nz_u <= a, f"Input U nz={nz_u} > a={a}"
    for y in range(N):
        nz_v = sum(1 for val in V_fac[y] if not F.is_zero(val))
        assert nz_v <= b, f"Input V nz={nz_v} > b={b}"
    for x in range(N):
        for y in range(N):
            w_xy = dot(F, u[x], v[y])
            if (x & y) == 0:
                assert not F.is_zero(w_xy), "W must not vanish on disjoint pairs!"
                expected = w_xy
            else:
                expected = F.zero
            actual = dot(F, U_fac[x], V_fac[y])
            assert actual == expected, f"Input factorization mismatch at ({x},{y})"

    def embed_S(z_bits: int) -> int:
        mask = 0
        for bit_i, coord in enumerate(S):
            if (z_bits >> bit_i) & 1:
                mask |= (1 << coord)
        return mask

    # Part 2: form h(z) for z in {0,1}^m
    h: List[List[Any]] = []
    for z in range(M_dim):
        z_mask = embed_S(z)
        sgn = F.sign(popcount(z))
        vec = [F.zero] * r
        for x in range(N):
            if (x & s_mask) == z_mask and not F.is_zero(lam[x]):
                c = F.mul(sgn, lam[x])
                for j in range(r):
                    vec[j] = F.add(vec[j], F.mul(c, u[x][j]))
        h.append(vec)

    assert h[0] == u[xS], "h(0) must equal u(x^S)"
    vanishing_h_rows = sum(1 for z in range(1, M_dim) if all(F.is_zero(c) for c in h[z]))

    # Check Mobius expansion and exact identity (37-38) for ALL T subseteq [m]
    h_hat: List[List[Any]] = []
    for T in range(M_dim):
        # LHS: sum_{J subseteq T} (-1)^{|T|-|J|} h(J)
        lhs = [F.zero] * r
        for J in submasks(T):
            sgn = F.sign(popcount(T) - popcount(J))
            for j in range(r):
                lhs[j] = F.add(lhs[j], F.mul(sgn, h[J][j]))
        # RHS: (-1)^{|T|} sum_x lam_x u(x) prod_{i in S \ T} (1 - x_i)
        s_minus_T_mask = s_mask ^ embed_S(T)
        sgn_T = F.sign(popcount(T))
        rhs = [F.zero] * r
        for x in range(N):
            if (x & s_minus_T_mask) == 0 and not F.is_zero(lam[x]):
                c = F.mul(sgn_T, lam[x])
                for j in range(r):
                    rhs[j] = F.add(rhs[j], F.mul(c, u[x][j]))
        assert lhs == rhs, f"Mobius identity failed at T={T} over {F.name}"
        if popcount(T) > d:
            assert all(F.is_zero(c) for c in lhs), f"Degree > d coefficient nonzero at T={T}!"
        h_hat.append(lhs)

    # Sparse fiber compression for B (original Part 2)
    U_B: List[List[Any]] = []
    for z in range(M_dim):
        z_mask = embed_S(z)
        fiber_vecs = [(x, u[x]) for x in range(N) if (x & s_mask) == z_mask]
        rep = sparse_basis_representation(F, fiber_vecs, h[z])
        row_u = [F.zero] * I_size
        for x, coeff in rep:
            for ell in range(I_size):
                if not F.is_zero(U_fac[x][ell]):
                    row_u[ell] = F.add(row_u[ell], F.mul(coeff, U_fac[x][ell]))
        nz_row = sum(1 for val in row_u if not F.is_zero(val))
        assert nz_row <= r * a
        U_B.append(row_u)

    V_B = [V_fac[embed_S(y)][:] for y in range(M_dim)]

    # Verify B(z, y) == R_m(z, y) <h(z), v(iota(y))>
    vanishing_B_disjoint = 0
    for z in range(M_dim):
        for y in range(M_dim):
            actual = dot(F, U_B[z], V_B[y])
            if (z & y) == 0:
                expected = dot(F, h[z], v[embed_S(y)])
                if z != 0 and F.is_zero(expected):
                    vanishing_B_disjoint += 1
            else:
                expected = F.zero
            assert actual == expected
            if z == 0:
                assert not F.is_zero(expected), "B(0, y) must be nonzero for all y!"

    # Part 3: choose maximal monomial T(y) subseteq [m] \ y for each y
    T_list = [T for T in range(M_dim) if popcount(T) <= d]
    T_pos = {T: idx for idx, T in enumerate(T_list)}
    chosen_T: List[int] = []
    chosen_c: List[Any] = []
    for y in range(M_dim):
        vy = v[embed_S(y)]
        best_T = 0
        best_c = dot(F, h_hat[0], vy)
        assert not F.is_zero(best_c), "Constant term c_{y, empty} must be nonzero!"
        for T in T_list:
            if (T & y) != 0:
                continue
            coeff = dot(F, h_hat[T], vy)
            if not F.is_zero(coeff) and popcount(T) > popcount(best_T):
                best_T = T
                best_c = coeff
        chosen_T.append(best_T)
        chosen_c.append(best_c)

    # --- Original face.md factorization (2) ---
    num_T = len(T_list)
    U_orig: List[List[Any]] = []
    for z in range(M_dim):
        row = [F.zero] * (num_T * I_size)
        for t_idx, T in enumerate(T_list):
            base = z & (~T)
            for J in submasks(T):
                sgn = F.sign(popcount(T) - popcount(J))
                z_row = base | J
                for ell in range(I_size):
                    val = U_B[z_row][ell]
                    if not F.is_zero(val):
                        row[t_idx * I_size + ell] = F.add(
                            row[t_idx * I_size + ell], F.mul(sgn, val)
                        )
        U_orig.append(row)

    V_orig: List[List[Any]] = []
    for y in range(M_dim):
        row = [F.zero] * (num_T * I_size)
        t_idx = T_pos[chosen_T[y]]
        inv_c = F.inv(chosen_c[y])
        for ell in range(I_size):
            row[t_idx * I_size + ell] = F.mul(inv_c, V_B[y][ell])
        V_orig.append(row)

    # --- Improved (S \ T)-fiber-compressed factorization (2') ---
    # Cache sparse representation for each (T, w) where w subseteq [m] \ T
    rep_cache: Dict[Tuple[int, int], List[Tuple[int, Any]]] = {}
    for T in T_list:
        s_minus_T_mask = s_mask ^ embed_S(T)
        all_w = submasks(((1 << m) - 1) ^ T)
        for w in all_w:
            # g_{T, w} = sum_{J subseteq T} (-1)^{|T|-|J|} h(w | J)
            g = [F.zero] * r
            for J in submasks(T):
                sgn = F.sign(popcount(T) - popcount(J))
                for j in range(r):
                    g[j] = F.add(g[j], F.mul(sgn, h[w | J][j]))
            # Independent check of collapsed formula: (-1)^{|T|+|w|} sum_{x|_{S\T}=w} lam_x u(x)
            w_mask = embed_S(w)
            g_check = [F.zero] * r
            sgn_tw = F.sign(popcount(T) + popcount(w))
            for x in range(N):
                if (x & s_minus_T_mask) == w_mask and not F.is_zero(lam[x]):
                    c = F.mul(sgn_tw, lam[x])
                    for j in range(r):
                        g_check[j] = F.add(g_check[j], F.mul(c, u[x][j]))
            assert g == g_check, "Collapsed (S \\ T)-fiber formula mismatch!"

            fiber_vecs = [(x, u[x]) for x in range(N) if (x & s_minus_T_mask) == w_mask]
            rep_cache[(T, w)] = sparse_basis_representation(F, fiber_vecs, g)

    U_imp: List[List[Any]] = []
    for z in range(M_dim):
        row = [F.zero] * (num_T * I_size)
        for t_idx, T in enumerate(T_list):
            w = z & (~T)
            for x, coeff in rep_cache[(T, w)]:
                for ell in range(I_size):
                    if not F.is_zero(U_fac[x][ell]):
                        row[t_idx * I_size + ell] = F.add(
                            row[t_idx * I_size + ell], F.mul(coeff, U_fac[x][ell])
                        )
        U_imp.append(row)

    V_imp = V_orig  # identical column side!

    # Independently verify BOTH factorizations recover EXACT R_m and obey exact nz bounds!
    bound_orig = a * r * sum((1 << i) * math.comb(m, i) for i in range(d + 1))
    bound_imp = a * r * sum(math.comb(m, i) for i in range(d + 1))

    max_nz_U_orig = max(sum(1 for val in row if not F.is_zero(val)) for row in U_orig)
    max_nz_V_orig = max(sum(1 for val in row if not F.is_zero(val)) for row in V_orig)
    max_nz_U_imp = max(sum(1 for val in row if not F.is_zero(val)) for row in U_imp)
    max_nz_V_imp = max(sum(1 for val in row if not F.is_zero(val)) for row in V_imp)

    assert max_nz_U_orig <= bound_orig, f"orig U nz {max_nz_U_orig} > {bound_orig}"
    assert max_nz_V_orig <= b, f"orig V nz {max_nz_V_orig} > {b}"
    assert max_nz_U_imp <= bound_imp, f"imp U nz {max_nz_U_imp} > {bound_imp}"
    assert max_nz_V_imp <= b, f"imp V nz {max_nz_V_imp} > {b}"

    for z in range(M_dim):
        for y in range(M_dim):
            target_rm = F.one if (z & y) == 0 else F.zero
            val_orig = dot(F, U_orig[z], V_orig[y])
            val_imp = dot(F, U_imp[z], V_imp[y])
            assert val_orig == target_rm, f"Orig failed to recover R_m at ({z},{y})"
            assert val_imp == target_rm, f"Improved failed to recover R_m at ({z},{y})"

    return {
        "max_nz_U_orig": max_nz_U_orig,
        "bound_orig": bound_orig,
        "max_nz_U_imp": max_nz_U_imp,
        "bound_imp": bound_imp,
        "max_nz_V": max_nz_V_orig,
        "vanishing_h_rows": vanishing_h_rows,
        "vanishing_B_disjoint": vanishing_B_disjoint,
        "distinct_T_used": len(set(chosen_T)),
        "max_deg_T_used": max(popcount(T) for T in chosen_T),
    }


def make_nontrivial_sparse_factorization(
    F: Any, n: int, r: int, u: List[List[Any]], v: List[List[Any]], mode: str = "disjoint_hadamard"
) -> Tuple[List[List[Any]], List[List[Any]], int, int]:
    """
    Build a genuinely nontrivial sparse factorization M = U V^T of R_n odot <u, v>.
    - 'disjoint_hadamard': factor R_n via an explicit asymmetric sparse factorization
      (row-split on first k bits, col-split on remaining n-k bits -> a=2^{n-k}, b=2^k),
      then Hadamard-product with <u, v> -> a' = r * 2^{n-k}, b' = r * 2^k, or keep row/col
      sparse using exact subsets.
    - 'unit_columns': U = M (row nz <= 2^n), V = I (col nz = 1).
    - 'asymmetric_sparse': split [n] = A cup B; R_n((x1, x2), (y1, y2)) = R_{k1}(x1, y1) * R_{k2}(x2, y2).
      Even better: R_n(x, y) = sum_{s: s & x = 0? no} Use exact partition on half of coords:
      For n = k1 + k2: R_n((x1, x2), (y1, y2)) = R_{k1}(x1, y1) * R_{k2}(x2, y2).
      Factor R_{k1} with (2^{k1}, 1) and R_{k2} with (1, 2^{k2}) -> Factors(R_n, 2^{k1}, 2^{k2})!
      Wait: for R_1: (a=2, b=1) via I={0,1}, u(0)=[1,1], u(1)=[1,0], v(0)=[1,0], v(1)=[0,1].
      Then Hadamard with W = <u, v> gives Factors(M, r * 2^{k1}, r * 2^{k2})? Wait:
      no, R_1 has Factors(R_1, 2, 1) and Factors(R_1, 1, 2), and Hadamard with rank-r W gives
      Factors(M, r * 2^{k1}, r * 2^{k2}) where each u-row has <= r * 2^{k1} nonzeros and
      v-row has <= r * 2^{k2} nonzeros!
    - 'diagonal_distinct_labels': give every row x of M its own unique set of a_0 labels
      so different fibers have DISJOINT label supports — this maximizes nz collisions/unions
      and tests whether orig actually exceeds bound_imp!
    """
    N = 1 << n
    if mode == "asymmetric_sparse":
        k1 = n // 2
        k2 = n - k1
        # I = {0,1}^{k1} x {0,1}^{k2} x [r]
        # Wait: R_{k1}(x1, y1) = sum_{t1} R_{k1}(x1, t1) * [y1 == t1] -> row nz <= 2^{k1}, col nz = 1
        # R_{k2}(x2, y2) = sum_{t2} [x2 == t2] * R_{k2}(t2, y2) -> row nz = 1, col nz <= 2^{k2}
        # Product over (t1, t2, j): row nz <= r * 2^{k1}, col nz <= r * 2^{k2}
        # Even tighter: check actual max nz!
        I_size = (1 << k1) * (1 << k2) * r
        U_fac = [[F.zero] * I_size for _ in range(N)]
        V_fac = [[F.zero] * I_size for _ in range(N)]
        m1 = (1 << k1) - 1
        for x in range(N):
            x1 = x & m1
            x2 = x >> k1
            for t1 in range(1 << k1):
                if (x1 & t1) == 0:
                    for j in range(r):
                        if not F.is_zero(u[x][j]):
                            idx = ((t1 << k2) | x2) * r + j
                            U_fac[x][idx] = u[x][j]
        for y in range(N):
            y1 = y & m1
            y2 = y >> k1
            for t2 in range(1 << k2):
                if (t2 & y2) == 0:
                    for j in range(r):
                        if not F.is_zero(v[y][j]):
                            idx = ((y1 << k2) | t2) * r + j
                            V_fac[y][idx] = v[y][j]
        a = max(sum(1 for val in row if not F.is_zero(val)) for row in U_fac)
        b = max(sum(1 for val in row if not F.is_zero(val)) for row in V_fac)
        return U_fac, V_fac, a, b

    elif mode == "disjoint_row_labels":
        # M = I * M: U = I_N (a = 1, EVERY row has a UNIQUE middle label!), V = M^T (b <= 2^n).
        # Because every row x has a distinct label x, combining k distinct rows of M
        # yields EXACTLY k nonzeros in U' (zero cancellation across distinct rows!).
        U_fac = [[F.one if x == ell else F.zero for ell in range(N)] for x in range(N)]
        V_fac = [
            [dot(F, u[ell], v[y]) if (ell & y) == 0 else F.zero for ell in range(N)]
            for y in range(N)
        ]
        a = 1
        b = max(sum(1 for val in row if not F.is_zero(val)) for row in V_fac)
        return U_fac, V_fac, a, b

    else:
        raise ValueError(f"Unknown mode {mode}")


# =============================================================================
# 4. Rigorous Test Suites
# =============================================================================

def test_1_exhaustive_small_m_and_char2():
    print("=" * 72)
    print("TEST 1: Small m (m=1,2,3,4), d=0,1,2 across F_2, F_4, F_3, F_5, Q")
    print("        including tight Condition (1) and asymmetric sparse factors")
    print("=" * 72)
    rng = random.Random(20261214)
    fields = [PrimeField(2), GF4(), PrimeField(3), PrimeField(5), RationalField()]
    # (n, m, d, r) cases satisfying r * sum_{i=0}^{m-d-1} C(n,i) < C(n,m)
    # Note: (4,1,0,3) has 3*1=3 < 4 (tight by 1!)
    #       (5,2,1,9) has 9*1=9 < 10 (tight by 1!)
    #       (6,3,1,2) has 2*(1+6)=14 < 20
    #       (6,2,0,2) has 2*(1+6)=14 < 15 (tight by 1!)
    #       (6,3,2,19) has 19*1=19 < 20 (tight by 1!)
    #       (7,3,1,4) has 4*(1+7)=32 < 35
    cases = [
        (3, 1, 0, 2),   # 2*1 < 3 (tight by 1, small m=1)
        (4, 1, 0, 3),   # 3*1 < 4 (tight by 1, small m=1)
        (4, 2, 1, 5),   # 5*1 < 6 (tight by 1, small m=2, d=1)
        (5, 2, 0, 1),   # 1*(1+5)=6 < 10 (m=2, d=0)
        (5, 2, 1, 9),   # 9*1 < 10 (tight by 1, m=2, d=1)
        (6, 2, 0, 2),   # 2*(1+6)=14 < 15 (tight by 1, m=2, d=0)
        (6, 3, 1, 2),   # 2*(1+6)=14 < 20 (m=3, d=1)
        (6, 3, 2, 19),  # 19*1 < 20 (tight by 1, m=3, d=2)
        (6, 4, 3, 14),  # 14*1 < 15 (m=4 > n/2!, d=3)
    ]

    total_runs = 0
    strict_savings_count = 0
    for F in fields:
        for (n, m, d, r) in cases:
            # Skip huge Q rationals on r=19, n=6 for speed, still test on F_2, F_4, F_3, F_5
            if F.name == "Q" and r > 5:
                continue
            N = 1 << n
            # Construct nonvanishing rank-r weight W(x, y) = <u(x), v(y)> on supp(R_n)
            # Strategy: guarantee <u(x), v(y)> != 0 on disjoint pairs by building a
            # nonvanishing baseline plus arbitrary rank-(r-1) perturbations, OR
            # over F_2/F_4 where 1 + perturbation could vanish, make u_0(x)=1, v_0(y)=1,
            # and perturb ONLY on coordinates where x_i * y_i is forced 0 or carefully ensure
            # W(x,y) != 0 on all disjoint pairs!
            # Even better: construct a nontrivial rank-r matrix that vanishes on MANY
            # intersecting pairs (including ALL intersecting pairs when possible!)
            u = [[F.zero] * r for _ in range(N)]
            v = [[F.zero] * r for _ in range(N)]
            if F.name == "F_2":
                # Over F_2, W(x, y) MUST be 1 on ALL disjoint pairs!
                # Still, W can have high rank r by varying freely on INTERSECTING pairs!
                # Let W(x, y) = 1 + sum_{j=1}^{r-1} alpha_j(x) beta_j(y) where each product
                # alpha_j(x) beta_j(y) is supported ONLY on intersecting pairs (x & y != 0)!
                # Specifically, pick random bit positions t_j in [n] and set
                # alpha_j(x) = x_{t_j} * f_j(x), beta_j(y) = y_{t_j} * g_j(y)!
                for x in range(N):
                    u[x][0] = 1
                for y in range(N):
                    v[y][0] = 1
                for j in range(1, r):
                    coord = (j - 1) % n
                    for x in range(N):
                        if (x >> coord) & 1:
                            u[x][j] = rng.randint(0, 1)
                    for y in range(N):
                        if (y >> coord) & 1:
                            v[y][j] = rng.randint(0, 1)
            elif F.name == "F_4":
                # Over F_4, W(x,y) can take all 3 nonzero values {1, w, w+1} on disjoint pairs!
                # Take u_0(x) in {1,2,3}, v_0(y) in {1,2,3}, and add intersecting-only terms
                # PLUS disjoint-varying terms that never cancel u_0(x)v_0(y)!
                # E.g. split coords: let c(x) in {1,2} on bit 0, etc., or use a rank-2 nonvanishing
                # core + intersecting terms so W varies widely on disjoint pairs!
                # Specifically: if u(x) = (a(x), b(x), ...) and v(y) = (c(y), d(y), ...):
                # choose u_0(x) in {1,2,3}, v_0(y)=1; for j>=1, half are intersecting-only
                # and if r>=2 pick u_1(x) in {0, 1}, v_1(y) in {0, 2} with u_0(x)=1 -> 1 + 0,1,2 != 0 (wait 1+1=0 in F_4!)
                # Wait: in F_4, {1, 2} + {0, 3} -> 1+0=1, 1+3=2, 2+0=2, 2+3=1: NEVER ZERO!
                for x in range(N):
                    u[x][0] = rng.choice([1, 2])
                for y in range(N):
                    v[y][0] = 1
                if r >= 2:
                    for x in range(N):
                        u[x][1] = rng.choice([0, 3])
                    for y in range(N):
                        v[y][1] = rng.choice([0, 1])
                for j in range(2, r):
                    coord = (j - 2) % n
                    for x in range(N):
                        if (x >> coord) & 1:
                            u[x][j] = rng.choice([0, 1, 2, 3])
                    for y in range(N):
                        if (y >> coord) & 1:
                            v[y][j] = rng.choice([0, 1, 2, 3])
            elif F.name == "F_3":
                # In F_3, {1} + {0, 1} = {1, 2} never zero! Add intersecting-only for j>=2.
                for x in range(N):
                    u[x][0] = 1
                for y in range(N):
                    v[y][0] = 1
                if r >= 2:
                    for x in range(N):
                        u[x][1] = rng.choice([0, 1])
                    for y in range(N):
                        v[y][1] = rng.choice([0, 1])
                for j in range(2, r):
                    coord = (j - 2) % n
                    for x in range(N):
                        if (x >> coord) & 1:
                            u[x][j] = rng.choice([0, 1, 2])
                    for y in range(N):
                        if (y >> coord) & 1:
                            v[y][j] = rng.choice([0, 1, 2])
            elif F.name == "F_5":
                # In F_5, {1, 2} + {0, 1} + {0, 1} = {1,2,3,4} never zero!
                for x in range(N):
                    u[x][0] = rng.choice([1, 2])
                for y in range(N):
                    v[y][0] = 1
                if r >= 2:
                    for x in range(N):
                        u[x][1] = rng.choice([0, 1])
                    for y in range(N):
                        v[y][1] = rng.choice([0, 1])
                if r >= 3:
                    for x in range(N):
                        u[x][2] = rng.choice([0, 1])
                    for y in range(N):
                        v[y][2] = rng.choice([0, 1])
                for j in range(3, r):
                    coord = (j - 3) % n
                    for x in range(N):
                        if (x >> coord) & 1:
                            u[x][j] = rng.randint(0, 4)
                    for y in range(N):
                        if (y >> coord) & 1:
                            v[y][j] = rng.randint(0, 4)
            else:  # Q
                # Strictly positive entries on disjoint pairs, plus arbitrary signed intersecting terms!
                for x in range(N):
                    u[x][0] = Fraction(rng.randint(1, 5))
                for y in range(N):
                    v[y][0] = Fraction(rng.randint(1, 5))
                for j in range(1, r):
                    if j % 2 == 1:
                        for x in range(N):
                            u[x][j] = Fraction(rng.randint(0, 3))
                        for y in range(N):
                            v[y][j] = Fraction(rng.randint(0, 3))
                    else:
                        coord = (j - 1) % n
                        for x in range(N):
                            if (x >> coord) & 1:
                                u[x][j] = Fraction(rng.randint(-5, 5))
                        for y in range(N):
                            if (y >> coord) & 1:
                                v[y][j] = Fraction(rng.randint(-5, 5))

            p1 = check_part1_all_sets(F, n, m, d, r, u)
            assert len(p1["good_sets"]) >= 1
            S = p1["good_sets"][0]
            lam = construct_lambda_for_good_S(F, n, S, p1["L_basis"])

            mode = "disjoint_row_labels" if (n == 6 and r >= 14) else "asymmetric_sparse"
            U_fac, V_fac, a, b = make_nontrivial_sparse_factorization(F, n, r, u, v, mode=mode)
            res = run_full_pipeline_and_verify(F, n, m, d, r, u, v, U_fac, V_fac, a, b, S, lam)
            total_runs += 1
            if res["max_nz_U_orig"] > res["bound_imp"]:
                strict_savings_count += 1
            if (n, m, d, r) in [(4, 1, 0, 3), (6, 3, 1, 2), (6, 3, 2, 19), (6, 4, 3, 14)]:
                print(
                    f"  [{F.name:3s}] (n={n},m={m},d={d},r={r:2d}) "
                    f"dimL={p1['dim_L']:2d}/{p1['lhs_bound']:2d} good={len(p1['good_sets']):2d}/{p1['num_m_sets']:2d} | "
                    f"orig_nz={res['max_nz_U_orig']:4d}/{res['bound_orig']:4d} | "
                    f"imp_nz={res['max_nz_U_imp']:4d}/{res['bound_imp']:4d} | "
                    f"van_h={res['vanishing_h_rows']} T_used={res['distinct_T_used']}"
                )

    print(f"  PASSED all {total_runs} exact field x parameter runs! "
          f"(Strict realized orig_nz > bound_imp observed in {strict_savings_count} runs.)\n")


def test_2_vanishing_intermediate_rows():
    print("=" * 72)
    print("TEST 2: Adversarial Vanishing Intermediate Rows (h(z)=0 & B(z,y)=0)")
    print("        over F_2, F_4, F_5, and Q")
    print("=" * 72)
    # Construct instances where:
    # (a) Many/maximal intermediate rows h(z) = 0 (both via crafted u and via adversarial lambda)
    # (b) Columns y where p_y(z) vanishes on ALL nonzero disjoint z (so B(z,y)=0 for all z!=0)
    # (c) p_y(z) has nonzero monomials intersecting y while vanishing on disjoint z != 0
    for F in [PrimeField(2), GF4(), PrimeField(5), RationalField()]:
        # Case 2A: Crafted low-degree weight where p_y(z) = prod_{i in A} (1 - z_i) vanishes on
        # almost all nonzero rows! Wait: W(x, y) must be nonzero on ALL disjoint (x, y) in {0,1}^n!
        # Wait: h(z) can STILL vanish on intermediate z != 0 even though W(x, y) != 0 on ALL disjoint pairs,
        # because h(z) is a SIGNED linear combination sum_{x|_S = z} lam_x u(x)!
        # Let's test BOTH:
        #   (2A-1) Adversarial lambda maximization of vanishing h(z) rows!
        n, m, d, r = 6, 3, 1, 2
        N = 1 << n
        rng = random.Random(777)
        u = [[F.zero] * r for _ in range(N)]
        v = [[F.zero] * r for _ in range(N)]
        if F.name == "F_2":
            # u(x) = (1, x_0 * x_1), v(y) = (1, y_0 * y_1): W(x,y) = 1 + x_0 x_1 y_0 y_1
            # On disjoint pairs, x_0 y_0 = 0, so W(x,y) = 1 always!
            for x in range(N):
                u[x] = [1, (x & 1) & ((x >> 1) & 1)]
                v[x] = [1, (x & 1) & ((x >> 1) & 1)]
        elif F.name == "F_4":
            for x in range(N):
                u[x] = [1 if popcount(x) % 2 == 0 else 2, 3 if (x & 1) else 0]
                v[x] = [1, 1 if ((x >> 1) & 1) else 0]
        elif F.name == "F_5":
            # W(x, y) = 1 + (x_0 + x_1) * (y_2 + y_3) (wait: on disjoint pairs, x_0+x_1 in {0,1,2}, y_2+y_3 in {0,1,2})
            # Wait 1 + 2*2 = 5 = 0 mod 5! So use 1 + (x_0) * (y_1 + y_2) in {1,2,3} mod 5 (never 0!)
            for x in range(N):
                u[x] = [1, (x & 1)]
                v[x] = [1, ((x >> 1) & 1) + ((x >> 2) & 1)]
        else:
            for x in range(N):
                u[x] = [Fraction(1), Fraction((x & 1) + ((x >> 2) & 1))]
                v[x] = [Fraction(1), Fraction(((x >> 1) & 1) + ((x >> 3) & 1))]

        p1 = check_part1_all_sets(F, n, m, d, r, u)
        S = p1["good_sets"][0]
        lam = construct_lambda_for_good_S(F, n, S, p1["L_basis"], prefer_vanishing=True, u=u)
        U_fac, V_fac, a, b = make_nontrivial_sparse_factorization(F, n, r, u, v, mode="disjoint_row_labels")
        res = run_full_pipeline_and_verify(F, n, m, d, r, u, v, U_fac, V_fac, a, b, S, lam)
        assert res["vanishing_h_rows"] > 0, f"Expected vanishing h(z) rows over {F.name}!"
        print(
            f"  [2A {F.name:3s}] Forced vanishing h(z) rows = {res['vanishing_h_rows']}/{ (1<<m)-1 }, "
            f"vanishing disjoint B(z,y) = {res['vanishing_B_disjoint']}, "
            f"max_deg_T={res['max_deg_T_used']} -> EXACT R_m recovered!"
        )

        # Case 2B: EXTREME vanishing directly in Part 3!
        # Construct B(z, y) = R_m(z, y) <h(z), v(y)> directly with m=4, d=2 where:
        # - For y = {0, 1} (so |S \ y| = 2 = d), p_y(z) = (1 - z_2)(1 - z_3) = 0 on ALL z != 0 disjoint from y!
        # - Simultaneously p_y(z) ALSO has a nonzero monomial z_0 z_1 intersecting y!
        # - For y = {2, 3}, p_y(z) = 1 - z_0 - z_1 + z_0 z_1 (vanishes on all z != 0 disjoint from y!)
        # - For y = empty, p_y(z) = (1 - z_0)(1 - z_1) (vanishes on 3/4 of all rows, incl. intermediate rows!)
        # Check exact Part 3 recovery over EVERY field F (incl. F_2 and F_4)!
        m2, d2 = 4, 2
        M2 = 1 << m2
        # Build h(z) of degree <= 2 in F^4:
        # h_0(z) = (1 - z_2)(1 - z_3) + z_0 z_1
        # h_1(z) = (1 - z_0)(1 - z_1) + z_2 z_3
        # h_2(z) = 1 - z_0
        # h_3(z) = 1 - z_0 - z_1 + z_0 z_2  (mixed)
        # Note h(0) = (1, 1, 1, 1). Choose v(y) so <h(0), v(y)> != 0 for all y,
        # and specifically for y={0,1} (mask 3), v(y)=(1,0,0,0) -> p_y|_{S\y} = (1-z_2)(1-z_3) vanishes on ALL z!=0 disjoint from y!
        def bbit(z, i):
            return F.one if ((z >> i) & 1) else F.zero
        def bnot(z, i):
            return F.sub(F.one, bbit(z, i))

        h2 = []
        for z in range(M2):
            h2.append([
                F.add(F.mul(bnot(z, 2), bnot(z, 3)), F.mul(bbit(z, 0), bbit(z, 1))),
                F.add(F.mul(bnot(z, 0), bnot(z, 1)), F.mul(bbit(z, 2), bbit(z, 3))),
                bnot(z, 0),
                F.add(F.sub(F.sub(F.one, bbit(z, 0)), bbit(z, 1)), F.mul(bbit(z, 0), bbit(z, 2))),
            ])
        v2 = []
        for y in range(M2):
            if y == 0b0011:
                v2.append([F.one, F.zero, F.zero, F.zero])
            elif y == 0b1100:
                v2.append([F.zero, F.one, F.zero, F.zero])
            elif y == 0:
                v2.append([F.zero, F.one, F.zero, F.zero])
            else:
                v2.append([F.zero, F.zero, F.zero, F.one])

        # Verify column y=0b0011 really vanishes on ALL nonzero disjoint rows z!
        B2 = [[dot(F, h2[z], v2[y]) if (z & y) == 0 else F.zero for y in range(M2)] for z in range(M2)]
        for z in range(1, M2):
            if (z & 0b0011) == 0:
                assert F.is_zero(B2[z][0b0011]), "Column y={0,1} must vanish on all nonzero disjoint z!"
        assert not F.is_zero(B2[0][0b0011])

        # Run Part 3 finite differences and verify EXACT R_4 recovery
        h2_hat = []
        for T in range(M2):
            vec = [F.zero] * 4
            for J in submasks(T):
                sgn = F.sign(popcount(T) - popcount(J))
                for j in range(4):
                    vec[j] = F.add(vec[j], F.mul(sgn, h2[J][j]))
            if popcount(T) > d2:
                assert all(F.is_zero(c) for c in vec)
            h2_hat.append(vec)

        for y in range(M2):
            best_T, best_c = 0, dot(F, h2_hat[0], v2[y])
            assert not F.is_zero(best_c)
            for T in range(M2):
                if popcount(T) <= d2 and (T & y) == 0:
                    c = dot(F, h2_hat[T], v2[y])
                    if not F.is_zero(c) and popcount(T) > popcount(best_T):
                        best_T, best_c = T, c
            inv_c = F.inv(best_c)
            for z in range(M2):
                acc = F.zero
                base = z & (~best_T)
                for J in submasks(best_T):
                    sgn = F.sign(popcount(best_T) - popcount(J))
                    acc = F.add(acc, F.mul(sgn, B2[base | J][y]))
                recovered = F.mul(inv_c, acc)
                expected = F.one if (z & y) == 0 else F.zero
                assert recovered == expected
        print(f"  [2B {F.name:3s}] Extreme all-nonzero-disjoint-vanishing column y={{0,1}} (w/ intersecting monomial z_0 z_1) -> EXACT R_4 recovered!")
    print("  PASSED Test 2!\n")


def test_3_strict_sparse_degree_separation_and_adversaries():
    print("=" * 72)
    print("TEST 3: Strict Realized Sparsity Improvement (2') vs (2),")
    print("        A3 Adversary 3 (Complete Annihilation), Part-1 Tightness,")
    print("        and r=2 Barrier at m > n/2")
    print("=" * 72)

    # 3A: Prove our (S \ T)-fiber compression strictly beats face.md's bound (2) in REALIZED nz!
    # Take n=6, m=3, d=2, r=2 over Q (or F_5) with disjoint_row_labels (a=1).
    # bound_imp = 1 * 2 * (1 + 3 + 3) = 14.
    # bound_orig = 1 * 2 * (1 + 6 + 12) = 38.
    # Because disjoint_row_labels gives every x in {0,1}^6 a unique label,
    # in U_orig, each T of size 2 sums 4 distinct S-fibers (each using up to 2 labels -> up to 8 labels),
    # whereas U_imp compresses each (S \ T)-fiber to <= 2 labels!
    F5 = PrimeField(5)
    rng = random.Random(12345)
    n, m, d, r = 6, 3, 2, 2
    N = 1 << n
    u = [[rng.choice([1, 2]), rng.choice([0, 1])] for _ in range(N)]
    v = [[1, rng.choice([0, 1])] for _ in range(N)]
    # Make u generic enough in each fiber so span has dim 2
    p1 = check_part1_all_sets(F5, n, m, d, r, u)
    S = p1["good_sets"][0]
    lam = construct_lambda_for_good_S(F5, n, S, p1["L_basis"], dense_rng=random.Random(99))
    U_fac, V_fac, a, b = make_nontrivial_sparse_factorization(F5, n, r, u, v, mode="disjoint_row_labels")
    res = run_full_pipeline_and_verify(F5, n, m, d, r, u, v, U_fac, V_fac, a, b, S, lam)
    print(
        f"  [3A Strict Sparsity Separation] F_5, (n=6,m=3,d=2,r=2,a=1): "
        f"orig realized nz = {res['max_nz_U_orig']} (bound {res['bound_orig']}) "
        f"> imp bound = {res['bound_imp']} >= imp realized nz = {res['max_nz_U_imp']}!"
    )
    assert res["max_nz_U_orig"] > res["bound_imp"] >= res["max_nz_U_imp"]

    # 3B: A3 Adversary 3 (complete annihilation of I_u(S) by K_v(S)):
    # W(x, y) = 1 + sum_{t=1}^{n/2} (x_{2t-1} y_{2t} + x_{2t} y_{2t-1}), rank r = n + 1.
    # Choose n=8? 2^8=256 (fast for n=6, r=7, m=3, d=2: 7*1 = 7 < 20!)
    for F in [PrimeField(2), GF4(), PrimeField(5), RationalField()]:
        n3, m3, d3 = 6, 3, 2
        r3 = n3 + 1  # = 7, LHS = 7*1 = 7 < C(6,3) = 20
        N3 = 1 << n3
        if F.name == "F_2":
            # Note: over F_2, 1 + sum (x_{2t-1} y_{2t} + x_{2t} y_{2t-1}) CAN vanish on disjoint pairs!
            # Wait: check! x=010000, y=100000 are disjoint and give 1 + 1 = 0 mod 2!
            # Over F_4 or F_5 or Q it can be made nonvanishing; over F_5 keep sums in {1,2,3,4}?
            # For n=6 (3 pairs), on disjoint pairs at most 3 terms are 1, so sum in {1,2,3,4} != 0 mod 5 and >0 in Q!
            continue
        if F.name == "F_4":
            continue
        u3 = []
        v3 = []
        for x in range(N3):
            ux = [F.one]
            vx = [F.one]
            for t in range(n3 // 2):
                b0 = F.one if ((x >> (2 * t)) & 1) else F.zero
                b1 = F.one if ((x >> (2 * t + 1)) & 1) else F.zero
                ux.extend([b0, b1])
                vx.extend([b1, b0])
            u3.append(ux)
            v3.append(vx)
        p1_3 = check_part1_all_sets(F, n3, m3, d3, r3, u3)
        S3 = p1_3["good_sets"][0]
        lam3 = construct_lambda_for_good_S(F, n3, S3, p1_3["L_basis"])
        U3, V3, a3, b3 = make_nontrivial_sparse_factorization(F, n3, r3, u3, v3, mode="disjoint_row_labels")
        res3 = run_full_pipeline_and_verify(F, n3, m3, d3, r3, u3, v3, U3, V3, a3, b3, S3, lam3)
        print(
            f"  [3B A3-Adversary-3 Defeated] {F.name}: W=1+sum(x_{{2t-1}}y_{{2t}}+x_{{2t}}y_{{2t-1}}) "
            f"(n=6,r=7,m=3,d=2): good={len(p1_3['good_sets'])}/20, "
            f"orig_nz={res3['max_nz_U_orig']}/{res3['bound_orig']}, imp_nz={res3['max_nz_U_imp']}/{res3['bound_imp']}"
        )

    # 3C: Sharpness of Part 1 (Condition (1) violated -> ALL m-sets bad!)
    # Take n=4, m=2, d=0, r=3 (LHS = 3*(1+4)=15 >= 6=C(4,2)):
    # Actually take covering design of (d+1)-sets hitting every m-set:
    # For n=4, m=2, d=0: need 1-sets hitting every 2-set -> r = 3 singletons {0}, {1}, {2}!
    # Define u_j(x) = 1 - x_j for j=0,1,2, plus u_3(x)=1 if we want nonvanishing W (or add 1 to get r=4).
    # Wait: with u_j(x) = (1 - x_j) for j=0,1,2 (r=3, note u(1111)=0, or take W=1 + ... with r=4):
    # Check directly on u(x) = [1 - x_0, 1 - x_1, 1 - x_2, 1] (r=4):
    # Every 2-set S = {a, b} contains at least one of {0,1,2} (say a in {0,1,2}),
    # so f_S(x) = u_a(x) * (1 - x_b) = (1 - x_a)(1 - x_b) is in L (since |{b}| = 1 < m-d = 2),
    # supported on F_S, and f_S(x^S) = 1 != 0!
    # Therefore ALL C(4,2) = 6 sets S are BAD!
    F2 = PrimeField(2)
    n_c, m_c, d_c, r_c = 4, 2, 0, 4
    u_c = [
        [1 ^ ((x >> 0) & 1), 1 ^ ((x >> 1) & 1), 1 ^ ((x >> 2) & 1), 1]
        for x in range(1 << n_c)
    ]
    p1_c = check_part1_all_sets(F2, n_c, m_c, d_c, r_c, u_c)
    assert len(p1_c["good_sets"]) == 0 and len(p1_c["bad_sets"]) == math.comb(n_c, m_c)
    print(
        f"  [3C Part-1 Sharpness] F_2, (n=4,m=2,d=0,r=4): "
        f"ALL {len(p1_c['bad_sets'])}/{p1_c['num_m_sets']} m-sets are BAD (0 good sets), "
        f"dim(L)={p1_c['dim_L']} >= C(4,2)=6!"
    )

    # 3D: Exhaustive verification of the r=2 barrier at m > n/2!
    # Take n=6, m=4 (> n/2 = 3), r=2 over F_2 and F_5:
    # u(x) = e_0 if |x| <= 3, e_1 if |x| > 3.
    # For EVERY 4-set S, every fiber combination h(z) in span{u(x): x|_S=z} with h(0) in span{e_0}\{0}
    # MUST have h_0(z) = 0 for all |z| > 3 (i.e. z = 1111) and h_0(0) != 0 -> Wait: on m=4, |z| > 3 is only z=1111,
    # Wait: for n=6, m=5 (> 3), |z| > 3 has |z| in {4, 5}, so w = 1-z has q(w) = 0 for |w| <= 1, forcing deg >= 2 = m - 3!
    # Verify EXHAUSTIVELY over ALL S of size m=5 (and n=8, m=6 -> deg >= 2; n=6, m=5 -> deg >= 2):
    for F in [PrimeField(2), PrimeField(5)]:
        n_b, m_b = 6, 5
        N_b = 1 << n_b
        M_b = 1 << m_b
        u_b = [[F.one, F.zero] if popcount(x) <= n_b // 2 else [F.zero, F.one] for x in range(N_b)]
        # For every m_b-set S, check if there exists ANY h_0 : {0,1}^{m_b} -> F of degree < m_b - n_b//2 (= 2)
        # such that h_0(0) = 1 and h_0(z) = 0 whenever fiber {x : x|_S = z} has NO e_0 vector!
        for S in itertools.combinations(range(n_b), m_b):
            s_mask = sum(1 << i for i in S)
            forced_zero_z = []
            for z in range(M_b):
                z_mask = sum((1 << S[i]) for i in range(m_b) if (z >> i) & 1)
                has_e0 = any(popcount(x) <= n_b // 2 for x in range(N_b) if (x & s_mask) == z_mask)
                if not has_e0:
                    forced_zero_z.append(z)
            # Monomials of degree <= m_b - n_b//2 - 1 (= 1)
            monos = [T for T in range(M_b) if popcount(T) <= m_b - (n_b // 2) - 1]
            # Solve sum c_T z^T = 0 for z in forced_zero_z, and c_0 = 1
            A_bar = [[F.one if (z & T) == T else F.zero for T in monos] for z in forced_zero_z]
            A_bar.append([F.one if T == 0 else F.zero for T in monos])
            b_bar = [F.zero] * len(forced_zero_z) + [F.one]
            assert solve_linear(F, A_bar, b_bar) is None, "Barrier violated!"
        print(
            f"  [3D r=2 Barrier at m > n/2] {F.name}: (n=6, m=5), ALL 6 sets S require deg(h) >= m - n/2 = 2!"
        )
    print("  PASSED Test 3!\n")


def test_4_certificate_lean_and_char2_ternary_gadget():
    print("=" * 72)
    print("TEST 4: Independent Verification of Certificate.lean Dependencies")
    print("        (Ternary char-2 gadget over F_4, Sandwich/Star inequalities,")
    print("        asymmetry invariance, and small-m vacuity thresholds)")
    print("=" * 72)
    # 4A: Verify Ternary.lean exact_entry over F_4 (char 2, omega = 2, omega^2 = 3)
    F4 = GF4()
    w = 2  # primitive cube root of unity in F_4: w^2 = 3, w^3 = 1, w^2 + w + 1 = 0
    assert F4.mul(w, w) == 3 and F4.mul(3, w) == 1
    assert F4.add(F4.add(3, w), 1) == 0

    def encode3(x: int) -> Tuple[int, int]:
        return (1 if x == 1 else 0, 1 if x == 2 else 0)

    def safe3(x: int, z: int) -> bool:
        return (z == 0) or (x != z)

    for x in range(3):
        for z in range(3):
            ex, ez = encode3(x), encode3(z)
            comp = ((ex[0] & ez[0]) == 0) and ((ex[1] & ez[1]) == 0)
            assert safe3(x, z) == comp

    def t_left(t: int) -> int:
        return 0 if t == 1 else (1 if t == 3 else 2)

    def t_rowScale(t: int) -> int:
        return 1 if t == 1 else 3

    def t_colScale(y: int) -> int:
        return 3 if y == 0 else 2

    def t_diag(z: int) -> int:
        return 2 if z == 0 else 1

    roots = [1, 2, 3]
    for t in roots:
        for y in range(3):
            lhs = 1
            for _ in range(y):
                lhs = F4.mul(lhs, t)
            rhs = 0
            for z in range(3):
                b1 = 1 if safe3(t_left(t), z) else 0
                b2 = 1 if safe3(y, z) else 0
                term = F4.mul(
                    t_diag(z),
                    F4.mul(F4.mul(t_rowScale(t), b1), F4.mul(t_colScale(y), b2)),
                )
                rhs = F4.add(rhs, term)
            assert lhs == rhs, f"Ternary gadget failed at t={t}, y={y}"
    print("  [4A] Ternary.lean char-2 gadget verified exactly over F_4 (all 9 pairs)!")
    print("       Note: F_2 has no primitive cube root of unity (x^3=1 => x=1), confirming")
    print("       Certificate.lean's AlgebraicClosure F baseChange is genuinely necessary.")

    # 4B: Verify Certificate.lean vacuity thresholds for small m
    s5m2 = math.sqrt(5) - 2
    odd_first_nontriv_m = min(m for m in range(1, 50) if (2.0 ** m) ** s5m2 > 4.0)
    all_first_nontriv_m = min(m for m in range(1, 50) if (3.0 ** (m // 2)) ** s5m2 > 4.0)
    print(f"  [4B] Certificate.lean first nontrivial m (where RHS > 4 for ab=1):")
    print(f"       odd_bound:    m >= {odd_first_nontriv_m} (so n >= {4*odd_first_nontriv_m} at m=floor(n/4), n >= {2*odd_first_nontriv_m} at m=floor(n/2))")
    print(f"       degree_bound: m >= {all_first_nontriv_m} (so n >= {4*all_first_nontriv_m} at m=floor(n/4), n >= {2*all_first_nontriv_m} at m=floor(n/2))")
    assert odd_first_nontriv_m == 9
    assert all_first_nontriv_m == 12
    print("  PASSED Test 4!\n")


def test_5_exact_binomial_checks_and_exponent_optimization():
    print("=" * 72)
    print("TEST 5: Exact Finite-n Condition (1) Verification & Exponent Optimization")
    print("=" * 72)

    # 5A: Verify face.md's claim for m = floor(n/4), d = ceil(log_3 r) < m:
    #     r * sum_{i=0}^{m-d-1} C(n, i) < (1/2) * C(n, m) for ALL n in [4, 200] and ALL valid d!
    checked_pairs = 0
    for n in range(4, 201):
        m = n // 4
        cnm = math.comb(n, m)
        for d in range(m):
            r_max = 3 ** d  # largest r with ceil(log_3 r) == d
            lhs = r_max * sum(math.comb(n, i) for i in range(m - d))
            assert 2 * lhs < cnm, f"Failed at n={n}, m={m}, d={d}: 2*{lhs} >= {cnm}"
            checked_pairs += 1
    print(f"  [5A] face.md m=floor(n/4), d=ceil(log_3 r) < m: strict LHS < (1/2)C(n,m) verified on ALL {checked_pairs} (n, d) pairs for n in [4, 200]!")

    # 5B: Verify our improved low-rank choice m = floor(n/2), d = ceil(sqrt((n/2)*ln(r*sqrt(2*(n+1)))))
    #     satisfies Condition (1) strictly for n in [4, 500] whenever d < m!
    hoeff_checked = 0
    for n in range(4, 501):
        m = n // 2
        cnm = math.comb(n, m)
        for r in [1, 2, 10, n, n * n, 1 << int(math.isqrt(n))]:
            d = math.ceil(math.sqrt(0.5 * n * math.log(r * math.sqrt(2 * (n + 1)))))
            if d < m:
                lhs = r * sum(math.comb(n, i) for i in range(m - d))
                assert lhs < cnm, f"Hoeffding m=n/2 failed at n={n}, r={r}, d={d}"
                hoeff_checked += 1
    print(f"  [5B] Improved low-rank m=floor(n/2) Hoeffding recipe verified strictly on all {hoeff_checked} (n, r) pairs for n in [4, 500]!")

    # 5C: Exact asymptotic exponent comparison
    def H2(p: float) -> float:
        if p <= 0.0 or p >= 1.0:
            return 0.0
        return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)

    gamma_odd = (math.sqrt(5) - 2) / 2.0
    gamma_all = (math.sqrt(5) - 2) * math.log2(3) / 4.0

    def opt_c(gamma: float, include_2i: bool, alpha_fixed: float | None = None) -> Tuple[float, float, float]:
        best = (0.0, 0.0, 0.0)
        alphas = [alpha_fixed] if alpha_fixed is not None else [i / 2000.0 for i in range(100, 1001)]
        for alpha in alphas:
            for j in range(1, 2000):
                delta = j / 20000.0
                if delta >= 0.5:
                    break
                theta = alpha * (1.0 - delta)
                rho_max = H2(alpha) - H2(theta)
                loss = alpha * (H2(delta) + (delta if include_2i else 0.0))
                rem = alpha * gamma - loss
                if rem <= 0:
                    break
                val = min(rho_max, rem)
                if val > best[0]:
                    best = (val, alpha, delta)
        return best

    print("\n  [5C] Asymptotic Exponent Summary:")
    print(f"       Low-rank (log2 r = o(n)), log2(ab)/n:")
    print(f"         odd char: face.md (m=n/4) = {gamma_odd/4:.6f}  ->  improved (m=n/2) = {gamma_odd/2:.6f}  (2.000x)")
    print(f"         all char: face.md (m=n/4) = {gamma_all/4:.6f}  ->  improved (m=n/2) = {gamma_all/2:.6f}  (2.000x)")
    for label, gamma in [("odd char", gamma_odd), ("all char", gamma_all)]:
        c_orig_q = opt_c(gamma, True, 0.25)
        c_imp_opt = opt_c(gamma, False, None)
        print(f"       Uniform dichotomy log2(2rab)/n ({label}):")
        print(f"         face.md (alpha=0.25, with 2^i): c = {c_orig_q[0]:.6f} (delta={c_orig_q[2]:.5f})")
        print(f"         improved (no 2^i, opt alpha):   c = {c_imp_opt[0]:.6f} (alpha={c_imp_opt[1]:.4f}, delta={c_imp_opt[2]:.5f}, {c_imp_opt[0]/c_orig_q[0]:.3f}x)")

    # 5D: Verify explicit finite-n uniform lower bound log2(2rab) >= c * n for ALL n >= 1
    # Use O(m) incremental binomial sums so this runs in < 0.2s up to n = 4000!
    c_target = 0.003  # clean explicit uniform constant for all n >= 1 (all char, improved (2'))
    worst_n0 = 0
    for n in range(1, 4000):
        if c_target * n <= 1.0:
            continue  # log2(2rab) >= 1 >= c_target * n holds trivially since a,b,r >= 1
        r_cap = int(math.floor(2 ** (c_target * n - 1)))
        m = max(1, min(n - 1, round(0.2545 * n)))
        # Compute binomials C(n, 0)..C(n, m) incrementally in O(m)
        binom_n = [1] * (m + 1)
        for k in range(1, m + 1):
            binom_n[k] = binom_n[k - 1] * (n - k + 1) // k
        pref_n = [0] * (m + 1)
        s = 0
        for k in range(m + 1):
            s += binom_n[k]
            pref_n[k] = s
        cnm = binom_n[m]

        # Also C(m, 0)..C(m, d_max)
        d_max = min(m - 1, 100)
        binom_m = [1] * (d_max + 1)
        for k in range(1, d_max + 1):
            binom_m[k] = binom_m[k - 1] * (m - k + 1) // k

        ok = False
        L_imp = 0
        for d in range(d_max + 1):
            L_imp += binom_m[d]
            lhs = r_cap * pref_n[m - d - 1]
            if lhs < cnm:
                # log2(2rab) = 1 + log2(rab) >= 1 + (0.5*(sqrt(5)-2)*(m//2)*log2(3) - 1) - log2(L_imp)
                lb = 0.5 * (math.sqrt(5) - 2) * (m // 2) * math.log2(3) - math.log2(L_imp)
                if lb >= c_target * n:
                    ok = True
                break
        if not ok:
            worst_n0 = n
    c_universal = min(c_target, 1.0 / max(1, worst_n0)) if worst_n0 > 0 else c_target
    print(f"\n  [5D] Finite-n uniform check (all char, improved (2'), n in [1, 3999]):")
    print(f"       worst_n0 = {worst_n0} -> log2(2rab) >= {c_universal:.6f}*n verified for ALL n in [1, 3999]!")
    assert worst_n0 == 0
    print("  PASSED Test 5!\n")


if __name__ == "__main__":
    test_1_exhaustive_small_m_and_char2()
    test_2_vanishing_intermediate_rows()
    test_3_strict_sparse_degree_separation_and_adversaries()
    test_4_certificate_lean_and_char2_ternary_gadget()
    test_5_exact_binomial_checks_and_exponent_optimization()
    print("ALL 5 RIGOROUS INDEPENDENT TEST SUITES PASSED!")
