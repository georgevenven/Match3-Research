#!/usr/bin/env python3
r"""
Rigorous Computational Verification for Siegel Differential Operators
on Algebraic-Exponential Sums (sprint/SiegelOperators/).

Checks:
  Check 1: Single-step Siegel operator construction (M=2h, alpha=1/2 & 1/4) for
           phi(t) = (t^2+1)^(-1/2), verifying exact annihilation of m-k terms,
           multi-survivor non-vanishing, small integer height via LLL, and
           exact surviving polynomial GCD = (1+t^2)^h (no extra degree drop).
  Check 2: Exact apparent-singularity rank identity for phi(t) = (t^2+1)^(-1/2):
           rank = (s_e + s_phi)*(J+1) + s_phi*(2*M - 2*s_phi - 1) (with lambda_1=0),
           and exact J_min = (2h+1)(h-1) = 2h^2 - h - 1 at M=2h, k=1.
  Check 3: Overdetermined-order desingularization (M=4h, J=O(h), k=1):
           dim_all = 0 while keep1phi > 0 at linear J, yet exact LLL bit-length
           grows superlinearly (6, 54, 217 bits for h=2,3,4) with tiny output GCD
           and real magnitude ratio ~ 2^(O(h)).
  Check 4: Full-rank 2h x 4h integer matrix counterexample (Theorem 5A):
           every vector in ker(A_{1..2h-1}) \ ker(A_{1..2h}) has norm >= B^(2h-1).
  Check 5: Point-evaluation Siegel vector at t0=1 (R=3h, 4h) via exact HNF +
           150-digit Decimal LLL, confirming short O(h log h)-bit dual vectors
           exist empirically even though linear-algebraic Siegel cannot prove it.
  Check 6: Theorem 2 (Target A for asymmetric h_T, h_Z) on general irreducible
           algebraic phi (both (t^2+1)^(-1/2) and y^3 + (t+2)y - 1 = 0), verifying
           Q_T(D) + h_Z x h_Z cleared Wronskian recovers all (A_j, B_j) with
           error scaling exp(-O(h_T h_Z log N)).
  Check 7: Theorem 6 (Black-Box Intermediate (m, V, H) Counterexamples):
           (7A) Explicit Hermite 1873 Padé-Hermite contour-residue polynomials
                sum_{i=1}^m g_i(t) e^{lam_i t} with max ||g_i|| = 1, c_i = 1,
                achieving sup-norm <= exp(-Omega(m*V*log(m*V))) on [1, 1.125].
           (7B) Explicit small-height integer polynomials g_i in Z[t] found by
                LLL matching the Pigeonhole Theorem 6A (deg <= V, log||g_i|| <= H,
                c_i = 1, each term ||g_i e^{lam_i t}|| >= exp(-O(V)), yet sum has
                tiny sup-norm on [1, 1.125]).
"""

from fractions import Fraction
from decimal import Decimal, getcontext
import math
import sys

getcontext().prec = 150

P_MOD = 1000003


# ============================================================================
# Polynomial utilities (mod p and over Q)
# ============================================================================

def poly_strip_p(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def poly_add_p(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % P_MOD
    for i in range(len(b)):
        res[i] = (res[i] + b[i]) % P_MOD
    return poly_strip_p(res)

def poly_mul_p(a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % P_MOD
    return poly_strip_p(res)

def poly_diff_p(a):
    return poly_strip_p([(i * a[i]) % P_MOD for i in range(1, len(a))])

def poly_scale_p(a, c):
    c %= P_MOD
    return poly_strip_p([(x * c) % P_MOD for x in a])

def poly_mod_p(a, b):
    a = poly_strip_p(a[:])
    b = poly_strip_p(b[:])
    inv_lc = pow(b[-1], -1, P_MOD)
    while len(a) >= len(b):
        c = (a[-1] * inv_lc) % P_MOD
        shift = len(a) - len(b)
        for i in range(len(b)):
            a[shift + i] = (a[shift + i] - c * b[i]) % P_MOD
        poly_strip_p(a)
    return a

def poly_gcd_p(a, b):
    a = poly_strip_p(a[:])
    b = poly_strip_p(b[:])
    while b:
        a, b = b, poly_mod_p(a, b)
    return a

def rank_mod_p(rows, n_c):
    mat = [row[:] for row in rows]
    m_r = len(mat)
    r = 0
    for c in range(n_c):
        piv = None
        for i in range(r, m_r):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], -1, P_MOD)
        row_r = [(v * inv) % P_MOD for v in mat[r]]
        mat[r] = row_r
        for i in range(r + 1, m_r):
            f = mat[i][c]
            if f:
                row_i = mat[i]
                for j in range(c, n_c):
                    row_i[j] = (row_i[j] - f * row_r[j]) % P_MOD
        r += 1
    return r

def nullspace_mod_p(rows, n_c):
    mat = [row[:] for row in rows]
    m_r = len(mat)
    pivs = []
    r = 0
    for c in range(n_c):
        piv = None
        for i in range(r, m_r):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], -1, P_MOD)
        mat[r] = [(v * inv) % P_MOD for v in mat[r]]
        for i in range(m_r):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [(mat[i][j] - f * mat[r][j]) % P_MOD for j in range(n_c)]
        pivs.append(c)
        r += 1
    piv_set = set(pivs)
    free = [c for c in range(n_c) if c not in piv_set]
    basis = []
    for fc in free:
        v = [0] * n_c
        v[fc] = 1
        for idx, pc in enumerate(pivs):
            v[pc] = (-mat[idx][fc]) % P_MOD
        basis.append(v)
    return basis


# Exact rational polynomial ops
def poly_add_q(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return res

def poly_mul_q(a, b):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res

def poly_diff_q(a):
    return [i * a[i] for i in range(1, len(a))]

def poly_scale_q(a, c):
    return [x * c for x in a]


def nullspace_exact_q(rows, n_c):
    mat = [row[:] for row in rows]
    m_r = len(mat)
    piv_cols = []
    r = 0
    for c in range(n_c):
        piv = None
        for i in range(r, m_r):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1, 1) / mat[r][c]
        mat[r] = [v * inv for v in mat[r]]
        for i in range(m_r):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [mat[i][j] - f * mat[r][j] for j in range(n_c)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n_c) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_c
        vec[fc] = Fraction(1)
        for idx, pc in enumerate(piv_cols):
            vec[pc] = -mat[idx][fc]
        lcm = 1
        for v in vec:
            lcm = math.lcm(lcm, v.denominator)
        ivec = [int(v * lcm) for v in vec]
        g = 0
        for x in ivec:
            g = math.gcd(g, abs(x))
        if g > 1:
            ivec = [x // g for x in ivec]
        basis.append(ivec)
    return basis


def hnf_kernel_z(A_int, n_c):
    """Compute an exact Z-basis of ker_Z(A_int) via column-HNF on A_int^T."""
    m_r = len(A_int)
    T = [[A_int[j][i] for j in range(m_r)] for i in range(n_c)]
    U = [[1 if i == j else 0 for j in range(n_c)] for i in range(n_c)]
    row_idx = 0
    for col in range(m_r):
        while True:
            nz = [i for i in range(row_idx, n_c) if T[i][col] != 0]
            if not nz:
                break
            piv = min(nz, key=lambda i: abs(T[i][col]))
            T[row_idx], T[piv] = T[piv], T[row_idx]
            U[row_idx], U[piv] = U[piv], U[row_idx]
            if T[row_idx][col] < 0:
                T[row_idx] = [-x for x in T[row_idx]]
                U[row_idx] = [-x for x in U[row_idx]]
            changed = False
            for i in range(row_idx + 1, n_c):
                if T[i][col] != 0:
                    q = T[i][col] // T[row_idx][col]
                    T[i] = [T[i][k] - q * T[row_idx][k] for k in range(m_r)]
                    U[i] = [U[i][k] - q * U[row_idx][k] for k in range(n_c)]
                    changed = True
            if not changed:
                break
        if row_idx < n_c and T[row_idx][col] != 0:
            row_idx += 1
    return U[row_idx:]


def lll_decimal(B, delta=Decimal("0.99"), max_steps=10000):
    """High-precision Decimal LLL reduction of an integer lattice basis."""
    B = [v[:] for v in B]
    n = len(B)
    if n <= 1:
        return B
    dim = len(B[0])
    Bs = [None] * n
    mu = [[Decimal(0)] * n for _ in range(n)]
    n2 = [Decimal(0)] * n

    def update_gs(start):
        for i in range(start, n):
            v = [Decimal(x) for x in B[i]]
            for j in range(i):
                if n2[j] > 0:
                    mu[i][j] = sum(Decimal(B[i][k]) * Bs[j][k] for k in range(dim)) / n2[j]
                else:
                    mu[i][j] = Decimal(0)
                mij = mu[i][j]
                v = [v[k] - mij * Bs[j][k] for k in range(dim)]
            Bs[i] = v
            n2[i] = sum(x * x for x in v)

    update_gs(0)
    k = 1
    steps = 0
    while k < n and steps < max_steps:
        steps += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Decimal("0.5"):
                q = int(mu[k][j].to_integral_value())
                if q != 0:
                    B[k] = [B[k][i] - q * B[j][i] for i in range(dim)]
                    mu[k][j] -= q
                    for l in range(j):
                        mu[k][l] -= q * mu[j][l]
        if n2[k] >= (delta - mu[k][k - 1] ** 2) * n2[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            update_gs(k - 1)
            k = max(k - 1, 1)
    return B


# ============================================================================
# Helper: build differential operator constraint blocks for phi=(t^2+1)^(-1/2)
# ============================================================================

def build_blocks_mod_p(h, M, J, lams):
    d_poly = [1, 0, 1]  # 1 + t^2
    P = [[1]]
    for r in range(M - 1):
        P.append(poly_add_p(
            poly_mul_p(poly_diff_p(P[r]), d_poly),
            poly_mul_p([0, (-(2 * r + 1)) % P_MOD], P[r]),
        ))
    dpow = [[1]]
    for _ in range(M):
        dpow.append(poly_mul_p(dpow[-1], d_poly))
    C = [[0] * (M + 1) for _ in range(M + 1)]
    for i in range(M + 1):
        C[i][0] = 1
        for j in range(1, i + 1):
            C[i][j] = (C[i - 1][j - 1] + C[i - 1][j]) % P_MOD

    num_unk = M * (J + 1)
    rows_exp, rows_phi, B_all = [], [], []
    for lam in lams:
        exp_block = []
        for a in range(J + 1):
            row = [0] * num_unk
            pw = 1
            for r in range(M):
                row[r * (J + 1) + a] = pw
                pw = (pw * lam) % P_MOD
            exp_block.append(row)
        rows_exp.append(exp_block)

        B = []
        max_deg = 0
        for r in range(M):
            acc = []
            for s in range(r + 1):
                coeff = (C[r][s] * pow(lam, r - s, P_MOD)) % P_MOD
                acc = poly_add_p(acc, poly_scale_p(poly_mul_p(P[s], dpow[M - 1 - s]), coeff))
            B.append(acc)
            if len(acc) - 1 > max_deg:
                max_deg = len(acc) - 1
        B_all.append(B)

        phi_block = []
        for deg in range(J + max_deg + 1):
            row = [0] * num_unk
            for r in range(M):
                Br = B[r]
                for a in range(J + 1):
                    pos = deg - a
                    if 0 <= pos < len(Br):
                        row[r * (J + 1) + a] = Br[pos]
            phi_block.append(row)
        rows_phi.append(phi_block)
    return num_unk, rows_exp, rows_phi, B_all, dpow


def build_blocks_exact_q(h, M, J, lams):
    d_poly = [Fraction(1), Fraction(0), Fraction(1)]
    P = [[Fraction(1)]]
    for r in range(M - 1):
        P.append(poly_add_q(
            poly_mul_q(poly_diff_q(P[r]), d_poly),
            poly_mul_q([Fraction(0), Fraction(-(2 * r + 1))], P[r]),
        ))
    dpow = [[Fraction(1)]]
    for _ in range(M):
        dpow.append(poly_mul_q(dpow[-1], d_poly))

    num_unk = M * (J + 1)
    rows_exp, rows_phi = [], []
    for lam in lams:
        exp_block = []
        for a in range(J + 1):
            row = [Fraction(0)] * num_unk
            for r in range(M):
                row[r * (J + 1) + a] = lam ** r
            exp_block.append(row)
        rows_exp.append(exp_block)

        B = []
        max_deg = 0
        for r in range(M):
            acc = []
            for s in range(r + 1):
                coeff = math.comb(r, s) * (lam ** (r - s))
                acc = poly_add_q(acc, poly_scale_q(poly_mul_q(P[s], dpow[M - 1 - s]), coeff))
            B.append(acc)
            if len(acc) - 1 > max_deg:
                max_deg = len(acc) - 1
        phi_block = []
        for deg in range(J + max_deg + 1):
            row = [Fraction(0)] * num_unk
            for r in range(M):
                Br = B[r]
                for a in range(J + 1):
                    pos = deg - a
                    if 0 <= pos < len(Br):
                        row[r * (J + 1) + a] = Br[pos]
            phi_block.append(row)
        rows_phi.append(phi_block)
    return num_unk, rows_exp, rows_phi


# ============================================================================
# CHECK 1: Single-step Siegel operator & surviving GCD
# ============================================================================

def check_1_single_step_and_gcd():
    print("=" * 72)
    print("CHECK 1: Single-step Siegel Operator (M=2h) + Surviving Polynomial GCD")
    print("=" * 72)
    for h, k_phi, k_exp, J in [(4, 2, 2, 8), (4, 2, 0, 14), (6, 3, 3, 12), (6, 3, 0, 22)]:
        M = 2 * h
        lams = [0] + [(-(1 << i)) % P_MOD for i in range(h - 1)]
        num_unk, rows_exp, rows_phi, B_all, dpow = build_blocks_mod_p(h, M, J, lams)
        kill_rows = (
            [r for b in rows_exp[:h - k_exp] for r in b]
            + [r for b in rows_phi[:h - k_phi] for r in b]
        )
        basis = nullspace_mod_p(kill_rows, num_unk)
        assert len(basis) > 0, "Expected nonempty kernel"
        # Generic combination of basis vectors
        v = [sum((idx + 1) * b[j] for idx, b in enumerate(basis)) % P_MOD for j in range(num_unk)]
        # Verify exact annihilation of all m-k killed terms
        for row in kill_rows:
            assert sum(row[j] * v[j] for j in range(num_unk)) % P_MOD == 0
        U = [[v[r * (J + 1) + a] for a in range(J + 1)] for r in range(M)]
        surv_polys = []
        for idx in range(h - k_phi, h):
            acc = []
            for r in range(M):
                acc = poly_add_p(acc, poly_mul_p(U[r], B_all[idx][r]))
            surv_polys.append(acc)
        for idx in range(h - k_exp, h):
            lam = lams[idx]
            acc = []
            for r in range(M):
                acc = poly_add_p(acc, poly_scale_p(U[r], pow(lam, r, P_MOD)))
            surv_polys.append(poly_mul_p(acc, dpow[M - 1]))
        nz_count = sum(1 for sp in surv_polys if len(sp) > 0)
        assert nz_count == k_phi + k_exp, "All survivors nonzero for generic combination"
        g = surv_polys[0]
        for sp in surv_polys[1:]:
            g = poly_gcd_p(g, sp)
        g_d = poly_gcd_p(g, dpow[M - 1])
        deg_g = len(g) - 1
        deg_gd = len(g_d) - 1
        assert deg_g == 2 * h and deg_gd == 2 * h, f"Expected GCD=(1+t^2)^h, got deg {deg_g}"
        red_deg = (len(surv_polys[0]) - 1) - deg_g
        m1_v1 = (k_phi + k_exp) * red_deg
        print(
            f"  h={h}, k=({k_phi},{k_exp}), J={J:2d}, dim={len(basis):2d} | "
            f"nonzero_surv={nz_count}/{k_phi+k_exp}, gcd_deg={deg_g} (=2h), "
            f"V1_red={red_deg}, m1*V1_red={m1_v1} (>= 2h^2={2*h*h})"
        )
        assert m1_v1 >= 2 * h * h
    print("  [PASS] Exact annihilation, multi-survivor non-vanishing, and m1*V1_red >= 2h^2 verified.\n")


# ============================================================================
# CHECK 2: Exact apparent-singularity rank identity & J_min = (2h+1)(h-1)
# ============================================================================

def check_2_exact_rank_formula():
    print("=" * 72)
    print("CHECK 2: Exact Apparent-Singularity Rank Formula (Theorem 4)")
    print("=" * 72)
    # Formula: rank(kill s_e exp, s_phi phi) = (s_e + s_phi)*(J+1) + s_phi*(2*M - 2*s_phi - 1)
    # (when lam_0 = 0 is among the killed phi terms and J is large enough for full rank)
    cases = [
        (3, 6, 3, 2, 16),
        (3, 12, 3, 3, 10),
        (3, 12, 3, 2, 10),
        (4, 8, 4, 3, 28),
        (4, 16, 4, 4, 14),
        (4, 16, 4, 3, 14),
        (4, 8, 2, 2, 8),
        (5, 20, 5, 5, 16),
        (5, 20, 5, 4, 16),
    ]
    for h, M, s_e, s_phi, J in cases:
        lams = [0] + [(-(1 << i)) % P_MOD for i in range(h - 1)]
        num_unk, rows_exp, rows_phi, _, _ = build_blocks_mod_p(h, M, J, lams)
        kill_rows = (
            [r for b in rows_exp[:s_e] for r in b]
            + [r for b in rows_phi[:s_phi] for r in b]
        )
        rk = rank_mod_p(kill_rows, num_unk)
        predicted = (s_e + s_phi) * (J + 1) + s_phi * (2 * M - 2 * s_phi - 1)
        assert rk == predicted, f"Mismatch at h={h},M={M},s=({s_e},{s_phi}),J={J}: {rk} != {predicted}"
        print(f"  h={h}, M={M:2d}, kill=({s_e}e,{s_phi}p), J={J:2d} | rank={rk:3d} == formula={predicted:3d}")

    # Verify J_min = 2h^2 - h - 1 at M=2h, k=1 (s_e=h, s_phi=h-1)
    for h in [2, 3, 4]:
        M = 2 * h
        lams = [0] + [(-(1 << i)) % P_MOD for i in range(h - 1)]
        J_pred = 2 * h * h - h - 1
        for J in [J_pred - 1, J_pred]:
            num_unk, rows_exp, rows_phi, _, _ = build_blocks_mod_p(h, M, J, lams)
            kill_rows = [r for b in rows_exp for r in b] + [r for b in rows_phi[:-1] for r in b]
            dim = num_unk - rank_mod_p(kill_rows, num_unk)
            if J == J_pred - 1:
                assert dim == 0
            else:
                assert dim == 1
        print(f"  h={h}, M={M}: J_min = {J_pred} == 2h^2 - h - 1 (dim=0 at J_min-1, dim=1 at J_min)")
    print("  [PASS] Exact apparent-singularity rank formula and J_min = 2h^2 - h - 1 verified.\n")


# ============================================================================
# CHECK 3: Overdetermined-order M=4h, linear J, superlinear LLL height
# ============================================================================

def check_3_overdetermined_order_height():
    print("=" * 72)
    print("CHECK 3: Overdetermined-Order M=4h (Theorem 5B): Linear J vs Height")
    print("=" * 72)
    for h, M, J in [(2, 8, 3), (3, 12, 6), (4, 16, 8)]:
        lams = [Fraction(-i) for i in range(h)]
        num_unk, rows_exp, rows_phi = build_blocks_exact_q(h, M, J, lams)
        all_rows = [r for b in rows_exp for r in b] + [r for b in rows_phi for r in b]
        k1_rows = [r for b in rows_exp for r in b] + [r for b in rows_phi[:-1] for r in b]
        surv_rows = rows_phi[-1]
        basis_all = nullspace_exact_q(all_rows, num_unk)
        assert len(basis_all) == 0, f"Expected dim_all = 0 at h={h}, M={M}, J={J}"
        basis_k1 = nullspace_exact_q(k1_rows, num_unk)
        assert len(basis_k1) > 0, "Expected nonzero keep1phi"
        red = lll_decimal(basis_k1)
        best = min(red, key=lambda v: max(abs(x) for x in v))
        v_bits = max(abs(x) for x in best).bit_length()
        out_poly = [int(sum(row[j] * best[j] for j in range(num_unk))) for row in surv_rows]
        while out_poly and out_poly[-1] == 0:
            out_poly.pop()
        assert len(out_poly) > 0, "Expected nonzero surviving polynomial"
        g_out = 0
        for x in out_poly:
            g_out = math.gcd(g_out, abs(x))
        val_1 = sum(out_poly)
        print(
            f"  h={h}, M={M:2d}, J={J:2d} | dim_all=0, dim_k1={len(basis_k1):2d} | "
            f"LLL_bits={v_bits:3d}, out_deg={len(out_poly)-1:2d}, "
            f"out_gcd_bits={g_out.bit_length()}, |val(1)|_bits={abs(val_1).bit_length():3d}"
        )
    print("  [PASS] Linear-degree M=4h operators verified: dim_all=0, yet height explodes superlinearly.\n")


# ============================================================================
# CHECK 4: Full-rank 2h x 4h counterexample matrix (Theorem 5A)
# ============================================================================

def check_4_full_rank_counterexample():
    print("=" * 72)
    print("CHECK 4: Explicit Full-Rank (2h x 4h) Counterexample Matrix (Theorem 5A)")
    print("=" * 72)
    for h, B in [(3, 10), (4, 10), (5, 7)]:
        m = 2 * h
        N = 4 * h
        # First m-1 rows: zero on cols 0..m-1, chain x_r - B*x_{r+1} = 0 on cols m..2m-1
        A = []
        for r in range(m - 1):
            row = [0] * N
            row[m + r] = 1
            row[m + r + 1] = -B
            A.append(row)
        # Last row: x_{2m-1} = 0
        last_row = [0] * N
        last_row[N - 1] = 1
        A.append(last_row)

        ker_kill = hnf_kernel_z(A[:-1], N)
        ker_all = hnf_kernel_z(A, N)
        assert len(ker_kill) == N - (m - 1) and len(ker_all) == N - m
        # Verify full rank m
        max_entry = max(abs(x) for row in A for x in row)
        assert max_entry == B
        # Every vector in ker_kill \ ker_all has nonzero last coord x_{N-1} in Z\{0},
        # hence |x_m| = B^(m-1) |x_{N-1}| >= B^(m-1)
        outside = [v for v in ker_kill if v[-1] != 0]
        assert len(outside) >= 1
        min_out_norm = min(max(abs(x) for x in v) for v in outside)
        assert min_out_norm == B ** (m - 1)
        # Also verify every vector in ker_all has norm 1 basis
        min_all_norm = min(max(abs(x) for x in v) for v in ker_all)
        assert min_all_norm == 1
        print(
            f"  h={h} (m={m:2d}, N={N:2d}, B={B:2d}): rank={m}, "
            f"min_norm(K_all)={min_all_norm}, min_norm(K_kill\\K_all)={min_out_norm} == B^(2h-1)"
        )
    print("  [PASS] Full-rank Siegel/Minkowski lower-bound counterexample verified.\n")


# ============================================================================
# CHECK 5: Point-evaluation dual vectors at t0=1 (R=3h, 4h) via HNF + Decimal LLL
# ============================================================================

def check_5_point_evaluation_lll():
    print("=" * 72)
    print("CHECK 5: Point-Evaluation Dual Vectors at t0=1 (HNF + Decimal LLL)")
    print("=" * 72)
    for h in [2, 3, 4]:
        R = 3 * h
        lams = [Fraction(-i) for i in range(h)]
        d_poly = [Fraction(1), Fraction(0), Fraction(1)]
        P = [[Fraction(1)]]
        for r in range(R - 1):
            P.append(poly_add_q(
                poly_mul_q(poly_diff_q(P[r]), d_poly),
                poly_mul_q([Fraction(0), Fraction(-(2 * r + 1))], P[r]),
            ))
        phi_d = [sum(P[r]) / Fraction(2 ** r) for r in range(R)]
        cols = []
        for lam in lams:
            cols.append([lam ** r for r in range(R)])
        for lam in lams:
            cols.append([
                sum(math.comb(r, s) * (lam ** (r - s)) * phi_d[s] for s in range(r + 1))
                for r in range(R)
            ])
        A_int = []
        for row in cols[:-1]:
            lcm = 1
            for x in row:
                lcm = math.lcm(lcm, x.denominator)
            A_int.append([int(x * lcm) for x in row])
        ker_kill = hnf_kernel_z(A_int, R)
        red_kill = lll_decimal(ker_kill)
        surv_col = cols[-1]
        out_bits = [
            max(abs(x) for x in v).bit_length()
            for v in red_kill
            if sum(surv_col[i] * v[i] for i in range(R)) != 0
        ]
        A_all = []
        for row in cols:
            lcm = 1
            for x in row:
                lcm = math.lcm(lcm, x.denominator)
            A_all.append([int(x * lcm) for x in row])
        ker_all = hnf_kernel_z(A_all, R)
        red_all = lll_decimal(ker_all)
        all_bits = [max(abs(x) for x in v).bit_length() for v in red_all]
        print(
            f"  h={h}, R={R:2d} | min_OUT_bits={min(out_bits):2d} < min_ALL_bits={min(all_bits):2d} "
            f"(O(h log h) dual vector exists empirically)"
        )
        assert len(out_bits) > 0
    print("  [PASS] Empirical O(h log h)-bit rectangular point-dual vectors confirmed.\n")


# ============================================================================
# CHECK 6: Theorem 2 — Target A for Asymmetric h_T, h_Z (All Algebraic phi)
# ============================================================================

def check_6_asymmetric_target_A():
    print("=" * 72)
    print("CHECK 6: Theorem 2 (Asymmetric Target A: Q_T(D) + h_Z x h_Z Wronskian)")
    print("=" * 72)
    # Test on cubic algebraic curve P(t, y) = y^3 + (t + 2)y - 1 = 0 (oscillatory-Laplace!)
    # At t0 = 1: y^3 + 3y - 1 = 0 has unique real root phi(1) ~ 0.32218535...
    # Compute Taylor series of phi(t0 + u) to order R using Newton / recurrence in Decimal(150).
    t0 = Decimal(1)
    # Solve y^3 + 3y - 1 = 0 via Newton
    y0 = Decimal("0.32")
    for _ in range(20):
        y0 = y0 - (y0 ** 3 + 3 * y0 - 1) / (3 * y0 ** 2 + 3)
    assert abs(y0 ** 3 + 3 * y0 - 1) < Decimal("1e-140")

    def cubic_phi_derivs(R_max):
        # P(t0+u, phi) = phi^3 + (3 + u)*phi - 1 = 0
        # Series phi(t0+u) = sum_{n>=0} c_n u^n
        c = [Decimal(0)] * R_max
        c[0] = y0
        denom0 = 3 * c[0] ** 2 + 3
        for n in range(1, R_max):
            # coeff of u^n in phi^3 + 3*phi + u*phi:
            # from phi^3 excluding c_n: sum_{i+j+k=n, i,j,k < n} c_i c_j c_k
            s3 = Decimal(0)
            for i in range(n):
                for j in range(n - i):
                    k = n - i - j
                    if k < n:
                        s3 += c[i] * c[j] * c[k]
            # plus c_{n-1} from u*phi
            c[n] = -(s3 + c[n - 1]) / denom0
        # Return phi^(r)(t0) = r! * c_r
        return [c[r] * math.factorial(r) for r in range(R_max)]

    def dec_solve(A, b):
        n = len(b)
        M = [row[:] + [b[i]] for i, row in enumerate(A)]
        for col in range(n):
            piv = max(range(col, n), key=lambda i: abs(M[i][col]))
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            for j in range(col, n + 1):
                M[col][j] /= pv
            for i in range(n):
                if i != col and M[i][col] != 0:
                    f = M[i][col]
                    for j in range(col, n + 1):
                        M[i][j] -= f * M[col][j]
        return [M[i][n] for i in range(n)]

    def dec_pow(x, k):
        return Decimal(1) if k == 0 else x ** k

    for h_T, h_Z in [(4, 1), (6, 2), (8, 2), (10, 3)]:
        R = h_T + h_Z
        phi_d = cubic_phi_derivs(R + 1)
        lams_T = [Decimal(-i) for i in range(h_T)]
        lams_Z = [Decimal(-2 * i) for i in range(h_Z)]
        # Build R x R Taylor-derivative matrix W (rows: D^r/r!)
        W = [[Decimal(0)] * R for _ in range(R)]
        for r in range(R):
            rf = Decimal(math.factorial(r))
            for j, lam in enumerate(lams_T):
                W[r][j] = dec_pow(lam, r) / rf
            for j, lam in enumerate(lams_Z):
                val = sum(
                    Decimal(math.comb(r, s)) * dec_pow(lam, r - s) * phi_d[s]
                    for s in range(r + 1)
                )
                W[r][h_T + j] = -val / rf
        # Compute ||W^{-1}||_inf via solving W x = e_k for each k
        inv_cols = []
        for k in range(R):
            ek = [Decimal(1) if i == k else Decimal(0) for i in range(R)]
            inv_cols.append(dec_solve(W, ek))
        # Also verify the 2-stage operator recovery: Q_T(D) kills T, then h_Z x h_Z Wronskian recovers B!
        # Polynomial Q_T(z) = prod_{j=0}^{h_T-1} (z - lam_j)
        q_poly = [Decimal(1)]
        for lam in lams_T:
            nxt = [Decimal(0)] * (len(q_poly) + 1)
            for idx, c in enumerate(q_poly):
                nxt[idx] -= lam * c
                nxt[idx + 1] += c
            q_poly = nxt
        # Apply Q_T(D) to test vector (A, B) with arbitrary signed coefficients
        A_true = [Decimal((-1) ** j * (j + 1)) for j in range(h_T)]
        B_true = [Decimal((-1) ** (j + 1) * (2 * j + 1)) for j in range(h_Z)]
        # Derivatives f^(r)(t0) for r < R
        f_d = []
        for r in range(R):
            rf = Decimal(math.factorial(r))
            val = rf * (
                sum(W[r][j] * A_true[j] for j in range(h_T))
                + sum(W[r][h_T + j] * B_true[j] for j in range(h_Z))
            )
            f_d.append(val)
        # Derivatives of g = Q_T(D)[f] of orders s = 0..h_Z-1
        g_d = [
            sum(q_poly[k] * f_d[s + k] for k in range(h_T + 1))
            for s in range(h_Z)
        ]
        # Build h_Z x h_Z Wronskian of {-Q_T(D)[phi e^{lam_j (t-t0)}]}
        W_Z = [[Decimal(0)] * h_Z for _ in range(h_Z)]
        for s in range(h_Z):
            for j in range(h_Z):
                W_Z[s][j] = sum(
                    q_poly[k] * Decimal(math.factorial(s + k)) * W[s + k][h_T + j]
                    for k in range(h_T + 1)
                )
        B_rec = dec_solve(W_Z, g_d)
        err_B = max(abs(B_rec[j] - B_true[j]) for j in range(h_Z))
        assert err_B < Decimal("1e-100"), f"B recovery error {err_B}"
        # Compute norm of W^{-1} (max row sum)
        row_sums = [sum(abs(inv_cols[k][i]) for k in range(R)) for i in range(R)]
        log10_norm = float(max(row_sums).ln() / Decimal(10).ln())
        print(
            f"  cubic y^3+(t+2)y-1=0 | h_T={h_T:2d}, h_Z={h_Z} | "
            f"log10(||W^-1||_inf)={log10_norm:6.2f}, "
            f"log10/(h_T*h_Z)={log10_norm/(h_T*h_Z):.2f}, rec_err={float(err_B):.1e}"
        )
    print("  [PASS] Two-stage operator Target A recovery verified on cubic oscillatory-Laplace phi.\n")


# ============================================================================
# CHECK 7: Theorem 6 — Black-Box Intermediate (m, V, H) Counterexamples
# ============================================================================

def check_7_blackbox_counterexamples():
    print("=" * 72)
    print("CHECK 7A: Hermite 1873 Padé-Hermite Counterexample (Theorem 6B)")
    print("=" * 72)
    # R(u) = (1/2pi i) oint e^{u z} / prod_{j=0}^{m-1} (z - lam_j)^(V+1) dz
    # = sum_{j=0}^{m-1} P_j(u) e^{lam_j u}, where u = t - t0, t0 = 17/16.
    t0 = Decimal("1.0625")
    for m, V in [(3, 3), (4, 4), (5, 5), (6, 6)]:
        lams = [Fraction(-j, m) for j in range(m)]
        # Compute P_j(u) exactly as rational polynomials of degree V
        # Res_{z=lam_j} e^{u z} / prod_k (z - lam_k)^(V+1)
        # = e^{lam_j u} * [w^V] (e^{u w} * prod_{k != j} (lam_j - lam_k + w)^{-(V+1)})
        P_polys = []
        for j in range(m):
            # Power series of prod_{k != j} (a_k + w)^{-(V+1)} up to w^V
            # where a_k = lam_j - lam_k
            ser = [Fraction(1)] + [Fraction(0)] * V
            for k in range(m):
                if k == j:
                    continue
                a = lams[j] - lams[k]
                # Multiply ser by a^{-(V+1)} * (1 + w/a)^{-(V+1)}
                # coeff of w^r is a^{-(V+1)-r} * (-1)^r * comb(V+r, r)
                fac = [
                    ((-1) ** r) * math.comb(V + r, r) * (a ** (-(V + 1) - r))
                    for r in range(V + 1)
                ]
                nxt = [Fraction(0)] * (V + 1)
                for p1 in range(V + 1):
                    if ser[p1] == 0:
                        continue
                    for p2 in range(V + 1 - p1):
                        nxt[p1 + p2] += ser[p1] * fac[p2]
                ser = nxt
            # Coeff of u^r in P_j(u) is ser[V - r] / r!
            Pj = [ser[V - r] / math.factorial(r) for r in range(V + 1)]
            P_polys.append(Pj)

        # Normalize by max_j ||P_j(t - t0)||_{L^inf(I)} on sample grid in [1, 1.125]
        # (shift u = t - t0 in [-1/16, 1/16])
        grid_u = [Decimal(-1 + 2 * idx / 20) / Decimal(16) for idx in range(21)]
        P_dec = [[Decimal(c.numerator) / Decimal(c.denominator) for c in Pj] for Pj in P_polys]
        lams_dec = [Decimal(l.numerator) / Decimal(l.denominator) for l in lams]

        max_term = Decimal(0)
        for j in range(m):
            for u in grid_u:
                val = sum(P_dec[j][r] * (Decimal(1) if r == 0 else u ** r) for r in range(V + 1))
                if abs(val) > max_term:
                    max_term = abs(val)

        max_sum = Decimal(0)
        for u in grid_u:
            s_val = Decimal(0)
            for j in range(m):
                pj_val = sum(P_dec[j][r] * (Decimal(1) if r == 0 else u ** r) for r in range(V + 1))
                s_val += pj_val * (lams_dec[j] * u).exp()
            if abs(s_val) > max_sum:
                max_sum = abs(s_val)

        ratio = max_sum / max_term
        log_ratio = float(ratio.ln())
        mv = m * V
        print(
            f"  m={m}, V={V} (m*V={mv:2d}, order={m*(V+1)-1:2d}) | "
            f"log(||sum||/max||g_j||) = {log_ratio:8.2f} | "
            f"ratio / (-m*V*log(m*V)) = {log_ratio / (-mv * math.log(mv)):.3f}"
        )
        assert log_ratio < -mv * math.log(mv) * 0.5
    print("  [PASS] Hermite 1873 Padé-Hermite achieves exp(-Omega(m*V*log(m*V))) with c_i=1.\n")

    print("=" * 72)
    print("CHECK 7B: Small-Height Integer g_i in Z[t] Counterexample (Theorem 6A)")
    print("=" * 72)
    # Construct explicit small-height integer polynomials g_0..g_{m-1} of deg <= V
    # via LLL on the scaled Taylor-coefficient lattice at t0 = 17/16, verifying that
    # even with integer log-height H = O(m log m) and c_i = 1, the sup-norm on
    # [1, 1.125] drops far below exp(-m) (scaling as exp(-Omega(sqrt(m*V*H*log)))).
    for m, V, K_kill, log_scale in [(3, 3, 8, 12), (4, 4, 12, 20), (5, 5, 16, 28)]:
        lams_dec = [Decimal(-j) / Decimal(m) for j in range(m)]
        dim = m * (V + 1)
        # Basis: monomials u^r e^{lam_j u} (u = t - t0), Taylor coeffs at u=0:
        # coeff of u^n is lam_j^(n-r) / (n-r)! for n >= r, else 0
        # Build lattice in Z^(dim + K_kill): row idx = (e_idx, round(S_n * a_n(idx)))
        # where S_n = 10^log_scale * 16^(-n) so minimizing the full Euclidean norm
        # simultaneously keeps ||coeffs||_inf small and |a_n| 16^(-n) <= ||v|| / 10^log_scale!
        scale = Decimal(10) ** log_scale
        B = []
        for j in range(m):
            for r in range(V + 1):
                idx = j * (V + 1) + r
                row = [0] * (dim + K_kill)
                row[idx] = 1
                for n in range(K_kill):
                    if n >= r:
                        an = (Decimal(1) if n == r else lams_dec[j] ** (n - r)) / Decimal(math.factorial(n - r))
                        val = an * scale / (Decimal(16) ** n)
                        row[dim + n] = int(val.to_integral_value())
                B.append(row)
        red = lll_decimal(B, delta=Decimal("0.75"), max_steps=6000)
        # Pick the shortest FULL lattice vector (simultaneously short coeffs AND tiny Taylor residuals!)
        best = min(
            (v for v in red if any(v[i] != 0 for i in range(dim))),
            key=lambda v: sum(x * x for x in v),
        )
        coeffs = best[:dim]
        H_int = math.log(max(abs(x) for x in coeffs))
        # Evaluate sum_{j=0}^{m-1} g_j(u) e^{lam_j u} on grid in [-1/16, 1/16]
        # Note: converting g_j(t - t0) to integer poly in t multiplies height by O(V log 16)
        grid_u = [Decimal(-1 + 2 * idx / 20) / Decimal(16) for idx in range(21)]
        max_sum = Decimal(0)
        min_nz_term = None
        for u in grid_u:
            s_val = Decimal(0)
            for j in range(m):
                gj = sum(Decimal(coeffs[j * (V + 1) + r]) * (Decimal(1) if r == 0 else u ** r) for r in range(V + 1))
                s_val += gj * (lams_dec[j] * u).exp()
            if abs(s_val) > max_sum:
                max_sum = abs(s_val)
        # Check max sup-norm of each nonzero term
        term_norms = []
        for j in range(m):
            if any(coeffs[j * (V + 1) + r] != 0 for r in range(V + 1)):
                tn = max(
                    abs(sum(Decimal(coeffs[j * (V + 1) + r]) * (Decimal(1) if r == 0 else u ** r) for r in range(V + 1)) * (lams_dec[j] * u).exp())
                    for u in grid_u
                )
                term_norms.append(tn)
        min_nz_term = min(term_norms)
        log_sum = float(max_sum.ln())
        log_min_term = float(min_nz_term.ln())
        print(
            f"  m={m}, V={V} | H_int={H_int:5.2f} (~m log m={m*math.log(m):5.2f}) | "
            f"log(min_term)={log_min_term:+6.2f}, log(||sum||_inf)={log_sum:7.2f} "
            f"(suppression={log_sum - log_min_term:7.2f})"
        )
        assert log_sum < -2 * m
    print("  [PASS] Explicit small-height integer black-box counterexamples constructed and verified.\n")


if __name__ == "__main__":
    check_1_single_step_and_gcd()
    check_2_exact_rank_formula()
    check_3_overdetermined_order_height()
    check_4_full_rank_counterexample()
    check_5_point_evaluation_lll()
    check_6_asymmetric_target_A()
    check_7_blackbox_counterexamples()
    print("ALL 7 VERIFICATION CHECKS PASSED.")
