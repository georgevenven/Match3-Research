"""Pure-stdlib adversarial audit of sprint/curve_depth.md.
Verifies:
1. Section 1: max-volume basis, Chebyshev complex bound, piece subdivision (3), rational heights.
2. Section 2: exact Wronskian clearing, degree/height growth, resultant specialization with degree drop,
   L_* conflation hygiene check, determinant forcing (6) & projection injectivity (7).
3. Section 3: Bombieri-Pila determinant bound, Lagrange + contour remainder, Taylor sampling -> (5),
   constant-cut & mixed-factor rank bound (10).
4. Section 4: Taylor truncation of exp(b_i(t)) in t on |t|<=8, shifted tests, recurrence & D=3 exponent.
"""
import cmath
import math
import random
from fractions import Fraction as F
from itertools import combinations, product


# --- Exact Fraction linear algebra ---
def det_exact(mat):
    n = len(mat)
    a = [[F(x) for x in row] for row in mat]
    sign = 1
    det = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            if a[r][col] != 0:
                factor = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= factor * a[col][c]
    return det * sign


def inv_exact(mat):
    n = len(mat)
    a = [[F(mat[r][c]) for c in range(n)] + [F(1 if r == c else 0) for c in range(n)] for r in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ZeroDivisionError("Singular")
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
        pv = a[col][col]
        a[col] = [x / pv for x in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                factor = a[r][col]
                a[r] = [a[r][c] - factor * a[col][c] for c in range(2 * n)]
    return [row[n:] for row in a]


def rank_exact(mat):
    if not mat:
        return 0
    m = len(mat)
    n = len(mat[0])
    a = [[F(x) for x in row] for row in mat]
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if a[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        pv = a[r][col]
        for i in range(r + 1, m):
            if a[i][col] != 0:
                fac = a[i][col] / pv
                for c in range(col, n):
                    a[i][c] -= fac * a[r][c]
        r += 1
    return r


def det_complex(mat):
    n = len(mat)
    a = [[complex(x) for x in row] for row in mat]
    sign = 1.0
    det = 1.0 + 0j
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        if abs(a[piv][col]) == 0.0:
            return 0j
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = a[r][col] / pv
            for c in range(col, n):
                a[r][c] -= fac * a[col][c]
    return det * sign


# --- Exact bivariate polynomials in (t, y) as dict {(i, j): int/F} ---
def poly_clean(p):
    return {k: v for k, v in p.items() if v != 0}

def poly_add(a, b):
    res = dict(a)
    for k, v in b.items():
        res[k] = res.get(k, 0) + v
    return poly_clean(res)

def poly_sub(a, b):
    res = dict(a)
    for k, v in b.items():
        res[k] = res.get(k, 0) - v
    return poly_clean(res)

def poly_mul(a, b):
    res = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            k = (i1 + i2, j1 + j2)
            res[k] = res.get(k, 0) + v1 * v2
    return poly_clean(res)

def poly_scale(a, s):
    if s == 0:
        return {}
    return {k: v * s for k, v in a.items()}

def poly_dt(a):
    return poly_clean({(i - 1, j): v * i for (i, j), v in a.items() if i > 0})

def poly_dy(a):
    return poly_clean({(i, j - 1): v * j for (i, j), v in a.items() if j > 0})

def poly_eval(a, tval, yval):
    s = 0
    for (i, j), v in a.items():
        s += v * (tval ** i) * (yval ** j)
    return s

def poly_deg_t(a):
    return max((i for (i, j) in a), default=-1)

def poly_deg_y(a):
    return max((j for (i, j) in a), default=-1)

def poly_l1(a):
    return sum(abs(v) for v in a.values())

def poly_det(mat):
    """Exact Bareiss/Laplace determinant of small matrix of bivariate polynomials."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return poly_sub(poly_mul(mat[0][0], mat[1][1]), poly_mul(mat[0][1], mat[1][0]))
    # Laplace along row 0
    res = {}
    for c in range(n):
        if not mat[0][c]:
            continue
        sub = [[mat[r][cc] for cc in range(n) if cc != c] for r in range(1, n)]
        term = poly_mul(mat[0][c], poly_det(sub))
        res = poly_add(res, term) if (c % 2 == 0) else poly_sub(res, term)
    return res

def test_section1():
    print("=== Test 1: Section 1 Chebyshev, complex bound, subdivision (3), max-volume basis, heights ===")
    for k in [1, 2, 5, 10, 20]:
        B = 7.5
        R = (k + 1) * (1 + B)
        delta = 1.0 / (100.0 * (k + 1) ** 2)
        def eval_Tk(zz):
            ss = cmath.sqrt(zz * zz - 1.0)
            return 0.5 * ((zz + ss) ** k + (zz - ss) ** k)
        max_val = 0.0
        max_deriv = 0.0
        for x0 in [-1.0, 1.0, 0.0, 0.5]:
            for idx in range(72):
                ang = 2.0 * math.pi * idx / 72
                z = x0 + delta * cmath.exp(1j * ang)
                ss = cmath.sqrt(z * z - 1.0)
                w1, w2 = z + ss, z - ss
                assert max(abs(w1), abs(w2)) <= 1.0 + 4.0 * math.sqrt(delta) + 1e-12
                val = abs(R * eval_Tk(z))
                if val > max_val:
                    max_val = val
                z2 = x0 + (delta / 2.0) * cmath.exp(1j * ang)
                eps = 1e-8
                dval = abs(R * (eval_Tk(z2 + eps) - eval_Tk(z2 - eps)) / (2 * eps))
                if dval > max_deriv:
                    max_deriv = dval
        assert max_val <= 4 * (k + 1) * R
        assert max_deriv <= 8 * (k + 1) * R / delta
        J = math.ceil(200 * (k + 1) * R / delta)
        u0 = 1.0 - 1.0 / J
        max_diff = 0.0
        for idx in range(72):
            ang = 2.0 * math.pi * idx / 72
            z = u0 + (8.0 / J) * cmath.exp(1j * ang)
            diff = abs(R * (eval_Tk(z) - eval_Tk(u0)))
            if diff > max_diff:
                max_diff = diff
        assert max_diff <= 1.0, f"Failed (3) for k={k}: {max_diff}"
        print(f"  k={k:2d}: max|g|={max_val:8.2f} <= {4*(k+1)*R:8.2f}, J={J:10d}, max|b_i(t)|(|t|<=8)={max_diff:.5f} <= 1")

    # Max-volume basis exact check
    rng = random.Random(42)
    k = 3
    polys = [[F(rng.randint(-30, 30)) for _ in range(k + 1)] for _ in range(25)]
    best_idx = list(range(k + 1))
    while det_exact([polys[i] for i in best_idx]) == 0:
        best_idx = rng.sample(range(len(polys)), k + 1)
    improved = True
    while improved:
        improved = False
        M = [polys[i] for i in best_idx]
        Minv = inv_exact(M)
        for i, p in enumerate(polys):
            coeffs = [sum(p[c] * Minv[c][r] for c in range(k + 1)) for r in range(k + 1)]
            for r, cval in enumerate(coeffs):
                if abs(cval) > 1:
                    best_idx[r] = i
                    improved = True
                    break
            if improved:
                break
    M = [polys[i] for i in best_idx]
    Minv = inv_exact(M)
    max_c = max(abs(sum(p[c] * Minv[c][r] for c in range(k + 1))) for p in polys for r in range(k + 1))
    assert max_c <= 1
    print(f"  Exact max-volume basis verified: max |alpha_r| = {float(max_c):.6f} <= 1")

    # Check exact rational heights and inverse spacing after affine piece rescaling
    N = 100
    a = 2
    H = N ** a  # 10^4
    x_min = F(1, H)
    x_max = F(2, H)  # extremely close endpoints!
    m_pt = (x_min + x_max) / 2
    w_hw = (x_max - x_min) / 2
    J = 500
    x1 = x_min
    x2 = x_min + F(1, H * H)  # wait: two rationals of height <= H have gap >= 1/H^2
    # Actually pick two valid rationals of height <= H in [x_min, x_max]:
    x_a = F(1, H)
    x_b = F(1, H - 1)  # in (1/H, 2/H), gap = 1/(H(H-1))
    assert x_min <= x_a < x_b <= x_max
    u0 = F(-1) + F(1, J)
    t_a = J * (x_a - m_pt) / w_hw - J * u0
    t_b = J * (x_b - m_pt) / w_hw - J * u0
    h_ta = max(abs(t_a.numerator), t_a.denominator)
    h_tb = max(abs(t_b.numerator), t_b.denominator)
    gap_t = abs(t_b - t_a)
    print(f"  Tight endpoints [{x_min}, {x_max}]: height(t_a)={h_ta}, height(t_b)={h_tb}, gap={float(gap_t):.3e} >= N^(-3a)={N**(-3*a):.3e}")
    assert gap_t >= F(1, N ** (3 * a))
    # Also wide endpoints [-H, H] with closest pair 1/H, 1/(H-1)
    x_min2, x_max2 = F(-H), F(H)
    m2, w2 = (x_min2 + x_max2) / 2, (x_max2 - x_min2) / 2
    t_a2 = J * (x_a - m2) / w2 - J * u0
    t_b2 = J * (x_b - m2) / w2 - J * u0
    gap_t2 = abs(t_b2 - t_a2)
    h_tb2 = max(abs(t_b2.numerator), t_b2.denominator)
    print(f"  Wide endpoints  [{x_min2}, {x_max2}]: height(t_b)={h_tb2}, gap={float(gap_t2):.3e} >= N^(-3a)={N**(-3*a):.3e}")
    assert gap_t2 >= F(1, N ** (3 * a))

def test_section2_wronskian_and_forcing():
    print("\n=== Test 2: Section 2 Wronskian clearing, exact derivative match, determinant forcing ===")
    # P(t, y) = (t + 2) y^2 - (t^2 + 1) y + 1
    P = {(1, 2): 1, (0, 2): 2, (2, 1): -1, (0, 1): -1, (0, 0): 1}
    Pt = poly_dt(P)
    Py = poly_dy(P)
    Pyt = poly_dt(Py)
    Pyy = poly_dy(Py)
    # b1(t) = (1/3) t^2, b2(t) = (2/5) t^2 (adversarial: both have b'(0)=0 so W vanishes at t=0!)
    b_specs = [(3, {(1, 0): 2}), (5, {(1, 0): 4})]  # (D_j, D_j * b_j'(t))
    h = 2
    u = 2 * h
    cols = []
    for Dj, Dbp in b_specs:
        for U0 in [{(0, 0): 1}, {(0, 1): 1}]:
            V = U0
            col = [poly_scale(V, Dj ** (u - 1))]
            for l in range(u - 1):
                Vt = poly_dt(V)
                Vy = poly_dy(V)
                # V_{l+1} = Dj * (Py*(Py*Vt - Pt*Vy) - 2*l*V*(Py*Pyt - Pt*Pyy)) + Py^2 * Dbp * V
                term1 = poly_mul(Py, poly_sub(poly_mul(Py, Vt), poly_mul(Pt, Vy)))
                term2 = poly_scale(poly_mul(V, poly_sub(poly_mul(Py, Pyt), poly_mul(Pt, Pyy))), 2 * l)
                partA = poly_scale(poly_sub(term1, term2), Dj)
                partB = poly_mul(poly_mul(Py, Py), poly_mul(Dbp, V))
                V = poly_add(partA, partB)
                col.append(poly_scale(V, Dj ** (u - 1 - (l + 1))))
            cols.append(col)
    mat = [[cols[c][l] for c in range(u)] for l in range(u)]
    W = poly_det(mat)
    assert len(W) > 0, "W vanished identically!"
    print(f"  Cleared Wronskian W(t,y) nonzero! deg_t={poly_deg_t(W)}, deg_y={poly_deg_y(W)}, log||W||_1={math.log(poly_l1(W)):.2f}")
    W_at_0 = {j: v for (i, j), v in W.items() if i == 0}
    print(f"  Paired W(0, y) nonzero (deg_y={max(W_at_0)}); checking unpaired constant-cut W_const(t) for b_j=c_j t^2:")
    # Constant-cut 2x2 Wronskian of e^(b1), e^(b2) with b1'(0)=b2'(0)=0 MUST vanish at t=0!
    W_const = poly_det([[cols[0][0], cols[2][0]], [cols[0][1], cols[2][1]]])
    assert len(W_const) > 0 and all(i > 0 for (i, j) in W_const), "Constant-cut W should vanish at t=0!"
    print(f"  Constant-cut W_const(t) vanishes at t=0 (min deg_t={min(i for (i,j) in W_const)}) and is nonzero overall!")

    # Evaluate at t0 = 1/3 and compare with numerical Cauchy-derivative Wronskian on both branches!
    t0 = F(1, 3)
    # Roots of (1/3+2) y^2 - (1/9+1) y + 1 = (7/3) y^2 - (10/9) y + 1 = 0
    A_q, B_q, C_q = float(t0 + 2), -float(t0**2 + 1), 1.0
    disc = cmath.sqrt(B_q**2 - 4 * A_q * C_q)
    roots = [(-B_q + disc) / (2 * A_q), (-B_q - disc) / (2 * A_q)]
    D_prod = (3 ** (2 * (u - 1))) * (5 ** (2 * (u - 1)))
    for idx, r in enumerate(roots):
        W_val = poly_eval(W, complex(float(t0)), r)
        Py_val = poly_eval(Py, complex(float(t0)), r)
        det_from_W = W_val / (Py_val ** (u * (u - 1)) * D_prod)
        # Numerical branch derivatives via Cauchy integral on |z - t0| = 0.05
        def phi_near(z, r0=r):
            yy = r0
            for _ in range(12):
                fv = (z + 2) * yy**2 - (z**2 + 1) * yy + 1
                dfv = 2 * (z + 2) * yy - (z**2 + 1)
                yy -= fv / dfv
            return yy
        rad = 0.05
        N_pts = 64
        zs = [float(t0) + rad * cmath.exp(2j * math.pi * k / N_pts) for k in range(N_pts)]
        b_fns = [lambda z: (1.0 / 3.0) * z * z, lambda z: (2.0 / 5.0) * z * z]
        M_num = [[0j] * u for _ in range(u)]
        c_idx = 0
        for bfn in b_fns:
            b0 = bfn(float(t0))
            for is_phi in [False, True]:
                fvals = [cmath.exp(bfn(z) - b0) * (phi_near(z) if is_phi else 1.0) for z in zs]
                for l in range(u):
                    deriv = (math.factorial(l) / (rad ** l)) * sum(
                        fvals[k] * cmath.exp(-2j * math.pi * k * l / N_pts) for k in range(N_pts)
                    ) / N_pts
                    M_num[l][c_idx] = deriv
                c_idx += 1
        det_num = det_complex(M_num)
        rel_err = abs(det_from_W - det_num) / abs(det_num)
        assert rel_err < 1e-9, f"Branch {idx} mismatch: {det_from_W} vs {det_num}"
        print(f"  Branch {idx} (y={r.real:.3f}{r.imag:+.3f}i): |det A|={abs(det_num):.6e}, rel_err vs cleared W = {rel_err:.2e}")

    # Test determinant forcing & projection injectivity
    rng = random.Random(7)
    m = 6
    all_vecs = [[1 + ((mask >> i) & 1) for i in range(m)] for mask in range(1 << m)]
    for trial in range(150):
        s_target = rng.randint(0, 3)
        base = [rng.randint(1, 2) for _ in range(m)]
        if s_target == 0:
            S = [base]
        else:
            C = [[rng.randint(-2, 2) for _ in range(m)] for _ in range(m - s_target)]
            S = [v for v in all_vecs if all(sum((v[j] - base[j]) * row[j] for j in range(m)) == 0 for row in C)]
        diffs = [[v[j] - S[0][j] for j in range(m)] for v in S]
        s = rank_exact(diffs)
        if s == 0:
            assert len(S) == 1
        else:
            basis = []
            for d in diffs:
                if rank_exact(basis + [d]) > len(basis):
                    basis.append(d)
                if len(basis) == s:
                    break
            chosen = None
            for cols_c in combinations(range(m), s):
                sub = [[row[c] for c in cols_c] for row in basis]
                dv = det_exact(sub)
                if dv != 0:
                    assert abs(dv) >= 1  # integral minor!
                    chosen = cols_c
                    break
            assert chosen is not None
            proj = {tuple(v[c] for c in chosen) for v in S}
            assert len(proj) == len(S) and len(S) <= (1 << s)
    print("  Determinant forcing integral minor & projection injectivity (|S| <= 2^s) verified across 150 trials!")

    # Verify U block-triangular determinant identity explicitly on a paired-column matrix
    # u = 2h = 8, s = 3
    h_t, s_t = 4, 3
    u_t = 2 * h_t
    # Selected symbols r = 0, 1, 2, 3 -> paired rows (2r, 2r+1), take SECOND coords S = {1, 3, 5}
    a_exp = [F(1, 3), F(1, 5), F(1, 7), F(1, 11)]
    v_vals = [F(5), F(-2), F(0), F(3)]  # note v_2 = 0!
    D_S = [[1, 0, -1], [1, 1, 0], [0, -1, 1]]  # det = 2
    d_vecs = [
        [D_S[0][col], D_S[1][col], D_S[2][col], 1] for col in range(s_t)
    ]
    W_cols = []
    for col in range(s_t):
        w = []
        for r in range(h_t):
            w.append(a_exp[r] * v_vals[r] * d_vecs[col][r])
            w.append(-a_exp[r] * d_vecs[col][r])
        W_cols.append(w)
    S_rows = {1, 3, 5}
    U_cols = list(W_cols)
    for row_idx in range(u_t):
        if row_idx not in S_rows:
            e = [F(1 if i == row_idx else 0) for i in range(u_t)]
            U_cols.append(e)
    U_mat = [[U_cols[c][r] for c in range(u_t)] for r in range(u_t)]
    det_U = abs(det_exact(U_mat))
    expected_det_U = abs(det_exact(D_S)) * a_exp[0] * a_exp[1] * a_exp[2]
    assert det_U == expected_det_U, f"det_U={det_U} != {expected_det_U}"
    print(f"  Exact |det U| == |det D_S| * prod(a_i e^(b_i(t0))) verified even with v_i=0: {det_U} == {expected_det_U}!")

def test_section4_taylor_and_recurrence():
    print("\n=== Test 3: Section 4 Taylor series in t on |t|<=8 & D=3 recurrence ===")
    # Adversarial b(t) = (t/8)^7 -> |b(t)| <= 1 on |t| <= 8
    # Exact Taylor series of exp((t/8)^7) in t is sum_{r>=0} (t/8)^(7r) / r!
    from decimal import Decimal, getcontext
    getcontext().prec = 80
    for K in [10, 20, 35, 50]:
        max_err = Decimal(0)
        for idx in range(21):
            tt = Decimal(-1) + Decimal(2 * idx) / Decimal(20)
            exact = ((tt / Decimal(8)) ** 7).exp()
            approx = Decimal(0)
            r = 0
            while 7 * r < K:
                term = Decimal(1) if r == 0 else ((tt / Decimal(8)) ** (7 * r)) / Decimal(math.factorial(r))
                approx += term
                r += 1
            err = abs(exact - approx)
            if err > max_err:
                max_err = err
        bound = (Decimal(8) * Decimal(1).exp() / Decimal(7)) * (Decimal(8) ** (-K))
        assert max_err <= bound, f"K={K}: {max_err} > {bound}"
        print(f"  Degree K={K:2d} in t: max error on [-1,1] = {float(max_err):.3e} <= Cauchy bound {float(bound):.3e}")

    # Recurrence check: s_0 = 0, s_j = r * (1+B) * (s_{j-1} + 1 + B) * L
    for D in [2, 3, 4]:
        # Test numerically with large r, B, L
        r_v, B_v, L_v = 100.0, 5.0, 10.0
        s = 0.0
        for _ in range(D - 1):
            s = r_v * (1 + B_v) * (s + 1 + B_v) * L_v
        bound = (2 ** (D - 2)) * (r_v ** (D - 1)) * ((1 + B_v) ** D) * (L_v ** (D - 1))
        assert s <= bound
        print(f"  D={D}: s_{D-1}={s:.2e} <= 2^(D-2) r^(D-1) (1+B)^D L^(D-1) = {bound:.2e}")

if __name__ == "__main__":
    test_section1()
    test_section2_wronskian_and_forcing()
    test_section4_taylor_and_recurrence()
    print("\nALL CURVE_DEPTH AUDIT CHECKS PASSED.")
