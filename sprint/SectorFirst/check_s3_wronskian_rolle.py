"""Adversarial symbolic & high-precision checks for sprint/sector.md Section 3:
- Exact bivariate polynomial arithmetic & Sylvester resultant Res_y(P, W_k)
- Exact verification of Res_y(P, W_k)(t) = c_d(t)^{deg_y W_k} * prod_r W_k(t, phi_r(t))
  INCLUDING when the leading y-coefficient of W_k vanishes at t (degree drop)
- Actual degree growth deg_t R_k vs O(k^2) across smooth, singular, near-horizontal,
  and C-reducible/Q-irreducible curves
- Verification of Jacobi/Sylvester Wronskian identity for the u >> g^3 Rolle cascade
- Adversarial exponent clustering: |W_k| vs |W_m / W_{m-1}| and real root counts
"""
from decimal import Decimal, getcontext
from fractions import Fraction
import math

getcontext().prec = 80


# ---------- Exact bivariate polynomial Z[t, y] as dict {(deg_t, deg_y): int} ----------
def p_clean(p):
    return {k: v for k, v in p.items() if v != 0}


def p_add(a, b, sign=1):
    res = dict(a)
    for k, v in b.items():
        res[k] = res.get(k, 0) + sign * v
    return p_clean(res)


def p_mul(a, b):
    res = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            k = (i1 + i2, j1 + j2)
            res[k] = res.get(k, 0) + v1 * v2
    return p_clean(res)


def p_scale(a, c):
    if c == 0:
        return {}
    return {k: v * c for k, v in a.items()}


def p_pow(a, n):
    res = {(0, 0): 1}
    base = a
    while n > 0:
        if n & 1:
            res = p_mul(res, base)
        base = p_mul(base, base)
        n >>= 1
    return res


def p_dt(a):
    return p_clean({(i - 1, j): i * v for (i, j), v in a.items() if i > 0})


def p_dy(a):
    return p_clean({(i, j - 1): j * v for (i, j), v in a.items() if j > 0})


def p_deg_total(a):
    return max((i + j for i, j in a), default=-1)


def p_deg_y(a):
    return max((j for _, j in a), default=-1)


def p_deg_t(a):
    return max((i for i, _ in a), default=-1)


def p_eval(a, t, y):
    total = 0
    for (i, j), v in a.items():
        total += v * (t**i) * (y**j)
    return total


def p_coeffs_in_y(a, d):
    """Return list [c_0(t), ..., c_d(t)] where each c_k(t) is a dict {deg_t: int}."""
    cols = [{} for _ in range(d + 1)]
    for (i, j), v in a.items():
        cols[j][i] = cols[j].get(i, 0) + v
    return [{k: v for k, v in c.items() if v != 0} for c in cols]


def u_add(a, b, sign=1):
    res = dict(a)
    for k, v in b.items():
        res[k] = res.get(k, 0) + sign * v
    return {k: v for k, v in res.items() if v != 0}


def u_mul(a, b):
    res = {}
    for i1, v1 in a.items():
        for i2, v2 in b.items():
            res[i1 + i2] = res.get(i1 + i2, 0) + v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def u_eval(a, t):
    return sum(v * (t**i) for i, v in a.items())


def u_det_bareiss(M):
    """Exact determinant of matrix over Z[t] using fraction-free Bareiss or Laplace for small n."""
    n = len(M)
    if n == 0:
        return {0: 1}
    if n == 1:
        return M[0][0]
    # Use Bareiss over Z[t] via exact polynomial division? Simpler: evaluate at enough integers and interpolate!
    # Wait: max degree of det is sum of max row degrees.
    max_deg = sum(max((max(entry.keys(), default=0) for entry in row), default=0) for row in M)
    pts = list(range(max_deg + 1))
    # Evaluate integer matrix at each point and compute exact integer det via Bareiss
    vals = []
    for x in pts:
        Ax = [[u_eval(M[r][c], x) for c in range(n)] for r in range(n)]
        vals.append(int_det(Ax))
    # Lagrange interpolation over Q -> must produce integer polynomial
    poly_q = [Fraction(0)] * (max_deg + 1)
    for i, (xi, yi) in enumerate(zip(pts, vals)):
        if yi == 0:
            continue
        # basis prod_{j!=i} (t - xj)/(xi - xj)
        num = [Fraction(1)]
        den = 1
        for j, xj in enumerate(pts):
            if j == i:
                continue
            den *= xi - xj
            nxt = [Fraction(0)] * (len(num) + 1)
            for k, c in enumerate(num):
                nxt[k] -= c * xj
                nxt[k + 1] += c
            num = nxt
        scale = Fraction(yi, den)
        for k, c in enumerate(num):
            poly_q[k] += c * scale
    res = {}
    for k, c in enumerate(poly_q):
        assert c.denominator == 1, f"Non-integer coeff {c} at deg {k}"
        if c.numerator != 0:
            res[k] = c.numerator
    return res


def int_det(A):
    """Exact integer determinant via Fraction Gaussian elimination."""
    n = len(A)
    M = [[Fraction(x) for x in row] for row in A]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if M[r][i] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            det = -det
        det *= M[i][i]
        inv_p = Fraction(1) / M[i][i]
        for r in range(i + 1, n):
            if M[r][i] != 0:
                f = M[r][i] * inv_p
                for c in range(i, n):
                    M[r][c] -= f * M[i][c]
    assert det.denominator == 1
    return det.numerator


def res_y(P, Q):
    """Exact Sylvester resultant Res_y(P, Q) in Z[t]."""
    d = p_deg_y(P)
    e = p_deg_y(Q)
    assert d >= 1
    if e <= 0:
        # Q is constant in y: Res_y(P, Q) = Q^d
        q0 = p_coeffs_in_y(Q, 0)[0] if e == 0 else {}
        res = {0: 1}
        for _ in range(d):
            res = u_mul(res, q0)
        return res
    pc = p_coeffs_in_y(P, d)  # pc[0]..pc[d], leading is pc[d]
    qc = p_coeffs_in_y(Q, e)
    size = d + e
    M = [[{} for _ in range(size)] for _ in range(size)]
    for r in range(e):
        for k in range(d + 1):
            M[r][r + k] = pc[d - k]
    for r in range(d):
        for k in range(e + 1):
            M[e + r][r + k] = qc[e - k]
    return u_det_bareiss(M)


def implicit_B_polys(P, max_r):
    """Compute B_0, ..., B_{max_r} such that phi^{(r)} = B_r(t,phi) / P_y(t,phi)^{2r}."""
    Pt = p_dt(P)
    Py = p_dy(P)

    def D_op(F):
        return p_add(p_mul(Py, p_dt(F)), p_mul(Pt, p_dy(F)), sign=-1)

    DPy = D_op(Py)
    B = [{(0, 1): 1}]  # B_0 = y
    for r in range(max_r):
        # B_{r+1} = Py * D_op(B_r) - 2*r * B_r * D_op(Py)
        term1 = p_mul(Py, D_op(B[-1]))
        term2 = p_scale(p_mul(B[-1], DPy), 2 * r)
        B.append(p_add(term1, term2, sign=-1))
    return B, Py


def stripped_wronskian_num(P, modes):
    """Compute cleared stripped Wronskian numerator tilde_W_k(t, y) in Z[t, y]
    using ROW clearing P_y^{2r} q_alpha^r in row r, for modes = [(A_j, B_j, alpha_j_Fraction)].
    """
    k = len(modes)
    B, Py = implicit_B_polys(P, k - 1)
    q_alpha = 1
    for _, _, a in modes:
        q_alpha = abs(q_alpha * a.denominator) // math.gcd(q_alpha, a.denominator)

    # Build k x k matrix of bivariate polynomials
    M = []
    for r in range(k):
        row = []
        Py_pows = [p_pow(Py, 2 * s) for s in range(r + 1)]
        for A, B_coef, alpha in modes:
            qa = int(alpha * q_alpha)
            # term1: A * (qa)^r * Py^{2r}
            entry = p_scale(Py_pows[r], A * (qa**r))
            # term2: -B_coef * sum_{l=0}^r C(r,l) * qa^{r-l} * q_alpha^l * B_l * Py^{2(r-l)}
            for l in range(r + 1):
                c = -B_coef * math.comb(r, l) * (qa ** (r - l)) * (q_alpha**l)
                entry = p_add(entry, p_scale(p_mul(B[l], Py_pows[r - l]), c))
            row.append(entry)
        M.append(row)

    # Determinant by Leibniz (small k <= 5)
    from itertools import permutations

    def perm_sign(p):
        inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
        return -1 if inv % 2 else 1

    det = {}
    for p in permutations(range(k)):
        prod = {(0, 0): perm_sign(p)}
        for r in range(k):
            prod = p_mul(prod, M[r][p[r]])
            if not prod:
                break
        det = p_add(det, prod)
    return det, q_alpha


def test_resultant_degree_drop():
    """Verify Res_y(P, W)(t) = c_d(t)^{deg_y W} * prod_r W(t, phi_r(t))
    EVEN AT A POINT t0 WHERE THE LEADING y-COEFFICIENT OF W VANISHES!
    """
    # P(t,y) = (t+1) y^2 - t*y - 2  (d = 2, c_2(t) = t+1)
    P = {(1, 2): 1, (0, 2): 1, (1, 1): -1, (0, 0): -2}
    # W(t,y) = (t - 3) y^3 + 2 t y + 5  (deg_y W = 3, leading y-coeff vanishes at t=3!)
    W = {(1, 3): 1, (0, 3): -3, (1, 1): 2, (0, 0): 5}
    R = res_y(P, W)
    # Test at t = 3 (where leading coeff of W vanishes!)
    t0 = Decimal(3)
    # Roots of 4 y^2 - 3 y - 2 = 0
    disc = Decimal(9 + 32).sqrt()
    r1 = (Decimal(3) + disc) / Decimal(8)
    r2 = (Decimal(3) - disc) / Decimal(8)
    lhs = Decimal(u_eval(R, 3))
    rhs = (t0 + 1) ** 3 * p_eval(W, t0, r1) * p_eval(W, t0, r2)
    err = abs(lhs - rhs)
    assert err < Decimal("1e-70"), f"Mismatch: lhs={lhs}, rhs={rhs}, err={err}"
    print(f"[PASS] Resultant product formula exact at degree-drop point t=3: lhs={lhs}, err={err:.2e}")


def test_wronskian_degrees_and_nonvanishing():
    """Check stripped Wronskian degrees and resultant nonvanishing across degenerate curves."""
    curves = [
        ("Linear y - t", {(0, 1): 1, (1, 0): -1}),
        ("Rational (t-3)y - 1", {(1, 1): 1, (0, 1): -3, (0, 0): -1}),
        ("Algebraic y^2 - t", {(0, 2): 1, (1, 0): -1}),
        ("Cusp y^2 - (2t-3)^3", {(0, 2): 1, (3, 0): -8, (2, 0): 36, (1, 0): -54, (0, 0): 27}),
        ("C-reducible/Q-irred y^2 - 2t^2", {(0, 2): 1, (2, 0): -2}),
        ("Near-horiz 1000(y-1) - t", {(0, 1): 1000, (0, 0): -1000, (1, 0): -1}),
    ]
    modes = [
        (1, 1, Fraction(1, 2)),
        (2, 2, Fraction(1, 1)),  # note A_j = B_j triggers near-horiz cancellation on 1000(y-1)-t!
        (3, 3, Fraction(3, 2)),
        (5, -2, Fraction(2, 1)),
    ]
    print("\n--- Stripped Wronskian & Resultant Degrees (k=1..4) ---")
    for name, P in curves:
        degs = []
        for k in range(1, 5):
            Wk, _ = stripped_wronskian_num(P, modes[:k])
            Rk = res_y(P, Wk)
            assert Rk, f"Resultant vanished for {name} k={k}!"
            degs.append((k, p_deg_total(Wk), max(Rk.keys(), default=0)))
        print(f"  {name:32s}: " + ", ".join(f"k={k}: degW={dw}, degR={dr}" for k, dw, dr in degs))


def test_jacobi_sylvester_identity():
    """Numerically verify d/dt (Wr(f1..fk, w) / W_{k+1}) == W_k * Wr(f1..f_{k+1}, w) / W_{k+1}^2
    on a genuinely nonlinear algebraic branch phi(t) = sqrt(t) + arbitrary w(t).
    """
    # Use complex step / high-precision finite diff on Decimal
    modes = [(1, -2, Decimal("0.7")), (3, 1, Decimal("1.3")), (-2, 5, Decimal("2.1")), (1, 1, Decimal("3.4"))]

    def phi_derivs(t, n):
        # phi(t) = sqrt(t)
        res = [t.sqrt()]
        coef = Decimal("0.5")
        for r in range(1, n):
            res.append(coef * (t ** (Decimal("0.5") - r)))
            coef *= Decimal("0.5") - r
        return res

    def f_derivs(mode, t, n):
        A, B, alpha = mode
        pd = phi_derivs(t, n)
        ex = (alpha * t).exp()
        out = []
        for r in range(n):
            val = A * (alpha**r)
            for l in range(r + 1):
                val -= B * Decimal(math.comb(r, l)) * (alpha ** (r - l)) * pd[l]
            out.append(ex * val)
        return out

    def w_derivs(t, n):
        # arbitrary smooth test function w(t) = exp(-0.4*t) * (1 + t^2)
        # compute derivatives via Leibniz
        ex = (Decimal("-0.4") * t).exp()
        p = [Decimal(1) + t * t, Decimal(2) * t, Decimal(2)] + [Decimal(0)] * n
        out = []
        for r in range(n):
            s = Decimal(0)
            for l in range(min(r, 2) + 1):
                s += Decimal(math.comb(r, l)) * p[l] * (Decimal("-0.4") ** (r - l)) * ex
            out.append(s)
        return out

    def dec_det(M):
        n = len(M)
        if n == 0:
            return Decimal(1)
        A = [list(row) for row in M]
        det = Decimal(1)
        for i in range(n):
            piv = max(range(i, n), key=lambda r: abs(A[r][i]))
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
                det = -det
            det *= A[i][i]
            for r in range(i + 1, n):
                f = A[r][i] / A[i][i]
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
        return det

    def wr(cols):
        n = len(cols)
        return dec_det([[cols[j][r] for j in range(n)] for r in range(n)])

    t0 = Decimal("1.45")
    h = Decimal("1e-25")
    for k in range(3):
        def ratio(t):
            cols = [f_derivs(m, t, k + 2) for m in modes[: k + 1]]
            wc = w_derivs(t, k + 2)
            Gk = wr(cols[:k] + [wc])
            Wkp1 = wr(cols[: k + 1])
            return Gk / Wkp1

        lhs = (ratio(t0 + h) - ratio(t0 - h)) / (2 * h)
        cols0 = [f_derivs(m, t0, k + 2) for m in modes[: k + 1]]
        wc0 = w_derivs(t0, k + 2)
        Wk = wr(cols0[:k]) if k > 0 else Decimal(1)
        Wkp1 = wr(cols0[: k + 1])
        Gkp1 = wr(cols0[: k + 1] + [wc0])
        rhs = (Wk * Gkp1) / (Wkp1 * Wkp1)
        rel_err = abs(lhs - rhs) / abs(rhs)
        assert rel_err < Decimal("1e-20"), f"Failed k={k}: rel_err={rel_err}"
    print("[PASS] Jacobi/Sylvester Wronskian identity verified to 20+ digits for k=0,1,2 on phi(t)=sqrt(t).")


def test_clustered_exponents_scaling():
    """Compare |W_k^{strip}| vs |W_m^{strip}/W_{m-1}^{strip}| for tightly clustered exponents
    alpha_j = 1 + j * eps on phi(t) = sqrt(t), showing W_k decays like eps^{k(k-1)/2} (quadratic in k!)
    while the ratio W_m/W_{m-1} decays like eps^{m-1} (only linear in m!).
    """
    eps = Decimal("1e-4")
    t0 = Decimal("1.5")
    print("\n--- Clustered Exponents alpha_j = 1 + j*1e-4 on phi(t)=sqrt(t) ---")

    def phi_derivs(t, n):
        res = [t.sqrt()]
        coef = Decimal("0.5")
        for r in range(1, n):
            res.append(coef * (t ** (Decimal("0.5") - r)))
            coef *= Decimal("0.5") - r
        return res

    def dec_det(M):
        n = len(M)
        A = [list(row) for row in M]
        det = Decimal(1)
        for i in range(n):
            piv = max(range(i, n), key=lambda r: abs(A[r][i]))
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
                det = -det
            det *= A[i][i]
            for r in range(i + 1, n):
                f = A[r][i] / A[i][i]
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
        return det

    pd = phi_derivs(t0, 12)
    prev_W = Decimal(1)
    for k in range(1, 9):
        # Generic integer (A_j, B_j)
        modes = [(j + 1, (-1) ** j * (2 * j + 1), Decimal(1) + j * eps) for j in range(k)]
        M = []
        for r in range(k):
            row = []
            for A, B, alpha in modes:
                val = Decimal(A) * (alpha**r)
                for l in range(r + 1):
                    val -= Decimal(B) * Decimal(math.comb(r, l)) * (alpha ** (r - l)) * pd[l]
                row.append(val)
            M.append(row)
        Wk = abs(dec_det(M))
        ratio = Wk / prev_W
        print(
            f"  k={k}: log10|W_k^strip| = {Wk.log10():8.2f} (quad pred ~ {-4*k*(k-1)/2:6.1f}) | "
            f"log10|W_k/W_{{k-1}}| = {ratio.log10():7.2f} (lin pred ~ {-4*(k-1):5.1f})"
        )
        prev_W = Wk


if __name__ == "__main__":
    test_resultant_degree_drop()
    test_wronskian_degrees_and_nonvanishing()
    test_jacobi_sylvester_identity()
    test_clustered_exponents_scaling()
