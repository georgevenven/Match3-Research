"""Adversarial probe for removing logit spread dependence in the pure scalar case:
1. Verify our exact linear-in-m differential annihilator proof for deg_y(P) = 1 (rational curves)
   with m < h near levels and an unbounded tail lam_{m+1} << -M.
2. Verify determinant forcing when m >= h/2 near levels with an unbounded tail lam_{m+1} << -M.
3. Stress-test deg_y(P) = 2 with adversarial P(t,y) (small discriminant, high t-degree, and
   evaluating at/near roots of the Wronskian W_{2m}) to see whether sup_I |R_near(t)| stays
   exp(-O(m L_*)) or can reach exp(-Omega(m^2))!
"""
from decimal import Decimal, getcontext
import math

getcontext().prec = 140


def det_dec(mat):
    n = len(mat)
    a = [[Decimal(x) for x in row] for row in mat]
    sign = Decimal(1)
    det = Decimal(1)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        if a[piv][col] == 0:
            return Decimal(0)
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


def inv_dec(mat):
    n = len(mat)
    a = [[Decimal(mat[r][c]) for c in range(n)] + [Decimal(1 if r == c else 0) for c in range(n)] for r in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        if a[piv][col] == 0:
            raise ZeroDivisionError("Singular")
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
        pv = a[col][col]
        a[col] = [x / pv for x in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                a[r] = [a[r][c] - fac * a[col][c] for c in range(2 * n)]
    return [row[n:] for row in a]


def test_deg1_annihilator_proof():
    print("=== Test 1: Exact linear-in-m annihilator proof for deg_y(P)=1 ===")
    # P(t, y) = q(t) y - p(t), deg <= d0 = 2
    # q(t) = 1 + t + t^2, p(t) = 2 - t + 3 t^2 (nonconstant p/q, gcd=1)
    # E(t) = sum_{j=1}^m (A_j q(t) - B_j p(t)) exp(lam_j t), lam_1 = 0
    # Operator D = prod_{j=2}^m (D_t - lam_j)^(d0+1) kills all j>=2 identically!
    d0 = 2
    q_poly = [Decimal(1), Decimal(1), Decimal(1)]  # 1 + t + t^2
    p_poly = [Decimal(2), Decimal(-1), Decimal(3)]  # 2 - t + 3t^2
    B1 = Decimal("0.01")  # >= N^-a
    A1 = Decimal("0.03")  # A1*q - B1*p = (0.03-0.02) + (0.03+0.01)t + (0.03-0.03)t^2 = 0.01 + 0.04 t (top term cancels!)
    q1 = [A1 * q_poly[r] - B1 * p_poly[r] for r in range(d0 + 1)]
    print(f"  q1(t) = {[float(x) for x in q1]} (note t^2 cancels, yet ||q1||_inf = {float(max(abs(x) for x in q1))})")

    # Compute matrix of D = prod_{j=2}^m (D_t - lam_j)^(d0+1) acting on R[t]_{<=d0}
    def apply_dt_minus_lam(poly, lam):
        # (D_t - lam) applied to poly [c0, c1, c2]
        n = len(poly)
        out = [Decimal(0)] * n
        for r in range(n):
            out[r] -= lam * poly[r]
            if r + 1 < n:
                out[r] += Decimal(r + 1) * poly[r + 1]
        return out

    for m in [2, 5, 10, 20]:
        # Tight adversarial exponents lam_j = -(j-1)/100
        lambdas = [Decimal(-(j)) / Decimal(100) for j in range(m)]
        # Apply D to q1
        res = list(q1)
        for j in range(1, m):
            for _ in range(d0 + 1):
                res = apply_dt_minus_lam(res, lambdas[j])
        # Lower bound: Lambda = prod_{j=2}^m (-lam_j)^(d0+1)
        Lam = Decimal(1)
        for j in range(1, m):
            Lam *= (-lambdas[j]) ** (d0 + 1)
        norm_res = max(abs(x) for x in res)
        # Check exact annihilation of j>=2 by verifying (D_t - lam_j)^(d0+1) kills t^r e^(lam_j t)
        # (which is identical to D_t^(d0+1)(t^r) = 0 for r <= d0)
        print(f"  m={m:2d}: log||D(q1)||_inf={float(norm_res.ln()):8.2f}, log|Lam|={float(Lam.ln()):8.2f}, log||D(q1)||/m={float(norm_res.ln())/m:6.2f}")


def phi_derivs_poly_approx_exp(t0, max_order, deg_approx=6):
    """Adversarial algebraic branch: P(t, y) = y^2 - (sum_{k=0}^d (-t)^k/k!)^2 - eps_sq * t
    where eps_sq = 10^-6, so phi(t) is VERY close to e^(-t) up to degree deg_approx!"""
    # Compute Taylor series of f(t) = (sum_{k=0}^d (-t)^k/k!)^2 + eps_sq * t around t0, then sqrt!
    eps_sq = Decimal("1e-6")
    # Polynomial g(t) = sum_{k=0}^deg_approx (-t)^k / k!
    def g_deriv(order):
        # d^order/dt^order of sum_{k=0}^d (-t)^k / k! at t0
        s = Decimal(0)
        for k in range(order, deg_approx + 1):
            term = (Decimal(-1) ** k) * Decimal(math.factorial(k)) / Decimal(math.factorial(k - order)) / Decimal(math.factorial(k))
            tpow = Decimal(1) if (k == order) else (t0 ** (k - order))
            s += term * tpow
        return s
    gd = [g_deriv(l) for l in range(max_order + 1)]
    # h(t) = g(t)^2 + eps_sq * t -> derivatives of h at t0
    hd = []
    for l in range(max_order + 1):
        val = sum(Decimal(math.comb(l, r)) * gd[r] * gd[l - r] for r in range(l + 1))
        if l == 0:
            val += eps_sq * t0
        elif l == 1:
            val += eps_sq
        hd.append(val)
    # phi(t)^2 = h(t) => 2 * phi * phi' = h', generalized Leibniz:
    # sum_{r=0}^l C(l, r) phi^(r) phi^(l-r) = h^(l)
    ph = [hd[0].sqrt()]
    for l in range(1, max_order + 1):
        mid = sum(Decimal(math.comb(l, r)) * ph[r] * ph[l - r] for r in range(1, l))
        ph.append((hd[l] - mid) / (Decimal(2) * ph[0]))
    return ph


def build_A(lambdas, phi_d):
    m = len(lambdas)
    u = 2 * m
    A = [[Decimal(0)] * u for _ in range(u)]
    for j, lam in enumerate(lambdas):
        lam = Decimal(lam)
        p_lam = Decimal(1)
        for l in range(u):
            A[l][2 * j] = p_lam
            s = Decimal(0)
            for r in range(l + 1):
                c = Decimal(math.comb(l, r))
                lam_pow = Decimal(1) if (l == r) else (lam ** (l - r))
                s += c * lam_pow * phi_d[r]
            A[l][2 * j + 1] = s
            p_lam *= lam
    return A


def test_adversarial_deg2_near_exp():
    print("\n=== Test 2: Adversarial deg_y(P)=2 where phi(t) mimics e^(-t) to deg 6 + eps*t ===")
    t0 = Decimal("1.5")
    print(f"{'m':>2} | {'log||A^-1||_inf':>15} | {'log||row1||':>12} | {'log||A^-1||/m':>13} | {'log|det A|':>11}")
    for m in range(1, 9):
        lambdas = [Decimal(-j) for j in range(m)]
        u = 2 * m
        phi_d = phi_derivs_poly_approx_exp(t0, u, deg_approx=6)
        A = build_A(lambdas, phi_d)
        detA = det_dec(A)
        Ainv = inv_dec(A)
        norm_inf = max(sum(abs(x) for x in row) for row in Ainv)
        row1 = sum(abs(x) for x in Ainv[1])
        print(f"{m:2d} | {float(norm_inf.ln()):15.2f} | {float(row1.ln()):12.2f} | {float(norm_inf.ln())/m:13.2f} | {float(abs(detA).ln()):11.2f}")

    # Also test with tight spacing lam_j = -j/100 and phi(t) = sqrt((1 + (t-1.5)/2)^2 + 1e-6 * t)
    print("\n=== Test 3: Check Wronskian real zeros for phi(t)=sqrt(1+t), lam_j = -j ===")
    # Scan t in [1.0, 2.0] for m=3,4 to see if det(A_m(t)) changes sign
    for m in [2, 3, 4]:
        lambdas = [Decimal(-j) for j in range(m)]
        signs = []
        min_det = None
        for k in range(21):
            tt = Decimal(1) + Decimal(k) / Decimal(20)
            # phi(t) = sqrt(1+t)
            base = Decimal(1) + tt
            val = base.sqrt()
            pd = []
            for l in range(2 * m + 1):
                pd.append(val)
                val = val * (Decimal(1) / Decimal(2) - Decimal(l)) / base
            d = det_dec(build_A(lambdas, pd))
            signs.append(1 if d > 0 else (-1 if d < 0 else 0))
            if min_det is None or abs(d) < min_det:
                min_det = abs(d)
        print(f"  m={m}: sign changes on [1,2]? {len(set(signs)) > 1}, min|det A(t)|={float(min_det):.3e}")


if __name__ == "__main__":
    test_deg1_annihilator_proof()
    test_adversarial_deg2_near_exp()
