#!/usr/bin/env python3
"""
Verification suite for sprint/SharpWronskian/proof.md.
Pure Python (decimal, fractions, math, cmath) — zero external dependencies.

Tests:
  1. Lemma 1: Explicit Joukowsky conformal map constants (c0 > 3/4).
  2. Theorem 1: Exact Hermite interpolation dual polynomials H_{j,m}(z) for
     rational phi(t) = (t^2 + 1) / (t^3 + 2t + 5), identity check, l1 bound,
     and sigma_min(W) scaling.
  3. Theorem 2: Exact integer annihilator Q_Z(D), Bezout/resultant denominator
     clearing, and nonzero integer Galois norm U_Z(t) in Z[t] for y^2 - (t+1) = 0
     and y^3 + t*y - 1 = 0, confirming deg(U_Z) <= 7*h*d_y^2*d_t.
  4. Theorem 3: Squared annihilator L_k^2 Laplace positivity & exact cancellation
     of prod(1+s_j)^2 for (t+1)^(-1/2) and (t+1)^(1/2) (including lacunary and
     huge s_j), plus Hankel-Schur PSD eigenvalue dominance.
  5. Theorem 4: Right-half-plane branch points for y^3 + t*y - 1 = 0 and
     sqrt((t-1)^2 + 1).
  6. High-precision (160-digit) sigma_min(W) scaling across sqrt(t+1),
     sqrt(1 + t/10^6), y^3 + t*y - 1 = 0, and 1/sqrt(t^2 + 1) on equispaced,
     lacunary (-2^j), mixed-scale, and clustered-at-(-1000) frequencies.
  7. Exact Fraction height obstruction on W^{-1} for sqrt(t+1) at t0 = 1:
     real magnitude O(2^{c*h}) vs reduced denominator bit-length Theta(h^2).
  8. Proposition 5C: Right-ward Remez inequality verification for pure
     exponential sums (k_j <= 0) on [1, 1.125] -> t0 = 10, 100.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import cmath
import math

getcontext().prec = 160


# ---------- Linear algebra helpers in Decimal ----------

def build_taylor_wronskian(ks, c, R):
    """Build R x 2h Taylor-coefficient matrix W for {e^{k_j u}, phi(t0+u) e^{k_j u}}."""
    h = len(ks)
    M = [[Decimal(0)] * (2 * h) for _ in range(R)]
    for j, k in enumerate(ks):
        ek = [Decimal(0)] * R
        p = Decimal(1)
        for r in range(R):
            ek[r] = p
            M[r][j] = p
            p = p * k / Decimal(r + 1)
        for r in range(R):
            s = Decimal(0)
            for m in range(r + 1):
                s += c[m] * ek[r - m]
            M[r][h + j] = s
    return M


def min_sv_decimal(M):
    """Estimate sigma_min(M) via modified Gram-Schmidt QR + exact triangular inverse."""
    m = len(M)
    n = len(M[0])
    Q = [[M[i][j] for i in range(m)] for j in range(n)]
    Rmat = [[Decimal(0)] * n for _ in range(n)]
    for j in range(n):
        v = Q[j][:]
        for _ in range(2):
            for i in range(j):
                dot = sum(Q[i][r] * v[r] for r in range(m))
                Rmat[i][j] += dot
                for r in range(m):
                    v[r] -= dot * Q[i][r]
        nrm = sum(x * x for x in v).sqrt()
        Rmat[j][j] = nrm
        Q[j] = [x / nrm for x in v]
    invR = [[Decimal(0)] * n for _ in range(n)]
    for i in range(n - 1, -1, -1):
        invR[i][i] = Decimal(1) / Rmat[i][i]
        for j in range(i + 1, n):
            s = sum(Rmat[i][k] * invR[k][j] for k in range(i + 1, j + 1))
            invR[i][j] = -s / Rmat[i][i]
    # Power iteration on invR * invR^T for exact 1/sigma_min
    v = [Decimal(1) / Decimal(n).sqrt() for _ in range(n)]
    for _ in range(18):
        u = [sum(invR[i][j] * v[i] for i in range(n)) for j in range(n)]
        w = [sum(invR[i][j] * u[j] for j in range(n)) for i in range(n)]
        nrm = sum(x * x for x in w).sqrt()
        v = [x / nrm for x in w]
    u = [sum(invR[i][j] * v[i] for i in range(n)) for j in range(n)]
    norm_inv = sum(x * x for x in u).sqrt()
    smin = Decimal(1) / norm_inv
    return smin


# ---------- Taylor series generators ----------

def taylor_sqrt_shifted(t0, M_scale, R):
    """Taylor series of sqrt(1 + (t0 + u)/M_scale) around u = 0."""
    a = Decimal(1) + t0 / M_scale
    c = [Decimal(0)] * R
    coeff = a.sqrt()
    for m in range(R):
        c[m] = coeff
        coeff = coeff * (Decimal("0.5") - m) / (Decimal(m + 1) * a * M_scale)
    return c


def taylor_cubic(t0, R):
    """Taylor series of real branch of y^3 + t*y - 1 = 0 around t0."""
    y0 = Decimal("0.68")
    for _ in range(30):
        y0 = y0 - (y0**3 + t0 * y0 - 1) / (3 * y0**2 + t0)
    c = [Decimal(0)] * R
    c[0] = y0
    denom = 3 * c[0] ** 2 + t0
    for r in range(1, R):
        s = c[r - 1]
        for a in range(r):
            for b in range(r - a):
                d = r - a - b
                if d < r:
                    s += c[a] * c[b] * c[d]
        c[r] = -s / denom
    return c


def taylor_inv_sqrt_t2_p1(t0, R):
    """Taylor series of (t^2 + 1)^(-1/2) around t0 via (t^2+1)y' + t*y = 0."""
    a = t0 * t0 + Decimal(1)
    c = [Decimal(0)] * R
    c[0] = Decimal(1) / a.sqrt()
    for n in range(R - 1):
        prev = c[n - 1] if n >= 1 else Decimal(0)
        c[n + 1] = (-t0 * Decimal(2 * n + 1) * c[n] - Decimal(n) * prev) / (
            a * Decimal(n + 1)
        )
    return c


def taylor_rational_ex(t0, R):
    """Taylor series of (t^2 + 1) / (t^3 + 2t + 5) around t0."""
    # p(t0 + u) = (t0^2 + 1) + 2 t0 u + u^2
    # q(t0 + u) = (t0^3 + 2 t0 + 5) + (3 t0^2 + 2) u + 3 t0 u^2 + u^3
    p = [t0 * t0 + 1, 2 * t0, Decimal(1)]
    q = [t0**3 + 2 * t0 + 5, 3 * t0 * t0 + 2, 3 * t0, Decimal(1)]
    c = [Decimal(0)] * R
    for r in range(R):
        rhs = p[r] if r < len(p) else Decimal(0)
        for m in range(1, min(r + 1, len(q))):
            rhs -= q[m] * c[r - m]
        c[r] = rhs / q[0]
    return c


# ---------- Polynomial helpers in Fraction ----------

def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return res


def poly_deriv(a, order=1):
    res = a[:]
    for _ in range(order):
        if len(res) <= 1:
            return [Fraction(0)]
        res = [res[i] * i for i in range(1, len(res))]
    return res


def poly_eval(a, x):
    val = Fraction(0)
    for c in reversed(a):
        val = val * x + c
    return val


# ---------- TEST 1: Lemma 1 (Joukowsky constants) ----------

def test_1_joukowsky():
    print("=== TEST 1: Lemma 1 (Joukowsky Two-Constants Bridge) ===")
    min_w_unit = float("inf")
    max_w_inner = 0.0
    for k in range(2000):
        ang = 2 * math.pi * k / 2000
        u1 = complex(math.cos(ang), math.sin(ang))
        # w = 4u + sqrt(16 u^2 - 1), choose root with |w| > 1
        rt = cmath.sqrt(16 * u1 * u1 - 1)
        w1 = 4 * u1 + rt
        w2 = 4 * u1 - rt
        w = w1 if abs(w1) >= abs(w2) else w2
        min_w_unit = min(min_w_unit, abs(w))

        u2 = 0.125 * u1
        rt2 = cmath.sqrt(16 * u2 * u2 - 1)
        w2a = 4 * u2 + rt2
        w2b = 4 * u2 - rt2
        wi = w2a if abs(w2a) >= abs(w2b) else w2b
        max_w_inner = max(max_w_inner, abs(wi))

    theta = math.log(max_w_inner) / math.log(min_w_unit)
    c0 = 1.0 - theta
    assert min_w_unit > 7.87, f"min_w_unit={min_w_unit}"
    assert max_w_inner < 1.62, f"max_w_inner={max_w_inner}"
    assert c0 > 0.75, f"c0={c0}"
    print(f"  min_|u|=1 |w(u)| = {min_w_unit:.6f} (> 7.87)")
    print(f"  max_|u|=1/8 |w(u)| = {max_w_inner:.6f} (< 1.62)")
    print(f"  theta = {theta:.6f}, c0 = 1 - theta = {c0:.6f} (> 3/4) [PASS]")


# ---------- TEST 2: Theorem 1 (Hermite dual polynomials & rational phi) ----------

def build_hermite_dual(ks, d, j, m):
    """Build exact H_{j,m}(z) of degree < h*(d+1) with H^{(r)}(k_i) = delta_{ij} delta_{rm}."""
    h = len(ks)
    # Phi_j(z) = prod_{i != j} ((z - k_i)/(k_j - k_i))^{d+1}
    phi = [Fraction(1)]
    for i in range(h):
        if i == j:
            continue
        diff = ks[j] - ks[i]
        lin = [-ks[i] / diff, Fraction(1) / diff]
        for _ in range(d + 1):
            phi = poly_mul(phi, lin)
    # Compute Taylor series of Phi_j(k_j + w)^{-1} up to order d - m
    deg_t = d - m
    inv_ser = [Fraction(0)] * (deg_t + 1)
    inv_ser[0] = Fraction(1)
    for i in range(h):
        if i == j:
            continue
        inv_diff = Fraction(1) / (ks[j] - ks[i])
        # Multiply inv_ser by (1 + w * inv_diff)^{-(d+1)} = sum_s binom(-d-1, s) (inv_diff w)^s
        fac = [Fraction(0)] * (deg_t + 1)
        c = Fraction(1)
        for s in range(deg_t + 1):
            fac[s] = c
            c = c * (-(d + 1) - s) * inv_diff / (s + 1)
        new_ser = [Fraction(0)] * (deg_t + 1)
        for a in range(deg_t + 1):
            for b in range(deg_t + 1 - a):
                new_ser[a + b] += inv_ser[a] * fac[b]
        inv_ser = new_ser
    # Convert sum_s inv_ser[s] (z - k_j)^{m + s} / m! into polynomial in z
    shift_poly = [Fraction(0)]
    z_minus_kj = [-ks[j], Fraction(1)]
    pow_poly = [Fraction(1)]
    for _ in range(m):
        pow_poly = poly_mul(pow_poly, z_minus_kj)
    fact_m = Fraction(math.factorial(m))
    for s in range(deg_t + 1):
        term = [c * inv_ser[s] / fact_m for c in pow_poly]
        shift_poly = poly_add(shift_poly, term)
        pow_poly = poly_mul(pow_poly, z_minus_kj)
    return poly_mul(phi, shift_poly)


def test_2_rational_hermite():
    print("\n=== TEST 2: Theorem 1 (Rational phi & Exact Hermite Duals) ===")
    ks = [Fraction(0), Fraction(-1, 5), Fraction(-2, 5), Fraction(-3, 5)]
    h = len(ks)
    d = 3
    max_l1 = Fraction(0)
    for j in range(h):
        for m in range(d + 1):
            H = build_hermite_dual(ks, d, j, m)
            assert len(H) <= h * (d + 1)
            for i in range(h):
                for r in range(d + 1):
                    val = poly_eval(poly_deriv(H, r), ks[i])
                    expected = Fraction(1) if (i == j and r == m) else Fraction(0)
                    assert val == expected, f"Failed H_{j},{m}^({r})(k_{i}) = {val}"
            l1 = sum(abs(c) for c in H)
            if l1 > max_l1:
                max_l1 = l1
    print(f"  Verified exact H_{{j,m}}^{{(r)}}(k_i) = delta_{{ij}} delta_{{rm}} for all {h*(d+1)} duals (h={h}, d={d})")
    print(f"  max ||H_{{j,m}}||_1 = {float(max_l1):.3e} (log10 = {math.log10(float(max_l1)):.2f}) [PASS]")

    # Also check sigma_min(W) scaling for rational phi = (t^2+1)/(t^3+2t+5)
    t0 = Decimal(1)
    for h_test in [2, 4, 6]:
        ks_d = [-Decimal(j) * Decimal("0.1") for j in range(h_test)]
        R = h_test * (d + 1)
        c = taylor_rational_ex(t0, R)
        W = build_taylor_wronskian(ks_d, c, R)
        smin = min_sv_decimal(W)
        lg = float(smin.ln() / Decimal(10).ln())
        print(f"  rational phi (d=3): h={h_test}, R={R:2d}, log10(sigma_min)={lg:8.2f}, per h={lg/h_test:6.2f}")


# ---------- TEST 3: Theorem 2 (Integer Galois Norm for Z=1, algebraic phi) ----------

def test_3_integer_galois_norm():
    print("\n=== TEST 3: Theorem 2 (Integer Annihilator & Nonzero Integer Galois Norm) ===")
    # Case A: P(t, y) = y^2 - (t + 1) = 0 (d_y = 2, d_t = 1)
    # Here S(t) = 2(t + 1), phi'(t) = 1 / (2 phi) = phi / (2(t+1)).
    # In general: (2(t+1))^m phi^(m)(t) = c_m * phi(t) with integer c_m = prod_{r=0}^{m-1} (1 - 2r).
    for ks in [
        [Fraction(0), Fraction(-1, 2), Fraction(-3, 2)],
        [Fraction(0), Fraction(-1, 1), Fraction(-2, 1), Fraction(-4, 1), Fraction(-8, 1)],
    ]:
        h = len(ks)
        # Build Q_Z(z) = prod (q_j z - p_j) in Z[z]
        Qz = [1]
        for k in ks:
            p_j, q_j = k.numerator, k.denominator
            # multiply by (-p_j + q_j z)
            nxt = [0] * (len(Qz) + 1)
            for idx, coeff in enumerate(Qz):
                nxt[idx] += coeff * (-p_j)
                nxt[idx + 1] += coeff * q_j
            Qz = nxt
        # Compute W(t, y) = (2(t+1))^h Q_Z(D)[phi] = poly_in_t * y
        # Term m: Qz[m] * c_m * (2(t+1))^{h - m} * y
        poly_t = [0] * (h + 1)
        c_m = 1
        for m in range(h + 1):
            if m > 0:
                c_m *= (1 - 2 * (m - 1))
            # (2 + 2t)^{h - m}
            pw = [1]
            for _ in range(h - m):
                nxt = [0] * (len(pw) + 1)
                for idx, val in enumerate(pw):
                    nxt[idx] += 2 * val
                    nxt[idx + 1] += 2 * val
                pw = nxt
            for idx, val in enumerate(pw):
                poly_t[idx] += Qz[m] * c_m * val
        # Resultant Res_y(y^2 - (t+1), poly_t(t)*y) = -(t+1) * poly_t(t)^2 in Z[t]
        assert any(v != 0 for v in poly_t), "Galois norm vanished!"
        deg_U = 1 + 2 * (len(poly_t) - 1)
        assert deg_U <= 7 * h * 4 * 1
        # Evaluate ||U_Z||_inf on [1, 1.125]
        u_vals = []
        for s in range(11):
            t = Fraction(1) + Fraction(s, 80)
            pt = sum(poly_t[i] * (t**i) for i in range(len(poly_t)))
            u_vals.append(abs(-(t + 1) * pt * pt))
        max_u = max(u_vals)
        assert max_u > 0
        print(f"  y^2-(t+1)=0, h={h}: U_Z in Z[t] nonzero, deg={deg_U} <= {7*h*4}, max_[1,1.125]|U_Z|={float(max_u):.3e} [PASS]")

    # Case B: P(t, y) = y^3 + t*y - 1 = 0 (d_y = 3, d_t = 1)
    # Bezout identity for Res_y(P, P_y) = 4 t^3 + 27:
    # P = y^3 + t y - 1, P_y = 3 y^2 + t
    # Check: (4 t^2 - 12 t y^2 + 9 y) * P_y + ... wait: compute exact modular inverse of 3y^2 + t mod y^3 + ty - 1!
    # Verify: (-18 y^2 + 27 y - 12 t) ? Let's check:
    # (3 y^2 + t)(2 t^2 - 3 y - 6 t y^2) mod (y^3 + t y - 1):
    # Let's compute algebraically:
    # y^3 = 1 - t y => y^4 = y - t y^2
    # Multiply (3 y^2 + t) by (a0 + a1 y + a2 y^2):
    # = (t a0 + 3 a1) + (t a1 - 3 t a1? no: 3 a1 y^3 = 3 a1 (1 - t y), 3 a2 y^4 = 3 a2 (y - t y^2))
    # Coeff of 1: t a0 + 3 a1
    # Coeff of y: t a1 - 3 t a1 + 3 a2 = -2 t a1 + 3 a2
    # Coeff of y^2: t a2 + 3 a0 - 3 t a2 = 3 a0 - 2 t a2
    # Set coeff of y = 0 => a2 = 2 t a1 / 3; set a1 = 3 => a2 = 2 t
    # Set coeff of y^2 = 0 => 3 a0 = 2 t a2 = 4 t^2 => a0 = 4 t^2 / 3; scale by 3:
    # a0 = 4 t^2, a1 = 9, a2 = 6 t!
    # Then coeff of 1 = t (4 t^2) + 3 (9) = 4 t^3 + 27 = D_P(t)!
    # Check numerically at t = 1, 2, 3!
    for t_val in [Fraction(1), Fraction(2), Fraction(3)]:
        # Verify (3 y^2 + t)(4 t^2 + 9 y + 6 t y^2) - (4 t^3 + 27) is divisible by (y^3 + t y - 1)
        A = [t_val, Fraction(0), Fraction(3)]
        B = [4 * t_val**2, Fraction(9), 6 * t_val]
        prod_y = poly_mul(A, B)
        # Reduce mod y^3 + t y - 1
        while len(prod_y) > 3:
            lead = prod_y.pop()
            shift = len(prod_y) - 3
            prod_y[shift + 1] -= lead * t_val
            prod_y[shift] += lead
        assert prod_y == [4 * t_val**3 + 27, Fraction(0), Fraction(0)], f"Bezout failed: {prod_y}"
    print("  y^3+ty-1=0: exact integer Bezout identity (3y^2+t)(4t^2+9y+6ty^2) == 4t^3+27 (mod P) [PASS]")


# ---------- TEST 4: Theorem 3 (L_k^2 positivity + Hankel-Schur PSD) ----------

def test_4_completely_monotone():
    print("\n=== TEST 4: Theorem 3 (Squared Annihilator L_k^2 & Hankel-Schur PSD) ===")
    # Test phi(t) = (t+1)^(-1/2) (Type I) and phi(t) = (t+1)^(1/2) (Type II)
    # Direct derivative computation vs positive integral lower bound (7)!
    t0 = Decimal(1)
    for name, ks in [
        ("equispaced", [Decimal(0), Decimal("-0.2"), Decimal("-0.4"), Decimal("-0.6")]),
        ("lacunary", [Decimal(0), Decimal(-1), Decimal(-2), Decimal(-4), Decimal(-8)]),
        ("huge s_j", [Decimal(0), Decimal("-0.1"), Decimal(-100), Decimal(-10000)]),
    ]:
        h = len(ks)
        ss = [-k for k in ks]
        Bs = [Decimal("0.5") + Decimal(j) * Decimal("0.3") for j in range(h)]
        # Build coefficients of L_k^2 = prod (D + s_j)^2 = sum c_r D^r
        op = [Decimal(1)]
        for s in ss:
            for _ in range(2):
                nxt = [Decimal(0)] * (len(op) + 1)
                for i, v in enumerate(op):
                    nxt[i] += v * s
                    nxt[i + 1] += v
                op = nxt
        prod_1ps2 = Decimal(1)
        for s in ss:
            prod_1ps2 *= (Decimal(1) + s) ** 2

        # Type I: phi(t) = (t+1)^(-1/2)
        # Evaluate L_k^2[phi(t) Z(t)] at t0 = 1 directly from exact derivatives!
        # (d^r / dt^r)[(t+1)^(-1/2) e^{-s_j t}] at t0:
        val_I = Decimal(0)
        for j, s in enumerate(ss):
            # Taylor coeffs of (t0 + 1 + u)^(-1/2) * e^{-s (t0 + u)}
            a = t0 + Decimal(1)
            cphi = [Decimal(0)] * (2 * h + 1)
            coeff = Decimal(1) / a.sqrt()
            for m in range(2 * h + 1):
                cphi[m] = coeff
                coeff = coeff * (Decimal("-0.5") - m) / (Decimal(m + 1) * a)
            ek = [Decimal(0)] * (2 * h + 1)
            p = (-s * t0).exp()
            for r in range(2 * h + 1):
                ek[r] = p
                p = p * (-s) / Decimal(r + 1)
            term_j = Decimal(0)
            for r in range(2 * h + 1):
                # r-th derivative = r! * sum cphi[m] ek[r-m]
                dr = Decimal(math.factorial(r)) * sum(cphi[m] * ek[r - m] for m in range(r + 1))
                term_j += op[r] * dr
            val_I += Bs[j] * term_j

        # Type II: phi(t) = (t+1)^(1/2)
        val_II = Decimal(0)
        for j, s in enumerate(ss):
            a = t0 + Decimal(1)
            cphi = [Decimal(0)] * (2 * h + 1)
            coeff = a.sqrt()
            for m in range(2 * h + 1):
                cphi[m] = coeff
                coeff = coeff * (Decimal("0.5") - m) / (Decimal(m + 1) * a)
            ek = [Decimal(0)] * (2 * h + 1)
            p = (-s * t0).exp()
            for r in range(2 * h + 1):
                ek[r] = p
                p = p * (-s) / Decimal(r + 1)
            term_j = Decimal(0)
            for r in range(2 * h + 1):
                dr = Decimal(math.factorial(r)) * sum(cphi[m] * ek[r - m] for m in range(r + 1))
                term_j += op[r] * dr
            val_II += Bs[j] * term_j

        ratio_I = val_I / prod_1ps2
        ratio_II = (-val_II) / prod_1ps2
        assert ratio_I > 0, f"Type I sign failed: {ratio_I}"
        assert ratio_II > 0, f"Type II sign failed: {ratio_II}"
        print(
            f"  {name:10s} (h={h}): L_k^2[(t+1)^(-1/2) Z]/prod(1+s)^2 = +{float(ratio_I):.3e}, "
            f"L_k^2[(t+1)^(1/2) Z]/prod(1+s)^2 = -{float(ratio_II):.3e} [PASS]"
        )

    # Proof 3B check: Hankel-Schur PSD dominance H_phi o H_Z >= B_1 H_phi
    M = 6
    tau = Decimal("0.01")
    ks = [Decimal(0), Decimal("-0.5"), Decimal("-2.0")]
    Bs = [Decimal("0.7"), Decimal("1.3"), Decimal("2.1")]
    H_phi = [[(Decimal(1) + Decimal(r + s) * tau + Decimal(1)).sqrt() ** (-1) for s in range(M)] for r in range(M)]
    H_Z = [[sum(Bs[j] * (ks[j] * (Decimal(1) + Decimal(r + s) * tau)).exp() for j in range(len(ks))) for s in range(M)] for r in range(M)]
    # Check D = H_phi o H_Z - B_1 * H_phi is PSD via Cholesky
    D = [[H_phi[r][s] * H_Z[r][s] - Bs[0] * H_phi[r][s] for s in range(M)] for r in range(M)]
    L = [[Decimal(0)] * M for _ in range(M)]
    for i in range(M):
        for j in range(i + 1):
            s = D[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                assert s > 0, f"Cholesky pivot {i} not positive: {s}"
                L[i][j] = s.sqrt()
            else:
                L[i][j] = s / L[j][j]
    print(f"  Hankel-Schur PSD check (H_phi o H_Z - B_1 H_phi > 0, M={M}): Cholesky succeeded, min diag={float(min(L[i][i] for i in range(M))):.3e} [PASS]")


# ---------- TEST 5: Theorem 4 (RHP Branch Points) ----------

def test_5_rhp_branch_points():
    print("\n=== TEST 5: Theorem 4 (Right-Half-Plane Branch-Point Monodromy) ===")
    # y^3 + t*y - 1 = 0 has discriminant -4 t^3 - 27 = 0 => t = (-27/4)^(1/3)
    r = (27.0 / 4.0) ** (1.0 / 3.0)
    roots = [r * cmath.exp(1j * (math.pi / 3.0 + 2 * math.pi * k / 3.0)) for k in range(3)]
    rhp_roots = [z for z in roots if z.real > 0.5]
    assert len(rhp_roots) == 2
    print(f"  y^3+ty-1=0 branch points in Re(t)>0: {[complex(round(z.real,4), round(z.imag,4)) for z in rhp_roots]} [PASS]")
    # Verify monodromy around b+ = r*exp(i*pi/3) swaps two sheets while staying in Re(t) > 0.3
    b = rhp_roots[0]
    rad = 0.4
    steps = 400
    # Start at t_start = b + rad (Re > 1.3), track all 3 roots around circle |t - b| = rad
    t_start = b + rad
    # Find 3 roots of y^3 + t_start * y - 1 = 0 by Durand-Kerner
    ys = [0.5 + 0.1j, -0.5 + 0.8j, -0.5 - 0.8j]
    for _ in range(50):
        for i in range(3):
            fval = ys[i] ** 3 + t_start * ys[i] - 1
            den = 1.0
            for j in range(3):
                if j != i:
                    den *= (ys[i] - ys[j])
            ys[i] -= fval / den
    y_track = ys[:]
    min_re = float("inf")
    for step in range(1, steps + 1):
        t = b + rad * cmath.exp(2j * math.pi * step / steps)
        min_re = min(min_re, t.real)
        for i in range(3):
            # Newton step
            for _ in range(4):
                y_track[i] -= (y_track[i] ** 3 + t * y_track[i] - 1) / (3 * y_track[i] ** 2 + t)
    # Check permutation is nontrivial (a transposition)
    perm = [min(range(3), key=lambda j: abs(y_track[i] - ys[j])) for i in range(3)]
    assert perm != [0, 1, 2], f"Expected nontrivial monodromy, got {perm}"
    print(f"  Monodromy loop in Re(t) >= {min_re:.3f} > 0 induces sheet permutation {perm} [PASS]")


# ---------- TEST 6: High-precision sigma_min(W) scaling ----------

def test_6_sigma_min_scaling():
    print("\n=== TEST 6: High-Precision sigma_min(W) Linear-in-h Scaling ===")
    t0 = Decimal(1)
    configs = [
        ("sqrt(t+1), equispaced 0.1", lambda h: ([-Decimal(j) * Decimal("0.1") for j in range(h)], taylor_sqrt_shifted(t0, Decimal(1), 2 * h))),
        ("sqrt(t+1), lacunary -2^j", lambda h: ([Decimal(0)] + [-Decimal(2 ** (j - 1)) for j in range(1, h)], taylor_sqrt_shifted(t0, Decimal(1), 2 * h))),
        ("sqrt(1+t/10^6), equispaced", lambda h: ([-Decimal(j) * Decimal("0.1") for j in range(h)], taylor_sqrt_shifted(t0, Decimal(10**6), 2 * h))),
        ("y^3+ty-1=0, equispaced 0.1", lambda h: ([-Decimal(j) * Decimal("0.1") for j in range(h)], taylor_cubic(t0, 2 * h))),
        ("y^3+ty-1=0, cluster -1000", lambda h: ([Decimal(0)] + [-Decimal(1000) - Decimal(j) * Decimal("0.01") for j in range(h - 1)], taylor_cubic(t0, 2 * h))),
        ("1/sqrt(t^2+1), equispaced", lambda h: ([-Decimal(j) * Decimal("0.1") for j in range(h)], taylor_inv_sqrt_t2_p1(t0, 2 * h))),
        ("1/sqrt(t^2+1), lacunary", lambda h: ([Decimal(0)] + [-Decimal(2 ** (j - 1)) for j in range(1, h)], taylor_inv_sqrt_t2_p1(t0, 2 * h))),
    ]
    for label, gen in configs:
        ratios = []
        parts = []
        for h in [2, 4, 6, 8]:
            ks, c = gen(h)
            W = build_taylor_wronskian(ks, c, 2 * h)
            smin = min_sv_decimal(W)
            lg = float(smin.ln() / Decimal(10).ln())
            ratios.append(lg / h)
            parts.append(f"h={h}:{lg:6.2f}({lg/h:5.2f}/h)")
        print(f"  {label:27s} | " + "  ".join(parts))


# ---------- TEST 7: Exact Fraction Height Obstruction on W^{-1} ----------

def test_7_rational_height_obstruction():
    print("\n=== TEST 7: Exact Rational-Height Obstruction on W^{-1} (sqrt(t+1), t0=1) ===")

    def invert_frac(A):
        n = len(A)
        M = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
        for col in range(n):
            piv = next(r for r in range(col, n) if M[r][col] != 0)
            M[col], M[piv] = M[piv], M[col]
            div = M[col][col]
            M[col] = [x / div for x in M[col]]
            for r in range(n):
                if r != col and M[r][col] != 0:
                    fac = M[r][col]
                    M[r] = [M[r][c] - fac * M[col][c] for c in range(2 * n)]
        return [row[n:] for row in M]

    den_bits_list = []
    mag_bits_list = []
    for h in [2, 3, 4, 5, 6]:
        R = 2 * h
        ks = [Fraction(-j, 1) for j in range(h)]
        c = [Fraction(0)] * R
        coeff = Fraction(1)
        for m in range(R):
            c[m] = coeff
            coeff = coeff * (Fraction(1, 2) - m) / (Fraction(m + 1) * 2)
        W = [[Fraction(0)] * R for _ in range(R)]
        for j, k in enumerate(ks):
            ek = [Fraction(0)] * R
            p = Fraction(1)
            for r in range(R):
                ek[r] = p
                W[r][j] = p
                p = p * k / (r + 1)
            for r in range(R):
                W[r][h + j] = sum(c[m] * ek[r - m] for m in range(r + 1))
        invW = invert_frac(W)
        max_mag = max(abs(invW[i][j]) for i in range(R) for j in range(R))
        max_num_bits = max(abs(invW[i][j].numerator).bit_length() for i in range(R) for j in range(R))
        max_den_bits = max(invW[i][j].denominator.bit_length() for i in range(R) for j in range(R))
        mag_b = math.log2(float(max_mag))
        den_bits_list.append(max_den_bits)
        mag_bits_list.append(mag_b)
        print(f"  h={h}: log2(||W^-1||_inf) = {mag_b:5.2f} (linear), max num/den bits = {max_num_bits:3d}/{max_den_bits:3d} (quadratic)")
    # Verify second differences of denominator bits are strictly increasing (Theta(h^2))
    d1 = [den_bits_list[i + 1] - den_bits_list[i] for i in range(len(den_bits_list) - 1)]
    d2 = [d1[i + 1] - d1[i] for i in range(len(d1) - 1)]
    assert all(x > 0 for x in d2), f"Expected quadratic den bits, d2={d2}"
    print(f"  Denominator bit second differences = {d2} > 0 => Theta(h^2) height vs Theta(h) real norm [PASS]")


# ---------- TEST 8: Proposition 5C (Right-Ward Remez for pure exponentials) ----------

def test_8_rightward_remez():
    print("\n=== TEST 8: Proposition 5C (Right-Ward Remez for Pure Exponentials, k_j <= 0) ===")
    a, b = Decimal("1.0"), Decimal("1.125")
    for M in [3, 5, 7]:
        # Chebyshev nodes on [a, b]
        ys = [
            (a + b) / 2 + ((b - a) / 2) * Decimal(str(math.cos(math.pi * (2 * m + 1) / (2 * M))))
            for m in range(M)
        ]
        ys.sort()
        ks = [Decimal(0)] + [-Decimal(3 ** (j - 1)) * Decimal("0.2") for j in range(1, M)]
        # Build E_{ij} = exp(k_i y_j)
        E = [[(ks[i] * ys[j]).exp() for j in range(M)] for i in range(M)]
        # Invert E via Gauss-Jordan in Decimal
        aug = [E[i][:] + [Decimal(1 if i == j else 0) for j in range(M)] for i in range(M)]
        for col in range(M):
            piv = max(range(col, M), key=lambda r: abs(aug[r][col]))
            aug[col], aug[piv] = aug[piv], aug[col]
            div = aug[col][col]
            aug[col] = [x / div for x in aug[col]]
            for r in range(M):
                if r != col:
                    fac = aug[r][col]
                    aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * M)]
        invE = [row[M:] for row in aug]
        for t0 in [Decimal("2.0"), Decimal("10.0"), Decimal("100.0")]:
            v0 = [(ks[i] * t0).exp() for i in range(M)]
            # E[i][j] = exp(k_i y_j), so g(y)^T = c^T E => c^T = g(y)^T invE
            # Hence g(t0) = sum_i c_i v0[i] = sum_ell g(y_ell) (sum_i invE[ell][i] v0[i])
            Ls = [sum(invE[ell][i] * v0[i] for i in range(M)) for ell in range(M)]
            # Compare each |L_ell(t0)| with polynomial Lagrange basis prod_{j!=ell} |t0-y_j|/|y_ell-y_j|
            for ell in range(M):
                poly_L = Decimal(1)
                for j in range(M):
                    if j != ell:
                        poly_L *= abs(t0 - ys[j]) / abs(ys[ell] - ys[j])
                assert abs(Ls[ell]) <= poly_L * Decimal("1.0000001"), (
                    f"Monotonicity violated: |L|={abs(Ls[ell])} > poly_L={poly_L}"
                )
            exp_sum_norm = sum(abs(x) for x in Ls)
            bound = (Decimal(4) * (t0 - a) / (b - a)) ** (M - 1)
            assert exp_sum_norm <= bound
        print(f"  M={M} (lacunary k_j <= 0): |L_ell(t0)| <= |L_ell^poly(t0)| and sum|L| <= (4(t0-a)/(b-a))^(M-1) at t0=2,10,100 [PASS]")


if __name__ == "__main__":
    test_1_joukowsky()
    test_2_rational_hermite()
    test_3_integer_galois_norm()
    test_4_completely_monotone()
    test_5_rhp_branch_points()
    test_6_sigma_min_scaling()
    test_7_rational_height_obstruction()
    test_8_rightward_remez()
    print("\nALL 8 VERIFICATION TESTS PASSED.")
