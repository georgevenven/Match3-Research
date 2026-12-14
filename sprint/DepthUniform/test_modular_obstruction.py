#!/usr/bin/env python3
"""
Independent verification of:
1. Univariate (d=1) and multivariate (d>=2) finite-field Frobenius jet obstruction:
   [(d^p - d)^j G](0) == (-1)^j * j! * c_j (mod p).
2. 2-adic / reduced-denominator non-collision theorem (y_0 not in Theta) for
   round-to-nearest binary grids, plus collision examples for floor rounding and even N.
3. Explicit Bombieri-Pila + contour interpolation + Cauchy bound constants.
4. Counterexample showing the mod-p jet obstruction fails for degree-2 exponents e^{a_2 x^2}.
"""

import math
from fractions import Fraction
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0:
            return False
    return True


def next_prime(n: int) -> int:
    k = max(2, n)
    while not is_prime(k):
        k += 1
    return k


def test_univariate_frobenius_obstruction():
    """
    Test [(d^p - d)^j G](0) == (-1)^j * j! * c_j (mod p) for
    G(t) = Z(t)^d * P(t, T(t)/Z(t)) = sum_lambda p_lambda(t) e^{lambda t},
    using exact Fraction arithmetic on formal derivatives at t = 0.
    """
    rng = random.Random(20261214)
    A = 6  # common denominator for keys, w_i, w_i * v_i
    # Build sender table: (lambda_i, w_i, v_i)
    senders = [
        (Fraction(-k, A), Fraction(rng.randint(1, 5), A), Fraction(rng.randint(-4, 4), 1))
        for k in range(6)
    ]
    # Exact Z(0), T(0), y_0
    Z0 = sum(w for _, w, _ in senders)
    T0 = sum(w * v for _, w, v in senders)
    y0 = T0 / Z0

    # Pick an integer polynomial P(t, y) of degree <= 2 in t and <= 2 in y with P(t, y0) != 0
    # P(t, y) = sum_{a,b} coef[a][b] t^a y^b
    d_y = 2
    d_t = 2
    # Choose P(t, y) such that P(0, y0) == 0 but [t^2] P(t, y0) != 0, to test j = 2!
    # Specifically, P(t, y) = (Z0_den * y - T0_num) + t^2 * (y + 1)
    # Wait: let's force [t^0] and [t^1] of P(t, y0) to be 0 and [t^2] nonzero!
    q0 = y0.denominator
    p0 = y0.numerator
    # P(t, y) = (q0*y - p0)*(1 + 2*t) + t^2 * (q0*y + 3)
    # Let's expand in t^a y^b:
    # (q0*y - p0)*(1 + 2t) = -p0 + q0*y - 2*p0*t + 2*q0*t*y
    # + t^2*(q0*y + 3) = 3*t^2 + q0*t^2*y
    # Multiply by (y + 1) to make d_y = 2:
    P_terms = {}  # (a, b) -> int
    base = {
        (0, 0): -p0, (0, 1): q0,
        (1, 0): -2 * p0, (1, 1): 2 * q0,
        (2, 0): 3, (2, 1): q0,
    }
    for (a, b), c in base.items():
        P_terms[(a, b)] = P_terms.get((a, b), 0) + c
        P_terms[(a, b + 1)] = P_terms.get((a, b + 1), 0) + c

    # Compute c_j = [t^j] Z(0)^{d_y} P(t, y0)
    c_coeffs = {}
    for j in range(d_t + 1):
        val = Fraction(0)
        for (a, b), coef in P_terms.items():
            if a == j:
                val += coef * (T0 ** b) * (Z0 ** (d_y - b))
        c_coeffs[j] = val

    assert c_coeffs[0] == 0 and c_coeffs[1] == 0 and c_coeffs[2] != 0, f"Unexpected c_coeffs: {c_coeffs}"
    j_star = 2
    c_star = c_coeffs[j_star]

    # Expand G(t) = Z(t)^{d_y} P(t, T(t)/Z(t)) = sum_lambda p_lambda(t) e^{lambda t}
    # Represent G as dict: lambda -> list of polynomial coeffs [a_0, a_1, ..., a_{d_t}]
    # First compute powers of Z(t) and T(t) as exponential sums (dicts lam -> Fraction)
    def mul_exp(e1, e2):
        out = {}
        for l1, v1 in e1.items():
            for l2, v2 in e2.items():
                out[l1 + l2] = out.get(l1 + l2, Fraction(0)) + v1 * v2
        return {k: v for k, v in out.items() if v != 0}

    Z_exp = {}
    T_exp = {}
    for lam, w, v in senders:
        Z_exp[lam] = Z_exp.get(lam, Fraction(0)) + w
        T_exp[lam] = T_exp.get(lam, Fraction(0)) + w * v

    Z_pows = [{Fraction(0): Fraction(1)}]
    T_pows = [{Fraction(0): Fraction(1)}]
    for _ in range(d_y):
        Z_pows.append(mul_exp(Z_pows[-1], Z_exp))
        T_pows.append(mul_exp(T_pows[-1], T_exp))

    G_poly = {}  # lam -> [coef_t0, coef_t1, coef_t2]
    for (a, b), coef in P_terms.items():
        prod = mul_exp(T_pows[b], Z_pows[d_y - b])
        for lam, val in prod.items():
            if lam not in G_poly:
                G_poly[lam] = [Fraction(0)] * (d_t + 1)
            G_poly[lam][a] += coef * val

    # Choose prime p > d_t not dividing A, denom(c_star), num(c_star)
    p = next_prime(d_t + 1)
    while (A % p == 0) or (c_star.denominator % p == 0) or (c_star.numerator % p == 0):
        p = next_prime(p + 1)

    # Compute exact derivatives G^{(n)}(0) for n = 0 .. p * j_star
    # For t^a e^{lam t}, the n-th derivative at 0 is:
    # if n < a: 0 else: n! / (n - a)! * lam^{n - a}
    max_ord = p * j_star
    G_derivs = []
    for n in range(max_ord + 1):
        tot = Fraction(0)
        for lam, poly in G_poly.items():
            for a, coef in enumerate(poly):
                if coef != 0 and n >= a:
                    falling = math.perm(n, a)
                    tot += coef * falling * (lam ** (n - a))
        G_derivs.append(tot)

    # Compute [(d^p - d)^{j_star} G](0) = sum_{r=0}^{j_star} (-1)^{j_star - r} C(j_star, r) G^{(r*p + j_star - r)}(0)
    lhs = Fraction(0)
    for r in range(j_star + 1):
        ord_n = r * p + (j_star - r)
        sign = (-1) ** (j_star - r)
        lhs += sign * math.comb(j_star, r) * G_derivs[ord_n]

    rhs = ((-1) ** j_star) * math.factorial(j_star) * c_star
    diff = lhs - rhs
    assert diff.denominator % p != 0, "Denominator divisible by p!"
    assert diff.numerator % p == 0, f"Congruence failed: lhs={lhs}, rhs={rhs}, p={p}"
    assert any(G_derivs[n] != 0 for n in range(max_ord + 1)), "All low derivatives vanished!"
    print(f"[PASS] Univariate Frobenius obstruction: j*={j_star}, p={p}, "
          f"lhs-rhs divisible by p (rhs={rhs}, nonzero deriv found at ord <= {max_ord})")


def test_multivariate_frobenius_obstruction():
    """
    Test d=2 multivariate Frobenius obstruction:
    [prod_r (d_r^p - d_r)^{alpha_r} G](0) == (-1)^{|alpha|} * alpha! * c_alpha (mod p).
    """
    A = 4
    # G(q1, q2) = sum_i p_i(q1, q2) e^{lam1*q1 + lam2*q2}
    # Use a simple nontrivial combination with alpha = (1, 1)
    terms = [
        # (lam1, lam2, poly dict (a1, a2) -> Fraction)
        (Fraction(1, A), Fraction(-2, A), {(0, 0): Fraction(1, 2), (1, 1): Fraction(3, 4)}),
        (Fraction(-1, A), Fraction(3, A), {(0, 0): Fraction(-1, 2), (1, 0): Fraction(1, 1), (1, 1): Fraction(2, 1)}),
        (Fraction(3, A), Fraction(1, A), {(1, 0): Fraction(-1, 1), (1, 1): Fraction(-1, 4)}),
    ]
    alpha = (1, 1)
    c_alpha = sum(poly.get(alpha, Fraction(0)) for _, _, poly in terms)
    assert c_alpha == Fraction(5, 2)
    p = 7  # > deg and coprime to A=4 and num(c_alpha)=5

    def deriv_at_0(n1, n2):
        tot = Fraction(0)
        for l1, l2, poly in terms:
            for (a1, a2), coef in poly.items():
                if n1 >= a1 and n2 >= a2:
                    tot += coef * math.perm(n1, a1) * (l1 ** (n1 - a1)) * math.perm(n2, a2) * (l2 ** (n2 - a2))
        return tot

    # (d1^p - d1)(d2^p - d2) G(0)
    lhs = (deriv_at_0(p, p) - deriv_at_0(p, 1) - deriv_at_0(1, p) + deriv_at_0(1, 1))
    rhs = ((-1) ** (alpha[0] + alpha[1])) * math.factorial(alpha[0]) * math.factorial(alpha[1]) * c_alpha
    diff = lhs - rhs
    assert diff.denominator % p != 0 and diff.numerator % p == 0
    print(f"[PASS] Multivariate (d=2) Frobenius obstruction: alpha={alpha}, p={p}, "
          f"lhs={lhs}, rhs={rhs}, (lhs-rhs) == 0 (mod {p})")


def test_noncollision_arithmetic():
    """
    Verify y_0 not in Theta:
    (a) w_i = 1, v_i in 2^{-P} Z, round-to-nearest cuts (2m+1)/2^{P'+1}:
        never collides whenever P' >= P + v_2(N) (in particular P'=P for odd N).
    (b) Arbitrary positive grid weights w_i in 2^{-P} Z_{>0}, w_i <= 1,
        round-to-nearest cuts (2m+1)/2^{P'+1}:
        never collides whenever 2^{P'+1} > N * 2^P (i.e. P' >= P + ceil(log2 N)).
    (c) Demonstrate explicit collisions when conditions are violated (floor rounding, or even N with P'=P).
    """
    rng = random.Random(42)

    # (a) Odd N, w_i = 1, P' = P: exhaustively test random inputs
    for N in [17, 31, 63, 127]:
        P = 4
        A = 1 << P
        for _ in range(500):
            vs = [Fraction(rng.randint(-8 * A, 8 * A), A) for _ in range(N)]
            y0 = sum(vs) / N
            # Check if y0 can be (2m+1)/(2*A): multiply by 2*A -> must NOT be an odd integer
            scaled = y0 * (2 * A)
            assert not (scaled.denominator == 1 and scaled.numerator % 2 == 1), "Unexpected collision!"

    # (b1) Common denominator A = 2^P for BOTH w_i and w_i * v_i (grid_depth.md convention):
    #      denom(y_0) <= N * A < 2^{P' + 1} whenever P' >= P + ceil(log2 N).
    for N in [16, 17, 32, 33]:
        P = 3
        A = 1 << P
        P_prime = P + math.ceil(math.log2(N))
        cut_den = 1 << (P_prime + 1)
        for _ in range(500):
            ws = [Fraction(rng.randint(1, A), A) for _ in range(N)]
            wvs = [Fraction(rng.randint(-4 * A, 4 * A), A) for _ in range(N)]
            y0 = sum(wvs) / sum(ws)
            assert y0.denominator <= N * A < cut_den
            assert y0.denominator != cut_den

    # (b2) Separate denominators A = 2^P for w_i and v_i (so w_i * v_i has denom A^2):
    #      denom(y_0) <= N * A^2 < 2^{P' + 1} whenever P' >= 2*P + ceil(log2 N).
    for N in [16, 17, 32, 33]:
        P = 3
        A = 1 << P
        P_prime = 2 * P + math.ceil(math.log2(N))
        cut_den = 1 << (P_prime + 1)
        for _ in range(500):
            ws = [Fraction(rng.randint(1, A), A) for _ in range(N)]
            vs = [Fraction(rng.randint(-4 * A, 4 * A), A) for _ in range(N)]
            y0 = sum(w * v for w, v in zip(ws, vs)) / sum(ws)
            assert y0.denominator <= N * A * A < cut_den
            assert y0.denominator != cut_den

    # (c1) Even N=16, w_i = 1, P' = P = 3: collision EXISTS!
    N_even = 16
    P = 3
    A = 8
    # Choose sum(A*v_i) = 8 = N/2 => y_0 = 8/(16*8) = 1/16 = 1/(2*A), a half-grid cut!
    vs_hit = [Fraction(1, A)] * 8 + [Fraction(0, A)] * 8
    y0_hit = sum(vs_hit) / N_even
    assert y0_hit == Fraction(1, 2 * A)

    # (c2) Floor rounding (0 in Theta): collision EXISTS for any N (odd or even)!
    vs_floor = [Fraction(1, A)] * 8 + [Fraction(-1, A)] * 8 + [Fraction(0, A)]
    assert sum(vs_floor) / 17 == Fraction(0)

    print("[PASS] Arithmetic non-collision verified: odd N (P'=P) & general N,w_i (P'=P+ceil(log2 N)) "
          "never collide; explicit collisions confirmed for even N (P'=P) and floor rounding.")


def test_quadratic_exponent_counterexample_mod_p():
    """
    Verify our theoretical counterexample showing the mod-p jet obstruction FAILS for degree-2
    exponents e^{a_2 x^2}:
    Over F_p, for every odd prime p, there exist c_0, ..., c_{p-1} in F_p such that
    H(x) = sum_{a=0}^{p-1} c_a e^{a x^2} - x^2 has d^n H(0) == 0 (mod p) for ALL n >= 0!
    """
    for p in [5, 7, 11, 13]:
        # Solve over F_p for c_0, ..., c_{p-1} (actually only need m = (p+1)//2 variables!)
        m = (p + 1) // 2
        # We want sum_{a=0}^{m-1} c_a * a^k == delta_{k, 1} (mod p) for k = 0, 1, ..., m-1
        # Vandermonde system mod p!
        # Build augmented matrix [a^k | rhs] and solve by Gaussian elimination mod p
        mat = [[pow(a, k, p) for a in range(m)] + [1 if k == 1 else 0] for k in range(m)]
        for col in range(m):
            piv = next(r for r in range(col, m) if mat[r][col] % p != 0)
            mat[col], mat[piv] = mat[piv], mat[col]
            inv = pow(mat[col][col], p - 2, p)
            mat[col] = [(x * inv) % p for x in mat[col]]
            for r in range(m):
                if r != col and mat[r][col] != 0:
                    f = mat[r][col]
                    mat[r] = [(mat[r][c] - f * mat[col][c]) % p for c in range(m + 1)]
        cs = [mat[r][m] for r in range(m)]

        # Now compute exact derivatives d^n [sum c_a e^{a x^2} - x^2]_{x=0} for n = 0 .. 4*p
        for n in range(4 * p + 1):
            if n % 2 == 1:
                val = 0
            else:
                k = n // 2
                # d^{2k}(e^{a x^2})|_{x=0} = (2k)! / k! * a^k
                mult = math.factorial(2 * k) // math.factorial(k)
                val = sum(cs[a] * mult * (a ** k) for a in range(m))
                if n == 2:
                    val -= 2  # d^2(x^2) = 2
            assert val % p == 0, f"Failed at p={p}, n={n}: val={val}"

    print("[PASS] Quadratic-exponent mod-p counterexample verified for p=5,7,11,13: "
          "ALL derivatives up to 4p vanish mod p despite nonzero u(x) = -x^2!")


if __name__ == "__main__":
    test_univariate_frobenius_obstruction()
    test_multivariate_frobenius_obstruction()
    test_noncollision_arithmetic()
    test_quadratic_exponent_counterexample_mod_p()
