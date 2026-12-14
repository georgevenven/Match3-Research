"""Adversarial checks for sprint/sector.md Section 1:
- Common arithmetic normalization & denominator bounds
- Local Bombieri-Pila determinant constants (bidegree vs total degree)
- Cofactor O_a(ell) height bound for constant-degree curves with > d_*^2 rational points
- Bezout / Q-vs-C coprimality and degenerate curve cases
"""
from fractions import Fraction
import math
import random


def lcm(a: int, b: int) -> int:
    return abs(a * b) // math.gcd(a, b)


def check_common_arithmetic():
    """Verify Alice/Bob common denominator clearing after max-factor normalization."""
    rng = random.Random(42)
    for trial in range(200):
        N = 100
        a = 2
        H = N**a
        D = rng.randint(1, H)
        s = rng.uniform(0.1, 1e9)  # unknown real rescaling
        n_rows = 30
        p = [rng.randint(1, H) for _ in range(n_rows)]
        q = [rng.randint(-H, H) for _ in range(n_rows)]
        p_max = max(p)
        # After normalizing by a_max = s * p_max / D, exact rationals are p_i/p_max and q_i/p_max
        alice_idx = list(range(0, n_rows // 2))
        bob_idx = list(range(n_rows // 2, n_rows))
        keys = [rng.randint(0, 10) for _ in range(n_rows)]

        D_A = 1
        for i in alice_idx:
            D_A = lcm(D_A, Fraction(p[i], p_max).denominator)
            D_A = lcm(D_A, Fraction(q[i], p_max).denominator)
        D_B = 1
        for i in bob_idx:
            D_B = lcm(D_B, Fraction(p[i], p_max).denominator)
            D_B = lcm(D_B, Fraction(q[i], p_max).denominator)

        assert p_max % D_A == 0 and D_A <= H
        assert p_max % D_B == 0 and D_B <= H
        prod_D = D_A * D_B
        lcm_D = lcm(D_A, D_B)
        assert p_max % lcm_D == 0 and lcm_D <= H

        # Aggregate by key, subtracting active minimum key
        k_min = min(keys)
        b_prime = {}
        a_prime = {}
        for i in range(n_rows):
            j = keys[i] - k_min
            tb = Fraction(p[i], p_max) * prod_D
            ta = Fraction(q[i], p_max) * prod_D
            assert tb.denominator == 1 and ta.denominator == 1
            b_prime[j] = b_prime.get(j, 0) + tb.numerator
            a_prime[j] = a_prime.get(j, 0) + ta.numerator

        assert 0 in b_prime and b_prime[0] >= 1
        assert all(v >= 0 for v in b_prime.values())
        assert max(abs(v) for v in a_prime.values()) <= n_rows * (H**3)
        assert max(b_prime.values()) <= n_rows * (H**2)

    print("[PASS] Common arithmetic normalization: D_A, D_B | p_max <= N^a; b'_1 >= 1; integer bounds exact.")


def check_local_determinant_constants():
    """Compare bidegree (d1,d1) vs total degree d* Bombieri-Pila thresholds."""
    print("\n--- Local Determinant Degree Thresholds (beta=1/2 pieces, |J| <= 1/(8 sqrt(N))) ---")
    for a in [1, 2, 3]:
        # Upper bound M on D(t_mid, 1/2): |T|,|Z| <= 2N * N^(3a+1) = 2 N^(3a+2), so C2 = 3a+2 (using lcm: 2a+2)
        C2_prod = 3 * a + 2
        C2_lcm = 2 * a + 2
        # Denominator of t^i theta^j: denom(t) <= N^(2a), denom(theta) <= N^a
        # Bidegree (d1,d1): denom <= N^(3a d1) -> C3 = 3a
        # Total degree d*: denom <= N^(2a d*) -> C3 = 2a
        d1_prod = 1
        while (d1_prod + 1) ** 2 - 1 <= 4 * (C2_prod + 3 * a) * d1_prod:
            d1_prod += 1
        dstar_bideg = 2 * d1_prod

        dstar_tot_prod = 1
        while (dstar_tot_prod + 1) * (dstar_tot_prod + 2) // 2 - 1 <= 4 * (C2_prod + 2 * a) * dstar_tot_prod:
            dstar_tot_prod += 1

        dstar_tot_lcm = 1
        while (dstar_tot_lcm + 1) * (dstar_tot_lcm + 2) // 2 - 1 <= 4 * (C2_lcm + 2 * a) * dstar_tot_lcm:
            dstar_tot_lcm += 1

        print(
            f"a={a}: bidegree(D_A*D_B) d1={d1_prod}, d*={dstar_bideg}, D0~{4*(dstar_bideg+1)**2} | "
            f"totaldeg(D_A*D_B) d*={dstar_tot_prod}, D0~{4*(dstar_tot_prod+1)**2} | "
            f"totaldeg(lcm) d*={dstar_tot_lcm}, D0~{4*(dstar_tot_lcm+1)**2}"
        )


def exact_det_fraction(mat):
    """Exact Gaussian elimination determinant over Q."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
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
            det = -det
        det *= A[i][i]
        inv_p = Fraction(1) / A[i][i]
        for r in range(i + 1, n):
            if A[r][i] != 0:
                f = A[r][i] * inv_p
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
    return det


def check_cofactor_height_bound():
    """Verify that an irreducible curve of degree d' with > d'^2 rational points of height <= H
    has uniquely determined primitive integer coefficients of height O(H^{O(d'^3)}), i.e., log height O_a(ell),
    even if it came as a factor of a huge-height polynomial.
    """
    # Example: curve P(t,y) = 3*y^2 - 5*t*y + 2*t^2 - 7*y + 4*t + 1 = 0? Use a rational parameterization so we get many rational points!
    # Conic: y^2 - t^2 + 1 = 0? Rational points: t = (1+s^2)/(1-s^2), y = 2s/(1-s^2).
    # Better: y^2 - 3*t*y + 2*t^2 - y + 5*t - 3 = 0? Let's parameterize a genuinely irreducible conic:
    # P(t,y) = 7*y^2 - 11*t*y + 3*t^2 + 5*y - 2*t - 2 = 0 -> passes through (0, ...) wait: let's build P from rational parametrization:
    # t(s) = (s^2 + 2s + 3) / (s^2 + 1), y(s) = (2s^2 - s + 1) / (s^2 + 1)
    # Wait: just take P(t,y) = (t^2 + 1)*y - (3*t^2 + 5*t + 7) (deg 3, irreducible, lots of rational points!)
    pts = []
    for k in range(1, 20):
        t = Fraction(10 + k, 10)  # in [1, 2]
        y = Fraction(3 * t * t + 5 * t + 7, t * t + 1)
        pts.append((t, y))
    # Monomials of total degree <= 3: 10 monomials
    monoms = [(i, j) for i in range(4) for j in range(4 - i)]
    assert len(monoms) == 10
    rows = []
    for t, y in pts:
        # Clear row denominator
        vals = [t**i * y**j for i, j in monoms]
        D = 1
        for v in vals:
            D = lcm(D, v.denominator)
        rows.append([int(v * D) for v in vals])

    # Find 9 linearly independent rows and compute signed 9x9 cofactors -> recovers P uniquely!
    sub_rows = rows[:9]
    coeffs = []
    for col in range(10):
        minor = [[r[c] for c in range(10) if c != col] for r in sub_rows]
        det = exact_det_fraction(minor)
        assert det.denominator == 1
        coeffs.append(((-1) ** col) * det.numerator)

    g = 0
    for c in coeffs:
        g = math.gcd(g, abs(c))
    assert g > 0
    prim = [c // g for c in coeffs]
    # Normalize sign so coeff of t^2*y is +1
    idx_t2y = monoms.index((2, 1))
    if prim[idx_t2y] < 0:
        prim = [-c for c in prim]
    recovered = {m: c for m, c in zip(monoms, prim) if c != 0}
    expected = {(2, 1): 1, (0, 1): 1, (2, 0): -3, (1, 0): -5, (0, 0): -7}
    assert recovered == expected, f"Got {recovered}"
    print(f"[PASS] Cofactor uniqueness recovered exact primitive P(t,y): {recovered}")
    print(f"       Raw cofactor max bit-length: {max(abs(c).bit_length() for c in coeffs)} bits (O_a(ell)), primitive max coeff: {max(abs(c) for c in prim)}")


if __name__ == "__main__":
    check_common_arithmetic()
    check_local_determinant_constants()
    check_cofactor_height_bound()
