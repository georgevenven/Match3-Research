#!/usr/bin/env python3
"""
Check the MINIMUM REAL l2 norm (using exact normal equations / Cholesky in float)
of a solution to:
  sum_{u,a} y_{u,a} t^u exp(sum_{j=1}^D a_j t^j) = O(t^{R+1}),
  sum_a y_{u,a} = delta_{u, v}  (u = 0..d_P)
for varying grid sizes of a!
Wait: we want to know whether the huge l1 norm at R=15 for D=2 (or R=19 for D=3)
was just due to having too few/small exponents a, OR whether even the REAL l2 norm
blows up with R!
Let's compute min ||y||_2 = sqrt(rhs^T (M M^T)^{-1} rhs) using exact Fractions for
small systems (Neqs <= 25)! Exact Fractions has ZERO floating-point precision loss!
"""
import itertools, math
from fractions import Fraction

def exp_poly_coeffs(a_tuple, R):
    D = len(a_tuple)
    c = [Fraction(0)] * (R + 1)
    c[0] = Fraction(1)
    for n in range(1, R + 1):
        s = Fraction(0)
        for j in range(1, min(D, n) + 1):
            if a_tuple[j - 1] != 0:
                s += j * a_tuple[j - 1] * c[n - j]
        c[n] = s / n
    return c

def min_real_l2_exact(M_rows, rhs):
    """
    Given m x n matrix M (as list of m rows of Fractions) and rhs (len m),
    compute exact min ||y||_2^2 subject to M y = rhs, which equals rhs^T (M M^T)^{-1} rhs.
    Wait: M M^T is m x m (tiny! m <= 25!).
    """
    m = len(M_rows)
    n = len(M_rows[0])
    # Compute G = M M^T (m x m)
    G = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        ri = M_rows[i]
        for j in range(i, m):
            rj = M_rows[j]
            s = sum(ri[k] * rj[k] for k in range(n))
            G[i][j] = s
            G[j][i] = s
    # Solve G x = rhs via Gaussian elimination over Fraction
    aug = [G[i] + [rhs[i]] for i in range(m)]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for r in range(m):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col] / pv
                for c in range(col, m + 1):
                    aug[r][c] -= fac * aug[col][c]
    x = [aug[i][m] / aug[i][i] for i in range(m)]
    norm_sq = sum(rhs[i] * x[i] for i in range(m))
    return math.sqrt(float(norm_sq))

def test_real_l2(D, v_target, R, a_list, d_P):
    # Note: row r=0 is identical to row uu=0, so only include uu = 1..d_P!
    Neqs = R + 1 + d_P
    M_rows = [[] for _ in range(Neqs)]
    for a in a_list:
        c = exp_poly_coeffs(a, R)
        for u in range(d_P + 1):
            for r in range(R + 1):
                M_rows[r].append(c[r - u] if r >= u else Fraction(0))
            for uu in range(1, d_P + 1):
                M_rows[R + uu].append(Fraction(1) if uu == u else Fraction(0))
    rhs = [Fraction(0)] * Neqs
    rhs[R + v_target] = Fraction(1)
    return min_real_l2_exact(M_rows, rhs)

print("=== Test A: REAL min ||y||_2 for D=2, v=2, R=7, 11, 15, 17 ===")
for rng_name, a_list in [
    ("a in {0..2}^2 (9)", list(itertools.product(range(3), repeat=2))),
    ("a in {-2..2}x{0..4} (25)", list(itertools.product(range(-2, 3), range(5)))),
    ("a in {-4..4}x{0..4} (45)", list(itertools.product(range(-4, 5), range(5)))),
]:
    print(f"  Grid: {rng_name}")
    for R in [7, 11, 15, 17]:
        val = test_real_l2(2, 2, R, a_list, 2)
        if val is None:
            print(f"    R={R:2d}: rank-deficient")
        else:
            print(f"    R={R:2d}: min_real_l2 = {val:.3e} (log2 = {math.log2(val):.2f})")

print("\n=== Test B: REAL min ||y||_2 for D=3, v=3, R=8..19 with a in {0,1}^3 vs {0,1,2}^3 ===")
for rng_name, a_list in [
    ("a in {0,1}^3 (8)", list(itertools.product(range(2), repeat=3))),
    ("a in {0,1,2}^3 (27)", list(itertools.product(range(3), repeat=3))),
]:
    print(f"  Grid: {rng_name}")
    for R in [8, 12, 16, 19]:
        val = test_real_l2(3, 3, R, a_list, 3)
        if val is None:
            print(f"    R={R:2d}: rank-deficient")
        else:
            print(f"    R={R:2d}: min_real_l2 = {val:.3e} (log2 = {math.log2(val):.2f})")
