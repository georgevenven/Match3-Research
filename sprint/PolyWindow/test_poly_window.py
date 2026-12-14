#!/usr/bin/env python3
"""
Independent verification and adversarial test suite for the PolyWindow theorem
(extension of sprint/window.md to varying rational cuts p(t)/q(t) and general
exponential-polynomial sums sum_i C_i(t) exp(-Q j_i t)).

Uses only Python standard library (fractions, math, cmath, random) so every
algebraic and p-adic identity is checked with exact arithmetic, and every
analytic estimate is checked numerically and adversarially.
"""

import cmath
import decimal
import math
import random
from fractions import Fraction

decimal.getcontext().prec = 100


# ============================================================================
# Exact polynomial utilities over Q (represented as lists [a_0, a_1, ..., a_d])
# ============================================================================

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return poly_trim(res)


def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            res[i + j] += ai * bj
    return poly_trim(res)


def poly_pow(a, k):
    res = [Fraction(1)]
    base = list(a)
    while k > 0:
        if k & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        k >>= 1
    return poly_trim(res)


def poly_deriv(p, k=1):
    res = list(p)
    for _ in range(k):
        if len(res) <= 1:
            return [Fraction(0)]
        res = [res[i] * i for i in range(1, len(res))]
    return poly_trim(res)


def poly_eval(p, x):
    val = Fraction(0) if isinstance(x, (int, Fraction)) else 0.0
    for c in reversed(p):
        val = val * x + c
    return val


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = int(math.isqrt(n))
    for d in range(3, r + 1, 2):
        if n % d == 0:
            return False
    return True


def primes_in_range(lo, hi):
    return [p for p in range(max(2, lo), hi + 1) if is_prime(p)]


def v_p(n, p):
    """Exact p-adic valuation of nonzero integer n."""
    assert n != 0
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


# ============================================================================
# Exact linear algebra over Q (for kernel dimension and determining sets)
# ============================================================================

def rref_and_kernel_Q(matrix):
    """
    Given m x n matrix of ints/Fractions, returns:
      (pivot_cols, free_cols, kernel_basis)
    where free_cols is a determining set of coordinates for ker(matrix).
    """
    m = len(matrix)
    n = len(matrix[0]) if m > 0 else 0
    M = [[Fraction(x) for x in row] for row in matrix]
    pivot_cols = []
    row = 0
    for col in range(n):
        if row >= m:
            break
        piv = None
        for r in range(row, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        scale = M[row][col]
        M[row] = [x / scale for x in M[row]]
        for r in range(m):
            if r != row and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [M[r][c] - factor * M[row][c] for c in range(n)]
        pivot_cols.append(col)
        row += 1

    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(n) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for r, pc in enumerate(pivot_cols):
            vec[pc] = -M[r][fc]
        basis.append(vec)
    return pivot_cols, free_cols, basis


# ============================================================================
# TEST 1: Exact p-adic residue filter P_{p,r}(X) = (1 - (X-r)^(p-1))^(s+d)
# ============================================================================

def test_1_residue_filter_congruences():
    print("[Test 1] Exact p-adic residue filter P_{p,r}(X) = (1 - (X-r)^(p-1))^(s+d)")
    checked = 0
    for d in [0, 1, 2, 3, 4]:
        for s in [1, 2, 3]:
            for p in primes_in_range(s + d + 1, s + d + 14):
                # Build P_{p,r}(X) for several residues r
                for r in [0, 1, p // 2, p - 1]:
                    # g(X) = 1 - (X - r)^(p-1)
                    xm_r = [Fraction(-r), Fraction(1)]
                    g = poly_sub([Fraction(1)], poly_pow(xm_r, p - 1))
                    P = poly_pow(g, s + d)
                    assert len(P) - 1 == (p - 1) * (s + d)
                    mod = p ** s
                    # Precompute derivatives P^(m) for 0 <= m <= d
                    P_derivs = [poly_deriv(P, m) for m in range(d + 1)]
                    # Test residues across multiple periods mod p
                    for j in range(0, 2 * p + 3):
                        for m in range(d + 1):
                            val = poly_eval(P_derivs[m], Fraction(j))
                            assert val.denominator == 1
                            iv = val.numerator
                            if m == 0 and (j - r) % p == 0:
                                assert iv % mod == 1, f"Failed m=0, j==r: p={p},s={s},d={d},j={j},r={r}"
                            else:
                                assert iv % mod == 0, f"Failed zero mod p^s: p={p},s={s},d={d},m={m},j={j},r={r}"
                            checked += 1

    # Verify necessity of p >= s + d + 1: find an explicit counterexample when p <= s + d
    found_counterexample = False
    for d, s, p in [(2, 3, 5), (3, 2, 5), (2, 2, 3)]:
        # Here p - 1 - d < s
        r = 0
        g = poly_sub([Fraction(1)], poly_pow([Fraction(0), Fraction(1)], p - 1))
        P = poly_pow(g, s + d)
        Pm = poly_deriv(P, d)
        val = poly_eval(Pm, Fraction(p)).numerator
        if val % (p ** s) != 0:
            found_counterexample = True
    assert found_counterexample, "Expected failure when p <= s + d"

    # Verify exact operator identity:
    # (-Q^{-1} d/dt)^l [D(t) e^{-Q j t}]|_{t=0} = sum_{m=0}^d (-Q^{-1})^m d_m (X^l)^{(m)}(j)
    # and therefore P(-Q^{-1} d/dt) [D(t) e^{-Q j t}]|_{t=0} = sum_{m=0}^d (-Q^{-1})^m d_m P^{(m)}(j)
    rng = random.Random(42)
    for Q in [Fraction(1, 8), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(8)]:
        d = 4
        D = [Fraction(rng.randint(-9, 9)) for _ in range(d + 1)]
        j = 13
        P = [Fraction(rng.randint(-5, 5)) for _ in range(9)]
        # Compute LHS by directly applying (-Q^{-1} d/dt)^l to D(t) e^{-Q j t}
        # Note: (-Q^{-1} d/dt)(A(t) e^{-Q j t}) = (j A(t) - Q^{-1} A'(t)) e^{-Q j t}
        lhs = Fraction(0)
        cur = list(D)  # represents cur(t) e^{-Q j t}
        for l, coeff_l in enumerate(P):
            lhs += coeff_l * poly_eval(cur, Fraction(0))
            # apply (j - Q^{-1} d/dt)
            term1 = [j * c for c in cur]
            dcur = poly_deriv(cur, 1)
            term2 = [-c / Q for c in dcur]
            cur = poly_add(term1, term2)
        # Compute RHS
        rhs = Fraction(0)
        for m in range(d + 1):
            Pm = poly_deriv(P, m)
            rhs += ((-1 / Q) ** m) * D[m] * poly_eval(Pm, Fraction(j))
        assert lhs == rhs, f"Operator identity mismatch: {lhs} != {rhs}"

        # Check Q_+^d integrality when D has integer coeffs and P in Z[X]
        Q_plus = max(Fraction(1), Q)
        scaled = (Q_plus ** d) * rhs
        assert scaled.denominator == 1, f"Not integer after multiplying by Q_+^d: {scaled}"

    print(f"  PASSED ({checked} exact congruence checks + operator identity + Q_+^d integrality + p<=s+d boundary)")


# ============================================================================
# TEST 2: Full Iterative Residue Kernel Recovery ("divide by t and iterate")
# ============================================================================

def jets_of_exp_poly(js, Ds, Q, h):
    """
    Compute exact jets (-Q^{-1} d/dt)^l [sum_i D_i(t) e^{-Q j_i t}]|_{t=0}
    for 0 <= l < h.
    """
    out = []
    # Precompute polynomials cur_i(t) representing (-Q^{-1} d/dt)^l (D_i e^{-Q j_i t}) * e^{Q j_i t}
    curs = [list(D) for D in Ds]
    for l in range(h):
        val = sum(poly_eval(cur, Fraction(0)) for cur in curs)
        out.append(val)
        next_curs = []
        for j, cur in zip(js, curs):
            t1 = [j * c for c in cur]
            t2 = [-c / Q for c in poly_deriv(cur, 1)]
            next_curs.append(poly_add(t1, t2))
        curs = next_curs
    return out


def build_residue_matrix(js, prime_list):
    rows = []
    for p in prime_list:
        for r in range(p):
            rows.append([1 if (j % p == r) else 0 for j in js])
    return rows


def test_2_iterative_residue_kernel():
    print("[Test 2] Iterative residue kernel recovery (divide by t and iterate) & Gram bound")
    # First: verify Gram matrix Frobenius bound on dim ker A across diverse frequency sets
    rng = random.Random(123)
    for trial in range(10):
        U = 5000
        sb = rng.randint(15, 35)
        js = sorted(rng.sample(range(U), sb))
        P_min = 5
        P_max = 29
        plist = primes_in_range(P_min, P_max)
        tp = len(plist)
        A = build_residue_matrix(js, plist)
        _, free_cols, _ = rref_and_kernel_Q(A)
        dim_ker = len(free_cols)
        # Compute exact Frobenius norm squared of A^T A - tp I
        frob_sq = 0
        for i in range(sb):
            for k in range(sb):
                if i == k:
                    continue
                diff = abs(js[i] - js[k])
                cnt = sum(1 for p in plist if diff % p == 0)
                frob_sq += cnt * cnt
        assert dim_ker * (tp ** 2) <= frob_sq, "Gram Frobenius bound violated!"
        # Also verify our upper bound with (ln U / ln P_min)^2
        max_div = math.log(U) / math.log(P_min)
        assert frob_sq <= sb * (sb - 1) * (max_div ** 2) + 1e-9

    # Second: construct NONZERO integer polynomial-exponential sums whose first h jets
    # vanish, verify that EVERY degree slice (d_{i,0}), (d_{i,1}), ..., (d_{i,d})
    # satisfies the exact residue equations A * v_k = 0 when p^s > sum |d_{i,k}|,
    # AND verify exact iterative recovery from determining coordinates!
    #
    # How to construct a nontrivial nonzero sum with h vanishing jets?
    # Take a small frequency set whose residues mod p cancel!
    # Wait: if we pick j_i so that A has a nontrivial kernel vector v != 0,
    # can we have h vanishing jets? Let's test directly by computing the nullspace
    # of the jet matrix J (h x sb*(d+1))!
    d = 2
    Q = Fraction(4)  # Q > 1 tests Q_+^d clearing!
    # Choose s=2, d=2 => P_min = s + d + 1 = 5. Use primes {5, 7}.
    # Need (p - 1)*(s + d) < h for p = 7 => 6 * 4 = 24 < h, so take h = 25!
    # To have a nontrivial nullspace of the jet matrix (25 equations), need sb*(d+1) > 25,
    # e.g., sb = 10 => 30 unknowns, 25 equations => dim >= 5!
    # Wait: for the residue congruence mod p^s to imply EXACT ZERO, we need sum |d_{i,k}| < p^s.
    # For small prime p=5, s=2 => p^s = 25, so let's ALSO construct a sparse example with
    # tiny coefficients AND verify the exact modular congruence mod p^s ALWAYS holds
    # for arbitrary-size nullspace vectors!
    s = 2
    plist = [5, 7]
    h = 25  # (7-1)*(2+2) = 24 < 25
    sb = 10
    js = [0, 1, 5, 6, 7, 12, 35, 36, 40, 42]  # deliberately clustered mod 5 and 7

    # Build exact jet matrix of size h x (sb * (d+1))
    jet_mat = []
    for l in range(h):
        row = []
        for j in js:
            for m in range(d + 1):
                if m > l:
                    entry = Fraction(0)
                else:
                    # (-Q^{-1})^m * (l!/(l-m)!) * j^{l-m}
                    fall = 1
                    for k in range(m):
                        fall *= (l - k)
                    entry = ((-1 / Q) ** m) * fall * (j ** (l - m))
                row.append(entry)
        jet_mat.append(row)

    _, _, ker_basis = rref_and_kernel_Q(jet_mat)
    assert len(ker_basis) >= 5, f"Expected nontrivial jet kernel, got {len(ker_basis)}"

    # Clear denominators on each kernel basis vector to get exact integer polynomial coefficients!
    for bidx, vec in enumerate(ker_basis):
        lcm_den = 1
        for x in vec:
            lcm_den = math.lcm(lcm_den, x.denominator)
        ivec = [int(x * lcm_den) for x in vec]
        Ds = [[Fraction(ivec[i * (d + 1) + m]) for m in range(d + 1)] for i in range(sb)]

        # Verify all h jets vanish identically!
        jets = jets_of_exp_poly(js, Ds, Q, h)
        assert all(v == 0 for v in jets), "Jet vector did not vanish!"

        # Verify STEP 0 congruence: for every p in plist and 0 <= r < p,
        # sum_{j_i == r mod p} d_{i,0} == 0 (mod p^s)!
        for p in plist:
            mod = p ** s
            for r in range(p):
                res_sum = sum(Ds[i][0].numerator for i in range(sb) if js[i] % p == r)
                assert res_sum % mod == 0, f"Step 0 mod p^s failed: p={p}, r={r}, sum={res_sum}"

    # Now test FULL iterative recovery (k = 0, 1, ..., d) with a genuine small-coefficient
    # example where sum |d_{i,k}| < p^s so mod p^s forces EXACT ZERO -> divide by t -> iterate!
    # Construct: take A on js with primes [5, 7], find determining set I.
    # Suppose D_i(t) = 0 for all i in I, and h=25 jets vanish, and |d_{i,k}| <= 1.
    # Even better: test an explicit NONZERO polynomial-exponential sum where d_{i,0} = 0
    # everywhere (so F_B(t) = t * F_B^{[1]}(t)), verify step 1 isolates d_{i,1} mod p^s,
    # and another where d_{i,0}=d_{i,1}=0 so step 2 isolates d_{i,2} mod p^s!
    for k_zero in [0, 1, 2]:
        # Restrict jet_mat to columns with m >= k_zero (forcing d_{i,0}=...=d_{i,k_zero-1}=0)
        sub_cols = []
        for i in range(sb):
            for m in range(k_zero, d + 1):
                sub_cols.append(i * (d + 1) + m)
        # Note: if F_B(t) = t^{k_zero} F_B^{[k_zero]}(t), we only need h - k_zero jets of F_B^{[k_zero]}
        # (equivalently h jets of F_B)!
        # Let's pick sb large enough that sub_cols > h so there's a nontrivial integer solution!
        js2 = [0, 1, 2, 5, 6, 7, 10, 12, 14, 15, 20, 21, 35, 36, 40, 42, 45, 49, 50, 55,
               60, 63, 70, 71, 75, 77, 80, 84]  # 28 indices
        sb2 = len(js2)
        d_rem = d - k_zero
        h_rem = h - k_zero
        # Build jet matrix for F_B^{[k_zero]} of degree d_rem with h_rem vanishing jets
        jm2 = []
        for l in range(h_rem):
            row = []
            for j in js2:
                for m in range(d_rem + 1):
                    if m > l:
                        entry = Fraction(0)
                    else:
                        fall = 1
                        for kk in range(m):
                            fall *= (l - kk)
                        entry = ((-1 / Q) ** m) * fall * (j ** (l - m))
                    row.append(entry)
            jm2.append(row)
        _, _, kb2 = rref_and_kernel_Q(jm2)
        assert len(kb2) >= 1
        vec = kb2[0]
        lcm_den = 1
        for x in vec:
            lcm_den = math.lcm(lcm_den, x.denominator)
        ivec = [int(x * lcm_den) for x in vec]
        # Verify the leading constant slice (which is d_{i, k_zero}) satisfies mod p^s == 0!
        for p in plist:
            mod = p ** s
            for r in range(p):
                res_sum = sum(ivec[i * (d_rem + 1) + 0] for i in range(sb2) if js2[i] % p == r)
                assert res_sum % mod == 0, f"Iteration k={k_zero} mod p^s failed!"

    # Finally test exact recovery via determining set on a small-height instance:
    # Take js = [0, 1, 2, 3, 4, 5, 6] (7 distinct indices), primes [5, 7] => A has full column rank!
    # Wait: mod 7 alone separates all 7 indices, so ker A = {0}, determining set I = empty!
    # Let's make ker A have dim 1: js = [0, 35, 1, 2, 3, 4, 5, 6] (0 and 35 are congruent mod 5 and 7!)
    js3 = [0, 35, 1, 2, 3, 4, 5, 6]
    A3 = build_residue_matrix(js3, [5, 7])
    _, free3, _ = rref_and_kernel_Q(A3)
    assert len(free3) == 1, f"Expected dim ker A = 1, got {len(free3)}"
    # Verify that if v in ker A and v[free3[0]] == 0, then v == 0!
    # And verify explicitly that for any D_i(t) with |d_{i,k}| <= 2 (so sum |d_{i,k}| <= 16 < 5^2 = 25)
    # and 25 vanishing jets and D_{free3[0]}(t) == 0, our algorithm recovers D_i == 0 for all i:
    # Check by verifying that the combined system (25 jets + D_{free3[0]} == 0) has trivial kernel!
    # (Here 8 * 3 = 24 unknowns, 25 jets + 3 coords = 28 eqs, indeed trivial kernel!)
    jm3 = []
    for l in range(h):
        row = []
        for j in js3:
            for m in range(d + 1):
                if m > l:
                    entry = Fraction(0)
                else:
                    fall = 1
                    for kk in range(m):
                        fall *= (l - kk)
                    entry = ((-1 / Q) ** m) * fall * (j ** (l - m))
                row.append(entry)
        jm3.append(row)
    # Add determining coordinate equations D_{free3[0]} == 0
    fc = free3[0]
    for m in range(d + 1):
        row = [Fraction(0)] * (len(js3) * (d + 1))
        row[fc * (d + 1) + m] = Fraction(1)
        jm3.append(row)
    _, _, kb3 = rref_and_kernel_Q(jm3)
    assert len(kb3) == 0, "Expected unique zero solution once determining set is fixed!"

    print("  PASSED (Gram Frobenius bound + exact jet-kernel mod p^s across all iterations k=0..d)")


# ============================================================================
# TEST 3: Head Anchor Elimination & Polynomial Near-Roots Under Shift
# ============================================================================

def apply_linear_diff_op_to_poly_exp(D, alpha, betas):
    """
    Compute the polynomial Q(t) such that
      [prod_{beta in betas} (d/dt - beta)] (D(t) e^{alpha t}) = Q(t) e^{alpha t}.
    Notice (d/dt - beta)(P(t) e^{alpha t}) = ((alpha - beta) P(t) + P'(t)) e^{alpha t}.
    """
    cur = list(D)
    for beta in betas:
        t1 = [(alpha - beta) * c for c in cur]
        t2 = poly_deriv(cur, 1)
        cur = poly_add(t1, t2)
    return cur


def test_3_head_anchor_and_near_roots():
    print("[Test 3] Head anchor elimination & adversarial polynomial near-roots under shift")
    # 1. Construct an ADVERSARIAL polynomial D_i(t) whose image under
    #    L_i = prod_{j != i} (d/dt - alpha_j)^(d+1) has a REAL ROOT RIGHT AT t = 1.5 in [1, 2]!
    #    This demonstrates why naive single-point Rolle on L_i fails!
    d = 3
    alphas = [Fraction(20), Fraction(15), Fraction(10)]  # alpha_0 = 20 is target i=0
    alpha_i = alphas[0]
    other_alphas = alphas[1:]
    betas_L = []
    for a in other_alphas:
        betas_L.extend([a] * (d + 1))

    # Find an integer polynomial D_i(t) of degree d=3 such that L_i(D_i e^{alpha_i t})|_{t=3/2} == 0!
    # The map D_i -> Q_i(3/2) is a linear functional on Q^4; its kernel has dim 3, so we easily
    # get an integer polynomial D_i(t) of degree exactly 3 with Q_i(3/2) == 0!
    basis_vals = []
    for deg in range(d + 1):
        mono = [Fraction(0)] * (deg + 1)
        mono[deg] = Fraction(1)
        Q_mono = apply_linear_diff_op_to_poly_exp(mono, alpha_i, betas_L)
        basis_vals.append(poly_eval(Q_mono, Fraction(3, 2)))
    # Choose D_i(t) = c_0 + c_3 t^3 so c_0 * basis_vals[0] + c_3 * basis_vals[3] = 0
    c3 = basis_vals[0]
    c0 = -basis_vals[3]
    lcm_d = math.lcm(c0.denominator, c3.denominator)
    c0_int = int(c0 * lcm_d)
    c3_int = int(c3 * lcm_d)
    g = math.gcd(abs(c0_int), abs(c3_int))
    c0_int //= g
    c3_int //= g
    D_adv = [Fraction(c0_int), Fraction(0), Fraction(0), Fraction(c3_int)]
    assert D_adv[-1] != 0

    Q_adv = apply_linear_diff_op_to_poly_exp(D_adv, alpha_i, betas_L)
    assert poly_eval(Q_adv, Fraction(3, 2)) == 0, "Adversarial near-root construction failed!"
    # Note: D_adv itself has NO root at 3/2 (in fact check D_adv(3/2) != 0)!
    assert poly_eval(D_adv, Fraction(3, 2)) != 0, "Expected shift to move root onto 3/2!"

    # 2. Verify FIX 1 (Exact degree annihilation):
    #    Append (d/dt - alpha_i)^{d_i} to L_i!
    d_i = len(D_adv) - 1
    betas_Ltilde = betas_L + [alpha_i] * d_i

    # Check annihilation of all other positive-exponent terms j != i (arbitrary polynomials of deg <= d)
    rng = random.Random(7)
    for a_other in other_alphas:
        D_other = [Fraction(rng.randint(-100, 100)) for _ in range(d + 1)]
        res_other = apply_linear_diff_op_to_poly_exp(D_other, a_other, betas_Ltilde)
        assert res_other == [Fraction(0)], "Other positive-exponent term not annihilated!"

    # Check exact constant output on target term D_adv:
    Q_tilde = apply_linear_diff_op_to_poly_exp(D_adv, alpha_i, betas_Ltilde)
    expected_const = Fraction(math.factorial(d_i)) * D_adv[d_i]
    for a_other in other_alphas:
        expected_const *= (alpha_i - a_other) ** (d + 1)
    assert Q_tilde == [expected_const], f"Exact annihilation mismatch: {Q_tilde} != {[expected_const]}"
    assert expected_const != 0

    # 3. Verify FIX 2 (Robust evaluation at d+1 separated subintervals via Lagrange leading coeff):
    #    Take ANY d+1 points xi_0 < ... < xi_d in [1, 2] separated by Delta, even if one is 3/2!
    xis = [Fraction(11, 10), Fraction(13, 10), Fraction(3, 2), Fraction(18, 10)]
    Delta = min(xis[k + 1] - xis[k] for k in range(len(xis) - 1))
    # Compute leading coeff of Q_adv via Lagrange divided difference
    L_reconstructed = Fraction(0)
    for s_idx, xs in enumerate(xis):
        denom = Fraction(1)
        for r_idx, xr in enumerate(xis):
            if r_idx != s_idx:
                denom *= (xs - xr)
        L_reconstructed += poly_eval(Q_adv, xs) / denom
    assert L_reconstructed == Q_adv[-1], "Lagrange leading coefficient identity failed!"
    max_val = max(abs(poly_eval(Q_adv, xs)) for xs in xis)
    lower_bound = abs(Q_adv[-1]) * (Delta ** d_i) / (d_i + 1)
    assert max_val >= lower_bound, "Robust subinterval lower bound failed!"

    print(f"  PASSED (adversarial root at t=1.5 killed by BOTH exact annihilation [const={expected_const}] and d+1 subintervals)")


# ============================================================================
# TEST 4: Vertical Gaussian Integral with Polynomial Coefficients
# ============================================================================

def gaussian_mode_integral_numeric(r, x, A0, gamma, Y_max=10.0, N_steps=4000):
    """
    Numerically compute J_r(x) = (1 / (2 pi i)) int_{gamma - i inf}^{gamma + i inf}
                                   z^r e^{x z + A0 z^2} dz / z
    using composite trapezoidal rule (exponentially accurate for Gaussian integrands!).
    """
    dy = (2.0 * Y_max) / N_steps
    total = 0.0j
    for k in range(N_steps + 1):
        y = -Y_max + k * dy
        z = complex(gamma, y)
        weight = 0.5 if (k == 0 or k == N_steps) else 1.0
        integrand = (z ** (r - 1)) * cmath.exp(x * z + A0 * z * z)
        total += weight * integrand * dy
    # dz = i dy, so (1 / (2 pi i)) dz = dy / (2 pi)
    return (total / (2.0 * math.pi)).real


def test_4_vertical_gaussian_integral():
    print("[Test 4] Vertical Gaussian integral J_r(x) and exact integer jet extraction")
    A0 = 4.0
    B = 12.0  # B^2 / (4 A0) = 144 / 16 = 9, B^2 / (8 A0) = 4.5
    gamma = 0.25

    # 1. Verify J_0(x) approximates 1_{x>0} and J_r(x) (r >= 1) satisfies our exact bound
    #    |J_r(x)| <= (4 r)^r e^{-B^2 / (8 A0)} for both x = +B and x = -B!
    for x in [B, -B, 1.5 * B, -1.5 * B]:
        j0 = gaussian_mode_integral_numeric(0, x, A0, gamma, Y_max=8.0, N_steps=4000)
        target = 1.0 if x > 0 else 0.0
        err0 = abs(j0 - target)
        bound0 = math.exp(-(x * x) / (4.0 * A0))
        assert err0 <= bound0 + 1e-12, f"J_0 bound violated at x={x}: {err0} > {bound0}"

        # Also check exact analytical formula for J_1(x) = e^{-x^2/(4 A0)} / sqrt(4 pi A0)
        # and J_2(x) = d/dx J_1(x) = (-x / (2 A0)) * J_1(x)
        j1 = gaussian_mode_integral_numeric(1, x, A0, gamma, Y_max=8.0, N_steps=4000)
        j1_exact = math.exp(-(x * x) / (4.0 * A0)) / math.sqrt(4.0 * math.pi * A0)
        assert abs(j1 - j1_exact) < 1e-10, f"J_1 mismatch: {j1} vs {j1_exact}"

        j2 = gaussian_mode_integral_numeric(2, x, A0, gamma, Y_max=8.0, N_steps=4000)
        j2_exact = (-x / (2.0 * A0)) * j1_exact
        assert abs(j2 - j2_exact) < 1e-10, f"J_2 mismatch: {j2} vs {j2_exact}"

        for r in range(1, 6):
            jr = gaussian_mode_integral_numeric(r, x, A0, gamma, Y_max=8.0, N_steps=4000)
            bound_r = ((4 * r) ** r) * math.exp(-(x * x) / (8.0 * A0))
            assert abs(jr) <= bound_r + 1e-12, f"J_{r} bound violated at x={x}: {abs(jr)} > {bound_r}"

    # 2. Full polynomial-exponential sum G(z) = sum_i D_i(z) e^{-mu_i z} with gap around b,
    #    including Q > 1 (testing Q_+^d integrality) and Q < 1!
    for Q in [Fraction(2), Fraction(1, 2)]:
        d = 2
        j_ref = 3
        # Modes below b - B and above b + B
        # Take A0 = 1.0, B = 10.0, b = 20.0 => mu_i <= 10 or mu_i >= 30
        A0_t = 1.0
        b_t = 20.0
        gamma_t = 0.2
        if Q == 2:
            js_modes = [3, 5, 7, 20, 25]  # mu = 0, 4, 8 (below 10) and 34, 44 (above 30)
        else:
            js_modes = [3, 9, 17, 65, 80]  # mu = 0, 3, 7 (below 10) and 31, 38.5 (above 30)
        Ds_modes = [
            [Fraction(2), Fraction(-1), Fraction(3)],
            [Fraction(-1), Fraction(4), Fraction(-2)],
            [Fraction(3), Fraction(0), Fraction(1)],
            [Fraction(5), Fraction(-2), Fraction(2)],
            [Fraction(-4), Fraction(1), Fraction(-1)],
        ]
        Q_plus = max(Fraction(1), Q)

        for l in range(4):
            # Exact block jet sum_{mu_i < b} P_{i,l}(0)
            exact_jet = Fraction(0)
            # Also build P_{i,l}(z) for all modes to evaluate G_l(z) numerically
            P_il_list = []
            for j_val, D_val in zip(js_modes, Ds_modes):
                cur = list(D_val)
                for _ in range(l):
                    t1 = [j_val * c for c in cur]
                    t2 = [-c / Q for c in poly_deriv(cur, 1)]
                    cur = poly_add(t1, t2)
                P_il_list.append(cur)
                mu_val = float(Q * (j_val - j_ref))
                if mu_val < b_t:
                    exact_jet += poly_eval(cur, Fraction(0))

            # Verify Q_+^d * exact_jet is an EXACT INTEGER
            scaled_exact = (Q_plus ** d) * exact_jet
            assert scaled_exact.denominator == 1

            # Numerically integrate I_l = (1/(2 pi i)) int e^{b z + A0 z^2} G_l(z) dz / z
            Y_max = 12.0
            N_steps = 6000
            dy = (2.0 * Y_max) / N_steps
            acc = 0.0j
            for k in range(N_steps + 1):
                y = -Y_max + k * dy
                z = complex(gamma_t, y)
                w = 0.5 if (k == 0 or k == N_steps) else 1.0
                # Evaluate G_l(z) = sum_i P_{i,l}(z) e^{-mu_i z}
                Gl_z = 0.0j
                for j_val, Pil in zip(js_modes, P_il_list):
                    mu_val = float(Q * (j_val - j_ref))
                    p_val = 0.0j
                    for c in reversed(Pil):
                        p_val = p_val * z + float(c)
                    Gl_z += p_val * cmath.exp(-mu_val * z)
                acc += w * cmath.exp(b_t * z + A0_t * z * z) * Gl_z / z * dy
            Il_num = (acc / (2.0 * math.pi)).real
            scaled_num = float(Q_plus ** d) * Il_num
            assert abs(scaled_num - scaled_exact.numerator) < 1e-6, (
                f"Integral extraction error for Q={Q}, l={l}: "
                f"got {scaled_num}, expected {scaled_exact.numerator}"
            )

    print("  PASSED (J_0..J_5 bounds + exact integer Q_+^d * sum P_{i,l}(0) recovery for Q>1 and Q<1)")


# ============================================================================
# TEST 5: End-to-End Varying Rational Cut p(t)/q(t) Protocol Simulation
# ============================================================================

def exact_sign(val, tol=0.0):
    if val > tol:
        return 1
    if val < -tol:
        return -1
    return 0


def test_5_end_to_end_varying_cut_protocol():
    print("[Test 5] End-to-end varying rational cut p(t)/q(t) two-party sign simulation")
    rng = random.Random(2026)

    # Test 20 diverse instances including:
    # - sign-changing denominator q(t) on [1, 2]
    # - exact cancellation of prefix blocks (C_i == 0 identically on leading terms!)
    # - exact zeros at query nodes (f(t) == p(t)/q(t))
    # - polynomial cuts of degree up to 4
    # - both Q < 1 and Q > 1
    for case_idx in range(20):
        Q = Fraction(2) if case_idx % 2 == 0 else Fraction(1, 4)
        s_tot = 12
        js = sorted(rng.sample(range(0, 60), s_tot))
        j0 = js[0]
        js = [j - j0 for j in js]
        lambdas = [float(Q * j) for j in js]

        # Alice & Bob integer partial coefficients (A > 0, B arbitrary)
        A_alice = [rng.randint(1, 5) for _ in range(s_tot)]
        A_bob = [rng.randint(1, 5) for _ in range(s_tot)]
        B_alice = [rng.randint(-8, 8) for _ in range(s_tot)]
        B_bob = [rng.randint(-8, 8) for _ in range(s_tot)]

        # Public varying rational cut p(t)/q(t) of degree d in {1, 2, 3, 4}
        d = (case_idx % 4) + 1
        p_poly = [Fraction(rng.randint(-4, 4)) for _ in range(d + 1)]
        if case_idx % 3 == 0:
            # Deliberately make q(t) change sign inside [1, 2]: q(t) = (2t - 3) * (...)
            q_poly = [Fraction(-3), Fraction(2)]
            while len(q_poly) - 1 < d:
                q_poly = poly_mul(q_poly, [Fraction(1), Fraction(1)])
        else:
            q_poly = [Fraction(rng.randint(-3, 3)) for _ in range(d + 1)]
            q_poly[-1] = Fraction(rng.choice([-2, -1, 1, 2]))

        # On every 4th case, force EXACT cancellation of the first 3 keys (C_i(t) == 0!)
        # by setting B_i/A_i = const and p/q = const, or making B_alice+B_bob = 0 and A = ...
        # Specifically for case_idx % 4 == 0, make p(t) = 2 * q(t) and B_i = 2 * A_i on first 3 keys!
        if case_idx % 4 == 0:
            p_poly = [2 * c for c in q_poly]
            for i in range(3):
                B_bob[i] = 2 * (A_alice[i] + A_bob[i]) - B_alice[i]

        # Candidate query nodes in [1, 2], including 3/2 (possible pole of q(t)!)
        nodes = [Fraction(10 + k, 10) for k in range(11)]

        # Compute exact C_i(t) = (B_A + B_B) q(t) - (A_A + A_B) p(t)
        C_alice = [
            poly_sub([B_alice[i] * c for c in q_poly], [A_alice[i] * c for c in p_poly])
            for i in range(s_tot)
        ]
        C_bob = [
            poly_sub([B_bob[i] * c for c in q_poly], [A_bob[i] * c for c in p_poly])
            for i in range(s_tot)
        ]
        C_tot = [poly_add(C_alice[i], C_bob[i]) for i in range(s_tot)]

        # Simulate protocol with prefix recovery of first m=4 terms + terminal Taylor approximation
        # of nonpositive suffix at tolerance eps = exp(-L_sim) with L_sim = 12.0!
        L_sim = 12.0
        eps = math.exp(-L_sim)
        # Step 1: recover prefix block (say first 3 terms), then anchor H = lambdas[5]
        prefix_len = 3
        anchor_idx = 5
        H = lambdas[anchor_idx]

        # Compute Taylor approximation of R(t) = sum_{i >= anchor_idx} C_i(t) e^{-(lambda_i - H) t}
        nu_max = L_sim + 12.0
        D_T = int(math.ceil(10.0 * nu_max))  # degree of Taylor truncation
        # Split Taylor polynomial additively between Alice and Bob using exact/high-precision reals
        # (matching exact real arithmetic of point location; float64 would suffer catastrophic
        # cancellation when summing (-nu t)^k / k! for nu t ~ 48).
        def party_taylor_coeffs(C_party):
            coeffs = [decimal.Decimal(0)] * (D_T + d + 1)
            for i in range(anchor_idx, s_tot):
                nu_frac = Q * (js[i] - js[anchor_idx])
                if float(nu_frac) > nu_max:
                    continue
                nu_dec = decimal.Decimal(nu_frac.numerator) / decimal.Decimal(nu_frac.denominator)
                t_pow = decimal.Decimal(1)
                for k in range(D_T + 1):
                    if k > 0:
                        t_pow = t_pow * (-nu_dec) / decimal.Decimal(k)
                    for r, cr in enumerate(C_party[i]):
                        cr_dec = decimal.Decimal(cr.numerator) / decimal.Decimal(cr.denominator)
                        coeffs[r + k] += cr_dec * t_pow
            return coeffs

        t_alice = party_taylor_coeffs(C_alice)
        t_bob = party_taylor_coeffs(C_bob)
        t_sum = [a + b for a, b in zip(t_alice, t_bob)]

        # Evaluate protocol at every non-pole node and compare against exact brute-force f(t) - p(t)/q(t)
        for t_frac in nodes:
            q_val = poly_eval(q_poly, t_frac)
            if q_val == 0:
                continue  # Pole publicly skipped
            p_val = poly_eval(p_poly, t_frac)
            t_dec = decimal.Decimal(t_frac.numerator) / decimal.Decimal(t_frac.denominator)

            # Ground truth f(t) - p(t)/q(t) using 100-digit Decimal arithmetic
            Z_dec = sum(
                decimal.Decimal(A_alice[i] + A_bob[i])
                * (decimal.Decimal(-(Q * js[i]).numerator) / decimal.Decimal((Q * js[i]).denominator) * t_dec).exp()
                for i in range(s_tot)
            )
            T_dec = sum(
                decimal.Decimal(B_alice[i] + B_bob[i])
                * (decimal.Decimal(-(Q * js[i]).numerator) / decimal.Decimal((Q * js[i]).denominator) * t_dec).exp()
                for i in range(s_tot)
            )
            f_dec = T_dec / Z_dec
            cut_dec = decimal.Decimal(p_val.numerator * q_val.denominator) / decimal.Decimal(p_val.denominator * q_val.numerator)
            # Exact numerator F(t) = q(t) T - p(t) Z = sum C_i(t) e^{-lambda_i t}
            F_dec = sum(
                (decimal.Decimal(poly_eval(C_tot[i], t_frac).numerator) / decimal.Decimal(poly_eval(C_tot[i], t_frac).denominator))
                * (decimal.Decimal(-(Q * js[i]).numerator) / decimal.Decimal((Q * js[i]).denominator) * t_dec).exp()
                for i in range(s_tot)
            )
            q_dec = decimal.Decimal(q_val.numerator) / decimal.Decimal(q_val.denominator)
            # Check exact identity F(t) == q(t) Z(t) (f(t) - p(t)/q(t)) to 70 digits
            diff_id = abs(F_dec - q_dec * Z_dec * (f_dec - cut_dec))
            assert diff_id < decimal.Decimal("1e-70") * (decimal.Decimal(1) + abs(F_dec))

            # Protocol's scaled approximation of e^{H t} F(t):
            H_dec = decimal.Decimal((Q * js[anchor_idx]).numerator) / decimal.Decimal((Q * js[anchor_idx]).denominator)
            # 1) Public prefix (exact)
            prefix_part = sum(
                (decimal.Decimal(poly_eval(C_tot[i], t_frac).numerator) / decimal.Decimal(poly_eval(C_tot[i], t_frac).denominator))
                * ((H_dec - decimal.Decimal((Q * js[i]).numerator) / decimal.Decimal((Q * js[i]).denominator)) * t_dec).exp()
                for i in range(prefix_len)
            )
            # 2) Positive-exponent suffix terms (exact additive stats)
            pos_part = sum(
                (decimal.Decimal(poly_eval(C_tot[i], t_frac).numerator) / decimal.Decimal(poly_eval(C_tot[i], t_frac).denominator))
                * ((H_dec - decimal.Decimal((Q * js[i]).numerator) / decimal.Decimal((Q * js[i]).denominator)) * t_dec).exp()
                for i in range(prefix_len, anchor_idx)
            )
            # 3) Taylor approximation of nonpositive suffix
            R_approx = decimal.Decimal(0)
            for c in reversed(t_sum):
                R_approx = R_approx * t_dec + c

            scaled_approx = prefix_part + pos_part + R_approx
            scaled_true = (H_dec * t_dec).exp() * F_dec
            eps_dec = decimal.Decimal(-L_sim).exp()
            # Verify approximation accuracy <= eps / 8!
            assert abs(scaled_approx - scaled_true) <= eps_dec / decimal.Decimal(8), (
                f"Taylor approx error too large: {abs(scaled_approx - scaled_true)} vs {eps_dec/8}"
            )

            # Decision via two shifts +- eps/2 + exact repair on ambiguous nodes
            if scaled_approx > eps_dec / decimal.Decimal(2):
                sgn_F = 1
            elif scaled_approx < -eps_dec / decimal.Decimal(2):
                sgn_F = -1
            else:
                # Ambiguous node -> resolved by exact comparison of F_dec
                sgn_F = exact_sign(F_dec, tol=decimal.Decimal("1e-80"))

            sgn_q = 1 if q_val > 0 else -1
            proto_sign = sgn_q * sgn_F
            true_sign = exact_sign(f_dec - cut_dec, tol=decimal.Decimal("1e-80"))
            assert proto_sign == true_sign, (
                f"Sign mismatch at case={case_idx}, t={t_frac}: proto={proto_sign}, true={true_sign}"
            )

    print("  PASSED (20 varying-cut instances with sign-changing q(t), poles, cancellations, exact signs)")


# ============================================================================
# TEST 6: Parameter & Inequality Verifier Across Asymptotic Regimes
# ============================================================================

def test_6_parameter_verifier():
    print("[Test 6] Asymptotic parameter & inequality verifier (polylog AND polynomial d, H)")
    # Verify ALL constraints of Sections 2-5 simultaneously across large N,
    # both for polylog (d, H) and for polynomial (d, H) up to N^{0.4},
    # and for BOTH varying rational cuts (beta = O_a(ell)) and general polynomials (beta = O((d+1)Lambda))!
    # Uses Decimal(100) to avoid float64 overflow when N = 10^300.
    a = decimal.Decimal(2)
    a1 = a + 1
    a2 = 2 * a
    C0 = a2 + 3
    C1 = a + a1 + 6
    C3 = a + a1 + 6
    C5 = a + a1 + 6
    CA = a + 2 * a1 + 3
    CA0 = 8 * (C1 + C3 + a1 + 10)
    CB = decimal.Decimal(math.ceil(math.sqrt(float(16 * CA0 * (C5 + a1 + 10))) + float(CA) + 10))
    CL = decimal.Decimal(math.ceil(float(2 * (C0 * 200 + CA0 / 3 + C1 + a1 + a + 20))))

    configs = [
        # (log10_N, d, H_cut, general_poly, label)
        (70, 0, 100, False, "window_special_case"),
        (70, 50, 2000, False, "polylog_cut"),
        (80, 1000, 50000, False, "polylog_cut_large_N"),
        (80, 50, 2000, True, "polylog_general_poly"),
        (160, 10**40, 10**40, False, "poly_cut_d_H_N_quarter"),
        (240, 10**80, 10**80, False, "poly_cut_d_H_N_third"),
        (500, 10**200, 10**200, False, "poly_cut_d_H_N_0.4"),
    ]

    for log10_N, d_int, H_int, general_poly, label in configs:
        N = decimal.Decimal(10) ** log10_N
        d = decimal.Decimal(d_int)
        H_cut = decimal.Decimal(H_int)
        ell = (2 * N).ln()
        ln_ell = ell.ln()
        # Logarithmic height after clearing Q and denominators
        Lambda = H_cut + (4 * a + 3) * ell
        s = ((Lambda + 2 * ell) / ln_ell).to_integral_value(rounding=decimal.ROUND_CEILING) + 1
        d1 = d + 1
        S = s + d1
        beta = (2 * d1 * (Lambda + 1)) if general_poly else ((4 * a + 4) * ell)

        # Exact balancing of: c1 * h / K = c2 / h^2 = c3 * sqrt(K)
        c1 = 8 * CB * N * ell * beta
        c2 = (N * N) * (S * S) * (ell ** 4) * beta / (ln_ell * ln_ell)
        c3 = 4 * (400 * N).sqrt() * (ell * ell)
        h = (
            (c2.ln() * decimal.Decimal(3) / 7 - c3.ln() * decimal.Decimal(2) / 7 - c1.ln() / 7).exp()
        ).to_integral_value(rounding=decimal.ROUND_CEILING)
        K = ((c1 / c2) * (h ** 3)).to_integral_value(rounding=decimal.ROUND_CEILING)
        K_min = (max(CB, CA0 / 3) * h * ell).to_integral_value(rounding=decimal.ROUND_CEILING)
        if K < K_min:
            K = K_min
        m = (h / d1).to_integral_value(rounding=decimal.ROUND_CEILING)
        A0 = (CA0 * h * ell).to_integral_value(rounding=decimal.ROUND_CEILING)
        B = (CB * h * ell).to_integral_value(rounding=decimal.ROUND_CEILING)
        u = 200 * K
        L = (CL * K * ell).to_integral_value(rounding=decimal.ROUND_CEILING)
        v = (4 * (2 * N * u).sqrt()).to_integral_value(rounding=decimal.ROUND_CEILING)

        # Verify ALL 12 analytic & algebraic conditions!
        M_prime = d1 * m
        # 1. Part A conditions
        assert u >= M_prime + 1, f"{label}: u < M'+1"
        assert B > Lambda + CA * M_prime * ell + d * (2 * d + 2).ln() + 4 * ell, f"{label}: Part A B"
        assert L >= (a2 + 2) * u * ell + (a + a1 + 1) * M_prime * ell + 10, f"{label}: Part A L"

        # 2. Part B conditions (gamma = A0 / (12 K) <= 1/4, |b_k(z)| <= e^{-gamma/11})
        gamma = A0 / (12 * K)
        assert 0 < gamma <= decimal.Decimal("0.25"), f"{label}: gamma={gamma}"
        assert B <= K, f"{label}: B > K"
        assert A0 >= 49 * d1, f"{label}: A0 < 49(d+1)"
        assert (u * gamma) / 11 > (decimal.Decimal(5) / 16) * A0 + Lambda + C1 * h * ell + (a1 * ell + 3) * d + 6 * ell, f"{label}: central"
        assert decimal.Decimal("0.5") * A0 > Lambda + C3 * (h + d) * ell + d * (d + 1).ln() + a1 * d * ell + 10, f"{label}: tail"
        assert (B * B) / (8 * A0) > Lambda + C5 * (h + d) * ell + 3 * d * (4 * d + 4).ln() + a1 * d * ell + 10, f"{label}: mode error"
        assert L > C0 * u * ell + (decimal.Decimal(5) / 16) * A0 + C1 * h * ell + (a1 * ell + 2) * d + 10 * ell, f"{label}: Part B L"

        # 3. Part C conditions
        P_min = max(s + d + 1, ell.to_integral_value(rounding=decimal.ROUND_CEILING))
        P_max = ((h - 1) / (s + d)).to_integral_value(rounding=decimal.ROUND_FLOOR)
        assert P_max >= 10 * P_min * ell, f"{label}: P_max < 10 P_min ell"
        assert s * P_min.ln() > (4 * N).ln() + Lambda, f"{label}: p^s bound"

        # 4. Sublinearity check: total cost << N
        cost_band = (8 * N * B / K) * beta
        cost_ker = (N * N * S * S * (ell ** 4) / (h * h * ln_ell * ln_ell)) * beta
        cost_list = (2 * N / m) * (4 * N / v) * ell
        cost_pl = (d1 * m + L + Lambda) * (ell ** 4)
        cost_rep = v * (ell * ell)
        total_cost = cost_band + cost_ker + cost_list + cost_pl + cost_rep
        assert total_cost < N, f"{label}: total_cost/N={float(total_cost/N):.3e} >= 1"
        ratio = float(total_cost / N)
        print(f"    {label:28s}: total_cost / N = {ratio:.3e} (all 12 inequalities OK)")

    print("  PASSED (all 12 analytic/algebraic inequalities verified across all regimes)")


if __name__ == "__main__":
    test_1_residue_filter_congruences()
    test_2_iterative_residue_kernel()
    test_3_head_anchor_and_near_roots()
    test_4_vertical_gaussian_integral()
    test_5_end_to_end_varying_cut_protocol()
    test_6_parameter_verifier()
    print("\nALL 6 TEST SUITES PASSED!")
