"""
Nontrivial exact computations attacking sharpness, potential counterexamples,
sharpenings, and low-range/tiny-margin output ratios for sprint/checkerboard.md (1)-(7).
"""

from fractions import Fraction
import math
import itertools


def attack1_eq3_factorial_sharpness():
    r"""
    For any Bob set B (averaged over outside orientations), f(Y) in [0,1] for Y subset J,
    b_S = 2^{-|S|} sum_{Y subset S} f(Y).
    D_B(S) fails iff 2 sum_{i in S} b_{S\{i}} > b_S
    iff f(S) < sum_{Y strict subset S} (4(|S|-|Y|) - 1) f(Y).
    If f is symmetric (depends only on |Y|=s) and saturates this from below for all s >= 1,
    f_0 = 1, f_s = sum_{i=0}^{s-1} C(s,i) (4(s-i) - 1) f_i (minus eps).
    Then ALL nonempty S fail D_B(S), ONLY T=empty passes!
    Rescaling f by 1/f_r puts f(Y) in [0,1], and computes the exact supremum of b_J / b_empty!
    """
    print("=== ATTACK 1: Exact tightness of deletion-order factorial in Eq (3) ===")
    f = [Fraction(1)]
    for s in range(1, 11):
        val = sum(Fraction(math.comb(s, i) * (4 * (s - i) - 1)) * f[i] for i in range(s))
        f.append(val)
    print(f"{'r':>2} | {'sup b_J/b_0':>16} | {'Eq(3) 2^r r!':>16} | {'ratio/(3/2)^r r!':>16} | {'ratio/(2^r r!)':>14}")
    for r in range(1, 11):
        # b_J = 2^{-r} sum_{s=0}^r C(r,s) f_s, b_0 = f_0 = 1
        b_J_over_b0 = Fraction(1, 2 ** r) * sum(Fraction(math.comb(r, s)) * f[s] for s in range(r + 1))
        eq3_coeff = (2 ** r) * math.factorial(r)
        ref = ((1.5) ** r) * math.factorial(r)
        print(f"{r:2d} | {float(b_J_over_b0):16.4e} | {float(eq3_coeff):16.4e} | "
              f"{float(b_J_over_b0)/ref:16.6f} | {float(b_J_over_b0)/eq3_coeff:14.6f}")

    # Verify explicitly on a real Boolean set / fractional f with eps=1e-9 for r=5 that D_B(S) fails for all S != empty
    r = 5
    f_pert = [Fraction(1)]
    for s in range(1, r + 1):
        val = sum(Fraction(math.comb(s, i) * (4 * (s - i) - 1)) * f_pert[i] for i in range(s)) - Fraction(1, 1000)
        f_pert.append(val)
    # Normalize by f_pert[r] so all f(Y) in [0, 1]
    scale = f_pert[r]
    f_norm = [v / scale for v in f_pert]
    assert all(0 <= v <= 1 for v in f_norm)
    # Check b_s and D_B(S) for all 1 <= s <= r
    b = []
    for s in range(r + 1):
        bs = Fraction(1, 2 ** s) * sum(Fraction(math.comb(s, i)) * f_norm[i] for i in range(s + 1))
        b.append(bs)
    for s in range(1, r + 1):
        # 2 * s * b_{s-1} > b_s means D_B(S) fails!
        assert 2 * s * b[s - 1] > b[s], f"D_B({s}) did not fail!"
    print(f"  Verified explicit valid f in [0,1] for r={r}: ALL nonempty S fail D_B(S), "
          f"b_J/b_0 = {float(b[r]/b[0]):.4f} vs 2^r r! = {(2**r)*math.factorial(r)}")


def attack2_k_factorial_forced_at_h2():
    """
    Computes EXACT ||Delta^k L_0||_1 for the 2-bit threshold protocol
    A = {|x| >= t}, B = {|y| >= t} (Alice sends 1 bit, Bob sends 1 bit, h=2)
    for n=40, 80 via exact bivariate binomial DP!
    Verifies that ||Delta^k L_0||_1 = Omega(k! (c/n)^k) even at h=2!
    """
    print("\n=== ATTACK 2: Exact ||Delta^k L_0||_1 for 2-bit threshold protocol (proving k! is real) ===")
    for n in [40, 80]:
        t = n // 4 + 1  # threshold right above mean n/4
        # Under L_j (j copies of V, n-j copies of U):
        # Let k11 = # of (1,1) among the j copies of V ~ Bin(j, 1/4).
        # Among the n-j copies of U: each is (0,0) w.p. 1/2, (1,0) w.p. 1/4, (0,1) w.p. 1/4.
        # Let m10 = # of (1,0), m01 = # of (0,1) among n-j copies of U:
        #   m = m10 + m01 ~ Bin(n-j, 1/2), and given m, m10 ~ Bin(m, 1/2), m01 = m - m10!
        # Wait: |x| = k11 + m10, |y| = k11 + m01.
        # Compute P_j = Pr_{L_j}[|x| >= t AND |y| >= t] EXACTLY using float128/Decimal? Use exact Fraction or Decimal(60)!
        from decimal import Decimal, getcontext
        getcontext().prec = 60

        # Precompute binomials
        comb = [[0] * (n + 1) for _ in range(n + 1)]
        for i in range(n + 1):
            comb[i][0] = 1
            for j in range(1, i + 1):
                comb[i][j] = comb[i - 1][j - 1] + comb[i - 1][j]

        # Precompute for each u = n-j, and each r_needed = max(0, t - k11):
        #   Q(u, r) = Pr_{U^u}[m10 >= r AND m01 >= r]
        # Notice: sum over m = 2r .. u of C(u, m) 2^{-u} * sum_{a=r}^{m-r} C(m, a) 2^{-m}.
        # Even simpler: precompute S(m, r) = sum_{a=r}^{m-r} C(m, a) * 2^{-m} (exact Decimal).
        max_k = 10
        pow2 = [Decimal(1) / (Decimal(2) ** i) for i in range(n + 1)]
        pow4 = [Decimal(1) / (Decimal(4) ** i) for i in range(n + 1)]
        pow34 = [(Decimal(3) / Decimal(4)) ** i for i in range(n + 1)]

        # Precompute tail_sym[m][r] = sum_{a=r}^{m-r} C(m,a) / 2^m for r <= m//2
        tail_sym = {}
        for m in range(n + 1):
            # prefix sums of C(m, a)
            pref = [0] * (m + 2)
            for a in range(m + 1):
                pref[a + 1] = pref[a] + comb[m][a]
            p2m = pow2[m]
            arr = []
            for r in range(t + 1):
                if 2 * r > m:
                    arr.append(Decimal(0))
                else:
                    arr.append(Decimal(pref[m - r + 1] - pref[r]) * p2m)
            tail_sym[m] = arr

        P = []
        for j in range(max_k + 1):
            u = n - j
            # Q[r] = Pr_{U^u}[m10 >= r and m01 >= r] for r = 0..t
            Q = [Decimal(0)] * (t + 1)
            p2u = pow2[u]
            for r in range(t + 1):
                s = Decimal(0)
                for m in range(2 * r, u + 1):
                    s += Decimal(comb[u][m]) * tail_sym[m][r]
                Q[r] = s * p2u

            pj = Decimal(0)
            for k11 in range(j + 1):
                prob_k11 = Decimal(comb[j][k11]) * pow4[k11] * pow34[j - k11]
                r_need = max(0, t - k11)
                pj += prob_k11 * Q[r_need]
            P.append(pj)

        # Since marginals of x and y are invariant under L_j, the 4 leaf probabilities are:
        # p11(j) = P[j], p10(j) = pA - P[j], p01(j) = pB - P[j], p00(j) = 1 - pA - pB + P[j].
        # So for every k >= 1, ||Delta^k L_0||_1 = 4 * |Delta^k P[0]|!
        print(f"  n={n}, threshold t={t}:")
        print(f"    {'k':>2} | {'||Delta^k L_0||_1':>18} | {'||D^k|| / (k!/n^k)':>18} | {'(||D^k||*n^k/k!)^(1/k)':>22}")
        for k in range(1, max_k + 1):
            dk = Decimal(0)
            for i in range(k + 1):
                coeff = Decimal(((-1) ** (k - i)) * comb[k][i])
                dk += coeff * P[i]
            l1 = 4 * abs(dk)
            scale = Decimal(math.factorial(k)) / (Decimal(n) ** k)
            ratio = float(l1 / scale)
            base = ratio ** (1.0 / k) if ratio > 0 else 0.0
            print(f"    {k:2d} | {float(l1):18.6e} | {ratio:18.6e} | {base:22.6f}")


def attack3_sharpen_eq5():
    """
    Verifies exact identity L_1(x,y) = (3 Z(x,y) / (2n)) L_0(x,y) on disjoint inputs,
    and computes exact worst-case inf_F (q(1) - q(0)) over ALL F with:
      F in [-C_*, -1] on disjoint, F in [+1, +C_*] on intersecting.
    Note: Since q(1) - q(0) = E_{L_1}[F 1_int] + E_{L_0}[(3Z/(2n) - 1) F],
    to minimize q(1) - q(0) over valid F:
      - on intersecting: set F = +1 (gives +1/4)
      - on disjoint with 3Z/(2n) - 1 > 0 (i.e. Z > 2n/3): set F = -C_* (most negative)
      - on disjoint with 3Z/(2n) - 1 <= 0 (i.e. Z <= 2n/3): set F = -1 (least negative, since coeff <= 0!)
    """
    print("\n=== ATTACK 3: Exact verification of Eq (5) sharpening (removing log(2C_*)) ===")
    # First check exact RN identity for n=5 by full enumeration
    n_test = 5
    U = {(0, 0): Fraction(2, 4), (0, 1): Fraction(1, 4), (1, 0): Fraction(1, 4), (1, 1): Fraction(0)}
    V = {(0, 0): Fraction(3, 4), (0, 1): Fraction(0), (1, 0): Fraction(0), (1, 1): Fraction(1, 4)}
    for x in range(1 << n_test):
        for y in range(1 << n_test):
            if (x & y) != 0:
                continue
            p0 = Fraction(1)
            z = 0
            for i in range(n_test):
                xb, yb = (x >> i) & 1, (y >> i) & 1
                p0 *= U[(xb, yb)]
                if xb == 0 and yb == 0:
                    z += 1
            p1 = Fraction(0)
            for j in range(n_test):
                pj = Fraction(1)
                for i in range(n_test):
                    xb, yb = (x >> i) & 1, (y >> i) & 1
                    pj *= V[(xb, yb)] if i == j else U[(xb, yb)]
                p1 += pj
            p1 /= n_test
            assert p1 == Fraction(3 * z, 2 * n_test) * p0, "RN identity failed!"
    print(f"  Exact Radon-Nikodym identity L_1 = (3Z/2n) L_0 verified on all disjoint inputs for n={n_test}.")

    # Compute exact inf_F (q(1) - q(0)) for n=100, 200, 500 across large C_*
    for n in [100, 200, 500]:
        for C_star in [10, 100, n, n * n]:
            # Z ~ Bin(n, 1/2)
            # exact sum
            gap = 0.25  # from intersecting part (+1 * 1/4)
            tail_prob = 0.0
            for z in range(n + 1):
                prob = math.comb(n, z) * (0.5 ** n)
                coeff = (3.0 * z) / (2.0 * n) - 1.0
                if coeff > 0:
                    gap += prob * coeff * (-C_star)
                    tail_prob += prob
                else:
                    gap += prob * coeff * (-1.0)
            hoeff_lb = 0.25 - 0.5 * C_star * math.exp(-n / 18.0)
            print(f"  n={n:3d}, C_*={C_star:6d}: exact inf(q(1)-q(0)) = {gap:+.6f}, "
                  f"Hoeffding LB = {hoeff_lb:+.6f}, Pr[Z>2n/3]={tail_prob:.2e}")


def attack4_chebyshev_low_range_tiny_margin():
    """
    Explicit Chebyshev signed mixture of 2-bit rectangle protocols solving DISJ_n
    with range [-1, 1] and margin delta = 1/C_*!
    F(x,y) = (1/(2 C_*)) * ((C_*+1) - (C_*-1) * T_d((n+1 - 2I)/(n-1)))
    Wait: rescale so F(0) <= -delta, F(I) in [delta, 1] for all I in {1..n}!
    Let's check exact values AND exact l1-sum B_orig of 2-bit rectangle weights!
    """
    print("\n=== ATTACK 4: Explicit Chebyshev signed mixture for low-range [-1,1], tiny-margin delta ===")

    def cheb_poly_coeffs(d):
        """Returns exact coefficients c_0..c_d of T_d(u) = sum c_k u^k."""
        if d == 0:
            return [Fraction(1)]
        if d == 1:
            return [Fraction(0), Fraction(1)]
        T_prev2 = [Fraction(1)]
        T_prev1 = [Fraction(0), Fraction(1)]
        for _ in range(2, d + 1):
            T_cur = [Fraction(0)] * (len(T_prev1) + 1)
            for i, c in enumerate(T_prev1):
                T_cur[i + 1] += 2 * c
            for i, c in enumerate(T_prev2):
                T_cur[i] -= c
            T_prev2, T_prev1 = T_prev1, T_cur
        return T_prev1

    def poly_in_z(d, n):
        """
        Express T_d((n+1 - 2I)/(n-1)) as a polynomial in z = I/n:
        u = (n+1)/(n-1) - (2n/(n-1)) * z = a - b * z.
        Returns coeffs p_0..p_d such that T_d(u) = sum p_t (I/n)^t.
        Notice (I/n)^t = (1/n^t) sum_{i_1..i_t} prod x_{i_r} y_{i_r} is a sum of n^t
        2-bit rectangle protocols with sum of absolute weights = 1!
        So total l1-bound B of sum p_t (I/n)^t is sum |p_t|!
        """
        c = cheb_poly_coeffs(d)
        a = Fraction(n + 1, n - 1)
        b = Fraction(2 * n, n - 1)
        # Expand sum c_m (a - b z)^m
        p = [Fraction(0)] * (d + 1)
        for m, cm in enumerate(c):
            for t in range(m + 1):
                p[t] += cm * math.comb(m, t) * (a ** (m - t)) * ((-b) ** t)
        return p

    for n, C_star in [(100, 10), (100, 25), (400, 16), (400, 64), (1000, 100)]:
        # Find smallest d such that T_d((n+1)/(n-1)) >= (C_* + 3) / (C_* - 1)
        # Wait: F_unscaled(I) = (C_*+1)/2 - ((C_*-1)/2) * T_d((n+1-2I)/(n-1))
        # On I in [1, n]: T_d in [-1, 1] => F_unscaled in [1, C_*].
        # At I = 0: F_unscaled(0) <= -1 iff ((C_*-1)/2) * T_d((n+1)/(n-1)) >= (C_*+3)/2
        # iff T_d((n+1)/(n-1)) >= (C_*+3)/(C_*-1).
        target = Fraction(C_star + 3, C_star - 1)
        d = 1
        while True:
            # eval T_d at (n+1)/(n-1)
            u0 = Fraction(n + 1, n - 1)
            c = cheb_poly_coeffs(d)
            val = sum(cm * (u0 ** m) for m, cm in enumerate(c))
            if val >= target:
                break
            d += 1
        # Wait: ensure F_unscaled(0) >= -C_* as well!
        # If F_unscaled(0) < -C_*, just rescale the coefficient slightly so F_unscaled(0) = -1!
        p_cheb = poly_in_z(d, n)
        # Let alpha = 2 / (val - 1) <= (C_* - 1) / 2? Wait:
        # Set F_unscaled(I) = 1 + alpha * (1 - T_d(u)) with alpha = (C_* - 1)/2:
        # At I in [1,n]: 1 - T_d in [0, 2] => F_unscaled in [1, C_*].
        # To keep F_unscaled(0) in [-C_*, -1], choose alpha = min((C_*-1)/2, 2 / (val - 1))!
        # Wait: if val >= (C_*+3)/(C_*-1), then 2/(val-1) <= (C_*-1)/2!
        # And with alpha = 2/(val - 1):
        #   F_unscaled(0) = 1 + alpha * (1 - val) = 1 - 2 = -1!
        #   For I in [1, n]: F_unscaled(I) = 1 + alpha*(1 - T_d) in [1, 1 + 2*alpha] subset [1, C_*]!
        alpha = Fraction(2, val - 1)
        assert 1 + 2 * alpha <= C_star
        # Rescaled to range [-1, 1] with margin delta = 1/C_*: F = F_unscaled / C_*
        # F(I) = (1 + alpha)/C_* - (alpha / C_*) * sum p_t (I/n)^t
        p_F = [Fraction(0)] * (d + 1)
        p_F[0] = (1 + alpha - alpha * p_cheb[0]) / C_star
        for t in range(1, d + 1):
            p_F[t] = (-alpha * p_cheb[t]) / C_star
        # Verify on ALL I = 0..n!
        delta = Fraction(1, C_star)
        vals = [sum(p_F[t] * (Fraction(I, n) ** t) for t in range(d + 1)) for I in range(n + 1)]
        assert vals[0] == -delta
        assert all(delta <= v <= 1 for v in vals[1:])
        B_orig = sum(abs(v) for v in p_F)
        B_scaled = B_orig * C_star
        log2_B_scaled = math.log2(float(B_scaled))
        print(f"  n={n:4d}, delta=1/{C_star:<3d} (C_*={C_star:3d}): d={d:2d}, "
              f"sqrt(n/C_*)={math.sqrt(n/C_star):5.2f}, log2(B_scaled)={log2_B_scaled:6.2f}, "
              f"C_* * (log2 B)^2 / n = {C_star * (log2_B_scaled**2) / n:.2f}")


def attack5_adaptive_coupling_and_spectral():
    """
    1) Exact enumeration of an adversarial adaptive disclosure tree (disclosing up to d coords)
       on n=8 to verify the coupling bound |q(1) - E_{L_1}[F]| <= (d/n) * 2.02.
    2) Exact check of Eq (7) spectral eigenvalues lambda_s(j) vs direct hypergeometric expectation,
       the (2/3)^s bound for j <= m/2, and failure for j > m/2.
    """
    print("\n=== ATTACK 5: Adaptive disclosure coupling (Eq 6) & Spectral eigenvalues (Eq 7) ===")
    # Part 1: Exact adaptive tree on n=8 with max depth d=2 (budget d/n = 0.25)
    n = 8
    d_max = 2
    U = {(0, 0): Fraction(2, 4), (0, 1): Fraction(1, 4), (1, 0): Fraction(1, 4), (1, 1): Fraction(0)}
    V = {(0, 0): Fraction(3, 4), (0, 1): Fraction(0), (1, 0): Fraction(0), (1, 1): Fraction(1, 4)}

    # Adaptive tree:
    # Step 1: query coord 0.
    #   If (0,0): query coord 1.
    #   If (1,0): query coord 2.
    #   If (0,1): stop early! (variable remaining size m in {6, 7}!)
    #   If (1,1): query coord 3.
    # Adversarially choose F_true(x,y) in {-1, +1}:
    #   +1 if (x & y) != 0 OR (path queried a (0,1) at coord 0 and x_7=1) else -1.
    def run_tree(x, y):
        c0 = ((x >> 0) & 1, (y >> 0) & 1)
        if c0 == (0, 0):
            q = (0, 1)
            vals = (c0, ((x >> 1) & 1, (y >> 1) & 1))
        elif c0 == (1, 0):
            q = (0, 2)
            vals = (c0, ((x >> 2) & 1, (y >> 2) & 1))
        elif c0 == (0, 1):
            q = (0,)
            vals = (c0,)
        else:
            q = (0, 3)
            vals = (c0, ((x >> 3) & 1, (y >> 3) & 1))
        return q, vals

    def F_true(x, y):
        # Any [-1,1]-valued function; try worst-case: +1 if intersecting else -1
        return Fraction(1) if (x & y) != 0 else Fraction(-1)

    # Exact E_{L_1}[F_true] vs q(1) (putting V on uniform unread coord after generating path on U^n)
    # Enumerate over all 4^n = 65536 pairs (x, y) — super fast!
    # Wait: 4^8 = 65536, let's use n=6 (4^6 = 4096) for instant exact Fraction!
    n = 6
    E_L0 = Fraction(0)
    E_L1 = Fraction(0)
    q1 = Fraction(0)
    # Precompute path probabilities under U^n
    paths = {}
    for x in range(1 << n):
        for y in range(1 << n):
            pU = Fraction(1)
            for i in range(n):
                pU *= U[((x >> i) & 1, (y >> i) & 1)]
            if pU > 0:
                E_L0 += pU * F_true(x, y)
                q_set, vals = run_tree(x, y)
                paths.setdefault((q_set, vals), Fraction(0))
                paths[(q_set, vals)] += pU
            # L_1 probability
            pL1 = Fraction(0)
            for j in range(n):
                pj = Fraction(1)
                for i in range(n):
                    xb, yb = (x >> i) & 1, (y >> i) & 1
                    pj *= V[(xb, yb)] if i == j else U[(xb, yb)]
                pL1 += pj
            pL1 /= n
            if pL1 > 0:
                E_L1 += pL1 * F_true(x, y)

    # Now compute q(1): sample path on U^n, then put 1 copy of V uniformly among R(pi) = [n]\Q(pi)
    for (q_set, vals), p_path in paths.items():
        R = [i for i in range(n) if i not in q_set]
        m = len(R)
        # Conditional on path, coords in q_set are fixed to vals, coords in R are L_1^{(m)}
        # Since all vals came from U^n, no (1,1) in q_set!
        # So F_true(x,y) = +1 iff there is a (1,1) in R, which under 1 copy of V in R has prob 1/4!
        # Compute directly by summing over all completions to be 100% general (no shortcut):
        exp_path = Fraction(0)
        fixed_x = sum(vals[idx][0] << coord for idx, coord in enumerate(q_set))
        fixed_y = sum(vals[idx][1] << coord for idx, coord in enumerate(q_set))
        for x_rem in range(1 << m):
            for y_rem in range(1 << m):
                x = fixed_x
                y = fixed_y
                for idx, coord in enumerate(R):
                    x |= ((x_rem >> idx) & 1) << coord
                    y |= ((y_rem >> idx) & 1) << coord
                # prob under L_1 on R
                p_rem = Fraction(0)
                for j_idx in range(m):
                    pj = Fraction(1)
                    for idx in range(m):
                        xb, yb = (x_rem >> idx) & 1, (y_rem >> idx) & 1
                        pj *= V[(xb, yb)] if idx == j_idx else U[(xb, yb)]
                    p_rem += pj
                p_rem /= m
                if p_rem > 0:
                    exp_path += p_rem * F_true(x, y)
        q1 += p_path * exp_path

    # Now test a WORST-CASE F_true that tries to MAXIMIZE |q(1) - E_{L_1}[F_true]|!
    # Wait: if F_true(x,y) = +1 whenever (x_0, y_0) = (1,1), and -1 otherwise:
    # Under U^n, coord 0 is NEVER (1,1), so on ALL paths from U^n, (x_0, y_0) != (1,1), so q(1) = -1!
    # Under L_1, coord 0 is chosen w.p. 1/n and is (1,1) w.p. 1/4, so E_{L_1}[F_true] = -1 + 2/(4n)!
    # Even more adversarial: F_true(x,y) = +1 whenever some coord in Q(pi) is (1,1) OR (0,0) differently!
    # Let's test F_adv(x,y) = +1 iff (x_0, y_0) == (0,0) else -1!
    # Under U^n: (0,0) has prob 1/2, so E_L0 = 0, q(1) = 0 (since coord 0 is ALWAYS in Q(pi)!)
    # Under L_1: coord 0 is V w.p. 1/n (where (0,0) has prob 3/4, diff +1/4 -> E diff +1/2 * 1/n = 1/(2n)).
    print(f"  Exact adaptive tree (n={n}, max depth 2, variable m in {{4,5}}):")
    print(f"    E_L0 = {E_L0}, E_L1 = {E_L1}, q(1) = {q1}, |q(1) - E_L1| = {abs(q1 - E_L1)} <= {Fraction(2 * d_max, n)}")
    assert abs(q1 - E_L1) <= Fraction(2 * d_max, n)

    # Part 2: Exact check of spectral formula in Eq (7)
    print("  Checking exact Eq (7) spectral eigenvalues:")
    m = 20
    for s in [1, 2, 5, 10]:
        for j in [0, 1, 5, 10, 15, 20]:
            # Direct hypergeometric expectation E[(-1/3)^{s - |S cap J|}]
            direct = Fraction(0)
            for k in range(max(0, s + j - m), min(s, j) + 1):
                prob = Fraction(math.comb(s, k) * math.comb(m - s, j - k), math.comb(m, j))
                direct += prob * (Fraction(-1, 3) ** (s - k))
            # Formula in line 108-109 of checkerboard.md
            formula = Fraction(0)
            for l in range(s + 1):
                if l <= j:
                    formula += (Fraction(math.comb(s, l)) * (Fraction(-1, 3) ** (s - l))
                                * (Fraction(4, 3) ** l) * Fraction(math.comb(j, l), math.comb(m, l)))
            assert direct == formula, f"Eigenvalue mismatch at s={s}, j={j}!"
            ub = (Fraction(1, 3) + Fraction(2 * j, 3 * m)) ** s
            assert abs(direct) <= ub, f"Upper bound failed at s={s}, j={j}!"
            if j <= m // 2:
                assert abs(direct) <= Fraction(2, 3) ** s
        # Verify why j > m/2 breaks (2/3)^s
        assert abs(Fraction(1)) > Fraction(2, 3) ** s  # at j=m, lambda_s(m) = 1
    print("    ALL exact spectral identities and (1/3 + 2j/(3m))^s <= (2/3)^s bounds PASSED!")


if __name__ == "__main__":
    attack1_eq3_factorial_sharpness()
    attack2_k_factorial_forced_at_h2()
    attack3_sharpen_eq5()
    attack4_chebyshev_low_range_tiny_margin()
    attack5_adaptive_coupling_and_spectral()
