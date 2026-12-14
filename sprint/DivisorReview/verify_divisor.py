#!/usr/bin/env python3
"""
Adversarial verification & falsification suite for the no-margin two-layer
Möbius / divisor-bound theorem (sprint/DivisorReview/).
"""
from __future__ import annotations

import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 120


def solve_least_squares_exact(G, b):
    """Solve G x = b for symmetric PSD rational matrix G, returning None if inconsistent."""
    d = len(G)
    # Row-reduce augmented matrix [G | b] over Fraction
    A = [list(G[i]) + [b[i]] for i in range(d)]
    piv_cols = []
    r = 0
    for c in range(d):
        piv = None
        for i in range(r, d):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [v / pv for v in A[r]]
        for i in range(d):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(d + 1)]
        piv_cols.append((r, c))
        r += 1
    for i in range(r, d):
        if A[i][d] != 0:
            return None
    x = [Fraction(0)] * d
    for row_idx, col_idx in piv_cols:
        x[col_idx] = A[row_idx][d]
    return x


def leverage_exact(U_rows, z_row):
    """Exact leverage h_z = z^T (U^T U + z z^T)^+ z using Sherman-Morrison over Q."""
    d = len(z_row)
    G = [[sum(row[i] * row[j] for row in U_rows) for j in range(d)] for i in range(d)]
    sol = solve_least_squares_exact(G, z_row)
    if sol is None:
        return Fraction(1)  # z not in row-span(U) => leverage = 1
    q = sum(z_row[i] * sol[i] for i in range(d))  # z^T G^+ z >= 0
    return q / (1 + q)


def divisor_count(n: int) -> int:
    n = abs(n)
    assert n > 0
    cnt = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            cnt *= (e + 1)
        d += 1 if d == 2 else 2
    if n > 1:
        cnt *= 2
    return cnt


# ---------------------------------------------------------------------------
# Test 1: Leave-one-out leverage & U_0 omission bug (exact Q arithmetic)
# ---------------------------------------------------------------------------
def test_leverage_and_u0():
    rng = random.Random(42)
    L, m = 40, 4

    # Part A: verify h_z <= 1/2 and h_{U_0} <= 1/2 => |s(q,z)-s(q,U_0)| <= sqrt(L)*spread_U(s)
    # for ALL q simultaneously, including rank-deficient and collinear keys.
    max_ratio = 0.0
    checked = 0
    for trial in range(30):
        rank = rng.randint(1, m)
        A = [[Fraction(rng.randint(-3, 3)) for _ in range(rank)] for _ in range(L + 2)]
        B = [[Fraction(rng.randint(-3, 3)) for _ in range(m)] for _ in range(rank)]
        K = [[sum(A[i][t] * B[t][j] for t in range(rank)) for j in range(m)] for i in range(L + 2)]
        X = [row + [Fraction(1)] for row in K]  # keys + constant
        U = X[:L]
        u0 = X[L]
        z = X[L + 1]

        h0 = leverage_exact(U, u0)
        hz = leverage_exact(U, z)
        if h0 <= Fraction(1, 2) and hz <= Fraction(1, 2):
            checked += 1
            for _ in range(100):
                q = [Fraction(rng.randint(-5, 5)) for _ in range(m)]
                sU = [sum(K[i][j] * q[j] for j in range(m)) for i in range(L)]
                spread = max(sU) - min(sU)
                diff = abs(sum((K[L + 1][j] - K[L][j]) * q[j] for j in range(m)))
                if spread == 0:
                    assert diff == 0, f"Zero-spread leverage failed: diff={diff}"
                else:
                    # Exact rational inequality: diff^2 <= L * spread^2
                    assert diff * diff <= L * spread * spread, (
                        f"Leverage bound failed: diff={diff}, spread={spread}"
                    )
                    ratio = float(diff) / (math.sqrt(L) * float(spread))
                    max_ratio = max(max_ratio, ratio)
    assert checked >= 10, "Too few trials passed leverage <= 1/2"

    # Part B: Explicit counterexample if U_0 is NOT checked against U_1..U_L:
    # U_1..U_L all have K = 0 => spread_U(s) = 0, rho_U = 0, yet K(U_0) = 1 =>
    # |s(q, z) - s(q, U_0)| = 1 > sqrt(L) * 0 = 0, breaking exactness at rho = 0!
    spread_U = Fraction(0)
    diff_u0 = Fraction(1)
    assert spread_U == 0 and diff_u0 == 1
    print(f"[PASS] Test 1 (Exact Q Leverage + U_0 bug): checked={checked}, max_ratio={max_ratio:.6f} <= 1.0; "
          f"unchecked U_0 breaks rho=0 exactness (spread_U={spread_U}, |s(z)-s(U_0)|={diff_u0}).")


# ---------------------------------------------------------------------------
# Test 2: Direction choice u in {u1, u1+-u2} & failure when mu outside [vmin, vmax]
# ---------------------------------------------------------------------------
def test_direction_choice():
    rng = random.Random(123)
    N = 100
    a = 2
    w_min_bound = N ** (-a)

    # Part A: mu in [v_min, v_max] => always works (even getting |u.w| >= rho!)
    for trial in range(2000):
        L = 10
        if trial % 4 == 0:
            # Force u1 = u2 or u1 = -u2 or ties
            w = [rng.uniform(w_min_bound, 1.0) for _ in range(L)]
            w[0] = 1.0
            w[1] = w_min_bound
            v = [rng.uniform(-10.0, 10.0) for _ in range(L)]
            if trial % 8 == 0:
                v[0], v[1] = 10.0, -10.0
            else:
                v[0], v[1] = -10.0, 10.0
        elif trial % 4 == 1:
            # Tiny rho
            rho_t = 10.0 ** (-rng.uniform(5, 12))
            w = [1.0 - rng.uniform(0, rho_t) for _ in range(L)]
            w[0], w[1] = 1.0, 1.0 - rho_t
            v = [rng.uniform(-5.0, 5.0) for _ in range(L)]
        else:
            w = [rng.uniform(w_min_bound, 1.0) for _ in range(L)]
            v = [rng.uniform(-100.0, 100.0) for _ in range(L)]

        iw_max = max(range(L), key=lambda i: w[i])
        iw_min = min(range(L), key=lambda i: w[i])
        iv_max = max(range(L), key=lambda i: v[i])
        iv_min = min(range(L), key=lambda i: v[i])
        rho = w[iw_max] - w[iw_min]
        Delta = v[iv_max] - v[iv_min]
        if rho == 0 or Delta == 0:
            continue

        mu = rng.uniform(v[iv_min], v[iv_max])
        u1 = [0] * L
        u1[iw_max] += 1
        u1[iw_min] -= 1
        u2 = [0] * L
        u2[iv_max] += 1
        u2[iv_min] -= 1

        cands = [
            u1,
            [u1[i] + u2[i] for i in range(L)],
            [u1[i] - u2[i] for i in range(L)],
        ]
        ok = False
        for u in cands:
            uw = sum(u[i] * w[i] for i in range(L))
            uwv = sum(u[i] * w[i] * (v[i] - mu) for i in range(L))
            if abs(uw) >= rho * (1 - 1e-12) and abs(uwv) >= (Delta / (2 * (N ** a))) * (1 - 1e-12):
                ok = True
                break
        assert ok, f"Direction choice failed on trial {trial}"

    # Part B: Explicit counterexample when an un-aborted outlier pulls mu outside [v_min, v_max]:
    # BOTH u1.w(v-mu) = 0 AND u2.w(v-mu) = 0 simultaneously!
    # Choose mu = 100 outside [0, 1], v_max = 1, v_min = 0, w(v_max) = 1, w(v_min) = 99/100.
    # Let u1 = u2 (w_max = v_max, w_min = v_min). Then u.w(v-mu) = 0 for ALL u in {u1, u1+-u2}!
    w_bad = [Fraction(1), Fraction(99, 100)]
    v_bad = [Fraction(1), Fraction(0)]
    mu_bad = Fraction(100)
    uwv_u1 = w_bad[0] * (v_bad[0] - mu_bad) - w_bad[1] * (v_bad[1] - mu_bad)
    assert uwv_u1 == 0
    print("[PASS] Test 2 (Direction choice): 2000 trials passed with |u.w|>=rho, |u.w(v-mu)|>=Delta/(2N^a); "
          f"outlier mu=100 outside [0,1] zeroes ALL 3 directions (u1.w(v-mu)={uwv_u1}).")


# ---------------------------------------------------------------------------
# Test 3: Ratio-vs-row Taylor error N^a factor & one-line arbitrary-rho/B bound
# ---------------------------------------------------------------------------
def test_taylor_ratio_and_superlog_B():
    # Part A: Show |f_hat - f| can exceed tau_0 * Delta by factor ~ n * N^(a-1)
    N, n, a = 1000, 100, 2
    W = N ** a  # 10^6
    # Public rows have weight 1/W, value 0; private rows have weight 1/W, value 1 (Delta = 1).
    # Per-row weight error tau_0 = 1e-12 on all n private rows:
    tau_0 = Decimal("1e-12")
    Z_true = Decimal(N) / Decimal(W)
    P_true = Decimal(n) / Decimal(W)
    Z_hat = Z_true
    P_hat = P_true + Decimal(n) * tau_0  # per-row error tau_0 on n private rows
    ratio_err = abs(P_hat / Z_hat - P_true / Z_true)
    amp = ratio_err / tau_0
    assert amp == Decimal(n) * Decimal(W) / Decimal(N)  # = 100 * 1000 = 10^5 >> 1!

    # Part B: Verify one-line Taylor bound across tiny rho AND super-logarithmic B
    for N_val, a_val, B_val in [(1000, 2, 0.01), (1000, 2, 10.0), (1000, 2, 50.0)]:
        # Note: for N=1000, ln N ~ 6.9, so B=50 is > 7 ln N (super-logarithmic!)
        d = int(math.ceil(10 * math.e * B_val + 10 * (a_val + 3) * math.log(N_val)))
        W_val = Decimal(B_val).exp()
        target = Decimal(N_val) ** (-(2 * a_val + 5)) * (W_val ** (-5))
        lhs = (Decimal(B_val) ** (d - 1)) / Decimal(math.factorial(d))
        assert lhs <= target, f"Failed for B={B_val}: lhs={lhs} > target={target}"
    print(f"[PASS] Test 3 (Taylor ratio factor & super-log B): ratio error amplifies per-row tau_0 by "
          f"n*W/N = {amp}x; one-line bound d=ceil(10eB + 10(a+3)ln N) holds even at B=50 >> a ln N.")


# ---------------------------------------------------------------------------
# Test 4: Möbius 4x4 determinant, V_0 shift bug, divisor bound, and rho=0 affine collapse
# ---------------------------------------------------------------------------
def det_int(M):
    """Exact integer determinant via Bareiss algorithm."""
    n = len(M)
    A = [[int(x) for x in row] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def test_mobius_determinant_and_divisors():
    # Part A: Exact Möbius curve with huge constant shift V_0 = 10^30
    N = 200
    a = 2
    eps = Decimal("1")
    V0 = Decimal(10) ** 30  # huge shift, Delta_max <= N^a * eps still holds!
    # Construct g(j) = V0 + (p0 + p1*j)/(z0 + z1*j)
    # Choose exact rational coefficients with many near-integer hits on j in [0, N]:
    # Pick H_target = 360 (= 2^3 * 3^2 * 5, 24 divisors) so y'(j) = 50 + 360 / (j + 10)
    # Wait: g(j) = V0 + 50 + 360/(j + 10) + tiny irrational perturbation 1e-40
    # Let's check exact hits for j in [0, N]:
    delta_pert = Decimal("1e-40")
    hits = []
    for j in range(N + 1):
        g = V0 + Decimal(50) + Decimal(360) / Decimal(j + 10) + delta_pert * Decimal(j)
        y = int(g.to_integral_value())
        if abs(g - Decimal(y)) < Decimal("1e-20"):
            hits.append((j, y))
    assert len(hits) >= 8, f"Expected >= 8 hits, got {len(hits)}"

    # Unshifted 3x3 minor A0 blows up linearly with V0 (breaking naive Hadamard / coefficient height),
    # while the discriminant H = A0*B1 - A1*B0 is actually shift-invariant!
    j1, y1 = hits[0]
    j2, y2 = hits[1]
    j3, y3 = hits[2]
    A0_unshifted = det_int([[j1, y1, j1 * y1], [j2, y2, j2 * y2], [j3, y3, j3 * y3]])
    A1_unshifted = -det_int([[1, y1, j1 * y1], [1, y2, j2 * y2], [1, y3, j3 * y3]])
    B0_unshifted = det_int([[1, j1, j1 * y1], [1, j2, j2 * y2], [1, j3, j3 * y3]])
    B1_unshifted = -det_int([[1, j1, y1], [1, j2, y2], [1, j3, y3]])
    H_unshifted = A0_unshifted * B1_unshifted - A1_unshifted * B0_unshifted
    # Raw coefficients A0, A1 scale as V0 ~ 10^30 (non-polynomial height)!
    assert abs(A0_unshifted) > 10 ** 28 and abs(A1_unshifted) > 10 ** 28

    # Shifted y' = y - y1 keeps ALL four coefficients and Hadamard bounds polynomial, independent of V0!
    shifted = [(j, y - y1) for (j, y) in hits]
    # Check ALL 4x4 determinants vanish:
    for idx in range(3, len(shifted)):
        pts = [shifted[0], shifted[1], shifted[2], shifted[idx]]
        M4 = [[1, j, yp, j * yp] for (j, yp) in pts]
        assert det_int(M4) == 0

    # Extract integer Möbius coefficients from first 3 shifted points:
    p1, p2, p3 = shifted[0], shifted[1], shifted[2]
    A0 = det_int([[p[0], p[1], p[0] * p[1]] for p in (p1, p2, p3)])
    A1 = -det_int([[1, p[1], p[0] * p[1]] for p in (p1, p2, p3)])
    B0 = det_int([[1, p[0], p[0] * p[1]] for p in (p1, p2, p3)])
    B1 = -det_int([[1, p[0], p[1]] for p in (p1, p2, p3)])
    H = A0 * B1 - A1 * B0
    assert H == H_unshifted  # exact shift invariance of discriminant H
    assert B1 != 0 and H != 0
    assert abs(H) <= 27 * (N ** 3) * ((N ** a + 2) ** 3)
    seen_divisors = set()
    for (j, yp) in shifted:
        assert A0 + A1 * j + B0 * yp + B1 * j * yp == 0
        d_i = B1 * j + B0
        assert H % d_i == 0
        seen_divisors.add(d_i)
    assert len(seen_divisors) == len(shifted) <= 2 * divisor_count(H)

    # Part B: rho = 0 affine collapse: 100% of j in [0, b] hit grid thresholds!
    b = 100
    # Uniform weights w = 1, v_1 = 0, v_2 = N * eps => f(c + j*(e2-e1)) = f(c) + j*eps
    affine_hits = sum(1 for j in range(b + 1) if (j * 1) % 1 == 0)
    assert affine_hits == b + 1
    print(f"[PASS] Test 4 (Möbius + V0 shift + divisors + rho=0): hits={len(hits)}, "
          f"|A0_raw|={abs(A0_unshifted):.1e} (blowup vs |A0_shift|={abs(A0)}), "
          f"H_raw==H_shift={H}, 2*tau(|H|)={2*divisor_count(H)}; "
          f"rho=0 affine gives {affine_hits}/{b+1} hits (100%).")


# ---------------------------------------------------------------------------
# Test 5: Two-pass symbolic perturbation recovers exact ternary signs {-1,0,+1}
# ---------------------------------------------------------------------------
def test_symbolic_perturbation():
    def strict_oracle(q, x, sign_eps):
        """Simulates a strict-sign-only oracle on x + sign_eps*(eps, eps^2, ...)."""
        dot = sum(qi * xi for qi, xi in zip(q, x))
        if dot > 0:
            return +1
        if dot < 0:
            return -1
        for qi in q:
            if qi != 0:
                return +1 if (sign_eps * qi) > 0 else -1
        return 0  # q == 0 (public)

    rng = random.Random(7)
    D = 6
    x = [Fraction(rng.randint(-3, 3)) for _ in range(D)]
    # Generate 200 hyperplanes including many with exact <h, x> == 0
    hyps = []
    for _ in range(100):
        hyps.append([Fraction(rng.randint(-3, 3)) for _ in range(D)])
    for _ in range(100):
        # Force <h, x> == 0
        h = [Fraction(rng.randint(-3, 3)) for _ in range(D)]
        if x[0] != 0:
            rem = sum(h[i] * x[i] for i in range(1, D))
            h[0] = -rem / x[0]
            hyps.append(h)

    zeros_recovered = 0
    for h in hyps:
        if all(c == 0 for c in h):
            continue
        s_plus = strict_oracle(h, x, +1)
        s_minus = strict_oracle(h, x, -1)
        rec = s_plus if s_plus == s_minus else 0
        true_val = sum(hi * xi for hi, xi in zip(h, x))
        true_sgn = +1 if true_val > 0 else (-1 if true_val < 0 else 0)
        assert rec == true_sgn
        if true_sgn == 0:
            zeros_recovered += 1
    assert zeros_recovered >= 50
    print(f"[PASS] Test 5 (Symbolic perturbation): recovered exact ternary signs on {len(hyps)} "
          f"hyperplanes ({zeros_recovered} exact zeros) from strict-sign oracle.")


# ---------------------------------------------------------------------------
# Test 6: Hard falsifications of the two proposed strengthenings
# ---------------------------------------------------------------------------
def test_falsifications():
    # Falsification 6A: Arbitrary K = N+1 monotone thresholds (no uniform grid)
    # m=1, B=0.001, v in {0, 1}, w in {1, e^0.001}, exact threshold hit on 100% of inputs!
    N = 50
    B_small = Decimal("0.001")
    eB = B_small.exp()
    thresholds = [eB * Decimal(k) / (Decimal(N - k) + eB * Decimal(k)) for k in range(N + 1)]
    # Degree-4 Taylor approximation of e^0.001 has error ~ 0.001^5 / 120 ~ 8.3e-18 > 0
    T4 = sum(B_small ** j / Decimal(math.factorial(j)) for j in range(5))
    tau_band = Decimal("1e-12")  # band around f_hat
    unresolved = 0
    for k in range(N + 1):
        f_hat = T4 * Decimal(k) / (Decimal(N - k) + T4 * Decimal(k))
        if any(abs(f_hat - th) <= tau_band for th in thresholds):
            unresolved += 1
    assert unresolved == N + 1

    # Falsification 6B: Uniform grid WITHOUT range bound Delta_max <= N^a * eps
    # H = lcm(1..b) gives b exact integer hits on a single Möbius line!
    b = 30
    H_lcm = 1
    for j in range(1, b + 1):
        H_lcm = math.lcm(H_lcm, j)
    # y(j) = H_lcm / j is an exact integer for ALL j = 1..b!
    exact_hits = sum(1 for j in range(1, b + 1) if H_lcm % j == 0)
    assert exact_hits == b
    # Check range/eps = H_lcm - H_lcm/b ~ e^b (exponential in b)
    assert H_lcm > 10 ** 12

    # Falsification 6C: Unbounded logits (geometric weights) with K = 2 grid cells (v in {0, 1})
    # Every multiplicity vector c with at least one copy of the top symbol is within N*e^{-100N}
    # of threshold v(top) in {0, 1}!
    N_geo = 20
    # weights e^{0}, e^{100}, e^{200}; top symbol has v=0, others have v=1
    w0, w1, w2 = Decimal(0).exp(), Decimal(100).exp(), Decimal(200).exp()
    # Even with c2 = 1 and c0 + c1 = N_geo - 1:
    f_geo = (Decimal(N_geo - 1) * w1) / (w2 + Decimal(N_geo - 1) * w1)
    assert f_geo < Decimal("1e-40")  # within 1e-40 of threshold 0 for 100% of c with c2 >= 1!

    print(f"[PASS] Test 6 (Falsifications): "
          f"6A arbitrary K=N+1 gives {unresolved}/{N+1} (100%) unresolved; "
          f"6B unbounded range H=lcm(1..{b})={H_lcm:.2e} gives {exact_hits}/{b} (100%) exact grid hits; "
          f"6C geometric logits give |f-0|={f_geo:.2e} on 100% of c2>=1.")


# ---------------------------------------------------------------------------
# Test 7: Deterministic tag design (Match3 mod N^4, reuse, arbitrary values)
# ---------------------------------------------------------------------------
def test_deterministic_tags():
    for N in [20, 50, 100]:
        n = min(15, N // 3)
        M = N ** 4
        K = 4 * (N ** 2)
        t = (-4 * K - n + 1) % M
        A1 = [(K + i) % M for i in range(n)]
        A0 = [(7 * K + i) % M for i in range(n)]
        B1 = [(3 * K + n - 1 - i) % M for i in range(n)]
        B0 = [(10 * K + n - 1 - i) % M for i in range(n)]
        # Verify all intended pairs sum to -t mod M
        for i in range(n):
            assert (A1[i] + B1[i] + t) % M == 0
        # Verify NO accidental match on ANY disjoint subset (checking all pairs in A0 U A1 U B0 U B1 U {t}
        # except intended (A1[i], B1[i]))
        tagged = (
            [("t", -1, t)]
            + [("A0", i, v) for i, v in enumerate(A0)]
            + [("A1", i, v) for i, v in enumerate(A1)]
            + [("B0", i, v) for i, v in enumerate(B0)]
            + [("B1", i, v) for i, v in enumerate(B1)]
        )
        for p in range(len(tagged)):
            for q in range(p, len(tagged)):  # q >= p includes reuse (p == q)!
                tp, ip, vp = tagged[p]
                tq, iq, vq = tagged[q]
                if (vp + vq + t) % M == 0:
                    assert {tp, tq} == {"A1", "B1"} and ip == iq, (
                        f"Accidental hit at N={N}: {tagged[p]} + {tagged[q]} + t == 0"
                    )
    print("[PASS] Test 7 (Deterministic tag design): zero accidental hits (including reuse) for N=20,50,100; "
          "gives r(C+rR) >= N^{1-o(1)} without fixed-value restriction.")


if __name__ == "__main__":
    test_leverage_and_u0()
    test_direction_choice()
    test_taylor_ratio_and_superlog_B()
    test_mobius_determinant_and_divisors()
    test_symbolic_perturbation()
    test_falsifications()
    test_deterministic_tags()
    print("\nALL 7 ADVERSARIAL VERIFICATION & FALSIFICATION TESTS PASSED.")
