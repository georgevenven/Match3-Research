#!/usr/bin/env python3
"""
Independent Adversarial Audit & Stress-Test Suite for the PrivateCurve Proof.
Tests all core claims, edge cases, loopholes/counterexamples, and multi-layer lift.
Pure Python stdlib (exact Fractions / high-precision Decimal).
"""

import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations

getcontext().prec = 120


def divisor_count(n: int) -> int:
    n = abs(n)
    if n == 0:
        return 0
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


def det3(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def det4(m):
    total = 0
    for c in range(4):
        sub = [[m[r][j] for j in range(4) if j != c] for r in range(1, 4)]
        sign = 1 if c % 2 == 0 else -1
        total += sign * m[0][c] * det3(sub)
    return total


# ---------------------------------------------------------------------------
# TEST 1: DirectTags embedding with multiplicities & c_t cancellation
# ---------------------------------------------------------------------------
def test_1_direct_tags_multiplicities():
    print("=== TEST 1: DirectTags Embedding with Multiplicities & Index Reuse ===")
    for N, n in [(20, 3), (32, 5), (50, 7)]:
        K = 4 * N * N
        M = N ** 4
        P = n  # t=1, r=n in DirectTags.lean
        b = N // (2 * n + 1) - 1
        assert b >= 1 and (2 * n + 1) * (b + 1) <= N

        def a_val(x_bit, z):
            return (1 if x_bit else 7) * K + z

        def b_val(y_bit, z):
            return (3 if y_bit else 10) * K + P - 1 - z

        q_val = M - 4 * K - P + 1

        rng = random.Random(1000 + N * 10 + n)
        for trial in range(40):
            X = [rng.randint(0, 1) for _ in range(n)]
            Y = [rng.randint(0, 1) for _ in range(n)]
            c = [rng.randint(0, b) for _ in range(2 * n)]
            c_t1 = rng.randint(0, b)
            c_t2 = rng.randint(0, b)

            # Check c_t cancels out when leftover copies are t
            leftover1 = N - sum(1 + ci for ci in c) - (1 + c_t1)
            leftover2 = N - sum(1 + ci for ci in c) - (1 + c_t2)
            assert leftover1 >= 0 and leftover2 >= 0
            mt1 = (1 + c_t1) + leftover1
            mt2 = (1 + c_t2) + leftover2
            assert mt1 == mt2 == N - sum(1 + ci for ci in c) >= 1

            # Build full N-row multiset
            rows = []
            for i in range(n):
                rows.extend([a_val(X[i], i)] * (1 + c[i]))
            for i in range(n):
                rows.extend([b_val(Y[i], i)] * (1 + c[n + i]))
            rows.extend([q_val] * mt1)
            assert len(rows) == N

            # Distinct underlying symbols in [0, N^4)
            uniq = set(rows)
            assert len(uniq) == 2 * n + 1
            assert all(0 <= v < M for v in uniq)

            # Check Match3 with index reuse for target q_val
            has_match = False
            for u in uniq:
                need = (-q_val - u) % M
                if need in uniq:
                    has_match = True
                    # Verify it MUST be (a_i(1), b_i(1)) pair
                    ok = False
                    for i in range(n):
                        if X[i] == 1 and Y[i] == 1:
                            if {u, need} == {a_val(1, i), b_val(1, i)}:
                                ok = True
                    assert ok, f"Spurious match found: {u}, {need}"
            disj_hit = any(X[i] == 1 and Y[i] == 1 for i in range(n))
            assert has_match == disj_hit
    print("PASS: Exact Match3 equivalence with index reuse and c_t cancellation verified.\n")


# ---------------------------------------------------------------------------
# TEST 2: Taylor Remainder Calibration Across All Regimes
# ---------------------------------------------------------------------------
def test_2_taylor_calibration():
    print("=== TEST 2: Taylor Remainder Calibration (B=o(log N), B<=N^-beta, m=O(1) full B) ===")

    # 2a. Verify Lagrange remainder sign and upper bound for odd d and u in [-B, B]
    for d in [1, 3, 5, 7, 11]:
        B = Decimal("2.5")
        eB = B.exp()
        fact = Decimal(math.factorial(d + 1))
        for k in range(-25, 26):
            u = Decimal(k) / Decimal(10)
            Td = sum((Decimal(1) if j == 0 else u ** j) / Decimal(math.factorial(j)) for j in range(d + 1))
            rem = u.exp() - Td
            eq_val = eB * (u ** (d + 1)) / fact
            assert rem >= Decimal("-1e-100"), f"Odd d remainder negative at u={u}: {rem}"
            assert rem <= eq_val + Decimal("1e-100"), f"Remainder exceeded e_q at u={u}"

    # 2b. Show naive d = ceil(e^2 * B) fails at B = log(N)/sqrt(log log N)
    N = 10 ** 12
    a = 2
    lnN = math.log(N)
    B = lnN / math.sqrt(math.log(lnN))  # ~ 15.2
    d_naive = int(math.ceil(math.e ** 2 * B)) | 1
    log_rem_naive = B + (d_naive + 1) * math.log(B) - math.lgamma(d_naive + 2)
    target = -20 * (a + 2) * lnN
    assert log_rem_naive > target, "Expected naive d=e^2*B to fail reaching N^{-20(a+2)}"
    print(f"  Confirmed naive d=e^2*B ({d_naive}) gives log(rem)={log_rem_naive:.1f} > target {target:.1f} (FAILS).")

    # 2c. Verify calibrated d = max(ceil(e^2*B), ceil(25(a+2)lnN / ln(lnN/(B+1)))) works for ALL B_q in (0, B]
    for N_exp in [12, 30, 100]:
        lnN_val = N_exp * math.log(10)
        for eps_factor in [0.05, 0.01, 0.001]:
            B_val = eps_factor * lnN_val
            denom = math.log(lnN_val / (B_val + 1.0))
            d_cal = max(int(math.ceil(math.e ** 2 * B_val)), int(math.ceil(25 * (a + 2) * lnN_val / denom)))
            if d_cal % 2 == 0:
                d_cal += 1
            for Bq in [1e-12, 1e-4, 0.5, 1.0, B_val]:
                if Bq > B_val:
                    continue
                rho = -math.expm1(-Bq)
                log_eq = B_val + (d_cal + 1) * math.log(Bq) - math.lgamma(d_cal + 2)
                log_rhs = math.log(rho) - 20 * (a + 2) * lnN_val
                assert log_eq <= log_rhs, f"Calibrated d failed at Bq={Bq}"
    print("  Confirmed calibrated d=o(log N) satisfies e_q <= rho*N^{-20(a+2)} uniformly for all B_q in (0, B].")

    # 2d. Verify B <= N^{-beta} tightened d = ceil((2a+3)/beta) vs prompt's 20(a+2)/beta
    a_val = 2.0
    beta = 0.25
    d_tight = int(math.ceil((2 * a_val + 3) / beta))
    if d_tight % 2 == 0:
        d_tight += 1
    d_prompt = int(math.ceil(20 * (a_val + 2) / beta))
    if d_prompt % 2 == 0:
        d_prompt += 1
    assert d_tight < d_prompt // 5
    # Verify tightened d suffices for 4x4 det error < 1 at N=10^6
    N_test = 10 ** 6
    B_small = N_test ** (-beta)
    # eta_max <= 2 * e^B * rho * B^d / (d+1)!
    log_eta_over_rho = math.log(2) + B_small + d_tight * math.log(B_small) - math.lgamma(d_tight + 2)
    # Need 100 * N^{2+2a} * e^B * eta_max / rho < 1 (and noncollinearity)
    log_det_err = math.log(100) + (2 + 2 * a_val) * math.log(N_test) + B_small + log_eta_over_rho
    assert log_det_err < -5.0, f"Tightened d failed det bound: {log_det_err}"
    print(f"  Confirmed B<=N^-beta tightened odd d={d_tight} (vs prompt d={d_prompt}) achieves log(det_err)={log_det_err:.1f} << 0.")

    # 2e. Verify m=O(1) at FULL B = a * log N gives R = polylog(N)
    a_full = 3.0
    m_const = 4
    N_big = 10 ** 40
    lnN_big = math.log(N_big)
    B_full = a_full * lnN_big
    # Need (d+1)*ln((d+1)/(e*B_full)) >= (21*a_full + 40)*lnN_big
    d_full = int(math.ceil(25 * a_full * lnN_big)) | 1
    while (d_full + 1) * math.log((d_full + 1) / (math.e * B_full)) < (21 * a_full + 40) * lnN_big:
        d_full += 2
    R_full = math.comb(m_const + d_full + 1, m_const)
    assert R_full < N_big ** 0.5 and d_full < 50 * a_full * lnN_big
    print(f"  Confirmed m={m_const} at FULL B={a_full}*log(N) gives d={d_full} ({d_full/lnN_big:.1f}*lnN), R={R_full:.2e} << N^0.5={N_big**0.5:.2e}.")
    print("PASS: All Taylor calibration regimes verified.\n")


# ---------------------------------------------------------------------------
# TEST 3: Bracket Validity, Exact Ties, rho=0, Delta=0, Sub-mesh Delta
# ---------------------------------------------------------------------------
def test_3_brackets_and_edge_cases():
    print("=== TEST 3: Bracket Validity, Ties, rho=0, Delta=0, Sub-mesh Delta ===")
    rng = random.Random(42)
    N = 100
    a = 1
    eps = Decimal("0.01")
    B = Decimal("0.1")
    d = 25  # odd, huge precision
    fact = Decimal(math.factorial(d + 1))
    eB = B.exp()

    def eval_brackets(logits, vals, mults, s0, vt, theta):
        F_true = Decimal(0)
        F_hat = Decimal(0)
        E_err = Decimal(0)
        Z = Decimal(0)
        for s, v, m in zip(logits, vals, mults):
            u = s - s0
            w = u.exp()
            Td = sum((Decimal(1) if j == 0 else u ** j) / Decimal(math.factorial(j)) for j in range(d + 1))
            eq = eB * (u ** (d + 1)) / fact
            Z += Decimal(m) * w
            F_true += Decimal(m) * w * (v - theta)
            F_hat += Decimal(m) * Td * (v - theta)
            E_err += Decimal(m) * eq * (abs(v - vt) + abs(vt - theta))
        return F_true, F_hat - E_err, F_hat + E_err, Z

    # 3a. rho = 0 exactness (all logits equal)
    logits = [Decimal("1.2345")] * 5
    vals = [Decimal("0.00"), Decimal("0.01"), Decimal("0.05"), Decimal("0.10"), Decimal("0.20")]
    mults = [10, 20, 30, 15, 25]
    mu_exact = sum(Decimal(m) * v for m, v in zip(mults, vals)) / Decimal(sum(mults))
    for k in range(-5, 30):
        th = Decimal(k) * eps
        Ft, Lm, Lp, Z = eval_brackets(logits, vals, mults, logits[0], vals[0], th)
        assert Lm == Ft == Lp
        amb = (Lm < 0) and (Lp >= 0)
        assert not amb
    # Specifically test exact tie theta == mu_exact
    Ft, Lm, Lp, Z = eval_brackets(logits, vals, mults, logits[0], vals[0], mu_exact)
    assert Ft == 0 and Lm == 0 and Lp == 0
    assert not ((Lm < 0) and (Lp >= 0)), "Exact tie Lm=0 must be resolved as >=0!"

    # 3b. Delta = 0 with HUGE inactive candidate range (theta far from v(t))
    logits = [Decimal("0.0"), Decimal("0.03"), Decimal("-0.04"), Decimal("0.05"), Decimal("-0.02")]
    vt = Decimal("0.07")  # exact grid point 7*eps
    vals = [vt] * 5
    for k in [-1000, -1, 6, 7, 8, 1000]:
        th = Decimal(k) * eps
        Ft, Lm, Lp, Z = eval_brackets(logits, vals, mults, logits[0], vt, th)
        assert Lm <= Ft <= Lp
        amb = (Lm < 0) and (Lp >= 0)
        assert not amb, f"Delta=0 must never be ambiguous (failed at k={k})"
        if k == 7:
            assert Lm == 0 and Lp == 0 and Ft == 0

    # 3c. Generic random cases: check bracket soundness & <= 1 ambiguous cut
    for _ in range(30):
        logits = [Decimal(rng.uniform(-0.05, 0.05)) for _ in range(5)]
        vals = [Decimal(rng.uniform(0.0, 1.0)) for _ in range(5)]
        amb_ks = []
        for k in range(-2, 103):
            th = Decimal(k) * eps
            Ft, Lm, Lp, Z = eval_brackets(logits, vals, mults, logits[0], vals[0], th)
            assert Lm <= Ft + Decimal("1e-90") and Ft <= Lp + Decimal("1e-90")
            if Lm < 0 and Lp >= 0:
                amb_ks.append(k)
                mu = Ft / Z + th
                Delta = max(vals) - min(vals)
                w_list = [(s - max(logits)).exp() for s in logits]
                rho = Decimal(1) - min(w_list)
                assert abs(mu - th) <= rho * Delta * Decimal(10) ** (-20)
        assert len(amb_ks) <= 1, f"More than 1 ambiguous cut: {amb_ks}"

    print("PASS: Bracket soundness, exact ties, rho=0, Delta=0, and <=1 ambiguous cut verified.\n")


# ---------------------------------------------------------------------------
# TEST 4: Direction Vectors (2-dir sharpening & t-anchored O(n^2) dirs)
# ---------------------------------------------------------------------------
def test_4_directions_and_line_counts():
    print("=== TEST 4: Direction Vectors (Prompt 3-dir, Sharp 2-dir, t-Anchored O(n^2)) & Line Counts ===")
    rng = random.Random(777)

    # Test 5000 adversarial & random configurations including edge cases (u1=+-u2, t extremal, tiny rho/Delta)
    for trial in range(5000):
        S = rng.randint(2, 12)
        Na = 10.0
        if trial < 50:
            # Edge cases: only 2 distinct weights/values, t is max/min
            w = [rng.choice([1.0 / Na, 1.0]) for _ in range(S)]
            v = [rng.choice([0.0, 1.0]) for _ in range(S)]
            if max(w) == min(w):
                w[0], w[-1] = 1.0, 1.0 / Na
            if max(v) == min(v):
                v[0], v[-1] = 0.0, 1.0
        else:
            w = [rng.uniform(1.0 / Na, 1.0) for _ in range(S)]
            wmax = max(w)
            w = [wi / wmax for wi in w]
            v = [rng.uniform(-100.0, 100.0) for _ in range(S)]
        rho = max(w) - min(w)
        Delta = max(v) - min(v)
        if rho == 0 or Delta == 0:
            continue

        iw_max = max(range(S), key=lambda i: w[i])
        iw_min = min(range(S), key=lambda i: w[i])
        iv_max = max(range(S), key=lambda i: v[i])
        iv_min = min(range(S), key=lambda i: v[i])

        def e_vec(idx):
            vec = [0] * S
            vec[idx] = 1
            return vec

        u1 = [a - b for a, b in zip(e_vec(iw_max), e_vec(iw_min))]
        u2 = [a - b for a, b in zip(e_vec(iv_max), e_vec(iv_min))]
        u2_dot_w = sum(ui * wi for ui, wi in zip(u2, w))
        sigma = 1 if u2_dot_w >= 0 else -1
        u_pair = [u1, [a + sigma * b for a, b in zip(u1, u2)]]

        # Also test t-anchored directions (t = slot S-1)
        t_idx = S - 1
        # Pick i1 != t with |w[i1] - w[t]| >= rho/2
        i1 = iw_max if abs(w[iw_max] - w[t_idx]) >= abs(w[iw_min] - w[t_idx]) else iw_min
        assert i1 != t_idx
        u1_t = [a - b for a, b in zip(e_vec(i1), e_vec(t_idx))]

        for _ in range(5):
            mu = rng.uniform(min(v), max(v))
            # Check 2-direction sharpening: |u.w| >= rho and |u.[w(v-mu)]| >= Delta/(2 Na)
            ok_2dir = False
            for u in u_pair:
                uw = abs(sum(ui * wi for ui, wi in zip(u, w)))
                uwv = abs(sum(ui * wi * (vi - mu) for ui, wi, vi in zip(u, w, v)))
                if uw >= rho - 1e-12 and uwv >= Delta / (2.0 * Na) - 1e-12:
                    ok_2dir = True
                    break
            assert ok_2dir, f"2-dir failed at trial {trial}"

            # Check t-anchored 2-direction: |u'.w| >= rho/2 and |u'.[w(v-mu)]| >= Delta/(4 Na)
            a_max = w[iv_max] * (v[iv_max] - mu) - w[t_idx] * (v[t_idx] - mu)
            a_min = w[iv_min] * (v[iv_min] - mu) - w[t_idx] * (v[t_idx] - mu)
            i2 = iv_max if abs(a_max) >= abs(a_min) else iv_min
            assert i2 != t_idx
            u2_t = [a - b for a, b in zip(e_vec(i2), e_vec(t_idx))]
            w1t = sum(ui * wi for ui, wi in zip(u1_t, w))
            w2t = sum(ui * wi for ui, wi in zip(u2_t, w))
            sig_t = 1 if w1t * w2t >= 0 else -1
            u_t_pair = [u1_t, [a + sig_t * b for a, b in zip(u1_t, u2_t)]]
            ok_t = False
            for u in u_t_pair:
                uw = abs(sum(ui * wi for ui, wi in zip(u, w)))
                uwv = abs(sum(ui * wi * (vi - mu) for ui, wi, vi in zip(u, w, v)))
                assert sum(abs(x) for x in u[:-1]) <= 2  # L1 norm on 2n private coords <= 2!
                if uw >= rho / 2.0 - 1e-12 and uwv >= Delta / (4.0 * Na) - 1e-12:
                    ok_t = True
                    break
            assert ok_t, f"t-anchored dir failed at trial {trial}"

    # Verify exact line count bound <= ||u_tilde||_1 * (b+1)^{d-1}
    b = 5
    dim = 4
    box = [(x0, x1, x2, x3) for x0 in range(b + 1) for x1 in range(b + 1) for x2 in range(b + 1) for x3 in range(b + 1)]
    box_set = set(box)
    for u_tilde in [(1, -1, 0, 0), (1, 1, -1, -1), (2, -1, -1, 0), (1, 0, 0, 0), (-1, -1, 0, 0), (2, 0, 0, 0)]:
        # Count distinct lines = number of minimal points c with c - u_tilde not in box
        starts = [c for c in box if tuple(ci - ui for ci, ui in zip(c, u_tilde)) not in box_set]
        l1 = sum(abs(x) for x in u_tilde)
        assert len(starts) <= l1 * (b + 1) ** (dim - 1)
    print("PASS: 5000 configs verified for 2-dir sharpening, t-anchored O(n^2) dirs, and exact line counts.\n")


# ---------------------------------------------------------------------------
# TEST 5: Mobius Divided Differences, 4x4 Int Det Stability, Shift, Divisor Bound
# ---------------------------------------------------------------------------
def test_5_mobius_determinant_and_divisor():
    print("=== TEST 5: Mobius Divided Differences, 4x4 Int Det, Shift Necessity, Divisor Bound ===")

    # 5a. Exact algebraic identity M = A1*A2 - A0*A3 = +- prod(ja-jb)*prod(ya-yb)
    rng = random.Random(2026)
    for _ in range(100):
        js = sorted(rng.sample(range(0, 200), 3))
        ys = rng.sample(range(-100, 100), 3)
        j1, j2, j3 = js
        y1, y2, y3 = ys
        # Cofactors of row 4 in det([1, j, y, j*y])
        A0 = -det3([[j1, y1, j1 * y1], [j2, y2, j2 * y2], [j3, y3, j3 * y3]])
        A1 = det3([[1, y1, j1 * y1], [1, y2, j2 * y2], [1, y3, j3 * y3]])
        A2 = -det3([[1, j1, j1 * y1], [1, j2, j2 * y2], [1, j3, j3 * y3]])
        A3 = det3([[1, j1, y1], [1, j2, y2], [1, j3, y3]])
        M_val = A1 * A2 - A0 * A3
        prod_val = (j1 - j2) * (j2 - j3) * (j3 - j1) * (y1 - y2) * (y2 - y3) * (y3 - y1)
        assert abs(M_val) == abs(prod_val) and M_val != 0
        # Check hyperbola factorization on all 3 points
        for ji, yi in zip(js, ys):
            assert A0 + A1 * ji + A2 * yi + A3 * ji * yi == 0
            assert (A3 * ji + A2) * (A3 * yi + A1) == M_val

    # 5b. Construct an adversarial rational Mobius curve hitting many exact grid points
    # Use f(j) = shift*eps + eps * (p0 + p1*j) / (z0 + z1*j) with M = 720 (30 divisors)
    # (z0 + z1*j)*(y - y_inf) = M_base, take z1 = 1, z0 = 100, y_inf = 50, M_base = 720
    # So y(j) = 50 + 720 / (100 + j)
    z0, z1 = 100, 1
    y_inf, M_base = 50, 720
    shift_huge = 10 ** 30  # huge value offset!
    eps = Fraction(1, 1000)

    def f_true_frac(j):
        return (shift_huge + y_inf) * eps + eps * Fraction(M_base, z0 + z1 * j)

    # Exact integer hits for j in [0, 700]
    hits = []
    for j in range(0, 700):
        if M_base % (z0 + z1 * j) == 0:
            y = y_inf + M_base // (z0 + z1 * j)
            hits.append((j, y))
    assert len(hits) >= 6, f"Expected >=6 hits, got {len(hits)}"

    # Add non-affine tiny perturbation eta_j ~ 10^-25 to f_true/eps:
    # Verify exact shift-invariance of det4, A3, M AND that Hadamard bound requires shift!
    eta = Decimal("1e-25")
    pert_coeffs = [Decimal(1), Decimal(-2), Decimal(3), Decimal(-1)]
    j_pts = [h[0] for h in hits[:4]]
    y_pts = [h[1] for h in hits[:4]]
    M_int = [[1, j, y, j * y] for j, y in zip(j_pts, y_pts)]
    assert det4(M_int) == 0
    M_pert_shifted = [
        [Decimal(1), Decimal(j), Decimal(y) + eta * pc, Decimal(j) * (Decimal(y) + eta * pc)]
        for pc, (j, y) in zip(pert_coeffs, zip(j_pts, y_pts))
    ]
    d_shifted = abs(det4(M_pert_shifted))
    assert Decimal("0") < d_shifted < Decimal("1e-15"), f"Unexpected shifted det perturbation: {d_shifted}"

    M_pert_unshifted = [
        [
            Decimal(1),
            Decimal(j),
            Decimal(shift_huge + y) + eta * pc,
            Decimal(j) * (Decimal(shift_huge + y) + eta * pc),
        ]
        for pc, (j, y) in zip(pert_coeffs, zip(j_pts, y_pts))
    ]
    d_unshifted = abs(det4(M_pert_unshifted))
    # Determinant itself is shift-invariant (Col3 += S*Col1, Col4 += S*Col2), while naive unshifted Hadamard blows up!
    assert abs(d_unshifted - d_shifted) < Decimal("1e-40")
    hadamard_shifted = 48 * Decimal(max(j_pts)) ** 2 * Decimal(max(abs(y) for y in y_pts)) * (3 * eta)
    hadamard_unshifted = 48 * Decimal(max(j_pts)) ** 2 * Decimal(shift_huge) * (3 * eta)
    assert hadamard_shifted < Decimal("1e-15") and hadamard_unshifted > Decimal("1e5")
    print(f"  Confirmed det4 is shift-invariant ({d_shifted:.2e}); Hadamard bound: shifted={hadamard_shifted:.2e} (<1) vs unshifted={hadamard_unshifted:.2e} (blows up).")

    # Verify divisor bound holds for ALL hits
    j1, j2, j3 = j_pts[:3]
    y1, y2, y3 = y_pts[:3]
    A0 = -det3([[j1, y1, j1 * y1], [j2, y2, j2 * y2], [j3, y3, j3 * y3]])
    A1 = det3([[1, y1, j1 * y1], [1, y2, j2 * y2], [1, y3, j3 * y3]])
    A2 = -det3([[1, j1, j1 * y1], [1, j2, j2 * y2], [1, j3, j3 * y3]])
    A3 = det3([[1, j1, y1], [1, j2, y2], [1, j3, y3]])
    M_det = A1 * A2 - A0 * A3
    assert len(hits) <= 2 * divisor_count(M_det)
    print(f"  Confirmed {len(hits)} Mobius lattice hits <= 2*tau(|M|)={2*divisor_count(M_det)} (|M|={abs(M_det)}).")

    # 5c. Verify exact divided difference identities on Mobius function
    P0, P1, Z0, Z1 = Fraction(7), Fraction(13), Fraction(50), Fraction(3)
    Df = P1 * Z0 - P0 * Z1
    f_mob = lambda j: (P0 + j * P1) / (Z0 + j * Z1)
    Z_mob = lambda j: Z0 + j * Z1
    for j1, j2, j3 in combinations([0, 2, 5, 11, 20], 3):
        dd1 = (f_mob(j2) - f_mob(j1)) / (j2 - j1)
        assert dd1 == Df / (Z_mob(j1) * Z_mob(j2))
        dd1_23 = (f_mob(j3) - f_mob(j2)) / (j3 - j2)
        dd2 = (dd1_23 - dd1) / (j3 - j1)
        assert dd2 == -Df * Z1 / (Z_mob(j1) * Z_mob(j2) * Z_mob(j3))
    print("PASS: Exact Mobius divided differences, shift stability, and divisor bound verified.\n")


# ---------------------------------------------------------------------------
# TEST 6: Loophole Counterexamples & Sharpness Boundaries
# ---------------------------------------------------------------------------
def test_6_loophole_counterexamples():
    print("=== TEST 6: Loophole Counterexamples & Sharpness Boundaries ===")

    # 6a. Inactive candidate twin-score blowup if B only holds on hard-distribution active queries
    B_active = 0.05
    d = 11  # odd
    fact = math.factorial(d + 1)
    # Inactive q = a_i^{1-x_i} has score s(q, a_i^{x_i}) - s(q, t) = 50.0 >> B_active
    s_twin = 50.0
    e_q_twin = math.exp(B_active) * (s_twin ** (d + 1)) / fact
    assert e_q_twin > 1e10, f"Expected massive remainder blowup on inactive twin: {e_q_twin}"
    print(f"  [Loophole 6a] Inactive twin logit=50 blows up e_q={e_q_twin:.2e} => global B (all valid N-row inputs) is required.")

    # 6b. Non-uniform monotone grid achieves 100% (b+1) ambiguous hits on ONE Mobius line
    b = 200
    Z0, Z1, P0, P1 = 1000.0, 1.0, 0.0, 5.0
    f_line = [(P0 + j * P1) / (Z0 + j * Z1) for j in range(b + 1)]
    # Strictly monotone => use f_line itself as the K=b+1 non-uniform monotone grid thresholds!
    assert all(f_line[j] < f_line[j + 1] for j in range(b))
    hits_nonunif = sum(1 for j in range(b + 1) if min(abs(f_line[j] - th) for th in f_line) == 0)
    assert hits_nonunif == b + 1
    print(f"  [Loophole 6b] Non-uniform monotone grid (K={b+1}) achieves {hits_nonunif}/{b+1} (100%) hits on one Mobius line.")

    # 6c. Super-constant a = Omega(log log N): divisor bound tau(M) explodes past N^{Omega(1)}
    # Primorial P_k = prod_{i=1}^k p_i has tau(P_k) = 2^k and ln(P_k) ~ p_k ~ k ln k
    primes = []
    cand = 2
    while len(primes) < 400:
        if all(cand % p != 0 for p in primes if p * p <= cand):
            primes.append(cand)
        cand += 1
    # Pick N = 10^100 => ln N = 230.26, ln ln N = 5.44
    lnN = 100 * math.log(10)
    lnlnN = math.log(lnN)
    # Take k = 250 primes: ln(P_k) ~ sum log p_i, tau = 2^250
    k = 250
    ln_Pk = sum(math.log(p) for p in primes[:k])
    a_eff = (ln_Pk / lnN - 3.0) / 3.0  # so P_k ~ N^{3a+3}
    logN_tau = (k * math.log(2)) / lnN  # tau = N^{logN_tau}
    assert a_eff < 2.0 * lnlnN and logN_tau > 0.75
    print(f"  [Loophole 6c] At a={a_eff:.2f} (~{a_eff/lnlnN:.2f}*log log N), primorial M<=N^(3a+3) has tau(M)=N^{logN_tau:.3f} (breaks N^o(1)!).")

    # 6d. Tie-preserving +-eta_min perturbation on strict halfspaces
    # Construct finite set of vectors w(x,y) and hyperplanes a with exact zeros
    ws = [(1, -1), (2, -2), (1, 0), (0, 1)]
    hs = [(1, 1), (1, 2), (2, -1)]
    nonzeros = [abs(h[0] * w[0] + h[1] * w[1]) for h in hs for w in ws if h[0] * w[0] + h[1] * w[1] != 0]
    eta_min = Fraction(min(nonzeros), 2)
    for h in hs:
        for w in ws:
            val = h[0] * w[0] + h[1] * w[1]
            s_plus = val + eta_min
            s_minus = val - eta_min
            assert s_plus != 0 and s_minus != 0
            rec_sign = 1 if s_minus > 0 else (-1 if s_plus < 0 else 0)
            true_sign = 1 if val > 0 else (-1 if val < 0 else 0)
            assert rec_sign == true_sign
    print("  [Fix 6d] +-eta_min hyperplane doubling recovers exact 3-way signs with zero ties.")
    print("PASS: All loophole counterexamples and fixes verified.\n")


# ---------------------------------------------------------------------------
# TEST 7: Multi-Layer Lift (L=3) & K_1 >= b Barrier
# ---------------------------------------------------------------------------
def test_7_multilayer_lift_and_barrier():
    print("=== TEST 7: Multi-Layer Lift (L=3 Piecewise-Constant Mobius) & K_1 >= b Barrier ===")
    rng = random.Random(314159)

    # 7a. Verify sharp Layer-1 variation bound |f^(1)(j2)-f^(1)(j1)| <= 2*e^B1*Delta_1 / n
    # and piecewise-constant interval count P_1 <= 1 + (2n+1)*r1*(1 + 2*e^B1*K1/n)
    n = 10
    S = 2 * n + 1
    N = 1000
    b = (N - 1) // (2 * n) - 1  # 48
    r1 = 3
    B1 = 0.2
    K1 = 8  # small number of Layer-1 grid levels
    eps1 = 1.0 / K1

    # Random Layer-1 weights (normalized in [e^-B1, 1]) and values in [0, 1] for each (row, coord)
    w1 = [[math.exp(-rng.uniform(0, B1)) for _ in range(S)] for _ in range(S)]
    v1 = [[rng.uniform(0.0, 1.0) for _ in range(S)] for _ in range(r1)]

    # Base count c0 in [0, b]^{2n}, direction u = e_0 - e_t (so c[0] increases by j, m_t decreases by j)
    c0 = [rng.randint(0, b) for _ in range(2 * n)]
    c0[0] = 0  # full line j = 0..b
    j_range = list(range(b + 1))

    # Track Layer-1 outputs H1(j) across all S rows and r1 coords along the line
    H1_seq = []
    max_span_obs = 0.0
    for j in j_range:
        m = [1 + ci for ci in c0]
        m[0] += j
        mt = N - sum(m)
        assert mt >= 1
        mults = m + [mt]
        prof = []
        for q_idx in range(S):
            Z = sum(mults[z] * w1[q_idx][z] for z in range(S))
            for coord in range(r1):
                P = sum(mults[z] * w1[q_idx][z] * v1[coord][z] for z in range(S))
                f_val = P / Z
                prof.append(math.floor(f_val / eps1))
        H1_seq.append(tuple(prof))

    # Check exact variation bound per (q_idx, coord)
    for q_idx in range(S):
        for coord in range(r1):
            vals_line = []
            for j in j_range:
                m = [1 + ci for ci in c0]
                m[0] += j
                mults = m + [N - sum(m)]
                Z = sum(mults[z] * w1[q_idx][z] for z in range(S))
                P = sum(mults[z] * w1[q_idx][z] * v1[coord][z] for z in range(S))
                vals_line.append(P / Z)
            span = max(vals_line) - min(vals_line)
            max_span_obs = max(max_span_obs, span)
            # |u_tilde|_1 = 1, ||u||_1 = 2 here => bound is 2*b*e^B1*Delta / N <= e^B1 * Delta / n
            Delta_c = max(v1[coord]) - min(v1[coord])
            assert span <= 2.0 * math.exp(B1) * Delta_c / n + 1e-12

    # Count contiguous constant intervals of H1_seq
    intervals = 1 + sum(1 for j in range(len(H1_seq) - 1) if H1_seq[j] != H1_seq[j + 1])
    bound_P1 = 1 + S * r1 * (1 + int(2.0 * math.exp(B1) * K1 / n))
    assert intervals <= bound_P1
    print(f"  [Lift 7a] Line length b+1={b+1}: H^(1)(j) had {intervals} constant intervals <= bound {bound_P1} (max span={max_span_obs:.4f}).")

    # 7b. Verify K_1 >= b barrier: when K_1 is large enough that H^(1)(t; j) is injective in j,
    # an arbitrary post-L1 MLP can make Layer 2 hit eps_2 * Z at 100% of points j = 0..b!
    K1_big = 20 * N  # polynomial K_1 = O(N)
    eps1_big = 1.0 / K1_big
    # Pick w1[t] so f^(1)_t(j) is strictly increasing with step > eps1_big
    w1_t = [1.0] * S
    v1_t = [1.0] + [0.0] * (S - 1)  # f^(1)_t(j) = (1 + c0[0] + j) / N, step = 1/N = 20*eps1_big!
    h1_t_vals = [math.floor(((1 + c0[0] + j) / N) / eps1_big) for j in j_range]
    assert len(set(h1_t_vals)) == len(j_range), "H^(1)(t; j) should be injective on j=0..b!"
    # Now an arbitrary row-wise MLP maps h1_t_vals[j] -> v2_t(j) so Layer-2 mean lands EXACTLY on eps2*Z!
    eps2 = 0.01
    # Suppose Layer-2 weights are uniform 1, all other slots have v2 = 0.12345, and target t chooses v2_t(j)
    # to force total Layer-2 mean f^(2)(j) = 0.12 (exact multiple of eps2) for EVERY j!
    v2_other = 0.12345
    target_grid = 0.12
    hits_L2 = 0
    for j in j_range:
        m = [1 + ci for ci in c0]
        m[0] += j
        mt = N - sum(m)
        # Solve: ((N - mt)*v2_other + mt*v2_t) / N = target_grid
        v2_t = (N * target_grid - (N - mt) * v2_other) / mt
        f2 = ((N - mt) * v2_other + mt * v2_t) / N
        if abs(f2 - target_grid) < 1e-12:
            hits_L2 += 1
    assert hits_L2 == len(j_range)
    print(f"  [Barrier 7b] At K_1=20N, H^(1)(t;j) is injective on all {len(j_range)} steps, allowing post-L1 MLP to force {hits_L2}/{len(j_range)} (100%) L2 grid hits!")
    print("PASS: Multi-layer lift and K_1 >= b barrier verified.\n")


if __name__ == "__main__":
    test_1_direct_tags_multiplicities()
    test_2_taylor_calibration()
    test_3_brackets_and_edge_cases()
    test_4_directions_and_line_counts()
    test_5_mobius_determinant_and_divisor()
    test_6_loophole_counterexamples()
    test_7_multilayer_lift_and_barrier()
    print("ALL PRIVATECURVE AUDIT TESTS PASSED.")
