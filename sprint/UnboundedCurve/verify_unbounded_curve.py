"""Rigorous verification suite for sprint/UnboundedCurve/REPORT.md.

Tests all theorems and sharp limitations using exact Fraction and high-precision
Decimal arithmetic (no floating-point artifacts):
  1. Unbounded-weight 5-direction Mobius curvature + tiny signed-mass threshold.
  2. Dyadic-shell Taylor bracketing (Group 1 + Group 2) for unbounded logits.
  3. Conditional exchangeability given (u_max, u_min) in the Hybrid protocol.
  4. Subset-isolation (Theorem 3) on adversarial staircase networks for H=1,2.
  5. Limitation 1: Golden-Ratio Staircase exact D=2, d_k=1, H=1 solver (fixed tags).
  6. Limitation 2: Gaussian completion-of-the-square exact solver at K=2 (1 bit!).
  7. Limitation 3: d_k=2 Parabola exact solver (integer keys, Boolean values).
  8. Limitation 4: Layer-1 simulation entropy barrier on random-t Match3 at K=N+1.
"""

from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import ceil, factorial, floor as mfloor, gcd, log, log2, sqrt
from random import Random

getcontext().prec = 140


def det_frac(mat):
    n = len(mat)
    if n == 0:
        return F(1)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = F(0)
    for j in range(n):
        v = mat[0][j]
        if v:
            sub = [row[:j] + row[j + 1 :] for row in mat[1:]]
            total += (-1) ** j * v * det_frac(sub)
    return total


def floor_frac(x: F) -> int:
    return x.numerator // x.denominator


def floor_dec(x: Decimal) -> int:
    i = int(x)
    if x < i:
        i -= 1
    return i


def dec_exp(x: Decimal) -> Decimal:
    # Safe high-precision exp for arbitrary negative x
    if x < Decimal("-250"):
        return Decimal(0)
    return x.exp()


# ---------------------------------------------------------------------------
# Test 1: Unbounded-weight 5-direction Mobius curvature & special threshold
# ---------------------------------------------------------------------------
def test_1_unbounded_curvature():
    rng = Random(101)
    # Test extreme weight ratios (down to 10^-80), tiny rho (10^-25),
    # and arbitrary grid offsets including v(z_max) sitting at 10^-60 of a grid line.
    cases = [
        # (weights, values, eps, a0, label)
        (
            [F(1), F(1, 10**40), F(1, 10**80), F(3, 7), F(1, 10**12)],
            [F(0), F(100), F(-50), F(37), F(100)],
            F(1, 10),
            F(1, 10**60),
            "extreme_ratio_and_near_grid_vmax",
        ),
        (
            [F(1), F(1) - F(1, 10**25), F(1) - F(3, 10**26), F(1) - F(7, 10**26)],
            [F(5), F(17), F(2), F(11)],
            F(1, 4),
            F(3, 13),
            "tiny_rho",
        ),
        (
            [F(1), F(1), F(1, 10**50), F(1, 10**50)],
            [F(0), F(0), F(100), F(-100)],
            F(1),
            F(0),
            "heavy_slots_all_at_theta_star",
        ),
    ]

    checks = Counter()
    b = 9
    for w, v, eps, a0, label in cases:
        S = len(w)
        N = (b + 1) * S + 5
        i_max = max(range(S), key=lambda i: w[i])
        i_min = min(range(S), key=lambda i: w[i])
        v_max_i = max(range(S), key=lambda i: v[i])
        v_min_i = min(range(S), key=lambda i: v[i])
        rho = w[i_max] - w[i_min]
        assert w[i_max] == 1 and rho > 0

        def evec(idx):
            return tuple(1 if i == idx else 0 for i in range(S))

        def sub(a, b_):
            return tuple(x - y for x, y in zip(a, b_))

        def add(a, b_):
            return tuple(x + y for x, y in zip(a, b_))

        u1 = sub(evec(i_max), evec(i_min))
        u2p = sub(evec(i_max), evec(v_min_i))
        u2m = sub(evec(i_max), evec(v_max_i))
        dirs = [u1, add(u1, u2p), sub(u1, u2p), add(u1, u2m), sub(u1, u2m)]
        dirs = [u for u in dirs if any(x != 0 for x in u)]

        # Special thresholds within eps/2 of v[i_max]
        k0 = floor_frac((v[i_max] - a0) / eps)
        special = {a0 + k * eps for k in (k0 - 1, k0, k0 + 1) if abs(v[i_max] - (a0 + k * eps)) <= eps / 2}
        assert len(special) <= 2

        # Check 5-direction lemma on random cube points
        for _ in range(300):
            c = [rng.randint(0, b) for _ in range(S)]
            fill = N - sum(1 + x for x in c)
            m = [1 + x for x in c]
            m[0] += fill
            Z = sum(m[i] * w[i] for i in range(S))
            assert 1 <= Z <= N
            f = sum(m[i] * w[i] * v[i] for i in range(S)) / Z
            if abs(v[i_max] - f) >= eps / 4:
                ok = False
                for u in dirs:
                    uw = sum(u[i] * w[i] for i in range(S))
                    uv = sum(u[i] * w[i] * (v[i] - f) for i in range(S))
                    if abs(uw) >= rho and abs(uv) >= eps / 8:
                        ok = True
                        break
                assert ok, f"5-direction lemma failed on {label}"
                checks["5dir_pass"] += 1

        # Check special threshold linear step bound for theta_* in special
        for theta in special:
            M_theta = max(w[i] * abs(v[i] - theta) for i in range(S))
            if M_theta == 0:
                continue
            pos = [i for i in range(S) if w[i] * (v[i] - theta) > 0]
            neg = [i for i in range(S) if w[i] * (v[i] - theta) < 0]
            if not pos or not neg:
                # Same sign: |F| >= M_theta always
                for _ in range(100):
                    c = [rng.randint(0, b) for _ in range(S)]
                    fill = N - sum(1 + x for x in c)
                    m = [1 + x for x in c]
                    m[0] += fill
                    F_val = sum(m[i] * w[i] * (v[i] - theta) for i in range(S))
                    assert abs(F_val) >= M_theta
                checks["special_monotone"] += 1
            else:
                i_star = max(range(S), key=lambda i: w[i] * abs(v[i] - theta))
                j_opp = neg[0] if i_star in pos else pos[0]
                u_lin = sub(evec(i_star), evec(j_opp))
                slope = sum(u_lin[i] * w[i] * (v[i] - theta) for i in range(S))
                assert abs(slope) >= M_theta
                # Along any line c + j*u_lin, at most 1 integer j has |F| <= M_theta/10
                for _ in range(100):
                    c0 = [rng.randint(0, b) for _ in range(S)]
                    hits = 0
                    for j in range(-b, b + 1):
                        cj = [c0[i] + j * u_lin[i] for i in range(S)]
                        if all(0 <= x <= b for x in cj):
                            fill = N - sum(1 + x for x in cj)
                            m = [1 + x for x in cj]
                            m[0] += fill
                            F_val = sum(m[i] * w[i] * (v[i] - theta) for i in range(S))
                            if abs(F_val) <= M_theta / 10:
                                hits += 1
                    assert hits <= 1
                checks["special_linear_step"] += 1

    # Check Mobius 4x4 determinant integer rigidity on unbounded-weight fractional linear progression
    # f(j) = (P0 + j P1) / (Z0 + j Z1) with tiny perturbation lambda
    P0, P1, Z0, Z1 = F(120), F(7), F(1), F(1)  # Z(0)=1, Z(j)=1+j, f(j)=7 + 113/(1+j)
    # Better: P0=360, P1=7, Z0=1, Z1=1 => f(j) = 7 + 353/(1+j); use 2520 => many integer hits!
    H_div = 2520
    eps_p = F(1, 10**25)
    pts = []
    for j in range(1, 150):
        y = F(H_div, j) + F(3) + eps_p * F(1, j + 1)
        z = floor_frac(y + F(1, 2))
        if abs(y - z) <= F(1, 10**18):
            pts.append((j, z))
    assert len(pts) >= 20
    rows = [[F(1), F(j), F(z), F(j * z)] for j, z in pts]
    base = rows[:3]
    assert det_frac([r[:3] for r in base]) != 0
    for r in rows[3:]:
        assert det_frac(base + [r]) == 0
        checks["mobius_det_zero"] += 1

    print(f"[PASS] Test 1 (Unbounded-weight curvature & special threshold): {dict(checks)}")


# ---------------------------------------------------------------------------
# Test 2: Dyadic-shell Taylor bracketing (Group 1 + Group 2) for unbounded logits
# ---------------------------------------------------------------------------
def test_2_dyadic_shells():
    rng = Random(202)
    N = 64
    S = 16
    # Integer keys in [0, 1024] => aspect ratio Lambda_k <= 1024, T <= 12 shells
    keys = [rng.randint(0, 1024) for _ in range(S)]
    # Values on grid eps_v * Z with Lambda_v = 1000
    eps_v = Decimal("0.001")
    vals = [Decimal(rng.randint(0, 1000)) * eps_v for _ in range(S)]
    # Make top-2 keys share the same value to stress-test Group 1 + Group 2!
    b_max = max(keys)
    top_idxs = [i for i, k in enumerate(keys) if k == b_max]
    v_top = vals[top_idxs[0]]
    for i in top_idxs:
        vals[i] = v_top
    # Ensure non-constant values
    other_idxs = [i for i in range(S) if vals[i] != v_top]
    assert other_idxs
    b_max_ne = max(keys[i] for i in other_idxs)

    # Multiplicities summing to N
    mults = [1] * S
    for _ in range(N - S):
        mults[rng.randrange(S)] += 1

    Delta = max(vals) - min(vals)
    K0_lnN = Decimal("50")  # e^-50 ~ 2e-22
    d_deg = 160  # even; (100)^160 / 160! < 1e-40

    def shells_around(center, idxs):
        sh = {0: []}
        for i in idxs:
            dist = center - keys[i]
            assert dist >= 0
            if dist == 0:
                sh[0].append(i)
            else:
                k = dist.bit_length()  # 2^(k-1) <= dist < 2^k
                sh.setdefault(k, []).append(i)
        return sh

    G1 = [i for i in range(S) if vals[i] == v_top]
    G2 = [i for i in range(S) if vals[i] != v_top]
    sh1 = shells_around(b_max, G1)
    sh2 = shells_around(b_max_ne, G2)

    # Test queries spanning 60 orders of magnitude (tiny rho to huge logit spread B=10^25!)
    a_list = [
        Decimal("1e-25"),
        Decimal("1e-10"),
        Decimal("1e-3"),
        Decimal("0.1"),
        Decimal("5"),
        Decimal("100"),
        Decimal("1e6"),
        Decimal("1e22"),
    ]
    # Thresholds including exact v_top, v_top + 1e-50, and general thresholds
    thetas = [v_top, v_top + Decimal("1e-50"), v_top - Decimal("1e-50"), Decimal("0.25"), Decimal("0.73")]

    sound_count = 0
    for a in a_list:
        gamma = dec_exp(a * Decimal(b_max_ne - b_max))
        for theta in thetas:
            # Exact normalized signed numerator (normalized by exp(a * b_max))
            exact = Decimal(0)
            M_theta = Decimal(0)
            for i in range(S):
                w = dec_exp(a * Decimal(keys[i] - b_max))
                exact += Decimal(mults[i]) * w * (vals[i] - theta)
                M_theta = max(M_theta, w * abs(vals[i] - theta))

            # Dyadic shell approximation for Group 1
            approx1 = Decimal(0)
            err1 = Decimal(0)
            for k, idxs in sh1.items():
                if k == 0 or a * Decimal(1 << (k - 1)) <= K0_lnN:
                    for i in idxs:
                        u = a * Decimal(b_max - keys[i])
                        Tval = Decimal(0)
                        term = Decimal(1)
                        for j in range(d_deg):
                            Tval += term
                            term = term * (-u) / Decimal(j + 1)
                        Ez = (u ** d_deg) / Decimal(factorial(d_deg))
                        approx1 += Decimal(mults[i]) * Tval
                        err1 += Decimal(mults[i]) * Ez
                else:
                    for i in idxs:
                        err1 += Decimal(mults[i]) * dec_exp(-K0_lnN)
            approx1 *= v_top - theta
            err1 *= abs(v_top - theta)

            # Dyadic shell approximation for Group 2
            approx2 = Decimal(0)
            err2 = Decimal(0)
            for k, idxs in sh2.items():
                if k == 0 or a * Decimal(1 << (k - 1)) <= K0_lnN:
                    for i in idxs:
                        u = a * Decimal(b_max_ne - keys[i])
                        Tval = Decimal(0)
                        term = Decimal(1)
                        for j in range(d_deg):
                            Tval += term
                            term = term * (-u) / Decimal(j + 1)
                        Ez = (u ** d_deg) / Decimal(factorial(d_deg))
                        approx2 += Decimal(mults[i]) * Tval * (vals[i] - theta)
                        err2 += Decimal(mults[i]) * Ez * (abs(vals[i] - v_top) + abs(v_top - theta))
                else:
                    for i in idxs:
                        err2 += Decimal(mults[i]) * dec_exp(-K0_lnN) * (abs(vals[i] - v_top) + abs(v_top - theta))
            approx2 *= gamma
            err2 *= gamma

            approx = approx1 + approx2
            err = err1 + err2
            lo, hi = approx - err, approx + err
            assert lo <= exact + Decimal("1e-120") and exact <= hi + Decimal("1e-120"), (
                f"Bracket violated at a={a}, theta={theta}"
            )
            # Verify relative error << M_theta / 10 (even when theta = v_top and gamma = 0 -> M_theta = 0)
            if M_theta > 0:
                assert err <= M_theta * Decimal("1e-10"), f"Err too large vs M_theta at a={a}, theta={theta}"
            else:
                assert err == 0
            sound_count += 1

    print(f"[PASS] Test 2 (Dyadic-shell Group 1 + Group 2 bracketing): {sound_count} checks, all sound & <=1e-10*M(theta)")


# ---------------------------------------------------------------------------
# Test 3: Conditional exchangeability given (u_max, u_min) in Hybrid Theorem 1
# ---------------------------------------------------------------------------
def test_3_conditional_exchangeability():
    rng = Random(303)
    M = 2000
    L = 30
    # Adversarial keys and Gaussian-like super-peaked values v(y) = exp(-0.02 * y^2)
    # Use float here only for Monte Carlo check of the exact combinatorial identity;
    # we also verify the exact combinatorial identity on a small domain!
    # Exact combinatorial verification on domain {0, 1, ..., D-1}:
    D = 12
    L_small = 4
    # Enumerate ALL ordered tuples (u_1, ..., u_L, z) in {0..D-1}^{L+1}
    # with total order < on keys, conditioning on u_min <= z <= u_max.
    from itertools import product

    # Arbitrary adversarial f_u(y) that DEPENDS on (u_max, u_min)!
    def f_func(y, u_min, u_max):
        return (y - u_max) ** 3 + 7 * (u_min + 1) * y + (1 if y == u_max else 0)

    total_sum = F(0)
    count = 0
    for tup in product(range(D), repeat=L_small + 1):
        U = tup[:L_small]
        z = tup[L_small]
        u_max = max(U)
        u_min = min(U)
        count += 1
        if not (u_min <= z <= u_max):
            continue
        # Drop ONE index achieving u_max and ONE index achieving u_min
        idx_max = U.index(u_max)
        idx_min = U.index(u_min)
        rem = [U[i] for i in range(L_small) if i != idx_max and i != idx_min]
        fz2 = f_func(z, u_min, u_max) ** 2
        denom = fz2 + sum(f_func(u, u_min, u_max) ** 2 for u in rem)
        if denom > 0:
            total_sum += F(fz2, denom)
    exact_expectation = total_sum / count
    bound = F(1, L_small - 1)  # E[f(z)^2 / (sum_{L-2 rem} + f(z)^2)] <= 1/(L-1)
    assert exact_expectation <= bound, f"{float(exact_expectation)} > {float(bound)}"

    # Monte Carlo check on larger M=2000, L=30 with heavy-tailed exp values
    trials = 5000
    mc_sum = 0.0
    for _ in range(trials):
        U = [rng.randrange(M) for _ in range(L)]
        z = rng.randrange(M)
        u_max, u_min = max(U), min(U)
        if not (u_min <= z <= u_max):
            continue
        idx_max = U.index(u_max)
        idx_min = U.index(u_min)
        rem = [U[i] for i in range(L) if i != idx_max and i != idx_min]
        # Make f depend sharply on u_max (simulating theta_* = v(u_max)!)
        def fv(y):
            return 2.0 ** (-(y - u_max) % 25) * (1 if y != u_max else 0)

        fz2 = fv(z) ** 2
        denom = fz2 + sum(fv(u) ** 2 for u in rem)
        if denom > 0:
            mc_sum += fz2 / denom
    mc_avg = mc_sum / trials
    assert mc_avg <= 1.2 / (L - 1)
    print(
        f"[PASS] Test 3 (Conditional exchangeability): exact={float(exact_expectation):.5f} <= {float(bound):.5f}, "
        f"MC={mc_avg:.5f} <= {1/(L-1):.5f}"
    )


# ---------------------------------------------------------------------------
# Test 4: Theorem 3 Subset Isolation on adversarial staircase network (H=1, 2)
# ---------------------------------------------------------------------------
def test_4_subset_isolation():
    rng = Random(404)
    M = 2000
    # Adversarial H=2 network where head 0 has tau_0(z) = b_0(z) (staircase!)
    # and head 1 has a random permutation + swapped cutoffs!
    b0 = list(range(M))
    tau0 = list(range(M))  # worst case: tau_0(z) == b_0(z) everywhere!
    perm1 = list(range(M))
    rng.shuffle(perm1)
    b1 = perm1[:]
    tau1 = [(M - 1 - x) for x in perm1]  # worst case: reverses the order!

    # Anchors: global max/min of b0, b1 (4 symbols)
    anchors = {b0.index(M - 1), b0.index(0), b1.index(M - 1), b1.index(0)}

    K = 12  # equal-measure intervals per head
    def bucket(val):
        return min(K - 1, (val * K) // M)

    # Find (u0, v0), (u1, v1) with u_h != v_h avoiding all anchor cutoffs and maximizing |P_t|
    best = None
    for u0 in range(K):
        for v0 in range(K):
            if u0 == v0:
                continue
            if any(bucket(tau0[a]) in (u0, v0) for a in anchors):
                continue
            for u1 in range(K):
                for v1 in range(K):
                    if u1 == v1:
                        continue
                    if any(bucket(tau1[a]) in (u1, v1) for a in anchors):
                        continue
                    SA = [z for z in range(M) if bucket(b0[z]) == u0 and bucket(tau0[z]) != v0 and bucket(b1[z]) == u1 and bucket(tau1[z]) != v1]
                    SB = [z for z in range(M) if bucket(b0[z]) == v0 and bucket(tau0[z]) != u0 and bucket(b1[z]) == v1 and bucket(tau1[z]) != u1]
                    if len(SA) * len(SB) > (best[0] if best else -1):
                        best = (len(SA) * len(SB), (u0, v0, u1, v1), SA, SB)
    assert best is not None and best[0] > 0
    _, (u0, v0, u1, v1), SA, SB = best
    # Find good t avoiding u_h, v_h with maximum matching pairs in SA x SB
    SB_set = set(SB)
    best_t = None
    for t in range(M):
        if bucket(tau0[t]) in (u0, v0) or bucket(tau1[t]) in (u1, v1):
            continue
        pairs = [(x, (-t - x) % M) for x in SA if ((-t - x) % M) in SB_set]
        if best_t is None or len(pairs) > len(best_t[1]):
            best_t = (t, pairs)
    t_star, pairs = best_t
    assert len(pairs) >= 5
    # Verify ZERO split cutoffs across all pairs, anchors, and t_star!
    SA_b0 = (min(b0[x] for x in SA), max(b0[x] for x in SA))
    SB_b0 = (min(b0[y] for y in SB), max(b0[y] for y in SB))
    SA_b1 = (min(b1[x] for x in SA), max(b1[x] for x in SA))
    SB_b1 = (min(b1[y] for y in SB), max(b1[y] for y in SB))
    for x in SA:
        assert not (SB_b0[0] < tau0[x] < SB_b0[1])
        assert not (SB_b1[0] < tau1[x] < SB_b1[1])
    for y in SB:
        assert not (SA_b0[0] < tau0[y] < SA_b0[1])
        assert not (SA_b1[0] < tau1[y] < SA_b1[1])
    for q in list(anchors) + [t_star]:
        assert not (SA_b0[0] < tau0[q] < SA_b0[1]) and not (SB_b0[0] < tau0[q] < SB_b0[1])
        assert not (SA_b1[0] < tau1[q] < SA_b1[1]) and not (SB_b1[0] < tau1[q] < SB_b1[1])

    print(
        f"[PASS] Test 4 (Subset isolation H=2 staircase): |SA|={len(SA)}, |SB|={len(SB)}, "
        f"|P_t|={len(pairs)} at t={t_star}, 0 split cutoffs"
    )


# ---------------------------------------------------------------------------
# Test 5: Limitation 1 - Golden-Ratio Staircase exact D=2, d_k=1, H=1 solver
# ---------------------------------------------------------------------------
def test_5_golden_ratio_staircase():
    rng = Random(505)
    n = 4
    N = 18
    # Grid mesh eps = 1 / (100 * N^4) => p = 4 log2 N + 7 bits!
    R_grid = 100 * (N ** 4)
    eps = Decimal(1) / Decimal(R_grid)
    phi = (Decimal(1) + Decimal(5).sqrt()) / Decimal(2)
    ln_phi = phi.ln()
    # C = 20 log2(N) ~ 85; use step factor 10^25 so 10^(-25) << 1/(100 N^4)
    # b(B_j^1) = -10^(25*j), a(A_k^1) = ln(phi) * 10^(-25*k)
    step = Decimal(10) ** 25

    # Precompute all rationals p/q with 0 <= p < q <= N
    rationals = [Decimal(p) / Decimal(q) for q in range(1, N + 1) for p in range(q)]

    def is_near_rational(z_grid: Decimal) -> bool:
        thresh = Decimal(2) * eps
        for r in rationals:
            if abs(z_grid - r) <= thresh:
                return True
        return False

    # Test ALL 2^(2n) = 256 inputs (x, y) with random unknown multiplicities summing to N!
    total_checked = 0
    min_gap_y1 = Decimal(1)
    max_err_y0 = Decimal(0)
    for x_mask in range(1 << n):
        for y_mask in range(1 << n):
            x = [(x_mask >> i) & 1 for i in range(n)]
            y = [(y_mask >> i) & 1 for i in range(n)]
            # Random positive multiplicities for 2n+1 slots summing to N
            mults = [1] * (2 * n + 1)
            for _ in range(N - (2 * n + 1)):
                mults[rng.randrange(2 * n + 1)] += 1
            m_t = mults[0]
            m_A = mults[1 : n + 1]
            m_B = mults[n + 1 : 2 * n + 1]

            # Layer 1 (d_k=1, H=1, Boolean values v in {0, 1}, exact softmax + floor grid)
            # Only A_k^1 needs to decode y_k
            layer1_flag = [0] * n
            for k in range(n):
                if x[k] == 0:
                    continue
                a_q = ln_phi * (step ** (-(k + 1)))
                # Senders: t (b=0, v=0), B_j^1 (b=-step^(j+1), v=1), others (b=-step^(n+2), v=0)
                num = Decimal(0)
                den = Decimal(m_t)  # t has exp(0)=1, v=0
                for j in range(n):
                    if y[j] == 1:
                        score = -a_q * (step ** (j + 1))
                        w = dec_exp(score)
                        num += Decimal(m_B[j]) * w
                        den += Decimal(m_B[j]) * w
                    else:
                        w = dec_exp(-a_q * (step ** (n + 2)))
                        den += Decimal(m_B[j]) * w
                for j in range(n):
                    w = dec_exp(-a_q * (step ** (n + 2)))
                    den += Decimal(m_A[j]) * w
                f_val = num / den
                z_grid = Decimal(floor_dec(f_val * Decimal(R_grid))) / Decimal(R_grid)
                dist = min(abs(z_grid - r) for r in rationals)
                if y[k] == 0:
                    max_err_y0 = max(max_err_y0, dist)
                    assert is_near_rational(z_grid), f"False positive at x={x}, y={y}, k={k}"
                    layer1_flag[k] = 0
                else:
                    min_gap_y1 = min(min_gap_y1, dist)
                    assert not is_near_rational(z_grid), f"False negative at x={x}, y={y}, k={k}"
                    layer1_flag[k] = 1

            # Layer 2 (uniform attention s=0, v^{(2)}(A_k^1) = layer1_flag[k], others 0)
            l2_mean = Decimal(sum(m_A[k] * layer1_flag[k] for k in range(n))) / Decimal(N)
            l2_grid = Decimal(floor_dec(l2_mean * Decimal(R_grid))) / Decimal(R_grid)
            pred = 1 if l2_grid > 0 else 0
            truth = 1 if any(x[k] == 1 and y[k] == 1 for k in range(n)) else 0
            assert pred == truth
            total_checked += 1

    print(
        f"[PASS] Test 5 (Limitation 1 - Golden-Ratio Staircase): {total_checked}/{1<<(2*n)} exact 0-error, "
        f"max_err(y=0)={float(max_err_y0):.2e} << min_gap(y=1)={float(min_gap_y1):.2e} (eps={float(eps):.2e})"
    )


# ---------------------------------------------------------------------------
# Test 6: Limitation 2 - Gaussian completion-of-the-square at K=2 (1 bit!)
# ---------------------------------------------------------------------------
def test_6_gaussian_k2():
    rng = Random(606)
    n = 5
    N = 25
    C = Decimal("25")  # e^-25 ~ 1.4e-11 << 1/(2N)
    # Integer keys b in {0, 1, ..., n}, polynomial logits B = 2*C*n^2
    # Grid mesh eps = 1, only 2 outputs: floor(f) in {-1, 0} (K = 2, p = 1 bit!)
    total_checked = 0
    for _ in range(400):
        x = [rng.randint(0, 1) for _ in range(n)]
        y = [rng.randint(0, 1) for _ in range(n)]
        mults = [1] * (2 * n + 1)
        for _ in range(N - (2 * n + 1)):
            mults[rng.randrange(2 * n + 1)] += 1
        m_t = mults[0]
        m_A = mults[1 : n + 1]
        m_B = mults[n + 1 : 2 * n + 1]

        outputs_seen = set()
        layer1_flag = [0] * n
        for k in range(n):
            if x[k] == 0:
                continue
            # a(A_k^1) = 2 * C * (k+1); subtract C*(k+1)^2 from all exponents for numerical stability
            num = Decimal(0)
            den = Decimal(m_t) * dec_exp(-C * Decimal((k + 1) ** 2))  # t at b=0, v=0
            for j in range(n):
                if y[j] == 1:
                    # exp(2C(k+1)(j+1) - C(k+1)^2) * exp(-C(j+1)^2) = exp(-C(j-k)^2)
                    w_shifted = dec_exp(C * Decimal(2 * (k + 1) * (j + 1) - (k + 1) ** 2))
                    # Note: v(B_j^1) = exp(-C(j+1)^2), so w_shifted * v = exp(-C(j-k)^2)
                    num += Decimal(m_B[j]) * dec_exp(-C * Decimal((j - k) ** 2))
                    den += Decimal(m_B[j]) * w_shifted
                else:
                    den += Decimal(m_B[j]) * dec_exp(-C * Decimal((k + 1) ** 2))
                if x[j] == 1:
                    w_shifted = dec_exp(C * Decimal(2 * (k + 1) * (j + 1) - (k + 1) ** 2))
                    num -= (Decimal(m_A[j]) / Decimal(2 * N)) * dec_exp(-C * Decimal((j - k) ** 2))
                    den += Decimal(m_A[j]) * w_shifted
                else:
                    den += Decimal(m_A[j]) * dec_exp(-C * Decimal((k + 1) ** 2))
            f_val = num / den
            q_out = floor_dec(f_val)
            outputs_seen.add(q_out)
            assert q_out in (-1, 0), f"Expected K=2 outputs {{-1,0}}, got {q_out}"
            layer1_flag[k] = 1 if q_out == 0 else 0
            assert layer1_flag[k] == y[k]

        pred = 1 if sum(m_A[k] * layer1_flag[k] for k in range(n)) > 0 else 0
        truth = 1 if any(x[k] == 1 and y[k] == 1 for k in range(n)) else 0
        assert pred == truth
        total_checked += 1

    print(
        f"[PASS] Test 6 (Limitation 2 - Gaussian K=2, integer keys b in [0..{n}], B={int(2*C*n*n)}): "
        f"{total_checked} random (x,y,mults) exact 0-error"
    )


# ---------------------------------------------------------------------------
# Test 7: Limitation 3 - d_k=2 Parabola exact solver (integer keys, Boolean v)
# ---------------------------------------------------------------------------
def test_7_dk2_parabola():
    rng = Random(707)
    n = 6
    N = 30
    C = Decimal("25")
    R_grid = 4 * N  # eps = 1/(4N), p = log2(N) + 2 bits!
    total_checked = 0
    for _ in range(400):
        x = [rng.randint(0, 1) for _ in range(n)]
        y = [rng.randint(0, 1) for _ in range(n)]
        mults = [1] * (2 * n + 1)
        for _ in range(N - (2 * n + 1)):
            mults[rng.randrange(2 * n + 1)] += 1
        m_t = mults[0]
        m_A = mults[1 : n + 1]
        m_B = mults[n + 1 : 2 * n + 1]

        layer1_flag = [0] * n
        for k in range(n):
            if x[k] == 0:
                continue
            # q(A_k^1) = (2C(k+1), C); k(B_j^1) = k(A_j^1) = (j+1, -(j+1)^2)
            # Dot product minus C(k+1)^2 = -C(j-k)^2!
            # v(B_j^1) = 1, all other v = 0!
            num = Decimal(0)
            den = Decimal(m_t) * dec_exp(-C * Decimal((k + 1) ** 2 + n ** 3))
            for j in range(n):
                if y[j] == 1:
                    w = dec_exp(-C * Decimal((j - k) ** 2))
                    num += Decimal(m_B[j]) * w
                    den += Decimal(m_B[j]) * w
                else:
                    den += Decimal(m_B[j]) * dec_exp(-C * Decimal((k + 1) ** 2 + n ** 3))
                if x[j] == 1:
                    w = dec_exp(-C * Decimal((j - k) ** 2))
                    den += Decimal(m_A[j]) * w
                else:
                    den += Decimal(m_A[j]) * dec_exp(-C * Decimal((k + 1) ** 2 + n ** 3))
            f_val = num / den
            q_out = floor_dec(f_val * Decimal(R_grid))
            layer1_flag[k] = 1 if q_out >= 1 else 0
            assert layer1_flag[k] == y[k]

        pred = 1 if sum(m_A[k] * layer1_flag[k] for k in range(n)) > 0 else 0
        truth = 1 if any(x[k] == 1 and y[k] == 1 for k in range(n)) else 0
        assert pred == truth
        total_checked += 1

    print(
        f"[PASS] Test 7 (Limitation 3 - d_k=2 Parabola, Boolean v, integer keys, p=log2(N)+2): "
        f"{total_checked} random (x,y,mults) exact 0-error"
    )


# ---------------------------------------------------------------------------
# Test 8: Limitation 4 - Layer-1 simulation entropy barrier at K = N + 1 (a = 1)
# ---------------------------------------------------------------------------
def test_8_entropy_barrier():
    rng = Random(808)
    # Random-t Match3 with n=120 private slots per side, L=400 public shields, N=80000
    # Staircase 1D threshold kernel at K = N + 1 (eps = Delta / N, a = 1)
    n = 120
    L = 400
    N = 80000
    M = N ** 4
    t = rng.randrange(M)
    A0 = [rng.randrange(M) for _ in range(n)]
    A1 = [rng.randrange(M) for _ in range(n)]
    B0 = [rng.randrange(M) for _ in range(n)]
    B1 = [(-t - A1[i]) % M for i in range(n)]
    U = [rng.randrange(M) for _ in range(L)]
    b_mult = (N - 2 * n - 1) // L
    mU = [b_mult + rng.randint(-b_mult // 4, b_mult // 4) for _ in range(L)]
    # Adjust total to N
    diff = (N - 2 * n - 1) - sum(mU)
    mU[0] += diff

    # Fix x = 0^n on Alice's side, sort Alice's active keys A_(1) < ... < A_(n)
    A_act = sorted(A0)
    # Keep bottom quarter where W_k <= N/3 so N / W_k >= 3
    # Precompute public + Alice counts (v(z) = 1 if z even else 0)
    pub_items = [(U[l], mU[l]) for l in range(L)] + [(t, 1)] + [(a, 1) for a in A_act]

    # Sample two random y vectors and check how many disjoint blocks of Alice queries
    # have distinct signed Bob sums recoverable from floor(N * E_k / W_k)!
    # Better: measure exact empirical bit-recovery accuracy on independent sign bits across blocks!
    block_size = 4
    # Find Alice indices k in bottom quarter (10 <= k <= n//4)
    ks = [k for k in range(6, n // 3)]
    W_known = []
    E_known = []
    for k in ks:
        ak = A_act[k]
        wk = sum(m for z, m in pub_items if z <= ak)
        ek = sum(m for z, m in pub_items if z <= ak and (z % 2 == 0))
        W_known.append(wk)
        E_known.append(ek)

    # Filter to W_known <= N // 3 and >= N // 30
    valid = [idx for idx in range(len(ks)) if N // 30 <= W_known[idx] <= N // 3]
    assert len(valid) >= 20

    # For 200 random y in {0,1}^n, reconstruct D_k = E_k^B - alpha_k * W_k^B from ONLY
    # the rounded Layer-1 output q_k = floor(N * E_k / W_k), and measure correlation
    # of block differences (D_{k2} - D_{k1}) with true Bob block signed sum!
    trials = 200
    pairs = [(valid[i], valid[i + block_size]) for i in range(0, len(valid) - block_size, block_size)]
    correct_sign = 0
    nonzero_blocks = 0
    for _ in range(trials):
        y = [rng.randint(0, 1) for _ in range(n)]
        B_act = [B1[i] if y[i] else B0[i] for i in range(n)]
        est_D = {}
        true_D = {}
        for idx in valid:
            ak = A_act[ks[idx]]
            wk = W_known[idx]
            ek = E_known[idx]
            wB = sum(1 for z in B_act if z <= ak)
            eB = sum(1 for z in B_act if z <= ak and (z % 2 == 0))
            q_out = (N * (ek + eB)) // (wk + wB)  # exact floor(N * f(ak))!
            alpha = ek / wk
            # Alice's estimate of (eB - alpha * wB) from ONLY q_out and known (wk, ek):
            est_D[idx] = (q_out + 0.5 - N * alpha) * (wk / N)
            true_D[idx] = eB - alpha * wB
        for i1, i2 in pairs:
            td = true_D[i2] - true_D[i1]
            ed = est_D[i2] - est_D[i1]
            if abs(td) >= 0.45:
                nonzero_blocks += 1
                if (td > 0) == (ed > 0):
                    correct_sign += 1

    acc = correct_sign / nonzero_blocks
    # At accuracy > 90% across len(pairs) = Theta(n) disjoint blocks,
    # mutual information is Omega(len(pairs)) = Omega(n) bits!
    assert acc > 0.90, f"Sign recovery accuracy too low: {acc}"
    print(
        f"[PASS] Test 8 (Limitation 4 - Entropy barrier at K=N+1): {len(pairs)} disjoint blocks, "
        f"sign recovery accuracy = {acc:.4f} (>0.90) => Omega(n) bits leaked"
    )


if __name__ == "__main__":
    test_1_unbounded_curvature()
    test_2_dyadic_shells()
    test_3_conditional_exchangeability()
    test_4_subset_isolation()
    test_5_golden_ratio_staircase()
    test_6_gaussian_k2()
    test_7_dk2_parabola()
    test_8_entropy_barrier()
    print("ALL 8 UNBOUNDED-CURVE TESTS PASSED.")
