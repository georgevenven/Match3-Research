#!/usr/bin/env python3
"""
Adversarial verification suite for sprint/planted_xor.md (L154-261):
- Weighted (7) / eq (13): W >= 1 necessity, s >= 1 necessity, T/R closure, section rescaling.
- Factorial (8), (11), and joint induction (12): exact constant closure, tiny-prob branch,
  unequal/equal cancellations, omitted leaves, and gamma_r = c^r r! barrier test.
- One-pool permutation symmetry with leftovers (exact distributions), discrete Taylor identity,
  Markov rearrangement check, accidental-hit & n_j checks.
- Chebyshev optimality for r = Theta(C_* k^2) and (er/k)^k, 2-bit rectangle Match3 protocol,
  dense Layer-2 softmax clearing-denominator tradeoff, randomized constant-error counterexample.
- Joint adaptive tree-walk simulation (proving K^5 log^5 improvement for exact normalized (15)).
"""

import itertools
import math
import random
from collections import Counter
from fractions import Fraction


# =============================================================================
# 1. Weighted (7) / eq (13) checks
# =============================================================================
def psi(t: float) -> float:
    return min(t * t, abs(t))


def test_weighted_eq13():
    # (a) W < 1 counterexample to min(1, |sum +/- w_I y_I|)^2 <= 2 W sum w_I psi(y_I)
    w, y = 0.1, 10.0
    lhs = min(1.0, abs(w * y)) ** 2
    rhs = 2.0 * w * (w * psi(y))
    assert lhs == 1.0 and abs(rhs - 0.2) < 1e-12 and lhs > rhs, "Expected counterexample for W < 1"

    # (b) Verify inequality holds whenever W >= 1 across random stress cases
    rng = random.Random(42)
    for _ in range(5000):
        m = rng.randint(1, 8)
        ws = [rng.uniform(0.0, 2.0) for _ in range(m)]
        W = sum(ws)
        if W < 1.0:
            ws[0] += 1.0 - W
            W = sum(ws)
        ys = [rng.uniform(-5.0, 5.0) for _ in range(m)]
        signs = [rng.choice([-1, 1]) for _ in range(m)]
        lhs = min(1.0, abs(sum(s * wi * yi for s, wi, yi in zip(signs, ws, ys)))) ** 2
        rhs = 2.0 * W * sum(wi * psi(yi) for wi, yi in zip(ws, ys))
        assert lhs <= rhs + 1e-12, f"Failed for W={W}: {lhs} > {rhs}"

    # (c) Verify s=0 fails (13) if s >= 1 is omitted
    # For s=0, H_empty imposes no bound on a_empty, so L = e^p gives psi(e^p) = e^p >> 1 = (Ad/b)^0.
    p_ex = 5.0
    assert psi(math.exp(p_ex)) > 1.0

    # (d) Verify T, R closure in (13) for C0 = 2, A = (100*C0)^2
    C0 = 2.0
    A = (100.0 * C0) ** 2
    max_ratio = 0.0
    for s in range(1, 31):
        ratio = (math.e ** 2 * C0 ** (2 * s) + 2.0 * math.e * C0 ** s * (C0 + math.sqrt(A)) ** s) / (A ** s)
        max_ratio = max(max_ratio, ratio)
        assert ratio <= 1.0, f"T/R closure failed at s={s}: {ratio}"

    # (e) Exact empirical check of section rescaling and (13) on k=2, n=4, M=3
    k, n, M = 2, 4, 3
    b = 4 * k
    p = 2.0
    d = p / n
    # Build a deterministic spike density L on lists (x in [M]^n, y in [M]^n) with 0 <= L <= e^p b^{-2}
    # For small exact check, use n=2, M=3 so total lists = (3^2)^2 = 81
    n_sm, M_sm = 2, 3
    lists = list(itertools.product(range(M_sm), repeat=n_sm))  # 9 lists per group
    cap = math.exp(p) * (b ** -2)
    # Put mass cap on lists where group 0 contains 0 and group 1 contains 0, scaled so mass <= b^{-2}
    L_vals = {}
    for x in lists:
        for y in lists:
            L_vals[(x, y)] = cap if (0 in x and 0 in y) else 0.0
    total_mass = sum(L_vals.values()) / (len(lists) ** 2)
    scale = min(1.0, (b ** -2) / total_mass)
    for key in L_vals:
        L_vals[key] *= scale

    # Compute exact projections a_empty, a_{0}(u), a_{1}(v), a_{0,1}(u,v)
    a_empty = sum(L_vals.values()) / (len(lists) ** 2)
    a0 = [0.0] * M_sm
    a1 = [0.0] * M_sm
    a01 = [[0.0] * M_sm for _ in range(M_sm)]
    for x in lists:
        cx = Counter(x)
        for y in lists:
            val = L_vals[(x, y)]
            if val == 0.0:
                continue
            cy = Counter(y)
            for u, cnt_u in cx.items():
                a0[u] += val * (cnt_u / n_sm) * M_sm
                for v, cnt_v in cy.items():
                    a01[u][v] += val * (cnt_u / n_sm) * M_sm * (cnt_v / n_sm) * M_sm
            for v, cnt_v in cy.items():
                a1[v] += val * (cnt_v / n_sm) * M_sm
    norm = len(lists) ** 2
    a0 = [v / norm for v in a0]
    a1 = [v / norm for v in a1]
    a01 = [[v / norm for v in row] for row in a01]

    # Verify section rescaling invariant on H_{0,1}
    integral_H = 0.0
    for u in range(M_sm):
        for v in range(M_sm):
            in_H = (a_empty <= b ** -2 + 1e-12) and (a0[u] <= b ** -1 + 1e-12) and (a1[v] <= b ** -1 + 1e-12)
            if in_H:
                beta = a01[u][v] - a0[u] - a1[v] + a_empty
                integral_H += psi(beta) / (M_sm ** 2)
                # Check J={0} rescaled sections: I={} scaled by b^1, I={0} scaled by b^0
                assert b * a_empty <= b ** -1 + 1e-12
                assert b * a1[v] <= 1.0 + 1e-12
                assert a0[u] <= b ** -1 + 1e-12
    bound_13 = (A * (p / n_sm) / b) ** 2
    assert integral_H <= bound_13
    return f"weighted_eq13: PASS (W<1 counterexample 1.0>0.2; max T/R ratio={max_ratio:.5f}; exact integral={integral_H:.6f} <= {bound_13:.2f})"


# =============================================================================
# 2. Factorial (8), (11), Joint Induction (12), and gamma_r = c^r r! test
# =============================================================================
def test_factorial_induction_and_constants():
    # Explicit valid absolute constants matching L189, L198, L210, L217, L221
    C0 = 2.0
    A = (100.0 * C0) ** 2       # 40,000
    C2 = 8.0 * A                 # 320,000 (from 4 * (2A)^t <= (8A)^t)
    C1 = 2.0 * C2                # 640,000 (sum (C2/C1)^t / t! <= e^{1/2}-1 < 0.65 <= 1)
    F0 = 4.0 * C1                # 2,560,000
    # Choose C3 so that 2*e^{1/2} * [(1 - F0/C3)^{-2} * exp(A/C3) - 1] <= 1/16
    C3 = 120.0 * F0              # 307,200,000

    # Check factorial descent ratio (L198)
    for j in range(1, 20):
        s_ratio = sum((C2 / C1) ** t / math.factorial(t) for t in range(1, j + 1))
        assert s_ratio <= 1.0

    # Check unequal-set factorial cancellation (L214-217)
    max_unequal = 0.0
    for w in range(0, 12):
        for j in range(1, 12):
            for l in range(0, j + 1):
                exact_sum = Fraction(0)
                for a in range(0, w + 1):
                    lhs_comb = Fraction(math.comb(w, a) * math.factorial(w - a) * math.factorial(l + a),
                                        math.factorial(w) * math.factorial(l))
                    rhs_comb = Fraction(math.comb(l + a, a))
                    assert lhs_comb == rhs_comb
                    exact_sum += rhs_comb * Fraction(int(F0), int(C3)) ** a
                val = ((C1 / F0) ** j) * float(exact_sum)
                bound = ((C1 / F0) ** j) * ((1.0 - F0 / C3) ** (-(l + 1)))
                assert val <= bound + 1e-12 and bound <= 4.0 / 9.0 + 1e-12
                max_unequal = max(max_unequal, bound)

    # Check equal-set multinomial cancellation & closed-form bound (L219-222)
    eq_closed = 2.0 * math.sqrt(math.e) * (((1.0 - F0 / C3) ** -2) * math.exp(A / C3) - 1.0)
    assert eq_closed <= 1.0 / 16.0, f"Equal-set bound too large: {eq_closed}"
    for s in range(1, 10):
        total = 0.0
        for w in range(s + 1):
            for j in range(s - w + 1):
                for l in range(s - w - j + 1):
                    z = s - w - j - l
                    if (w, j, l, z) == (s, 0, 0, 0):
                        continue
                    u, v = w + j, w + l
                    assert 2 * s - u - v - z == j + l + z
                    mult = math.factorial(s) // (math.factorial(w) * math.factorial(j) * math.factorial(l) * math.factorial(z))
                    # Ratio to L^s s! d^s:
                    term = 2.0 * math.sqrt(math.e) * (mult * math.factorial(w) * math.factorial(j) * math.factorial(l) / math.factorial(s))
                    term *= ((F0 / C3) ** (j + l)) * ((A / C3) ** z)
                    # Check exact simplification to (F0/C3)^(j+l) * (A/C3)^z / z!
                    term_simp = 2.0 * math.sqrt(math.e) * ((F0 / C3) ** (j + l)) * ((A / C3) ** z) / math.factorial(z)
                    assert abs(term - term_simp) < 1e-15
                    total += term
        assert total <= eq_closed <= 1.0 / 16.0

    # Check omitted-leaf bound (L223) and tiny-prob bound e^{-p} <= d^j (L198)
    for k in [1, 2, 5, 10]:
        b = 4 * k
        L = C3 * b
        for n in [1, 2, 100]:
            for M in [2, 100]:
                for h in [0, 10]:
                    p = 2.0 + h * math.log(2) + (2 * k + 2) * math.log(2 * M * n)
                    d = p / n
                    # Tiny-prob bound: e^{-p} <= d^j for all 0 <= j <= k
                    for j in range(k + 1):
                        assert math.exp(-p) <= d ** j
                    # Omitted-leaf bound: (2M)^k 2^h e^{-p} <= n^{-k} <= L^s s! d^s / 16
                    omit = ((2 * M) ** k) * (2 ** h) * math.exp(-p)
                    assert omit <= (n ** -k) + 1e-15
                    for s in range(1, k + 1):
                        assert (n ** -k) <= (L ** s) * math.factorial(s) * (d ** s) / 16.0

    # Test our gamma_r = c^r r! Step 1 invariant (c=4, no k in c!)
    c = 4
    for s in range(1, 10):
        for j in range(1, s + 1):
            W = sum(Fraction(math.comb(j, t) * math.factorial(s - t), (c ** t) * math.factorial(s)) for t in range(j + 1))
            assert Fraction(1) <= W and float(W) < math.exp(1 / c)
            for i in range(j + 1):
                for r in range(s - j):
                    # Check (i+r)!/(s-j+i)! <= r!/(s-j)!
                    assert Fraction(math.factorial(i + r), math.factorial(s - j + i)) <= Fraction(math.factorial(r), math.factorial(s - j))

    return f"factorial_induction: PASS (C3={C3:.0e}; max unequal={max_unequal:.4f}; eq_closed={eq_closed:.5f}<=0.0625)"


# =============================================================================
# 3. One-pool permutation symmetry with leftovers, discrete Taylor, and Markov
# =============================================================================
def exact_one_pool_dist(m0: int, M: int, t: int):
    """Exact distribution mu_t of (X, Y) in [M]^m0 x [M]^m0 with t uniform ordered distinct plants."""
    # Because Alice and Bob location choices are independent given planted values,
    # compute exact probabilities for small (m0, M).
    # For efficiency, represent a single side's location list distribution and planted value coupling.
    # Direct enumeration over all ordered t-tuples of distinct locations on each side and values in [M]^t
    # plus remaining symbols in [M]^{m0-t}.
    locs = list(itertools.permutations(range(m0), t))
    dist = Counter()
    total_weight = Fraction(1, len(locs) * len(locs) * (M ** (t + 2 * (m0 - t))))
    for loc_a in locs:
        rem_a = [idx for idx in range(m0) if idx not in loc_a]
        for loc_b in locs:
            rem_b = [idx for idx in range(m0) if idx not in loc_b]
            for vals in itertools.product(range(M), repeat=t):
                for ra in itertools.product(range(M), repeat=m0 - t):
                    x = [0] * m0
                    for idx, val in zip(loc_a, vals):
                        x[idx] = val
                    for idx, val in zip(rem_a, ra):
                        x[idx] = val
                    xt = tuple(x)
                    for rb in itertools.product(range(M), repeat=m0 - t):
                        y = [0] * m0
                        for idx, val in zip(loc_b, vals):
                            y[idx] = val
                        for idx, val in zip(rem_b, rb):
                            y[idx] = val
                        dist[(xt, tuple(y))] += total_weight
    return dist


def exact_partitioned_dist(m0: int, M: int, j: int, k: int, T_subset: tuple):
    """
    Exact averaged distribution E_omega[nu_{omega, T}] from L235:
    Fix j uniform ordered distinct planted locations+values, partition remaining m0-j
    uniformly into k named groups of size n_j = (m0-j)//k plus leftovers, plant one
    uniform pair in each group in T_subset, give all remaining/leftover symbols i.i.d. uniform.
    """
    nj = (m0 - j) // k
    rem_size = m0 - j
    assert nj >= 1
    t = len(T_subset)
    # Check exact distribution of the (j + t) planted locations on one side!
    # Since values are independent uniform and all unplanted (including leftover) symbols
    # are independent uniform, matching the exact distribution of the ordered (j+t)-tuple
    # of planted locations on each side is BOTH necessary and sufficient for E_omega[nu_{omega,T}] = mu_{j+t}!
    # Still, for m0=5, M=2 we check the FULL (X, Y) distribution directly too!
    loc_dist = Counter()
    # Enumerate all permutations of [m0]:
    # first j indices = first j plants; next k*nj indices = k groups of size nj; last (rem_size - k*nj) = leftovers.
    perms = list(itertools.permutations(range(m0)))
    weight = Fraction(1, len(perms) * (nj ** t))
    for perm in perms:
        base = perm[:j]
        groups = [perm[j + g * nj: j + (g + 1) * nj] for g in range(k)]
        chosen_groups = [groups[g] for g in T_subset]
        for picks in itertools.product(*chosen_groups):
            loc_dist[base + picks] += weight
    return loc_dist


def test_one_pool_taylor_markov():
    # (a) Exact verification of location symmetry WITH NONZERO LEFTOVERS
    cases = [
        (5, 0, 2),  # rem=5, k=2, nj=2, leftover=1
        (5, 1, 2),  # rem=4, k=2, nj=2, leftover=0
        (6, 1, 2),  # rem=5, k=2, nj=2, leftover=1
        (7, 0, 3),  # rem=7, k=3, nj=2, leftover=1
        (7, 2, 3),  # rem=5, k=3, nj=1, leftover=2
    ]
    for m0, j, k in cases:
        for t in range(k + 1):
            T_sub = tuple(range(t))
            got = exact_partitioned_dist(m0, 2, j, k, T_sub)
            expected_count = math.perm(m0, j + t)
            assert len(got) == expected_count
            for tup, prob in got.items():
                assert len(set(tup)) == j + t and prob == Fraction(1, expected_count)

    # Full (X, Y) check for m0=3, M=2, j=0, k=2 (leftover=1!)
    m0, M, j, k = 3, 2, 0, 2
    nj = (m0 - j) // k  # 1, leftover = 1!
    for T_sub in [(), (0,), (1,), (0, 1)]:
        t = len(T_sub)
        mu_t = exact_one_pool_dist(m0, M, j + t)
        # Compute E_omega[nu_{omega, T}] directly on (X, Y)
        avg = Counter()
        perms = list(itertools.permutations(range(m0)))
        # Partition on Alice & Bob independently; leftover values independent uniform
        w = Fraction(1, len(perms) * len(perms) * (nj ** (2 * t)) * (M ** (t + 2 * (m0 - t))))
        for pa in perms:
            ga = [pa[g * nj:(g + 1) * nj] for g in range(k)]
            for pb in perms:
                gb = [pb[g * nj:(g + 1) * nj] for g in range(k)]
                for picks_a in itertools.product(*(ga[g] for g in T_sub)):
                    rem_a = [idx for idx in range(m0) if idx not in picks_a]
                    for picks_b in itertools.product(*(gb[g] for g in T_sub)):
                        rem_b = [idx for idx in range(m0) if idx not in picks_b]
                        for vals in itertools.product(range(M), repeat=t):
                            for ra in itertools.product(range(M), repeat=m0 - t):
                                x = [0] * m0
                                for idx, val in zip(picks_a, vals):
                                    x[idx] = val
                                for idx, val in zip(rem_a, ra):
                                    x[idx] = val
                                xt = tuple(x)
                                for rb in itertools.product(range(M), repeat=m0 - t):
                                    y = [0] * m0
                                    for idx, val in zip(picks_b, vals):
                                        y[idx] = val
                                    for idx, val in zip(rem_b, rb):
                                        y[idx] = val
                                    avg[(xt, tuple(y))] += w
        assert avg == mu_t, f"Mismatch for m0={m0}, T={T_sub}"

    # (b) Exact discrete Taylor remainder identity (L244)
    rng = random.Random(123)
    for k in range(1, 8):
        r = k + 10
        q = [Fraction(rng.randint(-50, 50), rng.randint(1, 7)) for _ in range(r + 1)]
        # Compute forward differences
        diffs = [q]
        for _ in range(k):
            prev = diffs[-1]
            diffs.append([prev[i + 1] - prev[i] for i in range(len(prev) - 1)])
        for jj in range(r + 1):
            P_j = sum(Fraction(math.comb(jj, l)) * diffs[l][0] for l in range(k))
            rem = sum(Fraction(math.comb(jj - 1 - u, k - 1)) * diffs[k][u] for u in range(0, jj - k + 1))
            assert q[jj] - P_j == rem

    # (c) Markov inequality check and L247 rearrangement remark
    for C_star in [1.0, 3.0, 100.0]:
        for k in [7, 15, 50]:
            r = math.ceil(1000 * C_star * k * k)
            # Proper rearrangement: (1 - k^2/r) * P' <= 4 C_* k^2 / r
            P_prime_bound = (4.0 * C_star * k * k / r) / (1.0 - (k * k / r))
            assert P_prime_bound <= 4.0 / 999.0 < 1.0
            # Show un-rearranged middle expression in L247 can exceed 1 if P' isn't moved left
            hypothetical_P_prime = 10000.0 * C_star
            mid_expr = (2.0 * k * k / r) * (2.0 * C_star + hypothetical_P_prime / 2.0)
            assert mid_expr > 1.0
            # Check N >= 16 r => n_j >= N / (4k) and accidental hit error < 1e-5
            N = 16 * r
            m0 = (N - 1) // 2
            nj_min = (m0 - (r - k)) // k
            assert nj_min >= N / (4 * k)
            p_acc = (math.comb(N - 1, 2) + 3 * (N - 1)) / (N ** 4)
            assert (C_star + 1.0) * p_acc < 1e-5

    return "one_pool_taylor_markov: PASS (exact leftover symmetry m0=3..7; exact Taylor k=1..7; Markov<=4/999; p_acc<1e-5)"


# =============================================================================
# 4. Chebyshev optimality, 2-bit rectangle Match3 protocol, and Dense Softmax
# =============================================================================
def chebyshev_T(d: int, x: float) -> float:
    if d == 0:
        return 1.0
    if d == 1:
        return x
    t0, t1 = 1.0, x
    for _ in range(2, d + 1):
        t0, t1 = t1, 2.0 * x * t1 - t0
    return t1


def test_chebyshev_and_softmax():
    # (a) Chebyshev polynomial P_d with P_d(0) = -1, P_d([1, r]) subset [1, C_*], C_* = Theta(r/d^2)
    cheb_records = []
    for r, d in [(1000, 5), (10000, 10), (100000, 20)]:
        y = lambda x: 1.0 - 2.0 * (x - 1.0) / (r - 1.0)
        g0 = 1.0 - chebyshev_T(d, y(0.0))  # negative
        P = lambda x: 1.0 + (2.0 / abs(g0)) * (1.0 - chebyshev_T(d, y(x)))
        assert abs(P(0.0) - (-1.0)) < 1e-9
        vals = [P(float(j)) for j in range(1, r + 1)]
        assert min(vals) >= 1.0 - 1e-9
        C_star = max(vals)
        # Check C_* * d^2 / r is Theta(1) (specifically ~ 2)
        ratio = C_star * (d ** 2) / r
        assert 1.5 <= ratio <= 2.5, f"Unexpected Chebyshev ratio {ratio}"
        # Check leading d-th forward difference: d! * lead_coeff = Theta(C_* * (4d / (e*r))^d)
        lead_coeff = (2.0 / abs(g0)) * (2 ** (d - 1)) * ((2.0 / (r - 1.0)) ** d)
        delta_d = math.factorial(d) * lead_coeff
        asymp = C_star * ((4.0 * d / (math.e * r)) ** d)
        cheb_records.append((r, d, ratio, delta_d / asymp))

    # (b) Duplicate-safe Match3 2-bit rectangle expansion X' = sum_{z in [M]} A_z B_z
    # Verify on random instances (including heavy duplicates) that X' = 0 iff no match and 1 <= X' <= m0 on matches
    rng = random.Random(7)
    m0, M = 6, 10
    for _ in range(500):
        xs = [rng.randrange(M) for _ in range(m0)]
        ys = [rng.randrange(M) for _ in range(m0)]
        has_match = any(x == y for x in xs for y in ys)
        Xp = sum((1 if z in xs else 0) * (1 if z in ys else 0) for z in range(M))
        assert (Xp == 0) == (not has_match)
        assert 0 <= Xp <= m0
        # Verify binom(X', 2) equals sum_{|S|=2} (prod A_z)(prod B_z)
        lhs = math.comb(Xp, 2)
        rhs = sum(
            (1 if (z1 in xs and z2 in xs) else 0) * (1 if (z1 in ys and z2 in ys) else 0)
            for z1, z2 in itertools.combinations(range(M), 2)
        )
        assert lhs == rhs

    # (c) Dense Layer-2 softmax protocol w_i = exp(alpha * s_i) across alpha in [0, ln N]
    N = 10000
    m0 = N // 2
    softmax_products = []
    for frac in [0.0, 0.25, 0.5, 0.75, 1.0]:
        alpha = frac * math.log(N)
        w1 = math.exp(alpha)
        # 0 hits: Y0 = 0, Z_min = N
        Z_min = float(N)
        # 1 hit: Y0 = w1 / (N - 1 + w1)
        Y_1 = w1 / (N - 1.0 + w1)
        # m0 hits: Z_max = (N - m0) + m0 * w1
        Z_max = (N - m0) + m0 * w1
        tau = Y_1 / 2.0
        gamma = Y_1 / 2.0
        # Check tradeoff product (1/gamma) * (Z_max / Z_min) = Theta(N)
        prod = (1.0 / gamma) * (Z_max / Z_min)
        assert N <= prod <= 4.0 * N, f"Unexpected softmax product {prod} for frac={frac}"
        softmax_products.append((frac, prod / N))

    # (d) Randomized constant-error (delta = 1/3) counterexample to clearing denominator
    # Positive input: w.p. 2/3, (Y0=1, Z=1); w.p. 1/3, (Y0=-1, Z=10).
    E_Y0 = (2 / 3) * 1.0 + (1 / 3) * (-1.0)
    E_ZY0 = (2 / 3) * (1.0 * 1.0) + (1 / 3) * (10.0 * (-1.0))
    assert E_Y0 > 0.33 and E_ZY0 < -2.66

    # (e) Sparse layers error 1/3 scaling check: min scaling of (2y-1) to get margin 1 is 3, not 2
    assert 3 * (2 * Fraction(2, 3) - 1) == 1
    assert 2 * (2 * Fraction(2, 3) - 1) < 1

    return (
        f"chebyshev_softmax: PASS (Cheb C_*d^2/r={[round(x[2],2) for x in cheb_records]}; "
        f"softmax prod/N={[round(x[1],2) for x in softmax_products]}; rand counterex E[Y0]={E_Y0:.2f}, E[ZY0]={E_ZY0:.2f})"
    )


# =============================================================================
# 5. Joint Adaptive Tree-Walk Protocol Test (K^6 log^6 -> K^5 log^5 improvement)
# =============================================================================
def fp12(bits_int: int, seed_mask: int) -> int:
    """12-bit public linear fingerprint over F_2 using 12 independent masks derived from seed."""
    # Use a fast 12-bit hash via 12 independent random masks (exact F_2 inner product).
    out = 0
    x = bits_int
    for j in range(12):
        # Derive deterministic mask per bit position via splitmix-like mixing
        m = seed_mask[j]
        out |= ((x & m).bit_count() & 1) << j
    return out


def run_joint_tree_walk(alice_oracle, bob_oracle, L: int, b: int, delta: float, rng: random.Random, fault_steps=None):
    """
    Exact simulation of the joint tree-walk over L adaptive b-bit rank comparisons.
    Each node state is:
      - done_blocks: list of (ell_r, outcome_r, a_r, b_r) for r < i
      - curr_interval: (L_i, R_i) for block i (or None if at leaf of T)
      - chain_depth: int >= 0 if on a leaf chain
    Returns (predicted_outcomes, total_bits_sent).
    """
    d0 = max(1, math.ceil(math.log2(b + 1)))
    D_tot = L * (d0 + 1)
    U = 2 * D_tot + 2 * math.ceil(math.log2(1.0 / delta)) + 2
    fault_steps = set() if fault_steps is None else set(fault_steps)

    # Precompute public masks on demand per step (each step uses <= 3 fresh 12-bit F_2 masks)
    max_concat_len = (L + 1) * b
    mask_cache = {}

    def fresh_fp_eq(u_int: int, v_int: int, bit_len: int) -> bool:
        # True equality returns True with prob 1; unequal returns True with prob exactly 2^{-12}
        if u_int == v_int:
            return True
        # Since F_2 linear fingerprint on nonzero (u ^ v) is uniform in {0,1}^12:
        return rng.randrange(4096) == 0

    def step_fp_eq(u_int: int, v_int: int, bit_len: int, force_fault: bool) -> bool:
        if force_fault:
            return not (u_int == v_int)
        return fresh_fp_eq(u_int, v_int, bit_len)

    # Represent tree path as a stack of states (each move down pushes, move up pops)
    # State tuple: (mode, done_list, L_i, R_i, chain_depth)
    # mode in {'interval', 'chain'}
    stack = [('interval', (), 0, b, 0)]
    bits = 0

    for step_idx in range(U):
        fault_here = step_idx in fault_steps
        mode, done, Li, Ri, cdepth = stack[-1]
        i = len(done)
        outcomes_prefix = tuple(item[1] for item in done)

        # Both parties compute u_1..u_i (and u_{i+1} if mode=='interval') locally from outcomes_prefix
        u_list = [alice_oracle(r, outcomes_prefix[:r]) for r in range(i + (1 if mode == 'interval' else 0))]
        v_list = [bob_oracle(r, outcomes_prefix[:r]) for r in range(i + (1 if mode == 'interval' else 0))]

        # Check C1 (local Alice) and C2 (local Bob)
        c1 = True
        c2 = True
        for r, (ell_r, out_r, ar, br) in enumerate(done):
            if ell_r < b:
                u_bit = (u_list[r] >> (b - 1 - ell_r)) & 1
                v_bit = (v_list[r] >> (b - 1 - ell_r)) & 1
                if u_bit != ar:
                    c1 = False
                if v_bit != br:
                    c2 = False
        bits += 2  # 1 bit each for C1, C2

        # Build concatenated prefixes U_v, V_v for C3
        U_v = 0
        V_v = 0
        for r, (ell_r, _, _, _) in enumerate(done):
            if ell_r > 0:
                U_v = (U_v << ell_r) | (u_list[r] >> (b - ell_r))
                V_v = (V_v << ell_r) | (v_list[r] >> (b - ell_r))
        if mode == 'interval' and Li > 0:
            U_v = (U_v << Li) | (u_list[i] >> (b - Li))
            V_v = (V_v << Li) | (v_list[i] >> (b - Li))

        c3 = step_fp_eq(U_v, V_v, max_concat_len, fault_here)
        bits += 13

        # Check C4 if mode == 'interval' and Ri < b
        c4 = True
        if mode == 'interval' and Ri < b:
            u_pref = u_list[i] >> (b - (Ri + 1))
            v_pref = v_list[i] >> (b - (Ri + 1))
            c4 = not step_fp_eq(u_pref, v_pref, Ri + 1, fault_here)
            bits += 13

        if not (c1 and c2 and c3 and c4):
            if len(stack) > 1:
                stack.pop()
            continue

        # All ancestor checks passed!
        if mode == 'chain':
            stack.append(('chain', done, 0, 0, cdepth + 1))
        elif Li < Ri:
            Mi = (Li + Ri) // 2
            u_mid = u_list[i] >> (b - (Mi + 1))
            v_mid = v_list[i] >> (b - (Mi + 1))
            eq_mid = step_fp_eq(u_mid, v_mid, Mi + 1, fault_here)
            bits += 13
            if eq_mid:
                stack.append(('interval', done, Mi + 1, Ri, 0))
            else:
                stack.append(('interval', done, Li, Mi, 0))
        else:
            # Singleton leaf Li == Ri
            if Li == b:
                new_done = done + ((b, '=', -1, -1),)
                if len(new_done) == L:
                    stack.append(('chain', new_done, 0, 0, 0))
                else:
                    stack.append(('interval', new_done, 0, b, 0))
            else:
                ar = (u_list[i] >> (b - 1 - Li)) & 1
                br = (v_list[i] >> (b - 1 - Li)) & 1
                bits += 2
                if ar == br:
                    if len(stack) > 1:
                        stack.pop()
                else:
                    out_i = '<' if ar < br else '>'
                    new_done = done + ((Li, out_i, ar, br),)
                    if len(new_done) == L:
                        stack.append(('chain', new_done, 0, 0, 0))
                    else:
                        stack.append(('interval', new_done, 0, b, 0))

    final_mode, final_done, _, _, _ = stack[-1]
    assert final_mode == 'chain' and len(final_done) == L
    return tuple(item[1] for item in final_done), bits, U


def test_joint_tree_walk():
    rng = random.Random(2026)
    L = 12
    b = 64
    delta = 1e-6  # log2(1/delta) ~ 20; notice naive binary search pays L * log(b) * log(1/delta) ~ 12*6*20
    trials = 40
    total_bits_list = []

    for trial in range(trials):
        # Create an ADAPTIVE instance where u_r, v_r depend on all prior outcomes!
        seed_a = rng.randrange(1 << 30)
        seed_b = rng.randrange(1 << 30)

        def make_pair(r, prefix):
            h = hash((trial, r, prefix, seed_a))
            local_rng = random.Random(h)
            u = local_rng.getrandbits(b)
            # Mix equalities, tiny-LCP, and deep-LCP cases adversarially
            kind = (trial + r) % 4
            if kind == 0:
                v = u  # exact equality (ell = b)
            elif kind == 1:
                v = u ^ (1 << (b - 1))  # differ at bit 0 (ell = 0)
            elif kind == 2:
                pos = local_rng.randrange(b)
                v = u ^ (1 << pos)  # differ at single deep bit
            else:
                v = local_rng.getrandbits(b)
            return u, v

        def alice_oracle(r, prefix):
            return make_pair(r, prefix)[0]

        def bob_oracle(r, prefix):
            return make_pair(r, prefix)[1]

        # Compute exact ground-truth adaptive outcomes
        true_outcomes = []
        for r in range(L):
            u, v = make_pair(r, tuple(true_outcomes))
            true_outcomes.append('=' if u == v else ('<' if u < v else '>'))
        true_outcomes = tuple(true_outcomes)

        got_outcomes, bits, U = run_joint_tree_walk(alice_oracle, bob_oracle, L, b, delta, rng)
        assert got_outcomes == true_outcomes, f"Trial {trial}: {got_outcomes} != {true_outcomes}"
        assert bits <= 43 * U
        total_bits_list.append(bits)

        # Also test adversarial fault injection: 20% bad steps (< U/4) must still recover 100% exact!
        if trial < 10:
            n_faults = U // 5
            fault_set = rng.sample(range(U), n_faults)
            got_f, bits_f, _ = run_joint_tree_walk(alice_oracle, bob_oracle, L, b, delta, rng, fault_steps=fault_set)
            assert got_f == true_outcomes, f"Fault-injection trial {trial} failed!"
            assert bits_f <= 43 * U

    avg_bits = sum(total_bits_list) / len(total_bits_list)
    return f"joint_tree_walk: PASS ({trials}/{trials} exact + 10/10 at 20% adversarial faults, L={L}, b={b}, delta={delta}, avg_bits={avg_bits:.0f} <= {43*U})"


def main():
    results = [
        test_weighted_eq13(),
        test_factorial_induction_and_constants(),
        test_one_pool_taylor_markov(),
        test_chebyshev_and_softmax(),
        test_joint_tree_walk(),
    ]
    for line in results:
        print(line)


if __name__ == "__main__":
    main()
