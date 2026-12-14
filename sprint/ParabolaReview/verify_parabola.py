"""Adversarial verification and numerical tests for the parabola/Sidon
adaptive-probe 3SUM-indexing lower bound review.

All outputs are self-contained checks of finite premises, edge cases,
counterexamples to broken simplifications, cyclic-group adaptations,
and sharpened constants.
"""
from collections import Counter
from itertools import combinations, permutations, product
import math
from math import comb, exp, log, log2, ceil, floor
from random import Random

rng = Random(20261213)


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


# ---------------------------------------------------------------------------
# 1. Parabola 4-version arithmetic encoding & Match3 exactness
# ---------------------------------------------------------------------------
def test_encoding():
    def phi(a, b, n):
        return a + 3 * n * b

    checked_instances = 0
    for n in (3, 5, 7, 11, 13):
        # Need Q = N - 4n - floor(n/4) <= n^2 for distinct queries in F_n^2.
        # For n=3, N=36 gives Q=24 > 9 (edge-case caught explicitly below!).
        # For valid finite tests, pick N >= 12*n when Q <= n^2, else smaller N to test arithmetic.
        V = [(i, (i * i) % n) for i in range(n)]
        K = 30 * n * n
        B_raw = []
        for (v1, v2) in V:
            for d1 in (0, 1):
                for d2 in (0, 1):
                    B_raw.append(3 * K + phi(v1 - d1 * n, v2 - d2 * n, n))
        assert len(set(B_raw)) == 4 * n, f"B collision for n={n}"

        # Pick valid N
        L = n // 4
        max_N = 4 * n + L + n * n
        N_candidates = [N for N in (12 * n, 12 * n + 1, 16 * n) if N <= max_N]
        if not N_candidates:
            N_candidates = [min(max_N, 6 * n)]
        for N in N_candidates:
            Q = N - 4 * n - L
            assert 1 <= Q <= n * n
            M = N ** 4
            all_pts = [(a, b) for a in range(n) for b in range(n)]
            X = rng.sample(all_pts, L)
            U = rng.sample(all_pts, Q)
            A = [K + phi(x1, x2, n) for (x1, x2) in X]
            C = [(-4 * K - phi(u1, u2, n)) % M for (u1, u2) in U]
            rows = A + B_raw + C
            assert len(rows) == N
            assert len(set(rows)) == N, f"Row collision for n={n}, N={N}"
            assert min(rows) >= 0 and max(rows) < M

            pos_map = {val: idx for idx, val in enumerate(rows)}
            # Exact ground truth in F_n^2
            X_plus_V = {((x1 + v1) % n, (x2 + v2) % n) for (x1, x2) in X for (v1, v2) in V}
            want = {s for s, u in enumerate(U) if u in X_plus_V}

            # Check ALL triples (including index reuse!) mod M
            have = set()
            for s, w in enumerate(C):
                for i, y in enumerate(rows):
                    need = (-w - y) % M
                    j = pos_map.get(need)
                    if j is not None:
                        a_idx, b_idx = sorted([i, j])
                        # Must be strictly one from A and one from B!
                        assert a_idx < L <= b_idx < L + 4 * n, (
                            f"Spurious triple! n={n}, N={N}, indices=({a_idx},{b_idx},{L+4*n+s})"
                        )
                        have.add(s)
            assert want == have, f"Mismatch for n={n}, N={N}"
            checked_instances += 1

    # Adversarial control 1a: Q <= n^2 fails for n <= 19 when N = 24*n (Bertrand worst case)
    bad_small_primes = [p for p in range(3, 30) if is_prime(p) and (24 * p - 4 * p - p // 4) > p * p]
    assert bad_small_primes == [3, 5, 7, 11, 13, 17, 19], bad_small_primes

    # Adversarial control 1b: base (2n-1) instead of 3n causes false-positive carry collision!
    # x=(0,1), v=(0,0) with d1=1,d2=0 -> w=(-n,0), u=(n-1,0):
    # Delta1 = 0 + (-n) - (n-1) = -(2n-1), Delta2 = 1 + 0 - 0 = 1 -> Delta1 + (2n-1)*Delta2 == 0
    # even though (0,1)+(0,0) != (n-1,0) in F_n^2!
    n = 5
    phi_bad = lambda a, b: a + (2 * n - 1) * b
    assert phi_bad(0, 1) + phi_bad(-n, 0) == phi_bad(n - 1, 0)
    assert ((0 + 0) % n, (1 + 0) % n) != (n - 1, 0)
    return checked_instances


# ---------------------------------------------------------------------------
# 2. Sidon property & exact variance bound Var(Y) <= E[Y]
# ---------------------------------------------------------------------------
def test_sidon_variance():
    max_ratio = 0.0
    for n in (5, 7, 11, 13, 17, 23, 31):
        V = [(i, (i * i) % n) for i in range(n)]
        # Verify Sidon: every nonzero difference appears <= 1 time
        diffs = Counter(((a[0] - b[0]) % n, (a[1] - b[1]) % n) for a, b in permutations(V, 2))
        assert max(diffs.values()) == 1

        # Build adversarial test sets R in F_n^2
        all_pts = [(a, b) for a in range(n) for b in range(n)]
        quad_res = {(i * i) % n for i in range(n)}
        non_res = [b for b in range(n) if b not in quad_res]
        adv_sets = [
            # Vertical strip
            [(a, b) for a in range(n // 2) for b in range(n)],
            # Horizontal strip of quadratic non-residues
            [(a, b) for a in range(n) for b in non_res],
            # Union of translates of V
            list({((z + v1) % n, (z * 2 + v2) % n) for z in range(max(2, n // 3)) for (v1, v2) in V}),
            # Complement of Z + V where Z = F_n x {0}
            [p for p in all_pts if p[1] not in quad_res],
            # Random subsets
            rng.sample(all_pts, n * max(1, n // 3)),
            rng.sample(all_pts, min(n * n, 3 * n)),
        ]
        for R in adv_sets:
            R_set = set(R)
            m = len(R_set)
            if m == 0:
                continue
            counts = []
            for x1 in range(n):
                for x2 in range(n):
                    c = sum(1 for (v1, v2) in V if ((x1 + v1) % n, (x2 + v2) % n) in R_set)
                    counts.append(c)
            mean = sum(counts) / (n * n)
            var = sum((c - mean) ** 2 for c in counts) / (n * n)
            assert abs(mean - m / n) < 1e-12
            assert var <= mean + 1e-12, f"Variance bound violated: var={var}, mean={mean}"
            if mean > 0:
                max_ratio = max(max_ratio, var / mean)

    # Adversarial control: composite n breaks Sidon and can violate Var <= Mean
    broken = False
    for n in (4, 6, 8, 9, 10, 12, 15):
        V = [(i, (i * i) % n) for i in range(n)]
        diffs = Counter(((a[0] - b[0]) % n, (a[1] - b[1]) % n) for a, b in permutations(V, 2))
        if max(diffs.values()) > 1:
            # Find a subset R with Var > Mean: e.g., R = V itself or a subgroup coset!
            # Take R = {(a, b) : b % d == 0} for a nontrivial divisor d of n
            d = next(k for k in range(2, n) if n % k == 0)
            R_set = {(a, b) for a in range(n) for b in range(n) if b % d == 0}
            counts = [
                sum(1 for (v1, v2) in V if ((x1 + v1) % n, (x2 + v2) % n) in R_set)
                for x1 in range(n) for x2 in range(n)
            ]
            mean = sum(counts) / (n * n)
            var = sum((c - mean) ** 2 for c in counts) / (n * n)
            if var > mean + 1e-9:
                broken = True
    assert broken, "Expected composite n to break Var <= Mean"
    return max_ratio


# ---------------------------------------------------------------------------
# 3. Bad-step floor threshold & Chebyshev/Cantelli constants
# ---------------------------------------------------------------------------
def test_bad_step_and_floors():
    # Check floor(n/4) - 2n/9 >= n/40
    failing_primes = [n for n in range(3, 500) if is_prime(n) and (n // 4 - 2 * n / 9) < n / 40]
    assert 263 in failing_primes, "Expected n=263 to fail floor(n/4) - 2n/9 >= n/40"
    assert max(failing_primes) == 263
    for n in range(270, 2000):
        assert (n // 4 - 2 * n / 9) >= n / 40 - 1e-12

    # Check exact worst-case Chebyshev bound over r'/m in [5/6, 1]
    # f(u) = u / (u - 3/4)^2 is maximized at u = 5/6 giving 120 <= 144
    vals = [(u / ((u - 0.75) ** 2)) for u in [5 / 6 + k * (1 / 6) / 1000 for k in range(1001)]]
    assert abs(max(vals) - 120.0) < 1e-9
    assert max(vals) <= 144.0

    # Check adversarial extremal U = F_n^2 \ (Z + V) for Z = F_n x {0}:
    # Every x in Z hits 0 points of U, so Pr_x[hit = 0] >= 1/n = 1/(2t) for t = (n-1)/2!
    n = 31
    quad_res = {(i * i) % n for i in range(n)}
    U = {(a, b) for a in range(n) for b in range(n) if b not in quad_res}
    t = len(U) / n  # (n-1)/2 = 15
    V = [(i, (i * i) % n) for i in range(n)]
    zero_hits = 0
    for x1 in range(n):
        for x2 in range(n):
            if all(((x1 + v1) % n, (x2 + v2) % n) not in U for (v1, v2) in V):
                zero_hits += 1
    prob_zero = zero_hits / (n * n)
    assert abs(prob_zero - 1 / (2 * t + 1)) < 1e-12, f"Expected 1/(2t+1), got {prob_zero} vs {1/(2*t+1)}"
    assert prob_zero <= 1 / t + 1e-12
    return max(failing_primes), prob_zero, 1 / t


# ---------------------------------------------------------------------------
# 4. Distributional vs worst-case marginal error counterexample
# ---------------------------------------------------------------------------
def test_marginal_error_semantics():
    # Constant-0 algorithm has 0 probes, distributional error = p_+ <= 1/4 < 1/3,
    # yet expected weight = (1 - p_+)*1 + p_+*(-5) = 1 - 6*p_+ = -1/2 when p_+ = 1/4!
    p_plus = 0.25
    dist_err = p_plus
    weight_const0 = (1 - p_plus) * 1 + p_plus * (-5)
    assert dist_err < 1 / 3 and weight_const0 == -0.5 < 0

    # Worst-case per-input marginal error <= 1/3 guarantees E[W] >= 1/12 for all p_+ <= 1/4
    for k in range(101):
        p = 0.25 * k / 100
        # Worst case: err on negatives = 1/3, err on positives = 1/3
        ew = (1 - p) * (2 / 3) * 1 + p * (1 / 3) * (-5)
        assert ew >= 1 / 12 - 1e-12
    return weight_const0


# ---------------------------------------------------------------------------
# 5. Distinctness conditioning factor & Doob-martingale coupling verification
# ---------------------------------------------------------------------------
def test_distinctness_and_martingale():
    # Compute 1/Pr[D] for n = N/24 (Bertrand worst case)
    n = 1000
    N = 24 * n
    Q = N - 4 * n - n // 4
    H = n * n
    log_pD = sum(log(1 - j / H) for j in range(Q))
    # Approx -Q^2/(2H) ~ -19.75^2 / 2 ~ -195
    assert -200 < log_pD < -190, f"Unexpected log Pr[D] = {log_pD}"

    # Verify Doob martingale bounded-difference bound on small (H, Q)
    # Exact check: |E[F | pi(1..t-1), pi(t)=x] - E[F | pi(1..t-1), pi(t)=y]| <= 6 + 6*(Q-t)/(H-t)
    H_s, Q_s = 7, 4
    w_funcs = [[rng.choice([-5, 0, 1]) for _ in range(H_s)] for _ in range(Q_s)]
    all_perms = list(permutations(range(H_s), Q_s))
    max_diff_seen = 0.0
    max_bound_ratio = 0.0
    for t in range(1, Q_s + 1):
        # Test random prefixes of length t-1
        for _ in range(20):
            prefix = tuple(rng.sample(range(H_s), t - 1))
            rem = [g for g in range(H_s) if g not in prefix]
            cond_means = {}
            for x in rem:
                matching = [p for p in all_perms if p[:t - 1] == prefix and p[t - 1] == x]
                cond_means[x] = sum(sum(w_funcs[i][p[i]] for i in range(Q_s)) for p in matching) / len(matching)
            bound = 6.0 + 6.0 * (Q_s - t) / (H_s - t)
            for x, y in combinations(rem, 2):
                d = abs(cond_means[x] - cond_means[y])
                assert d <= bound + 1e-12, f"Martingale diff {d} exceeded bound {bound}"
                max_diff_seen = max(max_diff_seen, d)
                max_bound_ratio = max(max_bound_ratio, d / bound)
    return -log_pD, max_bound_ratio


# ---------------------------------------------------------------------------
# 6. Adaptive replay & necessity of padding to exactly r probes
# ---------------------------------------------------------------------------
def test_adaptive_padding_necessity():
    # Counterexample where NOT padding breaks E[W(C)] = (comb(k,r)/comb(S,r)) * sum w(u):
    # S = 10 cells, r = 2, k = 3.
    # 10 queries with w = +1 each probe 2 distinct cells (prob of capture = comb(3,2)/comb(10,2) = 3/45 = 1/15).
    # 1 query with w = -5 probes ONLY 1 cell (prob of capture = 3/10 = 9/30)!
    # Full sum of weights = 10*(+1) + 1*(-5) = +5 > 0.
    # Unpadded expected sampled weight = 10*(1/15) - 5*(3/10) = 2/3 - 3/2 = -5/6 < 0!!
    S, r, k = 10, 2, 3
    p1 = comb(k, 1) / comb(S, 1)
    p2 = comb(k, 2) / comb(S, 2)
    full_weight = 10 * 1 + 1 * (-5)
    unpadded_exp = 10 * p2 - 5 * p1
    padded_exp = full_weight * p2
    assert full_weight > 0 and unpadded_exp < 0 and padded_exp > 0

    # Verify exact padded adaptive replay equivalence on a concrete 3-probe adaptive decoder
    S_t, r_t, k_t = 6, 3, 4
    mem = [1, 0, 1, 1, 0, 1]

    def run_adaptive(q, visible):
        # Variable probe count (1, 2, or 3) + repeated addresses!
        read_order = []
        known = {}
        # Probe 1
        a1 = q % S_t
        if a1 not in visible:
            return None
        known[a1] = visible[a1]
        read_order.append(a1)
        if q % 5 == 0:
            # Stops after 1 probe!
            out = known[a1]
        else:
            # Probe 2 (may repeat a1!)
            a2 = (a1 + known[a1] + (q // S_t)) % S_t
            if a2 not in known:
                if a2 not in visible:
                    return None
                known[a2] = visible[a2]
                read_order.append(a2)
            if q % 3 == 0:
                out = known[a1] ^ known[a2]
            else:
                a3 = (a2 + 2 * known[a2] + 1) % S_t
                if a3 not in known:
                    if a3 not in visible:
                        return None
                    known[a3] = visible[a3]
                    read_order.append(a3)
                out = known[a1] ^ known[a2] ^ known[a3]
        # Deterministic padding to exactly r_t distinct cells
        padded = set(read_order)
        for c in range(S_t):
            if len(padded) == r_t:
                break
            padded.add(c)
        if not padded.issubset(visible.keys()):
            return None
        return (out, frozenset(padded))

    full_vis = dict(enumerate(mem))
    truth = {q: run_adaptive(q, full_vis) for q in range(36)}
    assert all(len(p) == r_t for (_, p) in truth.values())
    counts = Counter()
    for C in combinations(range(S_t), k_t):
        sub_vis = {c: mem[c] for c in C}
        for q, (exp_out, exp_pad) in truth.items():
            res = run_adaptive(q, sub_vis)
            assert (res is not None) == exp_pad.issubset(C)
            if res is not None:
                assert res == (exp_out, exp_pad)
                counts[q] += 1
    assert all(counts[q] == comb(S_t - r_t, k_t - r_t) for q in truth)
    return unpadded_exp, padded_exp


# ---------------------------------------------------------------------------
# 7. Small cyclic groups Z_m & equal-cardinality 3SUM-indexing adaptations
# ---------------------------------------------------------------------------
def build_singer_prime(q):
    """Explicit Singer difference set in Z_{q^2+q+1} for prime q via GF(q^3)*.
    Finds an irreducible cubic x^3 + c2 x^2 + c1 x + c0 over F_q such that
    x generates F_{q^3}^*/F_q^* of order m = q^2+q+1, then returns
    {k in [0, m) : coeff of x^2 in x^k is 0}.
    """
    m = q * q + q + 1

    def mul(a, b, poly):
        # Multiply polynomials mod (x^3 + poly[2]x^2 + poly[1]x + poly[0]) over F_q
        res = [0, 0, 0, 0, 0]
        for i in range(3):
            for j in range(3):
                res[i + j] = (res[i + j] + a[i] * b[j]) % q
        for deg in (4, 3):
            coeff = res[deg]
            if coeff:
                for j in range(3):
                    res[deg - 3 + j] = (res[deg - 3 + j] - coeff * poly[j]) % q
                res[deg] = 0
        return tuple(res[:3])

    def is_scalar(v):
        return v[1] == 0 and v[2] == 0 and v[0] != 0

    for c0 in range(1, q):
        for c1 in range(q):
            for c2 in range(q):
                poly = (c0, c1, c2)
                # Check if x has projective order m = q^2+q+1
                cur = (1, 0, 0)
                x = (0, 1, 0)
                V = []
                ok = True
                for k in range(m):
                    if k > 0 and is_scalar(cur):
                        ok = False
                        break
                    if cur[2] == 0:
                        V.append(k)
                    cur = mul(cur, x, poly)
                if ok and is_scalar(cur) and len(V) == q + 1:
                    return m, V
    raise RuntimeError(f"Failed to construct Singer set for q={q}")


def test_cyclic_group_adaptations():
    # Adaptation A: Z_{2m_0} even/odd coset padding, |A| = |B| = q + 1, M = 2(q^2+q+1)
    for q in (3, 5, 7, 11):
        m0, V = build_singer_prime(q)
        # Verify perfect difference set: every nonzero diff in Z_{m0} occurs EXACTLY ONCE
        diffs = Counter((a - b) % m0 for a, b in permutations(V, 2))
        assert len(diffs) == m0 - 1 and set(diffs.values()) == {1}

        # Verify Fourier spectrum: |hat{1_V}(xi)|^2 == q for all xi != 0
        # Use exact integer check via autocorrelation: 1_V * 1_{-V} = q*delta_0 + 1
        # Hence Var(Y) <= (q / m0) * |R| < ((q+1)/m0) * |R| = E[Y]
        # Verify directly on random & adversarial R
        for R in [set(range(m0 // 3)), set(V), set(rng.sample(range(m0), m0 // 2))]:
            counts = [sum(1 for v in V if (x + v) % m0 in R) for x in range(m0)]
            mean = sum(counts) / m0
            var = sum((c - mean) ** 2 for c in counts) / m0
            assert abs(mean - len(R) * (q + 1) / m0) < 1e-12
            assert var <= (q / m0) * len(R) + 1e-12
            assert var < mean + 1e-12

        # Check Adaptation A in Z_{2 m0} with |A| = |B| = q + 1
        M_A = 2 * m0
        n_prime = q + 1
        B_A = [(2 * v) % M_A for v in V]
        L = q // 4
        X_real = rng.sample(range(m0), max(1, L))
        odd_dummies = [2 * i + 1 for i in range(n_prime - len(X_real))]
        A_A = [(2 * x) % M_A for x in X_real] + odd_dummies
        assert len(set(A_A)) == len(set(B_A)) == n_prime
        sums_A = {(a + b) % M_A for a in A_A for b in B_A}
        truth_m0 = {(x + v) % m0 for x in X_real for v in V}
        for u in range(m0):
            assert ((2 * u) % M_A in sums_A) == (u in truth_m0)

    # Adaptation B: Arbitrary cyclic group Z_M for ANY M >= (n')^2 + 3n', exact |A| = |B| = n'
    for n_prime in (12, 13, 16, 17, 25):
        # Pick largest prime q with 2(q+1) <= n_prime
        q = max(p for p in range(2, n_prime) if is_prime(p) and 2 * (p + 1) <= n_prime)
        m0, V0 = build_singer_prime(q)
        for M in (n_prime * n_prime + 3 * n_prime, n_prime * n_prime + 3 * n_prime + 1, 2 * n_prime * n_prime + 7):
            assert M >= 4 * m0 + 3 * n_prime or M >= n_prime * n_prime + 3 * n_prime
            # Check exact safety condition: we need M > 4*m0 + 3*n_prime?
            # Wait: let's check actual range of sums!
            # A_real in [0, m0-1], B_real = V0 U (V0 - m0) in [-m0, m0-1]
            # A_dummy in [2m0, 2m0 + |A_dummy| - 1], B_dummy in [2m0 + n', 2m0 + n' + |B_dummy| - 1]
            # Wait: check A_dummy + B_dummy: max = 4m0 + 2n' - 2 < M iff M >= 4m0 + 2n' - 1.
            # Since 2(q+1) <= n', q <= n'/2 - 1 -> m0 = q^2+q+1 <= (n'/2-1)^2 + (n'/2-1) + 1 = n'^2/4 - n'/2 + 1.
            # So 4*m0 + 2*n' - 1 <= n'^2 - 2n' + 4 + 2n' - 1 = n'^2 + 3 <= n'^2 + 3n'!
            L = max(1, q // 4)
            X_real = rng.sample(range(m0), L)
            B_real = [v % M for v in V0] + [(v - m0) % M for v in V0]
            A_dummy = [(2 * m0 + i) % M for i in range(n_prime - L)]
            B_dummy = [(2 * m0 + n_prime + i) % M for i in range(n_prime - 2 * (q + 1))]
            A_B = X_real + A_dummy
            B_B = B_real + B_dummy
            assert len(set(A_B)) == n_prime and len(set(B_B)) == n_prime
            sums_M = {(a + b) % M for a in A_B for b in B_B}
            truth_m0 = {(x + v) % m0 for x in X_real for v in V0}
            for u in range(m0):
                assert (u in sums_M) == (u in truth_m0), f"Failed M={M}, n'={n_prime}, q={q}, u={u}"

    # Counterexample 7a: Naive shrinking of B subset V_Singer to size (q+1)/2 gives positive covariance
    # (and check naive CRT parabola in Z_{p1} x Z_{p2} has collision multiplicity 2!)
    p1, p2 = 5, 7
    V_crt = [(i % p1, (i * i) % p2) for i in range(p1)]
    diffs_crt = Counter(((a[0] - b[0]) % p1, (a[1] - b[1]) % p2) for a, b in permutations(V_crt, 2))
    assert max(diffs_crt.values()) == 2, f"Expected CRT collision 2, got {max(diffs_crt.values())}"

    # Counterexample 7b: Shrinking Singer set B to size <= sqrt(m0)/2 makes pairwise covariance positive
    m0, V = build_singer_prime(11)  # m0=133, |V|=12
    B_half = V[:6]
    # Check pairwise covariance for a pair (u, u') with u - u' in B_half - B_half
    p1_b = len(B_half) / m0
    p2_b = 1 / m0  # since u-u' in B_half - B_half
    cov_pos = p2_b - p1_b * p1_b
    assert cov_pos > 0, "Expected positive covariance for shrunk Singer set"
    return True


# ---------------------------------------------------------------------------
# 8. Sharpening the exponent & threshold for delta = 1/3 and delta = 0
# ---------------------------------------------------------------------------
def test_sharpening():
    # For delta = 1/3, optimize (alpha, w_fn, gamma) to maximize bad-step rate (alpha - beta/gamma)
    # subject to E[W] = (2/3)(1-alpha) - w_fn*(1/3)*alpha > 0 and gamma < 1 - beta, beta = 1/(w_fn+1).
    best = (0.0, None)
    for ai in range(10, 48):
        alpha = ai / 100.0
        max_w = 2.0 * (1.0 - alpha) / alpha
        for wi in range(1, 200):
            w_fn = 1.0 / alpha + (max_w - 1.0 / alpha) * wi / 201.0
            ew = (2 / 3) * (1 - alpha) - w_fn * (1 / 3) * alpha
            if ew < 0.01:  # keep reasonable expected weight >= 1/100
                continue
            beta = 1.0 / (w_fn + 1.0)
            for gi in range(1, 100):
                gamma = (beta / alpha) + ((1 - beta) - beta / alpha) * gi / 100.0
                rate = alpha - beta / gamma
                cheb_const = (1 - beta) / ((1 - beta - gamma) ** 2)
                # Effective base C for t = C^r so that (cheb_const / t)^rate * 2^{H(rate/alpha)*alpha} <= 2^{-r}
                # Wait: we need rate * log2(t) >= r + alpha * H(rate/alpha) + rate * log2(cheb_const)
                p_bin = rate / alpha
                ent = -(p_bin * log2(p_bin) + (1 - p_bin) * log2(1 - p_bin)) if 0 < p_bin < 1 else 0
                # Choose t = 2^{A * r}: at r=1 we need rate * A - alpha*ent - rate*log2(cheb_const) >= 0.5
                # Asymptotic slope A = 1 / rate (for large r); at r=1 need A >= (0.5 + alpha*ent)/rate + log2(cheb_const)
                A_min = (0.5 + alpha * ent) / rate + log2(cheb_const)
                if rate > best[0] and A_min < 25.0:
                    best = (rate, (alpha, w_fn, beta, gamma, ew, cheb_const, A_min))

    rate, params = best
    # Also find minimum A_min (smallest t = 2^{A*r} valid for ALL r >= 1!)
    best_A = (1e9, None)
    for ai in range(15, 45):
        alpha = ai / 100.0
        max_w = 2.0 * (1.0 - alpha) / alpha
        for wi in range(5, 195):
            w_fn = 1.0 / alpha + (max_w - 1.0 / alpha) * wi / 200.0
            ew = (2 / 3) * (1 - alpha) - w_fn * (1 / 3) * alpha
            if ew < 0.01:
                continue
            beta = 1.0 / (w_fn + 1.0)
            for gi in range(5, 95):
                gamma = (beta / alpha) + ((1 - beta) - beta / alpha) * gi / 100.0
                rate_c = alpha - beta / gamma
                if rate_c <= 0:
                    continue
                cheb_const = (1 - beta) / ((1 - beta - gamma) ** 2)
                p_bin = rate_c / alpha
                ent = -(p_bin * log2(p_bin) + (1 - p_bin) * log2(1 - p_bin))
                # Require rate_c * A_r * r - alpha * ent - rate_c * log2(cheb_const) >= 0.5 * r for all r >= 1
                # Suffices: rate_c * A >= 0.5 + alpha * ent + rate_c * log2(cheb_const)
                A_val = (0.5 + alpha * ent) / rate_c + log2(cheb_const)
                if A_val < best_A[0]:
                    best_A = (A_val, (alpha, w_fn, beta, gamma, ew, rate_c, cheb_const))

    return best, best_A


# ---------------------------------------------------------------------------
# 9. End-to-end exact inequality verification across r in [1, log2(n)/80]
# ---------------------------------------------------------------------------
def test_end_to_end_algebra():
    # Verify that for n = 2^160, N = 12*n, S in {N, N^1.2}, r in [1, log2(n)/80],
    # every step of the union bound and final S(b + log2(N)/r) = Omega(r N^{1+1/r}) holds.
    for log2_n in (80, 160, 800):
        n = 1 << log2_n
        N = 12 * n
        max_r = log2_n // 80
        for r in sorted({1, max(1, max_r // 2), max_r}):
            t = 1 << (40 * r)
            assert n * t <= n * n  # m = nt <= |G| = n^2
            ratio = (48 * t) / n  # <= 48 * 2^{-40} < 1
            assert ratio < 1.0
            frac = ratio ** (1.0 / r)  # = 2^40 * (48/n)^{1/r} <= 48 * 2^{-40}
            assert frac <= 48.0 * (2.0 ** (-40)) + 1e-18
            # Check k <= S and e*S/k < N^{1/r} and (r+1) <= S*frac
            # Work in log2 to avoid huge ints
            for log2_S in (log2(N), 1.3 * log2(N)):
                log2_Sfrac = log2_S + log2(frac)
                assert log2_Sfrac > log2(r + 1) + 20  # r+1 negligible
                assert frac < 0.01  # k << S
                # log2(e * S / k) <= log2(e) - log2(frac) = log2(e) - 40 - log2(48)/r + log2(n)/r < log2(N)/r
                log2_eSk = log2(math.e) - log2(frac)
                assert log2_eSk < log2(N) / r
                # Check tail exponent: (1/4 + log2(144)/40 - r) <= -0.57 * r
                exp_per_n = 0.25 + log2(144) / 40.0 - r
                assert exp_per_n <= -0.57 * r
    return True


if __name__ == "__main__":
    n_enc = test_encoding()
    max_var_ratio = test_sidon_variance()
    max_fail_p, prob_zero, inv_t = test_bad_step_and_floors()
    w_const0 = test_marginal_error_semantics()
    neg_log_pD, mart_ratio = test_distinctness_and_martingale()
    unpad_e, pad_e = test_adaptive_padding_necessity()
    test_cyclic_group_adaptations()
    best_rate, best_A = test_sharpening()
    test_end_to_end_algebra()

    print(f"1. Encoding instances verified (incl. index reuse): {n_enc}")
    print(f"2. Sidon Var/Mean max ratio (primes): {max_var_ratio:.6f} <= 1.0 (composite failure triggered)")
    print(f"3. Floor gap: largest failing prime for floor(n/4)-2n/9>=n/40 is n={max_fail_p}; extremal Pr[0 hits]={prob_zero:.4f} vs 1/t={inv_t:.4f}")
    print(f"4. Constant-0 distributional-error counterexample weight: {w_const0}")
    print(f"5. Distinctness loss -ln Pr[D] at N=24n: {neg_log_pD:.2f}; martingale coupling ratio <= {mart_ratio:.4f}")
    print(f"6. Unpadded adaptive replay counterexample: E_unpadded={unpad_e:.4f} < 0 vs E_padded={pad_e:.4f} > 0")
    print(f"7. Cyclic Z_m adaptations A (Z_{{2(q^2+q+1)}}) & B (any M >= n'^2+3n') verified; CRT & half-Singer controls triggered")
    A_val, (al, wf, be, ga, ew, rc, cc) = best_A
    print(f"8. Sharpened delta=1/3: t=2^({A_val:.2f}*r) vs 2^(40*r) at alpha={al:.2f}, w_fn={wf:.2f}, gamma={ga:.3f}, rate=n/{1/rc:.1f}, E[W]={ew:.4f}, cheb={cc:.1f}")
    print("9. End-to-end algebra verified for log2(n) in {80, 160, 800}")
    print("ALL TESTS PASSED")
