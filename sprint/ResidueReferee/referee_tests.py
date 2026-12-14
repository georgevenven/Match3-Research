#!/usr/bin/env python3
"""
Adversarial referee test suite for sprint/residue_span.md and its use of
sprint/uniform_grid.md (and grid_depth.md).

Pure Python 3 (stdlib only). Verifies all audit checks, edge-case attacks,
prime-valuation design matrix sharpenings, higher-multiplicity prime powers,
the F_q^3 line-design barrier theorem, and mid-scale spread / gap truncation.
"""

import math
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# Basic number theory & exact linear algebra helpers
# ---------------------------------------------------------------------------

def primes_up_to(n):
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : n + 1 : i] = b"\x00" * len(sieve[i * i : n + 1 : i])
    return [i for i, v in enumerate(sieve) if v]


def prime_powers_up_to(n):
    out = []
    for p in primes_up_to(n):
        pk = p
        k = 1
        while pk <= n:
            out.append((p, k, pk))
            pk *= p
            k += 1
    return out


def v_p(n, p):
    if n == 0:
        return math.inf
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def sparse_rank_mod(rows, mod=1_000_000_007):
    """Exact rank over F_mod of sparse row dicts {col: val}."""
    pivots = {}
    for r in rows:
        row = {c: v % mod for c, v in r.items() if v % mod != 0}
        while row:
            c = min(row)
            if c in pivots:
                factor = row[c]
                prow = pivots[c]
                for pc, pv in prow.items():
                    nv = (row.get(pc, 0) - factor * pv) % mod
                    if nv:
                        row[pc] = nv
                    elif pc in row:
                        del row[pc]
            else:
                inv = pow(row[c], mod - 2, mod)
                pivots[c] = {pc: (pv * inv) % mod for pc, pv in row.items()}
                break
    return len(pivots)


def build_residue_rows(J, moduli_with_mult, mod=1_000_000_007):
    """Build rows for sum_{j = b mod m} c_j * j^u = 0 for 0 <= u < mult."""
    rows = []
    for m, mult in moduli_with_mult:
        if mult <= 0:
            continue
        buckets = {}
        for idx, j in enumerate(J):
            buckets.setdefault(j % m, []).append((idx, j))
        for items in buckets.values():
            for u in range(mult):
                rows.append({idx: pow(j % mod, u, mod) for idx, j in items})
    return rows


# ---------------------------------------------------------------------------
# TEST 1: Known alternative support & input-dependent key grid attack/fix
# ---------------------------------------------------------------------------

def test_1_alternative_support_and_grid_step():
    # Disjointness encoding (uniform_grid.md Sec 6): N rows, n = floor(N/4).
    for N in [16, 40, 100]:
        n = N // 4
        # Alice: n slots (2 alts each) + 1 target + (N - 2n - 1) padding
        # Bob: n slots (2 alts each)
        total_candidates = 2 * n + 2 * n + 1 + (N - 2 * n - 1)
        assert total_candidates == N + 2 * n <= 2 * N

    # Attack demo: input-dependent grid step g = 1/D_k (uniform_grid.md line 16).
    # Suppose Alice slot 0 has key 0 (bit 0) or 1/3 (bit 1); Bob slot 0 has key 1 (bit 0)
    # or 2/5 (bit 1); target has key 0.
    # On actual input (x=0, y=1): active keys are {0, 2/5}, so true grid step is g = 2/5
    # (or 1/5). Inactive candidate 1/3 lies inside [0, 2/5] = [k_min, k_max],
    # yet (1/3 - 0) / (1/5) = 5/3 is NOT an integer!
    k_min, k_max = Fraction(0), Fraction(2, 5)
    active_keys = [Fraction(0), Fraction(2, 5)]
    inactive_key = Fraction(1, 3)
    assert k_min <= inactive_key <= k_max
    # Active key-difference gcd:
    diffs = [abs(k - k_max) for k in active_keys if k != k_max]
    # gcd of rationals p_i/q_i = gcd(p_i) / lcm(q_i)
    g_num = math.gcd(*[d.numerator for d in diffs])
    g_den = math.lcm(*[d.denominator for d in diffs])
    g = Fraction(g_num, g_den)
    assert g == Fraction(2, 5)
    ratio_inactive = (k_max - inactive_key) / g
    assert ratio_inactive.denominator != 1  # off-grid! Must discard using exchanged g.
    print("[PASS] Test 1: Alternative support count (<= 3N/2 <= 2N) & input-dependent grid-step attack/fix verified.")


# ---------------------------------------------------------------------------
# TEST 2: Varying masses, common denominators, normalization & tightness
# ---------------------------------------------------------------------------

def test_2_varying_masses_and_denominators():
    N, a = 12, 2
    M = N ** a  # 144
    # Construct worst-case varying masses with irrational global scale alpha = pi
    # Pre-scaled: a_i = alpha * p_i / D, a_i v_i = alpha * q_i / D, D <= M.
    alpha = math.pi
    D = M  # 144
    # Target row has p_target = 13, q_target = -7; Alice max p_A = 143, Bob max p_B = 144
    alice_p = [143, 1, 13, 50, 70, 80]
    alice_q = [144, -144, -7, 144, -144, 100]
    bob_p = [144, 2, 3, 100, 110, 120]
    bob_q = [-144, 144, -144, 144, -144, 144]

    all_p = alice_p + bob_p
    all_q = alice_q + bob_q
    p_max = max(all_p)
    assert p_max == 144 <= M

    # Normalize by a_max = alpha * p_max / D
    a_tilde = [Fraction(p, p_max) for p in all_p]
    av_tilde = [Fraction(q, p_max) for q in all_q]
    assert all(Fraction(1, M) <= x <= 1 for x in a_tilde)
    assert all(abs(x) <= M for x in av_tilde)

    # Verify target-row deterministic normalization matches a_max normalization
    p_target = alice_p[2]  # 13
    a_A_over_t = Fraction(max(alice_p), p_target)
    a_B_over_t = Fraction(max(bob_p), p_target)
    max_over_t = max(a_A_over_t, a_B_over_t)
    assert max_over_t == Fraction(p_max, p_target)
    for p, at in zip(all_p, a_tilde):
        assert Fraction(p, p_target) / max_over_t == at

    # Check y_0 and c_j = B_j - y_0 A_j common denominator & ||P||_1
    P_tot = sum(all_p)
    Q_tot = sum(all_q)
    Z1 = sum(a_tilde)
    T1 = sum(av_tilde)
    y0 = T1 / Z1
    assert y0 == Fraction(Q_tot, P_tot)
    # y_0 denominator can exceed N^a when gcd(Q_tot, P_tot) is small
    # Create explicit case where denom(y_0) > N^a:
    p_big = [M] * (N - 1) + [M - 1]  # sum = N*M - 1 = 1727, prime to 1
    q_big = [1] + [0] * (N - 1)
    y0_big = Fraction(sum(q_big), sum(p_big))
    assert y0_big.denominator == N * M - 1 > M  # exceeds N^a, bounded by N^{a+1}

    # Verify c_j denominator divides D_c = p_max * P_tot <= N^{2a+1}
    # and cleared integer polynomial has ||P||_1 <= 2 * N^{2a+2}
    D_c = p_max * P_tot
    assert D_c <= N ** (2 * a + 1)
    c_j = [av - y0 * at for av, at in zip(av_tilde, a_tilde)]
    c_int = [x * D_c for x in c_j]
    assert all(x.denominator == 1 for x in c_int)
    # Tighter clearing (cancelling p_max): c'_j = P_tot * q_i - Q_tot * p_i
    c_prime = [P_tot * q - Q_tot * p for p, q in zip(all_p, all_q)]
    assert sum(c_prime) == 0
    l1_norm = sum(abs(x) for x in c_prime)
    assert l1_norm <= 2 * (N ** (2 * a + 2))
    # Near-tightness check: half rows have p=M, q=M; half have p=1, q=-M (or p=M, q=-M)
    # Put p = [M]*N, q = [M]*(N//2 + 1) + [-M]*(N//2 - 1) -> P_tot = N*M, Q_tot = 2M
    # Put p = [M]*(N-1) + [1], q = [M]*(N-1) + [-M] -> |P_tot*q_N - Q_tot*p_N| ~ N*M^2
    # Put p = [M]*N, q = [M]*(N//2) + [-M]*(N//2) gives Q_tot=0, ||P||_1 = N^2 M^2 = N^{2a+2}!
    p_tight = [M] * N
    q_tight = [M] * (N // 2) + [-M] * (N // 2)
    P_t, Q_t = sum(p_tight), sum(q_tight)
    l1_tight = sum(abs(P_t * q - Q_t * p) for p, q in zip(p_tight, q_tight))
    assert l1_tight == N ** (2 * a + 2)  # matches 2 N^{2a+2} up to factor 2!
    print(f"[PASS] Test 2: Varying masses, D_c <= N^(2a+1), denom(y0)={y0_big.denominator} > N^a={M}, "
          f"and ||P||_1 tightness ({l1_tight} = N^(2a+2)) verified.")


# ---------------------------------------------------------------------------
# TEST 3: Adaptive comparisons, partial-sum universe size, & O_a(ell) moment test
# ---------------------------------------------------------------------------

def test_3_adaptive_partial_sums_and_moment_fingerprint():
    # Simulate n = 6 bits per side (2^6 = 64 inputs each), arbitrary local maps,
    # public transcript fixing y_0 and normalization ratio r_norm = a_A / a_B.
    n = 6
    rng = random.Random(12345)
    # Each row i has two candidate (j, a, v) tuples (arbitrary reals!)
    alice_rows = [
        [(rng.randint(0, 50), rng.uniform(0.1, 10.0), rng.uniform(-5.0, 5.0)) for _ in range(2)]
        for _ in range(n)
    ]
    bob_rows = [
        [(rng.randint(0, 50), rng.uniform(0.1, 10.0), rng.uniform(-5.0, 5.0)) for _ in range(2)]
        for _ in range(n)
    ]
    # Suppose transcript announces r_norm = 0.75 (a_B > a_A) and an adaptive query vector h
    r_norm = 0.75
    y0_pub = Fraction(3, 7)
    # Even on an OFF-PATH impossible transcript (where r_norm doesn't match actual a_A/a_B),
    # defining v_A(x', pi) over ALL x' in {0,1}^n yields a well-defined universe of size <= 2^{n+1}.
    h_vec = [rng.uniform(-1, 1) for _ in range(5)]  # 5 adaptive Taylor/moment statistics

    V_A = set()
    for x in range(1 << n):
        chosen = [alice_rows[i][(x >> i) & 1] for i in range(n)]
        a_A = max(item[1] for item in chosen)
        # Normalized Alice stats: r_norm * sum_i (a_i/a_A) * (v_i - y0) * j_i^k
        stats = [
            sum(r_norm * (a_i / a_A) * (v_i - float(y0_pub)) * (j_i ** k) for j_i, a_i, v_i in chosen)
            for k in range(5)
        ]
        V_A.add(sum(h * s for h, s in zip(h_vec, stats)))

    V_B = set()
    for y in range(1 << n):
        chosen = [bob_rows[i][(y >> i) & 1] for i in range(n)]
        a_B = max(item[1] for item in chosen)
        stats = [
            sum((a_i / a_B) * (v_i - float(y0_pub)) * (j_i ** k) for j_i, a_i, v_i in chosen)
            for k in range(5)
        ]
        V_B.add(-sum(h * s for h, s in zip(h_vec, stats)))

    V = V_A | V_B
    assert len(V_A) <= (1 << n)
    assert len(V_B) <= (1 << n)
    assert len(V) <= (1 << (n + 1))

    # Verify O_a(ell)-bit randomized equality fingerprint for testing ALL M_0 moments simultaneously!
    # Suppose c'_A + c'_B has exact integer entries, M_0 = 20, j up to 10^4.
    M0 = 20
    J = [0, 3, 7, 15, 31, 100, 1000]
    cA = [5, -12, 8, 4, -9, 3, 1]
    cB_eq = [-x for x in cA]  # exact zero moments
    cB_neq = list(cB_eq)
    cB_neq[-1] += 1  # fails moment test

    # Random prime-modulus polynomial-hash fingerprint: pick random prime q and random r in F_q,
    # send H_A = sum_{i=0}^{M0-1} S_A(i) r^i mod q = sum_j cA_j * (sum_{i=0}^{M0-1} (j*r)^i) mod q.
    q_mod = 1_000_000_007  # O(log N) bits!
    trials = 200
    false_pos = 0
    for _ in range(trials):
        r = rng.randrange(1, q_mod)
        # Note: Alice computes geometric sum locally in O(|J| * M0) or O(|J| log M0) mod q!
        def fp(coeffs):
            acc = 0
            for j, c in zip(J, coeffs):
                jr = (j * r) % q_mod
                # sum_{i=0}^{M0-1} jr^i mod q_mod
                if jr == 1:
                    gsum = M0 % q_mod
                else:
                    gsum = (pow(jr, M0, q_mod) - 1) * pow((jr - 1) % q_mod, q_mod - 2, q_mod) % q_mod
                acc = (acc + c * gsum) % q_mod
            return acc

        assert (fp(cA) + fp(cB_eq)) % q_mod == 0  # zero false negative!
        if (fp(cA) + fp(cB_neq)) % q_mod == 0:
            false_pos += 1
    assert false_pos == 0
    print(f"[PASS] Test 3: Adaptive partial-sum universe |V|={len(V)} <= 2^(n+1)={1<<(n+1)} & "
          f"O_a(ell)-bit simultaneous M_0-moment fingerprint (0/{trials} false positives) verified.")


# ---------------------------------------------------------------------------
# TEST 4: Index shifts, negative queries, Hasse/binomial Taylor jet & Cauchy constants
# ---------------------------------------------------------------------------

def test_4_index_shifts_and_hasse_jet():
    # Construct S(X) = (X - 1)^m * Q(X) with m = 5, exact rational coefficients with denom D_c = 12
    # Keys k_i in {10, 13, 17, 22, 29, 35, 41}, m = 5
    # Start with P(X) = (X - 1)^5 * (X^3 + 2X - 5) on integer exponents
    # Expand P(X) = sum c'_j X^j
    poly = {0: 1}
    for _ in range(5):
        nxt = {}
        for deg, coeff in poly.items():
            nxt[deg + 1] = nxt.get(deg + 1, 0) + coeff
            nxt[deg] = nxt.get(deg, 0) - coeff
        poly = nxt
    # Multiply by (X^3 + 2X - 5)
    P = {}
    for deg, coeff in poly.items():
        for d2, c2 in [(3, 1), (1, 2), (0, -5)]:
            P[deg + d2] = P.get(deg + d2, 0) + coeff * c2
    P = {d: c for d, c in P.items() if c != 0}

    D_c = 12
    # Shift keys to k_i = 100 + j (positive query shift: j = k_max - k_i; negative query: j' = k_i - k_min)
    k_vals = sorted(100 + j for j in P)
    k_min, k_max = k_vals[0], k_vals[-1]
    c_pos = {k_max - (100 + j): Fraction(c, D_c) for j, c in P.items()}
    c_neg = {(100 + j) - k_min: Fraction(c, D_c) for j, c in P.items()}

    # 1. Verify algebraic equivalence of zero moments for both shifts!
    for i in range(5):
        assert sum(c * (j ** i) for j, c in c_pos.items()) == 0
        assert sum(c * (j ** i) for j, c in c_neg.items()) == 0
    m5_pos = sum(c * (j ** 5) for j, c in c_pos.items())
    m5_neg = sum(c * (j ** 5) for j, c in c_neg.items())
    assert m5_pos != 0 and m5_neg != 0
    assert m5_pos == -m5_neg  # (-1)^5 reflection!

    # 2. Verify Hasse / binomial leading Taylor coefficient alpha_m = sum c_j * C(j, m)
    # equals m5 / m! AND has denominator dividing D_c (NO m! in denominator!).
    alpha_pos = sum(c * math.comb(j, 5) for j, c in c_pos.items())
    alpha_neg = sum(c * math.comb(j, 5) for j, c in c_neg.items())
    assert alpha_pos == m5_pos / math.factorial(5)
    assert alpha_neg == m5_neg / math.factorial(5)
    assert (alpha_pos * D_c).denominator == 1
    assert (alpha_neg * D_c).denominator == 1
    assert abs(alpha_pos) >= Fraction(1, D_c)

    # 3. Verify explicit Cauchy contour inequality constants (residue_span.md line 57)
    # For N=10^4, a=2, M_0=465, B_lambda=500:
    N, a, M0, B = 10_000, 2, 465, 500
    ell = math.log(2 * N)
    # Lower bound on log|G_0^(m)(0)/m!| >= -((a+1)*M0 + 2a + 1)*ell
    log_lb = -((a + 1) * M0 + 2 * a + 1) * ell
    u = math.ceil((8 * B + ((a + 1) * M0 + 4 * a + 5) * ell) / math.log(2))
    L = math.ceil((3 * a + 2) * u * ell + ((a + 1) * M0 + 2 * a + 4) * ell)
    # Remainder term: log(3 * N^(2a+2)) + 8*B - u*ln(2)
    log_rem = math.log(3) + (2 * a + 2) * math.log(N) + 8 * B - u * math.log(2)
    # Lagrange term: log(u) + (u - 1)*(log(3) + 3a*log(N)) - L
    log_lag = math.log(u) + (u - 1) * (math.log(3) + 3 * a * math.log(N)) - L
    assert log_rem < log_lb - math.log(2)
    assert log_lag < log_lb - math.log(2)
    print(f"[PASS] Test 4: Reflection equivalence, Hasse coefficient alpha_5={alpha_pos} (denom | {D_c}, no 5! loss), "
          f"and explicit Cauchy bounds (u={u}, L={L}) verified.")


# ---------------------------------------------------------------------------
# TEST 5: Finite-N threshold check for residue_span.md vs exact cyclotomic cutoff
# ---------------------------------------------------------------------------

def test_5_finite_N_thresholds():
    # residue_span.md uses p <= M_0 / ell^2 where M_0 = ceil(N^{2/3}), ell = ln(2N).
    # Find exact smallest N where M_0 / ell^2 >= 2 (nonempty prime set):
    first_nonempty_orig = next(
        N for N in range(2, 10000)
        if math.ceil(N ** (2 / 3)) / (math.log(2 * N) ** 2) >= 2
    )
    assert first_nonempty_orig > 1000  # specifically 1387

    # Also find when p^{M_0} > ||P||_1^{p-1} actually holds for ALL p <= M_0 / ell^2 at a=2
    # (note: ||P||_1 <= 2 N^{2a+2}):
    a_test = 2
    first_valid_orig_a2 = None
    for N in range(first_nonempty_orig, 500_000, 100):
        ell = math.log(2 * N)
        M0 = math.ceil(N ** (2 / 3))
        ps = primes_up_to(int(M0 / (ell ** 2)))
        log_norm = math.log(2) + (2 * a_test + 2) * math.log(N)
        if ps and all(M0 * math.log(p) > (p - 1) * log_norm for p in ps):
            first_valid_orig_a2 = N
            break
    assert first_valid_orig_a2 is not None

    # Compare with exact cyclotomic condition: phi(p^k) < M_0 * ln(p) / ln(2 * N^{2a+2})
    # Check at N = 1000, a = 1:
    N, a = 1000, 1
    M0 = math.ceil(N ** (2 / 3))  # 100
    log_norm = math.log(2) + (2 * a + 2) * math.log(N)
    elig_p_orig = primes_up_to(int(M0 / (math.log(2 * N) ** 2)))  # floor(100/57.8) = 1 -> EMPTY!
    elig_pp_exact = [
        (p, k, pk)
        for p, k, pk in prime_powers_up_to(M0)
        if (pk // p) * (p - 1) * log_norm < M0 * math.log(p)
    ]
    assert len(elig_p_orig) == 0
    assert len(elig_pp_exact) >= 5  # already nonempty at N=1000!
    norm_bound = 2 * (N ** (2 * a + 2))
    for p, k, pk in elig_pp_exact:
        phi = (pk // p) * (p - 1)
        assert M0 * math.log(p) > phi * math.log(norm_bound)
    print(f"[PASS] Test 5: Finite-N threshold check: orig cutoff empty until N={first_nonempty_orig} "
          f"(valid for a=2 by N={first_valid_orig_a2}); exact prime-power cutoff already has "
          f"{len(elig_pp_exact)} moduli at N={N}, a={a}.")


# ---------------------------------------------------------------------------
# TEST 6: Prime-Valuation Weighted Design Matrix A_val vs residue_span.md A_p
# ---------------------------------------------------------------------------

def test_6_prime_valuation_design_matrix():
    # Exact check of von Mangoldt / prime-valuation Gram matrix G = A_val^T A_val
    # on a concrete set J subset [0, N^a] and asymptotic comparison of bounds.
    N, a = 100_000, 2
    ell = math.log(2 * N)
    M0 = math.ceil(N ** (2 / 3))  # 2155
    log_norm = math.log(2) + (2 * a + 2) * math.log(N)

    # 1. residue_span.md prime set: p <= M0 / ell^2
    P_orig = int(M0 / (ell ** 2))
    primes_orig = primes_up_to(P_orig)
    t_orig = len(primes_orig)
    bound_orig = (2 * N) * (2 * N - 1) * ((a * math.log2(N)) ** 2) / (t_orig ** 2)

    # 2. Prime-valuation weighted matrix A_val: all prime powers p^k with phi(p^k) < M0 ln(p) / log_norm
    elig_pp = []
    for p, k, pk in prime_powers_up_to(M0):
        phi = (pk // p) * (p - 1)
        if phi * log_norm < M0 * math.log(p):
            elig_pp.append((p, k, pk))
    T_val = sum(math.log(p) for p, _, _ in elig_pp)
    bound_val = (2 * N) * (2 * N - 1) * ((a * math.log(N)) ** 2) / (T_val ** 2)

    improvement_ratio = bound_orig / bound_val
    assert T_val > 10 * t_orig  # huge gain from eliminating 1/ell^3 loss!
    assert improvement_ratio > 100  # massive sharpening at N = 10^5

    # 3. Verify exact Gram matrix identity on a concrete subset J of size 40 in [0, 10^6]
    rng = random.Random(77)
    J = sorted(rng.sample(range(1_000_000), 40))
    pp_small = prime_powers_up_to(30)
    k_max = {}
    for p, k, _ in pp_small:
        k_max[p] = max(k_max.get(p, 0), k)
    T_exact = sum(math.log(p) for p, _, _ in pp_small)
    s = len(J)
    G = [[0.0] * s for _ in range(s)]
    for i in range(s):
        G[i][i] = T_exact
        for j in range(i + 1, s):
            diff = abs(J[i] - J[j])
            val = sum(min(v_p(diff, p), k_max[p]) * math.log(p) for p in k_max)
            # Check direct row-dot-product equality
            dot = sum(math.log(p) for p, _, pk in pp_small if diff % pk == 0)
            assert abs(val - dot) < 1e-12
            assert val <= math.log(diff) + 1e-12
            G[i][j] = G[j][i] = val

    # Verify mean-centered Frobenius bound <= uncentered Frobenius bound
    off_vals = [G[i][j] for i in range(s) for j in range(s) if i != j]
    frob_uncentered = sum(v * v for v in off_vals)
    mu = sum(off_vals) / len(off_vals)
    frob_centered = sum((v - mu) ** 2 for v in off_vals)
    assert frob_centered <= frob_uncentered
    assert mu < T_exact
    print(f"[PASS] Test 6: Prime-valuation design matrix at N={N}, a={a}: "
          f"t_orig={t_orig} vs T_val={T_val:.1f} (bound sharpened by {improvement_ratio:.1f}x); "
          f"exact G_ij = sum min(v_p, k_p) ln p <= ln|j-j'| verified.")


# ---------------------------------------------------------------------------
# TEST 7: Higher-multiplicity prime-power theorem & 8D-primorial-cube test
# ---------------------------------------------------------------------------

def test_7_higher_multiplicity_and_primorial_cube():
    # 1. Verify algebraically: if (X-1)^M0 | P(X) and Phi_{p^k}(X)^r | P(X) for r <= M0,
    # then sum_{j = b mod p^k} c_j * j^u = 0 for all 0 <= b < p^k, 0 <= u < r.
    # Build P(X) = (X^{p^k} - 1)^r * (X^5 - 3X^2 + 7) for p=2, k=2 (p^k=4), r=3.
    pk, r = 4, 3
    poly = {5: 1, 2: -3, 0: 7}
    for _ in range(r):
        nxt = {}
        for d, c in poly.items():
            nxt[d + pk] = nxt.get(d + pk, 0) + c
            nxt[d] = nxt.get(d, 0) - c
        poly = nxt
    for b in range(pk):
        for u in range(r):
            s_bu = sum(c * (j ** u) for j, c in poly.items() if j % pk == b)
            assert s_bu == 0
    # And u = r should NOT all vanish:
    assert any(sum(c * (j ** r) for j, c in poly.items() if j % pk == b) != 0 for b in range(pk))

    # 2. Verify the 8D-primorial-cube near-obstruction (s = 256):
    # P(X) = prod_{i=0}^7 (X^{d_i} - 1) vanishes at ALL primes p <= 67,
    # yet fails prime powers and higher multiplicities!
    ds = [2 * 3 * 5 * 7, 11 * 13 * 17, 19 * 23, 29 * 31, 37 * 41, 43 * 47, 53 * 59, 61 * 67]
    J_cube = sorted({sum(ds[i] for i in range(8) if (mask >> i) & 1) for mask in range(256)})
    assert len(J_cube) == 256
    P_max = 65
    ps = primes_up_to(P_max)
    pps = [pk for _, _, pk in prime_powers_up_to(P_max)]
    ker_p = 256 - sparse_rank_mod(build_residue_rows(J_cube, [(p, 1) for p in ps]))
    ker_pp = 256 - sparse_rank_mod(build_residue_rows(J_cube, [(m, 1) for m in pps]))
    ker_hm = 256 - sparse_rank_mod(build_residue_rows(J_cube, [(p, max(1, P_max // p)) for p in ps]))
    assert ker_p >= 1   # prime-only matrix STILL has a kernel vector even though sum(p)=501 >> 256!
    assert ker_pp == 0  # prime powers kill it completely!
    assert ker_hm == 0  # higher multiplicities kill it completely!
    print(f"[PASS] Test 7: Higher-multiplicity prime-power constraints verified; "
          f"8D-primorial-cube at P={P_max} (sum p={sum(ps)}>256): ker(p)={ker_p}, ker(p^k)={ker_pp}, ker(p+mom)={ker_hm}.")


# ---------------------------------------------------------------------------
# TEST 8: Sharp Barrier Theorem — F_q^3 Line-Design Obstruction
# ---------------------------------------------------------------------------

def test_8_fq3_line_design_barrier():
    """
    For prime q, construct s = q^3 points in F_q^3 and the incidence matrix A
    of t = (q + 1 - Z) * q parallel classes of lines obtained by removing Z = q // 2
    lines through O = [0:0:1] in PG(2, q).
    Verify:
      1. Every column has weight t (diagonal of A^T A is t).
      2. Every pair of distinct points collides on at most d = 1 line (G_ij in {0, 1}).
      3. Exact kernel dimension over F_mod equals Z * (q - 1) = Theta(s^{2/3}) = Theta(s^2 / t^2).
    """
    results = []
    for q in [3, 5, 7]:
        s = q ** 3
        Z = q // 2
        # Projective directions PG(2, q): canonical representatives (a, b, c) with first nonzero = 1
        # Lines through O = (0, 0, 1) in PG(2, q) correspond to ratios [a:b] in PG(1, q):
        # namely {(a, b, c) : c in F_q} union {O}.
        # Remove O and Z such lines (say the first Z values of [a:b]):
        pg1 = [(0, 1)] + [(1, b) for b in range(q)]  # q + 1 lines through O
        kept_pg1 = pg1[Z:]  # q + 1 - Z lines through O
        directions = [(a, b, c) for (a, b) in kept_pg1 for c in range(q)]
        t = len(directions)
        assert t == (q + 1 - Z) * q

        # Index points of F_q^3 as 0..q^3-1
        pts = [(x, y, z) for x in range(q) for y in range(q) for z in range(q)]
        pt_id = {pt: idx for idx, pt in enumerate(pts)}

        # Build partition rows: each direction v partitions F_q^3 into q^2 lines of size q
        rows = []
        col_deg = [0] * s
        pair_hits = {}
        for v in directions:
            seen = set()
            for pt in pts:
                if pt in seen:
                    continue
                line = []
                for lam in range(q):
                    p2 = ((pt[0] + lam * v[0]) % q, (pt[1] + lam * v[1]) % q, (pt[2] + lam * v[2]) % q)
                    seen.add(p2)
                    line.append(pt_id[p2])
                assert len(line) == q
                rows.append({idx: 1 for idx in line})
                for idx in line:
                    col_deg[idx] += 1
                if q <= 5:  # exact pair check for q=3, 5
                    for i1 in range(len(line)):
                        for i2 in range(i1 + 1, len(line)):
                            u1, u2 = min(line[i1], line[i2]), max(line[i1], line[i2])
                            pair_hits[(u1, u2)] = pair_hits.get((u1, u2), 0) + 1

        assert all(deg == t for deg in col_deg)
        if q <= 5:
            assert max(pair_hits.values()) == 1  # d = 1 exact!

        rk = sparse_rank_mod(rows)
        ker = s - rk
        expected_ker = Z * (q - 1)
        assert ker == expected_ker, f"q={q}: got ker={ker}, expected {expected_ker}"
        frob_ub = (s * (s - 1)) / (t ** 2)
        results.append((q, s, t, ker, frob_ub))

    summary = "; ".join(f"q={q}: s={s}, t={t}, ker={k} (Frob UB={ub:.1f})" for q, s, t, k, ub in results)
    print(f"[PASS] Test 8: F_q^3 Line-Design Barrier Theorem exact match (d=1, ker = Z(q-1) = Theta(s^(2/3))): {summary}.")


# ---------------------------------------------------------------------------
# TEST 9: Mid-scale spread removal, Empty-Shell Gap Truncation & Cascade Obstruction
# ---------------------------------------------------------------------------

def test_9_mid_scale_spread_and_gap_truncation():
    # 1. Mid-scale spread example: U = N^4, actual queries have |q| = 1 (huge spread N^4!)
    #    and |q| = N^{-4} (spread 1), no mid-band queries.
    N, a = 1000, 4
    U = N ** a  # 10^12
    M0 = math.ceil(N ** (2 / 3))  # 100
    actual_qs = [Fraction(1, 1), Fraction(2, 1), Fraction(1, U)]
    B_global = max(abs(q) * U for q in actual_qs)  # 2 * 10^12
    B_mid = max(min(abs(q) * U, Fraction(1, abs(q))) for q in actual_qs)  # 1!
    assert B_global == 2 * U
    assert B_mid == 1
    # Per-interval cost: min(1 + Q*U + M0, 1 + 1/Q) <= M0 + 1 + B_mid = 102 << sqrt(U) = 10^6!
    for q in actual_qs:
        Q = 2 ** math.floor(math.log2(float(q)))
        cost = min(1 + Q * U + M0, 1 + 1 / Q)
        assert cost <= M0 + 2 * float(B_mid) + 2

    # 2. Empty-Shell Gap Truncation verification:
    #    Scaled exponents x_r = Q * j_r in [0, 5] union [5000, 10^6] with L = 400.
    #    Truncation error <= N^{a+1} * exp(-5000) << exp(-2*L) = exp(-800).
    x_near = [0.0, 0.1, 1.5, 5.0]
    x_far = [5000.0, 100_000.0, 1_000_000.0]
    L_val = 400.0
    log_trunc_err = (a + 1) * math.log(N) - min(x_far)  # ~ 34.5 - 5000 = -4965.5
    assert log_trunc_err < -2 * L_val - 100
    # Near span is only 5.0 (independent of max(x_far) = 10^6!).

    # 3. Geometric-Shell Cascade count: number of shells (M0 * Gamma^k, M0 * Gamma^{k+1}]
    #    needed to span [M0, N^{2a}] is O_a(log N / log log N) << N.
    Gamma = math.log(2 * N) ** 3
    num_shells = math.ceil(math.log((N ** (2 * a)) / M0) / math.log(Gamma))
    assert num_shells < N // 10  # adversary can easily populate EVERY shell!
    print(f"[PASS] Test 9: Mid-scale spread B_mid={B_mid} vs B_global={B_global} (per-interval <= {M0+4}), "
          f"gap truncation verified, and geometric-shell cascade has only {num_shells} shells << N={N}.")


# ---------------------------------------------------------------------------
# TEST 10: Pigeonhole / Siegel sparse vanishing-order lower bound check
# ---------------------------------------------------------------------------

def test_10_pigeonhole_sparse_vanishing():
    # For s = 18 non-contiguous indices in [0, 36], 2^18 = 262144 exceeds the
    # number of realized (m0, m1, m2) triples, guaranteeing a {-1, 0, +1}^s
    # polynomial divisible by (X-1)^3 by pigeonhole.
    J = [0, 1, 3, 4, 6, 8, 9, 11, 13, 15, 16, 19, 21, 24, 26, 29, 32, 35]
    s = len(J)
    seen = {}
    found = None
    for mask in range(1, 1 << s):
        m0 = mask.bit_count()
        m1 = sum(J[i] for i in range(s) if (mask >> i) & 1)
        m2 = sum(J[i] ** 2 for i in range(s) if (mask >> i) & 1)
        key = (m0, m1, m2)
        if key in seen:
            prev = seen[key]
            c = [((mask >> i) & 1) - ((prev >> i) & 1) for i in range(s)]
            found = c
            break
        seen[key] = mask
    assert found is not None and any(x != 0 for x in found)
    assert all(x in (-1, 0, 1) for x in found)
    for deg in range(3):
        assert sum(c * (j ** deg) for c, j in zip(found, J)) == 0
    print(f"[PASS] Test 10: Pigeonhole sparse {{-1,0,+1}} polynomial on non-contiguous J (s={s}) "
          f"with (X-1)^3 | P and ||P||_1={sum(abs(x) for x in found)} found: c={found}.")


if __name__ == "__main__":
    test_1_alternative_support_and_grid_step()
    test_2_varying_masses_and_denominators()
    test_3_adaptive_partial_sums_and_moment_fingerprint()
    test_4_index_shifts_and_hasse_jet()
    test_5_finite_N_thresholds()
    test_6_prime_valuation_design_matrix()
    test_7_higher_multiplicity_and_primorial_cube()
    test_8_fq3_line_design_barrier()
    test_9_mid_scale_spread_and_gap_truncation()
    test_10_pigeonhole_sparse_vanishing()
    print("\nALL 10 REFEREE TESTS PASSED.")
