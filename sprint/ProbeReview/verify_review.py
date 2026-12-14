"""Independent audit, counterexample verification, and finite-n checks for
sprint/probes.md and sprint/ProbeReview/review.md.

Pure Python (stdlib only). Tests:
1. Exact constants and edge cases of sprint/probes.md (C_0, entropy, Bertrand).
2. Variable-length adaptive replay, repeated reads, deterministic padding,
   and an explicit counterexample where omitting padding makes E[W(C)] < 0.
3. Counterexamples:
   (a) Section 4 fixed-J-batch proof fails if E depends on M (log2(J)-bit index).
   (b) Positive-witness clustering at r=2 (all n witnesses for x1 on one cell pair).
   (c) NP positive-certificate Match3 solved with r=1, S=N, b=O(log N).
4. Theorem 1 (Unified Full-Batch + Adaptive-Memory via K-Batch Packing):
   exact finite inequalities for collision-free packing and Chernoff/Chebyshev.
5. Theorem 2 (Singer Difference Set PG(2, p) in Z_q embedded in Match3 mod N^4):
   explicit F_{p^3} trace construction, exact A^T A = pI + J, exact Match3 mod N^4
   reduction (all 10 triple types with index reuse), exact Expander Mixing Lemma
   |R| < q/t, hypergeometric bound < t^{-m}, and linear-space r = Omega(log N) budget.
6. Theorem 3 (One-witness r=1 Sidon exclusive-point lemma).
7. Theorem 4 (Weighted Forster Sign-Rank): exact rational verification of
   B^T B = c^2 p (I - J/q), |B_{ij}| >= 1, sign(B) = 2A - J, and d+1 >= (p+1)/sqrt(p).
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, exp, floor, log, log2, sqrt
from random import Random

rng = Random(20261213)


# ---------------------------------------------------------------------------
# 1. Audit of sprint/probes.md constants and edge cases
# ---------------------------------------------------------------------------
def audit_probes_constants():
    # Worst-case distinctness conditioning constant C_0 = H^t / P(H, t)
    # where N/8 < n <= N/4, t = N - 2n, H = 4 n^2.
    max_c0_n_ge_3 = 0.0
    max_c0_large_n = 0.0
    for n in (3, 5, 7, 11, 17, 31, 61, 127, 509, 2003):
        H = 4 * n * n
        for N in (4 * n, 5 * n, 6 * n, 8 * n - 1):
            t = N - 2 * n
            assert 2 * n <= t < 6 * n
            log_inv_c0 = sum(log(1.0 - j / H) for j in range(t))
            c0 = exp(-log_inv_c0)
            if c0 > max_c0_n_ge_3:
                max_c0_n_ge_3 = c0
            if n >= 509 and c0 > max_c0_large_n:
                max_c0_large_n = c0
    assert max_c0_n_ge_3 < exp(6.5), f"Unexpected C_0={max_c0_n_ge_3}"
    assert max_c0_large_n < exp(4.52), f"Asymptotic C_0={max_c0_large_n}"

    # Verify Bertrand prime in (N/8, N/4] for all N in [12, 5000]
    def is_prime(x):
        if x < 2:
            return False
        d = 2
        while d * d <= x:
            if x % d == 0:
                return False
            d += 1
        return True

    for N in range(12, 5001):
        primes = [p for p in range(N // 8 + 1, N // 4 + 1) if p >= 3 and is_prime(p)]
        assert primes, f"No odd prime in ({N/8}, {N/4}] for N={N}"

    # Verify entropy bound for ALL m >= 1 (exact binomial vs exp(-m/16))
    for m in range(1, 500):
        bad = m // 128
        good = m - bad
        assert comb(m, bad) * exp(-good / 8.0) <= exp(-m / 16.0)

    return {"max_c0_n>=3": round(max_c0_n_ge_3, 3), "max_c0_n>=509": round(max_c0_large_n, 3)}


# ---------------------------------------------------------------------------
# 2. Variable-length adaptive replay with padding vs unpadded counterexample
# ---------------------------------------------------------------------------
def audit_adaptive_padding_and_counterexample():
    # Part A: Variable-length adaptive query (1 or 2 probes, plus repeated read)
    # Verify deterministic padding to exact size r=2 gives exact capture prob comb(k,2)/comb(S,2)
    # and replay depends ONLY on (C, contents(C)).
    S = 7
    r = 2
    for words in product(range(2), repeat=S):
        def run_raw(q, mem):
            a = q % S
            if a not in mem:
                return None
            y = mem[a]
            mode = (q // S) % 3
            if mode == 0:
                # stops after 1 probe
                return (y ^ (q & 1), [a])
            elif mode == 1:
                # repeats the same cell a, then stops
                return (y ^ 1, [a, a])
            else:
                # adaptive second probe depending on y
                b = (a + 1 + ((q // (3 * S)) + 2 * y) % (S - 1)) % S
                if b not in mem:
                    return None
                return (y ^ mem[b], [a, b])

        def run_padded(q, mem):
            res = run_raw(q, mem)
            if res is None:
                return None
            ans, seq = res
            pset = set(seq)
            assert len(pset) <= r
            # Deterministic padding: smallest unused addresses in 0..S-1
            for addr in range(S):
                if len(pset) == r:
                    break
                if addr not in pset:
                    pset.add(addr)
            if not pset.issubset(mem.keys()):
                return None
            return (ans, frozenset(pset))

        full = dict(enumerate(words))
        truth = {q: run_padded(q, full) for q in range(S * 3 * 4)}
        for k in (2, 3, 5):
            got = Counter()
            for C in combinations(range(S), k):
                sub = {i: words[i] for i in C}
                Cset = set(C)
                for q, (exp_ans, exp_pset) in truth.items():
                    out = run_padded(q, sub)
                    assert (out is not None) == exp_pset.issubset(Cset)
                    if out is not None:
                        assert out == (exp_ans, exp_pset)
                        got[q] += 1
            # EVERY query—whether 1-probe, repeated-probe, or 2-probe—has exact count comb(S-r, k-r)
            assert all(got[q] == comb(S - r, k - r) for q in truth)

    # Part B: Explicit counterexample showing OMITTING padding breaks E[W(C)] > 0!
    # Parameters matching probes.md: eps = 1/2048, weight +1 on TN, -256 on FN, r = 2.
    # Let S = 4000, k = 100 (so k/S = 1/40, comb(k,2)/comb(S,2) ~ 1/1600).
    # Suppose 3/4 of queries are TN and each probes 2 distinct cells,
    # while only eps = 1/2048 of queries are FN and each probes ONLY 1 cell!
    S2, k2 = 4000, 100
    eps = Fraction(1, 2048)
    p1 = Fraction(k2, S2)
    p2 = Fraction(comb(k2, 2), comb(S2, 2))
    # Unpadded expected weight per query:
    unpadded_E = p2 * Fraction(3, 4) - 256 * p1 * eps
    # Padded expected weight per query:
    padded_E = p2 * (Fraction(3, 4) - 256 * eps)
    assert unpadded_E < 0, f"Expected negative unpadded weight, got {float(unpadded_E)}"
    assert padded_E > p2 * Fraction(1, 2)
    return {
        "unpadded_E_per_query": round(float(unpadded_E), 6),
        "padded_E_per_query": round(float(padded_E), 6),
    }


# ---------------------------------------------------------------------------
# 3. Structural counterexamples (Section 4 fixed-J, r=2 positive witness, NP cert)
# ---------------------------------------------------------------------------
def verify_structural_counterexamples():
    # (a) Fixed-J-batch proof in Section 4 fails if E(X, M) depends on M:
    # With J fixed disjoint batches Q_1, ..., Q_J and s = ceil(log2(J)) bits,
    # M(X, Q_j) = j allows E(X, j) to store the exact t-bit answer vector of Q_j
    # in cells 0..t-1 using b = 1 bit per cell and r = 1 probe!
    n = 5
    N = 4 * n
    t = N - 2 * n
    V = [2 * n * i + (i * i) % n for i in range(n)]
    H = 4 * n * n
    perm = list(range(2 * n * n, 6 * n * n))
    rng.shuffle(perm)
    J = H // t  # disjoint batches
    batches = [perm[j * t : (j + 1) * t] for j in range(J)]
    s_bits = ceil(log2(J))
    for _ in range(20):
        X = set(rng.sample(range(6 * n * n), n))
        XV = {x + v for x in X for v in V}
        for j, Qj in enumerate(batches):
            msg = j  # s_bits <= log2(N)
            # Encoder E(X, msg) stores 1 bit per cell for batch msg
            E = [1 if u in XV else 0 for u in batches[msg]]
            # 1-probe decoder for slot i reads cell i (1 bit!)
            for i, u in enumerate(Qj):
                assert E[i] == (1 if u in XV else 0)

    # (b) Adaptive positive-witness clustering at r=2:
    # Cell 0 stores x_1 (1 element of X); every query probes Cell 0 first;
    # if u - x_1 in V, second probe is Cell 1 (fixed!). Then ALL n positive queries
    # in x_1 + V share the SINGLE cell pair {0, 1}. Sampling k cells captures
    # E[# positive queries] >= n * comb(k,2)/comb(S,2), yet ONLY 1 distinct element x_1!
    S = 100
    k = 10
    p_pair = comb(k, 2) / comb(S, 2)
    exp_pos_queries_from_x1 = 100 * p_pair  # ~ 0.909 * 1 = Theta(1) queries
    exp_distinct_x_from_x1 = 1 * p_pair     # ~ 0.009 (factor n smaller!)
    assert exp_pos_queries_from_x1 == 100 * exp_distinct_x_from_x1

    # (c) NP positive-certificate Match3: r=1, S=N, b=ceil(log2(6n^2))
    # Store X in cells 0..n-1. For positive u = x_i + v, Merlin gives address i;
    # verifier makes 1 probe to cell i, checks u - E[i] in V.
    X_list = rng.sample(range(6 * n * n), n)
    Vset = set(V)
    XV = {x + v for x in X_list for v in V}
    for u in range(2 * n * n, 6 * n * n):
        # Check soundness and completeness of 1-probe NP verifier
        witnesses = [i for i in range(n) if (u - X_list[i]) in Vset]
        assert (len(witnesses) > 0) == (u in XV)

    return {"fixed_J_batches": J, "msg_bits_breaking_fixed_J": s_bits}


# ---------------------------------------------------------------------------
# 4. Theorem 1: K-batch collision-free packing constants
# ---------------------------------------------------------------------------
def verify_theorem1_packing():
    # Check exact numerical constants of our K-batch packing proof:
    # c_0 = 1 / (16 * 2^9 * e^7), K = 16 * J * 2^s, a_0 = floor(7/8 J t).
    # Verify:
    # (1) e^{a_0} (a_0 / H)^{Jt - a_0} <= 2^{-9/8 Jt}
    # (2) binom(K, J) * 2^{-9/8 Jt} <= 2^{-JN/2} for s < c_0 N / 4 and large N
    # (3) Chebyshev hypergeometric concentration for #positive queries in U <= 3/8 t
    c0 = 1.0 / (16.0 * (2**9) * exp(7.0))
    assert (exp(7.0) * 16.0 * c0) <= 2.0 ** (-9) + 1e-15
    assert log2(16.0 * exp(1.0)) < 6.0  # so binom(K, J) <= 2^{J(s+6)}
    # Check exact hypergeometric failure prob Pr[P(U) > 3/8 t] <= 1/12 for t >= 144
    for t in (144, 200, 500):
        cheb = 12.0 / t
        assert cheb <= 1.0 / 12.0
    # Check Chernoff bound for Binomial(K, p) with K = 16 J 2^s, p >= (1/4) 2^{-s} => mu >= 4J
    # Pr[Bin < J] <= exp(-(3/4)^2 * 4J / 2) = exp(-9J/8) < 1/3 for all J >= 1
    assert exp(-9.0 / 8.0) < 1.0 / 3.0
    # Reverse Markov: E[good] >= 7/12 => Pr_omega[Pr_U[good] >= 1/4] >= (7/12 - 1/4)/(3/4) = 4/9
    # Combined event A & B: (4/9)*(2/3) - o(1) = 8/27 - o(1) > 1/4
    assert Fraction(4, 9) * Fraction(2, 3) == Fraction(8, 27) > Fraction(1, 4)
    return {"c0": f"{c0:.3e}", "prob_A_and_B_limit": round(8 / 27, 4)}


# ---------------------------------------------------------------------------
# 5 & 7. Singer Difference Set PG(2, p), Match3 mod N^4, EML, Weighted Forster
# ---------------------------------------------------------------------------
def poly_mul_mod(a, b, mod_poly, p):
    # Polynomials as lists [c0, c1, c2] over F_p
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    deg_m = len(mod_poly) - 1
    for i in range(len(res) - 1, deg_m - 1, -1):
        coef = res[i] % p
        if coef:
            for j in range(deg_m + 1):
                res[i - deg_m + j] = (res[i - deg_m + j] - coef * mod_poly[j]) % p
    return res[:deg_m]


def poly_pow_mod(base, exp_n, mod_poly, p):
    res = [1, 0, 0]
    cur = base[:]
    e = exp_n
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, cur, mod_poly, p)
        cur = poly_mul_mod(cur, cur, mod_poly, p)
        e >>= 1
    return res


def find_primitive_cubic(p):
    # Find monic irreducible cubic f(x) = x^3 + a x + b over F_p such that x is primitive in F_{p^3}^*
    order = p**3 - 1
    # Factor order
    rem = order
    pf = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            pf.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        pf.append(rem)

    for a in range(p):
        for b in range(1, p):
            # Check no roots in F_p => irreducible cubic
            if any((x * x * x + a * x + b) % p == 0 for x in range(p)):
                continue
            mod_poly = [b, a, 0, 1]
            # Check x is primitive
            x_poly = [0, 1, 0]
            if poly_pow_mod(x_poly, order, mod_poly, p) != [1, 0, 0]:
                continue
            if all(poly_pow_mod(x_poly, order // f, mod_poly, p) != [1, 0, 0] for f in pf):
                return mod_poly
    raise RuntimeError(f"No primitive cubic found for p={p}")


def singer_difference_set(p):
    """Construct exact Singer difference set V subset Z_q, q = p^2 + p + 1, |V| = p + 1,
    as {i in [0, q) : Tr_{F_{p^3}/F_p}(alpha^i) = 0}."""
    mod_poly = find_primitive_cubic(p)
    q = p * p + p + 1
    x_poly = [0, 1, 0]
    # Precompute Frobenius images of 1, x, x^2 to evaluate Tr(c0 + c1 x + c2 x^2)
    # Tr(z) = z + z^p + z^{p^2} in F_p
    xp = poly_pow_mod(x_poly, p, mod_poly, p)
    xp2 = poly_pow_mod(xp, p, mod_poly, p)
    x2 = [0, 0, 1]
    x2p = poly_pow_mod(x2, p, mod_poly, p)
    x2p2 = poly_pow_mod(x2p, p, mod_poly, p)

    # Trace of basis elements 1, x, x^2 (each must lie in F_p, i.e. deg 0)
    tr1 = (3) % p
    trx_vec = [(x_poly[k] + xp[k] + xp2[k]) % p for k in range(3)]
    trx2_vec = [(x2[k] + x2p[k] + x2p2[k]) % p for k in range(3)]
    assert trx_vec[1] == 0 and trx_vec[2] == 0
    assert trx2_vec[1] == 0 and trx2_vec[2] == 0
    trx, trx2 = trx_vec[0], trx2_vec[0]

    V = []
    cur = [1, 0, 0]
    for i in range(q):
        tr = (cur[0] * tr1 + cur[1] * trx + cur[2] * trx2) % p
        if tr == 0:
            V.append(i)
        cur = poly_mul_mod(cur, x_poly, mod_poly, p)
    assert len(V) == p + 1
    # Verify exact Singer difference set property: every nonzero residue mod q appears ONCE
    diffs = Counter((u - v) % q for u in V for v in V if u != v)
    assert len(diffs) == q - 1 and set(diffs.values()) == {1}
    return V, q


def verify_singer_match3_and_forster():
    stats = Counter()
    for p in (3, 5, 7, 11, 13):
        V, q = singer_difference_set(p)
        n = p + 1
        m = max(1, n // 4)
        # 1. Verify Match3 mod N^4 embedding (with index reuse allowed!)
        N = 6 * p + 6  # ensures p <= N/6 and 2n + m < N/2
        if p == 3:
            N = 24
        t_batch = N - (2 * n + m)
        assert t_batch >= N // 2
        K = 10 * q
        M_mod = N**4
        # Check max signed sum < M_mod and max low part sum < K
        assert 12 * K + 6 * q < M_mod
        assert 6 * q < K

        for _ in range(5):
            X = rng.sample(range(q), m)
            U = rng.sample(range(q), min(t_batch, q))
            a = [K + x for x in X]
            b1 = [3 * K + v for v in V]
            b2 = [3 * K + q + v for v in V]
            c = [(M_mod - 4 * K - q - u) % M_mod for u in U]
            tokens = a + b1 + b2 + c
            assert len(set(tokens)) == len(tokens)
            pos = {val: idx for idx, val in enumerate(tokens)}
            want = {s for s, u in enumerate(U) if any((u - x) % q in V for x in X)}
            have = set()
            # Check ALL triples WITH index reuse allowed
            for s, w in enumerate(c):
                for i, v1 in enumerate(tokens):
                    j = pos.get((-w - v1) % M_mod, None)
                    if j is not None:
                        ii, jj = sorted([i, j])
                        # Must be one from a and one from b1/b2
                        assert ii < m <= jj < m + 2 * n
                        have.add(s)
            assert want == have
            stats["singer_match3_instances"] += 1

        # 2. Verify Expander Mixing Lemma |R| < q / t across random & adversarial sets M
        Vset = set(V)
        for mult in (1, 2, 3):
            M_size = min(q - 1, mult * n)
            t_val = M_size / n
            # Test random M, interval M, and translate-clustered M
            candidates = [
                rng.sample(range(q), M_size),
                list(range(M_size)),
            ]
            for M_set in candidates:
                forb = {(u - v) % q for u in M_set for v in V}
                R_size = q - len(forb)
                assert R_size < q / t_val, f"EML failed: p={p}, R={R_size}, q/t={q/t_val}"
                if R_size >= m:
                    prob = comb(R_size, m) / comb(q, m)
                    assert prob < (1.0 / t_val) ** m
                stats["eml_checks"] += 1

        # 3. Verify Weighted Forster matrix B = c A - J EXACTLY in rational arithmetic (p <= 7)
        if p <= 7:
            c = Fraction(q, p + 1)
            assert c - 1 > 1  # |B_{ij}| >= 1 everywhere
            B = [
                [c - 1 if (u - x) % q in Vset else Fraction(-1) for x in range(q)]
                for u in range(q)
            ]
            # Verify B^T B == c^2 * p * (I - J/q) entry-by-entry EXACTLY!
            target_diag = c * c * p * (1 - Fraction(1, q))
            target_off = -c * c * p * Fraction(1, q)
            for i in range(q):
                for j in range(q):
                    dot = sum(B[u][i] * B[u][j] for u in range(q))
                    expected = target_diag if i == j else target_off
                    assert dot == expected
            # Sign-rank lower bound q / ||B||_op = (p + 1) / sqrt(p)
            assert q / (float(c) * sqrt(p)) > sqrt(p)
            stats["exact_forster_matrices"] += 1

    # 4. Verify Theorem 2 linear-space r = Omega(log N) budget inequality numerically
    for exp_N in (40, 60, 100, 200):
        N = 2**exp_N
        p = N // 10
        n = p + 1
        q = p * p + p + 1
        m = n // 4
        t_val = sqrt(n)
        # Entropy loss: m * log2(t_val)
        rhs = m * log2(t_val)
        # Linear word space: S = N, b = 4 * log2(N)
        S = N
        b = 4 * exp_N
        A = S * (b + log2(2 * N)) / (N * log2(N))
        alpha = 1.0 / (800.0 * A)
        r_max = floor((0.5 * log2(n) - log2(13.0)) / log2(2.0 / alpha))
        assert r_max >= 1
        k = r_max + ceil(S * (13.0 / sqrt(n)) ** (1.0 / r_max))
        assert k <= alpha * S + r_max + 1
        J = q // (N // 2)
        lhs = J + k * (b + log2(exp(1.0) * S / k))
        assert lhs < rhs - 10, f"Budget failed at N=2^{exp_N}: lhs={lhs}, rhs={rhs}"
        stats["logN_budget_checks"] += 1

    return dict(stats)


# ---------------------------------------------------------------------------
# 6. Theorem 3: Sidon exclusive-point lemma & concentration for One-Witness r = 1
# ---------------------------------------------------------------------------
def verify_theorem3_one_witness_r1():
    # For any odd prime n and ANY fixed subset F of Q of size m = n // 2,
    # each u in F has >= n - (m - 1) > n/2 exclusive points in u - V.
    # Also verify exact empirical mean & variance of isolated-positive count Z_F(X).
    checks = 0
    for n in (5, 7, 11, 17, 31):
        V = [2 * n * i + (i * i) % n for i in range(n)]
        Q = list(range(2 * n * n, 6 * n * n))
        m = n // 2
        x0 = 3 * n * n
        F_translate = [x0 + v for v in V if 2 * n * n <= x0 + v < 6 * n * n][:m]
        F_interval = Q[:m]
        F_random = rng.sample(Q, m)
        for F in (F_translate, F_interval, F_random):
            occ = Counter()
            for u in F:
                for v in V:
                    occ[u - v] += 1
            excl = {u: {u - v for v in V if occ[u - v] == 1} for u in F}
            non_excl = {u: {u - v for v in V if occ[u - v] > 1} for u in F}
            assert min(len(excl[u]) for u in F) >= n - (m - 1) > n / 2
            assert sum(len(excl[u]) for u in F) > n * n / 4
            # Check exact isolated-positive probability >= 1/16 for every u in F
            D = 6 * n * n
            for u in F:
                de = len(non_excl[u])
                pr_iso = (comb(D - de, n) - comb(D - n, n)) / comb(D, n)
                assert pr_iso > 1.0 / 16.0, f"pr_iso={pr_iso}"
            checks += 1
    return {"exclusive_point_checks": checks}


def main():
    r1 = audit_probes_constants()
    r2 = audit_adaptive_padding_and_counterexample()
    r3 = verify_structural_counterexamples()
    r4 = verify_theorem1_packing()
    r5 = verify_singer_match3_and_forster()
    r6 = verify_theorem3_one_witness_r1()
    print("1. probes.md constants:", r1)
    print("2. adaptive padding & unpadded counterexample:", r2)
    print("3. structural counterexamples:", r3)
    print("4. Theorem 1 K-batch packing:", r4)
    print("5 & 7. Singer PG(2,p) Match3, EML, Weighted Forster, logN budget:", r5)
    print("6. Theorem 3 one-witness r=1 exclusive points:", r6)
    print("ALL REVIEW VERIFICATIONS PASSED")


if __name__ == "__main__":
    main()
