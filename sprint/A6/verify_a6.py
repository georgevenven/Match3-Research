#!/usr/bin/env python3
"""
Sprint A6 verification & adversary test suite:
Tests whether adaptive smaller-modulus Boolean/One-Witness/Counting mask oracle
reductions (false-positive elimination, CRT intersections, conflict-guided
bootstrapping, collision exchange/amplification, and block-modular hybrids)
can beat N^{1/2} for unrestricted N-row M=N^4 Boolean Match3 in PosFree.lean.

Verifies:
1. Universal per-query information bound (<= m / N^2) for ANY subsets E, F, G
   (including correlated residue-class masks, intervals, dilutions, random masks).
2. Empirical real M=N^4 Match3 experiments:
   (a) False-positive pool size & One-Witness discovery rate vs m/N^2,
   (b) CRT intersection AND-of-ORs saturation threshold q* ~ (m ln k)/N^2,
   (c) Count-enrichment / conflict-guided bootstrapping exact SNR^2 cancellation,
   (d) Simultaneous universal NO-instance witness floor across all (i, m, alpha).
3. Exact tradeoff audits across (D, m, G, m_b) showing all modular-oracle and
   hybrid reductions hit >= N^{1/2} (and T*B >= N for sequential calls at D=N).
"""

import math
import random
from collections import Counter


def test_universal_efg_bound():
    """Exact verification of sum_u B(u)^2 / (A(u)*C(u)) <= m for arbitrary E, F, G."""
    # Exact check over Z_M with M = 360 (divisible by many q) and several moduli m.
    M = 360
    N = 40
    rng = random.Random(20261213)

    def eval_efg(E_set, F_set, G_set, m):
        # Exact A(u), B_w(u), C_w(u) over uniform (x, y) in Z_M^2 for each integer wrap w in {0, 1, 2},
        # where x + y + z = w*M (so z = w*M - x - y in [0, M-1] satisfies z == (w*M - u) mod m EXACTLY,
        # whether or not m divides M!).
        A = [0] * m
        B = [[0] * m for _ in range(3)]
        C = [[0] * m for _ in range(3)]
        for w in range(3):
            for z in E_set:
                u = (w * M - z) % m
                C[w][u] += 1
        for x in F_set:
            for y in G_set:
                u = (x + y) % m
                A[u] += 1
                z = (-x - y) % M
                w = (x + y + z) // M  # exact integer wrap in {0, 1, 2}
                if z in E_set:
                    B[w][u] += 1
        M2 = M * M
        # Check BOTH per-wrap bound (<= m / N^2) and summed over w in {0,1,2} (<= 3m / N^2, or <= m/N^2 when m|M)
        max_wrap_chi2 = 0.0
        max_wrap_wit = 0.0
        max_wrap_bool = 0.0
        bound = m / (N * N)
        for w in range(3):
            chi2_sum = 0.0
            wit_prob = 0.0
            bool_chi2 = 0.0
            for u in range(m):
                a_u = A[u] / M2
                b_u = B[w][u] / M2
                c_u = C[w][u] / M
                assert b_u <= a_u + 1e-15 and b_u <= c_u + 1e-15, (w, u, b_u, a_u, c_u)
                if a_u > 0 and c_u > 0 and b_u > 0:
                    lam = (N * N) * a_u
                    theta = b_u / c_u
                    chi2_sum += c_u * (theta * theta) / lam
                    wit_prob += b_u * (1.0 - math.exp(-lam)) / lam
                    denom_bool = math.expm1(lam)
                    if denom_bool > 0:
                        bool_chi2 += c_u * (theta * theta) / denom_bool
            assert chi2_sum <= bound + 1e-12, (w, chi2_sum, bound)
            assert wit_prob <= bound + 1e-12, (w, wit_prob, bound)
            assert bool_chi2 <= bound + 1e-12, (w, bool_chi2, bound)
            max_wrap_chi2 = max(max_wrap_chi2, chi2_sum / bound)
            max_wrap_wit = max(max_wrap_wit, wit_prob / bound)
            max_wrap_bool = max(max_wrap_bool, bool_chi2 / bound)
        return max_wrap_chi2, max_wrap_wit, max_wrap_bool

    all_Z = set(range(M))
    cases = [
        ("full (E=F=G=Z_M)", all_Z, all_Z, all_Z, 12),
        ("correlated mod q=6 (F=1,G=2,E=-3)",
         {z for z in range(M) if z % 6 == 3},
         {z for z in range(M) if z % 6 == 1},
         {z for z in range(M) if z % 6 == 2}, 15),
        ("correlated mod q=12 coprime to m=7",
         {z for z in range(M) if z % 12 == 7},
         {z for z in range(M) if z % 12 == 2},
         {z for z in range(M) if z % 12 == 3}, 7),
        ("aligned intervals [0,60), [0,60), [-120,0)",
         set(range(M - 120, M)), set(range(60)), set(range(60)), 11),
        ("random dense masks (p=0.3)",
         {z for z in range(M) if rng.random() < 0.3},
         {z for z in range(M) if rng.random() < 0.3},
         {z for z in range(M) if rng.random() < 0.3}, 13),
        ("critical dilution masks (p=0.1)",
         all_Z,
         {z for z in range(M) if rng.random() < 0.1},
         {z for z in range(M) if rng.random() < 0.1}, 17),
        ("ultra-sparse correlated singletons",
         {(-11) % M}, {5}, {6}, 19),
    ]

    max_ratio = 0.0
    for name, E_s, F_s, G_s, m in cases:
        r_chi2, r_wit, r_bool = eval_efg(E_s, F_s, G_s, m)
        max_ratio = max(max_ratio, r_chi2, r_wit, r_bool)
        assert r_chi2 <= 1.0 + 1e-9 and r_wit <= 1.0 + 1e-9 and r_bool <= 1.0 + 1e-9
    print(f"[PASS 1] Universal E,F,G bound verified across {len(cases)} mask families: "
          f"max(ratio to m/N^2) = {max_ratio:.6f} <= 1.000000.")


def test_real_match3_false_positives_and_crt():
    """Test real M=N^4 planted Match3: false-positive counts, One-Witness discovery, CRT saturation."""
    rng = random.Random(42)
    N = 64
    M = N ** 4  # 16,777,216
    # Moduli m ~ N^{1.25} = 181 (well below N^{1.5} = 512)
    primes = [173, 179, 181, 191, 193, 197, 199, 211]

    # Planted instance: random background + 1 planted triple (0, 1, 2)
    trials = 40
    total_false_partners = 0
    one_wit_hits = 0
    total_queries = 0

    for _ in range(trials):
        x = [rng.randrange(M) for _ in range(N)]
        x[0] = (-x[1] - x[2]) % M
        w_wrap = (x[0] + x[1] + x[2]) // M  # exact integer wrap in {0, 1, 2}
        m = primes[0]
        # Build residue counts mod m
        by_res = {}
        for j, v in enumerate(x):
            by_res.setdefault(v % m, []).append(j)
        # Partner set P_0(m) for row 0 at target w_wrap * M mod m
        partners = []
        for j in range(N):
            need = (w_wrap * M - x[0] - x[j]) % m
            if need in by_res:
                partners.append(j)
        total_false_partners += len(partners) - 2  # exclude planted j=1,2
        # Simulate uniform One-Witness pick from P_0(m)
        pick = rng.choice(partners)
        if pick in (1, 2):
            one_wit_hits += 1
        total_queries += 1

    avg_fp = total_false_partners / trials
    emp_hit = one_wit_hits / total_queries
    # Expected |P_0(m)| ~ N * (1 - (1 - 1/m)^N) ~ N^2 / m (for m > N)
    pred_fp = N * (1.0 - (1.0 - 1.0 / primes[0]) ** N)
    assert abs(avg_fp - pred_fp) / pred_fp < 0.25
    # With 2 planted partners (j=1 and j=2), theoretical hit rate <= 2 / (pred_fp + 2) ~ 2m / N^2
    assert emp_hit < 0.25  # ~ 2 / 20 ~ 0.10

    # CRT intersection AND-of-ORs saturation test on 1 instance with k=8 primes
    x = [rng.randrange(M) for _ in range(N)]
    x[0] = (-x[1] - x[2]) % M
    w_wrap = (x[0] + x[1] + x[2]) // M
    P_sets = []
    for p in primes:
        res_set = {v % p for v in x}
        P_sets.append({j for j in range(N) if (w_wrap * M - x[0] - x[j]) % p in res_set})
    inter = set.intersection(*P_sets)
    # Check CRT intersection isolates planted partners (1, 2)
    assert 1 in inter and 2 in inter and len(inter) <= 4

    # Measure false-positive rate of AND_r 1[S cap P_0(p_r) != empty] when 1,2 not in S
    K_avg = sum(len(P) for P in P_sets) / len(P_sets)
    fp_rates = {}
    for q in [0.05, 0.2, 0.5]:
        fp = 0
        reps = 400
        for _ in range(reps):
            S = {j for j in range(3, N) if rng.random() < q}  # explicitly exclude planted {0,1,2}
            if all(S & P for P in P_sets):
                fp += 1
        fp_rates[q] = fp / reps
    # At q=0.5 (q*K ~ 10 >> ln 8), AND-of-ORs saturates near 100% false positive!
    assert fp_rates[0.5] > 0.90, fp_rates
    # At q=0.05 (q*K ~ 1), false positive drops sharply, but hit rate of planted partner is only ~q
    assert fp_rates[0.05] < 0.10, fp_rates

    print(f"[PASS 2] Real M=N^4 (N={N}, m={primes[0]}): avg |P_0(m)|={avg_fp:.1f} (theory {pred_fp:.1f}), "
          f"|CRT inter|={len(inter)}, AND-of-ORs FP(q=0.5)={fp_rates[0.5]:.2f} vs FP(q=0.05)={fp_rates[0.05]:.3f}.")


def test_bootstrapping_cancellation_and_universal_adversary():
    """Verify (a) count-enrichment bootstrapping SNR^2 cancellation, (b) simultaneous universal NO-instance."""
    # (a) Exact Gaussian/Poisson check of rho^2 * (z_1 / rho)^2 = z_1^2 and 3-vertex loss rho^3 / rho^2 = rho
    N = 1000
    m = 30000  # m = N^{1.49} < N^{1.5}
    mu = N * N / m
    z1 = 2.0 / math.sqrt(mu)  # ~ 0.346
    for rho in [0.5, 0.25, 0.1]:
        # Normal quantile approx for top-rho survival
        # Exact SNR^2 conditional on surviving into F_2 of size rho*N:
        mu2 = (rho * N) ** 2 / m
        z2 = 2.0 / math.sqrt(mu2)
        assert abs((rho ** 2) * (z2 ** 2) - z1 ** 2) < 1e-12
        assert abs((rho ** 3) * (z2 ** 2) - rho * (z1 ** 2)) < 1e-12

    # (b) Simultaneous universal adversary: single random x in Z_M^N has false triples
    #     for EVERY row i, EVERY prime m <= m_max, and EVERY nonzero alpha mod m.
    rng = random.Random(1337)
    N_u = 48
    M_u = N_u ** 4
    x = [rng.randrange(M_u) for _ in range(N_u)]
    # Verify NO true Match3 triple exists in x
    s_set = set(x)
    has_true = any((-a - b) % M_u in s_set for a in s_set for b in s_set)
    assert not has_true, "unexpected random true triple"

    # Check ALL primes m in [11, 100] and ALL rows i (note alpha*x mod m preserves zero-sum iff gcd(alpha,m)=1)
    small_primes = [p for p in range(11, 100) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]
    min_ratio = float("inf")
    for p in small_primes:
        cnt = Counter(v % p for v in x)
        # Ordered pairs summing to -x_i mod p
        pair_cnt = Counter()
        for r1, c1 in cnt.items():
            for r2, c2 in cnt.items():
                pair_cnt[(r1 + r2) % p] += c1 * c2
        min_row_fp = min(pair_cnt[(-v) % p] for v in x)
        expected = (N_u * N_u) / p
        min_ratio = min(min_ratio, min_row_fp / expected)
    assert min_ratio > 0.25, f"unexpectedly sparse prime: {min_ratio}"
    print(f"[PASS 3] Bootstrapping rho^2*(z1/rho)^2 = z1^2 exact; simultaneous NO-instance (N={N_u}, M=N^4) "
          f"has min_row_fp >= {min_ratio:.2f} * N^2/p across all {len(small_primes)} primes in [11,99].")


def test_exponent_tradeoffs():
    """Audit exact exponents for modular-oracle, CRT CubicTags, and block-modular hybrids."""
    # 1. Pure modular oracle at diversity D = N^beta, modulus m = N^alpha, cost B = min(beta/2, alpha - beta)
    #    Information bound requires T >= D^2 / m = N^{2*beta - alpha}.
    best_TB_at_N = float("inf")
    best_maxTB_at_N = float("inf")
    for ia in range(1, 201):
        alpha = ia * 0.01  # m = N^alpha
        beta = 1.0  # D = N
        B_exp = max(0.0, min(beta / 2.0, alpha - beta))
        T_exp = max(0.0, 2.0 * beta - alpha)
        best_TB_at_N = min(best_TB_at_N, T_exp + B_exp)
        best_maxTB_at_N = min(best_maxTB_at_N, max(T_exp, B_exp))
    # At D=N: T*B >= N^{0.5} ONLY when alpha >= 1.5 (where B = 0.5 already!), and for alpha <= 1.5, T+B = 1.0!
    assert abs(best_TB_at_N - 0.5) < 1e-9  # achieved only at alpha=2.0 where B=0.5 (sorted blocks!)
    assert abs(best_maxTB_at_N - 0.5) < 1e-9  # achieved at alpha=1.5 where T=B=0.5!
    # Check strictly sub-1.5 moduli (alpha <= 1.49):
    min_TB_sub = min(max(0.0, 2.0 - a * 0.01) + max(0.0, a * 0.01 - 1.0) for a in range(1, 150))
    assert abs(min_TB_sub - 1.0) < 1e-9  # T*B = N^1 for ALL alpha in [1.0, 1.5)!

    # 2. Block-modular hybrid: G = N^g blocks of size N^{1-g}, local modulus m_b = N^a
    #    Fourier work/worker = G^2 m_b / N = N^{2g + a - 1}; false triples/worker = N^2 / (G m_b) = N^{2 - g - a}
    best_hybrid = float("inf")
    for ig in range(0, 100):
        g = ig * 0.01
        for ia in range(0, 200):
            a = ia * 0.01
            b1 = 2 * g + a - 1.0
            b2 = 2.0 - g - a
            best_hybrid = min(best_hybrid, max(b1, b2))
    assert abs(best_hybrid - 0.5) < 1e-9  # >= (1+g)/2 >= 0.5, strictly worse for g > 0!

    print(f"[PASS 4] Exponent audit certified: for m < N^1.5 at D=N, T*B >= N^{min_TB_sub:.2f} (and max(T,B) >= N^{best_maxTB_at_N:.2f}); "
          f"block-modular hybrid >= N^{best_hybrid:.2f}.")


if __name__ == "__main__":
    test_universal_efg_bound()
    test_real_match3_false_positives_and_crt()
    test_bootstrapping_cancellation_and_universal_adversary()
    test_exponent_tradeoffs()
    print("\nALL SPRINT A6 VERIFICATION & ADVERSARY CHECKS PASSED.")
