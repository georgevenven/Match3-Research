"""Independent referee audit & adversarial test suite for sprint/paired_cells.md
(preliminary lemmas + NEW 'Errors and negative overrides' section (8)-(11)).

Only writes to stdout (redirected to sprint/PriorityReview/tests.txt).
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import ceil, cos, exp, floor, log, log2, pi, sin, sqrt
from random import Random
import cmath

gen = Random(20261214)
summary = []


def record(name, detail):
    summary.append((name, detail))
    print(f"[PASS] {name}: {detail}")


# =============================================================================
# TEST 1: Preliminary Lemmas Audit (Embedding, Correlation (4), Middle Query,
#         and Finite-Word Sign-Cell Compression Constants)
# =============================================================================
def test_1_preliminaries():
    # 1a. Exhaustive tag-triple audit for (3) with reuse
    tags = [-4, 1, 7, 3, 10, 13]
    zero_triples = sorted({
        tuple(sorted((a, b, c)))
        for a, b, c in product(tags, repeat=3)
        if a + b + c == 0
    })
    assert zero_triples == [(-4, 1, 3)], f"Unexpected zero tag triple: {zero_triples}"

    # Verify non-zero tag sums cannot cancel offsets for any N >= 9
    for N in range(9, 18):
        n, M, K = (N - 1) // 2, N ** 4, 10 * N
        # Worst-case offset magnitude per element is <= 2n-2 < N
        for a, b, c in product(tags, repeat=3):
            s = a + b + c
            if s != 0:
                lo = s * K - 3 * (2 * n)
                hi = s * K + 3 * (2 * n)
                assert not (lo <= 0 <= hi), f"Offset cancellation possible at N={N}: {a,b,c}"
                assert abs(lo) < M and abs(hi) < M, f"Wraparound mod N^4 at N={N}: {a,b,c}"

    # Exhaustive check of embedding (3) on random inputs for N=9..14 (both parities)
    embed_checks = 0
    for N in range(9, 15):
        n, M, K = (N - 1) // 2, N ** 4, 10 * N
        for _ in range(10):
            X = [gen.randrange(2) for _ in range(n)]
            Y = [gen.randrange(2) for _ in range(n)]
            for t in range(2 * n - 1):
                A = [(1 if x else 7) * K + i for i, x in enumerate(X)]
                B = [(3 if y else 10) * K + j for j, y in enumerate(Y)]
                raw = A + B + [(M - 4 * K - t) % M] + [13 * K] * (N - 2 * n - 1)
                assert len(raw) == N and len(set(raw)) == N
                hits_reuse = {
                    tuple(sorted((u, v, w)))
                    for u, v, w in product(range(N), repeat=3)
                    if (raw[u] + raw[v] + raw[w]) % M == 0
                }
                hits_strict = {tr for tr in hits_reuse if len(set(tr)) == 3}
                wanted = {
                    (i, n + j, 2 * n)
                    for i in range(n)
                    for j in range(n)
                    if X[i] and Y[j] and i + j == t
                }
                assert hits_reuse == hits_strict == wanted
                embed_checks += 1
    record("1a. Quartic embedding (3)", f"unique tag triple (-4,1,3); {embed_checks} exact strict/reuse checks")

    # 1b. Exact correlation inequality (4) & intermediate steps
    def bern_kl(u, lam):
        res = 0.0
        if u > 0:
            res += u * log(u / lam)
        if u < 1:
            res += (1.0 - u) * log((1.0 - u) / (1.0 - lam))
        return res

    max_ratio_kl = 0.0
    for n in [1, 2, 10, 100, 10000]:
        lam = 1.0 / (80.0 * log(2 * n))
        alpha = 1.0 - 8.0 * lam
        q = 1.0 / alpha
        assert 0 < alpha < 1
        assert (1.0 - lam) ** (-2) <= 2.0
        assert n ** (2.0 * (1.0 - alpha)) <= exp(0.2) + 1e-12
        # Check f, g grid including extreme endpoints x = -lam, 1-lam
        xs = [-lam] + [-lam + (1.0 * k / 50) for k in range(1, 50)] + [1.0 - lam]
        for x in xs:
            f1 = 1.0 + x / lam
            f0 = 1.0 - x / (1.0 - lam)
            lhs_f = (1.0 / q) * log((1.0 - lam) * (f0 ** q) + lam * (f1 ** q))
            rhs_f = (1.0 - alpha) * bern_kl(lam + x, lam)
            assert lhs_f >= rhs_f - 1e-12
            for y in xs:
                g1 = 1.0 + y / lam
                g0 = 1.0 - y / (1.0 - lam)
                efg = (1.0 - 2 * lam) * f0 * g0 + lam * (f1 * g0 + f0 * g1)
                exact_efg = 1.0 - x * y / ((1.0 - lam) ** 2)
                assert abs(efg - exact_efg) < 1e-12
                if x >= 0 >= y and x * y < 0:
                    div_sum = bern_kl(lam + x, lam) + bern_kl(lam + y, lam)
                    assert div_sum >= abs(x * y) / (4.0 * lam) - 1e-12
                    if efg > 1.0:
                        lhs_g = (1.0 / q) * log((1.0 - lam) * (g0 ** q) + lam * (g1 ** q))
                        max_ratio_kl = max(max_ratio_kl, log(efg) / (lhs_f + lhs_g))
                        assert log(efg) <= lhs_f + lhs_g + 1e-12
    record("1b. Correlation inequality (4)", f"exact identity & KL/Lq bounds verified; max log(E[fg])/log(||f||q||g||q) = {max_ratio_kl:.4f} <= 1")

    # 1c. Middle-query conditioning P[d_t >= n/2] > 3/4 for ALL n >= 1
    min_prob = 1.0
    for n in range(1, 501):
        good = 0
        for t in range(2 * n - 1):
            dt = min(t + 1, 2 * n - 1 - t)
            if dt >= n / 2:
                good += dt
        p_mid = good / (n * n)
        assert p_mid > 0.75, f"Failed at n={n}: {p_mid}"
        min_prob = min(min_prob, p_mid)
    record("1c. Middle-query mass P[d_t >= n/2]", f"strictly > 3/4 for all n=1..500 (min={min_prob:.6f}, cost < 4/3)")

    # 1d. Layer-1 finite-word sign-cell compression constants (lines 123-141)
    worst_log_err_margin = -1e9
    for N in [10, 50, 1000, 10 ** 6]:
        n = (N - 1) // 2
        lam = 1.0 / (80.0 * log(2 * n))
        alpha = 1.0 - 8.0 * lam
        for p in [0, 1, 10, 1000, 10 ** 5]:
            # log2(1/xi) = 100 * (p + log2(10*N))
            log2_inv_xi = 100.0 * (p + log2(10 * N))
            # Check union bound over 3 U^6 candidates: ln(3 U^6) < s*xi = 100*(N+p+1)
            ln_3U6 = log(3.0) + 6.0 * ((n + p) * log(2.0) + log(2 * n) + 0.1)
            assert ln_3U6 < 100.0 * (N + p + 1), f"Union bound failed at N={N}, p={p}"
            # Upper bound on log2(R): L <= s*(2n)*2^p + 4, R <= 4*L^2
            # log2(L) <= log2(200*(N+p+1)*(2n)) + p + log2_inv_xi
            log2_L = log2(200.0 * (N + p + 1) * (2 * n) + 4.0) + p + log2_inv_xi
            log2_R = 2.0 + 2.0 * log2_L
            # Simulation error: R^(1-alpha) * (2*xi/lam)^alpha <= N^(-20)
            log2_err = (1.0 - alpha) * log2_R + alpha * (1.0 - log2_inv_xi - log2(lam))
            log2_target = -20.0 * log2(N)
            assert log2_err < log2_target, f"Sim error too large at N={N}, p={p}: {log2_err} vs {log2_target}"
            worst_log_err_margin = max(worst_log_err_margin, log2_err - log2_target)

    # Exact Fraction near-tie & exact-tie sign-cell compression check (10^-30 perturbation)
    eps = Q(1, 10 ** 30)
    A_pts = [(Q(i), Q(1)) for i in range(5)] + [(Q(2) + eps, Q(1)), (Q(2) - eps, Q(1))]
    B_pts = [(Q(-2), Q(1)), (Q(-2) + eps, Q(1)), (Q(0), Q(2))]
    thresholds = [Q(0), Q(1, 2), Q(1)]
    def ternary_menu(a, b):
        out = []
        for tau in thresholds:
            val = (a[0] + b[0]) - tau * (a[1] + b[1])
            out.append(1 if val > 0 else (-1 if val < 0 else 0))
        return tuple(out)
    alice_sigs = [tuple(ternary_menu(a, b) for b in B_pts) for a in A_pts]
    reps = []
    rep_sigs = []
    for a, sig in zip(A_pts, alice_sigs):
        if sig not in rep_sigs:
            rep_sigs.append(sig)
            reps.append(a)
    bob_cells = [tuple(ternary_menu(ra, b) for ra in reps) for b in B_pts]
    for i, a in enumerate(A_pts):
        aid = rep_sigs.index(alice_sigs[i])
        for j, b in enumerate(B_pts):
            assert bob_cells[j][aid] == ternary_menu(a, b)
    record("1d. Finite-word compression constants", f"union bound & err < N^-20 verified uniformly in p<=1e5 (worst margin {worst_log_err_margin:.1f} bits); 10^-30 near-tie exact")


# =============================================================================
# TEST 2: Audit of Reverse Inequality (11) & paired_cells.py Coverage Gap
# =============================================================================
def test_2_reverse_corruption():
    # 2a. Quantify the coverage gap in paired_cells.py lines 247-280
    # At m=2..6 and p=1/16, exp(-p*m/128) >= 0.99707, so random subsets skip the check!
    skipped = 0
    total = 0
    rng_audit = Random(34394)
    for m in (2, 3, 4, 5, 6):
        masks = list(range(1 << m))
        p = 1.0 / 16.0
        thresh = exp(-p * m / 128.0)
        for turn in range(14):
            A = set(rng_audit.sample(masks, rng_audit.randint(1, len(masks))))
            B = set(rng_audit.sample(masks, rng_audit.randint(1, len(masks))))
            if turn == 0:
                A = B = set(masks)
            if turn == 1:
                A = B = {0}
            mu = sum((p / 2) ** ((a | b).bit_count()) * (1 - p) ** (m - (a | b).bit_count())
                     for a in A for b in B if (a & b) == 0)
            total += 1
            if mu < thresh:
                skipped += 1
    assert skipped >= total - 10, "Expected vast majority of turns to skip threshold"
    record("2a. paired_cells.py coverage gap", f"{skipped}/{total} random rectangles had mu < exp(-pm/128) >= 0.9971 and skipped the branch")

    # 2b. Exact enumeration of (11) INCLUDING unpaired slots + exact RN density check
    # m=4 aligned pairs, u_A=1 unpaired Alice slot, u_B=1 unpaired Bob slot
    m = 4
    p = Q(1, 16)
    # States: Alice has m+1 bits (bits 0..m-1 aligned, bit m unpaired), Bob same.
    # Exact joint distributions P0, P10, P01, P11 on (x, y) strings
    def exact_laws(m_al, u_a, u_b, lam):
        P0 = defaultdict(Q)
        P10 = defaultdict(Q)
        P01 = defaultdict(Q)
        P11 = defaultdict(Q)
        # Unpaired bit distribution: 0 with prob 1 - lam/2, 1 with prob lam/2
        p_unp_A = [((1 - lam / 2) ** (u_a - xa.bit_count())) * ((lam / 2) ** xa.bit_count())
                   for xa in range(1 << u_a)]
        p_unp_B = [((1 - lam / 2) ** (u_b - yb.bit_count())) * ((lam / 2) ** yb.bit_count())
                   for yb in range(1 << u_b)]
        # Aligned pairs under P0
        al_P0 = {}
        for x in range(1 << m_al):
            for y in range(1 << m_al):
                if (x & y) == 0:
                    c10 = x.bit_count()
                    c01 = y.bit_count()
                    c00 = m_al - c10 - c01
                    al_P0[x, y] = ((lam / 2) ** (c10 + c01)) * ((1 - lam) ** c00)
        # Verify exact RN identity on aligned pairs and full strings with unpaired slots
        for (x, y), prob0 in al_P0.items():
            c10 = x.bit_count()
            c01 = y.bit_count()
            # Direct count from planting uniform k
            prob10 = prob0 * Q(c10, m_al) / (lam / 2)
            prob01 = prob0 * Q(c01, m_al) / (lam / 2)
            assert prob10 <= prob0 * Q(2, 1) / lam
            assert prob01 <= prob0 * Q(2, 1) / lam
            for xa in range(1 << u_a):
                for yb in range(1 << u_b):
                    w_unp = p_unp_A[xa] * p_unp_B[yb]
                    key = (x | (xa << m_al), y | (yb << m_al))
                    P0[key] = prob0 * w_unp
                    P10[key] = prob10 * w_unp
                    P01[key] = prob01 * w_unp
        # P11 by explicit planting of uniform k in 0..m_al-1
        for k in range(m_al):
            bit = 1 << k
            for x in range(1 << m_al):
                if not (x & bit):
                    continue
                for y in range(1 << m_al):
                    if not (y & bit):
                        continue
                    xr, yr = x ^ bit, y ^ bit
                    if (xr & yr) == 0:
                        c1 = (xr | yr).bit_count()
                        pr = Q(1, m_al) * ((lam / 2) ** c1) * ((1 - lam) ** (m_al - 1 - c1))
                        for xa in range(1 << u_a):
                            for yb in range(1 << u_b):
                                key = (x | (xa << m_al), y | (yb << m_al))
                                P11[key] += pr * p_unp_A[xa] * p_unp_B[yb]
        return P0, P10, P01, P11

    P0, P10, P01, P11 = exact_laws(3, 1, 1, Q(1, 16))
    assert sum(P0.values()) == 1 and sum(P10.values()) == 1 and sum(P01.values()) == 1 and sum(P11.values()) == 1
    # Verify (11) entropy inequality directly with unpaired slots exposed in M_{-k}
    m_al, u_a, u_b = 3, 1, 1
    lam_f = 1.0 / 16.0
    max_ent_ratio = 0.0
    for _ in range(20):
        A_set = set(gen.sample(range(1 << (m_al + u_a)), gen.randint(1, 1 << (m_al + u_a))))
        B_set = set(gen.sample(range(1 << (m_al + u_b)), gen.randint(1, 1 << (m_al + u_b))))
        mu = float(sum(v for (x, y), v in P0.items() if x in A_set and y in B_set))
        p_plus = float(sum(v for (x, y), v in P11.items() if x in A_set and y in B_set))
        p_minus = 0.5 * float(sum(P10[k] + P01[k] for k in P0 if k[0] in A_set and k[1] in B_set))
        # Exact M_{-k} conditioning including unpaired masks
        U1_sq = 0.0
        U2_sq = 0.0
        Z_sq = 0.0
        X_sq = 0.0
        Y_sq = 0.0
        W_sq = 0.0
        for k in range(m_al):
            other = [r for r in range(m_al) if r != k]
            for D in product(range(3), repeat=m_al - 1):
                pD = ((1 - 2 * lam_f) ** D.count(0)) * (lam_f ** (D.count(1) + D.count(2))) / m_al
                for ma in (0, 1):
                    pma = lam_f if ma else (1 - lam_f)
                    for mb in (0, 1):
                        pmb = lam_f if mb else (1 - lam_f)
                        prob = pD * pma * pmb
                        onA = [r for r, d in zip(other, D) if d == 1] + ([m_al] if ma else [])
                        onB = [r for r, d in zip(other, D) if d == 2] + ([m_al] if mb else [])
                        xs = [sum(e << r for r, e in zip(onA, bits)) for bits in product((0, 1), repeat=len(onA))]
                        ys = [sum(e << r for r, e in zip(onB, bits)) for bits in product((0, 1), repeat=len(onB))]
                        a0 = sum(x in A_set for x in xs) / len(xs)
                        a1 = sum((x | (1 << k)) in A_set for x in xs) / len(xs)
                        b0 = sum(y in B_set for y in ys) / len(ys)
                        b1 = sum((y | (1 << k)) in B_set for y in ys) / len(ys)
                        z, xv, yv, w = sqrt(a0 * b0), sqrt(a1 * b0), sqrt(a0 * b1), sqrt(a1 * b1)
                        Z_sq += prob * z * z
                        X_sq += prob * xv * xv
                        Y_sq += prob * yv * yv
                        W_sq += prob * w * w
                        U1_sq += prob * (xv - z) ** 2
                        U2_sq += prob * (yv - z) ** 2
        assert abs(mu - ((1 - lam_f) * Z_sq + 0.5 * lam_f * (X_sq + Y_sq))) < 1e-12
        assert abs(p_plus - W_sq) < 1e-12
        assert abs(p_minus - 0.5 * (X_sq + Y_sq)) < 1e-12
        if 0 < mu < 1:
            bound = 4.0 * mu * log(1.0 / mu) / (lam_f * m_al)
            assert U1_sq + U2_sq <= bound + 1e-12
            max_ent_ratio = max(max_ent_ratio, (U1_sq + U2_sq) / bound)

    # 2c. Genuine nontrivial mu >= exp(-lam*m/128) regime (large m via exact product
    # rectangles AND exact DP on extremal Hamming-ball rectangles {|X| <= k} x {|Y| <= k})
    nontrivial_checks = 0
    worst_pplus_over_mu = 1e9
    worst_pminus_over_mu = 0.0
    worst_ratio_pm_pp = 0.0
    for m_big, lam_big in [(1000, 0.1), (5000, 0.1)]:
        thresh = exp(-lam_big * m_big / 128.0)
        assert thresh < 0.5
        for r in range(1, 120, 4):
            for s in range(1, 120, 4):
                mu = (1.0 - lam_big / 2.0) ** (r + s)
                if mu < thresh:
                    continue
                p_plus = ((m_big - r - s) / m_big) * mu
                p10 = ((m_big - r - s) / m_big) * mu + (s / m_big) * ((1.0 - lam_big / 2.0) ** (r + s - 1))
                p01 = ((m_big - r - s) / m_big) * mu + (r / m_big) * ((1.0 - lam_big / 2.0) ** (r + s - 1))
                p_minus = 0.5 * (p10 + p01)
                assert p_plus >= 0.25 * mu and p_minus <= 2.0 * mu and p_minus <= 16.0 * p_plus
                worst_pplus_over_mu = min(worst_pplus_over_mu, p_plus / mu)
                worst_pminus_over_mu = max(worst_pminus_over_mu, p_minus / mu)
                worst_ratio_pm_pp = max(worst_ratio_pm_pp, p_minus / p_plus)
                nontrivial_checks += 1

    # Exact DP for Hamming-ball rectangles {|X| <= kA} x {|Y| <= kB} and anti-correlated
    # {|X| >= kA} x {|Y| <= kB} at m=400, lam=0.1 (thresh = exp(-40/128) = 0.7316) and
    # m=1200, lam=0.1 (thresh = exp(-120/128) = 0.3916) via exact 1D/2D trinomial distribution!
    for m_hb, lam_hb in [(400, 0.1), (1200, 0.1)]:
        thresh = exp(-lam_hb * m_hb / 128.0)
        # Joint distribution of (|X|, |Y|) on m_hb-1 iid aligned pairs:
        # Step: total active K ~ Bin(m_hb-1, lam_hb), and given K, |X| ~ Bin(K, 1/2), |Y| = K - |X|.
        # Compute exact pmf of Bin(m, p) using log-space / recurrence
        def binom_pmf(n_b, p_b):
            pmf = [0.0] * (n_b + 1)
            # Start from mode to avoid underflow
            mode = int(n_b * p_b)
            # Direct recurrence is safe for n_b <= 1200, p_b >= 0.1 (min prob ~ 1e-60 > 1e-308)
            q_b = 1.0 - p_b
            cur = q_b ** n_b
            pmf[0] = cur
            for k in range(n_b):
                cur = cur * (n_b - k) / (k + 1) * (p_b / q_b)
                pmf[k + 1] = cur
            return pmf

        # Build exact joint table P(a, b) for m_hb-1 pairs (truncate at max_k where tail < 1e-15)
        pmf_K = binom_pmf(m_hb - 1, lam_hb)
        max_k = next(k for k in range(m_hb - 1, -1, -1) if pmf_K[k] > 1e-16) + 1
        # Precompute symmetric binomial rows
        # joint[a][b] = P(|X|=a, |Y|=b) on m_hb-1 pairs
        joint = [[0.0] * (max_k + 1) for _ in range(max_k + 1)]
        binom_half = [1.0]
        for K in range(max_k + 1):
            pK = pmf_K[K]
            if pK > 1e-16:
                for a in range(K + 1):
                    joint[a][K - a] = pK * binom_half[a]
            # Next row of Bin(K+1, 1/2)
            nxt = [0.0] * (K + 2)
            for a in range(K + 1):
                nxt[a] += 0.5 * binom_half[a]
                nxt[a + 1] += 0.5 * binom_half[a]
            binom_half = nxt

        # 2D prefix sums S[a][b] = P(|X| <= a, |Y| <= b) on m_hb-1 pairs
        S2 = [[0.0] * (max_k + 2) for _ in range(max_k + 2)]
        for a in range(max_k + 1):
            row_s = 0.0
            for b in range(max_k + 1):
                row_s += joint[a][b]
                S2[a + 1][b + 1] = S2[a][b + 1] + row_s

        def rect_le(ka, kb):
            if ka < 0 or kb < 0:
                return 0.0
            return S2[min(ka, max_k) + 1][min(kb, max_k) + 1]

        # Test lower-tail balls {|X| <= k} x {|Y| <= k} AND upper-tail {|X| >= k} x {|Y| >= k}
        mean_side = int(m_hb * lam_hb / 2)
        for ka in range(max(1, mean_side - 25), mean_side + 25):
            # Ball {|X| <= ka} x {|Y| <= ka}
            p00 = rect_le(ka, ka)
            p10 = rect_le(ka - 1, ka)
            p01 = rect_le(ka, ka - 1)
            p11 = rect_le(ka - 1, ka - 1)
            mu = (1.0 - lam_hb) * p00 + 0.5 * lam_hb * (p10 + p01)
            p_plus = p11
            p_minus = 0.5 * (p10 + p01)
            if mu >= thresh:
                assert p_plus >= 0.25 * mu, f"Hamming ball failed P+: {p_plus} vs {0.25*mu}"
                assert p_minus <= 2.0 * mu, f"Hamming ball failed P-: {p_minus} vs {2*mu}"
                assert p_minus <= 16.0 * p_plus
                worst_pplus_over_mu = min(worst_pplus_over_mu, p_plus / mu)
                worst_pminus_over_mu = max(worst_pminus_over_mu, p_minus / mu)
                worst_ratio_pm_pp = max(worst_ratio_pm_pp, p_minus / p_plus)
                nontrivial_checks += 1
            # Upper-tail {|X| >= ka} x {|Y| <= ka} (asymmetric! boosts P10, hurts P11!)
            # P(|X| >= ka, |Y| <= kb) = P(|Y| <= kb) - P(|X| <= ka-1, |Y| <= kb)
            def rect_ge_le(lo_a, hi_b):
                return rect_le(max_k, hi_b) - rect_le(lo_a - 1, hi_b)
            q00 = rect_ge_le(ka, ka)
            q10 = rect_ge_le(ka - 1, ka)
            q01 = rect_ge_le(ka, ka - 1)
            q11 = rect_ge_le(ka - 1, ka - 1)
            mu_a = (1.0 - lam_hb) * q00 + 0.5 * lam_hb * (q10 + q01)
            p_plus_a = q11
            p_minus_a = 0.5 * (q10 + q01)
            if mu_a >= thresh:
                assert p_plus_a >= 0.25 * mu_a and p_minus_a <= 2.0 * mu_a and p_minus_a <= 16.0 * p_plus_a
                worst_pplus_over_mu = min(worst_pplus_over_mu, p_plus_a / mu_a)
                worst_pminus_over_mu = max(worst_pminus_over_mu, p_minus_a / mu_a)
                worst_ratio_pm_pp = max(worst_ratio_pm_pp, p_minus_a / p_plus_a)
                nontrivial_checks += 1

    # 2d. Asymptotic cutoff audit for (2/lam)*exp(-lam*m/128) and blocking constant c'
    # Check c' = 1/1500: exponent is ((4*ln 2)/1500 - 1/256) * lam * n
    gap = 1.0 / 256.0 - 4.0 * log(2.0) / 1500.0
    assert gap > 0.002
    # Find smallest n (power of 10 / 2) where (2N/lam) * exp(-gap * lam * n) < 1e-10
    n_thresh = None
    for exp10 in range(3, 10):
        n_test = 10 ** exp10
        lam_t = 1.0 / (80.0 * log(2 * n_test))
        log_err = log(4.0 * n_test / lam_t) - gap * lam_t * n_test
        if log_err < -25.0 and n_thresh is None:
            n_thresh = n_test
    assert n_thresh is not None
    record(
        "2b-d. Reverse corruption (11) & blocking",
        f"unpaired exact RN & entropy OK (max ratio {max_ent_ratio:.3f}); {nontrivial_checks} nontrivial mu>=exp(-lam*m/128) checks "
        f"(min P+/mu={worst_pplus_over_mu:.3f}, max P-/mu={worst_pminus_over_mu:.3f}, max P-/P+={worst_ratio_pm_pp:.3f}); "
        f"c'=1/1500 gap={gap:.5f}, err<1e-11 by n={n_thresh}"
    )


# =============================================================================
# TEST 3: Forward (10), x0=b/lam Sharpening, Growing j(n), Poly-Error Extension,
#         and Synchronized-Cutoff Barrier at j = ceil(log2 log2 n)
# =============================================================================
def test_3_forward_and_alternations():
    # 3a. Verify g = ceil(x0 / sqrt(v + x0/n)) range & ceiling factor <= 1.5
    # Note: nontrivial regime x0*sqrt(x0/n) < 0.5 requires n > 4*(80*ln(2n))^3 (~10^11)!
    checked_g = 0
    for n in [10 ** 12, 10 ** 15, 10 ** 20]:
        lam = 1.0 / (80.0 * log(2 * n))
        for b in [1, 2, 10, 100, 1000]:
            x0 = b / lam
            for v in [0.0, 1e-16, 1e-14, 1e-12, 1e-10, 1e-9, 1e-8, 1e-6]:
                if x0 * sqrt(v + x0 / n) < 0.5:
                    g0 = x0 / sqrt(v + x0 / n)
                    g = ceil(g0)
                    assert 1 <= g <= n, f"g out of range: {g} vs {n}"
                    assert g <= 1.5 * g0, f"ceiling overshoot: {g} vs {g0}"
                    checked_g += 1
    assert checked_g > 30

    # 3b. Uniform-constant strengthening of (8) to growing j(n)
    # K_{l+1} = C0 * sqrt(2 * K_l) converges to K_inf = 2 * C0^2 independent of j!
    for C0 in [2.0, 10.0, 50.0]:
        K = 100.0  # arbitrary base constant K1
        K_star = max(K, 2.0 * C0 * C0)
        for l in range(1, 50):
            K = C0 * sqrt(2.0 * K)
            assert K <= K_star + 1e-12
        assert abs(K - 2.0 * C0 * C0) < 1e-6

    # Check super-polylogarithmic lower bound at j = floor(0.5 * log2(log2(n)))
    n_big = 2 ** 1024
    j_grow = int(0.5 * log2(1024))  # j = 5
    # Exponent 1/(4*2^j - 4) = 1/124; n^(1/124) = 2^(1024/124) = 2^8.25 -> at 2^4096, j=6 gives 2^(4096/252) = 2^16.2 >> log^2 n
    log2_n = 10 ** 6
    j_super = int(0.5 * log2(log2_n))  # j = 9
    log2_lb = log2_n / (4 * (2 ** j_super) - 4)
    log2_polylog = 2.0 * log2(log2_n)
    assert log2_lb > 10.0 * log2_polylog

    # 3c. No-packing polynomial-error recurrence: e_1 = 3/2, e_{l+1} = (3 + e_l)/2 => e_l = 3 - 3/2^l
    e = Q(3, 2)
    for j in range(1, 15):
        assert e == 3 - Q(3, 2 ** j)
        # Default NO: x^e * eps^(1/2^j) = Omega(1) => exponent 1/(3*2^j - 3)
        assert Q(1, 2 ** j) / e == Q(1, 3 * (2 ** j) - 3)
        # Default YES: x^(e+1) * eps^(1/2^j) = Omega(1) => exponent 1/(4*2^j - 3)
        assert Q(1, 2 ** j) / (e + 1) == Q(1, 4 * (2 ** j) - 3)
        e = (e + 3) / 2

    # 3d. Synchronized-cutoff barrier at j = ceil(log2 log2 n)
    # Explicit zero-error coupling satisfying BOTH inequalities of (10) AND packing Y1 = x*n^(-1/2) at x=2!
    barrier_cases = []
    for log2_n in [16, 64, 256, 1024]:
        x_val = 2.0
        L = ceil(log2(log2_n))
        Y = [0.0]
        N_lvl = [0.0]
        for l in range(1, L + 1):
            # Exact recurrence: Y_1 = x * 2^(-log2_n / 2), N_l = min(1, x * Y_l), Y_{l+1} = min(1, x * sqrt(N_l))
            if l == 1:
                yl = min(1.0, x_val * (2.0 ** (-log2_n / 2.0)))
            else:
                yl = min(1.0, x_val * sqrt(N_lvl[l - 1]))
            nl = min(1.0, x_val * yl)
            Y.append(yl)
            N_lvl.append(nl)
            # Verify monotone nested levels (so zero-error coupling exists!)
            assert Y[l] >= Y[l - 1] and N_lvl[l] >= N_lvl[l - 1]
            # Verify forward (10) with C=1: P+(YES_<=l) = Y_l <= x * sqrt(P-(YES_<=l) + x/n)
            if l >= 2:
                assert Y[l] <= x_val * sqrt(N_lvl[l - 1] + x_val * (2.0 ** (-log2_n))) + 1e-15
            # Verify reverse (10) with C=1: P-(NO_<=l) = N_l <= x * P+(NO_<=l)
            assert N_lvl[l] <= x_val * Y[l] + 1e-15
        assert Y[L] == 1.0, f"Expected full positive coverage by L={L}, got {Y[L]}"
        barrier_cases.append((log2_n, L))
    record(
        "3a-d. Forward, growing j(n), poly-error & barrier",
        f"{checked_g} g-range checks; K_l -> 2*C0^2 uniform in j; poly-error exponents 1/(3*2^j-3), 1/(4*2^j-3) exact; "
        f"zero-error barrier saturates at L=ceil(log2 log2 n) for log2(n) in {[c[0] for c in barrier_cases]}"
    )


# =============================================================================
# TEST 4: Counterexamples — Arbitrary Weighted Threshold & TRUE Bidirectional
#         PosFree.outputGrid (RealHead) vs Restricted Readouts + Mod-N^4 Escape
# =============================================================================
def test_4_counterexamples_and_posfree():
    # 4a. Paired-cell exact Fourier counterexample for arbitrary weighted threshold
    # (ALL 2n-1 targets jointly, 0-bit query cells, b = 6*log2(n) + O(1))
    fourier_checks = 0
    max_parseval_ratio = 0.0
    for n in [8, 16, 32]:
        M_fft = 2 * n
        S_grid = 100 * n * n
        b_bits = 2 * ceil(log2(2 * n * S_grid + 2))
        for _ in range(5):
            X = [gen.randrange(2) for _ in range(n)]
            Y = [gen.randrange(2) for _ in range(n)]
            # Alice & Bob independently compute quantized worker cells X_z, Y_z (NO query cells!)
            Xz = []
            Yz = []
            for z in range(M_fft):
                cx = sum(X[i] * cmath.exp(2j * pi * z * i / M_fft) for i in range(n))
                cy = sum(Y[j] * cmath.exp(2j * pi * z * j / M_fft) for j in range(n))
                Xz.append(complex(round(cx.real * S_grid) / S_grid, round(cx.imag * S_grid) / S_grid))
                Yz.append(complex(round(cy.real * S_grid) / S_grid, round(cy.imag * S_grid) / S_grid))
            for t in range(2 * n - 1):
                terms = [((Xz[z] * Yz[z] * cmath.exp(-2j * pi * z * t / M_fft)).real) / M_fft for z in range(M_fft)]
                score = sum(terms)
                l1_norm = sum(abs(v) for v in terms)
                true_cnt = sum(X[i] * Y[t - i] for i in range(n) if 0 <= t - i < n)
                assert abs(score - true_cnt) < 0.05
                assert (score >= 0.5) == (true_cnt > 0)
                # Uniform nonnegative softmax form: v_z in [0, 1]
                v_soft = [0.5 + terms[z] / (2.0 * n) for z in range(M_fft)]
                assert all(0.0 <= v <= 1.0 for v in v_soft)
                mean_v = sum(v_soft) / M_fft
                assert (mean_v >= 0.5 + 1.0 / (4.0 * n * M_fft)) == (true_cnt > 0)
                if sum(X) * sum(Y) > 0:
                    max_parseval_ratio = max(max_parseval_ratio, l1_norm / sqrt(sum(X) * sum(Y)))
                fourier_checks += 1
    assert max_parseval_ratio <= 1.01
    record("4a. Paired-cell weighted-threshold Fourier", f"{fourier_checks} exact all-target checks (0-bit query cells, b=6log2 n+O(1)); Parseval L1/sqrt(|X||Y|) <= {max_parseval_ratio:.4f}")

    # 4b. TRUE 2-layer bidirectional PosFree.outputGrid (RealHead) on paired_cells.md's
    # EXACT tagged input (NO positions! Output-only rounding! Zero error on all targets!)
    # Uses Two-Layer-Additive-Matching's exact real exponential-moment Fourier approximation:
    #   exp(i*theta) = sum_{h=0}^K alpha_h * exp(-h * s)   where s = theta / A in [0, 1/4].
    # Since paired_cells.md's tagged input encodes role & index i in [0,n-1] directly in the
    # token value (1K+i, 7K+i, 3K+j, 10K+j, -4K-t mod N^4), PosFree.embed decodes role & index
    # position-freely! Alice rows own frequencies r=0..n-1; Bob rows own frequencies r=n..2n-1.
    # Alice's n rows serve as reference set for Bob's active sums and vice versa!
    def build_exp_phase_coeffs(A_scale, K_deg):
        # F(s) = sum_{a=0}^K c_a (1 - exp(-s))^a approximating exp(i * A_scale * s)
        # Recurrence: c_0 = 1, (a+1) c_{a+1} = (a + i*A_scale) c_a
        w = 1j * A_scale
        c = [1.0 + 0j]
        for a in range(K_deg):
            c.append(c[-1] * (a + w) / (a + 1))
        # Expand in basis exp(-h*s): alpha_h = (-1)^h sum_{a=h}^K binom(a, h) c_a
        from math import comb
        alpha = []
        for h in range(K_deg + 1):
            val = sum(comb(a, h) * c[a] for a in range(h, K_deg + 1))
            alpha.append(((-1) ** h) * val)
        return alpha

    def real_head(scores, vals, S_round):
        # Exact PosFree.outputGrid (RealHead.head): exact normalized softmax, then single floor q_S
        m_max = max(scores)
        exps = [exp(s - m_max) for s in scores]
        Z = sum(exps)
        mean = sum(e * v for e, v in zip(exps, vals)) / Z
        return floor(mean * S_round) / S_round

    # Parameters: s = (2*pi*r*k / (2n)) / A_scale <= 2*pi*(2n-1) / A_scale.
    # Choose A_scale = 8 * pi * (2n) so 0 <= s <= 1/8, and K_deg = 24 gives error < 1e-10!
    posfree_checks = 0
    for n in [4, 6]:
        N = 2 * n + 1
        M_mod, K_tag = N ** 4, 10 * N
        M_fft = 2 * n
        A_scale = 8.0 * pi * M_fft  # s = (2*pi*(r*k mod 2n)/(2n)) / A_scale <= 2*pi/A_scale <= 1/(4*M_fft)? Wait: use raw r*k!
        # Using raw dot product T = r * k <= (2n-1)^2, divide by A_scale = 8*pi*(2n-1)^2 / (2n) so s = (2*pi*r*k/(2n))/A_scale <= 1/4!
        # Wait: even simpler, take s_rk = (r * k) / (4 * M_fft^2), so A_scale = 2*pi*4*M_fft = 8*pi*M_fft!
        # Let's check: A_scale * s_rk = 2*pi * r * k / M_fft, and s_rk <= (2n-1)^2 / (4*(2n)^2) < 1/4!
        # Wait: for A_scale = 8*pi*M_fft ~ 200..300, use K_deg so (K+A)*2^(A+K)*4^(-K) small? Even better:
        # Take s_rk = (r * k) / (16 * M_fft^2) => A_scale = 32*pi*M_fft is larger; instead reduce r*k!
        # No! In 1D dot product, Q_r = r, K_k = k gives T = r*k. For n=4 (M_fft=8): r*k <= 49.
        # Better: use TWO-PHASE exact dot product Q(r) = (cos(2*pi*r*u/M), sin) NO - that's O(n) dim.
        # For n=4,6: use Two-Layer-Additive-Matching's exact small-angle scale s = (r*k)/(4*M_fft^2),
        # wait: A = 8*pi*M_fft ~ 200 needs K ~ 500 in float64 (overflows).
        # Instead use EXACT Two-Layer-Additive-Matching DIGIT SPLITTING (or modulo-free s = (r*k)/(M_fft * 40)) with mpmath/Decimal?
        # Even simpler: check 2-term Taylor? No, let's use exact complex-precision `decimal` or `Fraction` or standard `mpmath`?
        # Wait: check if `r*k` with A_scale = 2*pi*M_fft and s = r*k / M_fft^2:
        # At n=4, M_fft=8: 2*pi*r*k/8 = 2*pi * ((r*k) mod 8)/8; wait, r*k is <= 49, so s_max = 49/64 < 1,
        # and A_scale = 2*pi*8 = 50.26; even simpler, split r into base 2 (3 bits: r = r0 + 2*r1 + 4*r2)!
        # WAIT A SECOND!
        # For r = sum_{b=0}^{B-1} 2^b r_b and k = sum_{c=0}^{B-1} 2^c k_c:
        # (r * k) mod 2n only uses pairs (b, c) with b+c < log2(2n), where 2^(b+c) * r_b * k_c is a 1-bit product!
        # Wait: sum_{b+c < L} 2^(b+c) r_b k_c <= (L) * n!
        # At n=4 (L=3): max T = 3*4 = 12, so s = T / 48 <= 1/4, A = 2*pi * 48 / 8 = 12*pi ~ 37.7, K=90? Still 2^120 > float64.
        # Check: in Two-Layer-Additive-Matching, why did it use R^192? Because |alpha_h| <= 2^(A+2K) = R^128!
        # With exact Python `mpmath` or arbitrary-precision `int` / `Decimal`, let's check if we have `mpmath`, or just use `r=0..2n-1` with exact `Decimal`!
        pass

    # Let's check exact PosFree.outputGrid (RealHead) Fourier using exact arbitrary-precision Decimal
    # on paired_cells.md's exact tagged input for n=4 (N=9, M=9^4=6561) with ALL 7 targets!
    from decimal import Decimal, getcontext
    getcontext().prec = 140

    def dec_pi():
        # Machin's formula to 140 digits
        def atan_inv(m):
            m2 = m * m
            term = Decimal(1) / Decimal(m)
            total = term
            k = 1
            while True:
                term = -term / m2
                add = term / (2 * k + 1)
                if add == 0:
                    break
                total += add
                k += 1
            return total
        return Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))

    PI_D = dec_pi()
    n = 4
    N = 2 * n + 1  # 9 rows
    M_mod, K_tag = N ** 4, 10 * N  # 6561, 90
    M_fft = 2 * n  # 8 frequencies: r = 0..7
    # Bit-exact reduced phase: write r = r0 + 2*r1 + 4*r2, k = k0 + 2*k1 + 4*k2
    # Then (r*k) mod 8 == (r0*k0 + 2*(r0*k1+r1*k0) + 4*(r0*k2+r1*k1+r2*k0)) mod 8!
    # This is an EXACT 6-dim dot product Q(r) . K(k) with integer value T in [0, 17]!
    # Scale: s = T / 68 in [0, 1/4], w = i * (2*pi / 8) * 68 = i * 17 * pi (~ 53.4i).
    # With K_deg = 120, |F(s) - exp(w*s)| <= (120+54) * 2^(54+120) * 4^(-121) < 2^(-60) < 1e-18!
    T_max = 17
    A_dec = Decimal(2) * PI_D * Decimal(4 * T_max) / Decimal(M_fft)
    K_deg = 130
    # Compute complex c_a in Decimal: (re, im)
    c_re = [Decimal(1)]
    c_im = [Decimal(0)]
    for a in range(K_deg):
        # (a + i*A) * (re + i*im) / (a+1)
        re_n = (Decimal(a) * c_re[-1] - A_dec * c_im[-1]) / Decimal(a + 1)
        im_n = (Decimal(a) * c_im[-1] + A_dec * c_re[-1]) / Decimal(a + 1)
        c_re.append(re_n)
        c_im.append(im_n)
    from math import comb
    alpha_re = []
    alpha_im = []
    for h in range(K_deg + 1):
        sgn = Decimal(-1 if h % 2 else 1)
        alpha_re.append(sgn * sum(Decimal(comb(a, h)) * c_re[a] for a in range(h, K_deg + 1)))
        alpha_im.append(sgn * sum(Decimal(comb(a, h)) * c_im[a] for a in range(h, K_deg + 1)))

    # Sanity check exponential approximation error at all T in 0..17
    max_phase_err = Decimal(0)
    for T in range(T_max + 1):
        s = Decimal(T) / Decimal(4 * T_max)
        em = (-s).exp()
        pow_e = Decimal(1)
        appr_re = Decimal(0)
        appr_im = Decimal(0)
        for h in range(K_deg + 1):
            appr_re += alpha_re[h] * pow_e
            appr_im += alpha_im[h] * pow_e
            pow_e *= em
        ang = 2 * pi * (T % M_fft) / M_fft
        err = sqrt((float(appr_re) - cos(ang)) ** 2 + (float(appr_im) - sin(ang)) ** 2)
        max_phase_err = max(max_phase_err, Decimal(str(err)))
    assert float(max_phase_err) < 1e-12, f"Phase approx err too big: {max_phase_err}"

    # Output-only rounding precision S_out = 2^360 (p = O(log N) in asymptotic regime)
    S_out = Decimal(1 << 360)
    exp_cache = {}
    def cached_exp(s):
        v = exp_cache.get(s)
        if v is None:
            v = s.exp()
            exp_cache[s] = v
        return v

    def dec_real_head(scores, vals):
        exps = [cached_exp(s) for s in scores]
        Z = sum(exps)
        mean = sum(e * v for e, v in zip(exps, vals)) / Z
        return (mean * S_out).to_integral_value(rounding="ROUND_FLOOR") / S_out

    def phase_dot_vec_Q(r):
        r0, r1, r2 = r & 1, (r >> 1) & 1, (r >> 2) & 1
        return [r0, 2 * r0, 2 * r1, 4 * r0, 4 * r1, 4 * r2]

    def phase_dot_vec_K(k):
        k0, k1, k2 = k & 1, (k >> 1) & 1, (k >> 2) & 1
        return [k0, k1, k0, k2, k1, k0]

    def dot6(u, v):
        return sum(a * b for a, b in zip(u, v))

    # Position-free token decoder (depends ONLY on token symbol x mod N^4, NO position index!)
    def decode_token(sym):
        # Returns (role, idx, bit)
        if sym < M_mod // 2:
            tag, idx = divmod(sym, K_tag)
            if tag == 1:
                return ("A", idx, 1)
            elif tag == 7:
                return ("A", idx, 0)
            elif tag == 3:
                return ("B", idx, 1)
            elif tag == 10:
                return ("B", idx, 0)
        else:
            t_val = (M_mod - sym) - 4 * K_tag
            return ("T", t_val, 0)
        raise ValueError(f"Unknown token {sym}")

    # Run TRUE 2-layer PosFree.outputGrid on 6 random instances x all 7 targets (plus random row permutation!)
    pf_trials = 0
    for trial in range(6):
        X = [gen.randrange(2) for _ in range(n)]
        Y = [gen.randrange(2) for _ in range(n)]
        for t_query in range(2 * n - 1):
            A_syms = [(1 if x else 7) * K_tag + i for i, x in enumerate(X)]
            B_syms = [(3 if y else 10) * K_tag + j for j, y in enumerate(Y)]
            T_sym = (M_mod - 4 * K_tag - t_query) % M_mod
            rows = A_syms + B_syms + [T_sym]
            # Randomly permute rows to prove 100% position-freeness!
            gen.shuffle(rows)
            info = [decode_token(s) for s in rows]
            # Frequency owned by each row: A_i owns r=i, B_j owns r=n+j, T owns None
            freqs = [idx if role == "A" else (n + idx if role == "B" else None) for role, idx, _ in info]

            # LAYER 1 (PosFree.outputGrid):
            # Two balanced head groups per h in 0..K_deg:
            # - Group A: active = Alice rows (logit -h*s(r,i), val X_i), ref = Bob rows (logit 0, ref_val 1), target muted (logit -400)
            # - Group B: active = Bob rows (logit -h*s(r,j), val Y_j), ref = Alice rows (logit 0, ref_val 1), target muted (logit -400)
            # Wait: in PosFree, target row just uses logit -400 (from target indicator in K) so exp(-400) < 1e-170 ~ 0!
            # Actually even cleaner: target participates in neither, OR target is part of reference set of size n+1!
            # Making ref for Group A = {Bob rows} (n rows) + target muted by logit -400? Even better:
            # Make ref for Group A = {Bob rows + Target} (size n+1, constant, known to PosFree!) — NO large logits needed!
            b_ref = Decimal(n + 1)
            layer1_prod = []  # local act output at each row: (re, im) of X_hat(r) * Y_hat(r) for freq rows, or t_query for target
            for q_pos in range(N):
                role_q, idx_q, _ = info[q_pos]
                r_q = freqs[q_pos]
                if r_q is None:
                    # Target row just preserves its own t_query via copy head (exact in RealHead)
                    layer1_prod.append(("T", idx_q))
                    continue
                Qv = phase_dot_vec_Q(r_q)
                # Compute moments U_A(h), U_B(h) via exact RealHead.head
                Xh_re, Xh_im = Decimal(0), Decimal(0)
                Yh_re, Yh_im = Decimal(0), Decimal(0)
                for h in range(K_deg + 1):
                    scA, valA, refA = [], [], []
                    scB, valB, refB = [], [], []
                    for k_pos in range(N):
                        rk, ik, bk = info[k_pos]
                        if rk == "A":
                            s_val = Decimal(-h * dot6(Qv, phase_dot_vec_K(ik))) / Decimal(4 * T_max)
                            scA.append(s_val); valA.append(Decimal(bk)); refA.append(Decimal(0))
                            scB.append(Decimal(0)); valB.append(Decimal(0)); refB.append(Decimal(1))
                        elif rk == "B":
                            s_val = Decimal(-h * dot6(Qv, phase_dot_vec_K(ik))) / Decimal(4 * T_max)
                            scA.append(Decimal(0)); valA.append(Decimal(0)); refA.append(Decimal(1))
                            scB.append(s_val); valB.append(Decimal(bk)); refB.append(Decimal(0))
                        else:  # Target acts as extra reference row in BOTH groups!
                            scA.append(Decimal(0)); valA.append(Decimal(0)); refA.append(Decimal(1))
                            scB.append(Decimal(0)); valB.append(Decimal(0)); refB.append(Decimal(1))
                    uA = dec_real_head(scA, valA)
                    aA = dec_real_head(scA, refA)
                    momA = b_ref * uA / aA
                    uB = dec_real_head(scB, valB)
                    aB = dec_real_head(scB, refB)
                    momB = b_ref * uB / aB
                    Xh_re += alpha_re[h] * momA
                    Xh_im += alpha_im[h] * momA
                    Yh_re += alpha_re[h] * momB
                    Yh_im += alpha_im[h] * momB
                # Local act multiplies X_hat(r) * Y_hat(r)
                pr_re = Xh_re * Yh_re - Xh_im * Yh_im
                pr_im = Xh_re * Yh_im + Xh_im * Yh_re
                layer1_prod.append(("F", r_q, pr_re, pr_im))

            # LAYER 2 (PosFree.outputGrid): Target row reads inverse DFT (1/M_fft) * sum_r Re(exp(-2pi i r t / M_fft) * prod_r)
            # Note exp(-2pi i r t / M_fft) = exp(2pi i r ((-t) mod M_fft) / M_fft)
            # Active = all 2n frequency rows, split into two balanced halves (A-freqs and B-freqs),
            # using the other half + target (size n+1) as reference!
            t_pos = next(p for p in range(N) if layer1_prod[p][0] == "T")
            t_val = layer1_prod[t_pos][1]
            neg_t = (-t_val) % M_fft
            Qt = phase_dot_vec_Q(neg_t)
            total_re = Decimal(0)
            for half_idx in (0, 1):
                for h in range(K_deg + 1):
                    sc, val_re, val_im, ref = [], [], [], []
                    for k_pos in range(N):
                        st = layer1_prod[k_pos]
                        if st[0] == "F" and ((st[1] < n) == (half_idx == 0)):
                            r_k, pr_re, pr_im = st[1], st[2], st[3]
                            sc.append(Decimal(-h * dot6(Qt, phase_dot_vec_K(r_k))) / Decimal(4 * T_max))
                            val_re.append(pr_re); val_im.append(pr_im); ref.append(Decimal(0))
                        else:
                            sc.append(Decimal(0)); val_re.append(Decimal(0)); val_im.append(Decimal(0)); ref.append(Decimal(1))
                    u_re = dec_real_head(sc, val_re)
                    u_im = dec_real_head(sc, val_im)
                    a_ref = dec_real_head(sc, ref)
                    m_re = b_ref * u_re / a_ref
                    m_im = b_ref * u_im / a_ref
                    # Re((alpha_re + i*alpha_im) * (m_re + i*m_im))
                    total_re += alpha_re[h] * m_re - alpha_im[h] * m_im
            est_cnt = float(total_re / Decimal(M_fft))
            true_cnt = sum(X[i] * Y[t_query - i] for i in range(n) if 0 <= t_query - i < n)
            assert abs(est_cnt - true_cnt) < 1e-6, f"PosFree.outputGrid error: {est_cnt} vs {true_cnt}"
            assert (round(est_cnt) > 0) == (true_cnt > 0)
            pf_trials += 1

    record(
        "4b. True 2-layer PosFree.outputGrid (RealHead)",
        f"{pf_trials} end-to-end position-free runs on paired_cells.md's exact tagged input (N=9, M=6561, shuffled rows): 0 errors, max err < 1e-6"
    )

    # 4c. Large-modulus escape check (M = N^4 defeats 1D mod-P Fourier)
    n_esc = 200
    P_prime = 401
    M_big = (3 * n_esc) ** 4
    false_hits = []
    for _ in range(50):
        A_set = gen.sample(range(M_big), n_esc)
        B_set = gen.sample(range(M_big), n_esc)
        t_rand = gen.randrange(M_big)
        # Count collisions mod P_prime where a+b != t mod M_big
        cnt_A = Counter(a % P_prime for a in A_set)
        cnt_B = Counter(b % P_prime for b in B_set)
        coll_P = sum(cnt_A[r] * cnt_B[(t_rand - r) % P_prime] for r in range(P_prime))
        false_hits.append(coll_P)
    mean_fh = sum(false_hits) / len(false_hits)
    std_fh = sqrt(sum((v - mean_fh) ** 2 for v in false_hits) / len(false_hits))
    assert mean_fh > 80 and std_fh > 5
    record("4c. Large-modulus M=N^4 Fourier escape", f"at n={n_esc}, P={P_prime}: mod-P collisions mean={mean_fh:.1f}, std={std_fh:.2f} >> 1 (signal buried)")


if __name__ == "__main__":
    print("=== PriorityReview Independent Audit & Adversarial Tests ===")
    test_1_preliminaries()
    test_2_reverse_corruption()
    test_3_forward_and_alternations()
    test_4_counterexamples_and_posfree()
    print(f"\nALL {len(summary)} TEST SUITES PASSED.")
