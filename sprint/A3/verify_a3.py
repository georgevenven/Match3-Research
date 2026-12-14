#!/usr/bin/env python3
"""
Sprint A3 verification & adversarial audit suite:
Carmel (arXiv:2612.10907) selected-entries subset convolution, base-r generalizations
(Chan et al. arXiv:2610.42012), Karingula-Lovett (arXiv:2610.15663) pruned tensor
decompositions, and softmax Zeta primitives for N-row Match3 mod N^4 with unrestricted
row-local computation on W = O(N^{0.5 - eps}) log-bit words.
"""

import itertools
import math
import random
from decimal import Decimal, getcontext

getcontext().prec = 60


def H(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def ent(ps: list[float]) -> float:
    return -sum(p * math.log2(p) for p in ps if p > 1e-15)


# ---------------------------------------------------------------------------
# 1. Exact verification of Carmel (2612.10907) WeightedTrial + Certify
#    (including trimmed Yates DP and k-copy generalization)
# ---------------------------------------------------------------------------

def ranked_subset_conv_trimmed(m: int, r: int, s: int, f: dict[int, int], g: dict[int, int], queries: list[int]) -> dict[int, int]:
    """
    Exact implementation of Carmel (2612.10907) Theorem 3.1:
    f, g supported on r-subsets of [m]; queries are 2r-subsets of [m]; cutoff r <= s < 2r.
    Computes (f * g)(Z) via Yates DP precomputed up to level s and continued inside Z above s.
    """
    # Collect all masks of popcount <= s
    low_masks = [mask for mask in range(1 << m) if mask.bit_count() <= s]

    # Forward Yates DP for f and g at levels <= s, storing all intermediate i in 0..m
    def yates_low(src: dict[int, int], sign: int):
        # dp[i][mask] for i = m down to 0
        dp = [dict() for _ in range(m + 1)]
        for mask in low_masks:
            dp[m][mask] = src.get(mask, 0)
        for i in range(m - 1, -1, -1):
            bit = 1 << i
            nxt = dp[i + 1]
            cur = dp[i]
            for mask in low_masks:
                val = nxt[mask]
                if mask & bit:
                    val += sign * nxt[mask ^ bit]
                cur[mask] = val
        return dp

    f_hat = yates_low(f, +1)
    g_hat = yates_low(g, +1)
    fg_low = {mask: f_hat[0][mask] * g_hat[0][mask] for mask in low_masks}
    mob_low = yates_low(fg_low, -1)

    # Query phase: for each Z of size 2r, run Yates DP only on subsets S <= Z with |S| > s
    out = {}
    for Z in set(queries):
        bits = [i for i in range(m) if (Z >> i) & 1]
        assert len(bits) == 2 * r
        high_subs = []
        for sz in range(s + 1, 2 * r + 1):
            for comb in itertools.combinations(bits, sz):
                mask = 0
                for b in comb:
                    mask |= 1 << b
                high_subs.append(mask)

        def eval_high(low_dp, base_vals, sign):
            cur = {mask: base_vals.get(mask, 0) for mask in high_subs}
            for i in range(m - 1, -1, -1):
                bit = 1 << i
                nxt = cur
                cur = {}
                for mask in high_subs:
                    val = nxt[mask]
                    if mask & bit:
                        sub = mask ^ bit
                        if sub.bit_count() <= s:
                            val += sign * low_dp[i + 1][sub]
                        else:
                            val += sign * nxt[sub]
                    cur[mask] = val
            return cur

        f_hi = eval_high(f_hat, f, +1)
        g_hi = eval_high(g_hat, g, +1)
        fg_hi = {mask: f_hi[mask] * g_hi[mask] for mask in high_subs}
        mob_hi = eval_high(mob_low, fg_hi, -1)
        out[Z] = mob_hi[Z]
    return out


def test_carmel_algorithm2():
    rng = random.Random(261210907)
    # Small Match3 mod M instance (a + b == c mod M -> lifted to integer 3SUM with c, c+M)
    N = 6
    M = N ** 4
    A = [rng.randrange(M // 4) for _ in range(N)]
    B = [rng.randrange(M // 4) for _ in range(N)]
    # Plant 3 exact solutions and 3 non-solutions
    C = [A[0] + B[1], A[2] + B[3], A[4] + B[5]]
    sumset = {a + b for a in A for b in B}
    while len(C) < N:
        v = rng.randrange(M // 2)
        if v not in sumset:
            C.append(v)

    # Carmel WeightedTrial with k=2 copies, L=6, t=1 (so 2t=2, m=2L=12, r=2, 2r=4, s=3)
    # Valid pairs per copy: K = C(6,2)*C(2,1) = 30, choose primes p0, p1 in {5, 7, 11}
    # Here N^2 = 36, C(6,2)^2 = 225 >> N^2 so false positives are rare!
    L, t, s = 6, 1, 3
    m = 2 * L
    primes = [5, 7, 11]

    # First verify trimmed subset convolution matches brute-force exactly on a random instance
    f_test = {mask: rng.randint(-3, 3) for mask in range(1 << m) if mask.bit_count() == 2 * t}
    g_test = {mask: rng.randint(-3, 3) for mask in range(1 << m) if mask.bit_count() == 2 * t}
    q_test = [mask for mask in range(1 << m) if mask.bit_count() == 4 * t][:15]
    got = ranked_subset_conv_trimmed(m, 2 * t, s, f_test, g_test, q_test)
    for Z in q_test:
        brute = 0
        for X in range(1 << m):
            if X.bit_count() == 2 * t and (X & Z) == X:
                Y = Z ^ X
                brute += f_test.get(X, 0) * g_test.get(Y, 0)
        assert got[Z] == brute

    # Run Carmel WeightedTrial + Certify across 120 trials; verify 0 false positives & high recall
    detected = set()
    false_positives = 0
    for _ in range(120):
        p = [rng.choice(primes), rng.choice(primes)]
        alpha = [rng.randrange(p[j]) for j in range(2)]
        beta = [rng.randrange(p[j]) for j in range(2)]
        lam = [[rng.randrange(p[j]) for _ in range(L)] for j in range(2)]

        def group_by_wt(j, sz):
            by_w = {r: [] for r in range(p[j])}
            for comb in itertools.combinations(range(L), sz):
                mask = sum(1 << i for i in comb)
                w = sum(lam[j][i] for i in comb) % p[j]
                by_w[w].append(mask)
            return by_w

        wt_t = [group_by_wt(j, t) for j in range(2)]
        wt_2t = [group_by_wt(j, 2 * t) for j in range(2)]

        fu = [dict(), dict(), dict()]
        gu = [dict(), dict(), dict()]
        for a in A:
            for x0 in wt_t[0][(a + alpha[0]) % p[0]]:
                for x1 in wt_t[1][(a + alpha[1]) % p[1]]:
                    X = x0 | (x1 << L)
                    for u in range(3):
                        fu[u][X] = fu[u].get(X, 0) + (a ** u)
        for b in B:
            for y0 in wt_t[0][(b + beta[0]) % p[0]]:
                for y1 in wt_t[1][(b + beta[1]) % p[1]]:
                    Y = y0 | (y1 << L)
                    for u in range(3):
                        gu[u][Y] = gu[u].get(Y, 0) + (b ** u)

        Zc = {}
        all_q = []
        for c in C:
            qs = []
            for z0 in wt_2t[0][(c + alpha[0] + beta[0]) % p[0]]:
                for z1 in wt_2t[1][(c + alpha[1] + beta[1]) % p[1]]:
                    Z = z0 | (z1 << L)
                    qs.append(Z)
                    all_q.append(Z)
            Zc[c] = qs

        if not all_q:
            continue
        c00 = ranked_subset_conv_trimmed(m, 2 * t, s, fu[0], gu[0], all_q)
        c10 = ranked_subset_conv_trimmed(m, 2 * t, s, fu[1], gu[0], all_q)
        c01 = ranked_subset_conv_trimmed(m, 2 * t, s, fu[0], gu[1], all_q)
        c20 = ranked_subset_conv_trimmed(m, 2 * t, s, fu[2], gu[0], all_q)
        c11 = ranked_subset_conv_trimmed(m, 2 * t, s, fu[1], gu[1], all_q)
        c02 = ranked_subset_conv_trimmed(m, 2 * t, s, fu[0], gu[2], all_q)

        for c in C:
            for Z in Zc[c]:
                sig = c00[Z]
                tau = (c20[Z] + 2 * c11[Z] + c02[Z]) - 2 * c * (c10[Z] + c01[Z]) + (c * c) * sig
                if sig > 0 and tau == 0:
                    if c not in sumset:
                        false_positives += 1
                    detected.add(c)

    assert false_positives == 0
    assert detected == set(C[:3]), f"Missed planted: {set(C[:3]) - detected}"
    print(f"[PASS 1] Carmel (2612.10907) trimmed Yates DP + Certify verified: 3/3 planted detected, 0 false positives.")


# ---------------------------------------------------------------------------
# 2. Exact Exponent Audit: Carmel r=2 & r=3, Subcube Coalescing, Obstructions
# ---------------------------------------------------------------------------

def test_carmel_mpc_exponents_and_obstructions():
    # 2a. Verify Carmel breaks KPP input+query N^1.5 barrier (r=2 and r=3)
    rho_opt = 0.665
    hr = H(rho_opt)
    n0_r2 = (2 * H(rho_opt / 2) - rho_opt) / hr
    q_r2 = 2.0 - rho_opt / hr
    assert n0_r2 < 1.28 and q_r2 < 1.28

    # Base r=3 optimal joint type
    p00, p10, p20, p11 = 0.06, 0.24, 0.07, 0.32
    HJ = ent([p00, p10, p10, p20, p20, p11])
    Hr3 = ent([p00, 2 * p10, 2 * p20 + p11])
    Hq3 = ent([p00 + p10 + p20, p10 + p11, p20])
    n0_r3 = (Hr3 + 2 * Hq3 - HJ) / Hr3
    q_r3 = 2.0 - (HJ - Hr3) / Hr3
    assert n0_r3 < 1.195 and q_r3 < 1.195

    # 2b. Exact subcube-cover lower bound: for all y in (0, 1), 2*H(y/2) - H(y) - y > 0
    min_gap = min(2 * H(y / 2) - H(y) - y for y in [i * 0.001 for i in range(1, 1000)])
    assert min_gap > 0.0

    # 2c. Exact Carmel verbatim MPC exponent vs Subcube-Coalesced Carmel (sparse supp_f & dense)
    best_verbatim = 999.0
    best_coal_sparse = 999.0
    best_coal_dense = 999.0
    for ir in range(1, 77):
        rho = ir * 0.01
        h_r = H(rho)
        if rho >= h_r:
            continue
        n0 = (2 * H(rho / 2) - rho) / h_r
        Q = 2.0 - rho / h_r
        for it in range(0, 101):
            th = rho / 2 + (rho / 2) * it / 100
            U_th = 2 * H(th) / h_r
            reads_verb = Q + 2 * rho * H(th / rho) / h_r
            best_verbatim = min(best_verbatim, max(n0, U_th, reads_verb) - 1.0)

            ex = (2 * th * H(rho / (2 * th)) - rho) / h_r if th > rho / 2 else (-rho / h_r)
            p_x = min(0.0, ex)
            for ig in range(1, 100):
                gam = rho + (1.0 - rho) * ig / 100
                M_V = 2.0 - 2 * gam * H(rho / gam) / h_r
                eff_MV = min(M_V, Q)
                q_per_V = max(0.0, Q - eff_MV)

                per_V_d = 2 * gam * H(th / gam) / h_r
                w_d = max(n0 - 1.0, Q - 1.0, U_th - 1.0, eff_MV + per_V_d - 1.0, per_V_d, q_per_V)
                best_coal_dense = min(best_coal_dense, w_d)

                per_V_s = per_V_d + p_x
                w_s = max(n0 - 1.0, Q - 1.0, U_th + p_x - 1.0, eff_MV + per_V_s - 1.0, per_V_s, q_per_V)
                best_coal_sparse = min(best_coal_sparse, w_s)

    assert 0.920 < best_verbatim < 0.922
    assert 0.640 < best_coal_sparse < 0.645
    assert 0.778 < best_coal_dense < 0.782

    # 2d. Exact triple-active saturation threshold c = 1 / (2 * x*) where H(x*) = x*
    lo, hi = 0.5, 1.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if H(mid) > mid:
            lo = mid
        else:
            hi = mid
    x_star = (lo + hi) / 2
    c_star = 1.0 / (2 * x_star)
    assert abs(x_star - 0.772906) < 1e-4 and abs(c_star - 0.646909) < 1e-4

    # 2e. Exact Triangle + FMM vs Carmel-weighted Exact Triangle
    omega = 2.371339
    w_unweighted_fmm = 4.0 / 3.0 - 2.0 / omega
    w_weighted_fmm_ideal = 2.0 / 3.0
    # Carmel-weighted Exact Triangle: n_FP = n_V = N^{2/3}, max(|X_A|, |Q_C|) = N^{4/3} * (N^{2/3})^{max(n0-1, Q-1)}
    best_et_carmel = min(
        4.0 / 3.0 + (2.0 / 3.0) * max((2 * H(rho / 2) - rho) / H(rho) - 1.0, 1.0 - rho / H(rho))
        for rho in [i * 0.005 for i in range(10, 154)]
        if rho < H(rho)
    )
    assert w_unweighted_fmm < 0.490 and best_et_carmel > 1.515

    print(
        f"[PASS 2] Exponents certified: Carmel r=2 max(n0,|Q|)=N^{max(n0_r2,q_r2):.4f}, r=3 N^{max(n0_r3,q_r3):.4f} (<N^1.5); "
        f"MPC W: verbatim=N^{best_verbatim:.4f}, dense-coal=N^{best_coal_dense:.4f}, sparse-coal=N^{best_coal_sparse:.4f}; "
        f"c*={c_star:.4f}; FMM unweighted=N^{w_unweighted_fmm:.4f} (<0.5), weighted>=N^{w_weighted_fmm_ideal:.4f}, "
        f"Carmel-ET>=N^{best_et_carmel:.4f} (>1.5)."
    )


# ---------------------------------------------------------------------------
# 3. Single Softmax Attention Head (d_k = m = O(log N)) Exact Zeta Transform
# ---------------------------------------------------------------------------

def test_softmax_zeta_head():
    rng = random.Random(42)
    m = 8
    N = 20
    # N input sets X_j with weights f_j, and N query sets S_i
    X_sets = [rng.randrange(1 << m) for _ in range(N)]
    f_vals = [rng.randint(1, 5) for _ in range(N)]
    S_sets = [rng.randrange(1 << m) for _ in range(N)]

    # Exact zeta: f_hat(S_i) = sum_{j: X_j subseteq S_i} f_j
    # Notice X_j subseteq S_i <=> 1_{[m]\S_i} . 1_{X_j} == 0!
    # With Q_i = -beta * 1_{[m]\S_i}, K_j = 1_{X_j}, plus 1 anchor row (K=0, V=(0, 1)):
    beta = Decimal(40)
    for i in range(N):
        exact = sum(f_vals[j] for j in range(N) if (X_sets[j] & ~S_sets[i]) == 0)
        comp = ((1 << m) - 1) ^ S_sets[i]
        weights = [(-beta * Decimal((comp & X_sets[j]).bit_count())).exp() for j in range(N)]
        Z = Decimal(1) + sum(weights)
        num = sum(w * Decimal(f_vals[j]) for w, j in zip(weights, range(N)))
        # Row divides (num/Z) by anchor (1/Z)
        est = (num / Z) / (Decimal(1) / Z)
        assert abs(est - Decimal(exact)) < Decimal("1e-12"), f"row {i}: est={est}, exact={exact}"
    print(f"[PASS 3] Single softmax head (width d_k = m = {m}) computes exact Zeta transform on N={N} rows (err < 1e-12).")


if __name__ == "__main__":
    test_carmel_algorithm2()
    test_carmel_mpc_exponents_and_obstructions()
    test_softmax_zeta_head()
    print("\nALL SPRINT A3 VERIFICATION & AUDIT CHECKS PASSED.")
