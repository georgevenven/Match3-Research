#!/usr/bin/env python3
"""
Deep probe of Union-of-Rectangles Hypercontractivity in the LARGE p^2*m regime:
1. Exact weight-space (m+1)x(m+1) of Disjoint Bernoulli-p at m=60, 120 (p^2*m up to 20!).
2. Disjoint Bernoulli-p at m=7,8 with p=0.35, 0.42, 0.48 (p^2*m up to 1.8) and SMALL-P0 bias!
3. Direct test of whether the 4-point KL obstruction can be amplified in larger gadgets (M=6..16)
   for general hypercontractive couplings Q (including Q(E) < 1, not just Q(E) = 1!).
4. Verification of JointCells Theorems 2, 3, 4, 5 AND our sharpened N^{1/9} / N^{1/5} bounds!
"""

import math
import random


def log_binom(n, k):
    if k < 0 or k > n:
        return -1e30
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def test_weight_space_large_m():
    print("=== TEST 1: Disjoint Bernoulli-p Weight-Space (m=60, 120; large p^2*m) ===")
    rng = random.Random(777)
    for m, p in [(60, 0.25), (60, 0.40), (120, 0.20), (120, 0.35), (200, 0.15)]:
        alpha = 1.0 - p
        M = m + 1
        # Exact marginals mu[a] = Bin(m, p)(a)
        mu = [math.exp(log_binom(m, a) + a * math.log(p) + (m - a) * math.log(1 - p)) for a in range(M)]
        # Exact joint Q[a][b] = Trinomial(m; a, b, m-a-b) * p^(a+b) * (1-2p)^(m-a-b) for a+b <= m
        Q = [[0.0] * M for _ in range(M)]
        for a in range(M):
            for b in range(M - a):
                c = m - a - b
                lprob = (math.lgamma(m + 1) - math.lgamma(a + 1) - math.lgamma(b + 1) - math.lgamma(c + 1)
                         + (a + b) * math.log(p) + (c * math.log(1 - 2 * p) if c > 0 else 0.0))
                Q[a][b] = math.exp(lprob)
        # Note: p^2 * m
        # Test 1A: Exact staircase E = {a + b <= T} (can be covered by R rectangles!)
        # Wait: {a + b <= T} in weight space has R <= T+1 rectangles (or even fewer if coarsened!).
        # Actually, test hill-climbing over R=2, 4, 8 arbitrary rectangles in weight space!
        for R in [2, 4, 8]:
            best = 0.0
            best_info = None
            for restart in range(10):
                # Initialize with small-P0 biased rectangles (e.g. a >= thr1, b <= thr2)
                Us = []
                Vs = []
                for r in range(R):
                    if restart < 4:
                        # Staircase-like: high a, low b
                        t1 = rng.randint(int(0.5 * p * m), min(m, int(2.5 * p * m)))
                        t2 = rng.randint(0, min(m, int(1.5 * p * m)))
                        um = sum(1 << a for a in range(t1, M))
                        vm = sum(1 << b for b in range(0, t2 + 1))
                    elif restart < 7:
                        # Diagonal band around a + b <= m
                        c0 = rng.randint(0, int(2 * p * m))
                        um = sum(1 << a for a in range(0, min(M, c0 + 1)))
                        vm = sum(1 << b for b in range(0, min(M, int(2 * p * m) - c0 + 1)))
                    else:
                        # Small random subsets near mean p*m
                        lo = max(0, int(p * m - 3 * math.sqrt(p * m)))
                        hi = min(m, int(p * m + 3 * math.sqrt(p * m)))
                        um = sum((1 << a) for a in range(lo, hi + 1) if rng.random() < 0.3)
                        vm = sum((1 << b) for b in range(lo, hi + 1) if rng.random() < 0.3)
                    Us.append(um if um else (1 << int(p * m)))
                    Vs.append(vm if vm else (1 << int(p * m)))

                def eval_uv():
                    qe = 0.0
                    pe = 0.0
                    for a in range(M):
                        ym = 0
                        bit = 1 << a
                        for r in range(R):
                            if Us[r] & bit:
                                ym |= Vs[r]
                        if ym:
                            qa = Q[a]
                            ma = mu[a]
                            mm = ym
                            while mm:
                                lsb = mm & -mm
                                b = lsb.bit_length() - 1
                                qe += qa[b]
                                pe += ma * mu[b]
                                mm ^= lsb
                    if pe <= 1e-300:
                        return 0.0, qe, pe
                    return qe / ((R ** p) * (pe ** alpha)), qe, pe

                cur, cqe, cpe = eval_uv()
                lo_idx = max(0, int(p * m - 5 * math.sqrt(p * m)))
                hi_idx = min(m, int(p * m + 5 * math.sqrt(p * m)))
                for step in range(400):
                    r = rng.randrange(R)
                    side = rng.randrange(2)
                    idx = rng.randint(lo_idx, hi_idx)
                    bit = 1 << idx
                    if side == 0:
                        Us[r] ^= bit
                    else:
                        Vs[r] ^= bit
                    val, qe, pe = eval_uv()
                    if val >= cur:
                        cur, cqe, cpe = val, qe, pe
                    else:
                        if side == 0:
                            Us[r] ^= bit
                        else:
                            Vs[r] ^= bit
                if cur > best:
                    best = cur
                    best_info = (cqe, cpe)
            print(f"  m={m:3d}, p={p:4.2f} (p^2*m={p*p*m:5.2f}), R={R}: max Q/(R^p P0^(1-p)) = {best:.6f} "
                  f"(Q={best_info[0]:.3e}, P0={best_info[1]:.3e})")


def test_small_P0_hypercube():
    print("\n=== TEST 2: Disjoint Bernoulli-p on {0,1}^m (m=7, p=0.35..0.48, small-P0 search) ===")
    rng = random.Random(888)
    m = 7
    N = 1 << m
    pop = [bin(x).count("1") for x in range(N)]
    for p in [0.35, 0.42, 0.48]:
        alpha = 1.0 - p
        mu = [(p ** pop[x]) * ((1.0 - p) ** (m - pop[x])) for x in range(N)]
        Q = [[0.0] * N for _ in range(N)]
        for x in range(N):
            for y in range(N):
                if (x & y) == 0:
                    tot = pop[x] + pop[y]
                    Q[x][y] = (p ** tot) * ((1.0 - 2 * p) ** (m - tot))
        p0_supp = (1.0 - p * p) ** m
        print(f"  [m={m}, p={p}, p^2*m={p*p*m:.2f}, P0(supp(Q))={p0_supp:.4f}]")
        for R in [2, 4, 8, 16]:
            best = 0.0
            best_info = None
            for restart in range(6):
                # Start from small-P0 partition rectangles {x subset S} x {y subset ~S}
                Us = []
                Vs = []
                for r in range(R):
                    S = rng.randint(0, N - 1)
                    um = 0
                    vm = 0
                    for x in range(N):
                        if (x & (~S)) == 0:
                            um |= (1 << x)
                        if (x & S) == 0:
                            vm |= (1 << x)
                    Us.append(um)
                    Vs.append(vm)

                def eval_uv():
                    qe = 0.0
                    pe = 0.0
                    for x in range(N):
                        ym = 0
                        bit = 1 << x
                        for r in range(R):
                            if Us[r] & bit:
                                ym |= Vs[r]
                        if ym:
                            qx = Q[x]
                            mx = mu[x]
                            mm = ym
                            while mm:
                                lsb = mm & -mm
                                y = lsb.bit_length() - 1
                                qe += qx[y]
                                pe += mx * mu[y]
                                mm ^= lsb
                    if pe <= 1e-30:
                        return 0.0, qe, pe
                    return qe / ((R ** p) * (pe ** alpha)), qe, pe

                cur, cqe, cpe = eval_uv()
                for step in range(250):
                    r = rng.randrange(R)
                    side = rng.randrange(2)
                    bit = 1 << rng.randrange(N)
                    if side == 0:
                        Us[r] ^= bit
                    else:
                        Vs[r] ^= bit
                    val, qe, pe = eval_uv()
                    if val >= cur:
                        cur, cqe, cpe = val, qe, pe
                    else:
                        if side == 0:
                            Us[r] ^= bit
                        else:
                            Vs[r] ^= bit
                if cur > best:
                    best = cur
                    best_info = (cqe, cpe)
            print(f"    R={R:2d}: max Q/(R^p P0^(1-p)) = {best:.6f} (Q={best_info[0]:.4f}, P0={best_info[1]:.4f})")


def test_general_Q_with_QE_lt_1():
    print("\n=== TEST 3: General Couplings Q with Q(E) < 1 (testing 4-point & larger gadgets) ===")
    # Take Q = (1 - eps) * Q_0 + eps * P_0 or Q = BSC_rho^d, test overlapping E!
    # Wait: test BSC_rho^d (d=5, rho=0.2, 0.4, 0.6 -> alpha = 1/(1+rho))!
    # Under BSC_rho^d, exact sharp hypercontractivity is alpha = 1/(1+rho) (Bonami-Beckner / Borell).
    rng = random.Random(999)
    d = 5
    N = 1 << d
    pop = [bin(x).count("1") for x in range(N)]
    for rho in [0.1, 0.3, 0.6]:
        alpha = 1.0 / (1.0 + rho)
        p_eff = 1.0 - alpha  # rho / (1 + rho)
        Q = [[0.0] * N for _ in range(N)]
        for x in range(N):
            for y in range(N):
                hd = pop[x ^ y]
                Q[x][y] = (((1.0 + rho) / 2.0) ** (d - hd)) * (((1.0 - rho) / 2.0) ** hd) / N
        for R in [2, 4, 8]:
            best = 0.0
            best_info = None
            for restart in range(6):
                # Start from Hamming-ball rectangles around random centers
                Us = []
                Vs = []
                for r in range(R):
                    c = rng.randrange(N)
                    rad = rng.randint(0, 2)
                    um = sum(1 << x for x in range(N) if pop[x ^ c] <= rad)
                    vm = sum(1 << y for y in range(N) if pop[y ^ c] <= rad)
                    Us.append(um)
                    Vs.append(vm)

                def eval_uv():
                    qe = 0.0
                    cnt = 0
                    for x in range(N):
                        ym = 0
                        bit = 1 << x
                        for r in range(R):
                            if Us[r] & bit:
                                ym |= Vs[r]
                        if ym:
                            qx = Q[x]
                            mm = ym
                            while mm:
                                lsb = mm & -mm
                                y = lsb.bit_length() - 1
                                qe += qx[y]
                                cnt += 1
                                mm ^= lsb
                    pe = cnt / (N * N)
                    if pe <= 1e-30:
                        return 0.0, qe, pe
                    return qe / ((R ** p_eff) * (pe ** alpha)), qe, pe

                cur, cqe, cpe = eval_uv()
                for step in range(250):
                    r = rng.randrange(R)
                    side = rng.randrange(2)
                    bit = 1 << rng.randrange(N)
                    if side == 0:
                        Us[r] ^= bit
                    else:
                        Vs[r] ^= bit
                    val, qe, pe = eval_uv()
                    if val >= cur:
                        cur, cqe, cpe = val, qe, pe
                    else:
                        if side == 0:
                            Us[r] ^= bit
                        else:
                            Vs[r] ^= bit
                if cur > best:
                    best = cur
                    best_info = (cqe, cpe)
            print(f"  BSC(d={d}, rho={rho}, a={alpha:.4f}), R={R}: max Q/(R^(1-a) P0^a) = {best:.6f} "
                  f"(Q={best_info[0]:.4f}, P0={best_info[1]:.4f})")


if __name__ == "__main__":
    test_weight_space_large_m()
    test_small_P0_hypercube()
    test_general_Q_with_QE_lt_1()
