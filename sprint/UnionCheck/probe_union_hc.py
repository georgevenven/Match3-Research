#!/usr/bin/env python3
"""
Pure-Python aggressive counterexample search & structural probe for
Union-of-Rectangles Hypercontractivity:
  Q(E) <= C * R^{K * p} * P0(E)^c
for E = union_{r=1}^R (U_r x V_r).
"""

import math
import random
from itertools import combinations


def max_ratio_at_alpha(Q, muA, muB, alpha, n_restarts=12, n_iters=50):
    M = len(Q)
    N = len(Q[0])
    q = 1.0 / alpha
    exp_p = 1.0 / (q - 1.0)
    rng = random.Random(42)
    inits = []
    for i in range(min(M, 8)):
        v = [0.0] * M
        v[i] = 1.0
        inits.append(v)
    inits.append([1.0] * M)
    for _ in range(n_restarts):
        inits.append([math.exp(rng.gauss(0.0, 2.0)) for _ in range(M)])
    best = 1.0
    for f0 in inits:
        f = list(f0)
        g = [1.0] * N
        for _ in range(n_iters):
            # h_y = (sum_x Q[x][y] f[x]) / muB[y]
            h = [0.0] * N
            mx = 0.0
            for y in range(N):
                if muB[y] > 0:
                    s = 0.0
                    for x in range(M):
                        s += Q[x][y] * f[x]
                    val = s / muB[y]
                    h[y] = val
                    if val > mx:
                        mx = val
            if mx <= 0:
                break
            g = [(v / mx) ** exp_p if v > 0 else 0.0 for v in h]
            h2 = [0.0] * M
            mx2 = 0.0
            for x in range(M):
                if muA[x] > 0:
                    s = 0.0
                    row = Q[x]
                    for y in range(N):
                        s += row[y] * g[y]
                    val = s / muA[x]
                    h2[x] = val
                    if val > mx2:
                        mx2 = val
            if mx2 <= 0:
                break
            f = [(v / mx2) ** exp_p if v > 0 else 0.0 for v in h2]
        nf = sum(muA[x] * (f[x] ** q) for x in range(M)) ** alpha
        ng = sum(muB[y] * (g[y] ** q) for y in range(N)) ** alpha
        if nf > 0 and ng > 0:
            num = 0.0
            for x in range(M):
                fx = f[x]
                if fx > 0:
                    row = Q[x]
                    num += fx * sum(row[y] * g[y] for y in range(N))
            val = num / (nf * ng)
            if val > best:
                best = val
    return best


def estimate_alpha(Q):
    M = len(Q)
    N = len(Q[0])
    muA = [sum(Q[x]) for x in range(M)]
    muB = [sum(Q[x][y] for x in range(M)) for y in range(N)]
    lo, hi = 0.5, 0.9999
    for _ in range(20):
        mid = 0.5 * (lo + hi)
        if max_ratio_at_alpha(Q, muA, muB, mid, n_restarts=8, n_iters=35) <= 1.0 + 1e-6:
            lo = mid
        else:
            hi = mid
    return lo


def test_disjoint_bernoulli_aggressive():
    print("=== PART 1: Aggressive SA/Hill-Climb on Disjoint Bernoulli-p (m=2..6) ===")
    rng = random.Random(2026)
    for m in [2, 3, 4, 5, 6]:
        N = 1 << m
        pop = [bin(x).count("1") for x in range(N)]
        for p in [0.01, 0.05, 0.15, 0.30, 0.45]:
            alpha = 1.0 - p
            mu = [(p ** pop[x]) * ((1.0 - p) ** (m - pop[x])) for x in range(N)]
            Q = [[0.0] * N for _ in range(N)]
            for x in range(N):
                for y in range(N):
                    if (x & y) == 0:
                        tot = pop[x] + pop[y]
                        Q[x][y] = (p ** tot) * ((1.0 - 2 * p) ** (m - tot))
            for R in [2, 3, 4, 6]:
                best = 0.0
                best_info = (0.0, 0.0)
                n_restarts = 12 if m <= 5 else 6
                n_steps = 400 if m <= 5 else 250
                for restart in range(n_restarts):
                    if restart < n_restarts // 2:
                        Us = [rng.randint(1, (1 << N) - 1) for _ in range(R)]
                        Vs = [rng.randint(1, (1 << N) - 1) for _ in range(R)]
                    else:
                        # Partition rectangles {x subset S} x {y subset ~S}
                        Us = []
                        Vs = []
                        for _ in range(R):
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
                            ymask = 0
                            bit = 1 << x
                            for r in range(R):
                                if Us[r] & bit:
                                    ymask |= Vs[r]
                            if ymask:
                                qx = Q[x]
                                mx = mu[x]
                                # iterate set bits
                                mm = ymask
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
                    for step in range(n_steps):
                        r = rng.randrange(R)
                        side = rng.randrange(2)
                        bit = 1 << rng.randrange(N)
                        if side == 0:
                            Us[r] ^= bit
                        else:
                            Vs[r] ^= bit
                        val, qe, pe = eval_uv()
                        temp = 0.005 * (1.0 - step / n_steps)
                        if val >= cur or (temp > 1e-9 and rng.random() < math.exp((val - cur) / temp)):
                            cur, cqe, cpe = val, qe, pe
                        else:
                            if side == 0:
                                Us[r] ^= bit
                            else:
                                Vs[r] ^= bit
                    if cur > best:
                        best = cur
                        best_info = (cqe, cpe)
                if best > 0.96 or (m in [4, 5] and p in [0.05, 0.30] and R in [2, 4]):
                    print(f"  m={m}, p={p:4.2f}, R={R}: max Q/(R^p P0^(1-p)) = {best:.6f} "
                          f"(Q={best_info[0]:.5f}, P0={best_info[1]:.5f})")


def test_exact_m2_m3_overlapping_couplings():
    print("\n=== PART 2: Search over GENERAL couplings Q & overlapping E ===")
    # Test: What if Q is uniform on a graph E with small bc(E) and high overlap?
    # Specifically test E = {(x, y) in F_2^d x F_2^d : <x, y> = 1} (inner product 1 -> density ~ 1/2)
    # Wait: what about E = complement of identity on M elements, or complement of k disjoint cliques,
    # or complement of disjointness, or Kneser graph?
    # Wait: test E = {(A, B) in binom([m], k)^2 : |A cap B| >= t} (R <= binom(m, t))!
    for m, k, t in [(6, 2, 1), (8, 2, 1), (7, 3, 2), (8, 3, 2), (9, 3, 2), (8, 4, 2)]:
        subs = list(combinations(range(m), k))
        M = len(subs)
        if M > 70:
            continue
        masks = [sum(1 << i for i in s) for s in subs]
        E = [[1.0 if bin(masks[i] & masks[j]).count("1") >= t else 0.0 for j in range(M)] for i in range(M)]
        sE = sum(sum(row) for row in E)
        Q = [[E[i][j] / sE for j in range(M)] for i in range(M)]
        P0E = sE / (M * M)
        alpha = estimate_alpha(Q)
        p = 1.0 - alpha
        R = math.comb(m, t)
        ratio = 1.0 / ((R ** p) * (P0E ** alpha))
        print(f"  INT(m={m},k={k},t={t}): M={M:2d}, R<={R:2d}, P0={P0E:.4f}, alpha={alpha:.4f}, "
              f"Q/(R^p P0^a)={ratio:.5f}")

    # Test: What about Q supported on E with LARGE overlap, where Q is NOT uniform on E?
    # Take E = union of R rectangles on M x M, search for a coupling Q maximizing Q(E)/(R^{1-a} P0(E)^a)!
    # Wait: take the 4-point gadget from JointCells, and generalized k-cycle / staircase / Crown!
    print("\n--- Testing Crown / Staircase / Non-Negative-Rank-Gap Graphs ---")
    # Famous Boolean rank vs Nonnegative rank gap:
    # Derangement / NEQ_M has bc(NEQ_M) = O(log M), rank_+(NEQ_M) = O(log M)? No, rank_+(NEQ_M) >= log_2(M).
    # Wait: what graph has TINY Boolean rank R and HUGE nonnegative rank?!
    # ANSWER: The "Generalized Triangle" / "Unique Disjointness Complement" / "Hadamard-squared" /
    # "Disjointness complement": M_{x,y} = 1 iff x cap y != empty!
    # Wait: for x, y in {0,1}^d, M_{x,y} = 1[x cap y != 0] has Boolean rank d, and nonnegative rank >= ...
    # Actually: let's test the complement of Kneser / Johnson / Disjointness on {0,1}^d with Bern(q)!
    for d in [3, 4, 5]:
        M = 1 << d
        for q_prob in [0.1, 0.2, 0.3]:
            pop = [bin(x).count("1") for x in range(M)]
            mu = [(q_prob ** pop[x]) * ((1.0 - q_prob) ** (d - pop[x])) for x in range(M)]
            # E = {x & y != 0}: union of d rectangles!
            # Wait: x = 0 has NO neighbors in E! So Q can't have Q(E)=1 with marginal mu.
            # Instead, Q puts all possible mass on E, and puts remaining mass on x=0 or y=0.
            # Max Q(E) <= 1 - 2*mu[0] + mu[0]^2? No, Q(E) <= 1 - mu[0].
            pass


if __name__ == "__main__":
    test_disjoint_bernoulli_aggressive()
    test_exact_m2_m3_overlapping_couplings()
