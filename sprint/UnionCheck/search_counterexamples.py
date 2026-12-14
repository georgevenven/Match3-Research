#!/usr/bin/env python3
"""
Targeted counterexample search for Union-of-Rectangles Hypercontractivity in BOTH:
  World A: General hypercontractive couplings Q (optimize Q and E jointly on M x M).
  World B: Disjoint Bernoulli-p (exact small-m + asymptotic structured families +
           private-bit (M_X, X, M_Y, Y) model).
"""

import math
import random


def exact_alpha_upper_and_lower(Q, muA, muB, n_restarts=15, n_iters=60):
    """
    Estimate the largest alpha in [0.5, 1) such that E_Q[fg] <= ||f||_{1/alpha} ||g||_{1/alpha}
    for all f, g >= 0. Returns alpha_est (upper bound on true alpha).
    """
    M = len(Q)
    N = len(Q[0])
    rng = random.Random(7)
    inits = []
    for i in range(M):
        v = [0.0] * M
        v[i] = 1.0
        inits.append(v)
    for _ in range(n_restarts):
        inits.append([math.exp(rng.gauss(0.0, 2.5)) for _ in range(M)])
    # Also indicator of half the space
    for _ in range(6):
        inits.append([1.0 if rng.random() < 0.5 else 0.0 for _ in range(M)])

    def violates(alpha):
        q = 1.0 / alpha
        exp_p = 1.0 / (q - 1.0)
        for f0 in inits:
            f = list(f0)
            g = [1.0] * N
            for _ in range(n_iters):
                h = [0.0] * N
                mx = 0.0
                for y in range(N):
                    if muB[y] > 1e-15:
                        s = sum(Q[x][y] * f[x] for x in range(M)) / muB[y]
                        h[y] = s
                        if s > mx:
                            mx = s
                if mx <= 0:
                    break
                g = [(v / mx) ** exp_p if v > 0 else 0.0 for v in h]
                h2 = [0.0] * M
                mx2 = 0.0
                for x in range(M):
                    if muA[x] > 1e-15:
                        s = sum(Q[x][y] * g[y] for y in range(N)) / muA[x]
                        h2[x] = s
                        if s > mx2:
                            mx2 = s
                if mx2 <= 0:
                    break
                f = [(v / mx2) ** exp_p if v > 0 else 0.0 for v in h2]
            nf = sum(muA[x] * (f[x] ** q) for x in range(M)) ** alpha
            ng = sum(muB[y] * (g[y] ** q) for y in range(N)) ** alpha
            if nf > 0 and ng > 0:
                num = sum(f[x] * Q[x][y] * g[y] for x in range(M) for y in range(N))
                if num > (1.0 + 1e-7) * nf * ng:
                    return True
        return False

    lo, hi = 0.5, 0.9999
    if violates(lo):
        return 0.5
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        if violates(mid):
            hi = mid
        else:
            lo = mid
    return lo


def test_world_A_general_couplings():
    print("=== WORLD A: Searching General Hypercontractive Couplings Q on M x M ===")
    rng = random.Random(31415)

    # Test 1: 3x3 staircase E = [[1,1,0],[1,1,1],[0,1,1]] (R=2), optimize Q supported on E!
    # Parameterize symmetric Q on 3x3 supported on E:
    # [[d1, e1, 0], [e1, d2, e1], [0, e1, d1]]
    print("\n--- Test A1: 3x3 Staircase (R=2), optimizing Q supported on E ---")
    best_ratio = 0.0
    best_params = None
    for d1_i in range(0, 21):
        for e1_i in range(1, 21):
            for d2_i in range(0, 21):
                d1 = d1_i / 20.0
                e1 = e1_i / 20.0
                d2 = d2_i / 20.0
                tot = 2 * d1 + 4 * e1 + d2
                if tot <= 0:
                    continue
                Q = [[d1 / tot, e1 / tot, 0.0],
                     [e1 / tot, d2 / tot, e1 / tot],
                     [0.0, e1 / tot, d1 / tot]]
                mu = [sum(row) for row in Q]
                if min(mu) < 1e-6:
                    continue
                P0E = 1.0 - 2.0 * mu[0] * mu[2]
                # Quick spectral bound first: rho = max |eig| of D^{-1/2} Q D^{-1/2} (excluding 1)
                # For symmetric 3x3 with symmetry 0<->2, antisymmetric vec (1,0,-1) has eig d1 / (d1 + e1)
                eig_anti = d1 / (d1 + e1)
                # Symmetric subspace 2x2: trace = d1/(d1+e1) + d2/(2e1+d2) = 1 + eig_sym
                eig_sym = d1 / (d1 + e1) + d2 / (2 * e1 + d2) - 1.0
                rho = max(abs(eig_anti), abs(eig_sym))
                alpha_spec = 1.0 / (1.0 + rho)
                # Upper bound on ratio using alpha_spec (if this is <= 1, true ratio with alpha <= alpha_spec can still be checked)
                # Actually, ratio = 1 / (2^(1-a) * P0E^a) = (P0E / 2)^(-a) / 2? No: 1 / (2 * (P0E/2)^a)
                # Since P0E/2 < 1, smaller alpha -> SMALLER ratio! Wait:
                # 2^(1-a) P0E^a = 2 * (P0E/2)^a. Since P0E/2 < 1, LARGER alpha -> SMALLER denominator -> LARGER ratio!
                ratio_spec = 1.0 / ((2.0 ** (1.0 - alpha_spec)) * (P0E ** alpha_spec))
                if ratio_spec > best_ratio:
                    alpha = exact_alpha_upper_and_lower(Q, mu, mu, n_restarts=10, n_iters=40)
                    ratio = 1.0 / ((2.0 ** (1.0 - alpha)) * (P0E ** alpha))
                    if ratio > best_ratio:
                        best_ratio = ratio
                        best_params = (d1, e1, d2, alpha, alpha_spec, P0E, ratio_spec)
    print(f"  3x3 Staircase (R=2) best Q/(2^(1-a) P0^a) = {best_ratio:.6f}, params={best_params}")

    # Test 2: Cyclic / Banded / Crown / Hypercube / Projective / Random sparse unions E on M x M
    # Wait: For ANY graph E with R rectangles, Q supported on E:
    # Try M=4, 5, 6, 8 with R=2, 3, 4 rectangles, random + structured Q!
    print("\n--- Test A2: Random & Structured M x M Unions E with Q supported on E (M=4..8, R=2..4) ---")
    for M, R in [(4, 2), (5, 2), (5, 3), (6, 3), (8, 3), (8, 4)]:
        best_r = 0.0
        best_r_spec = 0.0
        best_detail = None
        for trial in range(40):
            # Generate E as union of R rectangles
            Us = [[1 if rng.random() < 0.5 else 0 for _ in range(M)] for _ in range(R)]
            Vs = [[1 if rng.random() < 0.5 else 0 for _ in range(M)] for _ in range(R)]
            E = [[0] * M for _ in range(M)]
            for r in range(R):
                for x in range(M):
                    if Us[r][x]:
                        for y in range(M):
                            if Vs[r][y]:
                                E[x][y] = 1
            # Check no empty row/col
            if any(sum(E[x]) == 0 for x in range(M)) or any(sum(E[x][y] for x in range(M)) == 0 for y in range(M)):
                continue
            # Try uniform Q on E, and also Sinkhorn-scaled Q on E (uniform marginals!)
            for mode in ["unif", "sinkhorn"]:
                Q = [[float(E[x][y]) for y in range(M)] for x in range(M)]
                if mode == "sinkhorn":
                    for _ in range(30):
                        for x in range(M):
                            s = sum(Q[x])
                            if s > 0:
                                Q[x] = [v / (M * s) for v in Q[x]]
                        for y in range(M):
                            s = sum(Q[x][y] for x in range(M))
                            if s > 0:
                                for x in range(M):
                                    Q[x][y] /= (M * s)
                else:
                    s = sum(sum(row) for row in Q)
                    Q = [[v / s for v in row] for row in Q]
                muA = [sum(Q[x]) for x in range(M)]
                muB = [sum(Q[x][y] for x in range(M)) for y in range(M)]
                P0E = sum(muA[x] * muB[y] for x in range(M) for y in range(M) if E[x][y])
                if P0E >= 0.999:
                    continue
                alpha = exact_alpha_upper_and_lower(Q, muA, muB, n_restarts=8, n_iters=35)
                ratio = 1.0 / ((R ** (1.0 - alpha)) * (P0E ** alpha))
                if ratio > best_r:
                    best_r = ratio
                    best_detail = (mode, alpha, P0E, sum(sum(r) for r in E))
        print(f"  M={M}, R={R}: best Q/(R^(1-a) P0^a) = {best_r:.6f}, detail={best_detail}")

    # Test 3: Wait — WHAT ABOUT THE "DISJOINT-ON-Q, OVERLAPPING-ON-P0" MATRIX?
    # Take M = 2k, or take the Kronecker / Fooling-Set / Hadamard / Derangement / Anti-diagonal + Upper-triangular!
    # Look at UPPER-TRIANGULAR MATRIX T_M (x <= y on [M] x [M])!
    # Wait: what is bc(T_M) (biclique cover number of the upper triangular matrix x <= y)?!
    # OH!! MY!! GOD!! STOP AND CHECK THIS!!
    # For x, y in [M], E = {(x, y) : x <= y} has P0(E) = 1/2, AND bc(T_M) = O(log M)!!
    # Wait: that's density 1/2, not small. What about x <= y AND y <= x + w (a BAND matrix)?!
    # A band matrix of width w has density w/M, and bc ~ M/w.
    # What about T_M^{\otimes k} (coordinatewise dominance x_1 <= y_1, ..., x_k <= y_k)?!
    # Let's test T_M (x <= y) for M = 4, 8, 16!
    print("\n--- Test A3: Upper-Triangular Matrix T_M (x <= y, bc = O(log M)?) ---")
    # Wait: bc(T_M) = M? NO! Let's check!
    # (1,1), (2,2), ..., (M,M) is a fooling set? NO! (1,1) and (2,2) have (1,2)=1 (not 0)!
    # A rectangle inside T_M is {x <= a} x {y >= a}! Wait: for any a, {x <= a} x {y >= a} is inside T_M!
    # To cover (a, a) for all a in [M], ANY rectangle covering (a, a) must have max U <= min V,
    # so it can contain AT MOST ONE diagonal entry (a, a)!!
    # HAHA! So bc(T_M) = M (each (a, a) needs its own rectangle)!
    # What about STRICT upper-triangular x < y?!
    # x < y: split [M] in half, {1..M/2} x {M/2+1..M} covers cross pairs, recurse on halves -> bc = 2*log2(M)??
    # WAIT A SECOND!! CHECK STRICT UPPER TRIANGULAR E = {(x, y) : x < y}!!
    # NO! In E = {x < y}, divide & conquer gives R(M) = 1 + 2*R(M/2) -> R(M) = M - 1 (STILL M-1, because each level adds 2^l rectangles, Wait: NO!! You can MERGE the left halves of level l with right halves? NO, {1}x{2} and {3}x{4} CANNOT be merged because {1}x{4} is in E, wait {3}x{2} is NOT in E!).
    # Wait: YES! {3}x{2} is NOT in E, so you CANNOT merge them! So bc({x < y}) = M - 1!
    print("  (Note: bc(x<=y) = M and bc(x<y) = M-1 due to fooling set (i, i+1).)")

    # Test 4: WHAT GRAPH ACTUALLY HAS bc(E) << M AND SMALL DENSITY?!
    # ANSWER: THE COMPLEMENT OF A SMALL-CHROMA / BIPARTITE / PRODUCT / KNESER GRAPH?
    # Look at E = {(x, y) in [2^d]^2 : x != y} -> bc(E) = 2d, density 1 - 2^{-d} (large).
    # Take k-fold AND of NEQ: E = {(x, y) in ([M]^k)^2 : x_1 != y_1 AND ... AND x_k != y_k}!
    # Density = (1 - 1/M)^k, bc(E) <= (bc(NEQ_M))^k = (O(log M))^k.
    # For M = 2: NEQ_2 is a 2-matching (bc=2, density=1/2).
    # Check NEQ_M for M = 4, 8, 16, 32, 64, 1000 analytically!
    print("\n--- Test A4: Analytic Check of NEQ_M (Q = Unif(NEQ_M), P0 = 1-1/M, R = Sperner(M)) ---")
    for M in [3, 4, 6, 10, 20, 70, 252, 924, 12870]:
        # Sperner: M = C(R, R//2)
        R = 1
        while math.comb(R, R // 2) < M:
            R += 1
        # Maximal correlation of Unif(NEQ_M) is 1/(M-1), so alpha <= (M-1)/M = 1 - 1/M
        # Check exact alpha on Q = Unif(NEQ_M) for small M, and alpha_spec = 1 - 1/M for all M!
        alpha_spec = 1.0 - 1.0 / M
        P0E = 1.0 - 1.0 / M
        ratio_spec = 1.0 / ((R ** (1.0 / M)) * (P0E ** alpha_spec))
        print(f"  NEQ_{M:5d}: R={R:2d}, P0={P0E:.6f}, alpha_spec={alpha_spec:.6f}, "
              f"1/(R^(1-a) P0^a) [using alpha_spec] = {ratio_spec:.6f}")


def test_world_B_structured_disjoint_bernoulli():
    print("\n=== WORLD B: Structured & Asymptotic Families on Disjoint Bernoulli-p ===")
    # Check several asymptotic families on Disjoint Bernoulli-p:
    # Family 1: E = union of R rectangles inside supp(Q): R_S = {x subset S} x {y subset ~S}
    # For random S (prob q), on slice |x|=k1, |y|=k2:
    # We compute exact ln(Q(E) / P0(E)^(1-p)) / (p * ln R) in the large-m limit!
    print("\n--- Family B1: Slice-restricted Disjointness Cover (exact large-m exponent) ---")
    # Let p -> 0, k1 = a1*p*m, k2 = a2*p*m, m -> infty.
    # Wait: let's compute EXACT exponents (not just small-p Taylor) for p in [0.01, 0.1, 0.25, 0.4]!
    for p in [0.01, 0.05, 0.15, 0.30, 0.45]:
        best_val = -1e9
        best_cfg = None
        for i1 in range(1, 50):
            a1 = i1 * 0.1 * p  # x-density = a1 in (0, 1)
            if a1 >= 0.99:
                continue
            for i2 in range(1, 50):
                a2 = i2 * 0.1 * p  # y-density = a2
                if a1 + a2 >= 0.99:
                    continue
                # Under Q, probability of (|x|=a1*m, |y|=a2*m) = trinomial(m; a1*m, a2*m, (1-a1-a2)*m) * p^(a1*m+a2*m) * (1-2p)^((1-a1-a2)*m)
                # Rate (per coordinate, ln Q / m):
                def xlogx(u):
                    return 0.0 if u <= 0 else u * math.log(u)
                rQ = -(xlogx(a1) + xlogx(a2) + xlogx(1 - a1 - a2)) + (a1 + a2) * math.log(p) + (1 - a1 - a2) * math.log(1 - 2 * p)
                # Under P0, probability of (|x|=a1*m, |y|=a2*m, x cap y = empty):
                # Number of disjoint pairs of sizes (a1*m, a2*m) is m! / ((a1*m)!(a2*m)!((1-a1-a2)*m)!)
                # Each has P0 prob p^(a1*m+a2*m) (1-p)^(2m - (a1+a2)*m)
                rP0 = -(xlogx(a1) + xlogx(a2) + xlogx(1 - a1 - a2)) + (a1 + a2) * math.log(p) + (2 - a1 - a2) * math.log(1 - p)
                # Minimum ln(R)/m to cover disjoint pairs of sizes (a1*m, a2*m) with {x subset S} x {y subset ~S}:
                # Random S of density q=a1/(a1+a2) covers each pair w.p. q^(a1*m) (1-q)^(a2*m),
                # so ln(R)/m = -a1 ln(a1/(a1+a2)) - a2 ln(a2/(a1+a2)) = (a1+a2) H(a1/(a1+a2))
                q = a1 / (a1 + a2)
                rR = -(a1 * math.log(q) + a2 * math.log(1 - q))
                # Check exponent of Q / (R^p * P0^(1-p)):
                # diff = rQ - p * rR - (1 - p) * rP0
                diff = rQ - p * rR - (1 - p) * rP0
                if diff > best_val:
                    best_val = diff
                    best_cfg = (a1 / p, a2 / p, rQ, rP0, rR)
        print(f"  p={p:4.2f}: max (ln Q - p ln R - (1-p) ln P0)/m = {best_val:.6e}, cfg(a1/p,a2/p)={best_cfg[:2]}")

    # Family B2: WHAT IF WE USE A *SMALLER* COVERING NUMBER FOR {x subset S} x {y subset ~S}?!
    # Wait: earlier we saw that ANY single rectangle inside supp(Q) has Q(U x V) <= (1-p)^m,
    # Wait: on the slice (|x|=a1*m, |y|=a2*m), what is the MAXIMUM Q-fraction of a single rectangle U x V subset supp(Q)?!
    # Any rectangle U x V subset supp(Q) is contained in {x subset S} x {y subset ~S} for some S of size s*m!
    # The fraction of disjoint (a1*m, a2*m)-pairs covered by a fixed S of size s*m is:
    # [C(s*m, a1*m) * C((1-s)*m, a2*m)] / [m! / ((a1*m)!(a2*m)!((1-a1-a2)*m)!)]!
    # OH!! MY!! GOD!! CHECK THAT!! THAT IS BIGGER THAN q^(a1*m) (1-q)^(a2*m)!!
    print("\n--- Family B2: EXACT max-rectangle fraction on slice (a1*m, a2*m) inside supp(Q) ---")
    for p in [0.01, 0.05, 0.15, 0.30, 0.45]:
        best_diff = -1e9
        best_ratio_Kc = 0.0
        best_cfg = None
        for i1 in range(1, 50):
            a1 = i1 * 0.1 * p
            if a1 >= 0.99:
                continue
            for i2 in range(1, 50):
                a2 = i2 * 0.1 * p
                if a1 + a2 >= 0.99:
                    continue
                def xlogx(u):
                    return 0.0 if u <= 0 else u * math.log(u)
                def binom_rate(n_r, k_r):
                    if k_r <= 0 or k_r >= n_r:
                        return 0.0 if (0 <= k_r <= n_r) else -1e9
                    return xlogx(n_r) - xlogx(k_r) - xlogx(n_r - k_r)
                rQ = -(xlogx(a1) + xlogx(a2) + xlogx(1 - a1 - a2)) + (a1 + a2) * math.log(p) + (1 - a1 - a2) * math.log(1 - 2 * p)
                rP0 = -(xlogx(a1) + xlogx(a2) + xlogx(1 - a1 - a2)) + (a1 + a2) * math.log(p) + (2 - a1 - a2) * math.log(1 - p)
                # Optimal s in [a1, 1 - a2] maximizing C(s*m, a1*m) * C((1-s)*m, a2*m):
                # Derivative: ln(s/(s-a1)) = ln((1-s)/(1-s-a2)) => s/(s-a1) = (1-s)/(1-s-a2) => s = a1/(a1+a2)!
                s = a1 / (a1 + a2)
                r_num = binom_rate(s, a1) + binom_rate(1 - s, a2)
                r_den = -(xlogx(a1) + xlogx(a2) + xlogx(1 - a1 - a2))
                # Minimum ln(R)/m to cover the slice by such rectangles is r_den - r_num!
                rR = r_den - r_num
                diff = rQ - p * rR - (1 - p) * rP0
                if diff > best_diff:
                    best_diff = diff
                    best_cfg = (a1 / p, a2 / p, rQ, rP0, rR)
        print(f"  p={p:4.2f}: max (ln Q - p ln R - (1-p) ln P0)/m = {best_diff:.6e}, cfg(a1/p,a2/p)={best_cfg[:2]}")


if __name__ == "__main__":
    test_world_A_general_couplings()
    test_world_B_structured_disjoint_bernoulli()
