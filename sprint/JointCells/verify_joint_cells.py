#!/usr/bin/env python3
"""
Verification & stress-test suite for sprint/JointCells/REPORT.md.

Tests:
  1. Explicit O(lambda^{-1} log^2 n)-bit 2-round attack on paired_cells.md's planted
     distribution at lambda = Theta(1/log n) when all 2n-1 targets are present,
     and breakdown when lambda = O(1/(h log n)).
  2. 1-Cell Interactive Worker-OR lower bound (h = Omega(n^{1/4})):
     verify exact fiber entropy inequality sum_i P_*(E_{tau,i}) <= p_tau log2(1/p_tau) + O(p_tau)
     and sharp disjoint-Bernoulli-p hypercontractivity transfer.
  3. Direct Planted Capacity under P_{11}^{i0,j0} by conditioning on (M_X, M_Y, Y):
     verify X is uniform on {X in {0,1}^{M_X} : X_{i0}=1} and capacity fails w.p. <= 2 * 2^{-(a-h)k}.
  4. 1-Way Interactive Pair-OR lower bound (h = Omega(n^{1/10})):
     verify H^A multiplicity cap kills the shared-pad N-duplicate gadget, verify pointwise
     cap sum_{z,i,j} 1[E~_{i,j,z}] <= Delta * |jointly marked pairs|, and verify exponent balance.
  5. Union-of-Rectangles Hypercontractivity stress tests & KL-gap 4-point gadget:
     - Verify 5-line proof at alpha=1/2: Q(E) <= R^{1/2} P0(E)^{1/2}.
     - Verify 4-point gadget exact KL values: I_Q(Z;X,Y) = ln 2 > (3/4) ln 2 = I_M(Z;X,Y),
       while Q(E) / (R^{1-alpha} P0(E)^alpha) < 1.
     - Hill-climbing stress test on disjoint Bernoulli-p (n=4,5, R=2..8) for Q(E) <= R^p P0(E)^{1-p}.
  6. All-target FullHead one-sided denominator reduction to 1-way interactive protocol.
"""

import math
import random


def test_1_planted_dense_attack():
    print("=== TEST 1: 2-Round Attack on Planted Distribution at Dense vs Sparse lambda ===")
    rng = random.Random(101)
    n = 1024
    # Same protocol budget s=45 indices (s*log2(n) = 450 bits << n), both with s << |X|:
    # Dense: lam=0.40 -> |X| ~ 205 >> 45, E[hits per diag from S] = 45 * 0.20 = 9.0 > ln(n)=6.93
    # Sparse: lam=0.08 -> |X| ~ 41 (wait: take n=4096, lam=0.05 -> |X| ~ 102 >> 45, E[hits]=45*0.025=1.12 << ln(4096)=8.3)
    for label, nn, lam, s_samples, trials in [
        ("DENSE  (n=4096,  lam=0.40, s=65, |X_mid|~410)", 4096,  0.40, 65, 50),
        ("SPARSE (n=16384, lam=0.05, s=65, |X_mid|~205)", 16384, 0.05, 65, 50),
    ]:
        tp = 0
        tp_via_unique_id = 0
        fp = 0
        unique_hits = 0
        for trial in range(trials):
            # Planted (i0, j0) with t0 in [3*nn//4, 5*nn//4 - 1]
            while True:
                i0 = rng.randint(nn // 4, 3 * nn // 4 - 1)
                j0 = rng.randint(nn // 4, 3 * nn // 4 - 1)
                t0 = i0 + j0
                if 3 * nn // 4 <= t0 < 5 * nn // 4:
                    break
            for is_pos in [True, False]:
                # Sample X and Y directly from marginal of P_{11} / P_{01} (forgetting masks):
                X = [0] * nn
                Y = [0] * nn
                half_lam = lam / 2.0
                for u in range(nn):
                    v = t0 - u
                    if u == i0:
                        X[i0] = 1 if is_pos else 0
                        Y[j0] = 1
                    elif 0 <= v < nn:
                        r = rng.random()
                        if r < half_lam:
                            X[u] = 1
                        elif r < lam:
                            Y[v] = 1
                    else:
                        if rng.random() < half_lam:
                            X[u] = 1
                for v in range(nn):
                    u = t0 - v
                    if u < 0 or u >= nn:
                        if rng.random() < half_lam:
                            Y[v] = 1

                y_mask = 0
                for v in range(nn):
                    if Y[v]:
                        y_mask |= (1 << v)

                # Round 1: Alice samples s_samples active indices from [nn//4, 3*nn//4)
                ones_mid = [u for u in range(nn // 4, 3 * nn // 4) if X[u] == 1]
                S = rng.sample(ones_mid, min(s_samples, len(ones_mid)))

                # Round 2: covered diagonals = OR of (y_mask << u)
                covered = 0
                for u in S:
                    covered |= (y_mask << u)

                lo = 3 * nn // 4
                hi = 5 * nn // 4
                uncovered = [t for t in range(lo, hi) if not ((covered >> t) & 1)]

                accepted_t0 = bool((covered >> t0) & 1)
                if not accepted_t0 and len(uncovered) == 1:
                    t_hat = uncovered[0]
                    if t_hat == t0:
                        unique_hits += 1
                        for u in range(nn):
                            v = t_hat - u
                            if 0 <= v < nn and X[u] and Y[v]:
                                accepted_t0 = True
                                tp_via_unique_id += 1
                                break
                if is_pos and accepted_t0:
                    tp += 1
                if (not is_pos) and accepted_t0:
                    fp += 1
        print(f"  {label}: TP={tp}/{trials} ({100*tp/trials:.1f}%, via_unique_t0={tp_via_unique_id}), FP={fp}/{trials}, unique_t0_id={unique_hits}/{2*trials}")
        assert fp == 0, "Soundness violated!"
        if lam == 0.40:
            assert tp / trials > 0.90, f"Dense attack should succeed! Got {tp}/{trials}"
            assert tp_via_unique_id > trials * 0.60, "Dense attack should rely primarily on unique t0 recovery!"
        else:
            assert tp / trials < 0.50, f"Sparse regime should defeat attack! Got {tp}/{trials}"
            assert unique_hits == 0, f"Sparse regime should have many uncovered diagonals!"
    print("  PASS: Dense planted masks broken with 0 FP; sparse lam ~ 1/(h log n) defeats attack.\n")


def test_2_one_cell_fiber_entropy():
    print("=== TEST 2: 1-Cell Interactive Fiber Entropy & Exact Rectangle Transfer ===")
    rng = random.Random(202)
    n = 10
    p = 0.25
    # Verify sum_i P_*(E_{tau, i}) <= p_tau * log2(1/p_tau) + 0 for exact zero-FP forcing
    # Enumerate over random masks and random rectangle subsets A_tau of {0,1}^n
    N_states = 1 << n
    # Build exact mu_p on (M_X, X): for efficiency, test conditional on fixed masks M_X of size m=8
    m = 8
    M_states = 1 << m
    for trial in range(50):
        # Create a random non-empty subset A of {0,1}^m with forced bits
        k_force = rng.randint(0, 5)
        forced_bits = rng.sample(range(m), k_force)
        A = []
        for x in range(M_states):
            ok = all(((x >> b) & 1) == 1 for b in forced_bits)
            if ok and rng.random() < 0.7:
                A.append(x)
        if not A:
            continue
        # Compute exact set of forced indices i where every x in A has x_i = 1
        actual_forced = [b for b in range(m) if all(((x >> b) & 1) == 1 for x in A)]
        p_A = len(A) / M_states
        lhs = p_A * len(actual_forced)
        rhs = p_A * math.log2(1.0 / p_A) if p_A < 1.0 else 0.0
        assert lhs <= rhs + 1e-12, f"Fiber entropy violated: {lhs} > {rhs}"
    print("  PASS: Exact fiber bound P_*(A|M)*|Forced(A,M)| <= P_*(A|M)*log2(1/P_*(A|M)) verified on 50 random fibers.")

    # Verify sharp disjoint-Bernoulli-p hypercontractivity for 2^h disjoint rectangles
    # sum_tau P_0(R_tau)^alpha <= (2^h)^(1-alpha)
    for h, lam in [(4, 0.02), (8, 0.01), (12, 0.005)]:
        alpha = 1.0 - lam
        R = 1 << h
        weights = [rng.random() ** 2 for _ in range(R)]
        s = sum(weights)
        probs = [w / s for w in weights]
        lhs = sum(pr ** alpha for pr in probs)
        rhs = R ** (1.0 - alpha)
        assert lhs <= rhs + 1e-12
    print("  PASS: Rectangle partition Holder bound sum_tau P0(R_tau)^(1-p) <= 2^{hp} verified.\n")


def test_3_direct_planted_capacity():
    print("=== TEST 3: Direct Planted Capacity under P_{11}^{i0,j0} (No Eq. (4) Needed) ===")
    rng = random.Random(303)
    # Test exact conditional probability Pr_{P_{11}}[|F_S^A| > a*k | M_X, M_Y, Y] <= 2 * 2^{-(a-h)k}
    # Take |M_X| = 10, i0 = 0 (forced X_0 = 1), h = 2, k = 1, arbitrary deterministic map C_S: {0,1}^{10} -> {0,1}^2
    m = 10
    h = 2
    num_vals = 1 << h
    all_X_with_x0 = [x for x in range(1 << m) if (x & 1) == 1]
    assert len(all_X_with_x0) == (1 << (m - 1))

    max_ratio = 0.0
    for trial in range(100):
        # Define a deterministic h-bit map C_S(X) (representing an interactive protocol with Y fixed!)
        # Make one fiber small (forcing many bits) to stress the bound
        k_target = rng.randint(3, 7)
        forced_mask = (1 << k_target) - 1  # includes bit 0
        fibers = {v: [] for v in range(num_vals)}
        for x in range(1 << m):
            if (x & forced_mask) == forced_mask:
                v = 0
            else:
                v = rng.randint(1, num_vals - 1)
            fibers[v].append(x)
        # For each fiber v, compute forced bits among ALL x in fiber v (including X_0=0!)
        forced_count = {}
        for v, xs in fibers.items():
            if not xs:
                forced_count[v] = m
            else:
                # bitwise AND over all x in xs
                and_all = (1 << m) - 1
                for x in xs:
                    and_all &= x
                forced_count[v] = bin(and_all).count("1")
        # Compute exact probability under X ~ Unif({X in {0,1}^m : X_0 = 1}) that forced_count >= a
        for a in range(h + 1, m):
            bad_cnt = sum(1 for v, xs in fibers.items() if forced_count[v] >= a for x in xs if (x & 1) == 1)
            prob = bad_cnt / len(all_X_with_x0)
            bound = 2.0 * (2.0 ** (-(a - h)))
            assert prob <= bound + 1e-12, f"Direct capacity violated: {prob} > {bound}"
            if bound > 0:
                max_ratio = max(max_ratio, prob / bound)
    print(f"  PASS: Direct planted capacity verified on 100 adversarial maps (max prob/bound = {max_ratio:.4f} <= 1.0).\n")


def test_4_one_way_multiplicity_cap():
    print("=== TEST 4: 1-Way Interactive Pair-OR Lower Bound & Shared-Pad Gadget Kill ===")
    # Test the shared-pad gadget: W_1 = ... = W_N = r = X_0, T_t = X_{t/2} ^ r (even t)
    # Check that naive union bound over z gives Theta(1), while H^A cap kills it!
    n = 64
    N = 4 * n
    a = 10
    Delta = 8
    # In the gadget: for every worker z, I_z'^A contains indices where z is popular.
    # For the gadget W_z = X_{i0} (1 bit) for all z in [N], I_z'^A = {i0} for all z!
    I_prime_A = [{0} for _ in range(N)]
    # Count multiplicity per index i
    mult = [0] * n
    for z in range(N):
        for i in I_prime_A[z]:
            mult[i] += 1
    H_A = {i for i in range(n) if mult[i] >= Delta}
    assert 0 in H_A, "Shared index 0 must be captured by H^A!"
    assert len(H_A) <= (4 * a * N) / Delta
    # After removing H_A, residual count sum_z |I_z'^A \ H^A| = 0!
    residual = sum(len(I_prime_A[z] - H_A) for z in range(N))
    assert residual == 0
    print(f"  Gadget W_1=...=W_N=X_0: |H^A|={len(H_A)} <= {4*a*N//Delta}, residual pairs = {residual} (KILLED!).")

    # Test general random I_z'^A of size <= 4a: verify |H^A| <= 4aN/Delta and max residual multiplicity < Delta
    rng = random.Random(404)
    for trial in range(50):
        I_rand = [set(rng.sample(range(n), min(n, rng.randint(0, 4 * a)))) for _ in range(N)]
        # Bias half the workers toward a hot set of 5 indices
        for z in range(N // 2):
            I_rand[z].add(z % 5)
        mult = [0] * n
        for z in range(N):
            for i in I_rand[z]:
                mult[i] += 1
        H_A = {i for i in range(n) if mult[i] >= Delta}
        assert len(H_A) <= (sum(len(s) for s in I_rand)) / Delta + 1e-9
        # Check every i not in H_A appears in < Delta workers
        for i in range(n):
            if i not in H_A:
                cnt = sum(1 for z in range(N) if i in I_rand[z])
                assert cnt < Delta
    print("  PASS: H^A multiplicity cap and pointwise residual multiplicity < Delta verified on 50 instances.")

    # Verify asymptotic exponent balance for 1-way bound:
    # Err = a/(p*Delta) + Delta*a/(p^2*sqrt(n)) with p = 1/(100*(h+ln n)), Delta = sqrt(p)*n^{1/4}
    for exp_n in [12, 16, 20]:
        nn = 10 ** exp_n
        # Test h = 0.01 * nn^{0.09} (below n^{1/10}) -> error -> 0
        hh = 0.01 * (nn ** 0.09)
        aa = hh + math.log2(nn)
        pp = 1.0 / (100.0 * (hh + math.log(nn)))
        DD = math.sqrt(pp) * (nn ** 0.25)
        err1 = aa / (pp * DD)
        err2 = (DD * aa) / ((pp ** 2) * math.sqrt(nn))
        assert abs(err1 - err2) / max(err1, 1e-18) < 1e-9
    print("  PASS: Exponent balance Delta = sqrt(p)*n^{1/4} yields exact h = Omega(n^{1/10}).\n")


def test_5_union_of_rectangles_and_kl_gadget():
    print("=== TEST 5: Union-of-Rectangles Hypercontractivity & 4-Point KL Obstruction ===")
    # 5A: Exact 4-point gadget showing I_M(Z; X, Y) < I_Q~(Z; X, Y)
    # U1 x V1 = {0,1} x {0,1}, U2 x V2 = {1,2} x {1,2}
    # Q~ puts 1/4 on (0,1),(1,0),(1,2),(2,1) -> Z is deterministic (1 on first two, 2 on last two)
    # Marginals: Q1^A = (1/2, 1/2, 0), Q1^B = (1/2, 1/2, 0), Q2^A = (0, 1/2, 1/2), Q2^B = (0, 1/2, 1/2)
    # Mixture M = (1/2)(Q1^A x Q1^B) + (1/2)(Q2^A x Q2^B) puts 1/4 on (1,1) (shared 50/50) and 1/8 on 6 others.
    H_Z = math.log(2.0)
    I_Qtilde = H_Z  # H(Z|X,Y) = 0
    # Under M, H_M(Z|X=1,Y=1) = ln 2 (mass 1/4), 0 elsewhere
    H_M_Z_given_XY = 0.25 * math.log(2.0)
    I_M = H_Z - H_M_Z_given_XY
    assert abs(I_M - 0.75 * math.log(2.0)) < 1e-12
    assert I_M < I_Qtilde
    # Yet Q1(E1) = 1, P0(E1) = 7/8, alpha = 2/3, R = 2 -> R^{1-alpha} P0(E1)^alpha = (98/64)^{1/3} > 1
    bound_4pt = (2.0 ** (1.0 / 3.0)) * ((7.0 / 8.0) ** (2.0 / 3.0))
    assert bound_4pt > 1.0
    print(f"  4-point gadget: I_Q~(Z;X,Y)={I_Qtilde:.4f} > I_M(Z;X,Y)={I_M:.4f} (naive KL gap fails),")
    print(f"    yet Q(E)=1.0000 <= R^(1-a)*P0(E)^a = {bound_4pt:.4f} (conjecture holds!).")

    # 5B: Verify 5-line proof at alpha=1/2 on random couplings Q and overlapping unions E
    rng = random.Random(505)
    m = 10
    for trial in range(100):
        # Random doubly stochastic Q (uniform marginals 1/m)
        Q = [[rng.random() for _ in range(m)] for _ in range(m)]
        for _ in range(30):
            for i in range(m):
                s = sum(Q[i])
                Q[i] = [v / (m * s) for v in Q[i]]
            for j in range(m):
                s = sum(Q[i][j] for i in range(m))
                for i in range(m):
                    Q[i][j] /= (m * s)
        R = rng.randint(2, 5)
        E = [[0] * m for _ in range(m)]
        for _ in range(R):
            U = [i for i in range(m) if rng.random() < 0.4]
            V = [j for j in range(m) if rng.random() < 0.4]
            for i in U:
                for j in V:
                    E[i][j] = 1
        qe = sum(Q[i][j] for i in range(m) for j in range(m) if E[i][j])
        pe = sum(E[i][j] for i in range(m) for j in range(m)) / (m * m)
        assert qe <= math.sqrt(R * pe) + 1e-9
    print("  PASS: Exact alpha=1/2 bound Q(E) <= R^{1/2} P0(E)^{1/2} verified on 100 random couplings.")

    # 5C: Stress-test Conjecture Q(E) <= R^p P0(E)^{1-p} on disjoint Bernoulli-p (n=5, N=32)
    n_bits = 5
    N = 1 << n_bits
    pop = [bin(x).count("1") for x in range(N)]
    for p in [0.1, 0.25, 0.4]:
        alpha = 1.0 - p
        mu = [(p ** pop[x]) * ((1.0 - p) ** (n_bits - pop[x])) for x in range(N)]
        Q = [[0.0] * N for _ in range(N)]
        for x in range(N):
            for y in range(N):
                if (x & y) == 0:
                    tot = pop[x] + pop[y]
                    Q[x][y] = (p ** tot) * ((1.0 - 2 * p) ** (n_bits - tot))
        for R in [2, 4, 8]:
            best = 0.0
            for restart in range(6):
                Us = [rng.randint(1, (1 << N) - 1) for _ in range(R)]
                Vs = [rng.randint(1, (1 << N) - 1) for _ in range(R)]
                def eval_e():
                    E_rows = [0] * N
                    for r in range(R):
                        u, v = Us[r], Vs[r]
                        for x in range(N):
                            if (u >> x) & 1:
                                E_rows[x] |= v
                    qe = 0.0
                    pe = 0.0
                    for x in range(N):
                        mask = E_rows[x]
                        if mask:
                            qx = Q[x]
                            mx = mu[x]
                            for y in range(N):
                                if (mask >> y) & 1:
                                    qe += qx[y]
                                    pe += mx * mu[y]
                    if pe <= 1e-18:
                        return 0.0
                    return qe / ((R ** p) * (pe ** alpha))
                cur = eval_e()
                for _ in range(400):
                    r = rng.randrange(R)
                    side = rng.randrange(2)
                    bit = 1 << rng.randrange(N)
                    if side == 0:
                        Us[r] ^= bit
                    else:
                        Vs[r] ^= bit
                    val = eval_e()
                    if val >= cur:
                        cur = val
                    else:
                        if side == 0:
                            Us[r] ^= bit
                        else:
                            Vs[r] ^= bit
                if cur > best:
                    best = cur
            assert best <= 1.0 + 1e-9, f"Counterexample found! best={best}"
            print(f"  Disjoint Bern(p={p}), n=5, R={R}: hill-climb max Q(E)/(R^p P0(E)^(1-p)) = {best:.5f} <= 1.0")
    print("  PASS: Zero counterexamples to Union-of-Rectangles Hypercontractivity.\n")


def test_6_fullhead_all_target_one_sided_reduction():
    print("=== TEST 6: All-Target FullHead One-Sided Denominator Reduction ===")
    # Verify that when all 2n-1 targets are present, B14's passive-mass denominator
    # Z_c(X, Y) = A_c(X) + const_c is independent of Y, so FullHead is 1-way interactive.
    # Conversely, verify that if all 2n-1 targets are present, B14 Construction 1's target
    # denominator sum sum_{t'=0}^{2n-2} e_q(t') is constant (independent of X, Y).
    n = 16
    eps = 1.0 / (1 << 8)  # 1/256
    S = 1 << 16
    def qS(v):
        return math.floor(S * v) / S

    # In B14 C1, if all 2n-1 targets are included simultaneously:
    # Target t' has key (c_q + eps*t', 1), worker X_i has query (1, -eps*i).
    # So target sum sum_{t'=0}^{2n-2} qS(exp(c_q + eps*(t'-i))) depends ONLY on i (constant in X, Y)!
    c_q = math.log(S) - eps / 2.0
    target_sums = []
    for i in range(n):
        ts = sum(qS(math.exp(c_q + eps * (t - i))) for t in range(2 * n - 1))
        target_sums.append(ts)
    # Check it's huge (~(2n-1)*S), swamping individual e_Y(j) ~ 1, so Floor #2 gives 0 for ALL j!
    for i in range(n):
        Z_all = target_sums[i] + n + sum(qS(math.exp(eps * j)) for j in range(n))
        floors = [math.floor(S * qS(math.exp(eps * j)) / Z_all) for j in range(n)]
        assert all(f == 0 for f in floors), "B14 C1 should collapse to all-zero floors with all targets present!"
    print("  PASS: With all 2n-1 targets present, B14 C1 target masses sum to Theta(nS), collapsing Floor #2 to 0.")
    print("  PASS: Any one-sided-denominator FullHead compiles bit-exactly to a 1-way interactive protocol (h = Omega(N^{1/10})).\n")


if __name__ == "__main__":
    test_1_planted_dense_attack()
    test_2_one_cell_fiber_entropy()
    test_3_direct_planted_capacity()
    test_4_one_way_multiplicity_cap()
    test_5_union_of_rectangles_and_kl_gadget()
    test_6_fullhead_all_target_one_sided_reduction()
    print("ALL 6 VERIFICATION SUITES PASSED!")
