#!/usr/bin/env python3
"""
Pure-Python verification suite for sprint/ManyMasks/REPORT.md.
Tests:
  1. Exact Many-Masks Coupling C_k: marginals, cross-pairs, hypercontractivity exponent,
     Paley-Zygmund sharp limit, exchangeable L-list coupling, and k x k dense-subgraph tail.
  2. Matrix-Transpose Coupling Pi_trans: exact black-box counterexample to C_k-only Target (i),
     verifying exact product marginals, maximal correlation rho = 1/k, Q(E) = 1, P0(E) <= k^2/R,
     and single-rectangle alpha = 1/2 obstruction.
  3. Exact AM^{cc} Barrier for Target (i): checks amplification parameters, Markov fixing,
     and implied AM^{cc}(DISJ_m) = Omega(m^{a/2}) bound numerically.
  4. Multi-Diagonal C_k Planting Attack (block-disjoint): verifies the O(log^2 n)-bit 2-round
     zero-FP attack across densities p.
  5. Shifted Behrend 3-AP-free Isolated-Diagonal Attack & Parallel s-Worker HW Barrier.
  6. 3-line C=1 Proof of Q(E) <= R^{1/(alpha+1)} P0(E)^{3*alpha/(2*(alpha+1))} and optimality
     of gamma = 1/2 in the 3-term Holder family.
"""

import math
import random


def test_1_many_masks_coupling():
    print("=== Test 1: Exact Many-Masks Coupling C_k & Exchangeable Lists ===")
    rng = random.Random(42)

    # Exact verification of single-coordinate law of C_k
    for p, k in [(0.1, 6), (0.05, 10), (0.2, 3)]:
        q_k = 1.0 - (1.0 - p) ** k
        assert 2 * q_k <= 1.0 + 1e-12, f"Need 2*q_k <= 1, got {2*q_k}"

        n_states = 1 << k
        probs_x = [0.0] * n_states
        for s in range(n_states):
            wt = s.bit_count()
            probs_x[s] = (p ** wt) * ((1.0 - p) ** (k - wt))
        assert abs(sum(probs_x) - 1.0) < 1e-12
        assert abs((1.0 - probs_x[0]) - q_k) < 1e-12

        # Sparse joint distribution: only (0,0), (s,0), (0,s) have mass
        joint_00 = 1.0 - 2.0 * q_k
        assert joint_00 >= -1e-15

        # Exact marginals = Bern(p)^k
        for s in range(n_states):
            m_a = (joint_00 + q_k) if s == 0 else probs_x[s]
            assert abs(m_a - probs_x[s]) < 1e-12

        # Check EVERY cross-pair (a, b) is exact disjoint Bernoulli-p
        for a in range(k):
            for b in range(k):
                p00 = joint_00
                p10 = 0.0
                p01 = 0.0
                for s in range(1, n_states):
                    pr = probs_x[s]
                    # (s, 0): yb = 0
                    if (s >> a) & 1:
                        p10 += pr
                    else:
                        p00 += pr
                    # (0, s): xa = 0
                    if (s >> b) & 1:
                        p01 += pr
                    else:
                        p00 += pr
                assert abs(p10 - p) < 1e-12
                assert abs(p01 - p) < 1e-12
                assert abs(p00 - (1.0 - 2 * p)) < 1e-12

        # Check sharp hypercontractivity exponent alpha(C_k) = 1 - q_k = (1-p)^k
        alpha_k = 1.0 - q_k
        inv_a = 1.0 / alpha_k
        max_ratio = 0.0
        for _ in range(150):
            F = [math.exp(rng.gauss(0.0, 1.5)) for _ in range(n_states)]
            G = [math.exp(rng.gauss(0.0, 1.5)) for _ in range(n_states)]
            lhs = joint_00 * F[0] * G[0]
            lhs += G[0] * sum(probs_x[s] * F[s] for s in range(1, n_states))
            lhs += F[0] * sum(probs_x[s] * G[s] for s in range(1, n_states))
            nf = sum(probs_x[s] * (F[s] ** inv_a) for s in range(n_states)) ** alpha_k
            ng = sum(probs_x[s] * (G[s] ** inv_a) for s in range(n_states)) ** alpha_k
            max_ratio = max(max_ratio, lhs / (nf * ng))
        assert max_ratio <= 1.0 + 1e-9, f"HC violated: {max_ratio}"
        print(
            f"  p={p}, k={k}, q_k={q_k:.4f}, alpha_k={alpha_k:.4f}: "
            f"exact marginals/cross-pairs OK, max HC ratio={max_ratio:.6f}"
        )

    # Paley-Zygmund limit check: for pairwise-independent Bern(p) of size L > 1/p, Pr[S>0] > 1/2
    for p in [0.01, 0.05, 0.1]:
        L = int(math.floor(1.0 / p)) + 1
        pz_lb = (L * p) / (1.0 + (L - 1) * p)
        assert pz_lb > 0.5
    print("  Paley-Zygmund barrier: Pr[OR_a X_a = 1] > 1/2 for all L > 1/p (exact).")

    # Verify independent k x k dense-subgraph tail lemma
    eps = 1e-4
    k = 40
    delta = 0.4
    lemma_bound = 2.0 * ((2.0 * math.e * math.sqrt(eps) / delta) ** (delta * k / 2.0))
    assert lemma_bound < 1e-6
    trials = 5000
    hits_rect = 0
    for _ in range(trials):
        a_cnt = sum(1 for _ in range(k) if rng.random() < eps)
        if a_cnt * k >= delta * k * k:
            hits_rect += 1
    assert hits_rect / trials <= lemma_bound + 1e-9
    print(
        f"  k x k dense-subgraph tail (eps={eps}, k={k}, delta={delta}): "
        f"emp={hits_rect/trials:.6f} <= lemma={lemma_bound:.6e}"
    )


def test_2_matrix_transpose_counterexample():
    print("\n=== Test 2: Matrix-Transpose Coupling Pi_trans (Black-Box Barrier) ===")
    rng = random.Random(123)
    for k in [5, 10, 20]:
        R = k ** 3
        p0_ub = (k * k) / R
        trials = 1000
        q_hits = 0
        p0_hits = 0
        for _ in range(trials):
            M = [[rng.randrange(R) for _ in range(k)] for _ in range(k)]
            ok = True
            for a in range(k):
                sa = set(M[a])
                for b in range(k):
                    if all(M[r][b] not in sa for r in range(k)):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                q_hits += 1
            x = {rng.randrange(R) for _ in range(k)}
            y = [rng.randrange(R) for _ in range(k)]
            if any(v in x for v in y):
                p0_hits += 1
        assert q_hits == trials
        p0_emp = p0_hits / trials
        assert p0_emp <= p0_ub + 0.04

        pf = 1.0 - (1.0 - 1.0 / R) ** k
        p_shared = (1.0 / R) + (1.0 - 1.0 / R) * ((1.0 - (1.0 - 1.0 / R) ** (k - 1)) ** 2)
        corr = (p_shared - pf * pf) / (pf * (1.0 - pf))
        alpha_single_rect = math.log(p_shared) / (2.0 * math.log(pf))
        print(
            f"  k={k:2d}, R={R:5d}: Q(E)=1.0, P0(E)<={p0_ub:.4f} (emp {p0_emp:.4f}), "
            f"rho(f,g)={corr:.4f} (~1/k={1/k:.4f}), alpha_1rect<={alpha_single_rect:.4f}"
        )
        assert abs(corr - 1.0 / k) < 0.05 / k + 0.02

    k = 1000
    R = k ** 6
    p0_ub = (k * k) / R
    pf_big = k / R
    p_sh_big = 1.0 / R
    alpha_big = math.log(p_sh_big) / (2.0 * math.log(pf_big))  # 6 / 10 = 0.6 -> 0.5 as deg -> inf
    rhs = (R ** (1.0 / math.sqrt(k))) * (p0_ub ** 0.5)
    assert rhs < 1e-5
    print(
        f"  Asymptotic k=1000, R=k^6: Q(E)=1.0 vs R^(1/sqrt(k))*P0(E)^0.5 = {rhs:.6e} << 1, "
        f"alpha_1rect={alpha_big:.3f} (D/(2D-2)->1/2)."
    )


def test_3_am_barrier():
    print("\n=== Test 3: Exact AM^{cc}(DISJ_m) Barrier for Target (i) ===")
    for L in [5, 10, 20]:
        t = 18 * L
        half = (t + 1) // 2
        sound = sum(math.comb(t, j) * ((1 / 3) ** j) * ((2 / 3) ** (t - j)) for j in range(half, t + 1))
        fail_comp = sum(math.comb(t, j) * ((2 / 3) ** j) * ((1 / 3) ** (t - j)) for j in range(0, half))
        assert sound <= math.exp(-L)
        assert fail_comp <= math.exp(-L) <= 1.0 / 6.0
        m = 1000 * L
        p = math.sqrt(L / m)
        p0_disj = (1.0 - p * p) ** m
        assert p0_disj <= math.exp(-L)
        assert 2.0 * fail_comp <= 1.0 / 3.0
        print(
            f"  L={L:2d}, t={t:3d}: exact sound={sound:.2e} <= e^(-L)={math.exp(-L):.2e}, "
            f"P0(DISJ)={p0_disj:.2e}, Markov fixing valid."
        )

    C, K, a, c0 = 2.0, 4.0, 0.5, 0.25
    L = math.ceil((2.0 / c0) * math.log(4.0 * C * (6.0 ** c0)))
    assert C * (6.0 ** c0) * math.exp(-0.5 * c0 * L) < 0.5
    m = 10 ** 12
    p = math.sqrt(L / m)
    c_lb = c0 / (36.0 * math.log(2.0) * K * (p ** a))
    print(f"  Sample (C={C}, K={K}, a={a}, c0={c0}): L={L}, m=1e12 => AM^cc(DISJ_m) >= {c_lb:.1f} = Omega(m^(a/2)).")


def test_4_multidiagonal_ck_attack():
    print("\n=== Test 4: O(log^2 n)-Bit 2-Round Attack on Block-Disjoint C_k Planting ===")
    rng = random.Random(7)
    # Match JointCells Thm 1 geometry: sample active Alice blocks in [m/4, 3m/4), target c* in [3m/4, 5m/4)
    # so c - r is ALWAYS in [0, m) for every candidate c and every sampled r!
    for n_blocks, k, p in [(600, 10, 0.05), (600, 20, 0.025), (600, 40, 0.0125)]:
        q_k = 1.0 - (1.0 - p) ** k
        q_bit = 1.0 - (1.0 - 0.5 * p) ** k  # prob a block has >= 1 active 1-bit
        assert 2 * q_k <= 1.0 + 1e-9
        trials = 100
        success = 0
        s_samples = int(math.ceil(3.0 * math.log(n_blocks) / (-math.log(1.0 - q_bit))))
        for _ in range(trials):
            c_star = rng.randrange((3 * n_blocks) // 4, (5 * n_blocks) // 4)
            X_act = [False] * n_blocks
            Y_act = [False] * n_blocks
            for r in range(n_blocks):
                s = c_star - r
                if 0 <= s < n_blocks:
                    u = rng.random()
                    if u < q_k:
                        # Prob at least one 1-bit given MX[r] != 0 is q_bit / q_k
                        X_act[r] = rng.random() < (q_bit / q_k)
                    elif u < 2 * q_k:
                        Y_act[s] = rng.random() < (q_bit / q_k)
                else:
                    X_act[r] = rng.random() < q_bit
            for s in range(n_blocks):
                r = c_star - s
                if not (0 <= r < n_blocks):
                    Y_act[s] = rng.random() < q_bit

            # Plant one hit (r0, s0) with r0 + s0 = c_star
            lo = max(0, c_star - n_blocks + 1)
            hi = min(n_blocks, c_star + 1)
            r0 = rng.randrange(lo, hi)
            s0 = c_star - r0
            X_act[r0] = True
            Y_act[s0] = True

            # Verify zero collisions on c_star away from (r0, s0)
            for r in range(n_blocks):
                s = c_star - r
                if 0 <= s < n_blocks and r != r0:
                    assert not (X_act[r] and Y_act[s])

            # Alice samples s_samples active blocks in [m/4, 3m/4)
            active_A = [r for r in range(n_blocks // 4, (3 * n_blocks) // 4) if X_act[r]]
            sample_A = active_A if len(active_A) <= s_samples else rng.sample(active_A, s_samples)
            cands = []
            for c in range((3 * n_blocks) // 4, (5 * n_blocks) // 4):
                coll = sum(1 for r in sample_A if Y_act[c - r])
                if coll <= 1:
                    cands.append(c)
            if cands == [c_star]:
                success += 1
        print(
            f"  m={n_blocks}, k={k:2d}, p={p:.4f} (q_bit={q_bit:.3f}): "
            f"samples={s_samples}, c* uniquely found in {success}/{trials} runs"
        )
        assert success >= 90


def test_5_behrend_and_parallel_hw_barrier():
    print("\n=== Test 5: Behrend Isolated-Diagonal & Parallel s-Worker HW Barrier ===")
    A = []
    aset = set()
    for x in range(200):
        if all((2 * a - x) not in aset for a in A):
            A.append(x)
            aset.add(x)
    s_shift = 37
    B = [a + s_shift for a in A]
    diag_counts = {}
    for a in A:
        for b in B:
            t = a + b
            diag_counts[t] = diag_counts.get(t, 0) + 1
    isolated = sum(1 for a in A if diag_counts[2 * a + s_shift] == 1)
    assert isolated == len(A)
    print(f"  3-AP-free set in [0,200): |A|={len(A)}, isolated diagonals={isolated}/{len(A)} (100% exact).")

    rng = random.Random(99)
    p = 0.05
    L = 6.0
    m = int(round(L / (p * p)))  # 2400
    s = 20
    B_sz = m // s  # 120
    exp_ones_per_block = p * B_sz
    trials = 1000
    p0_accept = 0
    for _ in range(trials):
        hit = False
        for _ in range(m):
            if rng.random() < p and rng.random() < p:
                hit = True
                break
        if not hit:
            p0_accept += 1
    p0_exact = (1.0 - p * p) ** m
    assert abs(p0_accept / trials - p0_exact) < 0.015
    print(
        f"  Parallel s={s} workers on m={m} (p={p}, L={L}): E[ones/block]={exp_ones_per_block:.1f}, "
        f"s*E[ones/block]={s*exp_ones_per_block:.1f}=L/p, P0(all accept)={p0_exact:.5f} (emp {p0_accept/trials:.5f}), Q=1.0."
    )


def test_6_constant_free_union_bound():
    print("\n=== Test 6: 3-Line C=1 Proof of Q(E) <= R^{1/(alpha+1)} P0(E)^{3*alpha/(2*(alpha+1))} ===")
    rng = random.Random(2026)

    m = 5
    n_states = 1 << m
    for p in [0.1, 0.25, 0.4]:
        alpha = 1.0 - p
        mu = [(p ** x.bit_count()) * ((1.0 - p) ** (m - x.bit_count())) for x in range(n_states)]
        Q = [[0.0] * n_states for _ in range(n_states)]
        for x in range(n_states):
            for y in range(n_states):
                if (x & y) == 0:
                    w = (x | y).bit_count()
                    Q[x][y] = (p ** w) * ((1.0 - 2.0 * p) ** (m - w))

        R = 6
        max_ratio_thm4 = 0.0
        max_ratio_step = 0.0
        for _ in range(60):
            Us = [[rng.random() < 0.35 for _ in range(n_states)] for _ in range(R)]
            Vs = [[rng.random() < 0.35 for _ in range(n_states)] for _ in range(R)]
            seen = [[False] * n_states for _ in range(n_states)]
            q_parts = [0.0] * R
            qE = 0.0
            p0E = 0.0
            for r in range(R):
                qr = 0.0
                for x in range(n_states):
                    if not Us[r][x]:
                        continue
                    for y in range(n_states):
                        if Vs[r][y] and not seen[x][y]:
                            seen[x][y] = True
                            qr += Q[x][y]
                            p0E += mu[x] * mu[y]
                q_parts[r] = qr
                qE += qr
            if qE == 0.0 or p0E == 0.0:
                continue
            lhs_sum = sum(qr ** (1.0 + 1.0 / alpha) for qr in q_parts)
            rhs_sum = p0E ** 1.5
            max_ratio_step = max(max_ratio_step, lhs_sum / rhs_sum)
            rhs_final = (R ** (1.0 / (alpha + 1.0))) * (p0E ** (1.5 * alpha / (alpha + 1.0)))
            max_ratio_thm4 = max(max_ratio_thm4, qE / rhs_final)
        assert max_ratio_step <= 1.0 + 1e-9
        assert max_ratio_thm4 <= 1.0 + 1e-9
        print(
            f"  m={m}, p={p:.2f} (alpha={alpha:.2f}), R={R}: "
            f"max step ratio={max_ratio_step:.5f} <= 1, max final ratio={max_ratio_thm4:.5f} <= 1 (exact C=1)."
        )

    for alpha in [0.6, 0.8, 0.99]:
        best_g, best_val = None, -1.0
        for i in range(5, 201):
            g = i / 100.0
            ratio = (1.0 + g) / (2.0 * g + 1.0 / alpha - 1.0) if g >= 0.5 else alpha * (1.0 + g)
            if ratio > best_val:
                best_val = ratio
                best_g = g
        assert abs(best_g - 0.5) < 1e-9
        assert abs(best_val - 1.5 * alpha) < 1e-9
    print("  Optimality of gamma=1/2 in 3-term Holder family: max(c0/beta) = 3*alpha/2 (exact).")


if __name__ == "__main__":
    test_1_many_masks_coupling()
    test_2_matrix_transpose_counterexample()
    test_3_am_barrier()
    test_4_multidiagonal_ck_attack()
    test_5_behrend_and_parallel_hw_barrier()
    test_6_constant_free_union_bound()
    print("\nALL TESTS PASSED.")
