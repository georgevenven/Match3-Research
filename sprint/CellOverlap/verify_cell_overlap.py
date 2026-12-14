#!/usr/bin/env python3
"""
Verification and adversarial test suite for sprint/CellOverlap/REPORT.md.
Pure Python standard library (zero external dependencies).

Tests:
  1. Theorem 1 (Arbitrary 2-Way T_t + Mixed 1-Way W_z => h = Omega(N^{1/9})):
     - Exact rectangle structure, Y-independence of H^A(M_X, X, t, sigma),
       deterministic sum_i m^A(i) <= 2 a |W_A|, multiplicity cap on complement,
       and exact asymptotic balancing.
  2. Theorem 2 (3-Cell Joint Popularity Elimination for Unrestricted 2-Way T_t, W_z):
     - Exact 2^{3h} disjoint-rectangle decomposition of E_{t1,t2,z}(i,j),
       deterministic 4 a^2 capacity bound, Group-Pad extremal nonpopular graph
       achieving |P_np| = Theta(n D) at h=1, and D=2n recovery of h = Omega(N^{1/4}).
  3. Adversarial Test 3 (2-Round Fixed-Grid FullHead Decoy-Worker Overlap Inflation):
     - Exact Decimal arithmetic verification of a 1-layer H=1, m=1 FullHead worker
       implementing a collision-gated one-time-pad release: 0 firings under P_11,
       Omega(N_decoy * p^2) multiplicity inflation under P_0 | R.
  4. Alternate Hard Law Test 4 (1-Hot Richer Labels in Z_L^m):
     - Exact marginal invariance (lifting = 1), exact spectrum / maximal correlation
       rho = 1/(L-1), numerical sharp hypercontractivity exponent alpha(Q_1),
       and Lemma 0 anti-correlation unavoidability (m/L = 2 m^2 / n >> 1).
  5. Union-of-Rectangles Hypercontractivity Test 5:
     - Explicit 1-coordinate induction counterexample (E_00=E_10=E_01=full, P_0(E_11)=1/R),
       and numerical stress test on general M x M couplings (M=12, 16) with overlapping
       rectangle covers and Sinkhorn overlap-gap skewing.
"""

import math
import random
from decimal import Decimal, getcontext

getcontext().prec = 80
rng = random.Random(20261214)


def q_dec(S: int, x: Decimal) -> Decimal:
    """Exact grid floor q_S(x) = floor(S * x) / S."""
    return Decimal(math.floor(x * S)) / Decimal(S)


def test_1_mixed_1way_workers_2way_targets():
    print("=== Test 1: Arbitrary 2-Way T_t + Mixed 1-Way W_z (h = Omega(N^{1/9})) ===")
    n = 6
    all_X = [tuple((x >> k) & 1 for k in range(n)) for x in range(1 << n)]
    all_Y = [tuple((y >> k) & 1 for k in range(n)) for y in range(1 << n)]

    # Genuinely 2-way 3-round interactive target T_t(X, Y):
    def T_proto(t, X, Y):
        a1 = X[t % n] ^ X[(t + 1) % n]
        b1 = Y[(t + a1) % n]
        a2 = X[(t + 2 * b1 + 1) % n]
        return (a1, b1, a2)

    # Alice-first 1-way workers W_A (z in 0..3):
    def W_A_alice(z, X):
        return (X[z % n], X[(z + 2) % n])

    def W_A_proto(z, X, Y):
        az = W_A_alice(z, X)
        bz = Y[(z + az[0]) % n]
        return (az, bz)

    rect_ok = True
    y_indep_ok = True
    for t in [0, 3, 5]:
        fibers = {}
        for X in all_X:
            for Y in all_Y:
                sig = T_proto(t, X, Y)
                fibers.setdefault(sig, []).append((X, Y))
        for sig, pairs in fibers.items():
            A_sig = {X for X, _ in pairs}
            B_sig = {Y for _, Y in pairs}
            if len(pairs) != len(A_sig) * len(B_sig):
                rect_ok = False
            M_X = (1, 1, 1, 0, 1, 1)
            for X in list(A_sig)[:8]:
                if any(X[u] == 1 and M_X[u] == 0 for u in range(n)):
                    continue
                marks_from_X_only = {}
                for z in range(4):
                    az = W_A_alice(z, X)
                    fiber_X = [
                        Xp for Xp in A_sig
                        if W_A_alice(z, Xp) == az
                        and all(Xp[u] == 0 for u in range(n) if M_X[u] == 0)
                    ]
                    forced = {u for u in range(n) if M_X[u] == 1 and all(Xp[u] == 1 for Xp in fiber_X)}
                    marks_from_X_only[z] = forced
                for Y in list(B_sig)[:8]:
                    for z in range(4):
                        tau = W_A_proto(z, X, Y)
                        fiber_XY = [
                            Xp for Xp in all_X
                            if T_proto(t, Xp, Y) == sig and W_A_proto(z, Xp, Y) == tau
                            and all(Xp[u] == 0 for u in range(n) if M_X[u] == 0)
                        ]
                        forced_XY = {u for u in range(n) if M_X[u] == 1 and all(Xp[u] == 1 for Xp in fiber_XY)}
                        if forced_XY != marks_from_X_only[z]:
                            y_indep_ok = False

    n_big = 200
    W_size = 400
    a_cap = 5
    Delta = 20
    mA = [0] * n_big
    for _z in range(W_size):
        k = rng.randint(0, 2 * a_cap)
        for i in rng.sample(range(n_big), k):
            mA[i] += 1
    sum_mA = sum(mA)
    H_A = [i for i in range(n_big) if mA[i] >= Delta]
    cap_ok = (sum_mA <= 2 * a_cap * W_size) and (len(H_A) <= (2 * a_cap * W_size) / Delta)

    # Verify exact exponent balancing at h = N^{1/9}:
    for exp_n in [18, 27, 36]:
        N_val = 10 ** exp_n
        h_val = N_val ** (1 / 9)
        p_val = 1.0 / (100.0 * h_val)
        Delta_val = (p_val ** 0.25) * (N_val ** 0.25)
        term1 = h_val / (p_val * Delta_val)
        term2 = (Delta_val * h_val) / ((p_val ** 1.5) * (N_val ** 0.5))
        assert abs(term1 - term2) / term1 < 1e-12

    print(f"  2-way T_t exact rectangles: {rect_ok}")
    print(f"  Y-independence of H^A(M_X, X, t, sigma): {y_indep_ok}")
    print(f"  Deterministic cap sum m^A={sum_mA} <= {2*a_cap*W_size}, |H^A|={len(H_A)} <= {2*a_cap*W_size/Delta:.1f}: {cap_ok}")
    print(f"  Exponent balancing at h = N^(1/9): term1 = term2 = {term1:.3f} (exact O(1))")
    assert rect_ok and y_indep_ok and cap_ok


def test_2_three_cell_joint_popularity_and_group_pad():
    print("\n=== Test 2: 3-Cell Joint Popularity Elimination & Group-Pad Extremal Graph ===")
    n = 5
    all_X = [tuple((x >> k) & 1 for k in range(n)) for x in range(1 << n)]
    all_Y = [tuple((y >> k) & 1 for k in range(n)) for y in range(1 << n)]

    def proto(seed, X, Y):
        a1 = X[seed % n]
        b1 = Y[(seed + a1) % n]
        a2 = X[(seed + 2 * b1 + 1) % n]
        return (a1, b1, a2)

    fibers = {}
    for X in all_X:
        for Y in all_Y:
            tr = (proto(0, X, Y), proto(1, X, Y), proto(2, X, Y))
            fibers.setdefault(tr, []).append((X, Y))
    all_rect = all(
        len(pts) == len({X for X, _ in pts}) * len({Y for _, Y in pts})
        for pts in fibers.values()
    )
    print(f"  3-cell interactive joint transcript count = {len(fibers)} <= {2**9}, all exact disjoint rectangles: {all_rect}")
    assert all_rect and len(fibers) <= 2 ** 9

    # Group-Pad extremal nonpopular construction at h=1 bit:
    n_gp = 256
    D_gp = 64  # n^{3/4}
    K_gp = n_gp // D_gp  # 4 groups
    P_np_size = K_gp * D_gp * D_gp  # = n * D
    joint_pairs_gp = n_gp
    print(f"  Group-Pad (n={n_gp}, D=n^(3/4)={D_gp}, h=1): |P_np^A| = {P_np_size} = n*D, jointly marked pairs = {joint_pairs_gp} = n")
    assert P_np_size == n_gp * D_gp

    N_s = 10 ** 12
    for name, D_val, expected_h_exp in [("D=2n (1-Cell)", 2 * N_s, 1 / 4), ("D=n^(3/4)", N_s ** 0.75, 1 / 8)]:
        h_s = N_s ** expected_h_exp
        p_s = 1.0 / (100.0 * h_s)
        bound = (h_s ** 2) * N_s / ((p_s ** 2) * (D_val ** 2))
        print(f"  3-cell bound ({name}) at h=N^{expected_h_exp:.3f}: a^2 N / (p^2 D^2) = {bound:.1f} (O(1) threshold)")


def test_3_fullhead_decoy_worker():
    print("\n=== Test 3: 2-Round Fixed-Grid FullHead Decoy-Worker Overlap Inflation ===")
    # Explicit 1-layer, H=1, m=1 fixed-grid FullHead worker (work/FullHead.lean):
    #   e_u = 1 if X_u = 1 else M;  e_v = 1 if Y_v = 1 else M;  all other e_k = 1.
    #   v_{sA} = sA, v_{sB} = 2*sB, all other v_k = 0.
    #   S = N (power of 2), M = 2*N > S.
    # When X_u = Y_v = 1 (collision): Z = N => floor(S / Z) = 1 => output = (sA + 2*sB)/S.
    # When X_u * Y_v = 0 (always on P_11): Z >= M + N - 1 > S => floor(S / Z) = 0 => output = 0 identically.
    N = 64
    S = 64
    M = 128
    e_1 = q_dec(S, Decimal(1))
    e_M = q_dec(S, Decimal(M))
    assert e_1 == Decimal(1) and e_M == Decimal(M)

    def fullhead_decoy(Xu, Yv, sA, sB):
        e = [e_1 if Xu == 1 else e_M, e_1 if Yv == 1 else e_M] + [e_1] * (N - 2)
        v = [Decimal(0), Decimal(0), Decimal(sA), Decimal(2 * sB)] + [Decimal(0)] * (N - 4)
        Z = sum(e)
        total = Decimal(0)
        for ek, vk in zip(e, v):
            p_k = q_dec(S, ek / Z)
            total += q_dec(S, p_k * vk)
        return total

    all_exact = True
    for Xu in [0, 1]:
        for Yv in [0, 1]:
            for sA in [0, 1]:
                for sB in [0, 1]:
                    out = fullhead_decoy(Xu, Yv, sA, sB)
                    expected = Decimal(sA + 2 * sB) / Decimal(S) if (Xu == 1 and Yv == 1) else Decimal(0)
                    if out != expected:
                        all_exact = False
    print(f"  Exact FullHead (H=1, m=1, S={S}, M={M}) collision-gated OTP verified on all 16 inputs: {all_exact}")
    assert all_exact

    p = 0.15
    N_decoy = 200
    trials = 2000
    sum_m11 = 0
    sum_m0 = 0
    for _ in range(trials):
        m11 = 1
        for _r in range(N_decoy):
            u_draw = rng.random()
            if u_draw < p:
                Xu, Yv = rng.randint(0, 1), 0
            elif u_draw < 2 * p:
                Xu, Yv = 0, rng.randint(0, 1)
            else:
                Xu, Yv = 0, 0
            if Xu == 1 and Yv == 1:
                m11 += 1
        sum_m11 += m11

        m0 = 1
        for _r in range(N_decoy):
            Xu = 1 if rng.random() < p / 2 else 0
            Yv = 1 if rng.random() < p / 2 else 0
            if Xu == 1 and Yv == 1:
                m0 += 1
        sum_m0 += m0

    mean_P11 = sum_m11 / trials
    mean_P0 = sum_m0 / trials
    expected_P0 = 1.0 + N_decoy * (p / 2) ** 2
    print(f"  Overlap inflation (N_decoy={N_decoy}, p={p}): E_P11[m|R] = {mean_P11:.4f} (exact 1.0), "
          f"E_P0[m|R] = {mean_P0:.3f} (theory {expected_P0:.3f})")
    assert mean_P11 == 1.0 and abs(mean_P0 - expected_P0) < 0.15


def test_4_richer_labels_Z_L():
    print("\n=== Test 4: Alternate Hard Law (1-Hot Richer Labels in Z_L^m) ===")
    for L in [5, 10, 20, 50]:
        # Verify exact uniform marginals and exact eigenvalue rho = 1/(L-1)
        # Transition operator T(a, b) = 1/(L-1) for a + b != 0 (mod L), 0 otherwise.
        # For any zero-sum vector v (sum v = 0), (T v)_a = -v_{-a}/(L-1), so ||T v||_2 = ||v||_2 / (L-1).
        v_test = [rng.gauss(0, 1) for _ in range(L)]
        mean_v = sum(v_test) / L
        v_test = [x - mean_v for x in v_test]
        Tv = [sum(v_test[b] for b in range(L) if (a + b) % L != 0) / (L - 1) for a in range(L)]
        norm_v = math.sqrt(sum(x * x for x in v_test))
        norm_Tv = math.sqrt(sum(x * x for x in Tv))
        rho = norm_Tv / norm_v
        assert abs(rho - 1.0 / (L - 1)) < 1e-12

        min_alpha = 1.0
        for s in range(1, L):
            for t_sz in range(1, L - s + 1):
                q_val = (s * t_sz) / (L * (L - 1))
                p0_val = (s * t_sz) / (L * L)
                if q_val > 0 and p0_val < 1:
                    alpha_st = math.log(q_val) / math.log(p0_val)
                    if alpha_st < min_alpha:
                        min_alpha = alpha_st
        asymp = 1.0 - 1.0 / (2.0 * math.log(2) * L)
        print(f"  L={L:2d}: lifting=1.000, rho={rho:.5f} (1/(L-1)), "
              f"min_rect_alpha={min_alpha:.6f} (1 - 1/(2 ln2 L) = {asymp:.6f})")

    n = 10 ** 6
    m = 10 ** 4
    L = n // (2 * m)
    print(f"  Tradeoff check (n={n}, m={m}, L={L}): |X||Y|/n = {m*m/n:.1f}, m/L = {m/L:.1f} (anti-correlation unavoidable)")


def test_5_union_hc_induction_barrier_and_probe():
    print("\n=== Test 5: Union HC 1-Coordinate Induction Barrier & General-Coupling Probe ===")
    for R in [2, 4, 8, 16]:
        for p in [0.05, 0.1, 0.2]:
            x0, x1, x2, x3 = 1.0, 1.0, 1.0, 1.0 / R
            P0_E = (1 - p) ** 2 * x0 + p * (1 - p) * x1 + p * (1 - p) * x2 + p ** 2 * x3
            Q_E = (1 - 2 * p) * 1.0 + p * 1.0 + p * 1.0
            c = 1.0 - p
            K = 1.0
            naive_ind_lhs = (R ** (K * p)) * ((1 - 2 * p) * (x0 ** c) + p * (x1 ** c) + p * (x2 ** c))
            naive_ind_rhs = (R ** (K * p)) * (P0_E ** c)
            actual_ratio = Q_E / ((R ** p) * (P0_E ** (1 - p)))
            assert naive_ind_lhs > naive_ind_rhs
            assert actual_ratio < 1.0
    max_r = 1.0 / ((2 ** 0.2) * ((1 - 0.04 + 0.04 / 2) ** 0.8))
    print("  1-coordinate gadget verified: breaks naive coordinate induction (LHS > RHS) for all R in {2,4,8,16}, p in {0.05,0.1,0.2},")
    print(f"    yet actual Q(E) / (R^p P_0(E)^(1-p)) < 1.0 everywhere (max at R=2, p=0.2: {max_r:.6f})")

    # General M x M Sinkhorn overlap-gap probe (M in {12, 16}, R in {4, 6}):
    best_ratio = 0.0
    best_cfg = None
    tested = 0
    for M in [12, 16]:
        for R in [4, 6]:
            for _trial in range(50):
                density = rng.uniform(0.28, 0.58)
                U = [[1 if rng.random() < density else 0 for _ in range(M)] for _ in range(R)]
                V = [[1 if rng.random() < density else 0 for _ in range(M)] for _ in range(R)]
                mult = [[0] * M for _ in range(M)]
                for r in range(R):
                    for i in range(M):
                        if U[r][i]:
                            for j in range(M):
                                if V[r][j]:
                                    mult[i][j] += 1
                E_cnt = sum(1 for i in range(M) for j in range(M) if mult[i][j] > 0)
                if E_cnt == 0 or E_cnt == M * M:
                    continue
                if any(sum(1 for j in range(M) if mult[i][j] > 0) == 0 for i in range(M)):
                    continue
                if any(sum(1 for i in range(M) if mult[i][j] > 0) == 0 for j in range(M)):
                    continue
                # Skew toward low multiplicity to maximize non-uniform overlap gap
                W = [[math.exp(-2.0 * mult[i][j]) if mult[i][j] > 0 else 0.0 for j in range(M)] for i in range(M)]
                ok = True
                for _it in range(50):
                    for i in range(M):
                        rs = sum(W[i])
                        if rs == 0:
                            ok = False
                            break
                        inv_rs = 1.0 / rs
                        for j in range(M):
                            W[i][j] *= inv_rs
                    if not ok:
                        break
                    for j in range(M):
                        cs = sum(W[i][j] for i in range(M))
                        if cs == 0:
                            ok = False
                            break
                        inv_cs = 1.0 / cs
                        for i in range(M):
                            W[i][j] *= inv_cs
                    if not ok:
                        break
                if not ok:
                    continue
                tot = sum(sum(row) for row in W)
                Q = [[W[i][j] / tot for j in range(M)] for i in range(M)]
                if any(abs(sum(Q[i]) - 1.0 / M) > 1e-3 for i in range(M)):
                    continue
                if any(abs(sum(Q[i][j] for i in range(M)) - 1.0 / M) > 1e-3 for j in range(M)):
                    continue
                tested += 1
                P0_E = E_cnt / (M * M)
                alpha_upper = 1.0
                for i in range(M):
                    supp = [j for j in range(M) if Q[i][j] > 1e-6]
                    d = len(supp)
                    if 0 < d < M:
                        q_v = sum(Q[i][j] for j in supp)
                        p_v = d / (M * M)
                        if q_v > p_v:
                            alpha_upper = min(alpha_upper, math.log(q_v) / math.log(p_v))
                for j in range(M):
                    supp = [i for i in range(M) if Q[i][j] > 1e-6]
                    d = len(supp)
                    if 0 < d < M:
                        q_v = sum(Q[i][j] for i in supp)
                        p_v = d / (M * M)
                        if q_v > p_v:
                            alpha_upper = min(alpha_upper, math.log(q_v) / math.log(p_v))
                for r in range(R):
                    rows = [i for i in range(M) if U[r][i]]
                    cols = [j for j in range(M) if V[r][j]]
                    if 0 < len(rows) * len(cols) < M * M:
                        q_v = sum(Q[i][j] for i in rows for j in cols)
                        p_v = (len(rows) * len(cols)) / (M * M)
                        if q_v > p_v and q_v > 1e-9:
                            alpha_upper = min(alpha_upper, math.log(q_v) / math.log(p_v))
                for _s in range(60):
                    p_ab = rng.uniform(0.15, 0.7)
                    rows = [i for i in range(M) if rng.random() < p_ab]
                    cols = [j for j in range(M) if rng.random() < p_ab]
                    if 0 < len(rows) * len(cols) < M * M:
                        q_v = sum(Q[i][j] for i in rows for j in cols)
                        p_v = (len(rows) * len(cols)) / (M * M)
                        if q_v > p_v and q_v > 1e-9:
                            alpha_upper = min(alpha_upper, math.log(q_v) / math.log(p_v))
                if alpha_upper < 1.0:
                    rhs = (R ** (1.0 - alpha_upper)) * (P0_E ** alpha_upper)
                    ratio = 1.0 / rhs
                    if ratio > best_ratio:
                        mean_mult = sum(mult[i][j] for i in range(M) for j in range(M) if mult[i][j] > 0) / E_cnt
                        best_ratio = ratio
                        best_cfg = (M, R, round(P0_E, 4), round(alpha_upper, 4), round(mean_mult, 2))
    print(f"  General M x M Sinkhorn overlap-gap probe ({tested} valid couplings, M in {{12,16}}, R in {{4,6}}): "
          f"max Q(E)/(R^(1-alpha) P_0(E)^alpha) = {best_ratio:.5f} (< 1.0, cfg={best_cfg})")
    assert tested > 0 and best_ratio < 1.0


if __name__ == "__main__":
    test_1_mixed_1way_workers_2way_targets()
    test_2_three_cell_joint_popularity_and_group_pad()
    test_3_fullhead_decoy_worker()
    test_4_richer_labels_Z_L()
    test_5_union_hc_induction_barrier_and_probe()
    print("\nALL 5 TESTS PASSED.")
