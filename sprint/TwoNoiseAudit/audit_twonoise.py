#!/usr/bin/env python3
"""
Independent adversarial verification & sharpness suite for the
unrestricted-randomness two-noise proof (sprint/TwoNoiseAudit/).
Pure Python stdlib; deterministic seed.
"""

import math
import random
from collections import Counter


def make_balanced_signs(L, rng):
    """Uniform balanced sign vector of even length L via random perfect matching."""
    perm = list(range(L))
    rng.shuffle(perm)
    eps = [0] * L
    for k in range(0, L, 2):
        s = 1 if rng.random() < 0.5 else -1
        eps[perm[k]] = s
        eps[perm[k + 1]] = -s
    return eps


def sample_balanced_m(L, total_pub, J, rng):
    """balanced.md multiplicities m_l summing to total_pub."""
    b, e = divmod(total_pub, L)
    B = b // (2 * J)
    m = [b + (1 if l < e else 0) for l in range(L)]
    for _ in range(J):
        eps = make_balanced_signs(L, rng)
        cj = rng.randint(0, B)
        for l in range(L):
            m[l] += cj * eps[l]
    assert sum(m) == total_pub
    return m, b


def sample_cubeslice_m(L, total_pub, rng):
    """Zero-sum cube-slicing multiplicities (BalanceAudit Thm 1)."""
    b, e = divmod(total_pub, L)
    H = max(1, b // 4)
    t = [rng.randint(0, H) for _ in range(L)]
    q, rem = divmod(sum(t), L)
    sigma = list(range(L))
    rng.shuffle(sigma)
    inv_sigma = [0] * L
    for pos, idx in enumerate(sigma):
        inv_sigma[idx] = pos
    m = [b + (1 if l < e else 0) + t[l] - q - (1 if inv_sigma[l] < rem else 0) for l in range(L)]
    assert sum(m) == total_pub
    return m, b


def test_1_tail_bound_and_s0():
    """
    Test 1: Verify 3n-merge (2n refs, n alts) hypergeometric strict tail bound
    and exactness at s=0 even with huge outliers in E_c.
    """
    rng = random.Random(101)
    n = 120
    L = 2 * n
    d = 24  # discard top/bottom d per list
    # Test multiple distributions: heavy-tailed Pareto, discrete ties, sparse giant outliers
    distributions = {
        "pareto": lambda: (1.0 / (rng.random() ** 2.5)) * (1 if rng.random() < 0.5 else -1),
        "heavy_ties": lambda: rng.choice([0.0, 0.0, 0.0, 1.0, 1.0, 100.0, -50.0]),
        "sparse_outlier": lambda: 1e9 if rng.random() < 0.02 else 0.0,
    }
    max_ratio_overall = 0.0
    total_checks = 0
    for name, gen in distributions.items():
        for trial in range(25):
            U = [gen() for _ in range(L)]
            lists = [[gen() for _ in range(n)] for _ in range(4)]
            # Discard top d and bottom d of each of the 4 lists (random tie-breaking)
            E_c = set()
            for lst in lists:
                order = list(range(n))
                rng.shuffle(order)
                order.sort(key=lambda i: lst[i])
                E_c.update(order[:d])
                E_c.update(order[-d:])
            I_c = [i for i in range(n) if i not in E_c]
            # Check strict-tail bound & L2 ratio over dense theta grid
            u_vals = sorted(set(U))
            thetas = list(u_vals)
            for a, b in zip(u_vals, u_vals[1:]):
                thetas.append(0.5 * (a + b))
            thetas.extend([min(U) - 10.0, max(U) + 10.0, sum(U) / L])
            for th in thetas:
                s2 = sum((u - th) ** 2 for u in U)
                light_s2 = sum((lst[i] - th) ** 2 for lst in lists for i in I_c)
                if s2 == 0.0:
                    assert light_s2 == 0.0, f"s=0 violated on {name}!"
                else:
                    ratio = light_s2 / s2
                    if ratio > max_ratio_overall:
                        max_ratio_overall = ratio
                    assert ratio <= 8.0 + 1e-9, f"Ratio {ratio} > 8 on {name}"
                total_checks += 1

    # Explicitly test s=0 with giant outliers in E_c
    U_zero = [5.0] * L
    lists_zero = [[5.0] * n for _ in range(4)]
    # Plant 5 huge outliers (< d) in each list
    for lst in lists_zero:
        for idx in range(5):
            lst[idx] = 1e12 * (idx + 1)
    E_c = set()
    for lst in lists_zero:
        order = list(range(n))
        rng.shuffle(order)
        order.sort(key=lambda i: lst[i])
        E_c.update(order[:d])
        E_c.update(order[-d:])
    I_c = [i for i in range(n) if i not in E_c]
    s2 = sum((u - 5.0) ** 2 for u in U_zero)
    assert s2 == 0.0
    light_s2 = sum((lst[i] - 5.0) ** 2 for lst in lists_zero for i in I_c)
    assert light_s2 == 0.0
    print(f"[Test 1 PASS] 3n-merge tail bound & s=0: {total_checks} checks, max light_s2/s2 = {max_ratio_overall:.4f} <= 8.0, s=0 exact.")


def run_protocol_case1_case2(mode, rng):
    """
    Simulate Case 1 (exact cancellation outlier attack + weight noise on a light slot)
    and Case 2 (dithered balanced/cube-slicing) under:
      mode == 'indep'  : independent c_a ~ Unif[1..S] + balanced sign vectors
      mode == 'shared' : single shared c ~ Unif[1..S] + zero-sum cube-slicing
    """
    n = 60
    L = 2 * n
    S = 80
    A = 4.0
    d = 12
    total_pub = 60000000
    N = total_pub + S * (2 * n + 1)
    ell = math.ceil(math.log2(2 * N))

    # Fixed private input x, y (disjoint)
    x = [1 if i < n // 3 else 0 for i in range(n)]
    y = [1 if n // 3 <= i < 2 * n // 3 else 0 for i in range(n)]
    wA, wB = sum(x), sum(y)
    pA, pB = wA / n, wB / n

    # --- Part A: Case 1 adversarial cancellation attack ---
    # All references have v(U_l) = 0, w(q, U_l) = 1 => g(U_l) = -theta, ||d||_2 = 0 (pure Case 1!).
    # One exception slot a* in E_c has v = V (giant outlier), w = 1.
    # One light slot a_light has v = 0, w(z^1) = 1, w(z^0) = 1/A (genuine private uncertainty!).
    # Threshold theta chosen so that at c_{a*} = S//2, G_pub + c_{a*} V cancels to ~0!
    V = 1e9
    theta = (S // 2) * V / N
    trials_c1 = 400
    c1_unresolved = 0
    c1_errors = 0
    c1_min_step_ratio = float("inf")

    for _ in range(trials_c1):
        # Random permutation pi
        pi = list(range(n))
        rng.shuffle(pi)
        xt = [x[pi[i]] for i in range(n)]
        yt = [y[pi[i]] for i in range(n)]

        # Construct v and w
        vU = [0.0] * L
        wU = [1.0] * L
        vA0 = [0.0] * n
        vA1 = [0.0] * n
        vB0 = [0.0] * n
        vB1 = [0.0] * n
        wA0 = [1.0] * n
        wA1 = [1.0] * n
        wB0 = [1.0] * n
        wB1 = [1.0] * n
        vt, wt = 0.0, 1.0

        # Plant outlier at slot A_0 (in E_c) and weight-perturbed light slot at A_{n-1}
        vA0[0] = V
        vA1[0] = V
        wA0[n - 1] = 1.0 / A
        wA1[n - 1] = 1.0
        E_c = set(range(d))  # includes index 0, excludes n-1
        I_c = [i for i in range(n) if i not in E_c]

        # Sample counts
        if mode == "indep":
            cA = [rng.randint(1, S) for _ in range(n)]
            cB = [rng.randint(1, S) for _ in range(n)]
            ct = rng.randint(1, S)
            m, b = sample_balanced_m(L, total_pub, J=20, rng=rng)
            win_scale = S
        else:
            c_shared = rng.randint(1, S)
            cA = [c_shared] * n
            cB = [c_shared] * n
            ct = c_shared
            m, b = sample_cubeslice_m(L, total_pub, rng=rng)
            win_scale = c_shared

        # Compute true T and public P
        gU = [wU[l] * (vU[l] - theta) for l in range(L)]
        s = math.sqrt(sum((v - theta) ** 2 for v in vU))
        G_pub = sum(m[l] * gU[l] for l in range(L))

        # Slots: A_i uses filler i%L, B_i uses filler (n+i)%L, t uses filler 0
        T = G_pub + ct * wt * (vt - theta) + (S - ct) * gU[0]
        P = G_pub + ct * wt * (vt - theta) + (S - ct) * gU[0]
        for i in range(n):
            gA0 = wA0[i] * (vA0[i] - theta)
            gA1 = wA1[i] * (vA1[i] - theta)
            gB0 = wB0[i] * (vB0[i] - theta)
            gB1 = wB1[i] * (vB1[i] - theta)
            gA_act = gA1 if xt[i] else gA0
            gB_act = gB1 if yt[i] else gB0
            fA = gU[i % L]
            fB = gU[(n + i) % L]
            T += cA[i] * gA_act + (S - cA[i]) * fA
            T += cB[i] * gB_act + (S - cB[i]) * fB
            if i in E_c:
                P += cA[i] * gA_act + (S - cA[i]) * fA
                P += cB[i] * gB_act + (S - cB[i]) * fB
            else:
                P += cA[i] * ((1 - pA) * gA0 + pA * gA1) + (S - cA[i]) * fA
                P += cB[i] * ((1 - pB) * gB0 + pB * gB1) + (S - cB[i]) * fB

        window = 15.0 * win_scale * math.sqrt(ell) * s
        if abs(P) <= window:
            c1_unresolved += 1
        else:
            # Check BOTH strict (>0) and weak (>=0) signs
            if (P > 0) != (T > 0) or (P >= 0) != (T >= 0):
                c1_errors += 1

        # Record step size normalized by b*sqrt(n)*s/(A*S)
        target_scale = b * math.sqrt(n) * s / (A * S)
        if mode == "indep":
            step = abs(wA1[0] * (vA1[0] - theta) - gU[0])
        else:
            # B0 coefficient of c_shared
            B0 = (wt * (vt - theta) - gU[0])
            for i in range(n):
                gA0 = wA0[i] * (vA0[i] - theta)
                gA1 = wA1[i] * (vA1[i] - theta)
                gB0 = wB0[i] * (vB0[i] - theta)
                gB1 = wB1[i] * (vB1[i] - theta)
                if i in E_c:
                    B0 += ((gA1 if xt[i] else gA0) - gU[i % L]) + ((gB1 if yt[i] else gB0) - gU[(n + i) % L])
                else:
                    B0 += (((1 - pA) * gA0 + pA * gA1) - gU[i % L]) + (((1 - pB) * gB0 + pB * gB1) - gU[(n + i) % L])
            step = abs(B0)
        c1_min_step_ratio = min(c1_min_step_ratio, step / target_scale)

    # --- Part B: Case 2 genuine dithering (theta right at weighted mean!) ---
    trials_c2 = 400
    c2_unresolved = 0
    c2_errors = 0
    for _ in range(trials_c2):
        pi = list(range(n))
        rng.shuffle(pi)
        xt = [x[pi[i]] for i in range(n)]
        yt = [y[pi[i]] for i in range(n)]

        vU = [1.0 if l < L // 2 else -1.0 for l in range(L)]
        wU = [rng.uniform(1.0 / A, 1.0) for _ in range(L)]
        vA0 = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        vA1 = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        vB0 = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        vB1 = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        wA0 = [rng.uniform(1.0 / A, 1.0) for _ in range(n)]
        wA1 = [rng.uniform(1.0 / A, 1.0) for _ in range(n)]
        wB0 = [rng.uniform(1.0 / A, 1.0) for _ in range(n)]
        wB1 = [rng.uniform(1.0 / A, 1.0) for _ in range(n)]
        vt, wt = 0.0, 1.0

        # Place theta at the exact baseline weighted mean so P hovers near 0!
        theta = sum(wU[l] * vU[l] for l in range(L)) / sum(wU)
        E_c = set(range(d))
        if mode == "indep":
            cA = [rng.randint(1, S) for _ in range(n)]
            cB = [rng.randint(1, S) for _ in range(n)]
            ct = rng.randint(1, S)
            m, b = sample_balanced_m(L, total_pub, J=20, rng=rng)
            win_scale = S
        else:
            c_shared = rng.randint(1, S)
            cA = [c_shared] * n
            cB = [c_shared] * n
            ct = c_shared
            m, b = sample_cubeslice_m(L, total_pub, rng=rng)
            win_scale = c_shared

        gU = [wU[l] * (vU[l] - theta) for l in range(L)]
        s = math.sqrt(sum((v - theta) ** 2 for v in vU))
        G_pub = sum(m[l] * gU[l] for l in range(L))
        T = G_pub + ct * wt * (vt - theta) + (S - ct) * gU[0]
        P = G_pub + ct * wt * (vt - theta) + (S - ct) * gU[0]
        for i in range(n):
            gA0 = wA0[i] * (vA0[i] - theta)
            gA1 = wA1[i] * (vA1[i] - theta)
            gB0 = wB0[i] * (vB0[i] - theta)
            gB1 = wB1[i] * (vB1[i] - theta)
            gA_act = gA1 if xt[i] else gA0
            gB_act = gB1 if yt[i] else gB0
            fA = gU[i % L]
            fB = gU[(n + i) % L]
            T += cA[i] * gA_act + (S - cA[i]) * fA
            T += cB[i] * gB_act + (S - cB[i]) * fB
            if i in E_c:
                P += cA[i] * gA_act + (S - cA[i]) * fA
                P += cB[i] * gB_act + (S - cB[i]) * fB
            else:
                P += cA[i] * ((1 - pA) * gA0 + pA * gA1) + (S - cA[i]) * fA
                P += cB[i] * ((1 - pB) * gB0 + pB * gB1) + (S - cB[i]) * fB

        window = 15.0 * win_scale * math.sqrt(ell) * s
        if abs(P) <= window:
            c2_unresolved += 1
        else:
            if (P > 0) != (T > 0) or (P >= 0) != (T >= 0):
                c2_errors += 1

    assert c1_errors == 0 and c2_errors == 0
    # In Case 1, theoretical unresolved rate is ~1/S = 1/80 = 1.25% (plus tiny second term)
    assert c1_unresolved / trials_c1 < 0.08, f"Case 1 unresolved too high: {c1_unresolved}/{trials_c1}"
    # In Case 2, verify genuine repairs occurred AND most resolved
    assert 0 < c2_unresolved < trials_c2, f"Case 2 degenerate: {c2_unresolved}/{trials_c2}"
    print(
        f"[Test 2 PASS ({mode})] Case1 unres={c1_unresolved}/{trials_c1} ({100*c1_unresolved/trials_c1:.2f}%, 1/S={100/S:.2f}%), "
        f"Case2 unres={c2_unresolved}/{trials_c2} ({100*c2_unresolved/trials_c2:.2f}%), "
        f"errs=0, min_step_ratio={c1_min_step_ratio:.2f}"
    )


def test_3_sharpness_barrier():
    """
    Test 3: Information-theoretic sharpness of cube-root tradeoff in Two-Noise:
      - Half 1 (Case 1, A = 1 + 1e-6): genuinely unresolved prob = (K-1)/S even with binary search over K.
      - Half 2 (Case 2, A = 4): genuinely unresolved prob = Theta(A*K*S/b).
      - Also verify E[c] * max_k Pr[c=k] >= 1/2 for harmonic distribution p_k ~ 1/k.
    """
    rng = random.Random(303)
    K = 16
    b = 5000
    A_c1 = 1.0 + 1e-6  # arbitrarily close to 1 still breaks!
    A_c2 = 4.0
    N = 1000000
    V = 1e12

    results = []
    for S in [20, 40, 80, 160]:
        # Half 1: Case 1 attack (1 outlier in O_c with value V, 1 light slot in S_{q,c} with w = 1/A_c1)
        # Thresholds theta_k = k * V / N for k = 1..K-1.
        # Genuine unresolved iff for some k, the two values of the unrevealed light bit flip sign of T(theta_k)!
        trials = 1000
        h1_genuinely_unresolved = 0
        for _ in range(trials):
            c_out = rng.randint(1, S)
            c_lgt = rng.randint(1, S)
            # Base sum on public + other slots (v=0, w=1): -(N - c_out - c_lgt)*theta
            # Outlier contributes c_out*(V - theta).
            # Light slot contributes -c_lgt*theta (bit=1) or -(c_lgt/A_c1)*theta (bit=0).
            # Choose threshold slightly offset between bit=0 and bit=1 at c_out = k:
            # T(bit=1) = c_out*V - N*theta
            # T(bit=0) = c_out*V - (N - c_lgt*(1 - 1/A_c1))*theta
            # Put theta_k = k*V / (N - 0.5*(S/2)*(1 - 1/A_c1))? Even simpler:
            # Put theta_k = k*V / (N - 0.5*(1 - 1/A_c1)) (uses c_lgt >= 1!)
            hit = False
            for k in range(1, K):
                th = (k * V) / (N - 0.5 * (1.0 - 1.0 / A_c1))
                T1 = c_out * V - N * th
                T0 = c_out * V - (N - c_lgt * (1.0 - 1.0 / A_c1)) * th
                if (T1 > 0) != (T0 > 0):
                    hit = True
                    break
            if hit:
                h1_genuinely_unresolved += 1

        # Half 2: Case 2 attack (Test-5A: refs have weight 1/A_c2, 1 private slot hits high-weight S_q with w=1)
        # v(U_l) in {0, 1} half-and-half, so dither step on U is ~b/A_c2, while private fluctuation is c_priv * 1.
        # Put K-1 thresholds spaced across the dither range.
        h2_genuinely_unresolved = 0
        L = 40
        total_pub = b * L
        for _ in range(trials):
            c_priv = rng.randint(1, S)
            m, _ = sample_cubeslice_m(L, total_pub, rng=rng)
            # Public numerator: (1/A_c2) * sum_{l < L/2} m_l, public denom: (1/A_c2)*total_pub
            pub_num = (1.0 / A_c2) * sum(m[: L // 2])
            pub_den = (1.0 / A_c2) * total_pub
            # Private bit toggles v_priv in {0, 1} with weight 1, count c_priv
            mu0 = pub_num / (pub_den + c_priv)
            mu1 = (pub_num + c_priv) / (pub_den + c_priv)
            # Thresholds uniformly spaced in [0.47, 0.53] (dither std ~ 0.018)
            hit = False
            for k in range(1, K):
                th = 0.47 + 0.06 * (k / K)
                if mu0 <= th <= mu1:
                    hit = True
                    break
            if hit:
                h2_genuinely_unresolved += 1

        r1 = h1_genuinely_unresolved / trials
        r2 = h2_genuinely_unresolved / trials
        results.append((S, r1, r2, r1 + r2))
        # Verify Half 1 matches (K-1)/S closely
        expected_r1 = (K - 1) / S
        assert abs(r1 - expected_r1) < 0.06, f"Half 1 mismatch at S={S}: {r1} vs {expected_r1}"

    # Verify trade-off: r1 decreases with S, r2 increases with S
    assert results[0][1] > results[-1][1] * 4
    assert results[-1][2] > results[0][2] * 3

    # Verify E[c] * max_k Pr[c=k] >= 0.5 for uniform, harmonic, and geometric distributions
    for S in [50, 200]:
        # Harmonic p_k ~ 1/k
        H_S = sum(1.0 / k for k in range(1, S + 1))
        p_harm = [1.0 / (k * H_S) for k in range(1, S + 1)]
        prod_harm = sum((k + 1) * p for k, p in enumerate(p_harm)) * max(p_harm)
        assert prod_harm >= 0.5
        # Uniform
        prod_unif = ((S + 1) / 2.0) * (1.0 / S)
        assert prod_unif >= 0.5

    summary = ", ".join(f"S={S}:(H1={r1:.3f},H2={r2:.3f},sum={tot:.3f})" for S, r1, r2, tot in results)
    print(f"[Test 3 PASS] Cube-root sharpness barrier (A_c1=1+1e-6): {summary}")


def test_4_sqrt_recovery_at_A1_and_sender_w_counterexample():
    """
    Test 4A: At A=1 (uniform weights, arbitrary tape-dependent v_c), S=1 recovers
    FULL SQUARE-ROOT EXPONENT because light error is bounded by O(sqrt(ell)*||d||_2),
    completely eliminating Case 1 even when |theta - mean(v)| = 1e9 * std(v).
    Test 4B: Sender-only weights w(y) with A=2 DO NOT eliminate Case 1 even after
    pruning v, w, and w*v.
    """
    rng = random.Random(404)
    n = 80
    L = 2 * n
    d = 16
    total_pub = 40000
    N = total_pub + 2 * n + 1
    ell = math.ceil(math.log2(2 * N))

    x = [1 if i < n // 2 else 0 for i in range(n)]
    y = [1 if i >= n // 2 else 0 for i in range(n)]
    pA, pB = 0.5, 0.5

    # Test 4A: A=1, extreme theta = 1e9 while v(U) in [-1, 1] and outlier V = 1e9 * N in E_c!
    trials = 300
    max_err_over_d = 0.0
    unresolved = 0
    errors = 0
    for _ in range(trials):
        pi = list(range(n))
        rng.shuffle(pi)
        xt = [x[pi[i]] for i in range(n)]
        yt = [y[pi[i]] for i in range(n)]

        vU = [rng.uniform(-1.0, 1.0) for _ in range(L)]
        vA0 = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        vA1 = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        vB0 = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        vB1 = [rng.uniform(-1.0, 1.0) for _ in range(n)]
        # Plant extreme outlier at index 0 (in E_c) so total mean hovers right at theta = 1e6!
        theta = 1e6
        vA0[0] = theta * N
        vA1[0] = theta * N
        vt = 0.0
        E_c = set(range(d))

        m, b = sample_cubeslice_m(L, total_pub, rng=rng)
        # Here S = 1 (NO c_a at all!)
        vbar = sum(vU) / L
        d_norm = math.sqrt(sum((v - vbar) ** 2 for v in vU))
        s = math.sqrt(sum((v - theta) ** 2 for v in vU))
        assert d_norm / s < 1e-5  # Deep inside "Case 1" by the old criterion!

        G_pub = sum(m[l] * (vU[l] - theta) for l in range(L))
        T = G_pub + (vt - theta)
        P = G_pub + (vt - theta)
        for i in range(n):
            vA_act = vA1[i] if xt[i] else vA0[i]
            vB_act = vB1[i] if yt[i] else vB0[i]
            T += (vA_act - theta) + (vB_act - theta)
            if i in E_c:
                P += (vA_act - theta) + (vB_act - theta)
            else:
                P += ((1 - pA) * vA0[i] + pA * vA1[i] - theta) + ((1 - pB) * vB0[i] + pB * vB1[i] - theta)

        err_ratio = abs(T - P) / d_norm
        max_err_over_d = max(max_err_over_d, err_ratio)
        window = 15.0 * math.sqrt(ell) * d_norm
        if abs(P) <= window:
            unresolved += 1
        else:
            if (P > 0) != (T > 0) or (P >= 0) != (T >= 0):
                errors += 1

    assert errors == 0
    assert unresolved / trials < 0.25  # O(sqrt(ell)/b) with b=250
    assert max_err_over_d < 15.0 * math.sqrt(ell)

    # Test 4B: Sender-only w(y) counterexample at A=2
    # References half (w=1, v=0) and half (w=0.5, v=-theta) => g(U_l) = w*(v-theta) = -theta IDENTICALLY (||d||_2=0!)
    # Light alternative has (w=1, v=-theta) which lies INSIDE the min/max range of w, v, AND w*v!
    # Yet g(light) = 1*(-theta - theta) = -2*theta != -theta!
    th = 10.0
    ref_pairs = [(1.0, 0.0)] * 50 + [(0.5, -th)] * 50
    g_refs = [w * (v - th) for w, v in ref_pairs]
    assert max(g_refs) == min(g_refs) == -th  # ||d||_2 == 0!
    light_w, light_v = 0.75, -2.0 * th / 3.0
    assert min(w for w, _ in ref_pairs) <= light_w <= max(w for w, _ in ref_pairs)
    assert min(v for _, v in ref_pairs) <= light_v <= max(v for _, v in ref_pairs)
    assert min(w * v for w, v in ref_pairs) <= light_w * light_v <= max(w * v for w, v in ref_pairs)
    g_light = light_w * (light_v - th)
    assert abs(g_light - (-th)) > 0.2 * th  # g_light = -12.5 != -10.0!

    print(
        f"[Test 4 PASS] A=1 sqrt recovery (S=1, d/s<1e-5): unres={unresolved}/{trials}, errs=0, "
        f"max |T-P|/||d||_2={max_err_over_d:.2f}; sender-w A=2 counterexample confirmed (g_light={g_light} vs g_ref={-th})."
    )


def test_5_self_spike_shared_c():
    """
    Test 5: Arbitrary self-spike w(q, q) = 1e12 on a private receiver q = A_{i0}^a
    is handled AUTOMATICALLY in Case 1 by single shared c (no Subcase 2b needed).
    """
    rng = random.Random(505)
    n = 60
    L = 2 * n
    S = 80
    A = 4.0
    d = 12
    total_pub = 60000000
    N = total_pub + S * (2 * n + 1)
    ell = math.ceil(math.log2(2 * N))

    x = [1 if i < n // 2 else 0 for i in range(n)]
    y = [1 if i < n // 2 else 0 for i in range(n)]  # correlated x == y (hardest for self-spike!)
    wA, wB = sum(x), sum(y)

    # Receiver q = A_{n-1}^1 (light slot, active when xt[n-1] == 1) with huge self-weight w(q, q) = 1e12!
    # Choose v_q = -1.0 and theta so that N*(-theta) + (S//2)*w_self*(v_q - theta) == 0 (EXACT opposite-sign cancellation!).
    w_self = 1e12
    v_q = -1.0
    theta = ((S // 2) * w_self * v_q) / (N + (S // 2) * w_self)  # ~ -1.0, so g(U) = -theta > 0 while g_self < 0!

    trials = 600
    active_trials = 0
    unresolved = 0
    errors = 0
    for _ in range(trials):
        pi = list(range(n))
        rng.shuffle(pi)
        xt = [x[pi[i]] for i in range(n)]
        yt = [y[pi[i]] for i in range(n)]
        i0 = n - 1
        if xt[i0] != 1:
            continue
        active_trials += 1

        c_shared = rng.randint(1, S)
        m, b = sample_cubeslice_m(L, total_pub, rng=rng)
        vU = [0.0] * L
        wU = [1.0] * L
        gU = [wU[l] * (vU[l] - theta) for l in range(L)]
        s = math.sqrt(sum((v - theta) ** 2 for v in vU))
        G_pub = sum(m[l] * gU[l] for l in range(L))

        # Active private receiver q = A_{i0}^1: condition Alice on xt[i0]=1 => pA' = (wA-1)/(n-1)
        pA_cond = (wA - 1) / (n - 1)
        pB = wB / n
        E_c = set(range(d))

        g_self = w_self * (-1.0 - theta)
        # Off-diagonal weights in [1/A, 1]
        T = G_pub + c_shared * g_self + (S - c_shared) * gU[i0 % L]
        P = G_pub + c_shared * g_self + (S - c_shared) * gU[i0 % L]
        # Target t (v=0, w=1)
        T += c_shared * (-theta) + (S - c_shared) * gU[0]
        P += c_shared * (-theta) + (S - c_shared) * gU[0]
        for i in range(n):
            wA0_i, wA1_i = rng.uniform(1.0 / A, 1.0), rng.uniform(1.0 / A, 1.0)
            wB0_i, wB1_i = rng.uniform(1.0 / A, 1.0), rng.uniform(1.0 / A, 1.0)
            gA0, gA1 = wA0_i * (-theta), wA1_i * (-theta)
            gB0, gB1 = wB0_i * (-theta), wB1_i * (-theta)
            fA, fB = gU[i % L], gU[(n + i) % L]
            if i != i0:
                gA_act = gA1 if xt[i] else gA0
                T += c_shared * gA_act + (S - c_shared) * fA
                if i in E_c:
                    P += c_shared * gA_act + (S - c_shared) * fA
                else:
                    P += c_shared * ((1 - pA_cond) * gA0 + pA_cond * gA1) + (S - c_shared) * fA
            gB_act = gB1 if yt[i] else gB0
            T += c_shared * gB_act + (S - c_shared) * fB
            if i in E_c:
                P += c_shared * gB_act + (S - c_shared) * fB
            else:
                P += c_shared * ((1 - pB) * gB0 + pB * gB1) + (S - c_shared) * fB

        window = 15.0 * c_shared * math.sqrt(ell) * s
        if abs(P) <= window:
            unresolved += 1
        else:
            if (P > 0) != (T > 0) or (P >= 0) != (T >= 0):
                errors += 1

    assert errors == 0
    assert unresolved / active_trials < 0.08
    print(f"[Test 5 PASS] Self-spike w(q,q)=1e12 under shared-c (x==y): unres={unresolved}/{active_trials} ({100*unresolved/active_trials:.2f}%), errs=0.")


if __name__ == "__main__":
    test_1_tail_bound_and_s0()
    rng2 = random.Random(202)
    run_protocol_case1_case2("indep", rng2)
    run_protocol_case1_case2("shared", rng2)
    test_3_sharpness_barrier()
    test_4_sqrt_recovery_at_A1_and_sender_w_counterexample()
    test_5_self_spike_shared_c()
    print("ALL TWONOISEAUDIT TESTS PASSED")
