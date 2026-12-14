"""
Verification and real-adversary benchmark for sprint/C14 (pure Python):
Planted-pair XOR assertion ||Pi_* (Q - P)^{otimes k}||_1 <= (C_k (h + log N) / n)^k,
anonymous alignment / one-pool finite difference Delta^k Q,
exact Hoeffding identity, k=2 proof inequalities, and real interactive adversaries.
"""

import itertools
import math
import random


def phi(x):
    """KL kernel x*log(x) - x + 1."""
    if x <= 0.0:
        return 1.0
    return x * math.log(x) - x + 1.0


def linspace(a, b, num):
    if num <= 1:
        return [a]
    step = (b - a) / (num - 1)
    return [a + i * step for i in range(num)]


def geomspace(a, b, num):
    la, lb = math.log(a), math.log(b)
    return [math.exp(v) for v in linspace(la, lb, num)]


def test_analytic_inequalities():
    print("=== 1. Analytic Inequalities for k=2 Proof & k-Dependence ===")
    # Check (1 - x)_+^2 <= 2 * phi(x) for x in [0, 1)
    max_ratio_neg = max(((1.0 - x) ** 2) / phi(x) for x in linspace(0.0, 0.9999, 5000))
    assert max_ratio_neg <= 2.0 + 1e-9, f"Failed: {max_ratio_neg}"

    # Check a1^2 * (x - 1)_+^2 <= 28 * a1 * phi(x) for all a1 in (0, 2], x >= 1, a1*x <= 7
    max_const = 0.0
    a1_grid = geomspace(1e-4, 1.0, 120) + linspace(1.0, 2.0, 60)
    for a1 in a1_grid:
        xmax = 7.0 / a1
        x_grid = linspace(1.0001, min(xmax, 20.0), 150) + geomspace(1.0001, xmax, 100)
        for x in x_grid:
            if a1 * x <= 7.0 + 1e-12:
                val = (a1 ** 2) * ((x - 1.0) ** 2) / (a1 * phi(x))
                if val > max_const:
                    max_const = val
    assert max_const <= 28.0, f"Failed: {max_const}"

    # Check r(z1) bound for E = {a1 <= 2, a2 <= 2, beta_A > 4}:
    for a1 in geomspace(1e-6, 0.4999, 400):
        p_val = phi(3.0 / a1)
        assert p_val >= (3.0 / a1) * math.log(1.0 / a1)
        assert p_val >= 4.0

    # Check improved b = 5*k threshold: (1 + 1/(5k))^k - 1 < 1/4 for all k >= 1
    for k in range(1, 200):
        err = (1.0 + 1.0 / (5.0 * k)) ** k - 1.0
        assert err < 0.25, f"Failed at k={k}: {err}"

    # Check optimal Holder exponent ratio: (k/r)^(r/2) <= exp(k/(2e))
    for k in range(2, 50):
        for r in range(1, k):
            lhs = (k / r) ** (r / 2.0)
            rhs = math.exp(k / (2.0 * math.e))
            assert lhs <= rhs + 1e-12

    print(f"  max (1-x)^2/phi(x) on [0,1)       = {max_ratio_neg:.6f} (<= 2)")
    print(f"  max a1(x-1)^2/phi(x) (a1*x <= 7)  = {max_const:.6f} (<= 28)")
    print(f"  sup_k ((1+1/(5k))^k - 1)          = {math.exp(0.2) - 1:.6f} (< 0.25)")
    print("  All analytic inequalities PASSED.")


def hoeffding_beta_dict(arr_dict, M, k):
    """arr_dict maps tuple z in [M]^k -> float. Return Hoeffding full-centered component dict."""
    # Precompute all marginals indexed by subset S of range(k)
    margs = {}
    for r in range(k + 1):
        for S in itertools.combinations(range(k), r):
            sums = {}
            denom = M ** (k - r)
            for z, val in arr_dict.items():
                key = tuple(z[i] for i in S)
                sums[key] = sums.get(key, 0.0) + val
            margs[S] = {key: v / denom for key, v in sums.items()}
    out = {}
    for z in arr_dict:
        tot = 0.0
        for r in range(k + 1):
            sign = (-1) ** (k - r)
            for S in itertools.combinations(range(k), r):
                key = tuple(z[i] for i in S)
                tot += sign * margs[S][key]
        out[z] = tot
    return out


def exact_hoeffding_check_labeled(M=3, n=2, k=2):
    """Exact enumeration verifying (Q-P)^{otimes k}(A x B) / P^{otimes k}(A x B) = int beta_A beta_B."""
    print(f"\n=== 2. Exact Enumeration Check: Labeled k={k}, n={n}, M={M} ===")
    rng = random.Random(100 + k)
    group_states = list(itertools.product(range(M), repeat=n))
    all_X = list(itertools.product(group_states, repeat=k))

    A_list = [X for X in all_X if rng.random() < 0.43]
    B_list = [X for X in all_X if rng.random() < 0.37]

    def posterior_a(states):
        cnt = {z: 0.0 for z in itertools.product(range(M), repeat=k)}
        js_all = list(itertools.product(range(n), repeat=k))
        for X in states:
            for js in js_all:
                z = tuple(X[g][js[g]] for g in range(k))
                cnt[z] += 1.0
        scale = (M ** k) / (len(states) * (n ** k))
        return {z: v * scale for z, v in cnt.items()}

    a = posterior_a(A_list)
    b = posterior_a(B_list)
    beta_A = hoeffding_beta_dict(a, M, k)
    beta_B = hoeffding_beta_dict(b, M, k)
    rhs = sum(beta_A[z] * beta_B[z] for z in beta_A) / (M ** k)

    # Direct computation of (Q - P)^{otimes k}(A x B) / P(A x B)
    lhs = 0.0
    for r in range(k + 1):
        sign = (-1) ** (k - r)
        for S in itertools.combinations(range(k), r):
            total = 0.0
            for X in A_list:
                for Y in B_list:
                    lr = 1.0
                    for g in S:
                        matches = sum(1 for x in X[g] for y in Y[g] if x == y)
                        lr *= (M / (n * n)) * matches
                    total += lr
            lhs += sign * total / (len(A_list) * len(B_list))

    print(f"  Direct (Q-P)^{{otimes {k}}}(AxB)/P(AxB) = {lhs:.12f}")
    print(f"  Integral int beta_A beta_B du^{k}      = {rhs:.12f}")
    print(f"  max |beta_A|={max(abs(v) for v in beta_A.values()):.6f}, abs diff={abs(lhs - rhs):.2e}")
    assert abs(lhs - rhs) < 1e-12
    assert abs(lhs) > 1e-6, "Expected nontrivial nonzero contrast"

    # Also verify anonymous alignment nu_anon = E_{sigma in S_k} otimes_i (Q_{i, sigma(i)} - P)
    # equals int (Sym beta_A)(Sym beta_B) du^k
    perms_k = list(itertools.permutations(range(k)))
    sym_A = {z: sum(beta_A[tuple(z[p[i]] for i in range(k))] for p in perms_k) / len(perms_k) for z in beta_A}
    sym_B = {z: sum(beta_B[tuple(z[p[i]] for i in range(k))] for p in perms_k) / len(perms_k) for z in beta_B}
    rhs_anon_align = sum(sym_A[z] * sym_B[z] for z in sym_A) / (M ** k)
    lhs_anon_align = 0.0
    for sigma in perms_k:
        for r in range(k + 1):
            sign = (-1) ** (k - r)
            for S in itertools.combinations(range(k), r):
                total = 0.0
                for X in A_list:
                    for Y in B_list:
                        lr = 1.0
                        for g in S:
                            matches = sum(1 for x in X[g] for y in Y[sigma[g]] if x == y)
                            lr *= (M / (n * n)) * matches
                        total += lr
                lhs_anon_align += sign * total / (len(A_list) * len(B_list))
    lhs_anon_align /= len(perms_k)
    print(f"  Anon-aligned nu_anon(AxB)/P(AxB)       = {lhs_anon_align:.12f} (Sym int = {rhs_anon_align:.12f}, diff={abs(lhs_anon_align-rhs_anon_align):.2e})")
    assert abs(lhs_anon_align - rhs_anon_align) < 1e-12


def exact_anonymous_identity_check(M=3, m=4, k=2):
    """Verify exact measure identity: Delta^k Q = E_{P_A, P_B}[(Q-P)^{otimes k}_{P_A, P_B}]
    and (Delta^k Q)(A x B)/P(A x B) = int beta_A^anon beta_B^anon du^k for sampling w/o replacement."""
    print(f"\n=== 3. Exact Enumeration Check: Anonymous One-Pool m={m}, k={k}, M={M} ===")
    rng = random.Random(7)
    all_X = list(itertools.product(range(M), repeat=m))
    A_list = [X for X in all_X if rng.random() < 0.45]
    B_list = [X for X in all_X if rng.random() < 0.40]

    perms_k = list(itertools.permutations(range(m), k))

    def posterior_anon(states):
        cnt = {z: 0.0 for z in itertools.product(range(M), repeat=k)}
        for X in states:
            for js in perms_k:
                cnt[tuple(X[j] for j in js)] += 1.0
        scale = (M ** k) / (len(states) * len(perms_k))
        return {z: v * scale for z, v in cnt.items()}

    a_anon = posterior_anon(A_list)
    b_anon = posterior_anon(B_list)
    beta_A = hoeffding_beta_dict(a_anon, M, k)
    beta_B = hoeffding_beta_dict(b_anon, M, k)
    rhs = sum(beta_A[z] * beta_B[z] for z in beta_A) / (M ** k)

    # Direct Delta^k Q(A x B) / P(A x B)
    lhs = 0.0
    for t in range(k + 1):
        perms_t = list(itertools.permutations(range(m), t))
        norm_t = (M ** t) / (len(perms_t) ** 2)
        total = 0.0
        for X in A_list:
            if t == 0:
                total += len(B_list)
                continue
            cntX = {}
            for js in perms_t:
                v = tuple(X[j] for j in js)
                cntX[v] = cntX.get(v, 0) + 1
            for Y in B_list:
                matches = 0
                for ks in perms_t:
                    v = tuple(Y[j] for j in ks)
                    matches += cntX.get(v, 0)
                total += norm_t * matches
        qt_ratio = total / (len(A_list) * len(B_list))
        lhs += ((-1) ** (k - t)) * math.comb(k, t) * qt_ratio

    # Average over all ordered balanced k-partitions of [m] on A and B sides
    n = m // k

    def ordered_partitions(elems, num_blocks, block_size):
        if num_blocks == 1:
            yield (tuple(elems),)
            return
        for comb in itertools.combinations(elems, block_size):
            rest = [e for e in elems if e not in comb]
            for sub in ordered_partitions(rest, num_blocks - 1, block_size):
                yield (comb,) + sub

    parts = list(ordered_partitions(list(range(m)), k, n))
    # Precompute beta for each partition on A and B
    betas_A = []
    betas_B = []
    for p in parts:
        tuples_p = list(itertools.product(*p))
        for states, out_list in [(A_list, betas_A), (B_list, betas_B)]:
            cnt = {z: 0.0 for z in itertools.product(range(M), repeat=k)}
            for X in states:
                for js in tuples_p:
                    cnt[tuple(X[j] for j in js)] += 1.0
            scale = (M ** k) / (len(states) * (n ** k))
            a_p = {z: v * scale for z, v in cnt.items()}
            out_list.append(hoeffding_beta_dict(a_p, M, k))

    avg_labeled = 0.0
    for bA in betas_A:
        for bB in betas_B:
            avg_labeled += sum(bA[z] * bB[z] for z in bA) / (M ** k)
    avg_labeled /= (len(parts) ** 2)

    print(f"  Direct Delta^{k} Q(AxB)/P(AxB)            = {lhs:.12f}")
    print(f"  Integral int beta_A^anon beta_B^anon      = {rhs:.12f}")
    print(f"  Avg over random partitions (Q-P)^otimes k = {avg_labeled:.12f}")
    assert abs(lhs - rhs) < 1e-12
    assert abs(lhs - avg_labeled) < 1e-12
    print("  Anonymous exact identities PASSED.")


def check_adversaries():
    print("\n=== 4. Real Adversary Benchmarks ===")
    # A. Shifted-block mixture (Adversary 7) for k=2
    n = 1000
    d = 0.05
    print("  [A] Shifted-block mixture (a1=a2=1 everywhere, huge positive spike):")
    for m, K in [(2, 10**6), (2, 10**9), (1, 10**12)]:
        # P(A) = K^{-(2m-1)} => d_eff = (2m-1)*log(K)/n
        eff_d = (2 * m - 1) * math.log(K) / n
        spike_height = (m / n) ** 2 * (K - 1)
        l2_beta = (m / n) ** 2 * math.sqrt(K - 1)
        l2_neg = (m / n) ** 2 * math.sqrt(1.0 - 1.0 / K)
        l1_pos = (m / n) ** 2 * (1.0 - 1.0 / K)
        print(f"      K={K:>13d}, m={m}, d_eff={eff_d:.4f}: "
              f"spike={spike_height:10.2f}, ||beta||_2={l2_beta:8.3f}, "
              f"||beta_-||_2={l2_neg:.2e} (<=d), ||beta_+||_1={l1_pos:.2e} (<=d^2={eff_d**2:.2e})")
        assert l2_neg <= eff_d + 1e-12
        assert l1_pos <= eff_d ** 2 + 1e-12

    # B. Pointwise leaf blowup on high-marginal leaf vs P-expectation
    print("  [B] High-marginal leaf blowup (match z1* in grp 1, anti-correlate grp 2):")
    for n_val in [50, 200, 1000]:
        N_val = 4 * n_val + 1
        M_val = N_val ** 4
        p_match = 1.0 - (1.0 - 1.0 / M_val) ** n_val
        leaf_neg = (2.0 / math.pi) * M_val / (n_val ** 3)
        exp_contrib = p_match * leaf_neg
        d_val = (math.log(M_val) + 2 + 10 * math.log(N_val)) / n_val
        print(f"      n={n_val:4d}: leaf (-int beta_A beta_B) = {leaf_neg:10.1f} (>> d^2={d_val**2:.2e}), "
              f"P-weighted = {exp_contrib:.3e} (= 2/(pi*n^2) = {2/(math.pi*n_val**2):.3e})")
        assert leaf_neg > 10.0 * (d_val ** 2)
        assert exp_contrib <= d_val ** 2

    # C. Compare labeled vs anonymous adversaries as k grows (fixed N = 2*k*n + 1)
    print("  [C] Labeled vs Anonymous scaling in N = 2*k*n + 1:")
    N_tot = 100000
    h_large = 2000
    M_tot = N_tot ** 4
    logM = math.log2(M_tot)
    for k in [2, 3, 5, 8]:
        n_grp = N_tot // (2 * k)
        m_pool = N_tot // 2
        L = h_large / logM
        adv_labeled_sym = ((L / k) / n_grp) ** k
        adv_anon_sym = 1.0
        for i in range(k):
            adv_anon_sym *= (L - i) / (m_pool - i)
        adv_labeled_2bit = (2.0 / (math.pi * n_grp)) ** k
        adv_anon_2bit_scale = math.factorial(k) / (m_pool ** k)
        print(f"      k={k}: sym_labeled={adv_labeled_sym:.2e}, sym_anon={adv_anon_sym:.2e} "
              f"| 2bit_labeled={adv_labeled_2bit:.2e}, k!/m^k={adv_anon_2bit_scale:.2e} "
              f"| (h/n)^k/(2h/N)^k = k^k = {k**k}")


def test_exact_2bit_protocol_finite_n():
    """Exact computation of ||Pi_*((Q-P)^{otimes 2})||_1 and ||Pi_*(Delta^2 Q)||_1 for 2-bit protocols."""
    print("\n=== 5. Exact Finite-n 2-Bit Protocol Check (Labeled k=2 vs Anonymous k=2) ===")
    for n in [10, 20, 40]:
        probs = [math.comb(n, r) * (0.5 ** n) for r in range(n + 1)]
        vals = [(2 * r - n) / n for r in range(n + 1)]
        pos_sum = 0.0
        for i in range(n + 1):
            for j in range(n + 1):
                prod = vals[i] * vals[j]
                if prod > 0:
                    pos_sum += probs[i] * probs[j] * prod
        c_A = pos_sum / 0.5
        l1_labeled = c_A ** 2

        m = 2 * n
        probs_m = [math.comb(m, r) * (0.5 ** m) for r in range(m + 1)]
        S_vals = [2 * r - m for r in range(m + 1)]
        best_l1_anon = 0.0
        for tau in range(0, m + 1):
            cov = sum(probs_m[r] * (S_vals[r] ** 2 - m) / (m * (m - 1))
                      for r in range(m + 1) if abs(S_vals[r]) >= tau)
            l1 = 4.0 * (cov ** 2)
            if l1 > best_l1_anon:
                best_l1_anon = l1
        print(f"  n={n:2d} (m={m:2d}): labeled L1 = {l1_labeled:.5f} ({l1_labeled*n*n:.4f}/n^2, asym {(2/math.pi)**2:.4f}/n^2) | "
              f"anon L1 = {best_l1_anon:.5f} ({best_l1_anon*m*m:.4f}/m^2 = {best_l1_anon*n*n:.4f}/n^2)")


if __name__ == "__main__":
    test_analytic_inequalities()
    exact_hoeffding_check_labeled(M=3, n=2, k=2)
    exact_hoeffding_check_labeled(M=2, n=3, k=3)
    exact_anonymous_identity_check(M=3, m=4, k=2)
    check_adversaries()
    test_exact_2bit_protocol_finite_n()
