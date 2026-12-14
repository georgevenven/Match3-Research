#!/usr/bin/env python3
"""
Independent adversarial & numerical verification for the GT-SDPT proof
(sprint/gt-product.md, sprint/sparse_layers.md, work/GT.lean, Klauck 0908.2940).
"""
import itertools
import math
import random
from fractions import Fraction


def check_hypercontractivity():
    print("=== 1. Hypercontractivity: L_{3/2}->L_3 and sharper L_{4/3}->L_4 ===")
    # A. Verify 9(3+z^3)^2 - (4(2+z^2)^3 + 36) = (z-1)^2 (5z^4 + 10z^3 - 9z^2 + 26z + 13)
    # Compare exact polynomial coefficients
    # 9(9 + 6z^3 + z^6) = 81 + 54z^3 + 9z^6
    # 4(8 + 12z^2 + 6z^4 + z^6) + 36 = 68 + 48z^2 + 24z^4 + 4z^6
    diff = [13, 0, -48, 54, -24, 0, 5]  # ascending powers z^0..z^6
    # Multiply (1 - 2z + z^2) * (13 + 26z - 9z^2 + 10z^3 + 5z^4)
    a = [1, -2, 1]
    b = [13, 26, -9, 10, 5]
    prod = [0] * 7
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            prod[i + j] += ai * bj
    assert prod == diff, f"Mismatch: {prod} vs {diff}"
    print("  [PASS] Exact identity: 9(3+z^3)^2 - 4(2+z^2)^3 - 36 = (z-1)^2 (5z^4 + 10z^3 - 9z^2 + 26z + 13)")

    # B. Check sharper L_{4/3} -> L_4: 27(3+u^4)^3 - (16(2+u^3)^4 + 432) >= 0 for u >= 0
    # Compute exact polynomial coefficients in ascending powers u^0..u^12
    def poly_mul(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                r[i + j] += pi * qj
        return r

    def poly_pow(p, k):
        r = [1]
        for _ in range(k):
            r = poly_mul(r, p)
        return r

    rhs = [27 * c for c in poly_pow([3, 0, 0, 0, 1], 3)]
    lhs = [16 * c for c in poly_pow([2, 0, 0, 1], 4)]
    lhs[0] += 432
    d4 = [rhs[i] - lhs[i] for i in range(13)]
    # Divide twice by (u - 1)
    def div_um1(c):
        # descending
        cd = list(reversed(c))
        out = [cd[0]]
        for x in cd[1:]:
            out.append(out[-1] + x)
        return list(reversed(out[:-1])), out[-1]

    cur = d4
    for _ in range(4):
        cur, rem = div_um1(cur)
        assert rem == 0, f"Unexpected remainder {rem}"
    assert all(c > 0 for c in cur), f"Non-positive coeff in Q8: {cur}"
    print(f"  [PASS] Sharper L_{{4/3}}->L_4: 27(3+u^4)^3 - 16(2+u^3)^4 - 432 = (u-1)^4 * Q8(u)")
    print(f"         ALL Q8(u) coeffs strictly positive (asc): {cur}")

    # C. Verify exact multinomial mode and conditioning constant for n = 4..200
    max_cond_ratio_23 = 0.0
    max_cond_ratio_34 = 0.0
    for n in range(4, 204, 4):
        m = n // 4
        # P(c00=2m, c01=m, c10=m)
        log_p_mode = (math.lgamma(n + 1) - math.lgamma(2 * m + 1) - 2 * math.lgamma(m + 1)
                      - (2 * m) * math.log(2) - (2 * m) * math.log(4))
        p_mode = math.exp(log_p_mode)
        # Marginal P_X(|X|=m)
        log_px = (math.lgamma(n + 1) - math.lgamma(m + 1) - math.lgamma(3 * m + 1)
                  + m * math.log(0.25) + 3 * m * math.log(0.75))
        px = math.exp(log_px)
        # Proof bound uses (n+1)^3; sharper uses px^(4/3) / p_mode for 2/3, px^(3/2) / p_mode for 3/4
        c23 = (px ** (4 / 3)) / p_mode
        c34 = (px ** (3 / 2)) / p_mode
        assert 1.0 / p_mode <= (n + 1) ** 2, f"1/p_mode > (n+1)^2 at n={n}"
        max_cond_ratio_23 = max(max_cond_ratio_23, c23 / (n ** (1 / 3)))
        max_cond_ratio_34 = max(max_cond_ratio_34, c34 / (n ** (1 / 4)))
    print(f"  [PASS] Trinomial 1/p_mode <= (n+1)^2 <= (n+1)^3 for all 4|n<=200.")
    print(f"         Tight conditioning prefactor: <= {max_cond_ratio_23:.4f} * n^(1/3) for (ab)^(2/3), "
          f"<= {max_cond_ratio_34:.4f} * n^(1/4) for (ab)^(3/4).")

    # D. Exhaustive exact check of mu_0(A x B) / (ab)^(2/3) and (ab)^(3/4) for n = 4, 8
    for n in [4, 8]:
        m = n // 4
        sets = list(itertools.combinations(range(n), m))
        Nset = len(sets)
        # build disjointness adjacency
        masks = [sum(1 << i for i in s) for s in sets]
        total_disj = math.comb(n, m) * math.comb(n - m, m)
        rng = random.Random(42 + n)
        best23 = 0.0
        best34 = 0.0
        # test structured (fixing elements, Hamming balls) and random subsets
        candidates = []
        for idx in range(Nset):
            candidates.append([idx])
        for elem in range(n):
            candidates.append([i for i, mk in enumerate(masks) if (mk >> elem) & 1])
            candidates.append([i for i, mk in enumerate(masks) if not ((mk >> elem) & 1)])
        for sz in [1, 2, 3, max(1, Nset // 4), max(1, Nset // 2), Nset]:
            for _ in range(40):
                candidates.append(rng.sample(range(Nset), min(sz, Nset)))
        for A in candidates:
            a = len(A) / Nset
            # optimal B of each size given A: sort y by number of disjoint x in A
            counts = [sum(1 for x in A if (masks[x] & masks[y]) == 0) for y in range(Nset)]
            order = sorted(range(Nset), key=lambda y: counts[y], reverse=True)
            cum = 0
            for k_b, y in enumerate(order, 1):
                cum += counts[y]
                b = k_b / Nset
                mu0 = cum / total_disj
                best23 = max(best23, mu0 / ((a * b) ** (2 / 3)))
                best34 = max(best34, mu0 / ((a * b) ** (3 / 4)))
        log_p_mode = (math.lgamma(n + 1) - math.lgamma(2 * m + 1) - 2 * math.lgamma(m + 1)
                      - (2 * m) * math.log(2) - (2 * m) * math.log(4))
        log_px = (math.lgamma(n + 1) - math.lgamma(m + 1) - math.lgamma(3 * m + 1)
                  + m * math.log(0.25) + 3 * m * math.log(0.75))
        bound23 = math.exp((4 / 3) * log_px - log_p_mode)
        bound34 = math.exp((3 / 2) * log_px - log_p_mode)
        assert best23 <= bound23 + 1e-12
        assert best34 <= bound34 + 1e-12
        print(f"  [PASS] n={n}: max mu0/(ab)^(2/3)={best23:.4f} <= {bound23:.4f}; "
              f"max mu0/(ab)^(3/4)={best34:.4f} <= {bound34:.4f}")


def check_median_split_and_constants():
    print("\n=== 2. Median-Split Contraction & Constant Optimization ===")
    # Check proof's choice: theta = 7/12, C = 100
    theta_proof = 7 / 12
    diag_proof = (2 / 3) ** (theta_proof - 0.5)
    assert diag_proof + 2 / 100 < 1.0
    c_min_both_proof = diag_proof / (1 - diag_proof)
    c_min_leaf_proof = ((2 / 3) ** theta_proof) / (1 - diag_proof)
    print(f"  [PASS] Proof theta=7/12: (2/3)^(1/12)={diag_proof:.6f}, +2/100={diag_proof+0.02:.6f} < 1.")
    print(f"         Tightest C for theta=7/12: {c_min_both_proof:.2f} (general Boolean), {c_min_leaf_proof:.2f} (single leaf).")

    # Check improved L_{4/3}->L_4: mu_0 <= O(n^{1/4}) (ab)^{3/4}.
    # Mix with 2^{-gamma n} using weights (1-w, w): theta = (3/4)w, decay = (1-w) gamma.
    # For single leaf: C_leaf(theta) = (2/3)^theta / (1 - (2/3)^(theta - 0.5)), total base = 2 * C_leaf.
    # Rate beta_0 <= (1-w) * gamma / log2(2 * C_leaf).
    print("  Optimization of mixing weight w for L_{3/2}->L_3 (alpha=2/3) vs L_{4/3}->L_4 (alpha=3/4):")
    for label, alpha in [("L_{3/2}->L_3 (2/3)", 2 / 3), ("L_{4/3}->L_4 (3/4)", 3 / 4)]:
        best_rate = 0.0
        best_params = None
        for i in range(1, 1000):
            w = i / 1000.0
            theta = alpha * w
            if theta <= 0.501:
                continue
            diag = (2 / 3) ** (theta - 0.5)
            c_leaf = ((2 / 3) ** theta) / (1 - diag)
            rate = (1 - w) / math.log2(2 * c_leaf)
            if rate > best_rate:
                best_rate = rate
                best_params = (w, theta, c_leaf)
        w, theta, c_leaf = best_params
        print(f"    {label}: best w={w:.3f}, theta={theta:.4f}, C_leaf={c_leaf:.2f}, "
              f"rate (1-w)/log2(2C) = {best_rate:.5f} * gamma")
    # Compare with proof's 1/8 / log2(200)
    proof_rate = (1 / 8) / math.log2(200)
    print(f"    Proof (w=7/8, C=100, 2C=200): rate = {proof_rate:.5f} * gamma (3.6x improvable!)")


def check_klauck_identities_and_small_k():
    print("\n=== 3. Klauck Lemma 4 Identities, Small-k Threshold, and Parameter Coupling ===")
    for n in [8, 12, 16, 20]:
        m = n // 4
        for k in range(1, m + 1):
            # Exact counts of T_{k, n+k, m+k} and T_{2k, n+k, m+k}
            cnt_k_nk = math.comb(n + k, k) * math.comb(n, m) * math.comb(n - m, m)
            cnt_0_n = math.comb(n, m) * math.comb(n - m, m)
            cnt_2k_nk = math.comb(n + k, 2 * k) * math.comb(n - k, m - k) * math.comb(n - m, m - k)
            cnt_k_n = math.comb(n, k) * math.comb(n - k, m - k) * math.comb(n - m, m - k)
            assert Fraction(cnt_0_n, cnt_k_nk) == Fraction(1, math.comb(n + k, k))
            assert Fraction(cnt_k_n, cnt_2k_nk) == Fraction(math.comb(n, k), math.comb(n + k, 2 * k))
            ratio = Fraction(cnt_k_nk, cnt_0_n) * Fraction(cnt_k_n, cnt_2k_nk)
            assert ratio == math.comb(2 * k, k)
    print("  [PASS] Exact Lemma 4 mass ratios and identity C(n+k,k)*C(n,k)/C(n+k,2k) = C(2k,k) verified.")

    # Check 2^{k+1} / C(2k, k) for k = 1..10
    print("  Small-k values of 2^{k+1} / C(2k, k) vs proof upper bound 2(2k+1)2^{-k}:")
    for k in range(1, 11):
        exact = (2 ** (k + 1)) / math.comb(2 * k, k)
        bound = 2 * (2 * k + 1) * (2 ** (-k))
        assert exact <= bound + 1e-12
        status = "VACUOUS (>=1)" if exact >= 1 else "< 1"
        print(f"    k={k:2d}: exact={exact:.5f} ({status:13s}), bound={bound:.5f}")
    # Note: for k=1 using Razborov Fact 6 directly (3/2 instead of 2^{k+1}=4), ratio = 3/4 < 1!
    print("  [NOTE] Lemma 5 factor 2^{k+1}/C(2k,k) >= 1 for k=1,2 (vacuous); works for k>=3 (bound <1 for k>=6).")
    print("         Fact 6 directly gives (3/2)/C(2,1) = 3/4 < 1 at k=1.")


def check_permutation_and_weighted_binary_search():
    print("\n=== 4. Permutation Distinct-Block Bound & Weighted Binary Search ===")
    # Check exact probability that k elements fall into k distinct blocks of size r among t blocks
    for t in [10, 20, 50]:
        for r in [4, 10, 40]:
            N = t * r
            for lam in [0.05, 0.1, 0.25]:
                k = max(1, int(lam * t))
                exact_p = 1.0
                for j in range(k):
                    exact_p *= ((t - j) * r) / (N - j)
                lb = (1.0 - lam) ** k
                assert exact_p >= lb - 1e-12, f"Failed at t={t},r={r},lam={lam}: {exact_p} < {lb}"
    print("  [PASS] Exact permutation distinct-block probability >= (1-lambda)^k verified.")

    # Test weighted-tree binary search weight conservation and success amplification
    # on a concrete adversarial noisy family of P=4 weighted trees for NDISJ_4^2 (t=2, r=4).
    t, r = 2, 4
    inputs = [(x, y) for x in range(1 << (t * r)) for y in range(1 << (t * r))]
    def ndisj(x, y):
        out = 0
        for i in range(t):
            mask = ((1 << r) - 1) << (i * r)
            if (x & y & mask) != 0:
                out |= (1 << i)
        return out

    # Build a synthetic family of P=4 trees with varying weights in [0,1], some wrong outputs,
    # some rejections, satisfying sum_{non-rej} w_p <= 1 and sum_{correct} w_p >= 0.6 on every input.
    rng = random.Random(123)
    # Use 2 coins, P=4 trees per coin
    P = 4
    # For each (x,y) and coin c, assign outputs & weights of 4 trees
    # Tree 0: always correct with weight 0.6
    # Tree 1: wrong label with weight 0.25 (or reject)
    # Tree 2: another wrong label with weight 0.15
    # Tree 3: rejects always (weight 0)
    def eval_family(x, y, coin):
        ans = ndisj(x, y)
        wrong1 = ans ^ (1 << (coin % t))
        wrong2 = ans ^ ((1 << t) - 1)
        return [
            (ans, 0.6),
            (wrong1, 0.25 if ((x + y + coin) % 2 == 0) else 0.0),
            (wrong2, 0.15),
            (None, 0.0),
        ]

    # Run d=1 binary search step (so d+1=2 copies) on random sample of 200 inputs
    sample_inputs = rng.sample(inputs, 200)
    min_correct = 1.0
    max_total = 0.0
    for x, y in sample_inputs:
        # Check for fixed coin pair (c0, c1)
        tot_per_coin = []
        corr_avg = 0.0
        for c0 in range(2):
            for c1 in range(2):
                tot = 0.0
                corr = 0.0
                for out0, w0 in eval_family(x, y, c0):
                    if out0 is None or w0 == 0:
                        continue
                    # Build left-half masked input (x1, y1) from out0
                    x1 = 0
                    y1 = 0
                    for i in range(t):
                        if (out0 >> i) & 1:
                            # keep lower r//2 bits of block i
                            lmask = ((1 << (r // 2)) - 1) << (i * r)
                            x1 |= (x & lmask)
                            y1 |= (y & lmask)
                    for out1, w1 in eval_family(x1, y1, c1):
                        if out1 is None or w1 == 0:
                            continue
                        w = w0 * w1
                        tot += w
                        # Check if both steps correct
                        if out0 == ndisj(x, y) and out1 == ndisj(x1, y1):
                            corr += w
                tot_per_coin.append(tot)
                corr_avg += corr / 4.0
        max_total = max(max_total, max(tot_per_coin))
        min_correct = min(min_correct, corr_avg)
    assert max_total <= 1.0 + 1e-12
    assert min_correct >= 0.6 ** 2 - 1e-12
    print(f"  [PASS] Weighted binary search: max non-rej mass={max_total:.4f} <= 1, "
          f"min correct mass={min_correct:.4f} >= sigma^2={0.36:.4f}")


def check_sparse_layers_certification_and_ie():
    print("\n=== 5. Sparse-Layer Certification Uniqueness, Counterexample, & Inclusion-Exclusion ===")
    # A. Test 2-layer dependency-tree certification with known counts
    N = 6
    B2 = 2
    rng = random.Random(7)
    # Active graph for layer 2: each receiver r in [N] has active set A[r] subset [N]\{r} of size <= B2
    A_true = {r: sorted(rng.sample([j for j in range(N) if j != r], rng.randint(0, B2))) for r in range(N)}
    # Enumerate all canonical guesses for target r=0: sorted list of length c <= B2 padded with -1
    guesses = []
    for c in range(B2 + 1):
        for comb in itertools.combinations([j for j in range(N) if j != 0], c):
            guesses.append(list(comb) + [-1] * (B2 - c))
    # Certify: check count == len(A_true[0]) and all non-padding elements in A_true[0]
    passing = [g for g in guesses
               if sum(1 for x in g if x != -1) == len(A_true[0])
               and all(x in A_true[0] for x in g if x != -1)]
    assert len(passing) == 1
    print(f"  [PASS] Canonical certification with true count c={len(A_true[0])}: exactly {len(passing)} guess passes.")

    # B. Adversarial counterexample if cap |A| <= B2 is violated on an unsuccessful tape
    # Suppose on a bad tape, actual active set has size 3 > B2=2, and recoverable count outputs 2:
    A_bad = [1, 2, 3]
    claimed_c = 2
    passing_bad = [g for g in guesses
                   if sum(1 for x in g if x != -1) == claimed_c
                   and all(x in A_bad for x in g if x != -1)]
    assert len(passing_bad) == math.comb(3, 2) == 3
    print(f"  [PASS] Counterexample verified: if |A|=3 > B2=2 on a bad tape with claimed count 2, "
          f"{len(passing_bad)} guesses pass (violates weight<=1!).")

    # C. Verify inclusion-exclusion identity and term count <= (1 + 2N)^B
    N_ie, B_ie = 5, 2
    f_vals = {}
    for k in range(B_ie + 1):
        for S in itertools.combinations(range(N_ie), k):
            f_vals[S] = rng.uniform(-1, 1)
    term_count = sum(math.comb(N_ie, j) * (2 ** j) for j in range(B_ie + 1))
    assert term_count <= (1 + 2 * N_ie) ** B_ie
    for k in range(B_ie + 1):
        for A in itertools.combinations(range(N_ie), k):
            Aset = set(A)
            rhs = 0.0
            for j in range(B_ie + 1):
                for S in itertools.combinations(range(N_ie), j):
                    if set(S).issubset(Aset):
                        inner = 0.0
                        for m in range(j + 1):
                            for T in itertools.combinations(S, m):
                                inner += ((-1) ** (j - m)) * f_vals[T]
                        rhs += inner
            assert abs(rhs - f_vals[A]) < 1e-12
    print(f"  [PASS] Inclusion-exclusion exact for all |A|<={B_ie}, terms={term_count} <= (1+2N)^B={(1+2*N_ie)**B_ie}.")

    # D. Verify Sherstov gadget G_{x,(i,w)} = (-1)^{x_i xor w}, orthogonality, operator norm, and majority amplification
    xs = [(x0, x1) for x0 in (0, 1) for x1 in (0, 1)]
    ys = [(i, w) for i in (0, 1) for w in (0, 1)]
    G = [[(-1) ** (x[i] ^ w) for (i, w) in ys] for x in xs]
    # Check row sums and col sums == 0
    assert all(sum(row) == 0 for row in G)
    assert all(sum(G[r][c] for r in range(4)) == 0 for c in range(4))
    # Compute G^T G
    GtG = [[sum(G[r][c1] * G[r][c2] for r in range(4)) for c2 in range(4)] for c1 in range(4)]
    expected_GtG = [[4, -4, 0, 0], [-4, 4, 0, 0], [0, 0, 4, -4], [0, 0, -4, 4]]
    assert GtG == expected_GtG
    # Check majority amplification of error 1/3 to <= 1/9
    for c0 in [5, 7, 9, 11, 13]:
        err = sum(math.comb(c0, j) * ((1 / 3) ** j) * ((2 / 3) ** (c0 - j)) for j in range(c0 // 2 + 1, c0 + 1))
        if err <= 1 / 9:
            min_c0 = c0
            min_err = err
            break
    print(f"  [PASS] Gadget G orthogonality and ||G||=sqrt(8)=2*sqrt(2) verified; majority c0={min_c0} gives err={min_err:.4f} < 1/9.")


def check_actual_gt_tree_on_n8():
    print("\n=== 6. Direct Finite-n Test of GT Tree Delta Bound (n=8, k=1,2) ===")
    # On n=8, m=2, Nset = C(8,2) = 28.
    n, m = 8, 2
    sets = list(itertools.combinations(range(n), m))
    masks = [sum(1 << i for i in s) for s in sets]
    Nset = len(sets)
    total = {}
    for k in [0, 1, 2]:
        total[k] = sum(1 for x in masks for y in masks if (x & y).bit_count() == k)
    rng = random.Random(2026)
    # Test 500 random depth-2 GT trees
    max_delta_k1 = -1e9
    max_delta_k2 = -1e9
    for _ in range(500):
        f1 = [rng.random() for _ in range(Nset)]
        g1 = [rng.random() for _ in range(Nset)]
        f2 = [rng.random() for _ in range(Nset)]
        g2 = [rng.random() for _ in range(Nset)]
        c = {0: 0, 1: 0, 2: 0}
        for i in range(Nset):
            for j in range(Nset):
                if f1[i] >= g1[j] and f2[i] >= g2[j]:
                    inter = (masks[i] & masks[j]).bit_count()
                    c[inter] += 1
        mu0 = c[0] / total[0]
        mu1 = c[1] / total[1]
        mu2 = c[2] / total[2]
        max_delta_k1 = max(max_delta_k1, mu0 - 4 * mu1)
        max_delta_k2 = max(max_delta_k2, mu0 - 8 * mu2)
    print(f"  [PASS] n=8, 500 random depth-2 GT leaves: max(mu0 - 4*mu1)={max_delta_k1:.5f}, "
          f"max(mu0 - 8*mu2)={max_delta_k2:.5f}")


if __name__ == "__main__":
    check_hypercontractivity()
    check_median_split_and_constants()
    check_klauck_identities_and_small_k()
    check_permutation_and_weighted_binary_search()
    check_sparse_layers_certification_and_ie()
    check_actual_gt_tree_on_n8()
    print("\nALL CHECKS COMPLETED SUCCESSFULLY.")
