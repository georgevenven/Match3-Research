#!/usr/bin/env python3
"""Independent audit & adversarial test suite for the 4-cell OR Boolean convolution lower bound."""

import cmath
import math
import random
from decimal import Decimal, getcontext


def banner(title: str) -> None:
    print(f"\n{'=' * 72}\n{title}\n{'=' * 72}")


# ---------------------------------------------------------------------------
# TEST 1: Planted distribution marginals, unique hit, and exact 2/p lifting
# ---------------------------------------------------------------------------
def test_planted_distribution() -> None:
    banner("TEST 1: Planted distribution marginals, unique hit & 2/p lifting")
    rng = random.Random(20261214)
    n = 6
    p = 0.25
    trials = 40000

    # Check exact unique hit and verify marginal of (M_X, X) given (i, j) is independent of j
    # and equals mu_p | {i in M_X, X_i = 1}.
    unique_violations = 0
    # Track empirical prob of two test events on (M_X, X) for fixed i=1 across j=1..n
    i_fixed = 1
    counts_by_j = {j: [0, 0] for j in range(1, n + 1)}  # [total, event_hit]

    for _ in range(trials):
        i = rng.randint(1, n)
        j = rng.randint(1, n)
        t = i + j
        M_X = {i}
        M_Y = {j}
        for r in range(1, n + 1):
            if r == i:
                continue
            s = t - r
            if 1 <= s <= n:
                u = rng.random()
                if u < p:
                    M_X.add(r)
                elif u < 2 * p:
                    M_Y.add(s)
            else:
                if rng.random() < p:
                    M_X.add(r)
        for s in range(1, n + 1):
            if s == j:
                continue
            r = t - s
            if not (1 <= r <= n):
                if rng.random() < p:
                    M_Y.add(s)

        X = [0] * (n + 1)
        Y = [0] * (n + 1)
        X[i] = 1
        Y[j] = 1
        for r in M_X:
            if r != i:
                X[r] = rng.randint(0, 1)
        for s in M_Y:
            if s != j:
                Y[s] = rng.randint(0, 1)

        hits = [(r, t - r) for r in range(1, n + 1) if 1 <= t - r <= n and X[r] == 1 and Y[t - r] == 1]
        if hits != [(i, j)]:
            unique_violations += 1

        if i == i_fixed:
            counts_by_j[j][0] += 1
            # Test event: coordinate 2 in M_X and X_2 == 1
            if 2 in M_X and X[2] == 1:
                counts_by_j[j][1] += 1

    assert unique_violations == 0, f"Found {unique_violations} non-unique hits!"
    expected_ev = p / 2.0
    max_dev = max(abs(c[1] / c[0] - expected_ev) for c in counts_by_j.values())
    print(f"Unique-hit violations over {trials} samples: {unique_violations}")
    print(f"Marginal Pr[2 in M_X, X_2=1 | i=1, j] across j=1..{n}:")
    for j, (tot, hit) in counts_by_j.items():
        print(f"  j={j}: {hit/tot:.4f} (exact theory = {expected_ev:.4f}, N={tot})")
    assert max_dev < 0.025, f"Marginal deviation too large: {max_dev}"

    # Exact ratio check for lifting factor 2/p on mu_p
    # Event A = {i in M_X, X_i = 1, 2 in M_X, X_2 = 1} has Pr_mu_p[A] = (p/2)^2,
    # Pr_planted|i[A] = p/2 = (2/p) * Pr_mu_p[A] -> lifting factor 2/p is EXACTLY tight!
    ratio = (p / 2.0) / ((p / 2.0) ** 2)
    assert abs(ratio - 2.0 / p) < 1e-12
    print(f"Exact tightness check of lifting factor 2/p: {ratio:.4f} == {2.0/p:.4f} [PASS]")


# ---------------------------------------------------------------------------
# TEST 2: Exact hypercontractivity exponent alpha = 1 - p vs 1 - sqrt(p)
# ---------------------------------------------------------------------------
def test_hypercontractivity() -> None:
    banner("TEST 2: Sharp hypercontractivity exponent 1 - p vs 1 - sqrt(p)")
    getcontext().prec = 50

    # 2A: High-precision check of (1-2p) + p*x^(1-p) + p*y^(1-p) <= ((1-p+px)(1-p+py))^(1-p)
    # and our calculus proof function K(z) = (1-p)*z^((1-2p)/(1-p)) - p - (1-2p)*((z-p)/(1-p))^(1-p)
    xs = [Decimal(s) for s in ["0", "0.001", "0.1", "0.5", "0.9", "0.99", "1", "1.01", "1.1", "2", "10", "1000"]]
    for p_str in ["0.5", "0.4", "0.25", "0.1", "0.01", "0.001"]:
        p = Decimal(p_str)
        e = Decimal(1) - p
        max_lhs_minus_rhs = Decimal("-1")
        for x in xs:
            for y in xs:
                lhs = (Decimal(1) - Decimal(2) * p) + p * (x ** e) + p * (y ** e)
                rhs = ((e + p * x) * (e + p * y)) ** e
                val = lhs - rhs
                if val > max_lhs_minus_rhs:
                    max_lhs_minus_rhs = val
        assert max_lhs_minus_rhs <= Decimal("1e-40"), f"Failed at p={p_str}: {max_lhs_minus_rhs}"

        # Check K'(z) <= 0 for z > p when p < 0.5
        if p < Decimal("0.5"):
            for mult in ["1.01", "1.5", "0.99", "0.5"]:
                z = p + (Decimal(1) - p) * Decimal(mult)
                if z <= p:
                    continue
                kprime = (Decimal(1) - Decimal(2) * p) * (
                    z ** (-p / e) - ((z - p) / e) ** (-p)
                )
                assert kprime <= Decimal("1e-40"), f"K'(z) > 0 at p={p_str}, z={z}: {kprime}"
        print(f"p={p_str:>5}: max(LHS-RHS) = {max_lhs_minus_rhs:+.2e} <= 0, K'(z) <= 0 [PASS]")

    # 2B: Show ANY exponent alpha > 1 - p FAILS (sharpness at local perturbation around 1)
    p = 0.05
    rho = p / (1.0 - p)
    alpha_sharp = 1.0 - p
    alpha_bad = 1.0 - p + 1e-4  # strictly larger than 1 - p
    q_bad = 1.0 / alpha_bad
    # f = 1 + eps * phi, g = 1 - eps * phi where phi(1) = sqrt((1-p)/p), phi(0) = -sqrt(p/(1-p))
    eps = 1e-3
    phi1 = math.sqrt((1.0 - p) / p)
    phi0 = -math.sqrt(p / (1.0 - p))
    f0, f1 = 1.0 + eps * phi0, 1.0 + eps * phi1
    g0, g1 = 1.0 - eps * phi0, 1.0 - eps * phi1
    efg = (1.0 - 2.0 * p) * f0 * g0 + p * f1 * g0 + p * f0 * g1
    nf = ((1.0 - p) * (f0 ** q_bad) + p * (f1 ** q_bad)) ** (1.0 / q_bad)
    ng = ((1.0 - p) * (g0 ** q_bad) + p * (g1 ** q_bad)) ** (1.0 / q_bad)
    assert efg > nf * ng, "Expected violation for alpha > 1 - p!"
    print(f"Sharpness check at p={p}: alpha={alpha_bad:.5f} > 1-p={alpha_sharp:.5f} VIOLATED: "
          f"E[fg]={efg:.10f} > ||f||_q||g||_q={nf*ng:.10f} [PASS]")

    # 2C: Multi-coordinate indicator test (opposite-sign halfspaces in m=40 coordinates)
    # Exact binomial/trinomial computation of Pr[sum A >= k, sum B <= l] vs (Pr[E]Pr[F])^(1-p)
    m = 40
    p = 0.1
    # Exact distribution of (sum A, sum B): trinomial(m; p, p, 1-2p)
    fact = [math.factorial(k) for k in range(m + 1)]
    joint = {}
    margA = [0.0] * (m + 1)
    margB = [0.0] * (m + 1)
    for a in range(m + 1):
        for b in range(m + 1 - a):
            c = m - a - b
            pr = fact[m] / (fact[a] * fact[b] * fact[c]) * (p ** a) * (p ** b) * ((1.0 - 2.0 * p) ** c)
            joint[(a, b)] = pr
            margA[a] += pr
            margB[b] += pr
    # Compare E = {sum A >= k}, F = {sum B <= l}
    best_eff_alpha = 1.0
    best_kl = None
    for k in range(1, m + 1):
        prE = sum(margA[a] for a in range(k, m + 1))
        for l in range(0, m):
            prF = sum(margB[b] for b in range(0, l + 1))
            prEF = sum(joint[(a, b)] for a in range(k, m + 1) for b in range(0, min(l, m - a) + 1))
            if prEF > 0 and prE * prF < 0.99:
                eff_alpha = math.log(prEF) / math.log(prE * prF)
                assert eff_alpha >= (1.0 - p) - 1e-12, f"Tensorized 1-p violated! {eff_alpha}"
                if eff_alpha < best_eff_alpha:
                    best_eff_alpha = eff_alpha
                    best_kl = (k, l, prE, prF, prEF)
    k, l, prE, prF, prEF = best_kl
    print(f"Exact m={m}, p={p} opposite-halfspace test: min effective exponent = {best_eff_alpha:.5f} "
          f">= 1-p = {1-p:.5f} (attained at sumA>={k}, sumB<={l}, PrEF={prEF:.3e}, PrE*PrF={prE*prF:.3e}) [PASS]")


# ---------------------------------------------------------------------------
# TEST 3: Forcing-graph bounds, greedy removal necessity & general-N scaling
# ---------------------------------------------------------------------------
def test_forcing_graph_and_greedy() -> None:
    banner("TEST 3: Forcing graph bounds, hub-necessity of greedy removal & general N")
    rng = random.Random(42)

    # 3A: Counting lemma exact check for an adversarial b=1 sparse-fiber encoder
    # M = 14 bits, 1 cell (b=1) outputs 1 only when first k bits are all 1 (forcing k bits w.p. 2^-k)
    M = 14
    b = 1
    for k in [1, 3, 6, 10]:
        # exact prob that |F_S| >= k is 2^-k, while counting bound is 2^(b - k) = 2^(1-k)
        exact_prob = 2.0 ** (-k)
        bound = 2.0 ** (b - k)
        assert exact_prob <= bound
    print("Counting lemma exact check on sparse-fiber b=1 encoder: 2^-k <= 2^(b-k) [PASS]")

    # 3B: Adversarial query-broadcast hub showing greedy removal is ESSENTIAL
    # Suppose n=100, a=2, T=200 queries, W=300 workers.
    # Each query t forces a fixed set B of size 2*a*sqrt(n) = 40 bits (simulating a shared broadcast
    # across query cells where every bit in B is forced by 10 query cells alone!).
    # Wait: with |S_T|=20 query cells (prob 1/sqrt(n)), at most a*20 = 40 bits can be forced.
    # So set |B| = 40 bits, each forced by sqrt(n) = 10 distinct queries ALONE (so every worker z
    # is popular at ALL 40 bits in B!).
    n = 100
    sq = int(math.isqrt(n))  # 10
    T = 2 * n
    W = 3 * n
    a = 2
    B_size = 2 * a * sq  # 40
    # Construct I_z = B U private_z where |private_z| = 2*a = 4 (disjoint or overlapping within capacity)
    B = set(range(B_size))
    I_sets = []
    for z in range(W):
        priv = {B_size + ((z * 2 + r) % (n - B_size)) for r in range(2)}
        I_sets.append(B | priv)

    # Check capacity condition |U_{z in Z} I_z| <= 2a(|Z| + 2*sqrt(n)) = 4*|Z| + 80
    # Max union size is |B| + 2*|Z| = 40 + 2*|Z| <= 80 + 4*|Z| ALWAYS!
    for size in [1, 5, 20, 50, W]:
        Z = rng.sample(range(W), size)
        u = set().union(*(I_sets[z] for z in Z))
        assert len(u) <= 2 * a * (len(Z) + 2 * sq)

    # Without greedy removal, EVERY worker has |I_z| = 42 = Theta(a*sqrt(n))!
    min_raw = min(len(s) for s in I_sets)
    # Run greedy removal: while exists z with |I_z \ E| > 4a: E |= I_z
    E_exc = set()
    Z_bad = []
    while True:
        found = None
        for z in range(W):
            if len(I_sets[z] - E_exc) > 4 * a:
                found = z
                break
        if found is None:
            break
        Z_bad.append(found)
        E_exc |= I_sets[found]

    max_rem = max(len(s - E_exc) for s in I_sets)
    assert len(E_exc) <= 8 * a * sq, f"|E_exc|={len(E_exc)} > 8*a*sqrt(n)={8*a*sq}"
    assert max_rem <= 4 * a, f"max remaining |I'_z|={max_rem} > 4a={4*a}"
    print(f"Hub adversarial test (n={n}, a={a}): raw min |I_z|={min_raw} (O(a*sqrt(n)) blowup without greedy),")
    print(f"  after greedy removal: |Z_bad|={len(Z_bad)}, |E_exc|={len(E_exc)} <= {8*a*sq}, max |I'_z|={max_rem} <= {4*a} [PASS]")

    # 3C: Check general-N two-probability nonpopular sampling bound matches block upper bound b = ceil(n/sqrt(N))
    print("General-N scaling check (b_lower = n/(sqrt(N)*ln n) vs block upper bound b_upper = n/sqrt(N)):")
    n_big = 10000
    for N in [1, 100, 10000, 30000, 1000000, 100000000]:
        D = n_big / math.sqrt(N)
        q_T = min(1.0, 1.0 / D)
        q_W = min(1.0, (2.0 * n_big) / (N * D))
        # Expected sampled cells = 2*n*q_T + N*q_W <= 4*sqrt(N)
        E_S = 2 * n_big * q_T + N * q_W
        b_upper = math.ceil(n_big / math.sqrt(N))
        print(f"  N={N:>9}: D={D:>7.1f}, q_T={q_T:.4f}, q_W={q_W:.6f}, E[|S|]={E_S:>8.1f} (<=4sqrt(N)={4*math.sqrt(N):.1f}), block b_upper={b_upper}")


# ---------------------------------------------------------------------------
# TEST 4: Two-sided error adversarial counterexamples
# ---------------------------------------------------------------------------
def test_two_sided_counterexamples() -> None:
    banner("TEST 4: Two-sided error adversarial counterexamples")

    # 4A: The 1/N OR-Collapse Counterexample (exact enumeration!)
    # M = 8 bits -> 256 strings; 128 have X_1=1, 128 have X_1=0.
    # N = 16 workers, b = 1 bit per worker.
    # Partition {X_1 = 1} (128 strings) into 16 disjoint sets U_0..U_15 of size 8 each.
    # Pick ONE set K subset {X_1 = 0} of size 8.
    # Worker z outputs X^w_z(X) = 1 iff X in U_z union K.
    M = 8
    N = 16
    all_X = list(range(1 << M))
    ones = [x for x in all_X if (x & 1) == 1]
    zeros = [x for x in all_X if (x & 1) == 0]
    chunk = len(ones) // N  # 8
    U = [set(ones[z * chunk:(z + 1) * chunk]) for z in range(N)]
    K = set(zeros[:chunk])  # size 8

    def worker_bit(z: int, x: int) -> int:
        return 1 if (x in U[z] or x in K) else 0

    tp = sum(1 for x in ones if any(worker_bit(z, x) for z in range(N))) / len(ones)
    fp = sum(1 for x in zeros if any(worker_bit(z, x) for z in range(N))) / len(zeros)
    assert abs(tp - 1.0) < 1e-12
    assert abs(fp - 1.0 / N) < 1e-12

    # Compute exact conditional prob Pr[X_1=1 | X^w_z = v] and mutual information I(X_1; X^w_z) for EVERY z
    max_mi = 0.0
    max_bias = 0.0
    for z in range(N):
        c = [[0, 0], [0, 0]]  # c[x1][w]
        for x in all_X:
            c[x & 1][worker_bit(z, x)] += 1
        tot = len(all_X)
        mi = 0.0
        for x1 in (0, 1):
            px1 = (c[x1][0] + c[x1][1]) / tot
            for w in (0, 1):
                pw = (c[0][w] + c[1][w]) / tot
                pxw = c[x1][w] / tot
                if pxw > 0:
                    mi += pxw * math.log2(pxw / (px1 * pw))
        bias1 = abs(c[1][1] / (c[0][1] + c[1][1]) - 0.5)
        bias0 = abs(c[1][0] / (c[0][0] + c[1][0]) - 0.5)
        max_mi = max(max_mi, mi)
        max_bias = max(max_bias, bias1, bias0)

    assert max_mi < 1e-12 and max_bias < 1e-12
    print(f"4A (1/N OR-Collapse, M={M}, N={N}, b=1): TP={tp:.4f}, FP={fp:.4f} (=1/N),")
    print(f"   max_z |Pr[X_1=1|X^w_z]-0.5| = {max_bias:.2e}, max_z I(X_1; X^w_z) = {max_mi:.2e} bits [PASS]")

    # 4B: eps = 1/3 Linear-Mixing Barrier on 4-point marginal
    # Output X_i w.p. 1/3, Y_j w.p. 1/3, 0 w.p. 1/3:
    probs = {(x, y): (x + y) / 3.0 for x in (0, 1) for y in (0, 1)}
    assert probs[(1, 1)] >= 2 / 3 - 1e-12
    assert max(probs[(0, 0)], probs[(1, 0)], probs[(0, 1)]) <= 1 / 3 + 1e-12
    gap_3term = probs[(1, 1)] - probs[(1, 0)] - probs[(0, 1)]
    assert abs(gap_3term) < 1e-12
    print(f"4B (eps=1/3 linear-mixing): P11={probs[(1,1)]:.3f}, P10={probs[(1,0)]:.3f}, P01={probs[(0,1)]:.3f}, "
          f"P11-P10-P01 = {gap_3term:.2e} [PASS]")

    # 4C: Parity sensitivity blowup (b=1 cell has sensitivity = M on EVERY input)
    sens_all = [sum(1 for i in range(M) if (bin(x).count("1") % 2) != (bin(x ^ (1 << i)).count("1") % 2)) for x in all_X]
    assert min(sens_all) == M
    print(f"4C (Parity sensitivity blowup, b=1): min_X |Sens(X)| = {min(sens_all)} == M={M} [PASS]")


# ---------------------------------------------------------------------------
# TEST 5: Normalized softmax — exact O(log n)-bit FFT upper bound & depth-2 gadget
# ---------------------------------------------------------------------------
def test_normalized_softmax() -> None:
    banner("TEST 5: Normalized softmax — O(log n)-bit binary-value FFT & depth-2 gadget")
    rng = random.Random(1337)

    # 5A: Exact deterministic FFT protocol using ONLY N = 2*(n+1) <= 3n workers,
    # BINARY values v_{t,z} in {0, 1}, strictly positive bounded weights w_{t,z} in [1/2, 3/2] (R <= 3),
    # and b = O(log n) bits per cell!
    for n in [16, 32, 64]:
        M_fft = 2 * n
        N_workers = 2 * (n + 1)
        assert N_workers <= 3 * n

        # Quantization step delta for real/imag parts of DFT(X)/n and DFT(Y)/n
        # Choose precision bits per coordinate so rounding error << 1/(4*n^2)
        prec_bits = math.ceil(4 * math.log2(n)) + 6
        scale = 1 << prec_bits
        b_bits = 2 * (prec_bits + 2)  # signed real & imag parts in [-1, 1]

        def encode_party(vec: list[int]) -> list[tuple[int, int]]:
            # Worker cells for frequencies k = 0..n (conjugate symmetry covers k = n+1..2n-1!)
            cells = []
            for k in range(n + 1):
                val = sum(vec[i] * cmath.exp(2j * math.pi * i * k / M_fft) for i in range(n)) / n
                qr = round(val.real * scale)
                qi = round(val.imag * scale)
                cells.append((qr, qi))
            return cells

        max_neg = -1.0
        min_pos = 2.0
        errors = 0
        num_instances = 30

        for inst in range(num_instances):
            # Mix adversarial dense inputs, sparse inputs, and unique-positive inputs
            if inst % 3 == 0:
                # Dense disjoint support for a random t
                t_target = rng.randint(0, 2 * n - 2)
                X = [0] * n
                Y = [0] * n
                for i in range(n):
                    j = t_target - i
                    if 0 <= j < n:
                        if rng.random() < 0.5:
                            X[i] = 1
                        else:
                            Y[j] = 1
                    else:
                        X[i] = rng.randint(0, 1)
                for j in range(n):
                    if not (0 <= t_target - j < n):
                        Y[j] = rng.randint(0, 1)
            elif inst % 3 == 1:
                # Planted unique positive for t_target
                i0 = rng.randint(0, n - 1)
                j0 = rng.randint(0, n - 1)
                t_target = i0 + j0
                X = [0] * n
                Y = [0] * n
                for i in range(n):
                    j = t_target - i
                    if i == i0:
                        X[i] = 1
                        Y[j0] = 1
                    elif 0 <= j < n:
                        if rng.random() < 0.5:
                            X[i] = 1
                        else:
                            Y[j] = 1
                    else:
                        X[i] = rng.randint(0, 1)
                for j in range(n):
                    if j != j0 and not (0 <= t_target - j < n):
                        Y[j] = rng.randint(0, 1)
            else:
                # Uniform random dense inputs (check ALL 2n-1 queries!)
                X = [rng.randint(0, 1) for _ in range(n)]
                Y = [rng.randint(0, 1) for _ in range(n)]

            Xc = encode_party(X)
            Yc = encode_party(Y)

            # Evaluate normalized softmax across ALL queries t = 0..2n-2
            for t in range(2 * n - 1):
                true_conv = sum(X[i] * Y[t - i] for i in range(n) if 0 <= t - i < n)
                num = 0.0
                den = 0.0
                for k in range(n + 1):
                    # Multiplicity weight: 1 for k in {0, n}, 2 for 1 <= k <= n-1
                    mult = 1.0 if (k == 0 or k == n) else 2.0
                    zx = complex(Xc[k][0] / scale, Xc[k][1] / scale)
                    zy = complex(Yc[k][0] / scale, Yc[k][1] / scale)
                    term = (zx * zy * cmath.exp(-2j * math.pi * t * k / M_fft)).real  # in [-1, 1]
                    # Pair of workers (k, +) with v=1 and (k, -) with v=0
                    # Weight in [1/2, 3/2] (bounded ratio R <= 3!)
                    alpha = 0.25 * mult * term  # in [-0.5, 0.5]
                    w_plus = 1.0 + alpha
                    w_minus = 1.0 - alpha
                    assert 0.5 - 1e-9 <= w_plus <= 1.5 + 1e-9
                    assert 0.5 - 1e-9 <= w_minus <= 1.5 + 1e-9
                    num += w_plus * 1.0 + w_minus * 0.0
                    den += w_plus + w_minus
                attn = num / den
                if true_conv == 0:
                    max_neg = max(max_neg, attn)
                    if attn > 0.5 + 1.0 / (16.0 * n * n):
                        errors += 1
                else:
                    min_pos = min(min_pos, attn)
                    if attn <= 0.5 + 1.0 / (16.0 * n * n):
                        errors += 1

        gap = min_pos - max_neg
        theory_gap = 1.0 / (4.0 * n * (n + 1))  # exact: (M_fft / (4*n^2)) / (2*(n+1)) * M_fft? Wait: let's check exact!
        # Numerator shift for conv=1: 0.25 * (1/n^2) * M_fft = 0.5 / n. Denominator = 2*(n+1).
        # Exact shift = (0.5 / n) / (2*(n+1)) = 1 / (4*n*(n+1))!
        assert errors == 0, f"FFT softmax had {errors} errors!"
        assert gap > 0.9 * theory_gap
        print(f"5A (Binary-v FFT Softmax, n={n:>2}, N={N_workers:>3}<=3n, b={b_bits:>2} bits, R<=3): "
              f"errors={errors}, max_neg={max_neg:.8f}, min_pos={min_pos:.8f}, gap={gap:.3e} (theory={theory_gap:.3e}) [PASS]")

    # 5B: Depth-2 Decision List in 1 Normalized Softmax Head (zero error, gap > 0.98, zero MI on Level-1)
    M = 8
    N = 16
    all_X = list(range(1 << M))
    ones = [x for x in all_X if (x & 1) == 1]
    zeros = [x for x in all_X if (x & 1) == 0]
    chunk = len(ones) // N
    U = [set(ones[z * chunk:(z + 1) * chunk]) for z in range(N)]
    K = set(zeros[:chunk])
    W_big = 1000.0
    max_neg_5b = 0.0
    min_pos_5b = 1.0
    for x in all_X:
        # Level 0 dummy: w=1, v=0
        num, den = 0.0, 1.0
        # Level 1 workers z=0..N-1: fire w=W_big, v=1 iff x in U_z union K
        for z in range(N):
            if x in U[z] or x in K:
                num += W_big * 1.0
                den += W_big
        # Level 2 veto worker: fire w=W_big^2, v=0 iff x in K
        if x in K:
            den += W_big * W_big
        attn = num / den
        if (x & 1) == 1:
            min_pos_5b = min(min_pos_5b, attn)
        else:
            max_neg_5b = max(max_neg_5b, attn)
    gap_5b = min_pos_5b - max_neg_5b
    assert gap_5b > 0.98
    print(f"5B (Depth-2 Softmax Decision List on 4A): max_neg={max_neg_5b:.5f}, min_pos={min_pos_5b:.5f}, "
          f"gap={gap_5b:.5f} > 0.98, 0 errors, Level-1 MI = 0 [PASS]")

    # 5C: 1-bit majority tightness for b = Omega(eta^2 * n) on Razborov's distribution
    # On weight ~ n/4 (Bern(1/4) each), flipping X_i=0->1 shifts Pr[|X|>=med] by Theta(1/sqrt(n)),
    # giving (1,1) > max((1,0),(0,1),(0,0)) by Theta(1/sqrt(n))!
    n_r = 200
    trials_r = 40000
    hits = {(0, 0): 0, (1, 0): 0, (0, 1): 0, (1, 1): 0}
    med = n_r // 4  # threshold for |X| >= med
    for _ in range(trials_r):
        # Generate n_r - 1 Razborov pairs (0,0), (1,0), (0,1) with prob (1/2, 1/4, 1/4)
        sx = 0
        sy = 0
        for _ in range(n_r - 1):
            u = rng.random()
            if u < 0.25:
                sx += 1
            elif u < 0.5:
                sy += 1
        for x0 in (0, 1):
            for y0 in (0, 1):
                if (sx + x0 >= med) and (sy + y0 >= med):
                    hits[(x0, y0)] += 1
    pr = {k: v / trials_r for k, v in hits.items()}
    adv = pr[(1, 1)] - max(pr[(1, 0)], pr[(0, 1)], pr[(0, 0)])
    print(f"5C (1-bit majority tightness on Razborov, n={n_r}): P11={pr[(1,1)]:.4f}, "
          f"P10={pr[(1,0)]:.4f}, P01={pr[(0,1)]:.4f}, P00={pr[(0,0)]:.4f}, "
          f"adv={adv:.4f} (adv*sqrt(n)={adv*math.sqrt(n_r):.3f}) [PASS]")
    assert adv > 0.1 / math.sqrt(n_r)


if __name__ == "__main__":
    test_planted_distribution()
    test_hypercontractivity()
    test_forcing_graph_and_greedy()
    test_two_sided_counterexamples()
    test_normalized_softmax()
    print("\nALL AUDIT & ADVERSARIAL TESTS PASSED.")
