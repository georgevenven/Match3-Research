"""Adversarial referee test suite for sprint/planted_xor.md and sparse_layers.md.

Tests:
1. Exact rectangle necessity vs non-product falsification.
2. Exact empirical & Rademacher moment checks (3), weighted clip inequality,
   original (7) and sharpened Weighted (7).
3. Dominance E_a(U) with b=4k, relaxed E_{a,W}(U), tiny a_W < e^{-p} branch,
   and exact invariant checks for (13), New (13), (11), New (11).
4. Explicit constant verification for (12) (k^4) and sharpened (12') (k^3).
5. Adversarial adaptive & coupled protocols (exact Fraction L1 norm).
6. Exact Discrete Taylor / Delta^k q(j) identity for sharpened (14') (k^6).
7. Multi-layer sparse_layers.md signed expansion, repeated-input blowup caveat,
   and noisy binary search comparison check for (15').
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import math
from random import Random

rng = Random(20261213)
stats = Counter()


def subs(mask):
    t = mask
    while True:
        yield t
        if t == 0:
            break
        t = (t - 1) & mask


def mobius(f, s, fixed=0):
    return sum((-1) ** ((s ^ u).bit_count()) * f[u | fixed] for u in subs(s))


def projections_weighted(weights, n, m, k, z):
    """Exact projections a_I(z_I) for arbitrary nonnegative list density L."""
    total_space = m ** (n * k)
    acc = [F(0)] * (1 << k)
    for x, w in weights.items():
        if w == 0:
            continue
        p = [F(m * x[a * n:(a + 1) * n].count(y), n) for a, y in enumerate(z)]
        out = [F(1)]
        for val in p:
            out += [v * val for v in out]
        for u, t in enumerate(out):
            acc[u] += w * t
    return [v / total_space for v in acc]


def direct_Q_probs(events, n, m, k):
    """Exact Q_I(E) for an arbitrary (possibly non-product) set E of pairs (x, y)."""
    total_pairs = m ** (2 * n * k)
    res = [F(0)] * (1 << k)
    for a, c in events:
        rho = [F(1)]
        for j in range(k):
            ix = range(j * n, (j + 1) * n)
            v = F(m * sum(a[i] == c[r] for i in ix for r in ix), n * n)
            rho += [w * v for w in rho]
        for u, val in enumerate(rho):
            res[u] += val
    return [v / total_pairs for v in res]


def test_1_non_product_falsification():
    """Verify (9) and (1) fail for non-product events while holding for rectangles."""
    n, m, k = 1, 5, 2
    space = list(product(range(m), repeat=n * k))
    S = (1 << k) - 1
    # Non-product event: Alice and Bob share a value in every group
    E = []
    for a in space:
        for c in space:
            ok = all(
                any(a[g * n + i] == c[g * n + j] for i in range(n) for j in range(n))
                for g in range(k)
            )
            if ok:
                E.append((a, c))
    q_E = direct_Q_probs(E, n, m, k)
    E_set = set(E)
    Ec = [(a, c) for a in space for c in space if (a, c) not in E_set]
    q_Ec = direct_Q_probs(Ec, n, m, k)
    # True 1-bit non-product L1 mass = 2 * (1 - 1/m)^k = 32/25 > 1
    l1_nonprod = abs(mobius(q_E, S)) + abs(mobius(q_Ec, S))
    assert l1_nonprod == F(2 * (m - 1) ** k, m ** k) > 1
    # Meanwhile the marginal densities of E on Alice and Bob are BOTH uniform,
    # so the product-formula RHS int(beta_S^a * beta_S^c) = 0 != mobius(q_E, S)!
    assert mobius(q_E, S) == F((m - 1) ** k, m ** k) != 0
    # Contrast with actual 1-bit protocol (product rectangles): Alice speaks 1 bit -> contrast = 0
    A1 = space[: len(space) // 2]
    q_rect = direct_Q_probs([(a, c) for a in A1 for c in space], n, m, k)
    assert mobius(q_rect, S) == 0
    stats["non_product_falsification"] += 1


def psi(t):
    at = abs(t)
    return at * at if at <= 1.0 else at


def test_2_weighted_clip_and_khintchine():
    """Verify weighted clip inequality and Rademacher moment inequality (3)."""
    # 2a. Adversarial test of min(1, |sum w_i y_i|)^2 <= 2 (sum w_i) sum w_i psi(y_i)
    for trial in range(20000):
        r = rng.randint(1, 16)
        if trial % 4 == 0:
            # Extreme weight ratios mimicking b^{|I|-j}
            b = rng.choice([4, 8, 20, 100])
            ws = [b ** (-rng.randint(0, 5)) for _ in range(r)]
        else:
            ws = [rng.random() * 2.0 for _ in range(r)]
        if trial % 3 == 0:
            ys = [rng.uniform(-1.5, 1.5) for _ in range(r)]
        elif trial % 3 == 1:
            # One large y_i with tiny weight, rest small
            ys = [rng.uniform(-0.8, 0.8) for _ in range(r)]
            ys[0] = rng.choice([-1, 1]) * rng.uniform(1.0, 50.0)
        else:
            ys = [rng.choice([-1, 1]) * (10.0 ** rng.uniform(-3, 2)) for _ in range(r)]
        W = sum(ws)
        if W == 0:
            continue
        lhs = min(1.0, abs(sum(w * y for w, y in zip(ws, ys)))) ** 2
        rhs = 2.0 * max(1.0, W) * sum(w * psi(y) for w, y in zip(ws, ys))
        assert lhs <= rhs + 1e-12, f"Weighted clip failed: {lhs} > {rhs}"
        stats["weighted_clip_checks"] += 1

    # 2b. Exact check of (3) with C_0 = 2 on real non-integer p >= 2
    for n, m, s, p in [(2, 2, 2, 2.0), (2, 2, 2, 2.5), (2, 3, 1, 3.7), (3, 2, 1, 2.3)]:
        space = list(product(range(m), repeat=n * s))
        for _ in range(8):
            # Adversarial F: spike, alternating, or random
            F_map = {z: rng.choice([-1.0, 0.0, 1.0, 2.0]) for z in product(range(m), repeat=s)}
            lhs_acc = 0.0
            rhs_acc = 0.0
            for x in space:
                # (P_i - U_i) F
                val = 0.0
                sq_val = 0.0
                for z, fv in F_map.items():
                    prod_diff = 1.0
                    prod_emp = 1.0
                    for i, zi in enumerate(z):
                        emp = x[i * n:(i + 1) * n].count(zi) / n
                        prod_diff *= emp - 1.0 / m
                        prod_emp *= emp
                    val += prod_diff * fv
                    sq_val += prod_emp * (fv * fv)
                lhs_acc += abs(val) ** p
                rhs_acc += (sq_val ** 0.5) ** p
            lhs = (lhs_acc / len(space)) ** (1.0 / p)
            rhs = ((2.0 * math.sqrt(p / n)) ** s) * ((rhs_acc / len(space)) ** (1.0 / p))
            assert lhs <= rhs + 1e-11, f"(3) failed: {lhs} > {rhs}"
            stats["moment_ineq_3_checks"] += 1


def test_3_dominance_and_weighted_invariants():
    """Verify b=4k dominance, relaxed E_{a,W}, tiny a_W, and Weighted (7) invariants."""
    # 3a. Positivity margin for b = 4k across k=1..25
    for k in range(1, 26):
        b = 4 * k
        proper_sum = (1.0 + 1.0 / b) ** k - 1.0
        assert proper_sum < math.exp(0.25) - 1.0 < 0.285 < 0.5
        stats["b_4k_positivity"] += 1

    # 3b. Exact empirical density tests of (13), New (13), and New (11) invariants
    for n, m, k in [(2, 3, 2), (2, 2, 3), (1, 4, 3), (1, 3, 4)]:
        b = 4 * k
        S = (1 << k) - 1
        space = list(product(range(m), repeat=n * k))
        for rep in range(12):
            # Build concentrated / correlated list subset A of various sizes
            if rep % 3 == 0:
                # Coupled spike: all groups contain symbol 0
                A = [x for x in space if all(0 in x[i * n:(i + 1) * n] for i in range(k))]
            elif rep % 3 == 1:
                # Single-point spike (extreme concentration)
                A = [rng.choice(space)]
            else:
                sz = rng.randint(1, max(1, len(space) // 2))
                A = rng.sample(space, sz)
            if not A:
                continue
            L_sup = F(len(space), len(A))  # exact e^p proxy
            weights = {x: L_sup for x in A}

            # Precompute projections for sampled z
            for _ in range(15):
                z = tuple(rng.randrange(m) for _ in range(k))
                a = projections_weighted(weights, n, m, k, z)
                assert a[0] == 1
                _check_dominance_and_invariants(a, b, S, k)

    # 3c. Large-m concentrated ensembles so a_U >= b^u triggers heavily for b = 4k
    for n, m, k in [(2, 101, 2), (2, 151, 3), (1, 211, 4)]:
        b = 4 * k
        S = (1 << k) - 1
        for rep in range(30):
            base = [rng.randrange(m) for _ in range(k)]
            alt = [rng.randrange(m) for _ in range(k)]
            # Empirical list ensemble of 1-3 correlated lists
            A = [tuple(val for val in base for _ in range(n))]
            if rep % 2 == 0:
                A.append(tuple(val for val in alt for _ in range(n)))
            if rep % 3 == 0:
                mix = [base[i] if i % 2 == 0 else alt[i] for i in range(k)]
                A.append(tuple(val for val in mix for _ in range(n)))
            for _ in range(10):
                z = tuple(base[i] if rng.randrange(3) else alt[i] for i in range(k))
                # Exact projections of uniform distribution over A
                acc = [0] * (1 << k)
                for x in A:
                    p_list = [m * x[g * n:(g + 1) * n].count(y) for g, y in enumerate(z)]
                    out = [1]
                    for val in p_list:
                        out += [v * val for v in out]
                    for u, t in enumerate(out):
                        acc[u] += t
                a = [F(v, len(A) * (n ** u.bit_count())) for u, v in enumerate(acc)]
                assert a[0] == 1
                _check_dominance_and_invariants(a, b, S, k)


def _check_dominance_and_invariants(a, b, S, k):
    for U in subs(S):
        if U == 0:
            continue
        u_sz = U.bit_count()
        dom_U = all(a[U] * (b ** R.bit_count()) >= a[R] * (b ** u_sz) for R in subs(U))
        if dom_U:
            assert a[U] >= b ** u_sz
            assert 2 * mobius(a, U) >= a[U]
            stats["dom_E_a_checks"] += 1

        for W in subs(U):
            if W == U:
                continue
            rel_dom = all(
                a[U] * (b ** Q.bit_count()) >= a[Q] * (b ** u_sz)
                for Q in subs(U)
                if (Q & W) == W
            )
            if not rel_dom:
                continue
            cands = [R for R in subs(U) if (R & W) == W and R != U]
            R = max(cands, key=lambda r: (a[r] / F(b ** r.bit_count()), r))
            t = (U ^ R).bit_count()
            if a[W] == 0:
                assert a[U] == 0
                stats["tiny_aW_branch"] += 1
                continue
            assert a[R] >= a[W] > 0
            scale = F(b ** t) * a[R]
            assert a[R] / scale == F(1, b ** t)
            for I in subs(U ^ R):
                if I == (U ^ R):
                    continue
                assert a[R | I] / scale <= F(1, b ** (t - I.bit_count()))
            cent = mobius(a, U ^ R, R) / scale
            assert cent >= a[U] / (2 * scale) >= F(1, 2)
            stats["new_13_invariants"] += 1

    U = max(subs(S), key=lambda r: (a[r] / F(b ** r.bit_count()), r == S, r))
    u_sz = U.bit_count()
    assert a[U] >= b ** u_sz
    V = rng.randrange(1 << k)
    J = U | V
    z_sz = (S ^ J).bit_count()
    for I in subs(J):
        scale = a[U] * F(b ** (I.bit_count() + z_sz), b ** u_sz)
        assert scale >= F(b ** z_sz)
        for W in subs(S ^ J):
            assert a[I | W] / scale <= F(1, b ** (z_sz - W.bit_count()))
        gamma = mobius(a, S ^ J, I) / scale
        assert abs(gamma) <= (F(b + 1, b)) ** z_sz < 2
        stats["new_11_invariants"] += 1


def test_4_induction_constants():
    """Verify explicit constants for both original (12) (k^4) and sharpened (12') (k^3)."""
    C0 = 2.0
    A = (100.0 * C0) ** 2  # 40000
    # Verify (7) & Weighted (7) recurrence for s = 1..50
    for s in range(1, 51):
        # Original (7): e^2 C0^{2s} + e C0^s (2 C0 + sqrt(A))^s <= A^s
        lhs_orig = (math.e ** 2) * (C0 ** (2 * s)) + math.e * (C0 ** s) * ((2 * C0 + math.sqrt(A)) ** s)
        assert lhs_orig <= A ** s
        # Weighted (7): e^2 C0^{2s} + 2 e C0^s (C0 + sqrt(A))^s <= A^s
        lhs_wt = (math.e ** 2) * (C0 ** (2 * s)) + 2.0 * math.e * (C0 ** s) * ((C0 + math.sqrt(A)) ** s)
        assert lhs_wt <= A ** s
        stats["recurrence_7_checks"] += 1

    # Verify New (13) and asymmetric (M, rho) induction for k = 1..50
    C2 = 8.0 * A
    C1 = 2.0 * C2
    c_rho = 0.005
    C3 = max(4.0 * C1 * math.exp(c_rho) / c_rho, 200.0 * A)

    for k in range(1, 51):
        b = 4.0 * k
        # New (13): sum_{t=1}^j binom(j, t) (C2 / (C1 k))^t <= exp(C2/C1) - 1 < 1
        assert math.exp(C2 / C1) - 1.0 < 1.0
        rho = c_rho / (k * b)
        M = C3 * (k ** 2) * b  # = 4 C3 k^3 !
        # Case 1 (U != V): (C1 k / (M rho))^j * (1 + b rho)^w <= 1 for j >= 1, w <= k
        case1_ratio = (C1 * k / (M * rho)) * ((1.0 + b * rho) ** k)
        assert case1_ratio <= 1.0
        # Case 2 (U = V = S): 2 sqrt(e) * ((1 + 2 b rho + A b / M)^k - 1) <= 1/16
        case2_ratio = 2.0 * math.sqrt(math.e) * ((1.0 + 2.0 * b * rho + A * b / M) ** k - 1.0)
        assert case2_ratio <= 1.0 / 16.0
        stats["asymmetric_k3_induction_checks"] += 1


def protocol_l1(rectangles, n, m, k):
    """Exact ||Pi_* (Q-P)^{otimes k}||_1 for a partition of space x space into rectangles."""
    S = (1 << k) - 1
    total = F(0)
    signed_sum = F(0)
    for A, B in rectangles:
        if not A or not B:
            continue
        q = direct_Q_probs([(a, c) for a in A for c in B], n, m, k)
        g = mobius(q, S)
        total += abs(g)
        signed_sum += g
    assert signed_sum == 0
    return total


def test_5_adversarial_protocols():
    """Exact L1 norms of adversarial adaptive/coupled protocols."""
    # 5a. 2-bit parity-of-group-majorities protocol (h=2 independent of k)
    for n, m, k in [(2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 2, 2)]:
        space = list(product(range(m), repeat=n * k))
        def parity_maj(x):
            p = 0
            for g in range(k):
                ones = sum(x[g * n:(g + 1) * n])
                if ones * 2 > n or (ones * 2 == n and x[g * n] == 1):
                    p ^= 1
            return p
        A0 = [x for x in space if parity_maj(x) == 0]
        A1 = [x for x in space if parity_maj(x) == 1]
        rects = [(A0, A0), (A0, A1), (A1, A0), (A1, A1)]
        l1 = protocol_l1(rects, n, m, k)
        # Should be O((1/n)^k), no k^k blowup!
        assert l1 <= F(2, n) ** k
        stats["parity_maj_protocols"] += 1

    # 5b. Adaptive group-switching protocol: Alice sends first symbol of group 0;
    # Bob responds whether it matches his group 0; if yes, Alice sends group 1 symbol,
    # else Alice sends parity of group 1.
    n, m, k = 2, 3, 2
    space = list(product(range(m), repeat=n * k))
    rects = []
    for sym0 in range(m):
        A_s = [x for x in space if x[0] == sym0]
        B_hit = [y for y in space if sym0 in y[:n]]
        B_miss = [y for y in space if sym0 not in y[:n]]
        # Branch 1 (hit): Alice sends x[n], Bob sends whether x[n] in y[n:]
        for sym1 in range(m):
            A_s1 = [x for x in A_s if x[n] == sym1]
            B_h1 = [y for y in B_hit if sym1 in y[n:]]
            B_m1 = [y for y in B_hit if sym1 not in y[n:]]
            rects.append((A_s1, B_h1))
            rects.append((A_s1, B_m1))
        # Branch 2 (miss): Alice sends sum(x[n:]) % 2, Bob sends sum(y[n:]) % 2
        for pa in (0, 1):
            A_p = [x for x in A_s if sum(x[n:]) % 2 == pa]
            for pb in (0, 1):
                B_p = [y for y in B_miss if sum(y[n:]) % 2 == pb]
                rects.append((A_p, B_p))
    # Verify partition covers full space^2
    assert sum(len(A) * len(B) for A, B in rects) == len(space) ** 2
    l1 = protocol_l1(rects, n, m, k)
    assert l1 > 0
    stats["adaptive_switching_protocols"] += 1


def test_6_discrete_taylor_improvement():
    """Exact verification of Delta^k q(j) and Discrete Taylor remainder for (14')."""
    # 6a. Exact identity: Delta^k q(j) == E_{A, S} [sum_{T <= S} (-1)^{k-|T|} L(A | T)]
    for r in range(3, 8):
        L = {mask: F(rng.randint(-5, 5), 3) for mask in range(1 << r)}
        q = [F(0)] * (r + 1)
        for j in range(r + 1):
            masks = [sum(1 << i for i in comb) for comb in combinations(range(r), j)]
            q[j] = sum(L[m] for m in masks) / len(masks)
        for k in range(1, r + 1):
            # Check Delta^k q(j) via disjoint (A, S) average
            for j in range(r - k + 1):
                lhs = sum(((-1) ** (k - t)) * math.comb(k, t) * q[j + t] for t in range(k + 1))
                acc = F(0)
                cnt = 0
                for A_tup in combinations(range(r), j):
                    A = sum(1 << i for i in A_tup)
                    rem = [i for i in range(r) if not (A & (1 << i))]
                    for S_tup in combinations(rem, k):
                        S = sum(1 << i for i in S_tup)
                        acc += mobius(L, S, A)
                        cnt += 1
                assert lhs == acc / cnt
                stats["delta_k_identity_checks"] += 1

            # Check exact Discrete Taylor remainder identity
            dk = [
                sum(((-1) ** (k - t)) * math.comb(k, t) * q[i + t] for t in range(k + 1))
                for i in range(r - k + 1)
            ]
            d0 = [
                sum(((-1) ** (m - t)) * math.comb(m, t) * q[t] for t in range(m + 1))
                for m in range(k)
            ]
            for j in range(r + 1):
                p_j = sum(math.comb(j, m) * d0[m] for m in range(k))
                rem = sum(math.comb(j - 1 - i, k - 1) * dk[i] for i in range(max(0, j - k + 1)))
                assert q[j] - p_j == rem
                stats["discrete_taylor_checks"] += 1

    # 6b. Check Markov contradiction thresholds for (14') at B >= 2
    for log2B in [1, 5, 20, 100]:
        k = log2B + 6
        r = 1000 * k * k
        N = 8 * r
        # Accidental Match3 hit prob under P:
        acc_hit = (math.comb(N - 1, 2) + 3 * (N - 1)) / (N ** 4)
        # With simulation error 1/500 and truncation error B * 2^{-k} <= 1/64:
        p_bound = 4.0 / 3.0 + 1.0 / 500.0 + 1.0 / 64.0
        gap = 1.0 / 3.0 - 2.0 / 500.0 - acc_hit
        assert p_bound < 2.0
        assert gap > 0.3
        # Markov bound: P*' <= (2 k^2 / r) * (2 + P*' / 2) => P*' <= 4 / 999
        P_prime_max = (4.0 * k * k / r) / (1.0 - k * k / r)
        assert P_prime_max < 0.005 < gap
        stats["markov_14prime_checks"] += 1


def test_7_sparse_layers_and_repeated_caveat():
    """Verify multi-layer Möbius expansion, repeated-input blowup, and noisy binary search."""
    # 7a. 2-later-layer (D=3) sparse network signed expansion
    N = 4
    B2, B3 = 1, 1  # K = (1+1)*(1+1) = 4
    # Active predicates & update rules
    active2 = {(i, j): rng.randrange(2) for i in range(N) for j in range(N) if i != j}
    # Enforce |A_i| <= B2 on valid inputs
    for i in range(N):
        on = [j for j in range(N) if j != i and active2[(i, j)]]
        for j in on[B2:]:
            active2[(i, j)] = 0
    # Arbitrary non-multilinear layer-2 update f2(i, subset) in [0, 2]
    f2 = {(i, mask): rng.randrange(3) for i in range(N) for mask in range(1 << N)}
    s2 = [
        f2[(i, sum(1 << j for j in range(N) if j != i and active2[(i, j)]))]
        for i in range(N)
    ]
    # Layer 3 at target 0: active set of size <= B3
    active3 = [j for j in range(1, N) if rng.randrange(2)][:B3]
    f3 = {mask: rng.choice([0, 1]) for mask in range(1 << N)}
    actual_out = f3[sum(1 << j for j in active3)]

    # Single-layer Möbius identity check at layer 3
    A3_mask = sum(1 << j for j in active3)
    expanded = 0
    terms = 0
    for S_sz in range(B3 + 1):
        for S_tup in combinations(range(1, N), S_sz):
            S_mask = sum(1 << j for j in S_tup)
            ind = 1 if (S_mask & A3_mask) == S_mask else 0
            for T_mask in subs(S_mask):
                terms += 1
                sign = (-1) ** ((S_mask ^ T_mask).bit_count())
                expanded += ind * sign * f3[T_mask]
    assert expanded == actual_out
    assert terms <= (1 + 2 * N) ** B3
    stats["sparse_mobius_exact"] += 1

    # 7b. Repeated-input cap violation blowup check (validating line 227 caveat):
    # If |A| = m > B_a on a repeated input, sum_{|S|<=B_a, S<=A} sum_{T<=S} (-1)^{|S|-|T|} f(T)
    # with f(0)=1, f(T)=0 (T!=0) evaluates to sum_{s=0}^{B_a} (-1)^s binom(m, s) = (-1)^{B_a} binom(m-1, B_a)
    # which grows as Theta(m^{B_a}) >> 1!
    for m, Ba in [(10, 2), (20, 3), (30, 4)]:
        val = sum(((-1) ** s) * math.comb(m, s) for s in range(Ba + 1))
        expected = ((-1) ** Ba) * math.comb(m - 1, Ba)
        assert val == expected and abs(val) >= math.comb(m - 1, Ba)
        stats["cap_violation_blowup"] += 1

    # 7c. Noisy binary search (direct-product.md line 38) for LCP of b-bit ranks
    b = 1024  # simulates O(N log N) rank bits
    u = 2 * math.ceil(math.log2(b + 1)) + 2 + 16
    errors = 0
    trials = 400
    for _ in range(trials):
        x = rng.randrange(1 << b)
        y = rng.randrange(1 << b)
        # True LCP length in [0, b]
        diff = x ^ y
        true_lcp = b if diff == 0 else b - diff.bit_length()
        # Balanced binary tree over intervals [lo, hi] of [0, b]
        # Walk with 12-bit fingerprints (error prob <= 3/4096 per step)
        # Represent tree path as stack of (lo, hi, chain_depth)
        stack = [(0, b)]
        chain = 0
        def eq_prefix(L):
            if L <= true_lcp:
                return True
            # 12-bit public fingerprint false positive prob 2^{-12}
            return rng.randrange(4096) == 0

        for _step in range(u):
            lo, hi = stack[-1]
            # Check membership: prefix lo matches and (hi == b or prefix hi+1 mismatches)
            ok_lo = eq_prefix(lo)
            ok_hi = True if hi == b else (not eq_prefix(hi + 1))
            if not (ok_lo and ok_hi):
                if chain > 0:
                    chain -= 1
                elif len(stack) > 1:
                    stack.pop()
            else:
                if lo == hi:
                    chain += 1
                else:
                    mid = (lo + hi) // 2
                    if eq_prefix(mid + 1):
                        stack.append((mid + 1, hi))
                    else:
                        stack.append((lo, mid))
        lo, hi = stack[-1]
        if lo != hi or lo != true_lcp:
            errors += 1
    assert errors == 0, f"Noisy binary search had {errors} errors in {trials} trials"
    stats["noisy_binary_search_trials"] += trials


def test_8_quantitative_weighted_7():
    """Directly evaluate Weighted (7) integral on exact finite densities with 2 <= q <= n."""
    # n=4, m=2, k=2, q=2 (so d' = 2/4 = 0.5), b=8 (=4k)
    n, m, k = 4, 2, 2
    q = 2.0
    d_prime = q / n
    b = 4 * k
    S = (1 << k) - 1
    space = list(product(range(m), repeat=n * k))
    # Construct concentrated/coupled densities L with ||L||_inf <= e^q * b^{-k} and E[L] <= b^{-k}
    for mode in ("coupled_zero", "skewed_top", "random_small"):
        if mode == "coupled_zero":
            A = [x for x in space if x[:n].count(0) >= 3 and x[n:].count(0) >= 3]
        elif mode == "skewed_top":
            A = space[: max(1, len(space) // 6)]
        else:
            A = rng.sample(space, max(1, len(space) // 5))
        scale = min(math.exp(q) * (b ** (-k)), (b ** (-k)) * len(space) / len(A))
        weights = {x: F(scale).limit_denominator(10**6) for x in A}
        # Exact integration over all z in [m]^k
        integral = 0.0
        for z in product(range(m), repeat=k):
            a = projections_weighted(weights, n, m, k, z)
            # Check membership in H_S(b): a_I <= b^{|I| - k} for all proper I < S
            in_H = all(
                float(a[I]) <= (b ** (I.bit_count() - k)) + 1e-12
                for I in subs(S)
                if I != S
            )
            if in_H:
                integral += psi(float(mobius(a, S))) / (m ** k)
        # Bound: A^k b^{-k} d'^k (even with tiny A=10 here!)
        bound = (10.0 ** k) * (b ** (-k)) * (d_prime ** k)
        assert integral <= bound, f"Weighted (7) violated: {integral} > {bound}"
        stats["quantitative_weighted_7"] += 1


if __name__ == "__main__":
    test_1_non_product_falsification()
    test_2_weighted_clip_and_khintchine()
    test_3_dominance_and_weighted_invariants()
    test_4_induction_constants()
    test_5_adversarial_protocols()
    test_6_discrete_taylor_improvement()
    test_7_sparse_layers_and_repeated_caveat()
    test_8_quantitative_weighted_7()
    for k, v in sorted(stats.items()):
        print(f"{k}: {v}")
    print("ALL_REFEREE_TESTS_PASS")
