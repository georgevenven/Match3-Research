#!/usr/bin/env python3
"""Quick stdlib regression tests for the independent audit of sprint/Columns/smoothing.md."""

import itertools
import math
import random
from collections import defaultdict


# ---------------------------------------------------------------------------
# 1. Section 2: Hard family arithmetic under both Match3 index conventions
# ---------------------------------------------------------------------------
def test_section2_match3_family():
    for N, T in [(80, 2), (160, 3), (300, 4)]:
        n = N // (4 * T)
        assert n >= 4
        h = n * n
        M = N ** 4
        assert 90 * h < M, "Wrap-around guard failed"

        rng = random.Random(42 + N)
        X = [rng.randint(0, 1) for _ in range(n)]
        Y = [rng.randint(0, 1) for _ in range(n)]
        L = [rng.randint(1, T) for _ in range(n)]
        Lp = [rng.randint(1, T) for _ in range(n)]
        filler = 30 * h

        A = [2 * h + i + h * X[i] for i in range(n)]
        B = [8 * h + n * j - h * Y[j] for j in range(n)]

        # Check all 4n + 1 possible data + filler symbols are pairwise distinct
        all_possible = (
            [2 * h + i for i in range(n)]
            + [3 * h + i for i in range(n)]
            + [7 * h + n * j for j in range(n)]
            + [8 * h + n * j for j in range(n)]
            + [filler]
        )
        assert len(set(all_possible)) == 4 * n + 1

        # Check room for filler
        used = sum(L) + sum(Lp) + 1
        assert used < N

        # Test several target addresses (u, v) under BOTH distinct and repeated-index Match3
        for u in range(min(n, 4)):
            for v in range(min(n, 4)):
                t = (-10 * h - u - n * v) % M
                assert t not in all_possible

                present = set(A) | set(B) | {filler, t}
                # Check ALL triples WITH repetition allowed
                zero_triples_rep = []
                vals = sorted(present)
                val_set = present
                for a_idx, a_val in enumerate(vals):
                    for b_idx in range(a_idx, len(vals)):
                        b_val = vals[b_idx]
                        need = (-a_val - b_val) % M
                        if need in val_set and need >= b_val:
                            zero_triples_rep.append((a_val, b_val, need))

                expected_yes = (X[u] == Y[v])
                if expected_yes:
                    expected_triple = tuple(sorted((A[u], B[v], t)))
                    assert zero_triples_rep == [expected_triple], (
                        f"Expected {[expected_triple]}, got {zero_triples_rep}"
                    )
                    # Distinct symbols => valid under distinct-index convention too
                    assert len(set(expected_triple)) == 3
                else:
                    assert zero_triples_rep == [], f"Spurious triple {zero_triples_rep}"
    print("[PASS] test_section2_match3_family")


# ---------------------------------------------------------------------------
# 2. Section 3: Exact radius-0 & positive-radius dissociation + 2D quotient basis
# ---------------------------------------------------------------------------
def exact_sum_distribution(w_pairs, T):
    """Exact distribution of sum_j L_j w_{j, sigma_j} for small n, T."""
    dist = {0.0: 1.0}
    inv = 1.0 / (2 * T)
    for w_minus, w_plus in w_pairs:
        nxt = defaultdict(float)
        for s, p in dist.items():
            for L in range(1, T + 1):
                nxt[round(s + L * w_minus, 12)] += p * inv
                nxt[round(s + L * w_plus, 12)] += p * inv
        dist = nxt
    return dist


def minimal_radius(dist, thresh):
    """Exact minimal radius rho >= 0 such that some closed interval of radius rho has prob >= thresh."""
    pts = sorted(dist.items())
    # Check radius 0 first
    if max(p for _, p in pts) >= thresh - 1e-15:
        return 0.0
    best = float("inf")
    n = len(pts)
    pref = [0.0] * (n + 1)
    for i, (_, p) in enumerate(pts):
        pref[i + 1] = pref[i] + p
    r = 0
    for l in range(n):
        while r < n and pref[r + 1] - pref[l] < thresh - 1e-15:
            r += 1
        if r < n:
            rad = 0.5 * (pts[r][0] - pts[l][0])
            if rad < best:
                best = rad
    return best


def test_section3_quotient_basis_and_dissociation():
    # Test all 2D quotient basis cases, including mixed d0=1, d1=1 with huge lift c0
    # and a vector in span(W0) that has positive radius!
    T = 3
    # 4 indices (2n=4), two linearly independent directions u, v
    # Construct v so that S(v) has a big atom (rho_v = 0), and u with irrational entries
    u = [(math.pi, -math.sqrt(2)), (math.e, math.sqrt(3)), (0.1234567, -0.7654321), (1.1, 2.3)]
    v = [(0.0, 0.0), (0.0, 0.0), (1.0, 1.0), (0.0, 0.0)]  # only 1 index active => atom >= 1/3

    thresh = 0.25  # ensures rho_v = 0 (atom 1/3 >= 0.25), while rho_u > 0
    thetas = [0.0, 1.0, -5.0, 1e6, -1e6, 0.5]

    # Build vectors w(theta) = u - theta * v and include pure v as w0 (simulating a cut where v dominates)
    W = []
    # Also test a vector in span(W0) with positive radius? For 1D V0 = span(v),
    # scaling v by alpha scales rho_{alpha v} = |alpha| rho_v = 0.
    # For 2D V0 = span(v1, v2) where rho_{v1}=rho_{v2}=0, test v1 + v2 having rho > 0!
    v1 = [(0.0, 0.0), (0.0, 0.0), (1.0, 1.0), (0.0, 0.0)]
    v2 = [(math.pi, -math.pi), (0.0, 0.0), (0.0, 0.0), (0.0, 0.0)]
    d1 = exact_sum_distribution(v1, T)
    d2 = exact_sum_distribution(v2, T)
    d12 = exact_sum_distribution([(a[0] + b[0], a[1] + b[1]) for a, b in zip(v1, v2)], T)
    assert minimal_radius(d1, 0.16) == 0.0  # max atom 1/3 >= 0.16
    assert minimal_radius(d2, 0.16) == 0.0  # max atom 1/6 >= 0.16
    assert minimal_radius(d12, 0.16) > 0.0  # incommensurable: max atom 1/18 < 0.16!
    # Yet v1 + v2 = 1*v1 + 1*v2 has |c1|*rho_{v1} + |c2|*rho_{v2} = 0 <= 2*rho_{v1+v2} and exact reconstruction!

    # Now test Case 3 (d0=1, d1=1) with huge theta = 1e6 (huge c0 lift!)
    W_case3 = [v] + [[(u[j][0] - th * v[j][0], u[j][1] - th * v[j][1]) for j in range(4)] for th in thetas]
    rhos = [minimal_radius(exact_sum_distribution(w, T), thresh) for w in W_case3]
    assert rhos[0] == 0.0
    assert all(r > 0.0 for r in rhos[1:])

    # Quotient by V0 = span(v): quotient coordinate of u - th*v is simply 1 (coefficient of u)
    # Scaled quotient coordinate is 1 / rho_w; max-volume basis picks w1 minimizing rho_w
    best_idx = max(range(1, len(W_case3)), key=lambda idx: 1.0 / rhos[idx])
    w0 = W_case3[0]
    w1 = W_case3[best_idx]
    th1 = thetas[best_idx - 1]
    rho1 = rhos[best_idx]

    for idx in range(1, len(W_case3)):
        th = thetas[idx - 1]
        # w(th) = u - th*v = (u - th1*v) + (th1 - th)*v = w1 + (th1 - th)*w0
        c1 = 1.0
        c0 = th1 - th
        lhs = abs(c0) * rhos[0] + abs(c1) * rho1
        assert lhs <= rhos[idx] + 1e-12  # even <= rho_w <= 2*rho_w!

    # Now test Case 4 (d0=0, d1=2): Cramer's rule maximum-volume basis
    u4 = [(math.pi, -math.sqrt(2)), (math.e, math.sqrt(3)), (0.31, -0.77), (1.1, 2.3)]
    v4 = [(1.7, -0.5), (-2.1, 0.9), (3.3, -1.2), (-0.4, 2.8)]
    thetas4 = [-10.0, -1.5, -0.2, 0.0, 0.4, 2.7, 15.0]
    W4 = [[(u4[j][0] - th * v4[j][0], u4[j][1] - th * v4[j][1]) for j in range(4)] for th in thetas4]
    rhos4 = [minimal_radius(exact_sum_distribution(w, T), 0.15) for w in W4]
    assert all(r > 0 for r in rhos4)
    # Coordinates in basis (u4, v4) are (1, -th); scaled are (1/rho, -th/rho)
    coords = [(1.0 / rhos4[k], -thetas4[k] / rhos4[k]) for k in range(len(thetas4))]
    best_pair = max(
        itertools.combinations(range(len(thetas4)), 2),
        key=lambda ij: abs(coords[ij[0]][0] * coords[ij[1]][1] - coords[ij[0]][1] * coords[ij[1]][0]),
    )
    i1, i2 = best_pair
    det_max = coords[i1][0] * coords[i2][1] - coords[i1][1] * coords[i2][0]
    for k in range(len(thetas4)):
        b1 = (coords[k][0] * coords[i2][1] - coords[k][1] * coords[i2][0]) / det_max
        b2 = (coords[i1][0] * coords[k][1] - coords[i1][1] * coords[k][0]) / det_max
        assert abs(b1) <= 1.0 + 1e-12 and abs(b2) <= 1.0 + 1e-12
        c1 = b1 * rhos4[k] / rhos4[i1]
        c2 = b2 * rhos4[k] / rhos4[i2]
        assert abs(c1) * rhos4[i1] + abs(c2) * rhos4[i2] <= 2.0 * rhos4[k] + 1e-12

    # Check dissociation reconstruction error <= 4nT * rho_w on a concrete vector
    w = W4[3]
    rho = rhos4[3]
    # Greedily build maximal dissociated list with different underlying indices
    chosen = []  # (idx, sign, val)
    used_idx = set()
    subset_sums = [0.0]
    for j in range(len(w)):
        for sgn in (0, 1):
            if j in used_idx:
                break
            val = w[j][sgn]
            new_sums = [x + val for x in subset_sums]
            all_sums = subset_sums + new_sums
            # Check pairwise > 2*rho
            ok = True
            for a_s in subset_sums:
                for b_s in new_sums:
                    if abs(a_s - b_s) <= 2.0 * rho:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                chosen.append((j, sgn, val))
                used_idx.add(j)
                subset_sums = all_sums
                break
    # Verify every outside index entry is within 2*rho of a {-1,0,1} combination of chosen values
    k = len(chosen)
    chosen_vals = [c[2] for c in chosen]
    for j in range(len(w)):
        if j in used_idx:
            continue
        for sgn in (0, 1):
            val = w[j][sgn]
            min_err = min(
                abs(val - sum(e * v for e, v in zip(etas, chosen_vals)))
                for etas in itertools.product((-1, 0, 1), repeat=k)
            )
            assert min_err <= 2.0 * rho + 1e-12
    print("[PASS] test_section3_quotient_basis_and_dissociation")


# ---------------------------------------------------------------------------
# 3. Section 4: Signed measure algebra, overlap, telescoping & negative-letter expansion
# ---------------------------------------------------------------------------
def conv(m1, m2):
    out = defaultdict(float)
    for k1, v1 in m1.items():
        if v1 == 0.0:
            continue
        for k2, v2 in m2.items():
            out[tuple(a + b for a, b in zip(k1, k2))] += v1 * v2
    return {k: v for k, v in out.items() if abs(v) > 1e-15}


def add_m(m1, m2, scale=1.0):
    out = defaultdict(float, m1)
    for k, v in m2.items():
        out[k] += scale * v
    return {k: v for k, v in out.items() if abs(v) > 1e-15}


def l1_norm(m):
    return sum(abs(v) for v in m.values())


def shift_m(a):
    return {tuple(a): 1.0}


def diff_m(a):
    return add_m(shift_m(a), {tuple(0 for _ in a): 1.0}, -1.0)


def test_section4_overlap_and_binomial_norm():
    # Overlap submeasure lambda(z) = min(pi(z), pi(z+a)) => (lambda + t_a lambda)/2 <= pi pointwise
    rng = random.Random(7)
    raw = [rng.random() for _ in range(12)]
    Z = sum(raw)
    pi = {(i,): raw[i] / Z for i in range(12)}
    a = (2,)
    lam = {}
    for z in set(pi.keys()) | {(k[0] - a[0],) for k in pi.keys()}:
        lam[z] = min(pi.get(z, 0.0), pi.get((z[0] + a[0],), 0.0))
    c_prime = sum(lam.values())
    t_a_lam = conv(shift_m(a), lam)
    avg = add_m(lam, t_a_lam, 1.0)
    avg = {k: 0.5 * v for k, v in avg.items()}
    assert abs(sum(avg.values()) - c_prime) < 1e-12
    for z in set(pi.keys()) | set(avg.keys()):
        assert avg.get(z, 0.0) <= pi.get(z, 0.0) + 1e-15

    # Check exact binomial difference norm == 2 * C(m, floor(m/2)) * 2^{-m}
    half = {(0,): 0.5, (1,): 0.5}
    cur = {(0,): 1.0}
    D = diff_m((1,))
    for m in range(1, 15):
        cur = conv(cur, half)
        exact_norm = l1_norm(conv(D, cur))
        formula = 2.0 * math.comb(m, m // 2) * (2.0 ** (-m))
        assert abs(exact_norm - formula) < 1e-12
    print("[PASS] test_section4_overlap_and_binomial_norm")


def test_section4_marked_and_telescoping_identities():
    # 1) Verify exact geometric series identity:
    #    xi_i - nu_i * sum_{j=0}^{K-1} (1 - mu_i)^j * mu == nu_i * (1 - mu_i)^K * prod_{h != i} mu_h
    T = 4
    cols = [((1, 0), (-1, 1)), ((0, 1), (1, -1)), ((1, 1), (-1, 0))]
    mus = []
    nus = []
    for u_plus, u_minus in cols:
        mu_i = defaultdict(float)
        nu_i = defaultdict(float)
        for L in range(1, T + 1):
            p = tuple(L * c for c in u_plus)
            m = tuple(L * c for c in u_minus)
            mu_i[p] += 1.0 / (2 * T)
            mu_i[m] += 1.0 / (2 * T)
            nu_i[p] += 1.0 / (2 * T)
            nu_i[m] -= 1.0 / (2 * T)
        mus.append(dict(mu_i))
        nus.append(dict(nu_i))

    mu_all = conv(conv(mus[0], mus[1]), mus[2])
    xi_other = conv(mus[1], mus[2])
    xi_0 = conv(nus[0], xi_other)
    one = {(0, 0): 1.0}
    one_minus_mu0 = add_m(one, mus[0], -1.0)

    for K in range(1, 5):
        geom = {}
        pwr = one
        for _ in range(K):
            geom = add_m(geom, pwr, 1.0)
            pwr = conv(pwr, one_minus_mu0)
        xi_tilde = conv(conv(nus[0], geom), mu_all)
        lhs = add_m(xi_0, xi_tilde, -1.0)
        rhs = conv(conv(nus[0], pwr), xi_other)
        assert l1_norm(add_m(lhs, rhs, -1.0)) < 1e-12

    # 2) Verify exact telescoping word expansion + negative-letter early-stop expansion
    #    on a concrete word of signed letters from a1=(1,0), a2=(0,1)
    a1, a2 = (1, 0), (0, 1)
    word = [a1, (-1, 0), a2, (0, -1), a1, (-1, 0), a2]
    m = len(word)
    T_ops = [shift_m(w) for w in word]
    d_ops = [diff_m(w) for w in word]
    D1, D2 = diff_m(a1), diff_m(a2)
    full_word = one
    for op in T_ops:
        full_word = conv(full_word, op)

    for K in range(1, 5):
        # Telescoping sum
        low = {}
        for l in range(K):
            for S in itertools.combinations(range(m), l):
                prod = one
                for idx in S:
                    prod = conv(prod, d_ops[idx])
                low = add_m(low, prod, 1.0)
        rem = {}
        for S in itertools.combinations(range(m), K):
            prod = one
            for idx in S:
                prod = conv(prod, d_ops[idx])
            for q in range(max(S) + 1, m):
                prod = conv(prod, T_ops[q])
            rem = add_m(rem, prod, 1.0)
        assert l1_norm(add_m(full_word, add_m(low, rem, 1.0), -1.0)) < 1e-12

        # Early-stop negative-letter expansion of each low term
        kept_poly = {}
        extra_rems = {}
        for l in range(K):
            for S in itertools.combinations(range(m), l):
                # Express prod_{idx in S} d_ops[idx] = (-1)^{l_-} (prod t_{-b_u}) (prod D_{j_r})
                sign = 1.0
                neg_bases = []
                d_part = one
                for idx in S:
                    w = word[idx]
                    if w in (a1, a2):
                        d_part = conv(d_part, diff_m(w))
                    else:
                        pos = tuple(-c for c in w)
                        sign = -sign
                        neg_bases.append(pos)
                        d_part = conv(d_part, diff_m(pos))
                # Recursively peel off neg_bases stopping at total degree K
                stack = [(sign, l, d_part, neg_bases)]
                while stack:
                    sgn, deg, cur_d, nb = stack.pop()
                    if not nb:
                        assert deg < K
                        kept_poly = add_m(kept_poly, cur_d, sgn)
                        continue
                    base = nb[0]
                    rest = nb[1:]
                    Db = diff_m(base)
                    t_neg = shift_m(tuple(-c for c in base))
                    need = K - deg
                    assert need >= 1
                    # t_{-base} = sum_{e=0}^{need-1} (-Db)^e + (-Db)^need * t_{-base}
                    pwr = one
                    for e in range(need):
                        stack.append((sgn * ((-1.0) ** e), deg + e, conv(cur_d, pwr), rest))
                        pwr = conv(pwr, Db)
                    # Remainder has exact degree K in D's times translation by -base and -rest
                    rem_term = conv(conv(cur_d, pwr), t_neg)
                    for rbase in rest:
                        rem_term = conv(rem_term, shift_m(tuple(-c for c in rbase)))
                    extra_rems = add_m(extra_rems, rem_term, sgn * ((-1.0) ** need))

        assert l1_norm(add_m(low, add_m(kept_poly, extra_rems, 1.0), -1.0)) < 1e-12
    print("[PASS] test_section4_marked_and_telescoping_identities")


# ---------------------------------------------------------------------------
# 4. Section 6: Hypercontractive / decoupled bilinear moment bound
# ---------------------------------------------------------------------------
def test_section6_bilinear_moments():
    n = 4
    rng = random.Random(123)
    matrices = [
        [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)],  # identity
        [[1.0 for _ in range(n)] for _ in range(n)],  # all-ones (rank 1)
        [[rng.gauss(0, 1) for _ in range(n)] for _ in range(n)],
    ]
    all_signs = list(itertools.product((-1, 1), repeat=n))
    for A in matrices:
        frob = math.sqrt(sum(A[i][j] ** 2 for i in range(n) for j in range(n)))
        A = [[A[i][j] / frob for j in range(n)] for i in range(n)]
        vals = []
        for x in all_signs:
            for y in all_signs:
                v = sum(x[i] * A[i][j] * y[j] for i in range(n) for j in range(n))
                vals.append(v)
                assert abs(v) <= n + 1e-12
        for l in (1, 2, 3, 4):
            mom = sum(v ** (2 * l) for v in vals) / len(vals)
            lp = mom ** (1.0 / (2 * l))
            assert lp <= 2 * l + 1e-12
            tail = sum(1 for v in vals if abs(v) > 2 * math.e * l) / len(vals)
            assert tail <= math.exp(-2 * l) + 1e-12
    print("[PASS] test_section6_bilinear_moments")


# ---------------------------------------------------------------------------
# 5. Section 1/7 Scope Counterexample: Layer-2 softmax decision list weight explosion
# ---------------------------------------------------------------------------
def test_layer2_decision_list_weight_explosion():
    # Alternating decision list of length L:
    # Output = +1 if highest set bit k in {1..L} is odd, -1 if even or all-zero.
    # 1) Verify a single layer-2 normalized softmax read with v in {-1,+1}, theta=0,
    #    and weights w_k = (2L)^k achieves constant margin >= 1/2 on ALL 2^L inputs.
    L = 10
    base = 2 * L
    for mask in range(1 << L):
        bits = [(mask >> k) & 1 for k in range(L)]  # k=0..L-1 corresponds to level 1..L
        # True output
        highest = -1
        for k in range(L):
            if bits[k]:
                highest = k
        target = 1 if (highest >= 0 and (highest + 1) % 2 == 1) else -1

        # Layer-2 normalized read: one default sentinel with weight 1, value -1,
        # plus for each active bit k, weight base^(k+1), value +1 (odd k+1) or -1 (even k+1)
        num = -1.0
        den = 1.0
        for k in range(L):
            if bits[k]:
                w = float(base ** (k + 1))
                v = 1.0 if ((k + 1) % 2 == 1) else -1.0
                num += w * v
                den += w
        read = num / den
        assert target * read >= 0.5, f"Margin failed at mask={mask}: {read}"

    # 2) Verify the exact Fibonacci lower bound a_k >= 2 * F_k on ANY linear threshold
    #    sum_{k=1}^L w_k b_k + c >= 1 (YES) / <= -1 (NO) by checking the witness recurrence.
    #    For any valid (w, c), we proved:
    #      a_1 = w_1 >= 2, -w_2 >= 2,
    #      odd k >= 3: w_k >= 2 + sum_{j<k even} (-w_j)
    #      even k >= 4: -w_k >= 2 + sum_{3<=j<k odd} w_j
    a = [0] * (L + 1)
    a[1] = 2
    a[2] = 2
    for k in range(3, L + 1):
        if k % 2 == 1:
            a[k] = 2 + sum(a[j] for j in range(2, k, 2))
        else:
            a[k] = 2 + sum(a[j] for j in range(3, k, 2))
    fib = [0, 1, 1]
    while len(fib) <= L:
        fib.append(fib[-1] + fib[-2])
    for k in range(1, L + 1):
        assert a[k] == 2 * fib[k]
    # Note: for L = (log N)^2, 2*F_L = Omega(phi^{(log N)^2}) = N^{Omega(log N)} (super-polynomial!)
    print(f"[PASS] test_layer2_decision_list_weight_explosion (L={L}: min weight >= {a[L]} = 2*F_{L})")


# ---------------------------------------------------------------------------
# 6. Section 8: Fresh-target 2-head solver & equidistant-neighbor failure mode
# ---------------------------------------------------------------------------
def test_section8_fresh_target_and_equidistant_trap():
    N, T = 200, 3
    n = N // (4 * T)
    h = n * n
    C = 4.0 * math.log(N)
    rng = random.Random(99)

    for _ in range(30):
        X = [rng.randint(0, 1) for _ in range(n)]
        Y = [rng.randint(0, 1) for _ in range(n)]
        L = [rng.randint(1, T) for _ in range(n)]
        Lp = [rng.randint(1, T) for _ in range(n)]
        L_fill = N - 1 - sum(L) - sum(Lp)
        u, v = rng.randrange(n), rng.randrange(n)

        # Head A: k(A_i^+-) = i, sentinel k = -1 for B, filler, target; v = 1[plus class]
        numA = denA = 0.0
        for i in range(n):
            w = math.exp(-C * (i - u) ** 2)
            denA += L[i] * w
            numA += L[i] * w * X[i]
        other_cnt = sum(Lp) + L_fill + 1
        denA += other_cnt * math.exp(-C * (-1 - u) ** 2)
        readA = numA / denA
        assert (readA > 0.5) == (X[u] == 1)

        # Head B: symmetric
        numB = denB = 0.0
        for j in range(n):
            w = math.exp(-C * (j - v) ** 2)
            denB += Lp[j] * w
            numB += Lp[j] * w * Y[j]
        other_cnt_B = sum(L) + L_fill + 1
        denB += other_cnt_B * math.exp(-C * (-1 - v) ** 2)
        readB = numB / denB
        assert (readB > 0.5) == (Y[v] == 1)

    # Verify the equidistant-neighbor safeguard remark in Section 8:
    # If A_u^+ = 3h + u is MISSING (X_u=0), but A_{u-1}^+ = 3h+u-1 and A_{u+1}^+ = 3h+u+1
    # are BOTH present with equal counts L_{u-1} = L_{u+1}, then raw softmax average of y
    # around z = 3h+u equals z to within O(e^{-C})!
    u = 5
    z = 3 * h + u
    num = den = 0.0
    for y_val, cnt in [(z - 1, 2), (z + 1, 2), (2 * h + u, 1)]:
        w = math.exp(-C * (y_val - z) ** 2)
        num += cnt * w * y_val
        den += cnt * w
    avg_y = num / den
    assert abs(avg_y - z) < 1e-12, "Equidistant neighbors should fool unsafeguarded value-y average!"
    print("[PASS] test_section8_fresh_target_and_equidistant_trap")


# ---------------------------------------------------------------------------
# 7. Sharper exponent tools: 3-uniform B-spline Hellinger bound + Hardy barrier + Bessel bound
# ---------------------------------------------------------------------------
def bspline3_pmf(r):
    """PMF of L = U1 + U2 + U3 - 2 on {1, ..., 3r - 2} for U_i ~ Unif({1..r})."""
    counts = defaultdict(int)
    # Convolve uniform({0..r-1}) three times via DP
    p1 = {k: 1 for k in range(r)}
    p2 = defaultdict(int)
    for a in range(r):
        for b in range(r):
            p2[a + b] += 1
    p3 = defaultdict(int)
    for k, c in p2.items():
        for a in range(r):
            p3[k + a] += c
    tot = float(r ** 3)
    return {k + 1: c / tot for k, c in p3.items()}


def hellinger_1_minus_H(pmf):
    keys = set(pmf.keys()) | {k + 1 for k in pmf.keys()}
    H = sum(math.sqrt(pmf.get(k, 0.0) * pmf.get(k - 1, 0.0)) for k in keys)
    return 1.0 - H


def test_sharper_exponent_ingredients():
    # 1) Check exact 1 - H(p, t_1 p) <= 5 / (4 r^2) and Hardy lower bound >= 1 / (8 mu^2)
    for r in (4, 8, 16, 32, 64):
        pmf = bspline3_pmf(r)
        T = 3 * r - 2
        mu = sum(k * p for k, p in pmf.items())
        dH = hellinger_1_minus_H(pmf)
        assert dH <= 5.0 / (4.0 * r * r) + 1e-15, f"Upper bound failed at r={r}: {dH}"
        assert dH >= 1.0 / (8.0 * mu * mu) - 1e-15, f"Hardy lower bound failed at r={r}: {dH}"
        # Check s-coordinate TV overlap >= 3/4 whenever T >= 22 * sqrt(s)
        if T >= 22:
            s = int((T / 22.0) ** 2)
            assert s >= 1 and T >= 22.0 * math.sqrt(s)
            H_s = (1.0 - dH) ** s
            tv_upper = math.sqrt(max(0.0, 1.0 - H_s * H_s))
            overlap_lower = 1.0 - tv_upper
            assert overlap_lower >= 0.75, f"Overlap bound failed at r={r}, s={s}: {overlap_lower}"

    # 2) Check discrete Bessel / Parseval Frobenius bound on Delta_i x xi'_j:
    #    For any bounded f: Z^d x Z^d -> [-M, M] and any signed measures Delta_i with ||Delta_i||_1 <= eps,
    #    ||(int f d(Delta_i x xi'_j))_{i,j}||_F <= sqrt(n) * M * eps (saving sqrt(n) over naive n*M*eps!).
    n = 5
    T = 2
    rng = random.Random(2026)
    # Build Bob columns v_{j, +-}, compute exact xi'_j on Z^1
    v_cols = [(rng.choice((-1, 0, 1)), rng.choice((-1, 0, 1))) for _ in range(n)]
    # Exact joint distribution of (y, S_B)
    all_y = list(itertools.product((-1, 1), repeat=n))
    all_L = list(itertools.product(range(1, T + 1), repeat=n))
    xi_p = [defaultdict(float) for _ in range(n)]
    wt = 1.0 / (len(all_y) * len(all_L))
    for y in all_y:
        for L in all_L:
            sb = sum(L[j] * (v_cols[j][1] if y[j] == 1 else v_cols[j][0]) for j in range(n))
            for j in range(n):
                xi_p[j][sb] += y[j] * wt

    # Random signed measures Delta_i on {0, 1, 2} with ||Delta_i||_1 = eps = 0.1
    eps = 0.1
    Deltas = []
    for _ in range(n):
        raw = [rng.gauss(0, 1) for _ in range(3)]
        norm = sum(abs(x) for x in raw)
        Deltas.append({k: eps * raw[k] / norm for k in range(3)})
    # Random bounded f(sA, sB) in [-M, M]
    M_val = 3.0
    sb_vals = sorted(set().union(*(d.keys() for d in xi_p)))
    f = {(sa, sb): rng.uniform(-M_val, M_val) for sa in range(3) for sb in sb_vals}

    frob_sq = 0.0
    for i in range(n):
        for j in range(n):
            val = sum(
                f[(sa, sb)] * Deltas[i][sa] * xi_p[j][sb]
                for sa in range(3)
                for sb in xi_p[j]
            )
            frob_sq += val * val
    assert math.sqrt(frob_sq) <= math.sqrt(n) * M_val * eps + 1e-12
    print("[PASS] test_sharper_exponent_ingredients")


def opt_beta(a, tau_coeff, err_const, use_total_deg=False):
    """Exact supremum of achievable beta under exponent constraints."""
    best = (0.0, 0, 0.0, 0.0)
    k_max = max(80, 10 * (int(a) + 5))
    for K in range(2, k_max):
        lo, hi = 0.0, 0.25
        for _ in range(60):
            beta = 0.5 * (lo + hi)
            tau = tau_coeff * beta
            rho1 = (1.0 - tau) / 2.0 - beta
            if use_total_deg:
                rho2 = (1.0 - tau) - K * beta
                rho = min(rho1, rho2)
                ok_d = (rho > 0.0) and ((K - 1) * beta <= 1.0 - tau)
            else:
                rho = rho1
                ok_d = (rho > 0.0) and ((K - 1) * beta <= (1.0 - tau) / 2.0)
            ok_e = K * (rho / 2.0 - beta - tau) >= err_const * (1.0 - tau) + a
            if ok_d and ok_e:
                lo = beta
            else:
                hi = beta
        if lo > best[0]:
            tau = tau_coeff * lo
            rho = min((1.0 - tau) / 2.0 - lo, (1.0 - tau) - K * lo) if use_total_deg else (1.0 - tau) / 2.0 - lo
            best = (lo, K, tau, rho)
    return best


def test_exponent_checks_and_table():
    # Verify exact constants of smoothing.md Theorem (lines 20-23, 87-95, 153-159)
    for a in [1, 2, 3, 4, 5, 6, 10, 20, 50]:
        K = math.ceil(6 * (a + 2))
        beta = min(0.01, 0.45 / K)
        if 1 <= a <= 5:
            assert abs(beta - 0.01) < 1e-15
        tau = 0.03
        rho = 0.45
        assert tau > beta  # T >= 4s
        assert rho + beta < (1.0 - tau) / 2.0  # dim U_z <= N^{0.46} < N^{0.485}
        assert (K - 1) * beta < (1.0 - tau) / 2.0  # monomials < N^{0.45}
        assert 2 * max(rho + beta, (K - 1) * beta) < 1.0 - tau  # dim S = o(n^2/log^2 N)
        assert 0.5 * rho - beta - tau >= 0.185 - 1e-12
        assert K * (0.5 * rho - beta - tau) > 2.0 * (1.0 - tau) + a

    # Check sharp exponent table across improvement tiers
    print("Exponent supremum comparison (a_out = output magnitude/gap exponent):")
    print("a_out | doc_beta | retune_only     | +Bessel         | +3U_smooth      | +totdeg+Bessel+3U")
    for a in [0, 1, 2, 3, 5, 10, 20, 50]:
        doc_b = min(0.01, 0.45 / math.ceil(6 * (a + 2))) if a >= 1 else 0.01
        b1 = opt_beta(a, 1.0, 2.0, False)
        b2 = opt_beta(a, 1.0, 1.5, False)
        b3 = opt_beta(a, 0.5, 1.5, False)
        b4 = opt_beta(a, 0.5, 1.5, True)
        assert b4[0] >= b3[0] >= b2[0] >= b1[0] > doc_b
        # Also verify auxiliary total-degree cutoff L for b4 (+totdeg+Bessel+3U)
        beta4, K4, tau4, rho4 = b4
        eta_exp = rho4 / 2.0 - beta4 - tau4
        L4 = max(K4 - 1, math.ceil((2.0 * (1.0 - tau4) + a) / eta_exp) - 1)
        assert L4 * beta4 < 1.0 - tau4 - 1e-6, f"Auxiliary L check failed at a={a}"
        print(
            f"{a:5d} | {doc_b:8.5f} | {b1[0]:.5f} (K={b1[1]:3d}) | "
            f"{b2[0]:.5f} (K={b2[1]:3d}) | {b3[0]:.5f} (K={b3[1]:3d}) | {b4[0]:.5f} (K={b4[1]:3d})"
        )
    print("[PASS] test_exponent_checks_and_table")


if __name__ == "__main__":
    test_section2_match3_family()
    test_section3_quotient_basis_and_dissociation()
    test_section4_overlap_and_binomial_norm()
    test_section4_marked_and_telescoping_identities()
    test_section6_bilinear_moments()
    test_layer2_decision_list_weight_explosion()
    test_section8_fresh_target_and_equidistant_trap()
    test_sharper_exponent_ingredients()
    test_exponent_checks_and_table()
    print("ALL 8 AUDIT REGRESSION TESTS PASSED.")
