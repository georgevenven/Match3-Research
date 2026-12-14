#!/usr/bin/env python3
"""Standalone stdlib-only deterministic verification suite for sprint/binary.md.

Verifies:
  1. Complementary pairs, fixed-bit carries, anti-ghost tags, aligned encoding.
  2. Exact multilinear reductions (y_i^2 = y_i), exact score & weight ranks,
     high-precision relative Taylor bounds with huge exponents, and t-order bound.
  3. Exact conditional distributions over full enumeration, including adversarial
     x-varying bad-bit maps I_x, and non-uniformity on target T and pairs.
  4. Pre-tape selection (exact Fubini averaging, Markov capping, subcube
     restriction retaining exceptional senders, finite linear feasibility).
  5. Hypergeometric entropy exponents (exact symmetric mean inequality, exact
     hypergeometric Chernoff tails, binomial entropy bound, Eqs. (3) and (4),
     c=1/2 positivity, o(log N) limit to 1/2, literal-bit-key example).
  6. Adversarial tests of false extensions (dense linear scores, rank-3 logits
     forcing full weight rank 2^{m0}, per-weight flooring vs post-mean flooring,
     p0 >= 1/2 and beta <= p0, target/pair/post-sample violations, M < 54L
     ghost triples, uncentered Taylor / unseparated g_x, t=0 score-rank edge).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

# ---------------------------------------------------------------------------
# Exact rational linear algebra & multilinear polynomial helpers
# ---------------------------------------------------------------------------


def rank_fraction(matrix):
    """Exact rank over Q via Gaussian elimination with Fraction."""
    if not matrix or not matrix[0]:
        return 0
    rows = [list(r) for r in matrix]
    nrows = len(rows)
    ncols = len(rows[0])
    rank = 0
    for col in range(ncols):
        pivot = None
        for r in range(rank, nrows):
            if rows[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        piv_val = rows[rank][col]
        piv_row = rows[rank]
        for r in range(rank + 1, nrows):
            factor = rows[r][col]
            if factor != 0:
                scale = factor / piv_val
                row_r = rows[r]
                for c in range(col, ncols):
                    row_r[c] -= scale * piv_row[c]
        rank += 1
        if rank == nrows:
            break
    return rank


def poly_add(p, q):
    out = dict(p)
    for m, v in q.items():
        nv = out.get(m, 0) + v
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def poly_scale(p, scalar):
    if scalar == 0:
        return {}
    return {m: v * scalar for m, v in p.items()}


def poly_mul_boolean(p, q):
    """Multiply two multilinear polynomials and reduce via y_i^2 = y_i."""
    out = {}
    for m1, v1 in p.items():
        for m2, v2 in q.items():
            m = m1 | m2
            nv = out.get(m, 0) + v1 * v2
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
    return out


def poly_eval_bits(p, y_mask):
    """Evaluate multilinear polynomial p at bitstring integer y_mask."""
    total = 0
    for m, v in p.items():
        if (y_mask & m) == m:
            total += v
    return total


def indicator_poly(indices, values_on_subset, zero_val, one_val):
    """Exact multilinear expansion of arbitrary f(y_I) via point indicators."""
    s = len(indices)
    total = {}
    for bits in range(1 << s):
        val = values_on_subset[bits]
        if val == 0:
            continue
        term = {0: val}
        for pos, idx in enumerate(indices):
            bit_mask = 1 << idx
            if (bits >> pos) & 1:
                factor = {bit_mask: one_val}
            else:
                factor = {0: one_val, bit_mask: -one_val}
            term = poly_mul_boolean(term, factor)
        total = poly_add(total, term)
    return total


def poly_degree(p):
    if not p:
        return 0
    return max(m.bit_count() for m in p)


def T_m(m, j):
    return sum(math.comb(m, i) for i in range(min(j, m) + 1))


def H2(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def D2(u, v):
    assert 0.0 < v < 1.0 and 0.0 <= u <= 1.0
    t1 = 0.0 if u == 0.0 else u * math.log2(u / v)
    t2 = 0.0 if u == 1.0 else (1.0 - u) * math.log2((1.0 - u) / (1.0 - v))
    return t1 + t2


def hypergeom_pmf_exact(l, K, m0, h):
    if h < 0 or h > K or h > m0 or (m0 - h) > (l - K):
        return Fraction(0)
    return Fraction(math.comb(K, h) * math.comb(l - K, m0 - h), math.comb(l, m0))


def hypergeom_tail_gt_exact(l, K, m0, s):
    return sum(
        (hypergeom_pmf_exact(l, K, m0, h) for h in range(s + 1, min(K, m0) + 1)),
        Fraction(0),
    )


def popcount(x):
    return x.bit_count()


def decimal_taylor_exp(z, t_deg):
    """Evaluate sum_{k=0}^{t_deg} z^k / k! safely in Decimal (handles z=0)."""
    total = Decimal(1)
    term = Decimal(1)
    for k in range(1, t_deg + 1):
        term = term * z / Decimal(k)
        total += term
    return total


# ---------------------------------------------------------------------------
# TEST 1: Complementary pairs, fixed-bit carries, anti-ghost tags
# ---------------------------------------------------------------------------


def test_1_complementary_pairs_and_tags():
    print("=" * 76)
    print("TEST 1: Complementary Pairs, Fixed-Bit Carries & Anti-Ghost Tags")
    print("=" * 76)

    # 1A. Exhaustive triple & pair checks with adversarial fixed-bit carries
    exhaustive_configs = 0
    exhaustive_triples = 0
    max_carry_overflows = 0

    for l, M_list in [(4, [100 * 16, 7**4]), (5, [100 * 32, 8**4])]:
        L = 1 << l
        full_mask = L - 1
        # Test multiple free-bit sets J of varying sizes and carry topologies
        J_list = [
            tuple(range(0, 2)),           # low contiguous
            tuple(range(l - 2, l)),       # high contiguous
            tuple(range(0, l, 2)),        # interleaved even
            tuple(range(1, l, 2)),        # interleaved odd
            (0, l - 1),                   # boundary bits
        ]
        for M in M_list:
            assert M >= 100 * L
            for J in J_list:
                m0 = len(J)
                D0 = sum(1 << i for i in J)
                fixed_mask = full_mask ^ D0
                # Adversarial fixed-bit choices inducing maximal & asymmetric carries
                fixed_pairs = [
                    (0, 0),
                    (fixed_mask, fixed_mask),   # maximal carries everywhere
                    (fixed_mask, 0),            # asymmetric
                    (0, fixed_mask),            # asymmetric reversed
                    (fixed_mask & 0x5555, fixed_mask & 0xAAAA),
                    (fixed_mask & 0x5555, fixed_mask & 0x5555),
                ]
                for cA, cB in fixed_pairs:
                    assert (cA & D0) == 0 and (cB & D0) == 0
                    S_star = 16 * L + cA + cB + D0
                    if cA + cB + D0 >= L:
                        max_carry_overflows += 1
                    T = (-S_star) % M

                    # Build subcube elements
                    A_sub = []
                    B_sub = []
                    for v in range(1 << m0):
                        yv = sum((1 << J[idx]) for idx in range(m0) if (v >> idx) & 1)
                        a_el = 4 * L + cA + yv
                        b_el = 12 * L + cB + (D0 - yv)
                        assert 4 * L <= a_el < 5 * L
                        assert 12 * L <= b_el < 13 * L
                        assert a_el + b_el == S_star
                        assert (a_el + b_el + T) % M == 0
                        A_sub.append(a_el)
                        B_sub.append(b_el)

                    # Disjointness of A_sub, B_sub, {T}
                    all_elems = A_sub + B_sub + [T]
                    assert len(set(all_elems)) == len(all_elems)

                    # Exhaustive check of ALL ordered triples in (A_sub U B_sub U {T})^3
                    valid_set = set()
                    for v in range(1 << m0):
                        for perm in itertools.permutations((A_sub[v], B_sub[v], T)):
                            valid_set.add(perm)

                    found_triples = set()
                    for x in all_elems:
                        for y in all_elems:
                            need = (-x - y) % M
                            if need in all_elems:
                                found_triples.add((x, y, need))
                                exhaustive_triples += 1
                    assert found_triples == valid_set, (
                        f"Ghost triple found for l={l}, M={M}, J={J}, cA={cA}, cB={cB}"
                    )

                    # Check pair sums equal to S_star mod M
                    for x in all_elems:
                        for y in all_elems:
                            if (x + y) % M == S_star % M:
                                assert (x, y, T) in valid_set
                    exhaustive_configs += 1

    # 1B. Full-alphabet triple separation check (l=4, M=100L) across ALL of A U B U {T}
    l = 4
    L = 16
    M = 100 * L
    A_full = list(range(4 * L, 5 * L))
    B_full = list(range(12 * L, 13 * L))
    for S_star in [16 * L, 17 * L - 1, 18 * L - 2]:
        T = (-S_star) % M
        U = A_full + B_full + [T]
        U_set = set(U)
        for x in U:
            for y in U:
                z = (-x - y) % M
                if z in U_set:
                    triple = sorted((x, y, z))
                    # Must be one from A, one from B, and T
                    assert (
                        4 * L <= triple[0] < 5 * L
                        and 12 * L <= triple[1] < 13 * L
                        and triple[2] == T
                        and triple[0] + triple[1] == S_star
                    )

    # 1C. Aligned non-disjointness encoding (3n pairs, repeated symbols, reuse vs no-reuse)
    l_enc = 6
    L_enc = 1 << l_enc
    M_enc = 100 * L_enc
    J_enc = (0, 2, 3, 5)  # m0 = 4 -> 16 pairs >= 3n = 9 for n = 3
    D0_enc = sum(1 << i for i in J_enc)
    fixed_enc = (L_enc - 1) ^ D0_enc
    cA_enc = fixed_enc  # maximal carries into J_enc
    cB_enc = fixed_enc
    S_enc = 16 * L_enc + cA_enc + cB_enc + D0_enc
    T_enc = (-S_enc) % M_enc
    assert cA_enc + cB_enc + D0_enc > L_enc  # genuine carry past bit l-1

    pairs_enc = []
    for v in range(9):
        yv = sum((1 << J_enc[idx]) for idx in range(4) if (v >> idx) & 1)
        pairs_enc.append((4 * L_enc + cA_enc + yv, 12 * L_enc + cB_enc + (D0_enc - yv)))

    n = 3
    # First n pairs: 1-bit alternatives; next n left: Alice 0-bit; last n right: Bob 0-bit
    alice_1 = [pairs_enc[i][0] for i in range(n)]
    bob_1 = [pairs_enc[i][1] for i in range(n)]
    alice_0 = [pairs_enc[n + i][0] for i in range(n)]
    bob_0 = [pairs_enc[2 * n + i][1] for i in range(n)]

    rng = random.Random(20261214)
    enc_instances = 0
    for x_bits in range(1 << n):
        for y_bits in range(1 << n):
            has_overlap = (x_bits & y_bits) != 0
            # Build multiset with repeated symbols (counts 1 + c_i)
            tokens = []
            for i in range(n):
                mult_a = 1 + rng.randrange(4)
                mult_b = 1 + rng.randrange(4)
                a_sym = alice_1[i] if ((x_bits >> i) & 1) else alice_0[i]
                b_sym = bob_1[i] if ((y_bits >> i) & 1) else bob_0[i]
                tokens.extend([a_sym] * mult_a)
                tokens.extend([b_sym] * mult_b)
            tokens.extend([T_enc] * (1 + rng.randrange(4)))

            tok_set = set(tokens)
            # With reuse
            hit_reuse = any(
                ((-a - b) % M_enc) in tok_set for a in tok_set for b in tok_set
            )
            # Without reuse (distinct indices)
            hit_distinct = False
            ntok = len(tokens)
            for i1 in range(ntok):
                for i2 in range(i1 + 1, ntok):
                    need = (-tokens[i1] - tokens[i2]) % M_enc
                    if need in tok_set:
                        for i3 in range(i2 + 1, ntok):
                            if tokens[i3] == need:
                                hit_distinct = True
                                break
                    if hit_distinct:
                        break
                if hit_distinct:
                    break

            assert hit_reuse == has_overlap
            assert hit_distinct == has_overlap
            enc_instances += 1

    # 1D. Large-N arithmetic carry & tag separation check (exact big ints)
    large_checks = 0
    for N in [10, 50, 100, 10**4, 10**9]:
        M_big = N**4
        l_big = (M_big // 100).bit_length() - 1
        L_big = 1 << l_big
        assert 100 * L_big <= M_big < 200 * L_big
        m0_big = max(2, l_big // 3)
        J_big = [i for i in range(0, l_big, max(1, l_big // m0_big))][:m0_big]
        D0_big = sum(1 << i for i in J_big)
        fixed_big = ((1 << l_big) - 1) ^ D0_big
        S_big = 16 * L_big + fixed_big + fixed_big + D0_big
        assert 16 * L_big <= S_big <= 18 * L_big - 2
        T_big = (-S_big) % M_big
        # Distance of all non-(A,B,T) triple types from 0 mod M_big
        # A+A+T in (-10L, -6L), B+B+T in (6L, 10L), A+T+T in (-32L, -27L),
        # B+T+T in (-24L, -19L), T+T+T in (-54L, -48L), A/B triples in [12L, 39L).
        assert 39 * L_big < M_big and 54 * L_big < M_big
        # Check uniqueness on random complementary pairs with maximal carries
        for _ in range(20):
            v1 = rng.randrange(1 << len(J_big))
            v2 = rng.randrange(1 << len(J_big))
            y1 = sum((1 << J_big[k]) for k in range(len(J_big)) if (v1 >> k) & 1)
            y2 = sum((1 << J_big[k]) for k in range(len(J_big)) if (v2 >> k) & 1)
            a1 = 4 * L_big + fixed_big + y1
            b2 = 12 * L_big + fixed_big + (D0_big - y2)
            assert ((a1 + b2 + T_big) % M_big == 0) == (v1 == v2)
            large_checks += 1

    print(
        f"  [1A] Exhaustive triple/pair checks with carries: {exhaustive_configs} configs, "
        f"{exhaustive_triples} valid triples, {max_carry_overflows} L-overflow carries  [PASS]"
    )
    print(
        f"  [1B] Full A U B U {{T}} anti-ghost separation (l=4, M=100L)  [PASS]"
    )
    print(
        f"  [1C] Aligned non-disjointness encoding (n=3, repeated symbols, reuse & distinct): "
        f"{enc_instances}/64 exact  [PASS]"
    )
    print(
        f"  [1D] Large-N (up to N=10^9) carry & uniqueness checks: {large_checks} pairs  [PASS]"
    )


# ---------------------------------------------------------------------------
# TEST 2: Exact multilinear reductions & relative Taylor with huge exponents
# ---------------------------------------------------------------------------


def test_2_multilinear_and_taylor():
    print("=" * 76)
    print("TEST 2: Exact Multilinear Reductions & Relative Taylor (Huge Exponents)")
    print("=" * 76)

    rng = random.Random(20261215)

    # 2A. Exact Fraction multilinear reduction & rank verification
    rank_cases = [
        (5, 1, 1, 2, 36),  # R = T_5(3) = 26 < 32
        (5, 2, 1, 1, 36),  # R = T_5(3) = 26 < 32
        (6, 0, 2, 1, 30),  # R = T_6(2) = 22 < 64
        (5, 1, 2, 1, 36),  # R = T_5(3) = 26 < 32
    ]
    exact_entries_checked = 0
    for m0, s, b, t, nrows in rank_cases:
        R = T_m(m0, s + b * t)
        assert R < (1 << m0)
        all_subsets_s = list(itertools.combinations(range(m0), s))
        monomials_b = [
            m for m in range(1 << m0) if popcount(m) <= b
        ]
        S_mat = []
        P_mat = []
        max_deg_P = 0
        max_deg_S = 0

        for r_idx in range(nrows):
            I_x = all_subsets_s[r_idx % len(all_subsets_s)]
            # Wild rational values for g_x and independent wild rational e^{g_x}
            # (simulating exact real g_x and exp(g_x) algebraically over Q)
            g_vals = [Fraction(rng.randint(-50, 50), 1) for _ in range(1 << s)]
            eg_vals = [Fraction(rng.randint(1, 10**6), 1) for _ in range(1 << s)]

            # Degree-b multilinear polynomial u_x with rational coefficients
            u_poly = {}
            for mono in monomials_b:
                coeff = Fraction(rng.randint(-3, 3), 4)
                if coeff != 0:
                    u_poly[mono] = coeff
            u_vals = [poly_eval_bits(u_poly, y) for y in range(1 << m0)]
            M_x = max(u_vals)
            u_shifted = poly_add(u_poly, {0: -M_x})

            # Exact multilinear expansion of S_x = g_x(y_{I_x}) + u_x(y)
            g_poly = indicator_poly(I_x, g_vals, Fraction(0), Fraction(1))
            S_poly = poly_add(g_poly, u_poly)
            max_deg_S = max(max_deg_S, poly_degree(S_poly))
            assert poly_degree(S_poly) <= min(s + b * t, m0)

            # Exact multilinear expansion of e^{g_x(y_{I_x})} * Q_t(u_x(y) - M_x)
            eg_poly = indicator_poly(I_x, eg_vals, Fraction(0), Fraction(1))
            Q_poly = {0: Fraction(1)}
            u_pow = {0: Fraction(1)}
            fact = 1
            for k in range(1, t + 1):
                fact *= k
                u_pow = poly_mul_boolean(u_pow, u_shifted)
                Q_poly = poly_add(Q_poly, poly_scale(u_pow, Fraction(1, fact)))
            P_poly = poly_mul_boolean(eg_poly, Q_poly)
            max_deg_P = max(max_deg_P, poly_degree(P_poly))
            assert poly_degree(P_poly) <= min(s + b * t, m0)

            # Verify exact identity at all 2^{m0} bitstrings
            S_row = []
            P_row = []
            for y in range(1 << m0):
                sub_bits = 0
                for pos, idx in enumerate(I_x):
                    if (y >> idx) & 1:
                        sub_bits |= 1 << pos
                s_direct = g_vals[sub_bits] + u_vals[y]
                z = u_vals[y] - M_x
                q_direct = sum(
                    (z**k) / Fraction(math.factorial(k)) for k in range(t + 1)
                )
                p_direct = eg_vals[sub_bits] * q_direct
                assert poly_eval_bits(S_poly, y) == s_direct
                assert poly_eval_bits(P_poly, y) == p_direct
                S_row.append(s_direct)
                P_row.append(p_direct)
                exact_entries_checked += 1
            S_mat.append(S_row)
            P_mat.append(P_row)

        rk_S = rank_fraction(S_mat)
        rk_P = rank_fraction(P_mat)
        assert rk_S <= R and rk_P <= R
        print(
            f"  [2A] (m0={m0}, s={s}, b={b}, t={t}): R={R} < 2^m0={1<<m0}, "
            f"exact rank(S)={rk_S} <= R, rank(P)={rk_P} <= R, "
            f"deg(P)={max_deg_P} <= {s+b*t}  [PASS]"
        )

    # 2B. High-precision Decimal Taylor relative error with HUGE exponents
    getcontext().prec = 220
    # Test B0 = 0 (exact) and B0 in {0.1, 1, 5, 20} with g_x in [-1e5, +1e5], M_x = 1e5
    huge_cases = [
        (Decimal("0"), 0, Decimal("0")),
        (Decimal("0"), 1, Decimal("0")),
        (Decimal("0.1"), 20, None),
        (Decimal("1"), 40, None),
        (Decimal("5"), 60, None),
        (Decimal("20"), 120, None),
    ]
    m0_h = 4
    s_h = 2
    b_h = 1
    e_dec = Decimal(1).exp()

    for B0, t_deg, forced_bound in huge_cases:
        I_x = (0, 3)
        # Huge unrestricted g_x spanning [-100000, +100000] -> exp spans 10^{+-43429}
        g_vals = [
            Decimal("-100000"),
            Decimal("0"),
            Decimal("37500.25"),
            Decimal("100000"),
        ]
        # Degree-1 u_x with huge shift M_x = 100000 and oscillation exactly B0
        # Coefficients sum of abs = B0 -> oscillation = B0
        coeffs = [B0 * Decimal("0.4"), -B0 * Decimal("0.3"), B0 * Decimal("0.2"), -B0 * Decimal("0.1")]
        u_raw = {}
        u_raw[0] = Decimal("100000")
        for i in range(m0_h):
            if coeffs[i] != 0:
                u_raw[1 << i] = coeffs[i]
        u_vals = [poly_eval_bits(u_raw, y) for y in range(1 << m0_h)]
        M_x = max(u_vals)
        m_x = min(u_vals)
        osc = M_x - m_x
        assert abs(osc - B0) < Decimal("1e-180")

        # Build exact multilinear polynomial for P_x(y) = exp(g_x + M_x) * Q_t(u_x - M_x)
        egM_vals = [(gv + M_x).exp() for gv in g_vals]
        egM_poly = indicator_poly(I_x, egM_vals, Decimal(0), Decimal(1))
        u_shifted = poly_add(u_raw, {0: -M_x})

        Q_poly = {0: Decimal(1)}
        u_pow = {0: Decimal(1)}
        fact = 1
        for k in range(1, t_deg + 1):
            fact *= k
            u_pow = poly_mul_boolean(u_pow, u_shifted)
            Q_poly = poly_add(Q_poly, poly_scale(u_pow, Decimal(1) / Decimal(fact)))
        P_poly = poly_mul_boolean(egM_poly, Q_poly)
        assert poly_degree(P_poly) <= min(s_h + b_h * t_deg, m0_h)

        # Theoretical relative error bound from binary.md line 37
        if B0 == 0:
            paper_bound = Decimal(0)
            exact_rem_bound = Decimal(0)
        else:
            paper_bound = B0.exp() * (e_dec * B0 / Decimal(t_deg + 1)) ** (t_deg + 1)
            exact_rem_bound = B0.exp() * (B0 ** (t_deg + 1)) / Decimal(math.factorial(t_deg + 1))
            assert exact_rem_bound <= paper_bound

        max_rel_err = Decimal(0)
        max_cancel_diff = Decimal(0)
        for y in range(1 << m0_h):
            sub_bits = ((y >> I_x[0]) & 1) | (((y >> I_x[1]) & 1) << 1)
            W_xy = (g_vals[sub_bits] + u_vals[y]).exp()
            P_xy = poly_eval_bits(P_poly, y)
            rel_err = abs(P_xy - W_xy) / W_xy

            # Compare against g_x=0, M_x=0 relative error (exact cancellation check)
            z = u_vals[y] - M_x
            q_z = decimal_taylor_exp(z, t_deg)
            rel_ref = abs(q_z - z.exp()) / z.exp()
            max_cancel_diff = max(max_cancel_diff, abs(rel_err - rel_ref))
            max_rel_err = max(max_rel_err, rel_err)

        if B0 == 0:
            assert max_rel_err < Decimal("1e-180")
        else:
            assert max_rel_err <= exact_rem_bound <= paper_bound
        assert max_cancel_diff < Decimal("1e-150")
    print(
        "  [2B] Huge exponents (g_x in [-1e5,1e5], M_x=1e5, exp~10^+-43429): "
        "exact cancellation (<1e-150), all rel_err <= e^{B0}(eB0/(t+1))^{t+1}  [PASS]"
    )

    # 2C. Verify t = O_a(1 + B0 + ell / ln(2 + ell/(1+B0))) order bound across regimes
    order_checks = 0
    for a in [1, 2, 5]:
        # Explicit constant C_a = 4 * (40*a + 240)
        C_a = 4.0 * (40 * a + 240)
        for N in [10, 10**3, 10**9, 10**30]:
            ell = math.log(2.0 * N)
            target_log = -(40 * a + 240) * math.log(N)
            B0_grid = [
                0.0,
                1e-9,
                0.1,
                1.0,
                math.log(ell),
                math.sqrt(ell),
                ell / math.log(ell),
                ell,
                10.0 * ell,
                100.0 * ell,
            ]
            for B0 in B0_grid:
                t_val = max(
                    1,
                    math.ceil(
                        C_a * (1.0 + B0 + ell / math.log(2.0 + ell / (1.0 + B0)))
                    ),
                )
                if B0 > 0.0:
                    # Check both sufficient conditions from binary.md line 39
                    assert t_val + 1 >= 2.0 * math.e * B0
                    lhs = (t_val + 1) * math.log((t_val + 1) / (math.e * B0))
                    rhs = B0 + (40 * a + 240) * ell
                    assert lhs >= rhs
                    log_err = B0 - lhs
                    assert log_err <= -(40 * a + 240) * ell < target_log
                order_checks += 1
    print(
        f"  [2C] t = O_a(1 + B0 + ell/ln(2+ell/(1+B0))) verified across "
        f"{order_checks} (a, N, B0) regimes  [PASS]"
    )


# ---------------------------------------------------------------------------
# TEST 3: Exact conditional distributions incl. adversarial x-varying bits
# ---------------------------------------------------------------------------


def make_adversarial_Ix_maps(l, K):
    """Four distinct adversarial x-varying bad-bit maps x -> I_x (|I_x| <= K)."""
    subsets_K = list(itertools.combinations(range(l), K))

    def map_support(x):
        ones = [i for i in range(l) if (x >> i) & 1]
        zeros = [i for i in range(l) if not ((x >> i) & 1)]
        return tuple(sorted((ones + zeros)[:K]))

    def map_complement(x):
        zeros = [i for i in range(l) if not ((x >> i) & 1)]
        ones = [i for i in range(l) if (x >> i) & 1]
        return tuple(sorted((zeros + ones)[:K]))

    def map_hash(x):
        idx = ((x * 2654435761) ^ (x >> 1)) % len(subsets_K)
        return subsets_K[idx]

    def map_variable_size(x):
        # Variable size <= K depending on parity of popcount(x)
        base = map_hash(x)
        return base if (popcount(x) % 2 == 0) else base[:-1]

    return [
        ("support-biased", map_support, True),
        ("complement-biased", map_complement, True),
        ("hash-permuted", map_hash, True),
        ("parity-variable-size", map_variable_size, False),
    ]


def test_3_exact_conditional_distributions():
    print("=" * 76)
    print("TEST 3: Exact Conditional Distributions & Adversarial x-Varying Bits")
    print("=" * 76)

    # Full exact enumeration for l=5, m0=2, k=3 (10 * 64 * 24 = 15,360 outcomes)
    l = 5
    m0 = 2
    k = 3
    L = 1 << l
    M = 100 * L
    J_all = list(itertools.combinations(range(l), m0))
    num_J = len(J_all)
    n_out = 1 << (l - m0)
    v_tuples = list(itertools.permutations(range(1 << m0), k))
    total_outcomes = num_J * n_out * n_out * len(v_tuples)
    assert total_outcomes == 15360

    # Precompute bit-placement maps for each J
    J_info = []
    for j_idx, J in enumerate(J_all):
        out_bits = [i for i in range(l) if i not in J]
        D0 = sum(1 << i for i in J)
        in_map = [
            sum((1 << J[p]) for p in range(m0) if (v >> p) & 1)
            for v in range(1 << m0)
        ]
        out_map = [
            sum((1 << out_bits[p]) for p in range(l - m0) if (c >> p) & 1)
            for c in range(n_out)
        ]
        J_info.append((J, D0, in_map, out_map))

    # Count (endpoint_value, j_idx) for all k left and k right endpoints
    # Also count target T and pair (xA0, xA1), (xA0, xB0), (xA0, xB1)
    left_counts = [[[0] * num_J for _ in range(L)] for _ in range(k)]
    right_counts = [[[0] * num_J for _ in range(L)] for _ in range(k)]
    target_counts = {}
    pair_AA_counts = {}
    pair_AB_same_counts = {}
    pair_AB_diff_counts = {}

    for j_idx, (J, D0, in_map, out_map) in enumerate(J_info):
        for cA_bits in range(n_out):
            cA = out_map[cA_bits]
            for cB_bits in range(n_out):
                cB = out_map[cB_bits]
                S_star = 16 * L + cA + cB + D0
                T_val = (-S_star) % M
                t_arr = target_counts.get(T_val)
                if t_arr is None:
                    t_arr = [0] * num_J
                    target_counts[T_val] = t_arr
                t_arr[j_idx] += len(v_tuples)

                for v_tup in v_tuples:
                    xA = [cA | in_map[v] for v in v_tup]
                    xB = [cB | (D0 - in_map[v]) for v in v_tup]
                    for slot in range(k):
                        left_counts[slot][xA[slot]][j_idx] += 1
                        right_counts[slot][xB[slot]][j_idx] += 1

                    # Track joint pairs
                    p_aa = (xA[0], xA[1])
                    arr = pair_AA_counts.get(p_aa)
                    if arr is None:
                        arr = [0] * num_J
                        pair_AA_counts[p_aa] = arr
                    arr[j_idx] += 1

                    p_abs = (xA[0], xB[0])
                    arr = pair_AB_same_counts.get(p_abs)
                    if arr is None:
                        arr = [0] * num_J
                        pair_AB_same_counts[p_abs] = arr
                    arr[j_idx] += 1

                    p_abd = (xA[0], xB[1])
                    arr = pair_AB_diff_counts.get(p_abd)
                    if arr is None:
                        arr = [0] * num_J
                        pair_AB_diff_counts[p_abd] = arr
                    arr[j_idx] += 1

    # 3A. Verify EXACT uniformity of J conditional on every single endpoint x
    expected_cell = total_outcomes // (L * num_J)
    assert expected_cell * L * num_J == total_outcomes
    for slot in range(k):
        for x in range(L):
            for j_idx in range(num_J):
                assert left_counts[slot][x][j_idx] == expected_cell
                assert right_counts[slot][x][j_idx] == expected_cell
    print(
        f"  [3A] Full enumeration ({total_outcomes} states, l={l}, m0={m0}, k={k}): "
        f"Pr[J=J0 | x=a] = 1/{num_J} EXACT for all {2*k*L} (endpoint, label) pairs  [PASS]"
    )

    # 3B. Verify EXACT conditional & marginal distributions for adversarial x-varying I_x
    K = 2
    adv_maps = make_adversarial_Ix_maps(l, K)
    exact_hyp_K = [hypergeom_pmf_exact(l, K, m0, h) for h in range(m0 + 1)]

    for name, fn, fixed_size in adv_maps:
        for side_counts in (left_counts, right_counts):
            for slot in range(k):
                uncond_hist = [0] * (m0 + 1)
                for x in range(L):
                    Ix = set(fn(x))
                    cond_hist = [0] * (m0 + 1)
                    row_total = sum(side_counts[slot][x])
                    for j_idx, J in enumerate(J_all):
                        h = len(Ix.intersection(J))
                        cnt = side_counts[slot][x][j_idx]
                        cond_hist[h] += cnt
                        uncond_hist[h] += cnt
                    # Exact conditional hypergeometric check for this label x
                    for h in range(m0 + 1):
                        assert Fraction(cond_hist[h], row_total) == hypergeom_pmf_exact(
                            l, len(Ix), m0, h
                        )
                # Marginal check
                if fixed_size:
                    for h in range(m0 + 1):
                        assert Fraction(uncond_hist[h], total_outcomes) == exact_hyp_K[h]
                else:
                    # Stochastic domination by Hyp(l, K, m0)
                    for s in range(m0 + 1):
                        tail_emp = Fraction(sum(uncond_hist[s + 1 :]), total_outcomes)
                        tail_dom = sum(exact_hyp_K[s + 1 :], Fraction(0))
                        assert tail_emp <= tail_dom
    print(
        f"  [3B] All {len(adv_maps)} adversarial x-varying I_x maps: exact conditional "
        f"Hyp(l,|I_x|,m0) & marginal domination verified  [PASS]"
    )

    # 3C. Verify NON-uniformity of J conditional on Target T and on endpoint pairs
    even_targets = [T for T in target_counts if T % 2 == 0]
    assert len(even_targets) > 0
    for T in even_targets:
        counts = target_counts[T]
        # Since M is even and S* = 16L + cA + cB + D0, T even => S* even.
        # If 0 in J, then bit 0 of cA, cB are 0 and bit 0 of D0 is 1 => S* is ODD!
        # Hence Pr[0 in J | T even] MUST be 0 != m0/l!
        prob_0_in_J = Fraction(
            sum(counts[j_idx] for j_idx, J in enumerate(J_all) if 0 in J),
            sum(counts),
        )
        assert prob_0_in_J == 0

    # Pair non-uniformity checks
    aa_nonuniform = sum(
        1 for arr in pair_AA_counts.values() if len(set(arr)) > 1
    )
    abs_nonuniform = sum(
        1 for arr in pair_AB_same_counts.values() if len(set(arr)) > 1
    )
    abd_nonuniform = sum(
        1 for arr in pair_AB_diff_counts.values() if len(set(arr)) > 1
    )
    assert aa_nonuniform == len(pair_AA_counts)
    # For (xA[0], xB[0]), every pair except the L antipodal pairs (xA ^ xB == L-1) has non-uniform J!
    abs_uniform_pairs = [p for p, arr in pair_AB_same_counts.items() if len(set(arr)) == 1]
    assert len(abs_uniform_pairs) == L
    assert all((a ^ b) == (L - 1) for a, b in abs_uniform_pairs)
    assert abs_nonuniform == len(pair_AB_same_counts) - L
    assert abd_nonuniform > 0
    print(
        f"  [3C] Target exclusion & pair dependence confirmed: Pr[0 in J | T even] = 0 "
        f"!= {m0}/{l} ({len(even_targets)} even targets); pairs non-uniform "
        f"(AA:{aa_nonuniform}/{len(pair_AA_counts)}, AB_same:{abs_nonuniform}/{len(pair_AB_same_counts)}, "
        f"AB_diff:{abd_nonuniform}/{len(pair_AB_diff_counts)})  [PASS]"
    )


# ---------------------------------------------------------------------------
# TEST 4: Pre-tape selection, subcube restriction & finite linear feasibility
# ---------------------------------------------------------------------------


def test_4_pre_tape_selection():
    print("=" * 76)
    print("TEST 4: Pre-Tape Selection, Subcube Restriction & Linear Feasibility")
    print("=" * 76)

    # 4A. Exact Fubini averaging & pre-tape deterministic sample omega*
    # Parameters: l=6, m0=3, K=2 (p0=1/3), beta=0.45 in (1/3, 1/2), s=floor(beta*m0)=1
    # n=1 -> 3n=3 ordered pairs, 4n=4 private receivers: xA[0], xA[1], xB[0], xB[2]
    l = 6
    m0 = 3
    K = 2
    p0 = K / l
    beta = 0.45
    s = math.floor(beta * m0)
    assert p0 < beta < 0.5 and s == 1
    L = 1 << l
    r_reads = 2
    n_tapes = 15  # covers all C(6,2)=15 subsets so NO omega can dodge all tapes

    J_all = list(itertools.combinations(range(l), m0))
    num_J = len(J_all)
    subsets_K = list(itertools.combinations(range(l), K))
    n_out = 1 << (l - m0)  # 8
    v_triples = list(itertools.permutations(range(1 << m0), 3))  # 336

    # Build adversarial multi-tape, multi-read bad-bit tables I[tape][read][side][x]:
    # As tau runs over 0..14, each (q, side, x) cycles through all 15 K-subsets,
    # with x-varying and correlated offsets across reads/sides so every omega has E_tau > 0!
    I_table = []
    for tau in range(n_tapes):
        reads_arr = []
        for q in range(r_reads):
            side_arr = []
            for side in range(2):
                x_map = []
                for x in range(L):
                    idx = (tau + x * 3 + q * (popcount(x) % 2) + 2 * side) % len(
                        subsets_K
                    )
                    x_map.append(set(subsets_K[idx]))
                side_arr.append(x_map)
            reads_arr.append(side_arr)
        I_table.append(reads_arr)

    # Precompute exception count per (j_idx, side, x): exc_sum_over_tapes[j_idx][side][x]
    # and per tape exc_per_tape[tau][j_idx][side][x]
    exc_per_tape = [
        [[[0] * L for _ in range(2)] for _ in range(num_J)] for _ in range(n_tapes)
    ]
    exc_sum_tapes = [[[0] * L for _ in range(2)] for _ in range(num_J)]

    for j_idx, J in enumerate(J_all):
        J_set = set(J)
        for tau in range(n_tapes):
            for q in range(r_reads):
                for side in range(2):
                    xm = I_table[tau][q][side]
                    et = exc_per_tape[tau][j_idx][side]
                    es = exc_sum_tapes[j_idx][side]
                    for x in range(L):
                        if len(J_set.intersection(xm[x])) > s:
                            et[x] += 1
                            es[x] += 1

    # Exact averaging over ALL 20 * 8 * 8 * 336 = 430,080 samples omega via exact factorization
    # For fixed (j_idx, v0, v1, v2): E_tau[E(omega, tau)] = A_cost(cA) + B_cost(cB)
    total_omega = num_J * n_out * n_out * len(v_triples)
    assert total_omega == 430080

    sum_over_omega_and_tau = 0
    best_sum_tapes = None
    best_omega = None
    sum_by_tau = [0] * n_tapes

    for j_idx, J in enumerate(J_all):
        out_bits = [i for i in range(l) if i not in J]
        D0 = sum(1 << i for i in J)
        in_map = [
            sum((1 << J[p]) for p in range(m0) if (v >> p) & 1)
            for v in range(1 << m0)
        ]
        out_map = [
            sum((1 << out_bits[p]) for p in range(l - m0) if (c >> p) & 1)
            for c in range(n_out)
        ]
        es_A = exc_sum_tapes[j_idx][0]
        es_B = exc_sum_tapes[j_idx][1]

        for v0, v1, v2 in v_triples:
            y0, y1, y2 = in_map[v0], in_map[v1], in_map[v2]
            yb0, yb2 = D0 - y0, D0 - y2

            # Alice costs for all 8 cA_bits; Bob costs for all 8 cB_bits
            a_costs = [es_A[cA | y0] + es_A[cA | y1] for cA in out_map]
            b_costs = [es_B[cB | yb0] + es_B[cB | yb2] for cB in out_map]

            sum_a = sum(a_costs)
            sum_b = sum(b_costs)
            sum_over_omega_and_tau += n_out * sum_a + n_out * sum_b

            # Track best pre-tape omega*
            min_a = min(a_costs)
            min_b = min(b_costs)
            cand_sum = min_a + min_b
            if best_sum_tapes is None or cand_sum < best_sum_tapes:
                best_sum_tapes = cand_sum
                best_cA = out_map[a_costs.index(min_a)]
                best_cB = out_map[b_costs.index(min_b)]
                best_omega = (j_idx, best_cA, best_cB, v0, v1, v2)

            # Exact per-tape totals for Fubini check
            for tau in range(n_tapes):
                et_A = exc_per_tape[tau][j_idx][0]
                et_B = exc_per_tape[tau][j_idx][1]
                sa = sum(et_A[cA | y0] + et_A[cA | y1] for cA in out_map)
                sb = sum(et_B[cB | yb0] + et_B[cB | yb2] for cB in out_map)
                sum_by_tau[tau] += n_out * sa + n_out * sb

    # Verify exact Fubini identity and exact hypergeometric expectation
    exact_hyp_tail = hypergeom_tail_gt_exact(l, K, m0, s)  # 4/20 = 1/5
    expected_4nr = 4 * 1 * r_reads * exact_hyp_tail  # 8/5
    lhs_fubini = Fraction(sum_over_omega_and_tau, total_omega * n_tapes)
    rhs_fubini = sum((Fraction(st, total_omega) for st in sum_by_tau), Fraction(0)) / n_tapes
    assert lhs_fubini == rhs_fubini == expected_4nr
    # Even every single tape tau individually satisfies E_omega[E(omega, tau)] == 4nr * tail!
    for tau in range(n_tapes):
        assert Fraction(sum_by_tau[tau], total_omega) == expected_4nr

    # Verify pre-tape omega* attains 0 < E_tau_star <= 4nr * tail <= 4nr * 2^{-m0 D2(beta || p0)}
    E_tau_star = Fraction(best_sum_tapes, n_tapes)
    chernoff_bound = 4 * 1 * r_reads * (2.0 ** (-m0 * D2(beta, p0)))
    assert 0 < E_tau_star <= expected_4nr
    assert float(E_tau_star) <= chernoff_bound

    # Verify exact Markov capping on omega* across tapes (non-trivial positive counts)
    j_star, cA_star, cB_star, v0_s, v1_s, v2_s = best_omega
    J_star = J_all[j_star]
    D0_star = sum(1 << i for i in J_star)
    in_star = [
        sum((1 << J_star[p]) for p in range(m0) if (v >> p) & 1)
        for v in range(1 << m0)
    ]
    xA0, xA1 = cA_star | in_star[v0_s], cA_star | in_star[v1_s]
    xB0, xB2 = cB_star | (D0_star - in_star[v0_s]), cB_star | (D0_star - in_star[v2_s])
    tape_exc_counts = [
        exc_per_tape[tau][j_star][0][xA0]
        + exc_per_tape[tau][j_star][0][xA1]
        + exc_per_tape[tau][j_star][1][xB0]
        + exc_per_tape[tau][j_star][1][xB2]
        for tau in range(n_tapes)
    ]
    assert Fraction(sum(tape_exc_counts), n_tapes) == E_tau_star
    assert max(tape_exc_counts) >= 2  # genuinely non-trivial tape exceptions
    eps_cap = Fraction(1, 2)
    cap_thresh = expected_4nr / eps_cap
    exceed_prob = Fraction(sum(1 for c in tape_exc_counts if c >= cap_thresh), n_tapes)
    assert exceed_prob <= eps_cap

    print(
        f"  [4A] Exact Fubini over all {total_omega} samples x {n_tapes} tapes x {r_reads} reads: "
        f"E[E]={lhs_fubini} == 4nr*Hyp={expected_4nr}, "
        f"pre-tape omega* gives E_tau={E_tau_star} <= {chernoff_bound:.3f}, "
        f"max_tape={max(tape_exc_counts)}, Markov Pr[>={cap_thresh}]={exceed_prob} <= {eps_cap}  [PASS]"
    )

    # 4B. Subcube restriction preserves (s, b, B0) and retains exceptional senders as columns
    # Full l=6 alphabet, m0=4 subcube, K=2, s=1, b=1, t=1 -> R = T_4(2) = 11 < 16
    l_sub, m0_sub, s_sub, b_sub, t_sub = 6, 4, 1, 1, 1
    R_sub = T_m(m0_sub, s_sub + b_sub * t_sub)
    assert R_sub == 11 < (1 << m0_sub)
    J_sub = (0, 2, 3, 5)
    J_sub_set = set(J_sub)
    out_sub = [i for i in range(l_sub) if i not in J_sub_set]
    c_fixed = (1 << out_sub[0])  # fixed bits on sender subcube

    rng = random.Random(20261216)
    # 16 receivers = all 16 subcube points (some will be exceptional as receivers,
    # yet ALL 16 are retained as sender columns!)
    full_I = []
    full_u_osc = []
    retained_rows_S = []
    retained_rows_P = []
    exceptional_count = 0

    for x_idx in range(1 << m0_sub):
        # Make half of the receivers exceptional (|I_x cap J_sub| = 2 > s=1)
        if x_idx % 2 == 0:
            I_x = (0, 2)  # both in J_sub -> exceptional!
        else:
            I_x = (J_sub[x_idx % m0_sub], out_sub[x_idx % len(out_sub)])  # 1 in J_sub -> non-exceptional
        full_I.append(I_x)

        # Full l-bit degree-1 u_x with oscillation <= B0_full
        u_full = {0: Fraction(rng.randint(-5, 5), 2)}
        for bit in range(l_sub):
            u_full[1 << bit] = Fraction(rng.randint(-2, 2), 4)
        full_vals = [poly_eval_bits(u_full, y) for y in range(1 << l_sub)]
        osc_full = max(full_vals) - min(full_vals)
        full_u_osc.append(osc_full)

        # Evaluate restricted u_x on the 16 subcube senders (including exceptional ones!)
        sub_senders = [
            c_fixed | sum((1 << J_sub[p]) for p in range(m0_sub) if (v >> p) & 1)
            for v in range(1 << m0_sub)
        ]
        sub_u_vals = [poly_eval_bits(u_full, y_full) for y_full in sub_senders]
        osc_sub = max(sub_u_vals) - min(sub_u_vals)
        assert osc_sub <= osc_full  # oscillation cannot grow on subcube!

        if len(set(I_x).intersection(J_sub_set)) > s_sub:
            exceptional_count += 1
            continue

        # Non-exceptional row: evaluate exact score S and degree-t approx weight P on ALL 16 senders
        g_vals = [Fraction(rng.randint(-20, 20), 1) for _ in range(1 << len(I_x))]
        eg_vals = [Fraction(rng.randint(1, 500), 1) for _ in range(1 << len(I_x))]
        M_sub = max(sub_u_vals)

        row_S = []
        row_P = []
        for y_full, u_val in zip(sub_senders, sub_u_vals):
            sub_bits = 0
            for pos, idx in enumerate(I_x):
                if (y_full >> idx) & 1:
                    sub_bits |= 1 << pos
            row_S.append(g_vals[sub_bits] + u_val)
            z = u_val - M_sub
            q_val = sum((z**k) / Fraction(math.factorial(k)) for k in range(t_sub + 1))
            row_P.append(eg_vals[sub_bits] * q_val)
        retained_rows_S.append(row_S)
        retained_rows_P.append(row_P)

    # Also add duplicate/extra non-exceptional rows so nrows > R_sub = 11
    for extra in range(10):
        I_x = (J_sub[extra % m0_sub], out_sub[0])
        u_full = {0: Fraction(1, 2), 1 << J_sub[0]: Fraction(1, 4), 1 << J_sub[2]: Fraction(-1, 4), 1 << out_sub[0]: Fraction(3, 4)}
        sub_senders = [
            c_fixed | sum((1 << J_sub[p]) for p in range(m0_sub) if (v >> p) & 1)
            for v in range(1 << m0_sub)
        ]
        sub_u_vals = [poly_eval_bits(u_full, yf) for yf in sub_senders]
        M_sub = max(sub_u_vals)
        g_vals = [Fraction(rng.randint(-15, 15), 1) for _ in range(4)]
        eg_vals = [Fraction(rng.randint(1, 400), 1) for _ in range(4)]
        row_S, row_P = [], []
        for yf, uv in zip(sub_senders, sub_u_vals):
            sb = ((yf >> I_x[0]) & 1) | (((yf >> I_x[1]) & 1) << 1)
            row_S.append(g_vals[sb] + uv)
            row_P.append(eg_vals[sb] * (1 + (uv - M_sub)))
        retained_rows_S.append(row_S)
        retained_rows_P.append(row_P)

    assert exceptional_count == 8
    assert len(retained_rows_S) == 18 > R_sub
    assert len(retained_rows_S[0]) == 16  # ALL sender columns retained!
    rk_S_sub = rank_fraction(retained_rows_S)
    rk_P_sub = rank_fraction(retained_rows_P)
    assert rk_S_sub <= R_sub and rk_P_sub <= R_sub
    print(
        f"  [4B] Subcube restriction ({exceptional_count} exceptional receivers dropped, "
        f"all 16 sender columns retained): osc_sub <= osc_full, "
        f"rank(S)={rk_S_sub} <= R={R_sub}, rank(P)={rk_P_sub} <= R={R_sub}  [PASS]"
    )

    # 4C. Finite linear feasibility canonical selection (binary.md line 63)
    # On l_f=4 bits, construct a score table with hidden I_true = (1, 3) and deg-1 u_x.
    # Verify exact linear feasibility detects I_true uniquely among all subsets of size 2.
    l_f = 4
    n_pts = 1 << l_f
    u_true = {0: Fraction(3, 2), 1 << 0: Fraction(1, 2), 1 << 1: Fraction(-1, 4), 1 << 3: Fraction(1, 4)}
    I_true2 = (1, 3)
    g_true2 = [Fraction(0), Fraction(5), Fraction(-7), Fraction(50)]  # nonzero x1*x3 term = 52!
    table = []
    for y in range(n_pts):
        sb = ((y >> 1) & 1) | (((y >> 3) & 1) << 1)
        table.append(g_true2[sb] + poly_eval_bits(u_true, y))

    # For any candidate subset I of size 2, test linear feasibility: table in span(ind(I)) + span(deg<=1)
    feasible_sets = []
    deg1_monos = [0] + [1 << i for i in range(l_f)]
    for cand_I in itertools.combinations(range(l_f), 2):
        # Basis columns: 4 point indicators for cand_I + deg<=1 monomials
        cols = []
        for bits in range(4):
            col = [
                Fraction(1)
                if (((y >> cand_I[0]) & 1) | (((y >> cand_I[1]) & 1) << 1)) == bits
                else Fraction(0)
                for y in range(n_pts)
            ]
            cols.append(col)
        for m in deg1_monos:
            cols.append([Fraction(1 if (y & m) == m else 0) for y in range(n_pts)])
        # Check if table is in column space via exact rank comparison
        mat_base = [[cols[c][r] for c in range(len(cols))] for r in range(n_pts)]
        mat_aug = [mat_base[r] + [table[r]] for r in range(n_pts)]
        if rank_fraction(mat_base) == rank_fraction(mat_aug):
            feasible_sets.append(cand_I)

    assert feasible_sets == [I_true2]
    print(
        f"  [4C] Finite linear feasibility canonical selection (l={l_f}, |I|=2, b=1): "
        f"uniquely recovered I_x={feasible_sets[0]} from table alone  [PASS]"
    )


# ---------------------------------------------------------------------------
# TEST 5: Hypergeometric entropy exponents
# ---------------------------------------------------------------------------


def test_5_hypergeometric_entropy_exponents():
    print("=" * 76)
    print("TEST 5: Hypergeometric Entropy Exponents & Bounds (Eqs. 3 & 4)")
    print("=" * 76)

    # 5A. Exact Fraction verification of elementary symmetric mean inequality:
    # E[t^X] = e_{m0}(z) / C(l, m0) <= ((1 - K/l) + (K/l)*t)^{m0} for rational t > 1
    mgf_checks = 0
    mgf_strict = 0
    for l in [6, 10, 16, 20]:
        for K in [0, 1, l // 4, l // 2, l - 1, l]:
            p = Fraction(K, l)
            for m0 in [1, 2, l // 3, l // 2, l - 1]:
                if m0 < 1 or m0 > l:
                    continue
                for t in [Fraction(3, 2), Fraction(2, 1), Fraction(5, 1)]:
                    mgf_hyp = sum(
                        (
                            hypergeom_pmf_exact(l, K, m0, h) * (t**h)
                            for h in range(0, min(K, m0) + 1)
                        ),
                        Fraction(0),
                    )
                    mgf_bin = (Fraction(1) - p + p * t) ** m0
                    assert mgf_hyp <= mgf_bin
                    if m0 == 1 or K in (0, l):
                        assert mgf_hyp == mgf_bin
                    else:
                        assert mgf_hyp < mgf_bin
                        mgf_strict += 1
                    mgf_checks += 1
    print(
        f"  [5A] Exact Fraction elementary symmetric mean inequality: "
        f"{mgf_checks} checks ({mgf_strict} strict, equality iff m0=1 or K in {{0,l}})  [PASS]"
    )

    # 5B. Exact hypergeometric tail Pr[X > floor(beta*m0)] <= 2^{-m0 D2(beta || p0)}
    tail_checks = 0
    max_ratio = 0.0
    for l in [8, 15, 24, 40, 80]:
        for p0 in [0.1, 0.2, 0.3, 0.4, 0.45]:
            K = math.floor(p0 * l)
            if K == 0:
                continue
            for m0 in sorted(set([2, 3, l // 4, l // 2, (3 * l) // 4])):
                if m0 >= l:
                    continue
                for beta in [p0 + 0.02, (p0 + 0.5) / 2.0, 0.49]:
                    if not (p0 < beta < 0.5):
                        continue
                    s = math.floor(beta * m0)
                    tail_exact = float(hypergeom_tail_gt_exact(l, K, m0, s))
                    bound = 2.0 ** (-m0 * D2(beta, p0))
                    assert tail_exact <= bound + 1e-15
                    if bound > 0:
                        max_ratio = max(max_ratio, tail_exact / bound)
                    tail_checks += 1
    print(
        f"  [5B] Exact hypergeometric Chernoff tail Pr[|J cap I_x|>s] <= 2^(-m0 D2): "
        f"{tail_checks} instances, max(tail/bound)={max_ratio:.4f} <= 1.0  [PASS]"
    )

    # 5C. Exact binomial entropy bound T_m(floor(beta*m)) <= 2^{m H2(beta)}
    binom_checks = 0
    for m in list(range(1, 41)) + [60, 100, 150]:
        for beta in [0.0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.49, 0.5]:
            j = math.floor(beta * m)
            val = T_m(m, j)
            log2_val = math.log2(val)
            assert log2_val <= m * H2(beta) + 1e-12
            binom_checks += 1
    # Convergence check at m=150
    for beta in [0.1, 0.25, 0.4]:
        emp = math.log2(T_m(150, math.floor(beta * 150))) / 150.0
        assert H2(beta) - 0.04 < emp <= H2(beta)
    print(
        f"  [5C] Binomial entropy bound T_m(floor(beta*m)) <= 2^(m H2(beta)): "
        f"{binom_checks} instances verified  [PASS]"
    )

    # 5D. Section 1 Eq. (3) & Section 2 Eq. (4) exponent analyses
    # Agreement point c* = 1 / (2 - H2(beta))
    for beta in [0.0, 0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.49]:
        h = H2(beta)
        c_star = 1.0 / (2.0 - h)
        assert 0.5 <= c_star < 1.0 < 4.0
        b1 = (1.0 - c_star * h) / 2.0
        b2 = c_star * (1.0 - h)
        assert abs(b1 - b2) < 1e-14
        assert abs(b1 - (1.0 - h) / (2.0 - h)) < 1e-14
        # Verify c_star maximizes min(b1(c), b2(c)) over c in (0, 4)
        for c_test in [0.1, 0.4, c_star - 0.05, c_star + 0.05, 1.5, 3.0]:
            if 0.0 < c_test < 4.0:
                val = min((1.0 - c_test * h) / 2.0, c_test * (1.0 - h))
                assert val <= b1 + 1e-14
    # Square-root exponent at c=1/2, beta=0
    assert min((1.0 - 0.5 * H2(0.0)) / 2.0, 0.5 * (1.0 - H2(0.0))) == 0.5

    # Eq. (4): c=1/2 gives positive exponent for every fixed p0 < 1/2
    pos_exps = []
    for p0 in [0.01, 0.1, 0.25, 0.4, 0.49, 0.499]:
        beta = (p0 + 0.5) / 2.0
        exp4 = min(
            (1.0 - 0.5 * H2(beta)) / 2.0,
            0.5 * (1.0 - H2(beta)),
            0.5 * D2(beta, p0),
        )
        assert exp4 > 0.0
        pos_exps.append((p0, exp4))

    # Eq. (4) o(log N) limit: for arbitrarily small beta > 0, choose p0 small enough
    # so D2(beta || p0) >= 1, giving exponent 0.5*(1 - H2(beta)) -> 1/2!
    limit_exps = []
    for beta in [0.1, 0.01, 0.001, 0.0001]:
        # Choose p0 = beta * 2^(-2/beta) -> beta*log2(beta/p0) = 2 -> D2 >= 1
        p0 = beta * (2.0 ** (-2.0 / beta))
        # Use math.log2 safely via direct formula when p0 underflows float
        if p0 > 0.0:
            d2_val = D2(beta, p0)
        else:
            # Analytic: beta * (2/beta) + (1-beta)*log2(1-beta) = 2 + (1-beta)*log2(1-beta) > 1
            d2_val = 2.0 + (1.0 - beta) * math.log2(1.0 - beta)
        assert d2_val >= 1.0
        exp_lim = min(
            (1.0 - 0.5 * H2(beta)) / 2.0,
            0.5 * (1.0 - H2(beta)),
            0.5 * d2_val,
        )
        assert abs(exp_lim - 0.5 * (1.0 - H2(beta))) < 1e-14
        limit_exps.append((beta, exp_lim))
    assert limit_exps[-1][1] > 0.499

    # Literal-bit-key example (binary.md line 49):
    # S_{xy} = sum_i q_{x,i} y_i on subcube => osc(u_x) = sum_{i in J \ I_x} |q_{x,i}|
    rng = random.Random(20261217)
    l_lit = 10
    J_lit = (1, 3, 5, 7, 9)
    I_lit = (3, 9)
    q_vec = [Fraction(rng.randint(-1000, 1000), 1) for _ in range(l_lit)]
    for i in J_lit:
        if i not in I_lit:
            q_vec[i] = Fraction(rng.randint(-5, 5), 10)  # small on J \ I_x
    u_lit = {1 << i: q_vec[i] for i in J_lit if i not in I_lit}
    u_lit_vals = [poly_eval_bits(u_lit, sum((1 << J_lit[p]) for p in range(5) if (v >> p) & 1)) for v in range(32)]
    expected_osc = sum(abs(q_vec[i]) for i in J_lit if i not in I_lit)
    assert max(u_lit_vals) - min(u_lit_vals) == expected_osc

    print(
        f"  [5D] Eq.(3) agreement c*=1/(2-H2(beta)) & sqrt at beta=0; "
        f"Eq.(4) c=1/2 positive up to p0=0.499 (exp={pos_exps[-1][1]:.2e}); "
        f"o(log N) limit at beta=1e-4 gives exp={limit_exps[-1][1]:.6f} -> 0.5; "
        f"literal-bit-key osc exact  [PASS]"
    )


# ---------------------------------------------------------------------------
# TEST 6: Adversarial tests of false extensions
# ---------------------------------------------------------------------------


def test_6_adversarial_false_extensions():
    print("=" * 76)
    print("TEST 6: Adversarial Tests of False Extensions (Section 3 & Boundaries)")
    print("=" * 76)

    # 6A. Dense linear score with large coefficients & rank-3 logit matrix
    # BOTH force FULL approximate weight rank 2^{m0} for every relative delta <= 1/4!
    m0 = 4
    N_dim = 1 << m0  # 16
    gamma = 10.0
    delta_test = 0.25

    # (i) Dense linear score: S_{xy} = gamma * (<2x - 1, y> - |x|_1)
    # Exact logit rank <= m0 + 1 = 5, yet W_{xx} = 1 and W_{xy} <= e^{-gamma} for y != x
    S_dense = []
    for x in range(N_dim):
        pop_x = popcount(x)
        row = []
        for y in range(N_dim):
            dot = sum((1 if ((x >> i) & 1) else -1) * ((y >> i) & 1) for i in range(m0))
            row.append(Fraction(int(gamma) * (dot - pop_x), 1))
        S_dense.append(row)
    rk_S_dense = rank_fraction(S_dense)
    assert rk_S_dense == m0 + 1  # rank 5 << 16

    # Prove lower bound on oscillation for ANY |I_x| <= s < m0:
    # Fixing y_{I_x} = 0, the remaining m0 - |I_x| bits have linear coeffs +-gamma,
    # so osc(u_x) >= gamma * (m0 - s) regardless of g_x and regardless of deg(u_x)!
    for s_try in range(m0):
        for I_try in itertools.combinations(range(m0), s_try):
            free_rest = [i for i in range(m0) if i not in I_try]
            # On row x = 0 (coeffs all -gamma), restricting y_{I_try}=0 gives u_x(y) - g_x(0)
            vals = []
            for mask in range(1 << len(free_rest)):
                y = sum((1 << free_rest[p]) for p in range(len(free_rest)) if (mask >> p) & 1)
                vals.append(S_dense[0][y])
            assert max(vals) - min(vals) == int(gamma) * (m0 - s_try)

    # Gershgorin strict diagonal dominance for EVERY relative-delta approximation P to W = exp(S_dense)
    for x in range(N_dim):
        diag_min = (1.0 - delta_test) * math.exp(float(S_dense[x][x]))
        off_max = (1.0 + delta_test) * sum(
            math.exp(float(S_dense[x][y])) for y in range(N_dim) if y != x
        )
        assert diag_min > off_max  # => EVERY relative-delta P is nonsingular, rank = 16!

    # (ii) Rank-3 logit matrix: S_{xy} = -gamma * (x - y)^2 = -gamma*x^2 + 2*gamma*x*y - gamma*y^2
    S_rk3 = [
        [Fraction(-int(gamma) * (x - y) ** 2, 1) for y in range(N_dim)]
        for x in range(N_dim)
    ]
    rk_S3 = rank_fraction(S_rk3)
    assert rk_S3 == 3  # constant logit rank 3!
    for x in range(N_dim):
        diag_min = (1.0 - delta_test) * math.exp(float(S_rk3[x][x]))
        off_max = (1.0 + delta_test) * sum(
            math.exp(float(S_rk3[x][y])) for y in range(N_dim) if y != x
        )
        assert diag_min > off_max  # => EVERY relative-delta P has FULL rank 16!

    # Also verify exact Fraction rank = 16 on an explicit rational relative-delta perturbation of W_rk3
    rng = random.Random(20261218)
    P_rat = []
    for x in range(N_dim):
        row = []
        for y in range(N_dim):
            if x == y:
                row.append(Fraction(1) + Fraction(rng.randint(-1, 1), 10))
            else:
                # Approximate e^{-10*(x-y)^2} <= 10^{-4} within relative 0.25
                w_approx = Fraction(1, 22026 ** ((x - y) ** 2))
                row.append(w_approx)
        P_rat.append(row)
    assert rank_fraction(P_rat) == N_dim

    print(
        f"  [6A] Dense linear score (rank={rk_S_dense}) & rank-{rk_S3} logit matrix: "
        f"Gershgorin & exact rank prove EVERY rel-{delta_test} approx P has FULL rank {N_dim}=2^{m0}  [PASS]"
    )

    # 6B. Per-weight flooring vs post-mean flooring (binary.md Section 3)
    # Exact rational witness: two 4-token multisets with identical count, sum(v), sum(W),
    # sum(W*v), sum(S) (identical prod(W)), sum(S*v), identical post-mean floor,
    # YET distinct per-weight floored sums!
    B1 = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)]
    B2 = [Fraction(3, 8), Fraction(3, 8), Fraction(1, 6), Fraction(1, 12)]
    eps = Fraction(1, 4)
    v_const = [Fraction(1)] * 4

    assert len(B1) == len(B2) == 4
    assert sum(B1) == sum(B2) == Fraction(1)
    assert sum(w * v for w, v in zip(B1, v_const)) == sum(w * v for w, v in zip(B2, v_const)) == Fraction(1)
    # Exact product of weights => exact sum of scores S_y = ln(W_y) coincides!
    prod1 = Fraction(1)
    prod2 = Fraction(1)
    for w in B1:
        prod1 *= w
    for w in B2:
        prod2 *= w
    assert prod1 == prod2 == Fraction(1, 512)

    # Post-mean floor (exact weighted mean = 1 for both)
    post_floor_1 = eps * math.floor((sum(B1) / sum(B1)) / eps)
    post_floor_2 = eps * math.floor((sum(B2) / sum(B2)) / eps)
    assert post_floor_1 == post_floor_2 == Fraction(1)

    # Per-weight floor: sum_y eps * floor((W_y / Z) / eps) * v_y
    per_floor_1 = sum(eps * math.floor((w / sum(B1)) / eps) * v for w, v in zip(B1, v_const))
    per_floor_2 = sum(eps * math.floor((w / sum(B2)) / eps) * v for w, v in zip(B2, v_const))
    assert per_floor_1 == Fraction(3, 4) and per_floor_2 == Fraction(1, 2)
    assert per_floor_1 != per_floor_2

    # Additional per-weight floor witness: rank-1 weight matrix W_{xy} = exp(0.05*(y-x))
    # (s=0, b=1, tiny B0) produces a FULL-RANK 16x16 lower-triangular step matrix!
    step_mat = []
    delta0 = 0.05
    eps_half = 0.5
    for x in range(N_dim):
        row = []
        for y in range(N_dim):
            w_xy = math.exp(delta0 * (y - x))
            norm_w = w_xy / (1.0 + w_xy)
            floored = eps_half * math.floor(norm_w / eps_half)
            row.append(Fraction(1, 2) if floored >= 0.5 else Fraction(0))
        step_mat.append(row)
    assert rank_fraction(step_mat) == N_dim

    print(
        f"  [6B] Per-weight floor counterexample: B1=(1/2,1/4,1/8,1/8) vs B2=(3/8,3/8,1/6,1/12) "
        f"share ALL exact rank-1 sums (prod=1/512, post-floor=1), yet per-weight floor "
        f"gives {per_floor_1} != {per_floor_2}; rank-1 W yields full-rank {N_dim} step matrix  [PASS]"
    )

    # 6C. Failure when p0 >= 1/2 or beta <= p0
    # At beta=1/2, H2(1/2)=1 => c(1-H2)=0 and T_{m0}(floor(m0/2)) >= 2^{m0-1}
    for m_chk in range(2, 25):
        assert T_m(m_chk, m_chk // 2) >= (1 << (m_chk - 1))
    # At beta = p0 = 1/3, D2(p0 || p0) = 0 and hypergeometric tail stays Omega(1)
    assert D2(1.0 / 3.0, 1.0 / 3.0) == 0.0
    tails_at_mean = [
        float(hypergeom_tail_gt_exact(3 * k0, k0, 3 * (k0 // 2), k0 // 2))
        for k0 in [6, 12, 24, 48]
    ]
    assert all(t > 0.30 for t in tails_at_mean)
    assert tails_at_mean[0] < tails_at_mean[1] < tails_at_mean[2] < tails_at_mean[3] < 0.5
    print(
        f"  [6C] Boundary failure (p0>=1/2 or beta<=p0): T_m(m//2)>=2^(m-1); "
        f"at beta=p0=1/3, D2=0 and Hyp tails={[round(t,3) for t in tails_at_mean]} stay Omega(1)  [PASS]"
    )

    # 6D. Post-sample adversarial I_x breaks hypergeometric tail completely
    # If adversary sees J of size m0=10 (l=40, K=8, p0=0.2, beta=0.4, s=4), picking I_x subset J
    # yields |J cap I_x| = 8 > 4 with probability 1, vs pre-sample tail bound 2^{-10 D2(0.4||0.2)}.
    pre_tail = float(hypergeom_tail_gt_exact(40, 8, 10, 4))
    pre_bound = 2.0 ** (-10 * D2(0.4, 0.2))
    post_tail = 1.0
    assert pre_tail <= pre_bound < 0.4 < post_tail
    print(
        f"  [6D] Post-sample I_x violation: adaptive Pr[|J cap I_x|>s]={post_tail:.1f} "
        f"vs pre-sample Hyp={pre_tail:.4f} <= {pre_bound:.4f}  [PASS]"
    )

    # 6E. Anti-ghost tag breakdown when M < 54L
    # (i) M = 51L: choose cA+cB+D0 = L => S* = 17L => T = -17L => 3T = -51L == 0 mod M (ghost (T,T,T)!)
    L_g = 16
    M_bad1 = 51 * L_g
    J_g = (1, 2)
    D0_g = (1 << 1) | (1 << 2)  # 6
    cA_g = 1 << 0               # 1 (disjoint from J_g)
    cB_g = (1 << 0) | (1 << 3)  # 9 (disjoint from J_g)
    assert (cA_g & D0_g) == 0 and (cB_g & D0_g) == 0
    S_bad1 = 16 * L_g + cA_g + cB_g + D0_g
    assert S_bad1 == 17 * L_g
    T_bad1 = (-S_bad1) % M_bad1
    assert (T_bad1 + T_bad1 + T_bad1) % M_bad1 == 0  # ghost triple (T,T,T)!

    # (ii) M = 36L: (12L, 12L, 12L) in B^3 sums to 36L == 0 mod M (ghost (B,B,B)!)
    M_bad2 = 36 * L_g
    b0 = 12 * L_g
    assert (b0 + b0 + b0) % M_bad2 == 0
    print(
        f"  [6E] Small-M ghost triples confirmed: M=51L admits (T,T,T)={T_bad1}*3==0 mod {M_bad1}; "
        f"M=36L admits (B,B,B)={b0}*3==0 mod {M_bad2}  [PASS]"
    )

    # 6F. Uncentered Taylor & unseparated g_x failures
    getcontext().prec = 120
    M_shift = Decimal(1000)
    u_val = M_shift - Decimal("0.5")  # osc B0 = 1
    W_true = u_val.exp()
    t_small = 30
    # Uncentered Taylor around 0
    P_uncentered = decimal_taylor_exp(u_val, t_small)
    rel_uncentered = abs(P_uncentered - W_true) / W_true
    # Centered Taylor around M_shift
    z_c = u_val - M_shift
    P_centered = M_shift.exp() * decimal_taylor_exp(z_c, t_small)
    rel_centered = abs(P_centered - W_true) / W_true
    assert rel_uncentered > Decimal("0.999999")
    assert rel_centered < Decimal("1e-40")

    # Unseparated g_x: g_x in {0, 500}, u_x = 0 -> direct Taylor around max=500 at y=0 has z=-500
    z_unsep = Decimal(-500)
    Q_unsep = decimal_taylor_exp(z_unsep, t_small)
    rel_unsep = abs(Q_unsep - z_unsep.exp()) / z_unsep.exp()
    assert rel_unsep > Decimal("1e200")
    print(
        f"  [6F] Uncentered Taylor fails (rel_err={float(rel_uncentered):.6f}) vs centered "
        f"({float(rel_centered):.2e}); unseparated g_x fails (rel_err>1e200)  [PASS]"
    )

    # 6G. t = 0 score-rank edge case (why binary.md line 39 specifies t >= 1)
    m0_e, s_e, b_e = 4, 1, 3
    R_t0 = T_m(m0_e, s_e)          # 5
    R_t1 = T_m(m0_e, s_e + b_e)    # 16
    # Build 16 rows with degree-3 u_x spanning all degree <= 3 monomials (15 monomials)
    monos_le3 = [m for m in range(1 << m0_e) if popcount(m) <= b_e]
    S_edge = [
        [Fraction(1 if (y & m) == m else 0) for y in range(1 << m0_e)]
        for m in monos_le3
    ]
    rk_edge = rank_fraction(S_edge)
    assert rk_edge == len(monos_le3) == 15
    assert rk_edge > R_t0 and rk_edge <= R_t1
    print(
        f"  [6G] t=0 score-rank edge case (m0={m0_e}, s={s_e}, b={b_e}): "
        f"exact score rank={rk_edge} > T_m0(s)={R_t0}, while t=1 gives T_m0(s+b)={R_t1}  [PASS]"
    )


def main():
    print("Standalone Verification Suite for sprint/binary.md (stdlib-only, deterministic)")
    test_1_complementary_pairs_and_tags()
    test_2_multilinear_and_taylor()
    test_3_exact_conditional_distributions()
    test_4_pre_tape_selection()
    test_5_hypergeometric_entropy_exponents()
    test_6_adversarial_false_extensions()
    print("=" * 76)
    print("PASS")


if __name__ == "__main__":
    main()
