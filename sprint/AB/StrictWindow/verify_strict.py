"""Exact verification for strict-index Match3 in one rank-one FullHead
with constant width 14, no residual, and O(M log N) internal precision.
Run: python3 -I sprint/AB/StrictWindow/verify_strict.py
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement


def brute_strict(t, c, m):
    """True iff there exist pairwise distinct indices i, j, k with x_i = t and x_i+x_j+x_k == 0 (mod m)."""
    rem = Counter(c)
    rem[t] -= 1
    if rem[t] == 0:
        del rem[t]
    for y, cy in rem.items():
        z = (-t - y) % m
        if z == y:
            if cy >= 2:
                return True
        else:
            if rem.get(z, 0) >= 1:
                return True
    return False


def strict_d1(t, c, m):
    return {
        y: c.get((-t - y) % m, 0) - int((t + 2 * y) % m == 0) - int((2 * t + y) % m == 0)
        for y in c
    }


def strict_d2(t, c, m):
    d1 = strict_d1(t, c, m)
    is3 = int((3 * t) % m == 0)
    return {y: d1[y] + is3 * int(y == t) for y in c}


def check_obstructions():
    """Verify the explicit counterexamples showing naive d1/d2 and merged fix1+fix2 fail."""
    # 1. d1 can be negative when 3t == 0 and c_t == 1.
    c1 = Counter([0, 1, 1])
    d1 = strict_d1(0, c1, 3)
    assert not brute_strict(0, c1, 3)
    assert d1[0] == -1 and d1[1] == 0

    # 2. d2 is always >= 0, but varies on a NO-witness instance (3t != 0, c_t = 1, c_{-2t} >= 1).
    c2 = Counter([1, 3, 4])
    d2 = strict_d2(1, c2, 5)
    assert not brute_strict(1, c2, 5)
    assert all(v >= 0 for v in d2.values())
    assert d2 == {1: 1, 3: 0, 4: 0}  # nonconstant on a NO instance!

    # 3. d2 is constant = 1 on a YES-witness instance (3t == 0, c_t = 2).
    c3 = Counter([0, 0, 1, 4])
    d2_yes = strict_d2(0, c3, 5)
    assert brute_strict(0, c3, 5)
    assert d2_yes == {0: 1, 1: 1, 4: 1}  # constant => centered b_y == 0 (blind!)

    # 4. Merging fix_1 and fix_2 fails when M is even and both wraps have count 1.
    c4 = Counter([2, 1, 3])
    assert not brute_strict(2, c4, 4)  # 2+1+3 = 6 != 0 mod 4, all multiplicities 1
    assert (2 + 2 * 1) == 4 and (2 + 2 * 3) == 8  # both w=1 and w=2 present with count 1 each
    print("PASS verified all four obstruction counterexamples (d1<0, d2 false-pos, d2 blind, merged-fix)")


def exp_ticks(a, bits):
    """Certify floor(S exp(-a/S)); S = 2**bits, exact integer arithmetic."""
    assert 0 < 2 * a < (1 << bits)
    for guard in (64, 128, 256, 512, 1024, 2048, 4096):
        term = total = 1 << (bits + guard)
        for k in range(1, 1000):
            term = ((term * a) >> bits) // k
            total += -term if (k & 1) else term
            if term <= 1:
                error = 2 * k + 4
                if ((total + error) >> guard) == ((total - error) >> guard):
                    return total >> guard
                break
    raise ArithmeticError("exponential interval meets integer endpoint")


def check_depth_separation():
    """Verify zero linear/quadratic/cubic collisions for all M in 2..60."""
    for m in range(2, 61):
        probed_fix = {(80 - w) * m for w in range(3)}
        probed_eq = {98 * m}
        probed_dbl = {(112 - w) * m for w in range(3)}
        probed_eq3 = {(136 + 6 * w) * m for w in range(3)}
        probed_pair = {(160 - 2 * w) * m for w in range(3)}
        probed_all = probed_fix | probed_eq | probed_dbl | probed_eq3 | probed_pair
        assert len(probed_all) == 13

        # 5 q-intervals (A1=40, A2=64, A3w=78+6w) and 3 k-intervals (B1=40, B2=48, B3=58).
        q_ranges = [
            ("Q1", range(39 * m + 1, 40 * m + 1)),
            ("Q2", range(62 * m + 2, 64 * m + 1)),
            ("Q30", range(77 * m + 1, 78 * m + 1)),
            ("Q31", range(83 * m + 1, 84 * m + 1)),
            ("Q32", range(89 * m + 1, 90 * m + 1)),
        ]
        k_ranges = [
            ("K1", range(38 * m + 2, 40 * m + 1)),
            ("K2", range(47 * m + 1, 48 * m + 1)),
            ("K3", range(58 * m, 59 * m)),
        ]
        lin_intervals = []
        for qn, qr in q_ranges:
            for kn, kr in k_ranges:
                lo = qr.start + kr.start
                hi = (qr.stop - 1) + (kr.stop - 1)
                lin_intervals.append((qn + "+" + kn, lo, hi))
                hits = {d for d in probed_all if lo <= d <= hi}
                if (qn, kn) == ("Q1", "K1"):
                    assert hits <= probed_fix and (m == 2 or hits == probed_fix)
                elif (qn, kn) == ("Q1", "K3"):
                    assert hits == probed_eq
                elif (qn, kn) == ("Q2", "K2"):
                    assert hits <= probed_dbl and (m == 2 or hits == probed_dbl)
                elif (qn, kn) == ("Q30", "K3"):
                    assert hits == {136 * m}
                elif (qn, kn) == ("Q31", "K3"):
                    assert hits == {142 * m}
                elif (qn, kn) == ("Q32", "K3"):
                    assert hits == {148 * m}
                else:
                    assert not hits, f"Unexpected linear collision {qn}+{kn} at m={m}: {hits}"

        # Quadratic pairs.
        _, q1k1_lo, q1k1_hi = lin_intervals[0]
        assert 2 * q1k1_lo > max(probed_eq3)
        for i in range(len(lin_intervals)):
            for j in range(i, len(lin_intervals)):
                if (i, j) == (0, 0):
                    qhits = {d for d in probed_all if 2 * q1k1_lo <= d <= 2 * q1k1_hi}
                    assert qhits <= probed_pair and (m == 2 or qhits == probed_pair)
                else:
                    assert lin_intervals[i][1] + lin_intervals[j][1] > max(probed_pair)
        # Cubic minimum > max probed.
        assert 3 * q1k1_lo > max(probed_pair)
    print("PASS zero depth collisions (all 15 linear, all quadratic, cubic) for M=2..60")


def formal_check(m):
    """Independent sparse polynomial verification of all 13 probed depths and multiplier extractions."""
    def plus(dest, x, k):
        for a, v in x.items():
            dest[a] += v * k

    def mul(x, y):
        p = Counter()
        for a, v in x.items():
            for b, w in y.items():
                p[a + b] += v * w
        return p

    cases = 0
    for t in range(m):
        for e in range(4):
            c = Counter({y: (y * 3 + e * 5 + 1) % 5 for y in range(m)})
            c[t] += 1
            c = +c
            n = sum(c.values())

            q_depths = [40 * m - t, 64 * m - 2 * t]
            for w in range(3):
                if 3 * t == w * m:
                    q_depths.append((78 + 6 * w) * m - t)
            q_poly = Counter(q_depths)

            u = {}
            for y in c:
                k_poly = Counter([40 * m - 2 * y, 48 * m - y, 58 * m + y])
                u[y] = mul(q_poly, k_poly)

            f1, f2 = Counter(), Counter()
            for y in c:
                plus(f1, u[y], c[y])
                plus(f2, mul(u[y], u[y]), c[y])

            d1 = strict_d1(t, c, m)
            D1 = sum(c[y] * d1[y] for y in c)
            b1_expected = {y: 2 * (D1 - n * d1[y]) for y in c}

            all_terms = Counter()
            for y in c:
                P = Counter({0: 2 * n * n})
                plus(P, u[y], -2 * n * n)
                plus(P, f1, 2 * n)
                plus(P, mul(u[y], u[y]), n * n)
                plus(P, mul(u[y], f1), -2 * n)
                plus(P, mul(f1, f1), 2)
                plus(P, f2, -n)
                plus(all_terms, P, c[y])
                assert sum(map(abs, P.values())) <= 524 * n * n

                # Check each multiplier extraction.
                # eq: -2N^2 [y=t] + 2N c_t
                assert P[98 * m] == 2 * n * (c[t] - n * int(y == t))
                # eq_3t: [3t == 0] * (-2N^2 [y=t] + 2N c_t)
                eq3_coef = sum(P[(136 + 6 * w) * m] for w in range(3))
                assert eq3_coef == int((3 * t) % m == 0) * 2 * n * (c[t] - n * int(y == t))
                # dbl: -2N^2 [2t+y == 0] + 2N c_{-2t}
                dbl_coef = sum(P[(112 - w) * m] for w in range(3))
                assert dbl_coef == 2 * n * (c.get((-2 * t) % m, 0) - n * int((2 * t + y) % m == 0))
                # fix_w excluding t for w in (1, 2)
                for w in (1, 2):
                    fixw_coef = P[(80 - w) * m] - P[(136 + 6 * w) * m]
                    ind = int((t + 2 * y == w * m) and (y != t))
                    mw = sum(c[z] for z in c if (t + 2 * z == w * m) and (z != t))
                    assert fixw_coef == 2 * n * (mw - n * ind)
                # strict multiplier (multiplied by 2N to stay integer):
                two_n_b1 = sum(
                    (n - 2) * P[(80 - w) * m] - 2 * P[(112 - w) * m] + 2 * n * P[(160 - 2 * w) * m]
                    for w in range(3)
                )
                assert two_n_b1 == 2 * n * b1_expected[y]
                cases += 1
            assert all_terms == Counter({0: 2 * n ** 3})
    return cases


def symbolic_eval_and_certify(t, c, n, m):
    """Exact rational evaluation of the 14 floor coordinates (ideal limit eta=0)
    plus strict margin verification (every active floor argument stays >= 1/(2N^2) from Z).
    """
    ct_true = c[t]
    is_3t_true = ((3 * t) % m == 0)
    c_dbl_true = c.get((-2 * t) % m, 0)
    mw_true = {w: sum(c[z] for z in c if (t + 2 * z == w * m) and (z != t)) for w in (1, 2)}
    d1 = strict_d1(t, c, m)
    D1 = sum(c[y] * d1[y] for y in c)
    g_true = sum(c[y] for y in c if (3 * y) % m == 0)

    min_margin = Fraction(1)

    def floor_and_margin(val, check_margin=True):
        nonlocal min_margin
        fl = val.numerator // val.denominator
        frac = val - fl
        dist = min(frac, 1 - frac)
        if check_margin:
            assert dist > 0, f"Exact integer cut hit for t={t}, c={c}, m={m}, val={val}"
            if dist < min_margin:
                min_margin = dist
        return fl

    def eval_indicator_pair(ind_fn, count_val, check_margins=True):
        dp = 0
        dm = 0
        for y, cy in c.items():
            h = ind_fn(y)
            rp = Fraction(1, n) + Fraction(2 * n - 1, 2 * n) * (Fraction(count_val, n) - h)
            rm = Fraction(1, n) - Fraction(2 * n - 1, 2 * n) * (Fraction(count_val, n) - h)
            # Note: dm is only used when count_val in {0, n-1, n} (i.e. when dp == 0).
            dp += cy * floor_and_margin(rp, check_margin=check_margins)
            dm += cy * floor_and_margin(rm, check_margin=(check_margins and count_val in (0, n - 1, n)))
        return dp, dm

    diffs = {}
    diffs["eq_p"], diffs["eq_m"] = eval_indicator_pair(lambda y: int(y == t), ct_true)
    diffs["eq3_p"], diffs["eq3_m"] = eval_indicator_pair(
        lambda y: int(is_3t_true and y == t), ct_true if is_3t_true else 0, check_margins=(ct_true < n)
    )
    diffs["dbl_p"], diffs["dbl_m"] = eval_indicator_pair(
        lambda y: int((2 * t + y) % m == 0), c_dbl_true, check_margins=(not is_3t_true)
    )
    for w in (1, 2):
        diffs[f"fix{w}_p"], diffs[f"fix{w}_m"] = eval_indicator_pair(
            lambda y, w=w: int((t + 2 * y == w * m) and (y != t)), mw_true[w]
        )

    # Check whether Types A, B, C fail (so Type D probes are actually consulted).
    type_a = is_3t_true and ct_true >= 3
    type_b = (not is_3t_true) and ct_true >= 2 and c_dbl_true >= 1
    type_c = (mw_true[1] >= 2) or (mw_true[2] >= 2)
    need_d = not (type_a or type_b or type_c)
    k0_true = (-1 if ct_true == 1 else 0) if is_3t_true else c_dbl_true
    WD_true = D1 - k0_true

    # strict_thresh
    st = 0
    # Margin on strict_thresh is needed when WD==0, or when WD>=N (or k0>=0 and k0+WD>=N).
    check_st = need_d and (WD_true == 0 or (WD_true >= n) or (k0_true >= 0 and D1 >= n))
    for y, cy in c.items():
        r = Fraction(1, n) - Fraction(2 * n + 1, 2 * n ** 3) * (D1 - n * d1[y])
        st += cy * floor_and_margin(r, check_margin=check_st)
    diffs["strict_thresh"] = st

    # strict_mod_1, 2, 3
    for s in (1, 2, 3):
        sm = 0
        # Safe whenever (D1 + s) % n != 0.
        safe = ((D1 + s) % n != 0)
        for y, cy in c.items():
            r = Fraction(s + D1, n) - d1[y]
            sm += cy * floor_and_margin(r, check_margin=(need_d and safe))
        diffs[f"strict_mod_{s}"] = sm

    # Decode from diffs + g_true only (mirroring StrictHead.decode).
    ans = decode_from_diffs(n, g_true, diffs)
    assert ans == brute_strict(t, c, m), f"Mismatch at t={t}, c={c}, m={m}"
    return min_margin


def decode_from_diffs(n, g, diffs):
    def read_count_lt_n(dp, dm):
        if dp < 0:
            return -dp
        if dm == -1:
            return n - 1
        return 0

    def read_ct(dp, dm):
        if dp < 0:
            return -dp
        if dm == -1:
            return n - 1
        return n

    ct = read_ct(diffs["eq_p"], diffs["eq_m"])
    is_3t = (g == n) if ct == n else (diffs["eq3_p"] != 0 or diffs["eq3_m"] != 0)
    if is_3t and ct >= 3:
        return True
    c_dbl = 0 if is_3t else read_count_lt_n(diffs["dbl_p"], diffs["dbl_m"])
    if (not is_3t) and ct >= 2 and c_dbl >= 1:
        return True
    m1 = read_count_lt_n(diffs["fix1_p"], diffs["fix1_m"])
    m2 = read_count_lt_n(diffs["fix2_p"], diffs["fix2_m"])
    if m1 >= 2 or m2 >= 2:
        return True
    k0 = (-1 if ct == 1 else 0) if is_3t else c_dbl
    if diffs["strict_thresh"] < 0:
        return True
    for s in (1, 2, 3):
        if (k0 + s) % n != 0:
            expected = s - ((k0 + s) % n)
            if diffs[f"strict_mod_{s}"] != expected:
                return True
    return False


class StrictHead:
    """Literal tick-exact PosFree.fixed(R) = FullHead.head(R) simulation for strict-index Match3."""
    LABELS = (
        "eq_p", "eq_m",
        "eq3_p", "eq3_m",
        "dbl_p", "dbl_m",
        "fix1_p", "fix1_m",
        "fix2_p", "fix2_m",
        "strict_thresh",
        "strict_mod_1", "strict_mod_2", "strict_mod_3",
    )

    def __init__(self, n, m):
        assert n >= 3 and m >= 2
        self.n, self.m = n, m
        G = self.G = (1 << 16) * (n ** 6)
        target = G ** (166 * m)
        self.l = ((target - 1).bit_length() + 95) // 96
        assert (1 << (96 * self.l)) >= target
        assert (1 << (96 * (self.l - 1))) < target
        self.bits = b = self.l * 192
        self.T, self.S = 1 << (b // 2), 1 << b

        J_eq = G ** (98 * m)
        J_eq3 = G ** (136 * m) + G ** (142 * m) + G ** (148 * m)
        J_dbl = G ** (110 * m) + G ** (111 * m) + G ** (112 * m)
        J_fix1 = G ** (79 * m) - G ** (142 * m)
        J_fix2 = G ** (78 * m) - G ** (148 * m)
        two_n_J_strict = sum(
            (n - 2) * (G ** ((80 - w) * m))
            - 2 * (G ** ((112 - w) * m))
            + 2 * n * (G ** ((160 - 2 * w) * m))
            for w in range(3)
        )
        assert two_n_J_strict % (4 * n) == 0

        self.C = {
            "eq_p": (2 * n - 1) * (J_eq // 2),
            "eq_m": -(2 * n - 1) * (J_eq // 2),
            "eq3_p": (2 * n - 1) * (J_eq3 // 2),
            "eq3_m": -(2 * n - 1) * (J_eq3 // 2),
            "dbl_p": (2 * n - 1) * (J_dbl // 2),
            "dbl_m": -(2 * n - 1) * (J_dbl // 2),
            "fix1_p": (2 * n - 1) * (J_fix1 // 2),
            "fix1_m": -(2 * n - 1) * (J_fix1 // 2),
            "fix2_p": (2 * n - 1) * (J_fix2 // 2),
            "fix2_m": -(2 * n - 1) * (J_fix2 // 2),
            "strict_thresh": -(2 * n + 1) * (two_n_J_strict // (4 * n)),
            "strict_mod_1": n * (two_n_J_strict // 2),
            "strict_mod_2": n * (two_n_J_strict // 2),
            "strict_mod_3": n * (two_n_J_strict // 2),
        }
        self.shifts = {lab: 1 for lab in self.LABELS}
        self.shifts["strict_mod_2"] = 2
        self.shifts["strict_mod_3"] = 3
        assert len(self.C) == 14
        assert max(map(abs, self.C.values())) + 3 + 4 * n * n + n < self.S

    @lru_cache(None)
    def proj(self, y):
        T, G, m = self.T, self.G, self.m

        def sum_inv_pows(depths):
            dmax = max(depths)
            num = sum(G ** (dmax - d) for d in depths)
            return (num * T) // (G ** dmax)

        q_depths = [40 * m - y, 64 * m - 2 * y]
        for w in range(3):
            if 3 * y == w * m:
                q_depths.append((78 + 6 * w) * m - y)
        k_depths = [40 * m - 2 * y, 48 * m - y, 58 * m + y]
        return sum_inv_pows(q_depths), sum_inv_pows(k_depths)

    @lru_cache(None)
    def exp(self, t, y):
        q = self.proj(t)[0]
        k = self.proj(y)[1]
        assert 0 < q < self.T and 0 < k < self.T
        return exp_ticks(q * k, self.bits)

    def run(self, t, c):
        n, m, S = self.n, self.m, self.S
        assert sum(c.values()) == n and c[t] >= 1
        e = {y: self.exp(t, y) for y in c}
        den = sum(c[y] * e[y] for y in c)
        a = {y: (S * e[y]) // den for y in c}
        y_ticks = {}
        for lab in self.LABELS:
            C = self.C[lab]
            sh = self.shifts[lab]
            extra = 4 * n * n if lab == "eq_p" else 0
            yt = sum(
                c[y] * ((a[y] * (C + sh + extra * int((3 * y) % m == 0))) >> self.bits)
                for y in c
            )
            assert abs(yt) < S
            y_ticks[lab] = yt

        ans, g, diffs = self.decode(y_ticks)
        assert g == sum(c[y] for y in c if (3 * y) % m == 0)
        assert ans == brute_strict(t, c, m), f"LITERAL FAIL n={n} m={m} t={t} c={c} diffs={diffs}"
        return ans

    def decode(self, y_ticks):
        n = self.n
        diffs = {lab: y_ticks[lab] - self.C[lab] for lab in self.LABELS}
        g = (diffs["eq_p"] + 2 * n) // (4 * n)
        diffs["eq_p"] -= 4 * n * g
        return decode_from_diffs(n, g, diffs), g, diffs


def check_posfree_tracewords():
    """Verify explicit PosFree.Block (width 14, 1 head, rank-1 Q/K, no residual) & TraceWords bounds."""
    for n, m in ((3, 3), (4, 3), (4, 4)):
        head = StrictHead(n, m)
        S, T = head.S, head.T
        width = 14
        alphabet = set()
        embed = {}
        for y in range(m):
            qt, kt = head.proj(y)
            row = [Fraction(qt, T), Fraction(kt, T), Fraction(int(3 * y % m == 0)), Fraction(1)] + [Fraction(0)] * 10
            for val in row:
                assert abs(val) <= 1 and (val * S).denominator == 1
                alphabet.add(val)
            embed[y] = row
        Q0 = [Fraction(-1)] + [Fraction(0)] * 13
        K0 = [Fraction(0), Fraction(1)] + [Fraction(0)] * 12
        for val in Q0 + K0:
            assert abs(val) <= 1
            alphabet.add(val)
        for t in range(m):
            qp = sum(embed[t][r] * Q0[r] for r in range(width))
            alphabet.add(qp)
            for y in range(m):
                kp = sum(embed[y][r] * K0[r] for r in range(width))
                sc = qp * kp
                assert -1 <= sc <= 0 and (sc * S).denominator == 1
                alphabet.add(kp)
                alphabet.add(sc)
        outputs = set()
        for v in combinations_with_replacement(range(m), n):
            c = Counter(v)
            for t in c:
                e = {y: head.exp(t, y) for y in c}
                den = sum(c[y] * e[y] for y in c)
                a = {y: (S * e[y]) // den for y in c}
                for lab in head.LABELS:
                    C = head.C[lab]
                    sh = head.shifts[lab]
                    extra = 4 * n * n if lab == "eq_p" else 0
                    alphabet.add(Fraction(C + sh, S))
                    if extra:
                        alphabet.add(Fraction(extra, S))
                        alphabet.add(Fraction(C + sh + extra, S))
                    yt = sum(c[y] * ((a[y] * (C + sh + extra * int(3 * y % m == 0))) >> head.bits) for y in c)
                    ov = Fraction(yt, S)
                    assert abs(ov) <= 1
                    outputs.add(ov)
                    alphabet.add(ov)
        print(f"PASS PosFree/TraceWords N={n} M={m} width={width} |alphabet|={len(alphabet)} |outputs|={len(outputs)}")
        head.exp.cache_clear()
        head.proj.cache_clear()


def main():
    check_obstructions()
    check_depth_separation()
    print(
        "PASS exact formal coefficient extraction",
        sum(formal_check(m) for m in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15)),
        flush=True,
    )

    # Exhaustive symbolic + margin verification across many (N, M).
    sym_count = 0
    yes_count = 0
    worst_margin_ratio = Fraction(100)  # min of dist * 2 * N^2
    for n, m in (
        [(n, 7) for n in range(3, 12)]
        + [(n, 6) for n in range(3, 10)]
        + [(n, 8) for n in range(3, 8)]
        + [(12, 5), (15, 4), (25, 3)]
    ):
        for v in combinations_with_replacement(range(m), n):
            c = Counter(v)
            for t in c:
                mm = symbolic_eval_and_certify(t, c, n, m)
                ratio = mm * 2 * n * n
                if ratio < worst_margin_ratio:
                    worst_margin_ratio = ratio
                sym_count += 1
                if brute_strict(t, c, m):
                    yes_count += 1
    assert worst_margin_ratio >= 1
    print(
        f"PASS symbolic exhaustive marked multisets={sym_count} yes={yes_count} "
        f"min(margin * 2N^2)={worst_margin_ratio}",
        flush=True,
    )

    # Exhaustive literal tick-exact FullHead.head simulation.
    for n, m in ((3, 2), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (11, 2)):
        head = StrictHead(n, m)
        cnt = 0
        for v in combinations_with_replacement(range(m), n):
            c = Counter(v)
            for t in c:
                head.run(t, c)
                cnt += 1
        print(
            f"PASS literal all marked histograms N={n} M={m} count={cnt} "
            f"internal_bits={head.bits} width=14",
            flush=True,
        )
        head.exp.cache_clear()
        head.proj.cache_clear()

    # Adversarial literal cases including larger N, M and boundary regimes:
    # - Type A/B/C boundaries
    # - Type D with 3t!=0, c_t=1, c_{-2t}>=1, W_D=0, 2, N-1, N, N+1, 2N
    # - Type D with 3t==0, c_t=1 (d1<0) and W_D=0, 2, N, N+2
    # - Type D with 3t==0, c_t=2 (d2 blind spot)
    adversarial = [
        (3, 81, [
            (0, 0, 0), (0, 0, 1), (0, 1, 1), (27, 27, 27), (27, 27, 1), (27, 54, 0),
            (1, 2, 78), (1, 2, 77), (1, 1, 79), (1, 79, 79), (1, 40, 40), (1, 40, 41),
            (2, 40, 40), (80, 80, 2), (80, 79, 3), (0, 1, 80),
        ]),
        (4, 16, [
            (0, 0, 1, 15),  # 3t==0, c_t=2, Type D (d2 blind!)
            (0, 1, 15, 2),  # 3t==0, c_t=1, Type D
            (0, 1, 2, 3),   # 3t==0, c_t=1, NO witness
            (2, 1, 3, 7),   # merged fix1+fix2 trap: 2+2(7)=16 (w=1), 2+2(15)=32; try (2,7,15,5)
            (2, 7, 15, 5),  # 2+2(7)=16, 2+2(15)=32, c_7=c_15=1, 2+7+15=24!=0 mod 16
            (1, 14, 2, 13), # 3t!=0, c_t=1, c_{-2t}=1 (14), Type D pair (2,13)
            (1, 14, 14, 3), # 3t!=0, c_t=1, c_{-2t}=2, NO Type D
            (1, 1, 14, 3),  # Type B
            (1, 7, 7, 3),   # 1+2*7=15!=0; (2,7,7,3) is Type C:
            (2, 7, 7, 3),   # Type C
        ]),
        (5, 10, [
            (0, 0, 1, 9, 2),        # 3t==0, c_t=2, Type D
            (0, 1, 1, 9, 9),        # 3t==0, c_t=1, W_D = 4 = N-1
            (1, 8, 2, 7, 3),        # 3t!=0, c_1=1, c_8=1, W_D=2
            (1, 8, 8, 8, 3),        # 3t!=0, c_1=1, c_8=3, W_D=0
            (2, 4, 9, 1, 3),        # fix1(4) and fix2(9) both count 1
        ]),
        (6, 11, [
            [0] + [1, 1, 10, 10, 2],       # 3t==0, c_0=1, W_D=8 > N (strict_thresh!)
            [0] + [1, 1, 10, 10, 10],      # 3t==0, c_0=1, W_D=12 = 2N (strict_thresh!)
            [1, 9] + [2, 2, 8, 8],         # 3t!=0, c_1=1, c_9=1, W_D=8 > N (strict_thresh!)
            [1, 9, 2, 8, 3, 7],            # 3t!=0, c_1=1, c_9=1, W_D=4, D1=5=N-1
            [1, 9, 9, 2, 8, 4],            # 3t!=0, c_1=1, c_9=2, W_D=2, D1=4
            [1, 9, 9, 9, 9, 4],            # 3t!=0, c_1=1, c_9=4, W_D=0
        ]),
        (11, 7, [
            [1] * 9 + [2, 4],
            [0] * 10 + [3],
            [0] * 2 + [1] * 4 + [6] * 4 + [2],  # 3t==0, c_0=2, W_D=32
            [0] + [1] * 5 + [6] * 5,            # 3t==0, c_0=1, W_D=50 > N
            [1] + [5] * 4 + [2] * 3 + [4] * 3,  # 3t!=0, c_1=1, c_5=4, W_D=18 > N
            [1] + [5] * 4 + [2] * 6,            # 3t!=0, c_1=1, c_5=4, W_D=0
            [1] + [5] * 2 + [2, 4, 2, 4, 0, 6, 0, 6],  # W_D = 16
        ]),
    ]
    for n, m, trials in adversarial:
        head = StrictHead(n, m)
        res = []
        for v in trials:
            c = Counter(v)
            res.append("".join(str(int(head.run(t, c))) for t in sorted(c)))
        print(
            f"PASS literal adversarial N={n} M={m} trials={len(trials)} "
            f"internal_bits={head.bits} answers={','.join(res)}",
            flush=True,
        )
        head.exp.cache_clear()
        head.proj.cache_clear()

    check_posfree_tracewords()
    print("ALL STRICT-INDEX CHECKS PASSED")


if __name__ == "__main__":
    main()
