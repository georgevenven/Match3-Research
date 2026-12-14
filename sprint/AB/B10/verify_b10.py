#!/usr/bin/env python3
"""
Sprint AB/B10: Independent Audit & Tick-Exact Verification Suite
for the proposed 1-head, constant-width, O(M log N)-bit strengthening of B5,
plus counterexamples, ablations, tightened construction, and strict-index extension.

Pure Python stdlib, exact big integers, provably certified interval arithmetic
for every floor(S * exp(s)) evaluation (no uncertified guard-bit heuristics).
"""
import itertools
import math
import time
from fractions import Fraction


# =============================================================================
# 0. Ground-truth functions and certified floor(S * exp(-u))
# =============================================================================

def truth_reuse(hist, M):
    """Reuse Match3: for each t in U, exists y,z in U with t+y+z == 0 mod M."""
    U = set(hist)
    return {t: int(any(((-t - y) % M) in U for y in U)) for t in U}


def truth_strict(hist, M):
    """Strict-index Match3: exists pairwise distinct i,j,k with x_i+x_j+x_k == 0 mod M."""
    U = set(hist)
    res = {}
    for t in U:
        ok = False
        # check all pairs (y, z) in remaining multiset hist - {t}
        rem = dict(hist)
        rem[t] -= 1
        if rem[t] == 0:
            del rem[t]
        for y, cy in rem.items():
            z = (-t - y) % M
            if z in rem:
                if z != y or cy >= 2:
                    ok = True
                    break
        res[t] = int(ok)
    return res


def certified_floor_S_exp_neg(u_num, S, guard=160):
    """
    Provably certified exact computation of floor(S * exp(-u_num / S))
    for integer 0 <= u_num < S.

    Uses the alternating Taylor series exp(-u) = sum_{k>=0} (-1)^k u^k / k!.
    Maintains rigorous integer lower and upper bounds at fixed-point scale 2^P
    (P = sigma + guard), where every truncation error is bounded rigorously.
    Aborts if floor(lo) != floor(hi).
    """
    assert 0 <= u_num < S
    if u_num == 0:
        return S
    sigma = S.bit_length() - 1
    assert S == (1 << sigma)
    P = sigma + guard
    # Represent u in scale 2^P: u = u_num / S = (u_num << guard) / 2^P (EXACT!)
    uP = u_num << guard
    one = 1 << P

    # Maintain exact interval [t_lo, t_hi] for |term_k| * 2^P = u^k / k! * 2^P
    # At k = 0: term_0 = 1 (exact)
    sum_lo = one
    sum_hi = one
    t_lo = one
    t_hi = one
    k = 0
    while True:
        k += 1
        # Multiply by u = uP / 2^P and divide by k:
        # exact_next in [floor(t_lo * uP / (k * 2^P)), ceil(t_hi * uP / (k * 2^P))]
        denom = k << P
        t_lo = (t_lo * uP) // denom
        t_hi = (t_hi * uP + denom - 1) // denom
        if k % 2 == 1:
            # Subtracting term_k: exact value in [sum_lo - t_hi, sum_hi - t_lo]
            # Wait: alternating remainder is positive after subtracting odd term,
            # so after odd k, partial sum <= exact <= partial sum + term_{k+1}.
            # We just accumulate exact interval of partial sum, and stop when t_hi == 0
            # (wait: t_hi is ceil, so stop when t_hi <= 1 and k even/odd).
            sum_lo -= t_hi
            sum_hi -= t_lo
        else:
            sum_lo += t_lo
            sum_hi += t_hi
        if t_hi <= 1:
            # Remainder of alternating series has magnitude <= next term <= t_hi <= 1
            # For safety, widen by 2 units in the last place of 2^P:
            sum_lo -= 2
            sum_hi += 2
            break
    # Now exact S * exp(-u) = exact_2P / 2^guard, so its floor is in
    # [sum_lo >> guard, sum_hi >> guard].
    fl_lo = sum_lo >> guard
    fl_hi = sum_hi >> guard
    if fl_lo != fl_hi:
        raise RuntimeError(
            f"Uncertified floor(S*exp(-u)): fl_lo={fl_lo}, fl_hi={fl_hi}, diff={sum_hi - sum_lo}"
        )
    assert 0 < fl_lo <= S
    return fl_lo


def eval_fullhead_ticks(E_by_y, hist, S, B_by_y):
    """
    Literal tick-exact FullHead.head evaluation:
      Z = sum_y c_y * E_y
      A_y = floor(S * E_y / Z)
      Y = sum_y c_y * floor(A_y * B_y / S)
    Python // is exact floor toward -infinity, matching Lean's Int.floor
    even when B_y < 0.
    """
    Z = sum(c * E_by_y[y] for y, c in hist.items())
    total = 0
    for y, c in hist.items():
        A_y = (S * E_by_y[y]) // Z
        term = (A_y * B_by_y[y]) // S
        total += c * term
    return total


def all_histograms(N, M):
    """Yield all histograms of N tokens over {0, ..., M-1} as dicts {y: count}."""
    for comb in itertools.combinations_with_replacement(range(M), N):
        h = {}
        for x in comb:
            h[x] = h.get(x, 0) + 1
        yield h


# =============================================================================
# 1. Mode separation & interference analysis
# =============================================================================

def check_mode_separation():
    print("=== [1] Mode separation & w=0 interference analysis ===")
    for name, (a1, a2, b1, b2) in [
        ("Proposed (10M,15M,10M,17M)", (10, 15, 10, 17)),
        ("Tightened (7M,12M,7M,10M)", (7, 12, 7, 10)),
    ]:
        LA = a1 + b1
        LD = a2 + b2
        for M in range(2, 21):
            # Order 1 ranges for (t, y) in [0, M-1]^2
            def rng(fn):
                vals = [fn(t, y) for t in range(M) for y in range(M)]
                return min(vals), max(vals)

            rA = rng(lambda t, y: t + 2 * y - LA * M)
            rB = rng(lambda t, y: 2 * t + 2 * y - (a2 + b1) * M)
            rC = rng(lambda t, y: t + y - (a1 + b2) * M)
            rD = rng(lambda t, y: 2 * t + y - LD * M)

            # Check Order-1 pairwise disjointness
            assert rB[1] < rA[0], f"{name} M={M}: B overlaps A"
            assert rC[1] < rA[0], f"{name} M={M}: C overlaps A"
            assert rD[1] < rC[0] and rD[1] < rB[0], f"{name} M={M}: D overlaps B/C"

            # Check Order-2 max vs Order-1 min
            rAA = (2 * rA[0], 2 * rA[1])
            assert rAA[1] < rD[0], f"{name} M={M}: A+A overlaps D"

            # Check ALL Order-2 cross-pairs against pair_1 (-2*LA*M + 2M) and pair_2 (-2*LA*M + 4M)
            pair1 = -2 * LA * M + 2 * M
            # Wait: max of A+B = max(3t + 2y + 2z) - (LA + a2 + b1)M
            max_AB = 7 * (M - 1) - (LA + a2 + b1) * M
            max_AC = 5 * (M - 1) - (LA + a1 + b2) * M
            max_BB = 8 * (M - 1) - 2 * (a2 + b1) * M
            max_ord3 = 3 * rA[1]
            assert max_AB < pair1, f"{name} M={M}: A+B hits pair_1 ({max_AB} >= {pair1})"
            assert max_AC < pair1, f"{name} M={M}: A+C hits pair_1"
            assert max_BB < pair1, f"{name} M={M}: B+B hits pair_1"
            assert max_ord3 < pair1, f"{name} M={M}: Ord3 hits pair_1"

            # Check fix_0 (-LA*M) has zero interference from B, C, D, Order>=2
            fix0 = -LA * M
            assert rB[1] < fix0 and rC[1] < fix0 and rD[1] < fix0 and rAA[1] < fix0

        print(f"  [PASS] {name}: exact disjointness of fix_0,1,2 / dbl_1,2 / pair_1,2 for all M in 2..20.")

    # Explicit counterexample: pair_0 at -40M DOES collide with A+B at M=5!
    M = 5
    t, y, z = 3, 4, 4
    e_AB = (t + 2 * y - 20 * M) + (2 * t + 2 * z - 25 * M)
    assert e_AB == -40 * M
    assert (t + y + z) % M != 0
    assert (3 * t) % M != 0
    print(f"  [COUNTEREXAMPLE] pair_0 (-40M) collides with A+B at M={M}, (t,y,z)=({t},{y},{z}): "
          f"3t+2y+2z={3*t+2*y+2*z}=5M, e_AB={e_AB}=-40M, while t+y+z={t+y+z} != 0 mod {M} (FALSE POSITIVE).")


# =============================================================================
# 2. Algebraic decoder coverage & g(y) margin checks
# =============================================================================

def check_decoder_and_g_margins():
    print("=== [2] Decoder c-coverage and floor(3N/2)*g(y) margin audit ===", flush=True)
    c_proposed = [(1, 4), (3, 8), (9, 16), (27, 32), (81, 64)]
    c_tight_pair = [(1, 4), (5, 8), (5, 4)]

    # 2A: Proposed 5-value c set covers EVERY integer Ma in [N, 2*N^2] into [1.1/N, 0.6] for all N in [3, 200]
    # Exact integer test: 11/(10N) <= (num*Ma)/(den*N^2) <= 6/10
    # <=> 11 * den * N <= 10 * num * Ma <= 6 * den * N * N
    for N in range(3, 201):
        N2 = N * N
        # Interval union check (exact)
        lo_cov = min((11 * den * N + 10 * num - 1) // (10 * num) for num, den in c_proposed)
        hi_cov = max((6 * den * N2) // (10 * num) for num, den in c_proposed)
        assert lo_cov <= N and hi_cov >= 2 * N2
        # Check every adjacent pair overlaps (so NO integer gap anywhere in [N, 2N^2])
        intervals = sorted(
            ((11 * den * N + 10 * num - 1) // (10 * num), (6 * den * N2) // (10 * num))
            for num, den in c_proposed
        )
        cur_lo, cur_hi = intervals[0]
        assert cur_lo <= N
        for a, b in intervals[1:]:
            assert a <= cur_hi + 1, f"Gap at N={N}: ({cur_lo},{cur_hi}) vs ({a},{b})"
            cur_hi = max(cur_hi, b)
        assert cur_hi >= 2 * N2
    print("  [PASS] Proposed c in {1/4,3/8,9/16,27/32,81/64} covers ALL Ma in [N, 2N^2] -> [1.1/N, 0.6] for N=3..200.", flush=True)

    # 2B: Tightened single c=3/8 for linear windows (fix_w, dbl_w) for all N in [3, 200]
    min_neg_margin = Fraction(10)
    min_pos_margin = Fraction(10)
    for N in range(3, 201):
        for cstar in range(1, N):
            Ma = 2 * N * max(cstar, N - cstar)
            u = Fraction(3, 8) * Ma / (N * N)
            neg_margin = u - Fraction(1, N)
            pos_margin = 1 - (Fraction(1, N) + u)
            assert neg_margin > 0 and pos_margin > 0
            min_neg_margin = min(min_neg_margin, neg_margin)
            min_pos_margin = min(min_pos_margin, pos_margin)
    print(f"  [PASS] Tightened linear c=3/8 works for all N=3..200 (min neg margin={float(min_neg_margin):.4f}, "
          f"min pos margin={float(min_pos_margin):.4f}).", flush=True)

    # 2C: Tightened 3-value c set {1/4, 5/8, 5/4} for pair_w (exact integer check)
    # 11/(10N) <= (num*Ma)/(den*N^2) and 1/N + (num*Ma)/(den*N^2) <= 19/20
    # <=> 11 * den * N <= 10 * num * Ma and 20 * num * Ma <= den * N * (19 * N - 20)
    for N in range(3, 201):
        if N == 3:
            for Ma in (4,):
                assert any(11 * d * N <= 10 * n * Ma and 20 * n * Ma <= d * N * (19 * N - 20) for n, d in c_tight_pair)
        elif N == 4:
            for Ma in (4, 8):
                assert any(11 * d * N <= 10 * n * Ma and 20 * n * Ma <= d * N * (19 * N - 20) for n, d in c_tight_pair)
        else:
            intervals = sorted(
                ((11 * d * N + 10 * n - 1) // (10 * n), (d * N * (19 * N - 20)) // (20 * n))
                for n, d in c_tight_pair
            )
            cur_lo, cur_hi = intervals[0]
            assert cur_lo <= N
            for a, b in intervals[1:]:
                assert a <= cur_hi + 1, f"Tight pair gap at N={N}"
                cur_hi = max(cur_hi, b)
            assert cur_hi >= 2 * N * N
    print("  [PASS] Tightened pair c in {1/4, 5/8, 5/4} covers all applicable pair_w Ma for N=3..200.", flush=True)

    # 2D: floor(3N/2) * g(y) fractional margin
    min_g_dist = Fraction(10)
    for N in range(3, 501):
        val = Fraction((3 * N) // 2, N)
        assert 1 < val < 2
        d = min(val - 1, 2 - val)
        min_g_dist = min(min_g_dist, d)
    print(f"  [PASS] floor(3N/2)/N in [4/3, 3/2] for all N=3..500 (min cut distance = {min_g_dist}).", flush=True)


# =============================================================================
# 3. Literal tick-exact FullHead.head model: Proposed B10 construction
# =============================================================================

class ProposedB10:
    """
    Exact PosFree.fixed (1 head, rank 1, residual-free) implementation of the
    proposed strengthening of B5.
    """
    def __init__(self, N, M, G_mult=1, compact_T=False):
        """
        G = G_mult * 64 * N^2 (so G_mult=1 tests minimal 64*N^2; G_mult=32 tests 2048*N^2).
        compact_T=False uses the prompt's T >= N^20 * G^(100M);
        compact_T=True uses the sharpened T >= 2^20 * N * G^(38M) (still >> exact noise bound)
        to enable fast exhaustive testing across many (N,M), while we ALSO test full T >= N^20 G^(100M)!
        """
        assert N >= 3 and M >= 2
        self.N, self.M = N, M
        self.G = G = G_mult * 64 * N * N
        self.c_list = [Fraction(1, 4), Fraction(3, 8), Fraction(9, 16), Fraction(27, 32), Fraction(81, 64)]

        if compact_T:
            need_T = (1 << 20) * N * (G ** (38 * M))
        else:
            need_T = (N ** 20) * (G ** (100 * M))
        tau = need_T.bit_length()
        sigma = 2 * tau
        sigma = ((sigma + 191) // 192) * 192
        self.sigma = sigma
        self.tau = sigma // 2
        self.S = 1 << sigma
        self.T = 1 << self.tau

        # Precompute floor-rounded features q_t and k_y (numerators over T)
        # q_t = G^(t-10M) + G^(2t-15M) = (G^(5M-t) + 1) / G^(15M-2t)
        # k_y = G^(2y-10M) + G^(y-17M) = (G^(y+7M) + 1) / G^(17M-y)
        self.q_num = []
        self.k_num = []
        for t in range(M):
            qn = (self.T * (G ** (5 * M - t) + 1)) // (G ** (15 * M - 2 * t))
            kn = (self.T * (G ** (t + 7 * M) + 1)) // (G ** (17 * M - t))
            assert 0 < qn < self.T and 0 < kn < self.T
            self.q_num.append(qn)
            self.k_num.append(kn)

        self.g_vec = [1 if (3 * y) % M == 0 else 0 for y in range(M)]
        self.g_ticks = (3 * N) // 2

        # 7 windows: (name, D)
        self.windows = [
            ("fix_0", 20 * M),
            ("fix_1", 19 * M),
            ("fix_2", 18 * M),
            ("dbl_1", 31 * M),
            ("dbl_2", 30 * M),
            ("pair_1", 38 * M),
            ("pair_2", 36 * M),
        ]

        # Build all 70 window value coordinates: (name, c, sign, C_target, B_ticks)
        self.coords = []
        for name, D in self.windows:
            GD = G ** D
            for c in self.c_list:
                # 2 * N * c * G^D must be exact integer
                num = 2 * N * c.numerator * GD
                assert num % c.denominator == 0
                mag = num // c.denominator
                for sgn in (+1, -1):
                    C_target = sgn * mag
                    B = 1 + C_target
                    assert abs(B) <= self.S, "Value tick exceeds S (magnitude > 1)"
                    self.coords.append((name, c, sgn, C_target, B))

        self.width = len(self.coords) + 1  # 71
        self._E_cache = {}

    def E(self, t, y):
        key = (t, y)
        if key not in self._E_cache:
            u_num = self.q_num[t] * self.k_num[y]  # exact numerator over S = T^2
            assert 0 < u_num < self.S
            self._E_cache[key] = certified_floor_S_exp_neg(u_num, self.S)
        return self._E_cache[key]

    def run_receiver(self, hist, t, active_windows=None, allowed_signs=(+1, -1), use_g=True):
        """
        Literal FullHead.head evaluation for receiver t on histogram hist.
        Returns (decoded_bit, raw_outputs_dict, fired_list).
        """
        E_by_y = {y: self.E(t, y) for y in hist}
        Z = sum(c * E_by_y[y] for y, c in hist.items())
        A_by_y = {y: (self.S * E_by_y[y]) // Z for y in hist}

        fired = []
        raw_out = {}

        # Extra coordinate g(y)
        if use_g:
            Yg = sum(c * ((A_by_y[y] * (self.g_ticks * self.g_vec[y])) // self.S) for y, c in hist.items())
            raw_out["g"] = Yg
            if Yg == self.N:
                fired.append("g")

        # Window coordinates
        for idx, (name, c, sgn, C_target, B) in enumerate(self.coords):
            if active_windows is not None and name not in active_windows:
                continue
            if sgn not in allowed_signs:
                continue
            Y = sum(c_y * ((A_by_y[y] * B) // self.S) for y, c_y in hist.items())
            diff = Y - C_target
            raw_out[(name, c, sgn)] = diff
            if diff != 0:
                fired.append((name, c, sgn))

        return (1 if fired else 0), raw_out, fired


def run_proposed_tests():
    print("=== [3] Literal tick-exact FullHead.head tests of Proposed B10 ===")

    # 3A: Exact prompt scale T >= N^20 G^(100M) on small (N,M) (adversarial + exhaustive for (3,2),(3,3),(3,5))
    t0 = time.time()
    for N, M in [(3, 2), (3, 3), (3, 5)]:
        m = ProposedB10(N, M, G_mult=1, compact_T=False)
        n_checks = 0
        diffs_seen = set()
        for hist in all_histograms(N, M):
            gt = truth_reuse(hist, M)
            for t in hist:
                pred, raw_out, _ = m.run_receiver(hist, t)
                assert pred == gt[t], f"FAIL full-T at N={N},M={M},hist={hist},t={t}: pred={pred}, gt={gt[t]}"
                for k, v in raw_out.items():
                    if k != "g":
                        diffs_seen.add(v)
                n_checks += 1
        print(f"  [PASS] Full prompt scale (T>=N^20 G^100M, G=64N^2): N={N}, M={M}, "
              f"sigma={m.sigma} bits, width={m.width}, {n_checks} exhaustive checks, "
              f"max |Y-C|={max(abs(x) for x in diffs_seen)}.")

    # 3B: Exhaustive tests across wider small (N,M) using compact_T (still certified tick-exact!)
    suites = [(3, 4), (3, 6), (3, 7), (3, 8), (3, 9), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 2), (5, 3), (5, 4)]
    total_checks = 0
    for N, M in suites:
        m = ProposedB10(N, M, G_mult=1, compact_T=True)
        cnt = 0
        max_abs_diff = 0
        for hist in all_histograms(N, M):
            gt = truth_reuse(hist, M)
            for t in hist:
                pred, raw_out, _ = m.run_receiver(hist, t)
                assert pred == gt[t], f"FAIL at N={N},M={M},hist={hist},t={t}"
                for k, v in raw_out.items():
                    if k != "g":
                        max_abs_diff = max(max_abs_diff, abs(v))
                cnt += 1
        total_checks += cnt
        print(f"  [PASS] Exhaustive N={N}, M={M} (G=64N^2, sigma={m.sigma}): {cnt} receiver checks, 0 errors, max|Y-C|={max_abs_diff}.")
    print(f"  Total exhaustive checks in [3B]: {total_checks} in {time.time()-t0:.2f}s.")

    # 3C: Adversarial families at larger N (including N=4,6,8,10, M=12,15,18)
    adv_cases = [
        # (N, M, hist_dict, desc)
        (4, 12, {0: 4}, "singleton {0^4}"),
        (4, 12, {4: 4}, "singleton {(M/3)^4}"),
        (4, 12, {8: 4}, "singleton {(2M/3)^4}"),
        (4, 12, {1: 4}, "NO singleton {1^4}"),
        (4, 12, {0: 1, 1: 3}, "nonsingleton t=0 (NO w=1,2 witness)"),
        (4, 12, {4: 1, 1: 3}, "nonsingleton t=M/3"),
        (4, 12, {8: 1, 1: 3}, "nonsingleton t=2M/3"),
        (4, 12, {1: 2, 2: 1, 9: 1}, "extreme Ma=N=4 in pair_1 (t=1, 2+9=11)"),
        (4, 12, {1: 2, 10: 2}, "B5 blind spot balanced {t, s_1}"),
        (4, 12, {2: 1, 5: 2, 1: 1}, "B5 blind spot c_{y*}=N/2"),
        (6, 15, {1: 4, 2: 1, 12: 1}, "N=6 near-min Ma in pair_1"),
        (6, 15, {0: 1, 1: 5}, "N=6 nonsingleton t=0"),
        (6, 15, {5: 3, 10: 3}, "N=6 mixed g=1 all yes"),
        (6, 15, {1: 1, 2: 1, 3: 1, 4: 1, 5: 1, 6: 1}, "N=6 near-miss & multi-witness"),
        (8, 15, {1: 6, 2: 1, 12: 1}, "N=8 low-multiplicity pair_1"),
        (8, 15, {1: 1, 2: 6, 12: 1}, "N=8 high-multiplicity pair_1 (large Ma)"),
        (8, 15, {1: 1, 13: 7}, "N=8 extreme skew dbl_1 (c_{s1}=N-1)"),
        (8, 15, {1: 7, 13: 1}, "N=8 extreme skew dbl_1 (c_{s1}=1)"),
        (8, 15, {7: 1, 11: 1, 12: 6}, "N=8 wrap w=2 pair_2 (7+11+12=30=2M)"),
    ]
    by_nm = {}
    for N, M, h, desc in adv_cases:
        by_nm.setdefault((N, M), []).append((h, desc))
    for (N, M), items in by_nm.items():
        m = ProposedB10(N, M, G_mult=1, compact_T=True)
        for h, desc in items:
            assert sum(h.values()) == N
            gt = truth_reuse(h, M)
            for t in h:
                pred, _, _ = m.run_receiver(h, t)
                assert pred == gt[t], f"FAIL adversarial ({desc}) N={N},M={M},t={t}"
    print(f"  [PASS] All {len(adv_cases)} adversarial larger-(N,M) families verified tick-exact.")


# =============================================================================
# 4. Ablations & Counterexamples
# =============================================================================

def run_ablations():
    print("=== [4] Ablations & concrete counterexamples ===")
    # 4A: Dropping fix_0 fails on nonsingleton t=0
    m = ProposedB10(3, 5, G_mult=1, compact_T=True)
    h_t0 = {0: 1, 1: 2}
    pred_no_fix0, _, _ = m.run_receiver(h_t0, 0, active_windows={"fix_1", "fix_2", "dbl_1", "dbl_2", "pair_1", "pair_2"})
    assert pred_no_fix0 == 0 and truth_reuse(h_t0, 5)[0] == 1
    print("  [CONFIRMED] Dropping fix_0 misses nonsingleton t=0 on N=3, M=5, hist={0:1, 1:2} (pred=0, truth=1).")

    # 4B: Dropping g(y) coordinate fails on singleton {0^3}
    h_sing0 = {0: 3}
    pred_no_g, _, _ = m.run_receiver(h_sing0, 0, use_g=False)
    assert pred_no_g == 0 and truth_reuse(h_sing0, 5)[0] == 1
    print("  [CONFIRMED] Dropping g(y) misses singleton {0^3} on N=3, M=5 (pred=0, truth=1); "
          "also refutes residual-free B5 without g(y).")

    # 4C: Dropping s = -1 (only positive ticks 1 + 2NcG^D) fails on pair_1 ALREADY at N=3!
    # At N=3, M=7, hist={1:1, 2:1, 4:1}, t=1: a(1)=+4, a(2)=a(4)=-2.
    # For ALL 5 c in {1/4..81/64} with s=+1, every floor is 0!
    m37 = ProposedB10(3, 7, G_mult=1, compact_T=True)
    h_posmax = {1: 1, 2: 1, 4: 1}  # 1+2+4 = 7 = M; no fix/dbl for t=1
    pred_plus_only, _, _ = m37.run_receiver(h_posmax, 1, allowed_signs=(+1,))
    pred_both, _, _ = m37.run_receiver(h_posmax, 1, allowed_signs=(+1, -1))
    assert pred_plus_only == 0 and pred_both == 1 and truth_reuse(h_posmax, 7)[1] == 1
    print("  [CONFIRMED] Positive-only ticks (1+2NcG^D) fail on full model at N=3, M=7, hist={1:1, 2:1, 4:1}, t=1 "
          "(a=(+4,-2,-2); all 5 positive-c floors=0; plus-only pred=0, both-signs pred=1).")

    # 4D: Dropping s = +1 (only negative ticks 1 - 2NcG^D) fails on pair_1 at N=6!
    # At N=6, M=7, hist={1:4, 2:1, 4:1}, t=1: a(1)=+4 (mult 4), a(2)=a(4)=-8 (mult 1 each).
    # For ALL 5 c in {1/4..81/64} with s=-1, every floor is 0!
    m67 = ProposedB10(6, 7, G_mult=1, compact_T=True)
    h_negmax = {1: 4, 2: 1, 4: 1}
    pred_minus_only, _, _ = m67.run_receiver(h_negmax, 1, allowed_signs=(-1,))
    pred_both2, _, _ = m67.run_receiver(h_negmax, 1, allowed_signs=(+1, -1))
    assert pred_minus_only == 0 and pred_both2 == 1 and truth_reuse(h_negmax, 7)[1] == 1
    print("  [CONFIRMED] Negative-only ticks (1-2NcG^D) fail on full model at N=6, M=7, hist={1:4, 2:1, 4:1}, t=1 "
          "(a=(+4x4,-8,-8); all 5 negative-c floors=0; minus-only pred=0, both-signs pred=1).")

    # 4E: Including pair_0 at D=40M causes FALSE POSITIVE on a genuine NO-instance!
    # Find minimal (Mtest, t, y, z) with 3t+2y+2z = 5*Mtest and NO u,v in {t,y,z} with t+u+v == 0 mod Mtest.
    fp_found = None
    for Mtest in range(5, 12):
        for t in range(Mtest):
            for y in range(Mtest):
                for z in range(y, Mtest):
                    if 3 * t + 2 * y + 2 * z == 5 * Mtest:
                        U = {t, y, z}
                        if len(U) >= 2 and not any((t + u + v) % Mtest == 0 for u in U for v in U):
                            fp_found = (Mtest, t, y, z)
                            break
                if fp_found:
                    break
            if fp_found:
                break
        if fp_found:
            break
    assert fp_found is not None
    Mtest, t_fp, y_fp, z_fp = fp_found
    # Build hist of size N=3 on {t_fp, y_fp, z_fp}
    h_fp = {}
    for v in (t_fp, y_fp, z_fp):
        h_fp[v] = h_fp.get(v, 0) + 1
    assert sum(h_fp.values()) == 3 and truth_reuse(h_fp, Mtest)[t_fp] == 0
    G = 64 * 9
    need_T = (1 << 20) * 3 * (G ** (40 * Mtest))
    sigma = ((2 * need_T.bit_length() + 191) // 192) * 192
    S = 1 << sigma
    T = 1 << (sigma // 2)
    E_by_y = {}
    q_t = (T * (G ** (5 * Mtest - t_fp) + 1)) // (G ** (15 * Mtest - 2 * t_fp))
    for y in h_fp:
        k_y = (T * (G ** (y + 7 * Mtest) + 1)) // (G ** (17 * Mtest - y))
        E_by_y[y] = certified_floor_S_exp_neg(q_t * k_y, S)
    Z = sum(c * E_by_y[y] for y, c in h_fp.items())
    A_by_y = {y: (S * E_by_y[y]) // Z for y in h_fp}
    GD = G ** (40 * Mtest)
    fired_pair0 = False
    for c in [Fraction(1, 4), Fraction(3, 8), Fraction(9, 16), Fraction(27, 32), Fraction(81, 64)]:
        mag = (2 * 3 * c.numerator * GD) // c.denominator
        for sgn in (+1, -1):
            B = 1 + sgn * mag
            Y = sum(cy * ((A_by_y[y] * B) // S) for y, cy in h_fp.items())
            if Y != sgn * mag:
                fired_pair0 = True
    assert fired_pair0
    print(f"  [CONFIRMED] Including pair_0 (-40M) causes tick-exact FALSE POSITIVE on NO-instance "
          f"N=3, M={Mtest}, hist={h_fp}, t={t_fp} (3t+2y+2z={3*t_fp+2*y_fp+2*z_fp}=5M, truth=0, pair_0 fires!).")


# =============================================================================
# 5. Tightened Reuse Construction (width 23, D_max = 24M, G = 8N^2)
# =============================================================================

class TightenedReuseB10:
    """
    Width 23 (down from 71), 1 head, rank 1, residual-free PosFree.fixed,
    offsets (7M, 12M, 7M, 10M) -> D_max = 26M (down from 38M),
    G = 16 * N^2 (down from 64 * N^2),
    sigma ~ 52 M log2(G) (~3.8x smaller than prompt's 200 M log2(G)).
    """
    def __init__(self, N, M):
        assert N >= 3 and M >= 2
        self.N, self.M = N, M
        self.G = G = 16 * N * N
        need_T = (1 << 20) * N * (G ** (26 * M))
        sigma = ((2 * need_T.bit_length() + 191) // 192) * 192
        self.sigma = sigma
        self.tau = sigma // 2
        self.S = 1 << sigma
        self.T = 1 << self.tau

        # q_t = G^(t-7M) + G^(2t-12M) = (G^(5M-t) + 1) / G^(12M-2t)
        # k_y = G^(2y-7M) + G^(y-10M) = (G^(y+3M) + 1) / G^(10M-y)
        self.q_num = [(self.T * (G ** (5 * M - t) + 1)) // (G ** (12 * M - 2 * t)) for t in range(M)]
        self.k_num = [(self.T * (G ** (y + 3 * M) + 1)) // (G ** (10 * M - y)) for y in range(M)]
        self.g_vec = [1 if (3 * y) % M == 0 else 0 for y in range(M)]
        self.g_ticks = (3 * N) // 2

        lin_windows = [("fix_0", 14 * M), ("fix_1", 13 * M), ("fix_2", 12 * M),
                       ("dbl_1", 21 * M), ("dbl_2", 20 * M)]
        pair_windows = [("pair_1", 26 * M), ("pair_2", 24 * M)]

        self.coords = []
        for name, D in lin_windows:
            GD = G ** D
            c = Fraction(3, 8)
            mag = (2 * N * c.numerator * GD) // c.denominator
            for sgn in (+1, -1):
                self.coords.append((name, c, sgn, sgn * mag, 1 + sgn * mag))
        for name, D in pair_windows:
            GD = G ** D
            for c in [Fraction(1, 4), Fraction(5, 8), Fraction(5, 4)]:
                mag = (2 * N * c.numerator * GD) // c.denominator
                for sgn in (+1, -1):
                    self.coords.append((name, c, sgn, sgn * mag, 1 + sgn * mag))
        self.width = len(self.coords) + 1  # 23!
        assert self.width == 23
        self._E_cache = {}

    def E(self, t, y):
        key = (t, y)
        if key not in self._E_cache:
            self._E_cache[key] = certified_floor_S_exp_neg(self.q_num[t] * self.k_num[y], self.S)
        return self._E_cache[key]

    def run_receiver(self, hist, t):
        E_by_y = {y: self.E(t, y) for y in hist}
        Z = sum(c * E_by_y[y] for y, c in hist.items())
        A_by_y = {y: (self.S * E_by_y[y]) // Z for y in hist}
        Yg = sum(c * ((A_by_y[y] * (self.g_ticks * self.g_vec[y])) // self.S) for y, c in hist.items())
        if Yg == self.N:
            return 1
        for _, _, _, C_target, B in self.coords:
            Y = sum(cy * ((A_by_y[y] * B) // self.S) for y, cy in hist.items())
            if Y != C_target:
                return 1
        return 0


def run_tightened_tests():
    print("=== [5] Tightened Reuse B10 (width=23, D_max=26M, G=16N^2) ===")
    t0 = time.time()
    total = 0
    for N, M in [(3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 2), (5, 3), (5, 4)]:
        m = TightenedReuseB10(N, M)
        cnt = 0
        for hist in all_histograms(N, M):
            gt = truth_reuse(hist, M)
            for t in hist:
                assert m.run_receiver(hist, t) == gt[t], f"FAIL tightened at N={N},M={M},hist={hist},t={t}"
                cnt += 1
        total += cnt
        print(f"  [PASS] Tightened N={N}, M={M}: width={m.width}, sigma={m.sigma} bits, {cnt} exhaustive checks, 0 errors.")
    print(f"  Total tightened checks: {total} in {time.time()-t0:.2f}s.")


# =============================================================================
# 6. Strict-Index Match3 Extension (1 head, 1 block, width 41, O(M^2 log N) bits)
# =============================================================================

class StrictIndexB10:
    """
    One PosFree.fixed head, one block, constant width 41, score rank 5,
    residual-free, O(M^2 log N) internal bits, solving STRICT-INDEX Match3
    (exists pairwise distinct i,j,k with x_i + x_j + x_k == 0 mod M)
    for all N >= 3, M >= 2.

    Score:
      s(t, y) = - E2(t,y) - A(t,y) - A'(t,y) + E1(t,y) - S_self(t,y) - F(t,y)
    with U = 7 * M^2 and collision-free offsets:
      e2=15, ap=17, a=18, e1=21, s0=23, g1=24, g2=25;
      pair_ct1 at 2*a = 36 (= e2 + e1!), pair_ct2 at 2*ap = 34.
    """
    def __init__(self, N, M):
        assert N >= 3 and M >= 2
        self.N, self.M = N, M
        self.U = U = 7 * M * M
        # Denominators of c include 3, 5, 8 -> lcm = 120; also F1 has 1/(2N) already integer in 2N^3*pi.
        # Choose G = 120 * N^2 (at N=3, G=1080; tail <= 150/1080? Wait: nearest lower exp has small coeff,
        # use 240 * N^2 to guarantee huge margin even at N=3!).
        self.G = G = 240 * N * N
        self.D_max = 36 * U
        need_T = (1 << 20) * N * (G ** self.D_max)
        sigma = ((2 * need_T.bit_length() + 191) // 192) * 192
        self.sigma = sigma
        self.tau = sigma // 2
        self.S = 1 << sigma
        self.T = 1 << self.tau

        self.g_vec = [1 if (3 * y) % M == 0 else 0 for y in range(M)]
        self.g1_vec = [1 if 3 * y == M else 0 for y in range(M)]
        self.g2_vec = [1 if 3 * y == 2 * M else 0 for y in range(M)]
        self.g_ticks = (3 * N) // 2

        # Precompute rank-5 Q and K vectors (floor-rounded to T^{-1} Z)
        # Mode 0 (-): E2 = G^(4t - 7U) * G^(2y - 8U)           -> exp 4t+2y - 15U
        # Mode 1 (-): A+A' = (G^(t-9U)+G^(t-8U)) * G^(2y-9U)   -> exp t+2y - 18U and t+2y - 17U
        # Mode 2 (+): E1 = G^(6Mt-10U) * (1-g(y)) G^(-6My-11U) -> exp 6M(t-y) - 21U
        # Mode 3 (-): self = G^(t-11U) * (G^(-y-12U) + g1(y)G^(-y-13U) + g2(y)G^(-y-14U))
        # Mode 4 (-): F = ((N-2)/(2N)*G^(2t-18U) + max(0,N-4)/(2N)*G^(2t-16U)) * G^(4y-18U)
        #   Wait: for N=3 we omit the F2 term (not needed since N=3, c_t=2 has only 1 other token).
        T = self.T
        self.Q = []
        self.K = []
        for x in range(M):
            q0 = T // (G ** (7 * U - 4 * x))
            k0 = T // (G ** (8 * U - 2 * x))

            q1 = (T * (G ** U + 1)) // (G ** (9 * U - x))
            k1 = T // (G ** (9 * U - 2 * x))

            q2 = T // (G ** (10 * U - 6 * M * x))
            k2 = (1 - self.g_vec[x]) * (T // (G ** (11 * U + 6 * M * x)))

            q3 = T // (G ** (11 * U - x))
            k3 = (
                T // (G ** (12 * U + x))
                + self.g1_vec[x] * (T // (G ** (13 * U + x)))
                + self.g2_vec[x] * (T // (G ** (14 * U + x)))
            )

            # Mode 4: F1 at -36U with (N-2)/(2N), F2 at -34U with (N-4)/(2N) for N>=5
            q4 = ((N - 2) * T) // (2 * N * (G ** (18 * U - 2 * x)))
            if N >= 5:
                q4 += ((N - 4) * T) // (2 * N * (G ** (16 * U - 2 * x)))
            k4 = T // (G ** (18 * U - 4 * x))

            self.Q.append((q0, q1, q2, q3, q4))
            self.K.append((k0, k1, k2, k3, k4))

        # Define output coordinates grouped by semantic detector
        def make_coord(D, c, sgn):
            GD = G ** D
            num = 2 * N * c.numerator * GD
            assert num % c.denominator == 0
            mag = num // c.denominator
            return (sgn * mag, 1 + sgn * mag)

        self.detectors = {}
        # self (c_t): 1<=ct<=N-1 via c=3/8 (+,-); 2<=ct<=N-1 via c=1/3 (-); 3<=ct<=N-1 via c=1/5 (-)
        self.detectors["self_any"] = [make_coord(23 * U, Fraction(3, 8), s) for s in (+1, -1)]
        self.detectors["self_ge2"] = [make_coord(23 * U, Fraction(1, 3), -1)]
        self.detectors["self_ge3"] = [make_coord(23 * U, Fraction(1, 5), -1)]
        # g1, g2 when nonsingleton
        self.detectors["is_g1"] = [make_coord(24 * U, Fraction(3, 8), s) for s in (+1, -1)]
        self.detectors["is_g2"] = [make_coord(25 * U, Fraction(3, 8), s) for s in (+1, -1)]
        # fix_0 (t=0 when nonsingleton)
        self.detectors["is_t0"] = [make_coord(18 * U, Fraction(3, 8), s) for s in (+1, -1)]
        # fix_w with c_{y*} >= 2 (c=1/3, s=-1)
        self.detectors["fix_1_ge2"] = [make_coord(18 * U - M, Fraction(1, 3), -1)]
        self.detectors["fix_2_ge2"] = [make_coord(18 * U - 2 * M, Fraction(1, 3), -1)]
        # dbl_w with c_{s_w} >= 1 (c=3/8, +,-)
        self.detectors["dbl_1_any"] = [make_coord(15 * U - 2 * M, Fraction(3, 8), s) for s in (+1, -1)]
        self.detectors["dbl_2_any"] = [make_coord(15 * U - 4 * M, Fraction(3, 8), s) for s in (+1, -1)]
        # pair_w_ct1 (at -36U + 2wM) and pair_w_ct2 (at -34U + 2wM)
        pair_cs = [Fraction(1, 4), Fraction(5, 8), Fraction(5, 4)]
        for w in (1, 2):
            self.detectors[f"pair_{w}_ct1"] = [make_coord(36 * U - 2 * w * M, c, s) for c in pair_cs for s in (+1, -1)]
            self.detectors[f"pair_{w}_ct2"] = [make_coord(34 * U - 2 * w * M, c, s) for c in pair_cs for s in (+1, -1)]

        self.width = 1 + sum(len(v) for v in self.detectors.values())
        assert self.width == 41
        self._E_cache = {}

    def E(self, t, y):
        key = (t, y)
        if key not in self._E_cache:
            q0, q1, q2, q3, q4 = self.Q[t]
            k0, k1, k2, k3, k4 = self.K[y]
            # score = -(q0*k0 + q1*k1 - q2*k2 + q3*k3 + q4*k4) / S
            u_num = q0 * k0 + q1 * k1 - q2 * k2 + q3 * k3 + q4 * k4
            assert 0 < u_num < self.S
            self._E_cache[key] = certified_floor_S_exp_neg(u_num, self.S)
        return self._E_cache[key]

    def run_receiver(self, hist, t):
        E_by_y = {y: self.E(t, y) for y in hist}
        Z = sum(c * E_by_y[y] for y, c in hist.items())
        A_by_y = {y: (self.S * E_by_y[y]) // Z for y in hist}

        Yg = sum(c * ((A_by_y[y] * (self.g_ticks * self.g_vec[y])) // self.S) for y, c in hist.items())
        flags = {}
        for name, clist in self.detectors.items():
            fired = False
            for C_target, B in clist:
                Y = sum(cy * ((A_by_y[y] * B) // self.S) for y, cy in hist.items())
                if Y != C_target:
                    fired = True
                    break
            flags[name] = fired

        # Pure token-local decision from flags + Yg (NO residual access to t!)
        # 1. Determine min(c_t, 3):
        if not flags["self_any"]:
            # Singleton: c_t = N >= 3 -> strict witness iff 3t == 0 mod M iff Yg == N
            return 1 if Yg == self.N else 0

        # Nonsingleton: 1 <= c_t <= N-1
        ct_ge3 = flags["self_ge3"]
        ct_ge2 = flags["self_ge2"]
        is_3t_w = {0: flags["is_t0"], 1: flags["is_g1"], 2: flags["is_g2"]}

        # Case 1: 3t == 0 mod M and c_t >= 3
        if ct_ge3 and (is_3t_w[0] or is_3t_w[1] or is_3t_w[2]):
            return 1

        # Check w in {1, 2}
        for w in (1, 2):
            if is_3t_w[w]:
                # 3t == wM, and c_t in {1, 2} (since ct_ge3 already returned 1).
                # Only strict witnesses for this w are strict pairs y != z (y,z != t).
                if ct_ge2:
                    # c_t == 2: if N == 3, impossible; else check pair_w_ct2!
                    if self.N >= 4 and flags[f"pair_{w}_ct2"]:
                        return 1
                else:
                    # c_t == 1: check pair_w_ct1!
                    if flags[f"pair_{w}_ct1"]:
                        return 1
            else:
                # 3t != wM -> y*_w != t and s_w != t
                # Case 2: c_t >= 2 and s_w in U
                if ct_ge2 and flags[f"dbl_{w}_any"]:
                    return 1
                # Case 3: c_{y*_w} >= 2
                if flags[f"fix_{w}_ge2"]:
                    return 1
                # Case 4: strict pair (now c_{y*} <= 1, and either c_t == 1 or c_{s_w} == 0 ->
                # E1+E2 cancels (t, s_w) and F1 cancels y* = 1 identically!)
                if flags[f"pair_{w}_ct1"]:
                    return 1
        return 0


def run_strict_index_tests():
    print("=== [6] Strict-Index Match3: failure modes of reuse B10 & exact 1-head extension ===")
    # 6A: Verify concrete counterexamples where reuse B10 != strict-index Match3
    cex = [
        (3, 6, {2: 2, 1: 1}, 2, "3t=M with c_t=2 (needs c_t>=3)"),
        (3, 5, {0: 2, 1: 1}, 0, "t=0 with c_0=2 (needs c_0>=3)"),
        (4, 7, {1: 1, 5: 1, 2: 2}, 1, "c_t=1 with s_1=5 in U (needs c_t>=2)"),
        (4, 7, {1: 1, 3: 1, 2: 2}, 1, "c_{y*}=1 (y*=3, needs c_{y*}>=2)"),
        (6, 10, {1: 1, 8: 2, 2: 3}, 1, "pair_1 contaminated by invalid (t, s_1)=(1, 8)"),
    ]
    for N, M, h, t, desc in cex:
        assert truth_reuse(h, M)[t] == 1 and truth_strict(h, M)[t] == 0
    print(f"  [CONFIRMED] {len(cex)} distinct strict-index counterexamples where reuse=1 but strict=0.")

    # 6B: Exhaustive tick-exact verification of StrictIndexB10 on small (N, M)
    t0 = time.time()
    total = 0
    for N, M in [(3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 2), (4, 3), (4, 4), (4, 5), (5, 2), (5, 3)]:
        m = StrictIndexB10(N, M)
        cnt = 0
        for hist in all_histograms(N, M):
            gt = truth_strict(hist, M)
            for t in hist:
                pred = m.run_receiver(hist, t)
                assert pred == gt[t], (
                    f"STRICT FAIL at N={N},M={M},hist={hist},t={t}: pred={pred}, gt={gt[t]}"
                )
                cnt += 1
        total += cnt
        print(f"  [PASS] Strict-Index N={N}, M={M}: width={m.width}, rank=5, sigma={m.sigma} bits, "
              f"{cnt} exhaustive checks, 0 errors.")

    # 6C: Test all 5 counterexample families + strict-pair-despite-contamination at N=5, M=6 and N=6, M=10
    m56 = StrictIndexB10(5, 6)
    adv_strict = [
        ({2: 2, 1: 1, 3: 1, 5: 1}, "N=5,M=6: 3t=M, c_t=2, NO strict pair for t=2 (1+3=4,1+5=6,3+5=8; wait 2+1+3=6! YES!)"),
        ({2: 2, 1: 2, 5: 1}, "N=5,M=6: 3t=M, c_t=2, strict pair? 2+1+1=4, 2+1+5=8 -> NO for t=2!"),
        ({2: 2, 0: 1, 4: 1, 1: 1}, "N=5,M=6: 3t=M, c_t=2, strict pair 0+4=4 -> YES for t=2 via pair_1_ct2!"),
        ({2: 1, 1: 3, 5: 1}, "N=5,M=6: 3t=M, c_t=1, NO strict pair for t=2"),
        ({2: 1, 0: 1, 4: 1, 1: 2}, "N=5,M=6: 3t=M, c_t=1, strict pair 0+4=4 -> YES for t=2 via pair_1_ct1!"),
        ({1: 1, 4: 1, 2: 3}, "N=5,M=6: c_t=1, s_1=4 in U, NO strict pair for t=1"),
        ({1: 1, 4: 1, 2: 1, 3: 1, 0: 1}, "N=5,M=6: c_t=1, s_1=4 in U AND strict pair 2+3=5 -> YES for t=1!"),
    ]
    for h, desc in adv_strict:
        gt = truth_strict(h, 6)
        for t in h:
            assert m56.run_receiver(h, t) == gt[t], f"FAIL adv strict ({desc}) t={t}"
    print(f"  [PASS] All {len(adv_strict)} adversarial N=5, M=6 strict-index contamination cases verified tick-exact.")
    print(f"  Total strict-index checks: {total} exhaustive + adversarial in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    t_start = time.time()
    check_mode_separation()
    check_decoder_and_g_margins()
    run_proposed_tests()
    run_ablations()
    run_tightened_tests()
    run_strict_index_tests()
    print(f"\nALL B10 AUDIT CHECKS PASSED in {time.time() - t_start:.2f}s.")
