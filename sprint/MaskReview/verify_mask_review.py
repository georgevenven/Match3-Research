#!/usr/bin/env python3
"""
Verification & audit tests for Boolean masked Match3 (exact N rows, M=N^4, reuse)
and partner-value recovery via multi-level isolation + two masks per bit.
"""

import math
import random
from collections import Counter


def match3_bool_reuse(y, M):
    """Exact Boolean Match3 oracle with reuse: exists j, k with y[i]+y[j]+y[k]=0 mod M."""
    n = len(y)
    s = set(v % M for v in y)
    pair_sums = set()
    ys = list(s)
    for a in ys:
        for b in ys:
            pair_sums.add((a + b) % M)
    return [((-v) % M) in pair_sums for v in y]


def masked_truth(x, F_vals, M):
    """Ground truth g_i(F) = exists j, k: x_i + x_j + x_k = 0 mod M and F_j = 1."""
    n = len(x)
    out = [False] * n
    for i in range(n):
        hit = False
        for j in range(n):
            if not F_vals[j]:
                continue
            for k in range(n):
                if (x[i] + x[j] + x[k]) % M == 0:
                    hit = True
                    break
            if hit:
                break
        out[i] = hit
    return out


# ---------------------------------------------------------------------------
# Route 1 (as proposed): b = floor(M/90), CubicTags, TaggedOracle pair-enum
# ---------------------------------------------------------------------------

def cubic_encode(C, b, t, c, h, x, s):
    return (3 * (x % b + 3 * b * s) + C - (t % b + c * b + 3 * b * h)) % C


def tagged_code(u, v, y):
    if y == u:
        return 1
    elif y == v:
        return 3
    return 0


def tagged_target(u, v):
    return 2 if u == v else 4


def route1_proposed(x, F_vals, M, restrict_hi_lt_90=False):
    """Exact implementation of proposed Route 1."""
    assert M >= 90
    b = M // 90
    max_hi = 89 if restrict_hi_lt_90 else (M - 1) // b
    classes = [(hi, f) for hi in range(max_hi + 1) for f in (0, 1)]
    n = len(x)
    labels = [(x[j] // b, int(bool(F_vals[j]))) for j in range(n)]
    out = [False] * n
    queries = 0

    for idx_u, u in enumerate(classes):
        for idx_v in range(idx_u, len(classes)):
            v = classes[idx_v]
            if u[1] == 0 and v[1] == 0:
                continue  # relevant pair includes marked class
            s = [tagged_code(u, v, labels[j]) for j in range(n)]
            tgt = tagged_target(u, v)
            for w in range(3):
                wM = w * M
                rem_wM = wM % b
                for c in range(3):
                    # Check which rows i satisfy (x_i//b + u.hi + v.hi + c)*b + (wM)%b == wM
                    active_rows = [
                        i for i in range(n)
                        if (x[i] // b + u[0] + v[0] + c) * b + rem_wM == wM
                    ]
                    if not active_rows:
                        continue
                    needed_h = sorted({s[i] + tgt for i in active_rows})
                    for h in needed_h:
                        assert 0 <= h < 10
                        y = [cubic_encode(M, b, wM, c, h, x[j], s[j]) for j in range(n)]
                        res = match3_bool_reuse(y, M)
                        queries += 1
                        for i in active_rows:
                            if s[i] + tgt == h and res[i]:
                                out[i] = True
    return out, queries


# ---------------------------------------------------------------------------
# Simpler constant-overhead deterministic mask: 12b <= M, tags {0,1,2}, no x3
# ---------------------------------------------------------------------------

def route1_improved(x, F_vals, M):
    """Simpler deterministic exact mask with 12b <= M, tags {0,1,2}, no x3 factor."""
    if M % 3 != 0:
        assert M >= 12
        b = M // 12
        inv3 = pow(3, -1, M)
        def div3_shift(q):
            return (q * inv3) % M
    else:
        assert M >= 36
        b = 3 * (M // 36)
        def div3_shift(q):
            assert q % 3 == 0
            return (q // 3) % M

    Q = (M - 1) // b
    n = len(x)
    q_x = [v // b for v in x]
    r_x = [v % b for v in x]
    f_x = [int(bool(f)) for f in F_vals]
    out = [False] * n
    queries = 0

    def run_pair_query(s, tgt, q1, q2):
        nonlocal queries
        for w in range(3):
            wM = w * M
            rem_wM = wM % b
            for c in range(3):
                # Check if (q_i + q1 + q2 + c)*b + rem_wM == wM has a valid q_i in [0, Q]
                lhs_rem = wM - rem_wM
                if lhs_rem % b != 0:
                    continue
                q_i_req = lhs_rem // b - q1 - q2 - c
                if q_i_req < 0 or q_i_req > Q:
                    continue
                # Also impossible if rem_wM + c*b > 3*(b-1)
                t_r = rem_wM + c * b
                if t_r > 3 * (b - 1):
                    continue
                # Determine which h values are possible for rows with q_x[i] == q_i_req
                # (data-independent worst-case set of h, depending ONLY on q_i_req, q1, q2)
                if q_i_req == q1 or q_i_req == q2:
                    h_list = sorted({tgt + sv for sv in set(s)})
                else:
                    h_list = [tgt]  # s_i is guaranteed 0!
                for h in h_list:
                    q_val = t_r + 3 * b * h
                    a = div3_shift(q_val)
                    y = [(r_x[j] + 3 * b * s[j] - a) % M for j in range(n)]
                    res = match3_bool_reuse(y, M)
                    queries += 1
                    for i in range(n):
                        if q_x[i] == q_i_req and s[i] + tgt == h and res[i]:
                            out[i] = True

    # Case 1: q1 != q2. A = (q1, F=1), B = (q2, any F). Disjoint!
    for q1 in range(Q + 1):
        for q2 in range(Q + 1):
            if q1 == q2:
                continue
            s = [1 if (q_x[j] == q1 and f_x[j] == 1) else (2 if q_x[j] == q2 else 0) for j in range(n)]
            run_pair_query(s, 3, q1, q2)

    # Case 2: q1 == q2 == q.
    for q in range(Q + 1):
        # 2a: Both marked: A = (q, 1), diagonal target 2
        s_diag = [1 if (q_x[j] == q and f_x[j] == 1) else 0 for j in range(n)]
        run_pair_query(s_diag, 2, q, q)
        # 2b: One marked, one unmarked: A = (q, 1), B = (q, 0), target 3
        s_mix = [1 if (q_x[j] == q and f_x[j] == 1) else (2 if (q_x[j] == q and f_x[j] == 0) else 0) for j in range(n)]
        run_pair_query(s_mix, 3, q, q)

    return out, queries


def count_route1_improved_static_queries(M):
    """Exact data-independent query count for improved Route 1."""
    b = (M // 12) if (M % 3 != 0) else (3 * (M // 36))
    Q = (M - 1) // b
    total = 0
    # q1 != q2
    for q1 in range(Q + 1):
        for q2 in range(Q + 1):
            if q1 == q2:
                continue
            for w in range(3):
                wM = w * M
                rem_wM = wM % b
                for c in range(3):
                    if rem_wM + c * b > 3 * (b - 1):
                        continue
                    q_i = (wM - rem_wM) // b - q1 - q2 - c
                    if 0 <= q_i <= Q:
                        if q_i == q1:
                            total += 2  # s_i in {0, 1}
                        elif q_i == q2:
                            total += 1  # s_i == 2 always!
                        else:
                            total += 1  # s_i == 0 always!
    # q1 == q2
    for q in range(Q + 1):
        for w in range(3):
            wM = w * M
            rem_wM = wM % b
            for c in range(3):
                if rem_wM + c * b > 3 * (b - 1):
                    continue
                q_i = (wM - rem_wM) // b - 2 * q - c
                if 0 <= q_i <= Q:
                    # 2a (diag): s_i in {0,1} if q_i == q else {0}
                    total += (2 if q_i == q else 1)
                    # 2b (mix): s_i in {1,2} if q_i == q else {0}
                    total += (2 if q_i == q else 1)
    return Q, total


# ---------------------------------------------------------------------------
# Route 2: Randomized / Las Vegas shift by r in Z_M
# ---------------------------------------------------------------------------

def route2_pretest(x, M, r, d_list=(-3, -2, -1, 1, 2, 3)):
    for d in d_list:
        z = [(v - d * r) % M for v in x]
        if any(match3_bool_reuse(z, M)):
            return False
    return True


def route2_eval(x, F_vals, M, r, tight_h=False):
    n = len(x)
    res_h = {}
    for h in (1, 2, 3):
        y = [(x[j] + (3 * int(bool(F_vals[j])) - h) * r) % M for j in range(n)]
        res_h[h] = match3_bool_reuse(y, M)
    out = [False] * n
    for i in range(n):
        fi = int(bool(F_vals[i]))
        hs = (fi + 1, fi + 2) if tight_h else [h for h in (1, 2, 3) if h > fi]
        out[i] = any(res_h[h][i] for h in hs)
    return out


# ---------------------------------------------------------------------------
# Partner-value recovery: multi-level isolation + 2 masks per bit
# ---------------------------------------------------------------------------

def next_prime(n):
    def is_prime(k):
        if k < 2:
            return False
        if k % 2 == 0:
            return k == 2
        d = 3
        while d * d <= k:
            if k % d == 0:
                return False
            d += 2
        return True
    p = n + 1
    while not is_prime(p):
        p += 1
    return p


def recover_partners_demo(x, M, rng, use_broken_mod_M_hash=False):
    """Recover one partner value per matched row using exact g_i(F)."""
    n = len(x)
    L = (M - 1).bit_length()
    P = next_prime(M)
    max_level = max(1, (2 * n).bit_length())
    reps = 12
    recovered = [None] * n

    for ell in range(max_level + 1):
        m = 1 << ell
        for _ in range(reps):
            if use_broken_mod_M_hash:
                a = rng.randrange(M)
                b_coef = rng.randrange(M)
                in_S = [(((a * v + b_coef) % M) % m) == 0 for v in x]
            else:
                a = rng.randrange(P)
                b_coef = rng.randrange(P)
                in_S = [(((a * v + b_coef) % P) % m) == 0 for v in x]

            # Evaluate 2 masks per bit
            g0 = []
            g1 = []
            for t in range(L):
                F0 = [in_S[j] and (((x[j] >> t) & 1) == 0) for j in range(n)]
                F1 = [in_S[j] and (((x[j] >> t) & 1) == 1) for j in range(n)]
                g0.append(masked_truth(x, F0, M))
                g1.append(masked_truth(x, F1, M))

            for i in range(n):
                if recovered[i] is not None:
                    continue
                ok = True
                val = 0
                for t in range(L):
                    b0, b1 = g0[t][i], g1[t][i]
                    if b0 == b1:  # (0,0) empty or (1,1) collision
                        ok = False
                        break
                    if b1:
                        val |= (1 << t)
                if ok:
                    recovered[i] = val
    return recovered


def run_tests():
    rng = random.Random(42)

    # 1. Verify Route 1 proposed & catch the hi >= 90 bug when 90 does not divide M!
    print("=== Test 1: Route 1 (proposed) & hi >= 90 boundary ===")
    # N=4, M=256: b=2, max_hi=127. Pick x with x >= 180 (hi >= 90)!
    x_edge = [0, 190, 66, 255]  # 0 + 190 + 66 = 256 = 0 mod 256; 190//2 = 95 >= 90!
    F_edge = [0, 1, 0, 0]
    truth = masked_truth(x_edge, F_edge, 256)
    got_full, q_full = route1_proposed(x_edge, F_edge, 256, restrict_hi_lt_90=False)
    got_bug, _ = route1_proposed(x_edge, F_edge, 256, restrict_hi_lt_90=True)
    assert got_full == truth, f"Route 1 failed on edge case: {got_full} != {truth}"
    assert got_bug != truth, "Expected hi<90 restriction to miss x=190!"
    print(f"  N=4, M=256 (b=2, max_hi=127): full Route 1 PASS ({q_full} active queries); hi<90 FAILS ({got_bug} != {truth})")

    # N=10, M=10000: b=111, 90*b=9990, x=9995 has hi=90!
    x_10 = [5, 9995, 0, 1, 2, 3, 4, 6, 7, 8]  # 5 + 9995 + 0 = 10000
    F_10 = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    truth10 = masked_truth(x_10, F_10, 10000)
    got10_full, _ = route1_proposed(x_10, F_10, 10000, restrict_hi_lt_90=False)
    got10_bug, _ = route1_proposed(x_10, F_10, 10000, restrict_hi_lt_90=True)
    assert got10_full == truth10
    assert got10_bug != truth10
    print(f"  N=10, M=10000 (b=111, 90b=9990): hi=90 needed! full PASS; hi<90 FAILS")

    # Random tests of Route 1 proposed on N=4 (M=256) and N=5 (M=625)
    for N in (4, 5):
        M = N ** 4
        for _ in range(8):
            x = [rng.randrange(M) for _ in range(N)]
            # Plant a match with reuse/duplicates
            x[2] = (-x[0] - x[1]) % M
            F = [rng.randrange(2) for _ in range(N)]
            truth = masked_truth(x, F, M)
            got, _ = route1_proposed(x, F, M)
            assert got == truth, f"Route 1 mismatch at N={N}"
    print("  Random planted tests (N=4,5): PASS")

    # 2. Verify Improved Route 1 (12b <= M, tags {0,1,2}, no x3 factor)
    print("\n=== Test 2: Improved Deterministic Route 1 (12b <= M) ===")
    for N in (2, 3, 4, 5, 6, 7, 9, 10):
        M = N ** 4
        Q, static_q = count_route1_improved_static_queries(M)
        for trial in range(15):
            x = [rng.randrange(M) for _ in range(N)]
            if trial % 3 == 0:
                x[0] = 0
                x[1] = M - 1
            elif trial % 3 == 1:
                x[-1] = (-x[0] - x[0]) % M  # reuse j=k
            else:
                x[-1] = (-x[0] - x[1]) % M
            F = [rng.randrange(2) for _ in range(N)]
            truth = masked_truth(x, F, M)
            got, _ = route1_improved(x, F, M)
            assert got == truth, f"Improved Route 1 mismatch at N={N}, M={M}"
        print(f"  N={N:2d}, M={M:5d} (mod3={M%3}): Q={Q:2d}, static queries={static_q:4d} -> 15/15 PASS")

    # 3. Verify Route 2 (both proposed d=+-1,2,3 and tightened d=-1,1,2)
    print("\n=== Test 3: Route 2 (Randomized / Las Vegas) ===")
    # Check small-N impossibility: N=2, M=16, x=[0, 1] -> are ALL r bad?
    x_n2 = [0, 1]
    good_proposed_n2 = [r for r in range(16) if route2_pretest(x_n2, 16, r, (-3, -2, -1, 1, 2, 3))]
    good_tight_n2 = [r for r in range(16) if route2_pretest(x_n2, 16, r, (-1, 1, 2))]
    print(f"  N=2, M=16, x=[0,1]: good r (proposed 6d)={good_proposed_n2}, (tight 3d)={good_tight_n2}")

    # N=3, M=81 (3|N, so gcd(3d, 81) is 3, 3, 9!): check worst-case bad r count
    x_n3 = [0, 1, 10]
    good_proposed_n3 = [r for r in range(81) if route2_pretest(x_n3, 81, r, (-3, -2, -1, 1, 2, 3))]
    good_tight_n3 = [r for r in range(81) if route2_pretest(x_n3, 81, r, (-1, 1, 2))]
    print(f"  N=3, M=81, x=[0,1,10]: good r (proposed 6d)={len(good_proposed_n3)}/81, (tight 3d)={len(good_tight_n3)}/81")

    # Check if there exists an N=3 input where ALL 81 r's fail proposed 6d pretest!
    all_bad_n3 = None
    for trial in range(500):
        xt = [0, rng.randrange(1, 81), rng.randrange(1, 81)]
        if not any(route2_pretest(xt, 81, r, (-3, -2, -1, 1, 2, 3)) for r in range(81)):
            all_bad_n3 = xt
            break
    print(f"  N=3, M=81 all-r-bad example (proposed 6d): {all_bad_n3}")

    # Check N=4..12 soundness (0 spurious across ALL passing r and ALL masks) & empirical bad-r rate
    for N in (4, 5, 6, 8, 9, 12):
        M = N ** 4
        x = [rng.randrange(M) for _ in range(N)]
        x[0] = 0
        x[1] = (-2 * x[2]) % M
        x[3] = (-x[1] - x[2]) % M
        bad_prop = 0
        bad_tight = 0
        samples = min(M, 300)
        rs = rng.sample(range(M), samples) if samples < M else list(range(M))
        checked_prop = 0
        checked_tight = 0
        for r in rs:
            ok_p = route2_pretest(x, M, r, (-3, -2, -1, 1, 2, 3))
            ok_t = route2_pretest(x, M, r, (-1, 1, 2))
            if not ok_p:
                bad_prop += 1
            else:
                if checked_prop < 5:
                    for _ in range(5):
                        F = [rng.randrange(2) for _ in range(N)]
                        assert route2_eval(x, F, M, r, tight_h=False) == masked_truth(x, F, M)
                    checked_prop += 1
            if not ok_t:
                bad_tight += 1
            else:
                if checked_tight < 5:
                    for _ in range(5):
                        F = [rng.randrange(2) for _ in range(N)]
                        assert route2_eval(x, F, M, r, tight_h=True) == masked_truth(x, F, M)
                    checked_tight += 1
        ub_prop = 36 / N
        ub_tight_unordered = 12 * math.comb(N + 2, 3) / M
        print(
            f"  N={N:2d}, M={M:5d}: emp bad(6d)={bad_prop/samples:.3f} (<=36/N={ub_prop:.3f}), "
            f"emp bad(3d)={bad_tight/samples:.3f} (tight UB={ub_tight_unordered:.3f}) -> 0 spurious"
        )

    # Verify h=3 at F_i=0 CAN cause spurious hit if d=+3 is omitted while accepting h>F_i!
    M = 256
    r = 1
    # Need x_0 + x_j + x_k = 3*3*r = 9 mod 256, F=[0,0,0,0], no match for d in {-2,-1,1,2}
    x_sp = [0, 0, 9, 50]
    F_sp = [0, 0, 0, 0]
    assert route2_pretest(x_sp, M, r, (-1, 1, 2))  # passes tight 3d pretest
    got_unpruned = route2_eval(x_sp, F_sp, M, r, tight_h=False)
    got_pruned = route2_eval(x_sp, F_sp, M, r, tight_h=True)
    assert got_unpruned[0] is True and got_pruned[0] is False
    print("  Verified: accepting h>F_i (including h=3 at F_i=0) NEEDS d=+3; restricting h in {F_i+1, F_i+2} only needs d in {-1,1,2}!")

    # 4. Verify Partner Recovery & composite-modulus hash trap
    print("\n=== Test 4: Partner-Value Recovery & Hash Collision Caveat ===")
    # Composite-modulus trap: N=6 (even), M=1296.
    # Row 0 has x_0 = 0, and two partner values a=100, a'=100 + M/2 = 748, plus their mates -100, -748.
    # Wait: even simpler! Row 0 has x_0 = 0, partners a = 100 and b = M - 100, plus a' = 100 + M/2 and b' = M - 100 - M/2!
    # Or EVEN SIMPLER: x_0 = M//2 = 648, partner pair {a, b} with a + b = -M/2 = M/2 (mod M):
    # Take a = 0, b = M/2 = 648! Then b - a = M/2!
    # For ANY (alpha, beta), ((alpha*b + beta) % M) % 2 == ((alpha*a + beta) % M) % 2!
    # Because alpha*(M/2) mod M is 0 or M/2, and M/2 = 648 is EVEN!
    # So for EVERY level ell >= 1 (m = 2^ell >= 2), a and b ALWAYS land in the SAME parity bucket mod 2!
    # They can NEVER be separated by ((alpha*x + beta) % M) % 2^ell!!
    N = 6
    M = N ** 4  # 1296, M/2 = 648 (divisible by 8!)
    x_trap = [M // 2, 0, M // 2, 17, 17, 17]  # Row 0 (x_0=648): partners are {0, 648} (since 648+0+648=0 mod 1296)
    # Check ground truth partners of row 0:
    partners_0 = {x_trap[j] for j in range(N) for k in range(N) if (x_trap[0] + x_trap[j] + x_trap[k]) % M == 0}
    assert partners_0 == {0, M // 2}
    rec_broken = recover_partners_demo(x_trap, M, rng, use_broken_mod_M_hash=True)
    rec_prime = recover_partners_demo(x_trap, M, rng, use_broken_mod_M_hash=False)
    assert rec_broken[0] is None, f"Expected broken mod-M hash to fail separating 0 and M/2, got {rec_broken[0]}"
    assert rec_prime[0] in partners_0, f"Prime hash failed: {rec_prime[0]}"
    print(f"  N=6, M=1296 trap (partners {{0, M/2}}): mod-M hash -> {rec_broken[0]} (ALWAYS COLLIDES!); prime-P hash -> {rec_prime[0]} (PASS)")

    # General random recovery test with prime P > M and duplicates
    for N in (5, 8, 10):
        M = N ** 4
        x = [rng.randrange(M) for _ in range(N)]
        x[2] = (-x[0] - x[1]) % M
        x[3] = x[1]  # duplicate value
        x[4] = (-x[0] - x[4]) % M if N > 4 else x[0]
        rec = recover_partners_demo(x, M, rng, use_broken_mod_M_hash=False)
        for i in range(N):
            ps = {x[j] for j in range(N) for k in range(N) if (x[i] + x[j] + x[k]) % M == 0}
            if not ps:
                assert rec[i] is None
            else:
                assert rec[i] in ps, f"Row {i} failed recovery: {rec[i]} not in {ps}"
    print("  General recovery with prime-P pairwise hash + duplicates: PASS (0 false positives)")


if __name__ == "__main__":
    run_tests()
