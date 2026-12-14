"""Experimental verification for QLower:
1. Exact audit of the single-set R-round adversary (n > prod(q_i + 1)).
2. New deterministic R-round tree-isolation upper bound for N simultaneous sets
   (both unrestricted and actual Match3 masks).
3. Match3 embedding for row-local lower bound transfer + 1-mask global-transcript leakage.
4. Randomized zero-error (1-round with abort / 2-round zero-abort Las Vegas) verification.
"""
from math import ceil, log2
from random import Random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import masks as match3_masks


def verify_adversary_single(n, qs, rng, trials=50):
    """Test the R-round adversary against randomized adaptive strategies."""
    R = len(qs)
    prod = 1
    for q in qs:
        prod *= (q + 1)
    assert n > prod

    # Suffix products b_i = prod_{j > i} (q_j + 1), b_{R-1} = 1
    b = [1] * R
    for i in range(R - 2, -1, -1):
        b[i] = b[i + 1] * (qs[i + 1] + 1)

    for _ in range(trials):
        W = set(range(n))
        yes_constraints = [set(W)]  # W_0 = [n]
        no_constraints = []
        for i in range(R):
            # Generate q_i diverse masks (blocks, random, small, overlapping)
            batch = []
            w_list = sorted(W)
            for m in range(qs[i]):
                mode = m % 4
                if mode == 0 and w_list:
                    sz = max(1, len(w_list) // (qs[i] + 1))
                    start = (m * sz) % len(w_list)
                    F = set(w_list[start:start + sz])
                elif mode == 1:
                    F = {x for x in range(n) if rng.random() < 0.5}
                elif mode == 2:
                    F = set(rng.sample(w_list, min(len(w_list), b[i])))
                else:
                    F = set(rng.sample(range(n), rng.randint(1, n)))
                batch.append(F)

            # Adversary fixed-point NO deletion
            unmarked = list(range(len(batch)))
            changed = True
            while changed:
                changed = False
                for idx in list(unmarked):
                    if len(batch[idx] & W) <= b[i]:
                        W -= batch[idx]
                        no_constraints.append(batch[idx])
                        unmarked.remove(idx)
                        changed = True
            for idx in unmarked:
                yes_constraints.append(batch[idx])

            # Check invariant: every YES constraint has |Y & W| > b[i]
            for Y in yes_constraints:
                assert len(Y & W) > b[i], f"Invariant violated at round {i}"
            for F in no_constraints:
                assert len(F & W) == 0

        # End: for EVERY x in [n], S_x = W \ {x} is nonempty and consistent
        for x in range(n):
            Sx = W - {x}
            assert len(Sx) >= 1 and x not in Sx
            assert all(len(Sx & Y) >= 1 for Y in yes_constraints)
            assert all(len(Sx & F) == 0 for F in no_constraints)


def greedy_isolating_cover(T_list, B, rng):
    """Deterministically (seeded for tie-breaking/candidates) build subsets C <= [B]
    such that every nonempty T in T_list has |C & T| == 1 for some C.
    Uses exact greedy selection over dyadic-scale candidates (or deterministic search).
    """
    uncovered = list(T_list)
    covers = []
    # Exact deterministic greedy via conditional expectations / derandomization:
    # For each scale s = 2^r, derandomize Bern(1/(2s)) bit-by-bit!
    max_r = max(0, (B - 1).bit_length())
    while uncovered:
        # Pick the scale with most uncovered sets
        best_C = None
        best_hit = -1
        for r in range(max_r + 1):
            s = 1 << r
            bucket = [T for T in uncovered if s <= len(T) < 2 * s]
            if not bucket:
                continue
            p = min(0.5, 1.0 / (2 * s))
            if s == 1:
                # For size-1 sets, C = all [B] hits EVERY size-1 set in exactly 1 element!
                C = set(range(B))
                hit = sum(1 for T in uncovered if len(T & C) == 1)
                if hit > best_hit:
                    best_hit = hit
                    best_C = C
                continue
            # Method of conditional expectations over c = 0..B-1 for E[sum_{T in bucket} 1[|C & T| == 1]]
            chosen = set()
            decided = set()
            # Track for each T in bucket: k_in = |T & chosen|, rem = |T \ decided|
            k_in = [0] * len(bucket)
            rem = [len(T) for T in bucket]
            # Precompute powers
            pow1mp = [1.0] * (B + 1)
            for j in range(1, B + 1):
                pow1mp[j] = pow1mp[j - 1] * (1.0 - p)
            # Invert map: element -> list of T indices in bucket
            inv = [[] for _ in range(B)]
            for idx, T in enumerate(bucket):
                for c in T:
                    inv[c].append(idx)
            for c in range(B):
                # Compare conditional expectation if c in C vs c not in C
                e_in = 0.0
                e_out = 0.0
                for idx in inv[c]:
                    k = k_in[idx]
                    rm = rem[idx] - 1
                    # If c in C: new k = k + 1
                    if k + 1 == 1:
                        e_in += pow1mp[rm]
                    # If c not in C: new k = k
                    if k == 1:
                        e_out += pow1mp[rm]
                    elif k == 0 and rm >= 1:
                        e_out += rm * p * pow1mp[rm - 1]
                put_in = (e_in >= e_out)
                if put_in:
                    chosen.add(c)
                decided.add(c)
                for idx in inv[c]:
                    if put_in:
                        k_in[idx] += 1
                    rem[idx] -= 1
            hit = sum(1 for T in uncovered if len(T & chosen) == 1)
            if hit > best_hit:
                best_hit = hit
                best_C = chosen
        assert best_hit >= 1
        covers.append(best_C)
        uncovered = [T for T in uncovered if len(T & best_C) != 1]
    return covers


def tree_isolation_simultaneous(sets, U_size, R):
    """Deterministic R-round simultaneous single-element recovery for len(sets) sets
    over [U_size]. Returns (outputs, masks_per_round).
    """
    N = len(sets)
    B = 1
    while B ** R < U_size:
        B += 1
    rng = Random(0)

    # Represent depth-d node as tuple of length d in [B]^d.
    # Leaves correspond to integers in [0, B^R); elements >= U_size are empty padding.
    def leaves_of(node, depth):
        rem_d = R - depth
        base = 0
        for digit in node:
            base = base * B + digit
        lo = base * (B ** rem_d)
        hi = min(U_size, (base + 1) * (B ** rem_d))
        return range(lo, hi)

    # Start of round d (1..R):
    # D_list: list of lists of depth-(d-1) nodes
    # assign[i] = (ell, u) where u in D_list[ell] is the unique node hit by sets[i]
    D_list = [[()]]
    assign = [(0, ()) for _ in range(N)]
    masks_per_round = []

    for d in range(1, R + 1):
        num_children_to_query = B if d < R else (B - 1)
        round_masks = 0
        # For each ell, collect responses for all i assigned to ell
        T_of = [set() for _ in range(N)]
        for ell, D in enumerate(D_list):
            group = [i for i in range(N) if assign[i][0] == ell]
            if not group:
                continue
            for r in range(num_children_to_query):
                F = set()
                for u in D:
                    child = u + (r,)
                    F.update(leaves_of(child, d))
                round_masks += 1
                # Oracle returns 1 bit per set i in [N]
                for i in group:
                    if sets[i] & F:
                        T_of[i].add(r)
        masks_per_round.append(round_masks)

        if d == R:
            out = []
            for i in range(N):
                u = assign[i][1]
                r_star = min(T_of[i]) if T_of[i] else (B - 1)
                leaf = u + (r_star,)
                val = 0
                for dig in leaf:
                    val = val * B + dig
                assert val in sets[i], f"False positive for set {i}!"
                out.append(val)
            return out, masks_per_round

        # Build next D_list using deterministic greedy isolating cover per group ell
        new_D_list = []
        new_assign = [None] * N
        for ell, D in enumerate(D_list):
            group = [i for i in range(N) if assign[i][0] == ell]
            if not group:
                continue
            covers = greedy_isolating_cover([T_of[i] for i in group], B, rng)
            base_idx = len(new_D_list)
            for C in covers:
                new_D_list.append([u + (r,) for u in D for r in sorted(C)])
            for i in group:
                # Find first C with |C & T_of[i]| == 1
                for m_idx, C in enumerate(covers):
                    inter = C & T_of[i]
                    if len(inter) == 1:
                        r_star = next(iter(inter))
                        new_assign[i] = (base_idx + m_idx, assign[i][1] + (r_star,))
                        break
                assert new_assign[i] is not None
        D_list = new_D_list
        assign = new_assign


def verify_match3_transfer_and_leakage():
    """Verify exact Match3 embedding for row-local lower bound AND 1-mask global leakage."""
    rng = Random(2026)
    for n in (6, 12, 20):
        N = 2 * n + 1
        M = max(2000 * n, N ** 4)
        for _ in range(10):
            S = set(rng.sample(range(1, n + 1), rng.randint(1, n)))
            X = [0] * N
            X[0] = 10 * n
            for t in range(1, n + 1):
                X[t] = 20 * n + t
                X[n + t] = (M - 30 * n - t) if t in S else (100 * n + t)
            # Check exact partner indices of row 0
            partners_0 = {j for j in range(N) if any((X[0] + X[j] + X[k]) % M == 0 for k in range(N))}
            expected = S | {n + t for t in S}
            assert partners_0 == expected, f"Mismatch: {partners_0} vs {expected}"
            # Check 1-mask global-transcript leakage: mask f = {0}
            f_zero = [1 if j == 0 else 0 for j in range(N)]
            global_ans = [any(f_zero[j] and (X[i] + X[j] + X[k]) % M == 0 for j in range(N) for k in range(N))
                          for i in range(N)]
            leaked_S = {t for t in range(1, n + 1) if global_ans[t]}
            assert leaked_S == S, "Global 1-mask leakage failed!"

    # Also test tree-isolation upper bound on actual Match3 partner sets
    for N in (16, 32, 64):
        M = N ** 4
        X = [rng.randrange(M) for _ in range(N)]
        # Plant triples so many rows are positive
        for i in range(0, N - 2, 3):
            X[i + 2] = (-X[i] - X[i + 1]) % M
        # Compute exact index partner sets for all positive rows
        pos_sets = []
        pos_rows = []
        for i in range(N):
            ps = {j for j in range(N) if any((X[i] + X[j] + X[k]) % M == 0 for k in range(N))}
            if ps:
                pos_rows.append(i)
                pos_sets.append(ps)
        for R in (2, 3):
            out, mpr = tree_isolation_simultaneous(pos_sets, N, R)
            for row, j in zip(pos_rows, out):
                assert any((X[row] + X[j] + X[k]) % M == 0 for k in range(N))
        print(f"Match3 tree-isolation N={N}, pos={len(pos_rows)}, R=2/3 PASS (R=3 masks/round={mpr})")


def verify_las_vegas(N=64, trials=20):
    """Verify 1-round zero-false-positive (with abort) and 2-round zero-abort Las Vegas."""
    rng = Random(12345)
    L = (N - 1).bit_length()
    max_r = L
    T = int(ceil(6 * log2(N + 2)))
    total_q = 0
    aborts = 0
    for _ in range(trials):
        # Mix of scales for N simultaneous sets
        sets = []
        for i in range(N):
            sz = min(N, 1 << (i % (L + 1)))
            sets.append(set(rng.sample(range(N), sz)))
        # Round 1: randomized isolation + paired bit-masks
        masks_r1 = 0
        out = [None] * N
        for r in range(max_r + 1):
            p = 0.5 ** r
            for _t in range(T):
                A = {v for v in range(N) if rng.random() < p}
                t0 = [0] * N
                t1 = [0] * N
                for b in range(L):
                    F0 = {v for v in A if ((v >> b) & 1) == 0}
                    F1 = A - F0
                    masks_r1 += 2
                    for i in range(N):
                        if out[i] is None:
                            if sets[i] & F0:
                                t0[i] |= (1 << b)
                            if sets[i] & F1:
                                t1[i] |= (1 << b)
                high = (1 << L) - 1
                for i in range(N):
                    if out[i] is None and (t0[i] | t1[i]) == high and (t0[i] & t1[i]) == 0:
                        out[i] = t1[i]
                        assert out[i] in sets[i], "FALSE POSITIVE!"
        q = masks_r1
        if any(v is None for v in out):
            aborts += 1
            # Round 2 fallback: N-1 singletons
            q += N - 1
            for i in range(N):
                if out[i] is None:
                    out[i] = min(sets[i])
        total_q += q
    print(f"Las Vegas N={N}: avg masks={total_q/trials:.1f}, R1 aborts={aborts}/{trials}, 0 false positives PASS")


if __name__ == "__main__":
    rng = Random(42)
    for qs in ([5], [3, 3], [2, 3, 2], [4, 2, 2]):
        prod = 1
        for q in qs:
            prod *= (q + 1)
        verify_adversary_single(prod + 1, qs, rng, trials=40)
    print("Adversary audit PASS for all tested batch profiles")

    # Test tree-isolation on unrestricted N simultaneous sets across scales
    for N, R in [(64, 2), (64, 3), (256, 2), (256, 3), (256, 4)]:
        sets = []
        for i in range(N):
            sz = min(N, 1 << (i % (N.bit_length())))
            sets.append(set(rng.sample(range(N), sz)))
        out, mpr = tree_isolation_simultaneous(sets, N, R)
        print(f"Unrestricted tree-isolation N={N}, R={R}: masks/round={mpr}, total={sum(mpr)} PASS")

    verify_match3_transfer_and_leakage()
    verify_las_vegas()
    print("ALL PASS")
