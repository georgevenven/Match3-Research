#!/usr/bin/env python3
"""Independent zero-carry PosFree/TraceWords/MeanOps audit and large-N stress test
for sprint/four_pass.py.

Writes no files outside sprint/FourAudit/.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import isqrt
from random import Random
import sys
import time

sys.path.insert(0, "sprint")
import four_pass as fp
import sliding as sl


def divup(n, b):
    return (n + b - 1) // b


def nearest(a, b):
    return (2 * a + b) // (2 * b)


class StrictPosFreeNet:
    """Simultaneous multi-head PosFree layer engine enforcing:
    - Fixed feature width m = |F| and head count H across all 4 blocks.
    - Every head h in a layer writes to disjoint output slices of F (SparseLayer.route).
    - Next layer's local map act_k receives ONLY the raw concatenated output vector
      of layer k (zero hidden carries across layers).
    - Rigorous checking of both FullHead (fixed-grid) and RealHead (output-grid)
      bounds from work/MeanOps.lean, plus TraceWords alphabet bounds.
    """

    def __init__(self, n, M, wide=False, direct=False):
        self.n = n
        self.M = M
        self.L = (4 * n * (M + 1)).bit_length()
        self.R = 1 << self.L
        self.C = (192 if wide else 4) * self.L
        self.S = 1 << self.C
        assert self.L >= 2 and n <= self.R
        assert 4 * self.R * (n * self.R + 1) < self.S
        self.wide = wide
        self.direct = direct
        self.layer_stats = []
        self.max_key = 0
        self.max_payload = 0

    def run_block(self, name, head_specs):
        """Execute all heads in one PosFree.Block simultaneously.

        head_specs: list of (asks, keys, payloads, width, shared_kv)
          asks: len-n list of int queries
          keys: len-n list of int keys
          payloads: len-n list of dict {col: int_val}
          width: int output channel count for this head
          shared_kv: bool (whether K/V share input features with an earlier head)

        Returns:
          raw_rows: len-n list of dicts representing the raw concatenated output
                    vector raw[i] in R^F, along with per-head slice offsets.
        """
        n = self.n
        offsets = []
        cursor = 0
        in_unshared = 0
        in_shared = 0
        head_outs = []

        for asks, keys, payloads, width, shared_kv in head_specs:
            assert len(asks) == n and len(keys) == n and len(payloads) == n
            offsets.append((cursor, width))
            cursor += width
            in_unshared += 6 + width
            in_shared += 3 if shared_kv else (6 + width)

            groups = defaultdict(Counter)
            counts = Counter()
            for j in range(n):
                k = keys[j]
                v = payloads[j]
                assert 0 <= k < self.M and k < self.R
                if k > self.max_key:
                    self.max_key = k
                for o, val in v.items():
                    assert 0 <= o < width and 0 <= val < self.R
                    if val > self.max_payload:
                        self.max_payload = val
                counts[k] += 1
                groups[k].update(v)

            # Evaluate each distinct query a
            query_cache = {}
            for a in set(asks):
                assert 0 <= a < self.M and a < self.R
                if a > self.max_key:
                    self.max_key = a
                c = counts[a]
                assert c > 0, f"Empty equality class in {name} for query {a}"
                sums = groups[a]
                if self.direct:
                    tally = Counter()
                    m = 0
                    for j in range(n):
                        k = keys[j]
                        qvec = (-self.C * a * a, 2 * self.C * a, -self.C)
                        kvec = (1, k, k * k)
                        score = qvec[0] * kvec[0] + qvec[1] * kvec[1] + qvec[2] * kvec[2]
                        assert score == -self.C * (a - k) ** 2
                        assert score <= 0
                        if score == 0:
                            tally.update(payloads[j])
                            m += 1
                        else:
                            assert score <= -self.C
                    assert m == c and tally == sums
                query_cache[a] = (c, sums)
            head_outs.append((asks, query_cache))

        self.layer_stats.append({
            "name": name,
            "heads": len(head_specs),
            "out_channels": cursor,
            "in_unshared": in_unshared,
            "in_shared": in_shared,
        })
        return head_outs, offsets

    def ticks(self, P, col):
        c, V = P
        t = V.get(col, 0)
        fix = (self.S // c) * t
        y = (self.S * t) // c
        err = self.n * self.R
        low = max(y - err, 0)
        high = y + err
        # MeanOps.error: |read - t/c| < 1/(4*R)
        assert abs(fix * c - self.S * t) * 4 * self.R < self.S * c
        assert max(abs(z * c - self.S * t) for z in (low, high)) * 4 * self.R < self.S * c
        return fix, low, high, t

    def total(self, P, col, count):
        a, l, h, v = self.ticks(P, col)
        z = nearest(a * count, self.S)
        assert z == v == nearest(l * count, self.S) == nearest(h * count, self.S)
        return z

    def copy_val(self, P, col):
        """MeanOps.copy_eq recovery (no indicator channel needed)."""
        a, l, h, v = self.ticks(P, col)
        c, _ = P
        assert v % c == 0
        x = nearest(a, self.S)
        assert x == v // c == nearest(l, self.S) == nearest(h, self.S)
        return x

    def recover_parent_from_ratio(self, P, col, exact_num):
        """Fix B bottom-up recovery: given exact_num = sum_{j in S} v_j > n/2,
        recover exact |S| = round(exact_num / read(col)) under BOTH FullHead and RealHead.
        """
        a, l, h, v = self.ticks(P, col)
        c, _ = P
        assert v == exact_num and exact_num > self.n // 2
        assert l > 0
        # exact_num / (tick / S) = exact_num * S / tick
        z_fix = nearest(exact_num * self.S, a)
        z_hi = nearest(exact_num * self.S, l)
        z_lo = nearest(exact_num * self.S, h)
        assert z_fix == c == z_hi == z_lo, (c, z_fix, z_lo, z_hi)
        return z_fix


def run_strict_zero_carry(x, fix_mode="copy_parents", wide=False, direct=False):
    """Strict zero-carry PosFree execution of the 4-layer algorithm.

    fix_mode:
      - "copy_parents" (Fix A): Pass 2 copy head includes parent_6..parent_0 (+7 scalars).
      - "ratio_parents" (Fix B): Pass 2 copy head keeps only (x, mass, g); act2 recovers
        parent_0..parent_6 bottom-up from (mass, y_0..y_7) via exact ratio rounding.
    """
    n = len(x)
    M = n ** 4
    B = isqrt(n - 1) + 1
    T = n + 1
    assert n >= 2 and min(x) >= 0 and max(x) < M
    net = StrictPosFreeNet(n, M, wide=wide, direct=direct)
    lanes = list(product(range(3), repeat=2))

    # ==================== LAYER 0 (embed: x_i -> X_0[i]) ====================
    # Each row i only sees x[i].
    L1_heads = []
    for l in reversed(range(8)):
        pre = [a // (B ** (l + 1)) for a in x]
        dig = [(a // (B ** l)) % B for a in x]
        L1_heads.append((pre, pre, [{j: 1} for j in dig], B, False))
    # Copy head (MeanOps.copy style: 1 channel for x_i)
    L1_heads.append((list(x), list(x), [{0: a} for a in x], 1, False))

    L1_outs, _ = net.run_block("Layer1", L1_heads)

    # ==================== ACT 1 (purely row-local from L1_outs[i]) ====================
    state1 = []
    for i in range(n):
        # Recover x_i ONLY from copy head
        xi = net.copy_val(L1_outs[8][1][L1_outs[8][0][i]], 0)
        physical = 0
        mass = n
        parents = []  # parents[k] corresponds to l = 7 - k
        for k, l in enumerate(reversed(range(8))):
            dig = (xi // (B ** l)) % B
            parents.append(mass)
            P = L1_outs[k][1][L1_outs[k][0][i]]
            for h in range(dig):
                physical += net.total(P, h, mass)
            mass = net.total(P, dig, mass)
        g = physical // B
        state1.append((xi, physical, mass, g, parents))

    # ==================== LAYER 2 (queries/keys/payloads ONLY from state1[i]) ====================
    z = [0] * n
    L2_heads = []
    # Head 0: uniform preblock summary (width 3B)
    raw_pay = []
    for xi, p, s, u, _ in state1:
        d_pay = {3 * u: 1, 3 * u + 1: T // s}
        if p + s >= min(n, B * (u + 1)):
            d_pay[3 * u + 2] = (T * xi) // s
        raw_pay.append(d_pay)
    L2_heads.append((z, z, raw_pay, 3 * B, False))

    # Heads 1..8: 8 inverse-multiplicity radix prefix heads (width B each)
    for l in reversed(range(8)):
        pre = [st[0] // (B ** (l + 1)) for st in state1]
        pay = [{(st[0] // (B ** l)) % B: T // st[2]} for st in state1]
        L2_heads.append((pre, pre, pay, B, False))

    # Head 9: copy head
    if fix_mode == "copy_parents":
        # Copy (x, mass, g, parent_6..parent_0) = 10 scalars (parent_7 = n is public)
        copy2_pay = [
            {0: st[0], 1: st[2], 2: st[3], **{3 + idx: st[4][1 + idx] for idx in range(7)}}
            for st in state1
        ]
        copy2_w = 10
    elif fix_mode == "ratio_parents":
        copy2_pay = [{0: st[0], 1: st[2], 2: st[3]} for st in state1]
        copy2_w = 3
    else:
        raise ValueError(fix_mode)
    keys2_copy = [st[0] for st in state1]
    L2_heads.append((keys2_copy, keys2_copy, copy2_pay, copy2_w, False))

    L2_outs, _ = net.run_block("Layer2", L2_heads)

    # ==================== ACT 2 (purely row-local from L2_outs[i]) ====================
    # NOTE: Identical copies run identically; we still decode per-row cleanly using
    # a per-distinct-value cache of purely row-local work only to speed up huge N.
    state2 = []
    # First verify uniform raw summary at row 0, and confirm every row sees identical raw
    raw_P0 = L2_outs[0][1][0]
    remap = {}
    sizes = []
    pop = []
    top = []
    for u in range(B):
        P_u = net.total(raw_P0, 3 * u, n)
        c_u = divup(net.total(raw_P0, 3 * u + 1, n), T)
        e_u = divup(net.total(raw_P0, 3 * u + 2, n), T)
        assert 0 <= c_u <= B
        if not c_u:
            assert P_u == 0
            continue
        if not sizes or sizes[-1] + c_u > 2 * B:
            sizes.append(0)
            pop.append(0)
            top.append(0)
        remap[u] = len(sizes) - 1
        sizes[-1] += c_u
        pop[-1] += P_u
        top[-1] = e_u
    d_total = sum(sizes)
    G = len(sizes)
    assert G * G <= d_total
    assert G <= (B + 1) // 2

    def req_local(r, f, w):
        if r >= G * G:
            return None
        a = list(divmod(r, G))
        a.insert(f, 0)
        if 0 in a[:f]:
            return None
        for t in range(G - max(a)):
            I = tuple(u + t for u in a)
            if sum(top[u] for u in I) >= w * M:
                return I
        return None

    act2_cache = {}
    for i in range(n):
        cP = L2_outs[9][1][L2_outs[9][0][i]]
        xi = net.copy_val(cP, 0)
        if xi in act2_cache:
            state2.append(act2_cache[xi])
            continue
        mass = net.copy_val(cP, 1)
        g = net.copy_val(cP, 2)
        if fix_mode == "copy_parents":
            parents = [n] + [net.copy_val(cP, 3 + idx) for idx in range(7)]
        else:
            # Fix B: recover parents bottom-up from l = 0..7!
            parents_rev = []
            exact_num = mass * (T // mass)
            for l in range(8):
                k = 7 - l  # head index 1 + k
                dig = (xi // (B ** l)) % B
                P = L2_outs[1 + k][1][L2_outs[1 + k][0][i]]
                par = net.recover_parent_from_ratio(P, dig, exact_num)
                parents_rev.append(par)
                exact_num = sum(net.total(P, h, par) for h in range(B))
            assert parents_rev[-1] == n
            parents = list(reversed(parents_rev))

        rank = 0
        for k, l in enumerate(reversed(range(8))):
            dig = (xi // (B ** l)) % B
            P = L2_outs[1 + k][1][L2_outs[1 + k][0][i]]
            par = parents[k]
            for h in range(dig):
                rank += divup(net.total(P, h, par), T)

        grp = remap[g]
        off = rank - sum(sizes[:grp])
        assert 0 <= off < sizes[grp]
        jobs = [req_local(rank, f, w) for f, w in lanes]
        dest = [I[0] if I is not None else 0 for I in jobs]
        fetched_meta = []
        for I in jobs:
            for u in (I if I is not None else (0, 0, 0)):
                fetched_meta.append(sizes[u])
                fetched_meta.append(pop[u])
        st2 = (xi, grp, off, mass, dest, [int(I is not None) for I in jobs], fetched_meta, jobs)
        act2_cache[xi] = st2
        state2.append(st2)

    # ==================== LAYER 3 (ONLY from state2[i]) ====================
    L3_heads = []
    # Head 0: uniform route populations (width 9B; actually 9*G <= 9*((B+1)//2))
    rc_pay = [{l * B + st[4][l]: 1 for l in range(9)} for st in state2]
    L3_heads.append((z, z, rc_pay, 9 * B, False))

    # Heads 1..27: 27 diagonal block fetches sharing keys=group and pay=block_pay
    groups_all = [st[1] for st in state2]
    block_pay = [{2 * st[2]: 1, 2 * st[2] + 1: st[0]} for st in state2]
    first_fetch = True
    for l in range(9):
        for o in range(3):
            asks = [st[7][l][o] if st[7][l] is not None else 0 for st in state2]
            L3_heads.append((asks, groups_all, block_pay, 4 * B, not first_fetch))
            first_fetch = False

    # Head 28: copy head (76 scalars, no indicator needed with MeanOps.copy)
    copy3_pay = []
    for st in state2:
        xi, grp, off, mass, dest, valids, fmeta, _ = st
        tup = (xi, grp, off, mass, *dest, *valids, *fmeta)
        assert len(tup) == 76
        copy3_pay.append({idx: val for idx, val in enumerate(tup)})
    keys3_copy = [st[0] for st in state2]
    L3_heads.append((keys3_copy, keys3_copy, copy3_pay, 76, False))

    L3_outs, _ = net.run_block("Layer3", L3_heads)

    # ==================== ACT 3 (purely row-local from L3_outs[i]) ====================
    # Notice: NO G, NO top, NO global sizes/pop arrays used here!
    state3 = []
    act3_cache = {}
    rc_P = L3_outs[0][1][0]
    for i in range(n):
        cP = L3_outs[28][1][L3_outs[28][0][i]]
        xi = net.copy_val(cP, 0)
        if xi in act3_cache:
            state3.append(act3_cache[xi])
            continue
        grp = net.copy_val(cP, 1)
        off = net.copy_val(cP, 2)
        mass = net.copy_val(cP, 3)
        dest = [net.copy_val(cP, 4 + l) for l in range(9)]
        valids = [net.copy_val(cP, 13 + l) for l in range(9)]
        fmeta = [net.copy_val(cP, 22 + k) for k in range(54)]
        # Own route populations read ONLY at grp (no G needed!)
        my_routes = [net.total(rc_P, l * B + grp, n) for l in range(9)]

        events = []
        for l, (f, w) in enumerate(lanes):
            if not valids[l]:
                events.append({})
                continue
            decoded_blocks = []
            for o in range(3):
                h_idx = 1 + 3 * l + o
                P = L3_outs[h_idx][1][L3_outs[h_idx][0][i]]
                sz_u = fmeta[6 * l + 2 * o]
                pop_u = fmeta[6 * l + 2 * o + 1]
                items = []
                for h in range(sz_u):
                    s = net.total(P, 2 * h, pop_u)
                    v = net.total(P, 2 * h + 1, pop_u)
                    assert s > 0 and v % s == 0
                    items.append((v // s, s))
                decoded_blocks.append(items)
            A, L_blk, R_blk = decoded_blocks
            right = dict(R_blk)
            V = Counter()
            for h, (a, _) in enumerate(A):
                for b, s in L_blk:
                    c = w * M - a - b
                    if c in right:
                        t = right[c]
                        V[2 * h] += s * t
                        V[2 * h + 1] += (s - (a == b)) * max(0, t - (a == c) - (b == c))
            events.append({j: (v * T) // mass for j, v in V.items() if v})

        st3 = (xi, grp, off, dest, my_routes, events)
        act3_cache[xi] = st3
        state3.append(st3)

    # ==================== LAYER 4 (ONLY from state3[i]) ====================
    L4_heads = []
    for l in range(9):
        asks = [st[1] if st[4][l] else st[3][l] for st in state3]
        keys = [st[3][l] for st in state3]
        pays = [st[5][l] for st in state3]
        L4_heads.append((asks, keys, pays, 4 * B, False))

    # Head 9: copy head (off + 9 my_routes = 10 scalars; x_i not even needed in read!)
    copy4_pay = [{0: st[2], **{1 + l: st[4][l] for l in range(9)}} for st in state3]
    keys4_copy = [st[0] for st in state3]
    L4_heads.append((keys4_copy, keys4_copy, copy4_pay, 10, False))

    L4_outs, _ = net.run_block("Layer4", L4_heads)

    # ==================== READ (purely row-local from L4_outs[i]) ====================
    answers = []
    for i in range(n):
        cP = L4_outs[9][1][L4_outs[9][0][i]]
        off = net.copy_val(cP, 0)
        my_routes = [net.copy_val(cP, 1 + l) for l in range(9)]
        ans = [0, 0]
        for l in range(9):
            P_cnt = my_routes[l]
            if not P_cnt:
                continue
            P = L4_outs[l][1][L4_outs[l][0][i]]
            for policy in (0, 1):
                ans[policy] += divup(net.total(P, 2 * off + policy, P_cnt), T)
        answers.append(ans)

    return answers, G, net


def independent_oracle(x):
    """Direct O(N^2) exact reference counter."""
    n = len(x)
    M = n ** 4
    m = Counter(x)
    uniq = list(m.items())
    sums = Counter()
    doubles = Counter()
    for a, ca in uniq:
        doubles[(2 * a) % M] += ca
        for b, cb in uniq:
            sums[(a + b) % M] += ca * cb
    res = []
    for a in x:
        reuse = sums[(-a) % M]
        strict = reuse - 2 * m[(-2 * a) % M] - doubles[(-a) % M] + 2 * (3 * a % M == 0)
        res.append([reuse, strict])
    return res


def brute_triple_oracle(x):
    """Exact O(N^3) brute force over all index triples (i, j, k) for small N."""
    n = len(x)
    M = n ** 4
    res = [[0, 0] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if (x[i] + x[j] + x[k]) % M == 0:
                    res[i][0] += 1
                    if i != j and i != k and j != k:
                        res[i][1] += 1
    return res


def check_pass2_hidden_carry_in_original():
    """Verify statically and explicitly that sprint/four_pass.py line 47 uses
    `parent[i]` from Pass 1's `inputs` list even though line 48 only calls
    `copy(list(zip(x, mass, g)))`.
    """
    with open("sprint/four_pass.py") as f:
        src = f.read()
    assert "for pre,dig,parent in inputs:" in src
    assert "net.total(y[a],h,parent[i])" in src
    assert "copy(list(zip(x,mass,g)))" in src
    return True


def run_suite():
    t0 = time.time()
    assert check_pass2_hidden_carry_in_original()
    print("[1] Confirmed Pass 2 hidden carry of `parent[i]` in sprint/four_pass.py (lines 44-48).")

    # 1. Small exhaustive + O(N^3) brute force verification (both Fix A & Fix B, direct & wide)
    rng = Random(20261213)
    small_count = 0
    for n in range(2, 8):
        M = n ** 4
        vals = [0, 1, M // 3, (2 * M) // 3, M // 2, M - 2, M - 1]
        # Sample + edge cases
        test_xs = [
            [0] * n,
            [M - 1] * n,
            [M // 3] * n,
            [(2 * M) // 3] * n,
            [0] + [1] * (n - 1),
            [0] * (n - 1) + [M - 1],
            list(range(n)),
            [M - 1 - i for i in range(n)],
        ]
        for _ in range(25):
            test_xs.append([rng.choice(vals) for _ in range(n)])
        for x in test_xs:
            ref = brute_triple_oracle(x)
            assert ref == independent_oracle(x)
            a_orig, g_orig = fp.run(x, direct=(n <= 4), wide=(n <= 5))
            a_fixA, g_fixA, netA = run_strict_zero_carry(x, "copy_parents", wide=(n <= 5), direct=(n <= 4))
            a_fixB, g_fixB, netB = run_strict_zero_carry(x, "ratio_parents", wide=(n <= 5), direct=(n <= 4))
            assert a_orig == ref == a_fixA == a_fixB
            assert g_orig == g_fixA == g_fixB
            small_count += 1
    print(f"[2] Small brute-force O(N^3) + direct + wide=True (N=2..7): {small_count} instances PASS.")

    # 2. Adversarial edge cases: boundary squares, multi-block runs, remainder stress, empty routes
    adv_ns = [8, 9, 10, 15, 16, 17, 24, 25, 26, 35, 36, 37, 48, 49, 50, 63, 64, 65, 99, 100, 101]
    adv_count = 0
    max_G_ratio = 0.0
    for n in adv_ns:
        M = n ** 4
        B = isqrt(n - 1) + 1
        cases = []
        # (a) All equal at M-1 (max payload (n+1)*(M-1))
        cases.append([M - 1] * n)
        # (b) All equal at M//3 (if 3|M) or 0
        cases.append([(M // 3) if M % 3 == 0 else 0] * n)
        # (c) Multi-block-spanning run skipping middle preblocks
        cases.append([0] + [1] * (n - 2) + [M - 1])
        # (d) Alternating heavy runs (size 2B) + singletons -> sparse nonempty preblocks
        arr = []
        v = 0
        while len(arr) < n:
            arr.append(v)
            v += 1
            if len(arr) + 2 * B <= n:
                arr.extend([v] * (2 * B))
                v += 1
        cases.append(arr[:n])
        # (e) Worst-case greedy merge pressure: alternating runs creating preblock c_u = B, 1, B, 1...
        arr2 = []
        v = 100
        blk = 0
        while len(arr2) < n:
            if blk % 2 == 0:
                take = min(B, n - len(arr2))
                for _ in range(take):
                    arr2.append(v)
                    v += 7
            else:
                take = min(B, n - len(arr2))
                arr2.extend([v] * take)
                v += 7
            blk += 1
        cases.append(arr2[:n])
        # (f) Remainder stress: many multiplicities s_v dividing n (so T % s_v = 1) or s_v = 2,3,5,7...
        arr3 = []
        v = 0
        m_list = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
        idx = 0
        while len(arr3) < n:
            mult = min(m_list[idx % len(m_list)], n - len(arr3))
            arr3.extend([v] * mult)
            v += M // (n + 5)
            idx += 1
        cases.append(arr3[:n])
        # (g) Planted multi-wrap solutions with duplicates & all coincidence patterns
        arr4 = [rng.randrange(M) for _ in range(n)]
        for t in range(min(5, n // 4)):
            a0 = arr4[4 * t]
            b0 = arr4[4 * t + 1]
            arr4[4 * t + 2] = (-a0 - b0) % M
            arr4[4 * t + 3] = (-2 * a0) % M
        cases.append(arr4)

        for ci, x in enumerate(cases):
            rng.shuffle(x)
            ref = independent_oracle(x)
            a_orig, g_orig = fp.run(x, direct=False, wide=(n <= 37 and ci in (0, 2, 5)))
            a_fixA, g_fixA, _ = run_strict_zero_carry(x, "copy_parents", wide=(n <= 37 and ci == 0))
            a_fixB, g_fixB, _ = run_strict_zero_carry(x, "ratio_parents", wide=(n <= 37 and ci == 5))
            assert a_orig == ref == a_fixA == a_fixB
            assert g_orig == g_fixA == g_fixB
            max_G_ratio = max(max_G_ratio, g_fixA / ((B + 1) // 2))
            adv_count += 1
    print(f"[3] Adversarial boundary/remainder/skew suite (N=8..101): {adv_count} instances PASS (max G/floor((B+1)/2)={max_G_ratio:.3f}).")

    # 3. Large-N independent tests up to N = 1024
    large_ns = [255, 256, 257, 361, 512, 729, 1000, 1024]
    large_count = 0
    for n in large_ns:
        M = n ** 4
        B = isqrt(n - 1) + 1
        # Mix of dense modular subgroup (max G, huge counts), skewed multisets, random planted
        test_xs = [
            [i * (n ** 3) for i in range(n)],
            [(i * i + 3 * i) % M for i in range(n)],
            [rng.randrange(2 * B) * (n ** 3) for _ in range(n)],
        ]
        # Planted random with duplicates
        r_arr = [rng.randrange(M) for _ in range(n)]
        for t in range(10):
            r_arr[3 * t + 2] = (-r_arr[3 * t] - r_arr[3 * t + 1]) % M
        for t in range(5):
            r_arr[n - 1 - t] = r_arr[3 * t]  # duplicate witness
        test_xs.append(r_arr)

        for ci, x in enumerate(test_xs):
            rng.shuffle(x)
            ref = independent_oracle(x)
            # Test original four_pass.py on all large cases
            a_orig, g_orig = fp.run(x, direct=False, wide=(ci == 0 and n <= 512))
            assert a_orig == ref
            # Test strict zero-carry (Fix A and Fix B) on representative large cases
            if ci in (0, 2, 3):
                mode = "copy_parents" if ci != 2 else "ratio_parents"
                a_zc, g_zc, net = run_strict_zero_carry(x, mode, wide=(ci == 0 and n == 256))
                assert a_zc == ref and g_zc == g_orig
                if n == 1024 and ci == 0:
                    print(f"    N={n} (B={B}, G={g_zc}, L={net.L}, max_key={net.max_key}, max_pay={net.max_payload}<R={net.R}):")
                    for st in net.layer_stats:
                        print(f"      {st}")
            large_count += 1
        print(f"    Large N={n} (B={B}) complete ({len(test_xs)} cases, elapsed {time.time()-t0:.1f}s)", flush=True)

    print(f"[4] Large-N suite (N=255..1024): {large_count} instances PASS in {time.time()-t0:.1f}s.")
    print("AUDIT_ALL_PASS")


if __name__ == "__main__":
    run_suite()
