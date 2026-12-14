#!/usr/bin/env python3
"""
Independent enumerative and adversarial stress tests for sprint/ranked.md.
Tests:
  1. Multi-head top-k ranked layer -> width-(1+b_a)u lexicographic decision list.
  2. Canonical decision tree + Razborov-style encoding/decoding injectivity and
     exact tail probability on all 3^N restrictions (Lines 43-47).
  3. Moment identity & 1/2 (vs 1/4) pair-dependence bound (Line 53).
  4. Whole-cube induction from 2-faces (Lines 57-61) + explicit counterexample
     when enrichment is dropped (showing enrichment is essential) + blocker
     counterexample to deletion (Line 115).
  5. Deterministic reveal rule + charging bound on all 2^M assignments (Lines 78-85).
  6. 5-position small cube pairwise independence (Lines 95-97) + matching
     deterministic upper bound (prod_{a<D} b_a = 2*ceil(sqrt(N)), b_D = 1).
"""

import itertools
import math
import random
from collections import Counter, defaultdict


# ---------------------------------------------------------------------------
# Helpers: Ranked hard-attention network simulator with enriched records
# ---------------------------------------------------------------------------

class RankedNetwork:
    """
    D-layer top-k ranked hard attention network on N positions.
    layers_k: list of lists, e.g. [[2, 1], [1]] means layer 1 has two heads
              (top-2 and top-1, b_1=3) and layer 2 has one head (top-1, b_2=1).
    Priorities are arbitrary deterministic functions of (layer, head, r, j, rec_r, rec_j)
    broken strictly by candidate index j (or optional dummy threshold).
    """

    def __init__(self, N, layers_k, seed=0, allow_dummy=False):
        self.N = N
        self.layers_k = layers_k
        self.D = len(layers_k)
        self.allow_dummy = allow_dummy
        self.rng = random.Random(seed)
        self._score_cache = {}
        self._dummy_cache = {}

    def score(self, layer, head, r, j, rec_r, rec_j):
        key = (layer, head, r, j, rec_r, rec_j)
        val = self._score_cache.get(key)
        if val is None:
            # Arbitrary integer priority; append -j for strict total order
            val = (self.rng.randint(0, 10000), -j)
            self._score_cache[key] = val
        return val

    def dummy_score(self, layer, head, r, rec_r, slot_idx):
        key = (layer, head, r, rec_r, slot_idx)
        val = self._dummy_cache.get(key)
        if val is None:
            # Dummy slots have distinct negative-index tie breakers beyond N
            val = (self.rng.randint(0, 10000), -(self.N + 1 + slot_idx))
            self._dummy_cache[key] = val
        return val

    def eval_all(self, symbols):
        """Return records[layer][r] for layer = 0..D."""
        records = [[(r, symbols[r]) for r in range(self.N)]]
        for layer_idx, head_ks in enumerate(self.layers_k, start=1):
            prev = records[-1]
            curr = []
            for r in range(self.N):
                head_lists = []
                for h_idx, k in enumerate(head_ks):
                    cands = []
                    for j in range(self.N):
                        sc = self.score(layer_idx, h_idx, r, j, prev[r], prev[j])
                        cands.append((sc, j, prev[j]))
                    if self.allow_dummy:
                        for d_slot in range(k):
                            sc = self.dummy_score(layer_idx, h_idx, r, prev[r], d_slot)
                            cands.append((sc, ("DUMMY", d_slot), "DUMMY_REC"))
                    cands.sort(key=lambda t: t[0], reverse=True)
                    top = tuple((j, rec_j) for (_, j, rec_j) in cands[:k])
                    head_lists.append(top)
                curr.append((prev[r], tuple(head_lists)))
            records.append(curr)
        return records


# ---------------------------------------------------------------------------
# Helpers: Decision trees and Decision lists
# ---------------------------------------------------------------------------

class DTNode:
    """Decision tree node: either leaf(value) or branch(var, low, high)."""
    def __init__(self, is_leaf, value=None, var=None, low=None, high=None):
        self.is_leaf = is_leaf
        self.value = value
        self.var = var
        self.low = low
        self.high = high

    def eval(self, bits):
        node = self
        while not node.is_leaf:
            node = node.high if bits[node.var] else node.low
        return node.value

    def path_vars(self, bits):
        node = self
        vs = []
        while not node.is_leaf:
            vs.append(node.var)
            node = node.high if bits[node.var] else node.low
        return vs

    def depth(self):
        if self.is_leaf:
            return 0
        return 1 + max(self.low.depth(), self.high.depth())

    def leaves(self, prefix=()):
        """Yield (assignment_dict_tuple, value) for each root-to-leaf path."""
        if self.is_leaf:
            yield (prefix, self.value)
        else:
            yield from self.low.leaves(prefix + ((self.var, 0),))
            yield from self.high.leaves(prefix + ((self.var, 1),))


def merge_conjunctions(conjs):
    """Merge tuple of ((var, val), ...) conjunctions; return None if contradictory."""
    d = {}
    for c in conjs:
        for var, val in c:
            if var in d:
                if d[var] != val:
                    return None
            else:
                d[var] = val
    return tuple(sorted(d.items()))


def eval_dl(dl, default_val, bits):
    for term, label in dl:
        if all(bits[v] == val for v, val in term):
            return label
    return default_val


def canonical_dt(dl, default_val, rho):
    """
    Canonical decision tree from sprint/ranked.md Line 47:
    At a partial assignment (rho dict: var -> 0/1; absent = star):
    Take the first term not falsified. If already true, stop with its label.
    Otherwise query ALL its remaining variables in fixed (sorted) order.
    """
    def build(assign):
        for term, label in dl:
            falsified = False
            rem = []
            for v, val in term:
                if v in assign:
                    if assign[v] != val:
                        falsified = True
                        break
                else:
                    rem.append(v)
            if falsified:
                continue
            if not rem:
                return DTNode(True, value=label)
            # Query all remaining variables in fixed order (full block)
            def build_block(idx, cur_assign):
                if idx == len(rem):
                    return build(cur_assign)
                v = rem[idx]
                a0 = dict(cur_assign); a0[v] = 0
                a1 = dict(cur_assign); a1[v] = 1
                return DTNode(False, var=v,
                              low=build_block(idx + 1, a0),
                              high=build_block(idx + 1, a1))
            return build_block(0, assign)
        return DTNode(True, value=default_val)

    return build(dict(rho))


# ---------------------------------------------------------------------------
# TEST 1: Multi-head top-k ranked layer -> width-(1+b_a)u decision list
# ---------------------------------------------------------------------------

def test_1_decision_list_compilation():
    print("=== Test 1: Multi-head top-k ranked layer -> decision list (Line 49) ===")
    for allow_dummy in [False, True]:
        N = 4
        layers_k = [[2, 1], [1]]  # Layer 1: b_1 = 3 (top-2 + top-1); Layer 2: b_2 = 1
        net = RankedNetwork(N, layers_k, seed=42 + int(allow_dummy), allow_dummy=allow_dummy)
        # Base and alt symbols for each of N positions
        base = [f"B{i}" for i in range(N)]
        alt = [f"A{i}" for i in range(N)]

        def input_at(bits):
            return [alt[i] if bits[i] else base[i] for i in range(N)]

        # Layer 0 decision trees (depth 1 each)
        trees = []
        for r in range(N):
            trees.append(DTNode(False, var=r,
                                low=DTNode(True, value=(r, base[r])),
                                high=DTNode(True, value=(r, alt[r]))))

        # Compile Layer 1 decision lists for all rows, check width <= (1+3)*1 = 4
        layer1_dts = []
        for r in range(N):
            u = max(t.depth() for t in trees)
            b_a = sum(layers_k[0])
            dl = []
            # Enumerate receiver leaf + head 0 top-2 distinct + head 1 top-1
            rec_leaves = list(trees[r].leaves())
            cand_options = []
            for j in range(N):
                for leaf_conj, leaf_val in trees[j].leaves():
                    cand_options.append((j, leaf_conj, leaf_val))
            if allow_dummy:
                # Dummy options per head (depth-0 conjunctions)
                dummy_h0 = [(("DUMMY", s), (), "DUMMY_REC") for s in range(2)]
                dummy_h1 = [(("DUMMY", s), (), "DUMMY_REC") for s in range(1)]
            else:
                dummy_h0 = []
                dummy_h1 = []

            opts_h0 = cand_options + dummy_h0
            opts_h1 = cand_options + dummy_h1

            for r_conj, r_val in rec_leaves:
                # Head 0: ordered distinct pair (c1, c2) with sc1 > sc2
                h0_tuples = []
                for c1 in opts_h0:
                    j1, cj1, vj1 = c1
                    sc1 = (net.dummy_score(1, 0, r, r_val, j1[1])
                           if isinstance(j1, tuple) else net.score(1, 0, r, j1, r_val, vj1))
                    for c2 in opts_h0:
                        j2, cj2, vj2 = c2
                        if j1 == j2:
                            continue
                        sc2 = (net.dummy_score(1, 0, r, r_val, j2[1])
                               if isinstance(j2, tuple) else net.score(1, 0, r, j2, r_val, vj2))
                        if sc1 > sc2:
                            h0_tuples.append(((sc1, sc2), (cj1, cj2), ((j1, vj1), (j2, vj2))))
                # Head 1: single top-1
                h1_tuples = []
                for c3 in opts_h1:
                    j3, cj3, vj3 = c3
                    sc3 = (net.dummy_score(1, 1, r, r_val, j3[1])
                           if isinstance(j3, tuple) else net.score(1, 1, r, j3, r_val, vj3))
                    h1_tuples.append(((sc3,), (cj3,), ((j3, vj3),)))

                for sc_h0, cjs_h0, vals_h0 in h0_tuples:
                    for sc_h1, cjs_h1, vals_h1 in h1_tuples:
                        merged = merge_conjunctions((r_conj,) + cjs_h0 + cjs_h1)
                        if merged is None:
                            continue
                        assert len(merged) <= (1 + b_a) * u
                        label = (r_val, (vals_h0, vals_h1))
                        dl.append((sc_h0 + sc_h1, merged, label))

            dl.sort(key=lambda item: item[0], reverse=True)
            dl_clean = [(term, label) for (_, term, label) in dl]

            # Exhaustively check all 2^N inputs!
            for bits in itertools.product([0, 1], repeat=N):
                expected = net.eval_all(input_at(bits))[1][r]
                got = eval_dl(dl_clean, None, bits)
                assert got == expected, f"Mismatch at r={r}, bits={bits}"

            # Also check canonical DT under an empty restriction matches exactly
            dt = canonical_dt(dl_clean, None, {})
            for bits in itertools.product([0, 1], repeat=N):
                assert dt.eval(bits) == net.eval_all(input_at(bits))[1][r]
            layer1_dts.append(dt)

        # Also check Layer 2 compilation from Layer 1 DTs (depth > 1)!
        u2 = max(t.depth() for t in layer1_dts)
        for r in range(N):
            dl2 = []
            for r_conj, r_val in layer1_dts[r].leaves():
                for j in range(N):
                    for j_conj, j_val in layer1_dts[j].leaves():
                        merged = merge_conjunctions((r_conj, j_conj))
                        if merged is None:
                            continue
                        assert len(merged) <= 2 * u2
                        sc = net.score(2, 0, r, j, r_val, j_val)
                        label = (r_val, (((j, j_val),),))
                        dl2.append((sc, merged, label))
                if allow_dummy:
                    sc = net.dummy_score(2, 0, r, r_val, 0)
                    label = (r_val, (((("DUMMY", 0), "DUMMY_REC"),),))
                    dl2.append((sc, r_conj, label))
            dl2.sort(key=lambda item: item[0], reverse=True)
            dl2_clean = [(term, label) for (_, term, label) in dl2]
            for bits in itertools.product([0, 1], repeat=N):
                expected = net.eval_all(input_at(bits))[2][r]
                got = eval_dl(dl2_clean, None, bits)
                assert got == expected, f"Layer 2 mismatch at r={r}, bits={bits}"
    print("  PASS: Exact match on all 2^N inputs across Layer 1 (top-2 + top-1) & Layer 2, with and without dummies.")


# ---------------------------------------------------------------------------
# TEST 2: Switching Lemma Encoder/Decoder Injectivity & Exact Tail (Lines 43-47)
# ---------------------------------------------------------------------------

def find_canonical_long_block_path(dl, rho, s):
    """
    Find the lexicographically first root-to-leaf path in canonical_dt(dl, rho)
    reaching depth >= s, truncated at the end of the first full query block
    reaching total queries a >= s.
    Returns None if canonical_dt depth < s.
    Otherwise returns list of blocks: [(term_idx, [(var, pos_in_term, path_bit, sat_bit), ...]), ...]
    """
    def dfs(assign, blocks, total_q):
        if total_q >= s:
            return blocks
        for t_idx, (term, _label) in enumerate(dl):
            falsified = False
            rem = []
            for pos, (v, sat_bit) in enumerate(term):
                if v in assign:
                    if assign[v] != sat_bit:
                        falsified = True
                        break
                else:
                    rem.append((v, pos, sat_bit))
            if falsified:
                continue
            if not rem:
                return None  # Leaf reached with total_q < s
            # Query all variables in rem in fixed order; try path assignments in lex order
            m = len(rem)
            for path_bits in itertools.product([0, 1], repeat=m):
                a_next = dict(assign)
                blk = []
                for (v, pos, sat_bit), pb in zip(rem, path_bits):
                    a_next[v] = pb
                    blk.append((v, pos, pb, sat_bit))
                # If this block satisfies the term, the tree stops right after this block
                if all(pb == sat_bit for (_, _, pb, sat_bit) in blk):
                    if total_q + m >= s:
                        return blocks + [(t_idx, blk)]
                    else:
                        continue
                res = dfs(a_next, blocks + [(t_idx, blk)], total_q + m)
                if res is not None:
                    return res
            return None
        return None  # Default leaf reached with total_q < s

    return dfs(dict(rho), [], 0)


def encode_bad_restriction(dl, rho, s):
    blocks = find_canonical_long_block_path(dl, rho, s)
    if blocks is None:
        return None
    rho_prime = dict(rho)
    aux = []  # sequence of (pos_in_term, is_end_of_block, path_bit)
    for _t_idx, blk in blocks:
        for idx, (v, pos, pb, sat_bit) in enumerate(blk):
            assert v not in rho_prime
            rho_prime[v] = sat_bit
            aux.append((pos, 1 if idx == len(blk) - 1 else 0, pb))
    return (tuple(sorted(rho_prime.items())), tuple(aux))


def decode_bad_restriction(dl, rho_prime_tuple, aux):
    cur = dict(rho_prime_tuple)
    decoded_vars = []
    i = 0
    a = len(aux)
    while i < a:
        # Find first term not falsified (in fact satisfied!) by cur
        found_term = None
        for term, _label in dl:
            if all(v in cur and cur[v] == sat_bit for v, sat_bit in term):
                found_term = term
                break
            # Also check no earlier term is merely non-falsified
            if all((v not in cur) or (cur[v] == sat_bit) for v, sat_bit in term):
                raise AssertionError("Earlier term non-falsified but not satisfied!")
        assert found_term is not None, "No satisfied term found during decode!"
        # Read one block from aux
        block_restores = []
        while True:
            pos, is_end, pb = aux[i]
            v, _sat_bit = found_term[pos]
            decoded_vars.append(v)
            block_restores.append((v, pb))
            i += 1
            if is_end:
                break
        # Restore actual path bits so this term becomes falsified (for next block)
        for v, pb in block_restores:
            cur[v] = pb
    # Finally restore all decoded vars to stars
    orig = dict(rho_prime_tuple)
    for v in decoded_vars:
        del orig[v]
    return tuple(sorted(orig.items()))


def test_2_switching_lemma_encoding():
    print("=== Test 2: Switching lemma encoder/decoder injectivity & exact tail (Lines 43-47) ===")
    rng = random.Random(123)
    N = 6
    for w in [1, 2, 3]:
        # Build a challenging multi-valued width-w decision list (30 terms + default)
        dl = []
        for idx in range(30):
            k = rng.randint(1, w)
            vs = sorted(rng.sample(range(N), k))
            term = tuple((v, rng.randint(0, 1)) for v in vs)
            dl.append((term, f"VAL_{idx}"))
        p = 1.0 / (128 * w)
        for s in [1, 2, 3]:
            seen_encodings = set()
            exact_prob_ge_s = 0.0
            aux_counts_by_a = Counter()
            # Exhaustively enumerate ALL 3^N restrictions
            for restr in itertools.product([None, 0, 1], repeat=N):
                rho = {v: val for v, val in enumerate(restr) if val is not None}
                n_stars = N - len(rho)
                prob = (p ** n_stars) * (((1 - p) / 2.0) ** len(rho))
                dt = canonical_dt(dl, "DEFAULT", rho)
                d = dt.depth()
                enc = encode_bad_restriction(dl, rho, s)
                if d >= s:
                    assert enc is not None, f"Depth {d} >= {s} but encode returned None"
                    exact_prob_ge_s += prob
                    assert enc not in seen_encodings, "COLLISION in encoding!"
                    seen_encodings.add(enc)
                    rho_prime_t, aux = enc
                    a = len(aux)
                    assert a >= s
                    aux_counts_by_a[a] += 1
                    dec = decode_bad_restriction(dl, rho_prime_t, aux)
                    assert dec == tuple(sorted(rho.items())), f"Decode failed: {dec} != {rho}"
                else:
                    assert enc is None, f"Depth {d} < {s} but encode returned {enc}"
            bound = 2.0 * (8.0 ** (-s))
            sharper_bound = sum((8.0 / 127.0) ** a for a in range(s, N + 1))
            assert exact_prob_ge_s <= sharper_bound + 1e-15 <= bound + 1e-15
            # Check aux cardinality per a <= (4w)^a (even <= 0.5*(4w)^a)
            for a, _cnt in aux_counts_by_a.items():
                distinct_aux = {enc[1] for enc in seen_encodings if len(enc[1]) == a}
                assert len(distinct_aux) <= (4 * w) ** a
        print(f"  PASS w={w}: Exhaustive 3^{N}=729 restrictions, 100% injective decode, exact tail <= 2*8^-s.")


# ---------------------------------------------------------------------------
# TEST 3: Exact moment identity & pair-dependence inequality (Line 53)
# ---------------------------------------------------------------------------

def test_3_moment_identity():
    print("=== Test 3: Moment identity & pair-dependence bound (Line 53) ===")
    N = 5
    rng = random.Random(77)
    # Random multi-valued function on {0,1}^N represented via a random width-3 DL
    dl = []
    for idx in range(18):
        vs = sorted(rng.sample(range(N), rng.randint(1, 3)))
        dl.append((tuple((v, rng.randint(0, 1)) for v in vs), idx))

    p = 0.25
    # Exact probability over uniform ordered pair (i,j) and uniform x_{-i,-j} that f depends on both
    dep_both_count = 0
    dep_single_count = 0
    for bits in itertools.product([0, 1], repeat=N):
        for i in range(N):
            b0 = list(bits); b0[i] = 0
            b1 = list(bits); b1[i] = 1
            if eval_dl(dl, -1, b0) != eval_dl(dl, -1, b1):
                dep_single_count += 1
            for j in range(N):
                if i == j:
                    continue
                vals = {}
                for bi in [0, 1]:
                    for bj in [0, 1]:
                        bb = list(bits); bb[i] = bi; bb[j] = bj
                        vals[(bi, bj)] = eval_dl(dl, -1, bb)
                dep_i = (vals[(0, 0)] != vals[(1, 0)]) or (vals[(0, 1)] != vals[(1, 1)])
                dep_j = (vals[(0, 0)] != vals[(0, 1)]) or (vals[(1, 0)] != vals[(1, 1)])
                if dep_i and dep_j:
                    dep_both_count += 1

    prob_single = dep_single_count / (N * (2 ** N))
    prob_both = dep_both_count / (N * (N - 1) * (2 ** N))

    # Exact expectation over live mask L ~ Ber(p)^N and uniform x in {0,1}^N
    exp_len = 0.0
    exp_len_pairs = 0.0
    exp_depth2 = 0.0
    exp_live_dep_both = 0.0
    for mask in itertools.product([0, 1], repeat=N):
        k_live = sum(mask)
        pm = (p ** k_live) * ((1 - p) ** (N - k_live))
        for bits in itertools.product([0, 1], repeat=N):
            px = pm / (2 ** N)
            rho = {v: bits[v] for v in range(N) if mask[v] == 0}
            dt = canonical_dt(dl, -1, rho)
            d = dt.depth()
            L_len = len(dt.path_vars(bits))
            exp_len += px * L_len
            exp_len_pairs += px * L_len * (L_len - 1)
            exp_depth2 += px * (d ** 2)
            # Count ordered live pairs depending on both on face at bits
            for i in range(N):
                if not mask[i]:
                    continue
                for j in range(N):
                    if i == j or not mask[j]:
                        continue
                    vals = {}
                    for bi in [0, 1]:
                        for bj in [0, 1]:
                            bb = list(bits); bb[i] = bi; bb[j] = bj
                            vals[(bi, bj)] = eval_dl(dl, -1, bb)
                    dep_i = (vals[(0, 0)] != vals[(1, 0)]) or (vals[(0, 1)] != vals[(1, 1)])
                    dep_j = (vals[(0, 0)] != vals[(0, 1)]) or (vals[(1, 0)] != vals[(1, 1)])
                    if dep_i and dep_j:
                        exp_live_dep_both += px

    assert abs(exp_live_dep_both - (p ** 2) * N * (N - 1) * prob_both) < 1e-12
    assert p * N * prob_single <= exp_len + 1e-12
    # Note: sharper factor is 2*E[len(len-1)] (since >= 1/2 of the 4 vertices read both!),
    # which is even tighter than Line 53's 4*E[depth^2].
    assert exp_live_dep_both <= 2.0 * exp_len_pairs + 1e-12
    assert exp_live_dep_both <= 4.0 * exp_depth2 + 1e-12
    print(f"  PASS: Exact identity holds; E[live_both]={exp_live_dep_both:.4f} <= 2*E[len(len-1)]={2*exp_len_pairs:.4f} <= 4*E[depth^2]={4*exp_depth2:.4f}.")


# ---------------------------------------------------------------------------
# TEST 4: Whole-cube induction from 2-faces + counterexample without enrichment
# ---------------------------------------------------------------------------

def test_4_whole_cube_induction():
    print("=== Test 4: Whole-cube induction from 2-faces (Lines 57-61) ===")
    # Part A: Stress test both unbiased random networks (M=3, D=2/3) and
    # near-threshold multi-head networks (M=4, D=3, [[2,1],[2],[1]]).
    configs = [
        ("unbiased M=3 D=2 top-1", 16, 3, [[1], [1]], 300, 0),
        ("near-threshold M=3 D=3 top-1", 20, 3, [[1], [1], [1]], 400, 1000),
        ("adversarial M=4 D=3 multi-head [[2,1],[2],[1]]", 16, 4, [[2, 1], [2], [1]], 600, 1800),
    ]
    for label, N, M, layers_k, n_trials, base_bias in configs:
        tested_good = 0
        nontrivial_good = 0
        for trial in range(n_trials):
            net = RankedNetwork(N, layers_k, seed=1000 + trial + N * 100, allow_dummy=(trial % 3 == 1))
            if base_bias > 0:
                # Give unmarked rows a modest score bias so 2-face <=1-dep holds often
                # while marked rows still frequently win and propagate dependencies!
                orig_score = net.score
                def biased_score(layer, head, r, j, rec_r, rec_j, _orig=orig_score, _M=M, _bias=base_bias):
                    sc, tie = _orig(layer, head, r, j, rec_r, rec_j)
                    if j >= _M:
                        sc += _bias
                    return (sc, tie)
                net.score = biased_score

            base = [f"B{i}" for i in range(N)]
            alt = [f"A{i}" for i in range(N)]

            def eval_u(u_bits):
                syms = list(base)
                for idx in range(M):
                    if u_bits[idx]:
                        syms[idx] = alt[idx]
                return net.eval_all(syms)

            wt_le2 = [u for u in itertools.product([0, 1], repeat=M) if sum(u) <= 2]
            cache = {u: eval_u(u) for u in wt_le2}

            D = len(layers_k)
            ok = True
            dep = {}
            zero = (0,) * M
            for l in range(D):  # 0 .. D-1
                for r in range(N):
                    for a in range(M):
                        for b in range(a + 1, M):
                            ua = tuple(1 if t == a else 0 for t in range(M))
                            ub = tuple(1 if t == b else 0 for t in range(M))
                            uab = tuple(1 if t in (a, b) else 0 for t in range(M))
                            v00 = cache[zero][l][r]
                            v10 = cache[ua][l][r]
                            v01 = cache[ub][l][r]
                            v11 = cache[uab][l][r]
                            da = (v00 != v10) or (v01 != v11)
                            db = (v00 != v01) or (v10 != v11)
                            if da and db:
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        break
                    deps = [a for a in range(M)
                            if cache[tuple(1 if t == a else 0 for t in range(M))][l][r] != cache[zero][l][r]]
                    assert len(deps) <= 1
                    dep[(l, r)] = deps[0] if deps else None
                if not ok:
                    break

            if not ok:
                continue
            tested_good += 1
            if any(dep[(l, r)] is not None for l in range(1, D) for r in range(M, N)):
                nontrivial_good += 1
            # Verify on ALL 2^M vertices!
            for u in itertools.product([0, 1], repeat=M):
                recs = eval_u(u)
                for l in range(D):
                    for r in range(N):
                        d = dep[(l, r)]
                        ref_u = tuple(1 if (d is not None and t == d and u[d] == 1) else 0 for t in range(M))
                        assert recs[l][r] == cache[ref_u][l][r], (
                            f"Induction failed ({label}) trial={trial}, l={l}, r={r}, u={u}"
                        )
        assert tested_good > 0, f"No good trials found for {label}!"
        print(f"  PASS Part A ({label}): {tested_good} valid instances "
              f"({nontrivial_good} with propagated non-marked deps), all 2^{M} vertices exact.")

    # Part B: Explicit counterexample showing WITHOUT enrichment (checking only collapsed state),
    # 2-face single-dependence DOES NOT imply whole-cube single-dependence!
    # Setup: N=4, M=3 switches on positions 0, 1, 2; target row 3.
    # Layer 1 (top-1):
    #   Row 0: attends to itself; state_1(0) = bit_0 (depends on {0}).
    #   Row 1: attends to pos 0 (prio 2 if bit_0=1 else 0), pos 1 (prio 1 if bit_1=1 else -1),
    #          pos 2 (prio -2). State_1(1) = "SAME" ALWAYS (discards winner!).
    #   WAIT: if state_1(1) discards winner, row 1 is constant -> can't break Layer 2.
    #   Instead: Row 1 sets state_1(1) = 1 iff winner is pos 0 AND bit_0=1, else 0.
    #   Better: Let Layer 1 output state_1(r) collapse two DIFFERENT winners to the SAME state!
    #   Row 1 has 1 head (top-1):
    #     - pos 0 has prio 10 if bit_0=1 else 0 (state_0 = A0 or B0)
    #     - pos 1 has prio 5 if bit_1=1 else 1 (state_0 = A1 or B1)
    #     - pos 2 has prio 3 always (state_0 = A2 or B2)
    #     Wait: we want state_1(r) on ALL 2-faces of {0,1,2} to depend on <= 1 bit,
    #     yet on 111 to differ from every proper vertex!
    #   CONSTRUCT IT DIRECTLY (2-layer top-1, unenriched state):
    #     Layer 1 (top-1) at row 3:
    #       pos 0: prio = 10 if bit_0=1 else 0
    #       pos 1: prio = 8 if bit_1=1 else 0
    #       pos 2: prio = 6 if bit_2=1 else 0
    #       pos 3: prio = 1 always
    #       Local map for state_1(3): outputs 0 ALWAYS (ignores winner!), EXCEPT wait:
    #       To fire ONLY on 111, we need Layer 2 to see something that changed at 111!
    #       Suppose Layer 1 has THREE rows (r=0,1,2) with unenriched state_1(r):
    #         No, if unenriched state_1(r) depends on <=1 bit on ALL 2-faces, then
    #         if Layer 1 only has 1 layer, at 111 each candidate j's state_0(j) STILL depends on <=1 bit!
    #       So for a counterexample without enrichment, you need D >= 2 prefinal layers!
    #       At Layer 1: row r_a (a=0,1) computes unenriched state_1(r_a) = 1 iff (bit_0=1 AND bit_1=1)??
    #       No, that already depends on {0,1} on the 2-face!
    #       Can a Layer-1 unenriched state be constant on ALL weight <= 2 vertices, yet 1 on 111?!
    #       YES, if Layer 1 has top-2 (or 2 heads of top-1)!
    #       Suppose Layer 1 has 2 heads (top-1 each) at row 3:
    #         Head 1 picks winner among {0, 1, 2} with scores:
    #           pos 0: 10 if bit_0 else 0; pos 1: 8 if bit_1 else 0; pos 2: 6 if bit_2 else 0; pos 3: 1.
    #         Head 2 picks winner with scores:
    #           pos 2: 10 if bit_2 else 0; pos 1: 8 if bit_1 else 0; pos 0: 6 if bit_0 else 0; pos 3: 1.
    #         Wait: on 111, Head 1 picks 0, Head 2 picks 2 -> same as on 101!
    #       What about 1 head with top-3? Then on 111 it sees {0,1,2} -> outputs 1 iff all 3 are active!
    #       On ALL weight <= 2 vertices, at most 2 are active, so unenriched state_1(3) = 0 (CONSTANT on all 2-faces!!),
    #       yet on 111, unenriched state_1(3) = 1!!
    #       WHEREAS the ENRICHED record R_1(3) includes the top-3 list, which ALREADY depends on BOTH bits on every 2-face!
    def unenriched_top3_counterexample(bits):
        b0, b1, b2 = bits
        # Scores of positions 0,1,2,3 (pos 3 is dummy with score 1)
        scores = [(10 if b0 else 0, 0), (10 if b1 else 0, 1), (10 if b2 else 0, 2), (5, 3)]
        scores.sort(reverse=True)
        top3 = tuple(j for _, j in scores[:3])
        # Unenriched state: 1 iff {0,1,2} are all in top3 (i.e. all 3 bits are 1!)
        state = 1 if set(top3) == {0, 1, 2} else 0
        return state, top3

    for bits in itertools.product([0, 1], repeat=3):
        st, _ = unenriched_top3_counterexample(bits)
        if sum(bits) <= 2:
            assert st == 0  # Unenriched state is CONSTANT (0) on ALL 2-faces!
        else:
            assert st == 1  # Yet jumps to 1 on 111!
    # Meanwhile enriched record (top3) DOES depend on both bits on face (0,1):
    t00 = unenriched_top3_counterexample((0, 0, 0))[1]
    t10 = unenriched_top3_counterexample((1, 0, 0))[1]
    t01 = unenriched_top3_counterexample((0, 1, 0))[1]
    t11 = unenriched_top3_counterexample((1, 1, 0))[1]
    assert (t00 != t10) and (t00 != t01)  # Enriched record catches it!
    print("  PASS Part B: Confirmed unenriched top-3 state breaks 2-face->111 induction while enriched record prevents it.")

    # Part C: Verify deletion blocker counterexample (Line 115)
    # Positions: 0 (blocker), 1 (candidate), 2 (target).
    # Layer 1 (top-1):
    #   candidate (1) prefers blocker (0) if present (score 10) else itself (score 5).
    #   Sets flag=1 iff it picked itself (blocker absent).
    # Layer 2 (top-1):
    #   target (2) prefers candidate (1) if flag=1 (score 10), else itself (score 5).
    def eval_blocker(blocker_present):
        # Layer 1
        cand_winner = 0 if blocker_present else 1
        cand_flag = 1 if cand_winner == 1 else 0
        # Layer 2
        target_winner = 1 if cand_flag == 1 else 2
        return cand_winner, cand_flag, target_winner

    cw, cf, tw = eval_blocker(True)
    assert tw == 2  # Original: target only selects itself (neither 0 nor 1 selected!)
    cw2, cf2, tw2 = eval_blocker(False)
    assert tw2 == 1  # Deleting unselected blocker 0 flips target's winner to 1!
    print("  PASS Part C: Confirmed deletion blocker counterexample (Line 115).")


# ---------------------------------------------------------------------------
# TEST 5: Deterministic reveal rule & charging bound (Lines 78-85)
# ---------------------------------------------------------------------------

def record_deps_on_subcube(eval_rec, free_vars, fixed):
    """Return set of free_vars that eval_rec depends on over {0,1}^free_vars."""
    deps = set()
    free_list = sorted(free_vars)
    m = len(free_list)
    # Build table
    table = {}
    for bits in itertools.product([0, 1], repeat=m):
        assign = dict(fixed)
        for v, b in zip(free_list, bits):
            assign[v] = b
        table[bits] = eval_rec(assign)
    for idx, v in enumerate(free_list):
        for bits in itertools.product([0, 1], repeat=m):
            if bits[idx] == 0:
                flipped = bits[:idx] + (1,) + bits[idx + 1:]
                if table[bits] != table[flipped]:
                    deps.add(v)
                    break
    return deps


def test_5_reveal_protocol_and_charging():
    print("=== Test 5: Deterministic reveal rule & charging bound (Lines 78-85) ===")
    N = 6
    M = 5  # 5 switches on positions 0..4
    total_runs = 0
    total_reveals = 0
    max_reveals = 0
    for trial in range(40):
        layers_k = [[2, 1], [2]]  # D-1 = 2 ranked prefix layers, multi-head top-k
        net = RankedNetwork(N, layers_k, seed=5000 + trial, allow_dummy=(trial % 2 == 1))
        base = [f"B{i}" for i in range(N)]
        alt = [f"A{i}" for i in range(N)]
        D_prefix = len(layers_k)

        # Precompute all 2^M full evaluations
        full_eval = {}
        for bits in itertools.product([0, 1], repeat=M):
            syms = [alt[i] if (i < M and bits[i]) else base[i] for i in range(N)]
            full_eval[bits] = net.eval_all(syms)

        def get_rec(l, r, assign_dict):
            bits = tuple(assign_dict[i] for i in range(M))
            return full_eval[bits][l][r]

        # Test EVERY actual assignment a in {0,1}^M!
        for actual_bits in itertools.product([0, 1], repeat=M):
            total_runs += 1
            actual = {i: actual_bits[i] for i in range(M)}

            # Count ground-truth chargeable unordered pairs {u, v} at actual_bits
            chargeable_pairs = set()
            for u in range(M):
                for v in range(u + 1, M):
                    found = False
                    for l in range(1, D_prefix + 1):
                        for r in range(N):
                            vals = {}
                            for bu in [0, 1]:
                                for bv in [0, 1]:
                                    d = dict(actual); d[u] = bu; d[v] = bv
                                    vals[(bu, bv)] = get_rec(l, r, d)
                            dep_u = (vals[(0, 0)] != vals[(1, 0)]) or (vals[(0, 1)] != vals[(1, 1)])
                            dep_v = (vals[(0, 0)] != vals[(0, 1)]) or (vals[(1, 0)] != vals[(1, 1)])
                            if dep_u and dep_v:
                                chargeable_pairs.add((u, v))
                                found = True
                                break
                        if found:
                            break

            # Run the deterministic reveal rule (Lines 78-85)
            fixed = {}
            free = set(range(M))
            reveals = []
            charged_in_run = set()

            while True:
                # Find earliest level l and smallest row r depending on >= 2 free bits
                chosen = None
                for l in range(1, D_prefix + 1):
                    for r in range(N):
                        deps = record_deps_on_subcube(lambda a, l=l, r=r: get_rec(l, r, a), free, fixed)
                        if len(deps) >= 2:
                            chosen = (l, r, deps)
                            break
                    if chosen is not None:
                        break
                if chosen is None:
                    break  # All prefix records depend on <= 1 free bit!

                l, r, _deps = chosen
                # Verify all level l-1 records depend on <= 1 free bit
                prev_deps = {}
                for j in range(N):
                    dj = record_deps_on_subcube(lambda a, j=j: get_rec(l - 1, j, a), free, fixed)
                    assert len(dj) <= 1, "Earlier level had >= 2 deps!"
                    prev_deps[j] = next(iter(dj)) if dj else None

                # Select u publicly per Lines 80-81
                if prev_deps[r] is not None:
                    u = prev_deps[r]
                else:
                    # Receiver is constant; find first head with nonconstant list
                    u = None
                    free_list = sorted(free)
                    base_assign = dict(fixed)
                    for fv in free_list:
                        base_assign[fv] = 0
                    rec_r_const = get_rec(l - 1, r, base_assign)

                    for h_idx in range(len(layers_k[l - 1])):
                        # Check if head h_idx output list varies on subcube
                        h_vals = set()
                        for fbits in itertools.product([0, 1], repeat=len(free_list)):
                            ad = dict(fixed)
                            for fv, fb in zip(free_list, fbits):
                                ad[fv] = fb
                            h_vals.add(get_rec(l, r, ad)[1][h_idx])
                        if len(h_vals) <= 1:
                            continue
                        # Find highest attainable priority among nonconstant sources
                        best_sc = None
                        best_u = None
                        for j in range(N):
                            if prev_deps[j] is None:
                                continue
                            uj = prev_deps[j]
                            for b_val in [0, 1]:
                                ad = dict(base_assign); ad[uj] = b_val
                                rec_j = get_rec(l - 1, j, ad)
                                sc = net.score(l, h_idx, r, j, rec_r_const, rec_j)
                                if best_sc is None or sc > best_sc:
                                    best_sc = sc
                                    best_u = uj
                        u = best_u
                        break
                    assert u is not None

                # ASSERTION 1 (Line 78): flipping u ALWAYS changes R_l(r) for EVERY setting of other free bits!
                other_free = sorted(free - {u})
                for obits in itertools.product([0, 1], repeat=len(other_free)):
                    a0 = dict(fixed); a1 = dict(fixed)
                    for ov, ob in zip(other_free, obits):
                        a0[ov] = ob; a1[ov] = ob
                    a0[u] = 0; a1[u] = 1
                    assert get_rec(l, r, a0) != get_rec(l, r, a1), (
                        f"u={u} failed to flip R_{l}({r}) on {a0}!"
                    )

                # ASSERTION 2 (Line 83): there exists v in free\{u} such that on (u,v) face at actual,
                # R_l(r) depends on BOTH u and v!
                found_v = None
                for v in other_free:
                    vals = {}
                    for bu in [0, 1]:
                        for bv in [0, 1]:
                            ad = dict(actual); ad[u] = bu; ad[v] = bv
                            vals[(bu, bv)] = get_rec(l, r, ad)
                    dep_u = (vals[(0, 0)] != vals[(1, 0)]) or (vals[(0, 1)] != vals[(1, 1)])
                    dep_v = (vals[(0, 0)] != vals[(0, 1)]) or (vals[(1, 0)] != vals[(1, 1)])
                    if dep_u and dep_v:
                        found_v = v
                        break
                assert found_v is not None, f"No charging partner v found for u={u} at actual={actual_bits}!"
                pair = (min(u, found_v), max(u, found_v))
                assert pair in chargeable_pairs
                assert pair not in charged_in_run, "Pair charged twice!"
                charged_in_run.add(pair)

                # Reveal u
                fixed[u] = actual[u]
                free.remove(u)
                reveals.append(u)

            assert len(reveals) <= len(chargeable_pairs)
            total_reveals += len(reveals)
            max_reveals = max(max_reveals, len(reveals))

    print(f"  PASS: {total_runs} adversarial executions (D_prefix=2, M={M}), "
          f"total reveals={total_reveals} (max {max_reveals}), 0 violations of always-flip or charging bound.")


# ---------------------------------------------------------------------------
# TEST 6: 5-cube pairwise independence & matching deterministic upper bound
# ---------------------------------------------------------------------------

def test_6_five_cube_and_upper_bound():
    print("=== Test 6: 5-cube pairwise independence (Line 95) & matching upper bound ===")
    # Part A: Exact pairwise independence over Z_M (small M=7 for exact enumeration)
    M_mod = 7
    # Enumerate all (z, X1, X2) in Z_M^3; Y1 = (-z - X1) mod M, Y2 = (-z - X2) mod M
    tuples_5 = []
    for z in range(M_mod):
        for x1 in range(M_mod):
            for x2 in range(M_mod):
                y1 = (-z - x1) % M_mod
                y2 = (-z - x2) % M_mod
                tuples_5.append((z, x1, y1, x2, y2))
    total = len(tuples_5)
    for i in range(5):
        for j in range(i + 1, 5):
            cnt = Counter((t[i], t[j]) for t in tuples_5)
            assert len(cnt) == M_mod * M_mod
            for val_c in cnt.values():
                assert val_c * (M_mod * M_mod) == total
    print(f"  PASS Part A: Exact pairwise uniformity verified for all C(5,2)=10 pairs mod {M_mod}.")

    # Part B: Deterministic D-layer ranked hard-attention upper bound for Match3
    # Achieves prod_{a=1}^{D-1} b_a = 2 * ceil(sqrt(N)) and b_D = 1 (exact match to 1/(2D-2)!)
    def solve_match3_2layer(xs, mod):
        N = len(xs)
        B = math.isqrt(N)
        assert B * B == N
        # Layer 1: b_1 = 2*B (two heads of top-B, or one head of top-2B).
        # Row r = p*B + q collects block p = [p*B .. (p+1)*B-1] and block q = [q*B .. (q+1)*B-1].
        # Priority is purely positional (public positions allowed!).
        layer1_sets = []
        for r in range(N):
            p, q = divmod(r, B)
            blk_p = [(j, xs[j]) for j in range(p * B, (p + 1) * B)]
            blk_q = [(k, xs[k]) for k in range(q * B, (q + 1) * B)]
            # Store all pairwise sums -(x_j + x_k) with distinct indices j != k (or any j,k)
            pair_map = set()
            for j, xj in blk_p:
                for k, xk in blk_q:
                    if j != k:
                        pair_map.add((-(xj + xk) % mod, j, k))
            layer1_sets.append(pair_map)
        # Layer 2: b_2 = 1 (single top-1 head!).
        # Row i scores row r as 1 iff exists (target, j, k) in layer1_sets[r] with target==xs[i] and i not in {j,k}.
        out = []
        for i in range(N):
            best = (0, -1)
            for r in range(N):
                hit = any(t == xs[i] and i != j and i != k for (t, j, k) in layer1_sets[r])
                sc = (1 if hit else 0, -r)
                if sc > best:
                    best = sc
            out.append(best[0])
        return out

    rng = random.Random(2026)
    for N in [16, 25, 36]:
        mod = N ** 4
        for trial in range(5):
            xs = [rng.randrange(mod) for _ in range(N)]
            if trial % 2 == 1:
                i, j, k = rng.sample(range(N), 3)
                xs[k] = (-xs[i] - xs[j]) % mod
            got = solve_match3_2layer(xs, mod)
            # Ground truth per-row Match3 (distinct indices)
            truth = []
            for i in range(N):
                ok = False
                for j in range(N):
                    if j == i:
                        continue
                    for k in range(j + 1, N):
                        if k == i:
                            continue
                        if (xs[i] + xs[j] + xs[k]) % mod == 0:
                            ok = True
                            break
                    if ok:
                        break
                truth.append(1 if ok else 0)
            assert got == truth
    print("  PASS Part B: Deterministic 2-layer ranked upper bound (b_1=2*sqrt(N), b_2=1) verified on N=16,25,36.")


if __name__ == "__main__":
    test_1_decision_list_compilation()
    test_2_switching_lemma_encoding()
    test_3_moment_identity()
    test_4_whole_cube_induction()
    test_5_reveal_protocol_and_charging()
    test_6_five_cube_and_upper_bound()
    print("\nALL 6 STRESS TESTS PASSED!")
