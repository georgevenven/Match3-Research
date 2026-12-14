"""Fixed-point simulator and verifier for the 5-layer position-free block 3-SUM network.

Implements the exact grid-softmax construction from:
  - work/ExactGather.lean  (TickCount + exact integer gather on the 1/S grid)
  - work/BlockShape.lean   (G = floor(sqrt(D)), w = (D - 1) // G + 1, top endpoints)
  - work/BlockChain.lean   (3-face diagonal block schedule and 3-block gather)
  - work/RadixCounts.lean, work/IntegerHistogram.lean, work/DistinctSlots.lean

Position-free discipline:
  - Network layers receive only token values x_0, ..., x_{N-1} in {0, ..., M-1}.
  - No positional labels, no tie-breaking by index, and no sorting are used to
    compute network outputs.
  - All attention heads use ExactGather on the 1/S grid with S = 2^(192*L),
    L = max(2, ceil(log2(max(M, N + 1)))), match logits -192*L*(a - b)^2
    (exact equality indicator on the 1/S grid), dyadic tick recovery of group
    size c via the first nonzero channel floor((S // c) * 2^h / S) * c, and
    integer payload division by the recovered common weight S // c.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import itertools
import math
from pathlib import Path
import random
import time


@dataclass
class GatherStats:
    heads: int = 0
    queries: int = 0
    min_c: int = 10**18
    min_w: int = 10**18
    tick_mismatches: int = 0
    div_remainders: int = 0
    avg_remainders: int = 0
    max_L: int = 0

    def record_query(self, c_actual: int, c_hat: int, w_hat: int) -> None:
        self.queries += 1
        if c_actual < self.min_c:
            self.min_c = c_actual
        if w_hat < self.min_w:
            self.min_w = w_hat
        if c_hat != c_actual:
            self.tick_mismatches += 1


@dataclass
class NetworkTrace:
    L: int
    S: int
    A: int
    H: int
    D: int
    G: int
    w: int
    mult: list[int]
    rank: list[int]
    endpoints: list[int]
    out_reuse: list[bool]
    out_strict: list[bool]


def compute_L(N: int, M: int) -> int:
    """L = max(2, ceil(log2(max(M, N + 1))))."""
    m = max(M, N + 1)
    bits = (m - 1).bit_length() if m > 1 else 0
    return max(2, bits)


def _recover_count_from_ticks(
    c_actual: int, w_num: int, L: int, S: int
) -> tuple[int, int]:
    """Dyadic tick trick: recover group size c from first nonzero channel.

    In ExactGather / TickCount, for h in 0..L+1:
      tick_num(h) = sum_{j in selected} floor(w_num * 2^h / S)
                  = c_actual * ((w_num << h) // S).
    Returns (c_hat, h_first).
    """
    for h in range(L + 2):
        tick_num = c_actual * ((w_num << h) // S)
        if tick_num > 0:
            return tick_num, h
    raise AssertionError(f"TickCount failed to find nonzero channel for c={c_actual}, L={L}")


def exact_gather_indexed(
    L: int,
    S: int,
    queries: list[int],
    keys: list[int],
    active: list[bool],
    payloads: list[list[int]],
    stats: GatherStats | None = None,
) -> list[list[int]]:
    """ExactGather head via equivalent indexed reduction (no sorting or positional labels).

    For each query token i, selects S_i = {j : (not active[j]) or keys[j] == queries[i]}.
    Active rows contribute integer payloads; inactive rows are zero-payload always-tied
    references. Because logits are -192*L*(a-b)^2 on the 1/S grid (S = 2^(192*L)),
    q_R(exp(logit)) is the exact equality indicator (and 1 for inactive references).
    """
    N = len(queries)
    P = len(payloads)
    assert len(keys) == N and len(active) == N
    for ch in payloads:
        assert len(ch) == N

    if stats is not None:
        stats.heads += 1

    # Indexed reduction over key buckets (algebraically identical to O(N^2) sum).
    ref_count = 0
    key_counts: dict[int, int] = {}
    key_sums: dict[int, list[int]] = {}
    for j in range(N):
        if not active[j]:
            ref_count += 1
        else:
            kj = keys[j]
            key_counts[kj] = key_counts.get(kj, 0) + 1
            acc = key_sums.get(kj)
            if acc is None:
                acc = [0] * P
                key_sums[kj] = acc
            for p in range(P):
                v = payloads[p][j]
                assert v >= 0, "ExactGather payload must be non-negative"
                acc[p] += v

    # Cache per distinct query value within this head (identical query => identical output).
    q_cache: dict[int, list[int]] = {}
    out: list[list[int]] = [[0] * N for _ in range(P)]

    for i in range(N):
        qi = queries[i]
        res = q_cache.get(qi)
        if res is None:
            c_actual = ref_count + key_counts.get(qi, 0)
            assert c_actual > 0, f"ExactGather empty selection for query {qi}"
            w_num = S // c_actual
            assert w_num > 0, f"ExactGather zero weight for c={c_actual}"

            c_hat, _ = _recover_count_from_ticks(c_actual, w_num, L, S)
            assert c_hat > 0, f"ExactGather recovered non-positive count {c_hat}"
            w_hat = S // c_hat
            assert w_hat > 0, f"ExactGather zero recovered weight for c_hat={c_hat}"

            if stats is not None:
                stats.record_query(c_actual, c_hat, w_hat)

            sums = key_sums.get(qi)
            if sums is None:
                res = [0] * P
            else:
                res = [0] * P
                for p in range(P):
                    out_num = w_num * sums[p]
                    rem = out_num % w_hat
                    if rem != 0:
                        if stats is not None:
                            stats.div_remainders += 1
                        raise AssertionError(
                            f"ExactGather non-exact division: rem={rem}, c={c_actual}, c_hat={c_hat}"
                        )
                    res[p] = out_num // w_hat
            q_cache[qi] = res

        for p in range(P):
            out[p][i] = res[p]

    return out


def exact_gather_matrix(
    L: int,
    S: int,
    queries: list[int],
    keys: list[int],
    active: list[bool],
    payloads: list[list[int]],
    stats: GatherStats | None = None,
) -> list[list[int]]:
    """Explicit O(N^2) matrix implementation of ExactGather for equivalence checking."""
    N = len(queries)
    P = len(payloads)
    assert len(keys) == N and len(active) == N
    if stats is not None:
        stats.heads += 1

    out: list[list[int]] = [[0] * N for _ in range(P)]
    for i in range(N):
        qi = queries[i]
        # Grid exp of logit: -192*L*(qi - kj)^2 if active[j] else 0 -> 1 iff logit == 0.
        sel_mask = [0] * N
        c_actual = 0
        for j in range(N):
            logit_is_zero = (not active[j]) or ((-192 * L * (qi - keys[j]) ** 2) == 0)
            if logit_is_zero:
                sel_mask[j] = 1
                c_actual += 1
        assert c_actual > 0, f"ExactGather(matrix) empty selection for query {qi}"
        w_num = S // c_actual
        assert w_num > 0

        # Explicit per-key tick summation across channels h = 0..L+1.
        c_hat = 0
        for h in range(L + 2):
            tick_sum = 0
            for j in range(N):
                if sel_mask[j]:
                    tick_sum += (w_num << h) // S
            if tick_sum > 0:
                c_hat = tick_sum
                break
        assert c_hat > 0
        w_hat = S // c_hat
        assert w_hat > 0

        if stats is not None:
            stats.record_query(c_actual, c_hat, w_hat)

        for p in range(P):
            ch = payloads[p]
            out_num = 0
            for j in range(N):
                if sel_mask[j] and active[j]:
                    v = ch[j]
                    assert v >= 0
                    out_num += w_num * v
            assert out_num % w_hat == 0
            out[p][i] = out_num // w_hat

    return out


def run_five_layer_network(
    xs: list[int] | tuple[int, ...],
    M: int,
    *,
    use_matrix: bool = False,
    stats: GatherStats | None = None,
) -> NetworkTrace:
    """Run the 5-layer position-free fixed-point block 3-SUM network."""
    x = list(xs)
    N = len(x)
    assert N >= 1 and M >= 1
    for v in x:
        assert 0 <= v < M, f"Input {v} out of range [0, {M})"

    L = compute_L(N, M)
    S = 1 << (192 * L)
    if stats is not None and L > stats.max_L:
        stats.max_L = L

    gather_fn = exact_gather_matrix if use_matrix else exact_gather_indexed
    all_active = [True] * N
    ones = [1] * N

    # ------------------------------------------------------------------
    # Layer 1: Group-by-value count -> multiplicity mult[i] = #{j : x_j == x_i}
    # ------------------------------------------------------------------
    mult = gather_fn(L, S, x, x, all_active, [ones], stats)[0]
    for m in mult:
        assert 1 <= m <= N

    # ------------------------------------------------------------------
    # Layer 2: Base-A radix histogram -> rank[i] and distinct count D
    # ------------------------------------------------------------------
    A = math.isqrt(N) + 1
    H = 1
    pow_A = A
    while pow_A < M:
        H += 1
        pow_A *= A

    T = N + 1
    inv_mult = [T // mult[j] for j in range(N)]

    rank = [0] * N
    D_per_tok = [0] * N

    step_pow = 1  # A^k
    for k in range(H):
        next_pow = step_pow * A  # A^(k+1)
        prefs = [x[j] // next_pow for j in range(N)]
        digs = [(x[j] // step_pow) % A for j in range(N)]

        payloads = [[0] * N for _ in range(A)]
        for j in range(N):
            payloads[digs[j]][j] = inv_mult[j]

        raw_sums = gather_fn(L, S, prefs, prefs, all_active, payloads, stats)

        # Ceil-divide by T = N + 1 (IntegerHistogram.decode) to get #distinct per digit.
        for i in range(N):
            di = digs[i]
            r_add = 0
            for b in range(di):
                r_add += (raw_sums[b][i] + N) // T
            rank[i] += r_add
            if k == H - 1:
                d_tot = 0
                for b in range(A):
                    d_tot += (raw_sums[b][i] + N) // T
                D_per_tok[i] = d_tot

        step_pow = next_pow

    D = D_per_tok[0]
    assert D >= 1
    for i in range(N):
        assert D_per_tok[i] == D
        assert 0 <= rank[i] < D

    # ------------------------------------------------------------------
    # Layer 3: Block shape (G, w) and global gather broadcast of max endpoint E[g]
    # ------------------------------------------------------------------
    G = math.isqrt(D)
    w = (D - 1) // G + 1
    assert G >= 1 and w >= 1

    grp = [rank[i] // w for i in range(N)]
    off = [rank[i] % w for i in range(N)]

    tops = [min(D, (g + 1) * w) - 1 for g in range(G)]

    l3_payloads: list[list[int]] = []
    for g in range(G):
        tg = tops[g]
        flags_g = [1 if rank[j] == tg else 0 for j in range(N)]
        vals_g = [x[j] if rank[j] == tg else 0 for j in range(N)]
        l3_payloads.append(flags_g)
        l3_payloads.append(vals_g)

    zeros = [0] * N
    l3_out = gather_fn(L, S, zeros, zeros, all_active, l3_payloads, stats)

    # Every token decodes the same endpoints E[0..G-1] via exact average val_sum / flag_sum.
    E_per_tok: list[list[int]] = [[0] * G for _ in range(N)]
    for i in range(N):
        for g in range(G):
            f_sum = l3_out[2 * g][i]
            v_sum = l3_out[2 * g + 1][i]
            assert f_sum > 0, f"Layer 3 empty endpoint group g={g}"
            if v_sum % f_sum != 0:
                if stats is not None:
                    stats.avg_remainders += 1
                raise AssertionError(f"Layer 3 non-exact average: {v_sum} % {f_sum} != 0")
            E_per_tok[i][g] = v_sum // f_sum

    endpoints = E_per_tok[0]
    for i in range(N):
        assert E_per_tok[i] == endpoints

    # ------------------------------------------------------------------
    # Layer 4: Diagonal block schedule (9 lanes), gather 3 blocks, per-slot 3-SUM check
    # ------------------------------------------------------------------
    # Prepare shared block-gather payloads (keys = grp[j], 3*w channels):
    #   [0..w-1]     marker (one-hot off == slot)
    #   [w..2w-1]    (value + 1) * indicator(off == slot)
    #   [2w..3w-1]   mult * indicator(off == slot)
    blk_payloads: list[list[int]] = [[0] * N for _ in range(3 * w)]
    for j in range(N):
        oj = off[j]
        blk_payloads[oj][j] = 1
        blk_payloads[w + oj][j] = x[j] + 1
        blk_payloads[2 * w + oj][j] = mult[j]

    def decode_block(
        gathered: list[list[int]], tok_i: int
    ) -> tuple[list[int], list[int]]:
        """Decode (val_p1[0..w-1], mult[0..w-1]) for token tok_i via sum / marker."""
        vp1 = [0] * w
        mlt = [0] * w
        for slot in range(w):
            m_sum = gathered[slot][tok_i]
            if m_sum > 0:
                v_sum = gathered[w + slot][tok_i]
                mu_sum = gathered[2 * w + slot][tok_i]
                if v_sum % m_sum != 0 or mu_sum % m_sum != 0:
                    if stats is not None:
                        stats.avg_remainders += 1
                    raise AssertionError("Layer 4 non-exact slot normalization")
                vp1[slot] = v_sum // m_sum
                mlt[slot] = mu_sum // m_sum
                assert mlt[slot] == m_sum
        return vp1, mlt

    # 9 lanes: (face_id in 0..2, s_idx in 0..2) with s = s_idx * M.
    lanes = [(f, s_idx) for f in range(3) for s_idx in range(3)]
    lane_ga: list[list[int]] = []
    lane_flags_reuse: list[list[list[int]]] = []
    lane_flags_strict: list[list[list[int]]] = []

    for f, s_idx in lanes:
        s_target = s_idx * M
        q_a = [0] * N
        q_b = [0] * N
        q_c = [0] * N

        for i in range(N):
            E_i = E_per_tok[i]
            u, v = divmod(rank[i], G)
            if f == 0:
                ba, bb, bc = 0, u, v
            elif f == 1:
                ba, bb, bc = u, 0, v
            else:
                ba, bb, bc = u, v, 0

            ga = gb = gc = 0  # default triple (0, 0, 0)
            for t in range(G):
                ta = ba + t
                tb = bb + t
                tc = bc + t
                if ta < G and tb < G and tc < G:
                    if E_i[ta] + E_i[tb] + E_i[tc] >= s_target:
                        ga, gb, gc = ta, tb, tc
                        break
            q_a[i], q_b[i], q_c[i] = ga, gb, gc

        gath_a = gather_fn(L, S, q_a, grp, all_active, blk_payloads, stats)
        gath_b = gather_fn(L, S, q_b, grp, all_active, blk_payloads, stats)
        gath_c = gather_fn(L, S, q_c, grp, all_active, blk_payloads, stats)

        f_reuse = [[0] * N for _ in range(w)]
        f_strict = [[0] * N for _ in range(w)]

        for i in range(N):
            vp1_a, _ = decode_block(gath_a, i)
            vp1_b, mlt_b = decode_block(gath_b, i)
            vp1_c, mlt_c = decode_block(gath_c, i)

            # Local FFN scan over gathered slot triples (oa, ob, oc).
            pres_b = [(vp1_b[ob] - 1, mlt_b[ob]) for ob in range(w) if vp1_b[ob] > 0]
            pres_c = [(vp1_c[oc] - 1, mlt_c[oc]) for oc in range(w) if vp1_c[oc] > 0]

            for oa in range(w):
                if vp1_a[oa] == 0:
                    continue
                a = vp1_a[oa] - 1
                hit_r = 0
                hit_s = 0
                for b, mb in pres_b:
                    ab_mod = (a + b) % M
                    need_c = (M - ab_mod) if ab_mod else 0
                    for c, mc in pres_c:
                        if c == need_c:
                            hit_r = 1
                            # DistinctSlots.enough(a, b, c, mb, mc)
                            need_mb = 1 + (1 if b == a else 0)
                            need_mc = 1 + (1 if c == a else 0) + (1 if c == b else 0)
                            if mb >= need_mb and mc >= need_mc:
                                hit_s = 1
                                break
                    if hit_s:
                        break
                f_reuse[oa][i] = hit_r
                f_strict[oa][i] = hit_s

        lane_ga.append(q_a)
        lane_flags_reuse.append(f_reuse)
        lane_flags_strict.append(f_strict)

    # ------------------------------------------------------------------
    # Layer 5: Route Boolean flags back by first group label (ga)
    # Two reference halves per lane: rank == 0 vs rank != 0.
    # Each half uses the other as zero-payload always-tied references.
    # For D == 1, all group labels are 0 (half 0 selects all N active tokens;
    # half 1 has all N inactive references with zero payload).
    # ------------------------------------------------------------------
    active_eq0 = [rank[j] == 0 for j in range(N)]
    active_ne0 = [rank[j] != 0 for j in range(N)]

    tot_reuse = [0] * N
    tot_strict = [0] * N

    for l_idx in range(len(lanes)):
        keys_l = lane_ga[l_idx]
        # Pack reuse (w channels) + strict (w channels) into one gather per half-lane.
        l5_payloads = lane_flags_reuse[l_idx] + lane_flags_strict[l_idx]

        h0 = gather_fn(L, S, grp, keys_l, active_eq0, l5_payloads, stats)
        h1 = gather_fn(L, S, grp, keys_l, active_ne0, l5_payloads, stats)

        for i in range(N):
            oi = off[i]
            tot_reuse[i] += h0[oi][i] + h1[oi][i]
            tot_strict[i] += h0[w + oi][i] + h1[w + oi][i]

    out_reuse = [tot_reuse[i] > 0 for i in range(N)]
    out_strict = [tot_strict[i] > 0 for i in range(N)]

    return NetworkTrace(
        L=L,
        S=S,
        A=A,
        H=H,
        D=D,
        G=G,
        w=w,
        mult=mult,
        rank=rank,
        endpoints=endpoints,
        out_reuse=out_reuse,
        out_strict=out_strict,
    )


# ----------------------------------------------------------------------
# Independent Oracles (allowed to use Counter / dicts / brute-force loops)
# ----------------------------------------------------------------------


def oracle_counter(xs: list[int] | tuple[int, ...], M: int) -> tuple[list[bool], list[bool]]:
    """Independent O(D^2) Counter membership oracle for reuse and strict modes."""
    cnt = Counter(xs)
    distinct_vals = list(cnt.keys())
    res_r: dict[int, bool] = {}
    res_s: dict[int, bool] = {}

    for a in distinct_vals:
        hr = False
        hs = False
        for b in distinct_vals:
            c = (-a - b) % M
            if c in cnt:
                hr = True
                if not hs:
                    # Independent multiplicity requirement check via Counter((a, b, c)).
                    req = Counter((a, b, c))
                    if all(cnt[v] >= k for v, k in req.items()):
                        hs = True
                        break
        res_r[a] = hr
        res_s[a] = hs

    return [res_r[v] for v in xs], [res_s[v] for v in xs]


def oracle_bruteforce(xs: list[int] | tuple[int, ...], M: int) -> tuple[list[bool], list[bool]]:
    """Independent O(N^3) index-triple brute-force oracle for small N."""
    N = len(xs)
    out_r = [False] * N
    out_s = [False] * N
    for i in range(N):
        xi = xs[i]
        hr = False
        hs = False
        for j in range(N):
            xij = xi + xs[j]
            for k in range(N):
                if (xij + xs[k]) % M == 0:
                    hr = True
                    if i != j and i != k and j != k:
                        hs = True
                        break
            if hs:
                break
        out_r[i] = hr
        out_s[i] = hs
    return out_r, out_s


def verify_intermediate_invariants(xs: list[int] | tuple[int, ...], tr: NetworkTrace) -> None:
    """Verify Layer 1-3 intermediate outputs against independent ground truth."""
    cnt = Counter(xs)
    uniq = sorted(cnt.keys())
    rank_map = {v: idx for idx, v in enumerate(uniq)}
    assert tr.D == len(uniq)
    assert tr.mult == [cnt[v] for v in xs]
    assert tr.rank == [rank_map[v] for v in xs]
    G = math.isqrt(tr.D)
    w = (tr.D - 1) // G + 1
    assert tr.G == G and tr.w == w
    exp_endpoints = [uniq[min(tr.D, (g + 1) * w) - 1] for g in range(G)]
    assert tr.endpoints == exp_endpoints


# ----------------------------------------------------------------------
# Test Generators & Representative Suite
# ----------------------------------------------------------------------


def make_representative_cases() -> list[tuple[str, int, int, list[int], str]]:
    rng = random.Random(20261213)
    cases: list[tuple[str, int, int, list[int], str]] = []

    def add(name: str, M: int, xs: list[int], note: str) -> None:
        cases.append((name, len(xs), M, xs, note))

    # 1. All-equal (D = 1) edge cases
    add("alleq_N1_M1", 1, [0], "N=1, M=1, D=1, reuse=T strict=F")
    add("alleq_N1_M7_zero", 7, [0], "N=1, D=1, 3*0=0, reuse=T strict=F")
    add("alleq_N2_M6_wrap", 6, [2, 2], "N=2, D=1, 3*2=M, reuse=T strict=F")
    add("alleq_N3_M6_wrap", 6, [2, 2, 2], "N=3, D=1, 3*2=M, reuse=T strict=T")
    add("alleq_N3_M7_miss", 7, [2, 2, 2], "N=3, D=1, 3*2=6!=0, both=F")
    add("alleq_N17_M51", 51, [17] * 17, "N=17, D=1, all-equal 3*17=51")

    # 2. Reuse-only vs strict-distinct separation (all multiplicity patterns)
    add(
        "reuse_only_2a_b",
        11,
        [4, 3],
        "2*4+3=11 with mult(4)=1, mult(3)=1: reuse=T, strict=F",
    )
    add(
        "strict_2a_b_dup",
        11,
        [4, 4, 3],
        "2*4+3=11 with mult(4)=2, mult(3)=1: reuse=T, strict=T",
    )
    add(
        "reuse_vs_strict_mixed",
        30,
        [0, 0, 10, 10, 10, 1, 28, 7, 7, 16, 13],
        "0(m=2:rT/sF), 10(m=3:bothT), 1+1+28(m=1:rT/sF), 7+7+16(m=2,1:bothT), 13(miss)",
    )
    add(
        "reuse_only_double_wrap",
        100,
        [99, 2, 67, 66, 51, 98],
        "99+99+2=200(rT/sF), 67+67+66=200(rT/sF), 51+51+98=200(rT/sF); check strict",
    )

    # 3. Near wraps (0, M-1, M, M+1, 2M-1, 2M, 2M+1, 3M-3)
    M_w = 1000
    add(
        "near_wraps_M1000",
        M_w,
        [0, 1, 2, 333, 334, 499, 500, 501, 666, 667, 997, 998, 999, 999, 2, 500],
        "near wraps around 0, M, 2M, 3M-3 with exact hits and +-1 misses",
    )
    add(
        "near_wrap_misses_M1000",
        M_w,
        [1, 332, 499, 665, 995, 997, 999],
        "near wraps around M+-1, 2M+-1, 3M-3 with zero exact hits",
    )

    # 4. Partial block shapes (D < G*w and r >= G*G)
    # D = 5 (G=2, w=3, last slot empty), D = 7 (G=2, w=4), D = 8 (G=2, w=4, r=4..7 >= G^2)
    add("partial_block_D5", 29, [1, 5, 11, 17, 23, 5, 23], "D=5, G=2, w=3, partial last block")
    add(
        "partial_block_D7",
        41,
        [0, 3, 10, 14, 27, 35, 40, 3, 14],
        "D=7, G=2, w=4, partial last block + dups",
    )
    add(
        "partial_block_D8_rgeG2",
        53,
        [2, 7, 13, 19, 25, 31, 44, 51],
        "D=8, G=2, w=4, processors r=4..7 fall back to default (0,0,0)",
    )

    # 5. Medium N=16, 32 with M = N^3 and N^4
    for N_val in (16, 32):
        for exp_p in (3, 4):
            M_val = N_val**exp_p
            # Uniform random (likely sparse / all-False or rare hit)
            xs_u = [rng.randrange(M_val) for _ in range(N_val)]
            add(f"unif_N{N_val}_M_N{exp_p}", M_val, xs_u, f"uniform N={N_val}, M=N^{exp_p}")

            # Planted distinct (single wrap s=M and double wrap s=2M)
            xs_p = [rng.randrange(M_val) for _ in range(N_val)]
            a1 = rng.randrange(1, M_val // 3)
            b1 = rng.randrange(1, M_val // 3)
            c1 = M_val - a1 - b1
            a2 = rng.randrange(M_val // 2 + 1, M_val - 2)
            b2 = rng.randrange(M_val // 2 + 1, M_val - 2)
            c2 = 2 * M_val - a2 - b2
            xs_p[0], xs_p[1], xs_p[2] = a1, b1, c1
            xs_p[3], xs_p[4], xs_p[5] = a2, b2, c2
            rng.shuffle(xs_p)
            add(
                f"planted_N{N_val}_M_N{exp_p}",
                M_val,
                xs_p,
                f"planted distinct s=M & s=2M, N={N_val}, M=N^{exp_p}",
            )

            # Reuse-only planted (no strict witness on planted pairs)
            xs_ro = [rng.randrange(1, M_val) for _ in range(N_val)]
            # Ensure distinct values with 2*a + b = M and 2*d + e = 2*M (each mult=1)
            a_ro = M_val // 5 + 3
            b_ro = M_val - 2 * a_ro
            d_ro = M_val - 17
            e_ro = 2 * M_val - 2 * d_ro
            xs_ro[0], xs_ro[1], xs_ro[2], xs_ro[3] = a_ro, b_ro, d_ro, e_ro
            add(
                f"reuse_only_N{N_val}_M_N{exp_p}",
                M_val,
                xs_ro,
                f"planted reuse-only (2a+b=M, 2d+e=2M), N={N_val}, M=N^{exp_p}",
            )

    # 6. Large N=64 with M = N^3 (262,144) and M = N^4 (16,777,216)
    for exp_p in (3, 4):
        N_val = 64
        M_val = N_val**exp_p

        # All-equal D=1 at N=64
        val_eq = 0 if exp_p == 3 else 12345
        add(
            f"alleq_N64_M_N{exp_p}",
            M_val,
            [val_eq] * N_val,
            f"all-equal D=1, N=64, M=64^{exp_p}",
        )

        # Uniform random at N=64
        xs_u = [rng.randrange(M_val) for _ in range(N_val)]
        add(f"unif_N64_M_N{exp_p}", M_val, xs_u, f"uniform N=64, M=64^{exp_p}")

        # Planted distinct (s=0, s=M, s=2M) + near-wrap misses (+-1)
        xs_p = [rng.randrange(10, M_val - 10) for _ in range(N_val)]
        xs_p[0], xs_p[1], xs_p[2] = 0, 0, 0
        xs_p[3], xs_p[4], xs_p[5] = 1234, 56789, M_val - 1234 - 56789
        xs_p[6], xs_p[7], xs_p[8] = M_val - 1, M_val - 2, 3
        xs_p[9], xs_p[10], xs_p[11] = M_val - 1, M_val - 5, 5  # near-miss 2M-1
        xs_p[12], xs_p[13], xs_p[14] = M_val // 3, M_val // 3 + 1, M_val // 3  # near-miss
        rng.shuffle(xs_p)
        add(
            f"planted_nearwrap_N64_M_N{exp_p}",
            M_val,
            xs_p,
            f"planted s=0,M,2M + near-wrap misses, N=64, M=64^{exp_p}",
        )

        # Heavy duplicates + reuse-only + partial block (D = 35, G = 5, w = 7)
        base_vals = sorted(rng.sample(range(1, M_val), 35))
        # Overwrite first few to plant reuse-only (mult=1) and strict-dup (mult=2)
        base_vals[0] = 101
        base_vals[1] = M_val - 202  # 2*101 + (M-202) = M (mult=1 => reuse only)
        base_vals[2] = M_val - 7
        base_vals[3] = 14  # 2*(M-7) + 14 = 2M
        xs_dup = list(base_vals)
        # Repeat some values (not indices 0, 1) to reach N=64 while keeping D=35
        for k in range(N_val - len(base_vals)):
            xs_dup.append(base_vals[2 + (k % 20)])
        rng.shuffle(xs_dup)
        add(
            f"dups_reuse_D35_N64_M_N{exp_p}",
            M_val,
            xs_dup,
            f"D=35 dups + reuse-only + strict-dup, N=64, M=64^{exp_p}",
        )

    # 7. Beyond N=64: N=96 and N=128 with M = N^3 and M = N^4
    for N_val in (96, 128):
        for exp_p in (3, 4):
            M_val = N_val**exp_p
            xs_big = [rng.randrange(1, M_val) for _ in range(N_val)]
            # Plant distinct s=M, distinct s=2M, and a reuse-only pair
            xs_big[0], xs_big[1], xs_big[2] = 7777, 88888, M_val - 7777 - 88888
            xs_big[3], xs_big[4], xs_big[5] = M_val - 11, M_val - 29, 40
            xs_big[6], xs_big[7] = M_val // 4 + 5, M_val - 2 * (M_val // 4 + 5)
            # Add some duplicates to exercise partial block shape
            for k in range(10):
                xs_big[N_val - 16 + k] = xs_big[10 + (k % 5)]
            rng.shuffle(xs_big)
            add(
                f"planted_dups_N{N_val}_M_N{exp_p}",
                M_val,
                xs_big,
                f"planted s=M,2M + reuse-only + dups, N={N_val}, M={N_val}^{exp_p}",
            )

    return cases


def main() -> int:
    t0 = time.perf_counter()
    stats = GatherStats()
    matrix_stats = GatherStats()

    # ------------------------------------------------------------------
    # Phase 1: Matrix vs Indexed-Reduction ExactGather Equivalence
    # ------------------------------------------------------------------
    equiv_cases: list[tuple[int, list[int]]] = [
        (1, [0]),
        (7, [0]),
        (6, [2, 2]),
        (6, [2, 2, 2]),
        (11, [4, 3]),
        (11, [4, 4, 3]),
        (29, [1, 5, 11, 17, 23, 5, 23]),
        (41, [0, 3, 10, 14, 27, 35, 40, 3, 14]),
        (53, [2, 7, 13, 19, 25, 31, 44, 51]),
        (30, [0, 0, 10, 10, 10, 1, 28, 7, 7, 16, 13]),
        (1000, [0, 1, 2, 333, 499, 500, 666, 998, 999, 999, 2, 500]),
    ]
    for M_val, xs in equiv_cases:
        tr_idx = run_five_layer_network(xs, M_val, use_matrix=False, stats=stats)
        tr_mat = run_five_layer_network(xs, M_val, use_matrix=True, stats=matrix_stats)
        assert tr_idx == tr_mat, f"Matrix vs indexed mismatch on M={M_val}, xs={xs}"
        verify_intermediate_invariants(xs, tr_idx)
        or_r, or_s = oracle_bruteforce(xs, M_val)
        oc_r, oc_s = oracle_counter(xs, M_val)
        assert tr_idx.out_reuse == or_r == oc_r
        assert tr_idx.out_strict == or_s == oc_s

    t_equiv = time.perf_counter() - t0

    # ------------------------------------------------------------------
    # Phase 2: Permutation Equivariance (Position-Free Audit)
    # ------------------------------------------------------------------
    perm_rng = random.Random(999111)
    perm_checks = 0
    for M_val, xs in equiv_cases[4:]:
        base = run_five_layer_network(xs, M_val, stats=stats)
        n = len(xs)
        for _ in range(5):
            perm = list(range(n))
            perm_rng.shuffle(perm)
            xs_p = [xs[idx] for idx in perm]
            tr_p = run_five_layer_network(xs_p, M_val, stats=stats)
            assert tr_p.out_reuse == [base.out_reuse[idx] for idx in perm]
            assert tr_p.out_strict == [base.out_strict[idx] for idx in perm]
            assert tr_p.rank == [base.rank[idx] for idx in perm]
            assert tr_p.mult == [base.mult[idx] for idx in perm]
            assert tr_p.endpoints == base.endpoints
            perm_checks += 1

    # ------------------------------------------------------------------
    # Phase 3: Exhaustive Tiny Sweep (all ordered sequences + multiset sweep)
    # ------------------------------------------------------------------
    t_exh_start = time.perf_counter()
    exh_ordered_grids = [
        (1, (1, 2, 3, 4, 5)),
        (2, (1, 2, 3, 4, 5)),
        (3, (1, 2, 3, 4, 5, 6)),
        (4, (1, 2, 3, 4, 5)),
        (5, (1, 2, 3, 4)),
    ]
    exh_ordered_cases = 0
    exh_ordered_entries = 0
    exh_reuse_pos = exh_strict_pos = exh_sep = 0

    for N_val, M_list in exh_ordered_grids:
        for M_val in M_list:
            for xs in itertools.product(range(M_val), repeat=N_val):
                tr = run_five_layer_network(xs, M_val, stats=stats)
                oc_r, oc_s = oracle_counter(xs, M_val)
                ob_r, ob_s = oracle_bruteforce(xs, M_val)
                assert tr.out_reuse == oc_r == ob_r, f"Reuse fail N={N_val} M={M_val} xs={xs}"
                assert tr.out_strict == oc_s == ob_s, f"Strict fail N={N_val} M={M_val} xs={xs}"
                exh_ordered_cases += 1
                exh_ordered_entries += N_val
                exh_reuse_pos += sum(tr.out_reuse)
                exh_strict_pos += sum(tr.out_strict)
                exh_sep += sum(1 for r, s in zip(tr.out_reuse, tr.out_strict) if r != s)

    # Exhaustive multiset sweeps for slightly larger N/M (hits D=5,6,7 partial blocks)
    exh_mset_grids = [(6, 6), (7, 5), (8, 4)]
    exh_mset_cases = 0
    exh_mset_entries = 0
    mset_rng = random.Random(424242)
    for N_val, M_val in exh_mset_grids:
        for comb in itertools.combinations_with_replacement(range(M_val), N_val):
            xs_list = list(comb)
            mset_rng.shuffle(xs_list)  # shuffle so inputs are not pre-sorted
            tr = run_five_layer_network(xs_list, M_val, stats=stats)
            oc_r, oc_s = oracle_counter(xs_list, M_val)
            ob_r, ob_s = oracle_bruteforce(xs_list, M_val)
            assert tr.out_reuse == oc_r == ob_r
            assert tr.out_strict == oc_s == ob_s
            exh_mset_cases += 1
            exh_mset_entries += N_val
            exh_reuse_pos += sum(tr.out_reuse)
            exh_strict_pos += sum(tr.out_strict)
            exh_sep += sum(1 for r, s in zip(tr.out_reuse, tr.out_strict) if r != s)

    t_exh = time.perf_counter() - t_exh_start

    # ------------------------------------------------------------------
    # Phase 4: Representative Stress & Large-Modulus Suite (up to N=128, M=N^4)
    # ------------------------------------------------------------------
    t_rep_start = time.perf_counter()
    rep_cases = make_representative_cases()
    rep_lines: list[str] = []
    rep_entries = rep_reuse_pos = rep_strict_pos = rep_sep = 0
    rep_bf_checked = 0

    for name, N_val, M_val, xs, note in rep_cases:
        tr = run_five_layer_network(xs, M_val, stats=stats)
        verify_intermediate_invariants(xs, tr)

        oc_r, oc_s = oracle_counter(xs, M_val)
        assert tr.out_reuse == oc_r, f"Counter reuse mismatch on {name}"
        assert tr.out_strict == oc_s, f"Counter strict mismatch on {name}"

        bf_tag = "counter"
        if N_val <= 32:
            ob_r, ob_s = oracle_bruteforce(xs, M_val)
            assert tr.out_reuse == ob_r, f"Bruteforce reuse mismatch on {name}"
            assert tr.out_strict == ob_s, f"Bruteforce strict mismatch on {name}"
            bf_tag = "counter+bf"
            rep_bf_checked += 1

        r_pos = sum(tr.out_reuse)
        s_pos = sum(tr.out_strict)
        sep = sum(1 for r, s in zip(tr.out_reuse, tr.out_strict) if r != s)
        rep_entries += N_val
        rep_reuse_pos += r_pos
        rep_strict_pos += s_pos
        rep_sep += sep

        rep_lines.append(
            f"- {name}: N={N_val}, M={M_val}, L={tr.L}, A={tr.A}, H={tr.H}, "
            f"D={tr.D}, G={tr.G}, w={tr.w} | reuse={r_pos}/{N_val}, strict={s_pos}/{N_val}, "
            f"sep={sep} [{bf_tag}] | {note}"
        )

    t_rep = time.perf_counter() - t_rep_start
    t_total = time.perf_counter() - t0

    assert stats.tick_mismatches == 0
    assert stats.div_remainders == 0
    assert stats.avg_remainders == 0
    assert stats.min_c >= 1 and stats.min_w >= 1
    assert matrix_stats.tick_mismatches == 0
    assert matrix_stats.div_remainders == 0
    assert matrix_stats.avg_remainders == 0

    lines: list[str] = [
        "Five-layer position-free block 3-SUM fixed-point check (check_blocks.py)",
        "========================================================================",
        "Status: PASS",
        (
            f"Elapsed: {t_total:.2f}s "
            f"(equiv+perm={t_equiv:.2f}s, exhaustive={t_exh:.2f}s, representative={t_rep:.2f}s)"
        ),
        (
            f"ExactGather telemetry (indexed): heads={stats.heads}, queries={stats.queries}, "
            f"max_L={stats.max_L} (S<=2^{192 * stats.max_L}), min_c={stats.min_c}, "
            f"min_w_positive={stats.min_w > 0}, tick_mismatches={stats.tick_mismatches}, "
            f"div_rem={stats.div_remainders}, avg_rem={stats.avg_remainders}"
        ),
        (
            f"Matrix-vs-indexed equivalence: {len(equiv_cases)} cases exact match "
            f"(matrix heads={matrix_stats.heads}, queries={matrix_stats.queries}, "
            f"min_c={matrix_stats.min_c}, tick_mismatches={matrix_stats.tick_mismatches})"
        ),
        f"Permutation equivariance (position-free audit): {perm_checks} shuffled trials exact match",
        "",
        "Exhaustive tiny sweeps (reuse & strict vs Counter + O(N^3) brute-force):",
        (
            f"- Ordered M^N grids (N=1,2 M<=5; N=3 M<=6; N=4 M<=5; N=5 M<=4): "
            f"{exh_ordered_cases} cases, {exh_ordered_entries} entries"
        ),
        (
            f"- Shuffled multiset grids ((N,M) in {tuple(exh_mset_grids)}): "
            f"{exh_mset_cases} cases, {exh_mset_entries} entries"
        ),
        (
            f"- Exhaustive totals: {exh_ordered_cases + exh_mset_cases} cases, "
            f"{exh_ordered_entries + exh_mset_entries} entries "
            f"(reuse_pos={exh_reuse_pos}, strict_pos={exh_strict_pos}, reuse_only_sep={exh_sep})"
        ),
        "",
        (
            f"Representative suite ({len(rep_cases)} cases, {rep_bf_checked} also brute-force checked, "
            f"{rep_entries} entries, reuse_pos={rep_reuse_pos}, strict_pos={rep_strict_pos}, "
            f"reuse_only_sep={rep_sep}):"
        ),
        *rep_lines,
    ]

    report = "\n".join(lines) + "\n"
    out_path = Path(__file__).resolve().parent / "blocks_results.txt"
    out_path.write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
