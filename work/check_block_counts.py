"""Exact fixed-grid & boundary-output verifier for the 5-layer position-free exact-counts 3-SUM network.

Simulates the five-layer position-free exact-counts variant using only Python stdlib exact
int / Fraction arithmetic, reusing the exact attention-head and two-layer prefix-mean rank
machinery from work/check_means.py:
  - Precision: L = 6 * max(2, ceil(log2(max(N + 1, M)))), R = 2^L, S = 2^(192 * L).
  - Layers 1-2 (MeanRank): prefix-mean multiplicity, distinct radix histograms, rank r and D.
  - Layer 3 (MeanCells): uniform broadcast of block endpoints E[0..W-1] and group populations
    pop[0..W-1], where W = isqrt(N) + 2, G = isqrt(D), w = (D - 1) // G + 1.
  - Layer 4:
      * Copy head retains (tok, r, D), own group population pop[grp], and for all 9 lanes the
        assigned group triple q = job(G, M, E, r, l) and its three block populations.
      * 27 block-fetch heads (9 lanes x 3 blocks) recover slot cells (tok, count) via pop * mean.
      * Own-group one-hot marker head (query = own group, key = group) recovers own_copies =
        mult(x, tok) via pop[grp] * mean at own slot offset.
      * Uniform per-lane histogram of assigned .a labels learns route_pop[l][grp].
      * Local FFN computes per-slot exact counts from fetched q and blocks 2 & 3 using the
        Owner.lean job-ownership rule:
          - accept iff (a + b + c) % M == 0,
          - face = first minimizing coordinate of q (tie order a, b, c),
          - rank == G * u + v after subtracting min(q) and dropping the chosen zero coordinate,
          - wrap == (a + b + c) // M.
        Weights (ValuePairs.lean):
          - reuse (d = False): nb * nc
          - strict (d = True): (nb - [b = a])_+ * (nc - [c = a] - [c = b])_+
      * Worker deduplication (WeightedReturn.lean): each processor copy sends
        floor((N^3 + 1) / own_copies) * local_count.
  - Layer 5:
      * Copy head retains (tok, r, D) and route_pop[0..8].
      * 9 lane aggregation heads match key = assigned .a label against query = own group
        (or own assigned .a label if route_pop == 0, ignoring the returned value).
      * Multiply mean by route_pop, round to sum, sum across all 9 lanes, and apply ceil
        division by (N^3 + 1).
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import itertools
import math
from pathlib import Path
import random
import sys
import time

# Allow running from workspace root or from work/ without leaving __pycache__.
sys.dont_write_bytecode = True
_WORK_DIR = Path(__file__).resolve().parent
if str(_WORK_DIR) not in sys.path:
    sys.path.insert(0, str(_WORK_DIR))

import check_means as cm


# ----------------------------------------------------------------------
# Parameters, Block Shape, Diagonal Schedule, and Owner.lean Rule
# ----------------------------------------------------------------------

LANES: tuple[tuple[int, int], ...] = tuple(
    (f, w_idx) for f in range(3) for w_idx in range(3)
)


def compute_L_counts(N: int, M: int) -> int:
    """L = 6 * max(2, ceil(log2(max(N + 1, M))))."""
    return 6 * max(2, cm.ceil_log2(max(N + 1, M)))


def block_shape(D: int) -> tuple[int, int]:
    """BlockShape: G = isqrt(D), w = (D - 1) // G + 1."""
    assert D >= 1
    G = math.isqrt(D)
    w = (D - 1) // G + 1
    return G, w


def slot_limit(N: int) -> int:
    """SparseAlgorithm.limit N = isqrt(N) + 2."""
    return math.isqrt(N) + 2


def block_top(D: int, w: int, g: int) -> int:
    """BlockShape.top D g = min(D, (g + 1) * w) - 1."""
    return min(D, (g + 1) * w) - 1


def diagonal_job(
    G: int, M: int, E: list[int], r: int, f_lane: int, w_lane: int
) -> tuple[int, int, int, bool]:
    """BlockChain.job G M E r (f_lane, w_lane).

    Returns (qa, qb, qc, used_default) where used_default is True iff the pool was empty
    and the job fell back to default (0, 0, 0).
    """
    u, v = divmod(r, G)
    if f_lane == 0:
        ba, bb, bc = 0, u, v
    elif f_lane == 1:
        ba, bb, bc = u, 0, v
    else:
        ba, bb, bc = u, v, 0
    s_target = w_lane * M
    for t in range(G):
        ta = ba + t
        tb = bb + t
        tc = bc + t
        if ta < G and tb < G and tc < G:
            if E[ta] + E[tb] + E[tc] >= s_target:
                return (ta, tb, tc, False)
    return (0, 0, 0, True)


def owner_code(qa: int, qb: int, qc: int) -> tuple[int, int, int]:
    """Owner.code: first minimizing coordinate (tie order a, b, c) and shifted (u, v)."""
    if qa <= qb and qa <= qc:
        return (0, qb - qa, qc - qa)
    if qb <= qa and qb <= qc:
        return (1, qa - qb, qc - qb)
    return (2, qa - qc, qb - qc)


def _coords_for_face(qa: int, qb: int, qc: int, f: int) -> tuple[int, int, int]:
    """Coordinate value at face f and remaining (u, v) after subtracting it."""
    if f == 0:
        return qa, qb - qa, qc - qa
    if f == 1:
        return qb, qa - qb, qc - qb
    return qc, qa - qc, qb - qc


# ----------------------------------------------------------------------
# Telemetry & Trace Structures
# ----------------------------------------------------------------------


@dataclass
class CountsTelemetry:
    mean: cm.MeanTelemetry
    # WeightedReturn decode(N^3 + 1, z) remainder tracking
    return_cells_checked: int = 0
    max_ret_rem_ratio: tuple[int, int] = (0, 1)  # rem / (N^3 + 1)
    min_ret_slack: int = 10**18                  # min(N^3 - rem) >= 0
    # Structural coverage counters
    missing_route_skips: int = 0
    default_zero_fallbacks: int = 0
    empty_group_checks: int = 0
    empty_slot_checks: int = 0
    own_copies_checks: int = 0

    def record_return_cell(self, N: int, raw: int, decoded: int) -> None:
        self.return_cells_checked += 1
        T = N * N * N + 1
        rem = decoded * T - raw
        assert 0 <= rem <= N * N * N, (
            f"WeightedReturn remainder out of range: rem={rem}, N^3={N**3}, raw={raw}, decoded={decoded}"
        )
        slack = N * N * N - rem
        if slack < self.min_ret_slack:
            self.min_ret_slack = slack
        c_num, c_den = self.max_ret_rem_ratio
        if rem * c_den > c_num * T:
            g = math.gcd(rem, T)
            self.max_ret_rem_ratio = (rem // g, T // g)


@dataclass
class BlockCountsTrace:
    N: int
    M: int
    L: int
    A: int
    H: int
    D: int
    G: int
    w: int
    W: int
    mult_l1: list[int]
    rank: list[int]
    endpoints: list[int]
    group_pops: list[int]
    own_copies_l4: list[int]
    route_pops_l4: list[list[int]]  # [lane][row]
    out_reuse: list[int]
    out_strict: list[int]
    missing_routes_count: int
    default_fallbacks_count: int
    empty_groups_count: int
    empty_slots_count: int


# ----------------------------------------------------------------------
# Five-Layer Position-Free Exact-Counts Simulator
# ----------------------------------------------------------------------


def run_five_layer_counts(
    xs: list[int] | tuple[int, ...],
    M: int,
    *,
    H_override: int | None = None,
    stats: CountsTelemetry | None = None,
    use_direct_matrix: bool = False,
    explicit_tick_limit: int = 0,
    adverse_control: str = "none",
) -> BlockCountsTrace:
    """Run the 5-layer position-free exact-counts network on xs over Z_M.

    adverse_control:
      - "none": exact faithful algorithm (Owner.lean + WeightedReturn.lean).
      - "drop_face_tie": drop Owner.lean face tie-break (accept any minimizing face).
      - "drop_rank_owner": drop rank == G * u + v check (keep face tie-break & wrap).
      - "drop_wrap_owner": drop wrap == (a + b + c) // M check (keep face tie-break & rank).
      - "drop_worker_dedup": send (N^3 + 1) * local_count instead of floor((N^3+1)/own_copies) * local_count.
    """
    assert adverse_control in (
        "none",
        "drop_face_tie",
        "drop_rank_owner",
        "drop_wrap_owner",
        "drop_worker_dedup",
    )
    x = list(xs)
    N = len(x)
    assert N >= 1 and M >= 1
    for v in x:
        assert 0 <= v < M, f"Input {v} out of range [0, {M})"

    L = compute_L_counts(N, M)
    R = 1 << L
    S = 1 << (192 * L)
    A = cm.radix_A(N)
    H = cm.min_H(A, M) if H_override is None else H_override
    assert A ** H >= M
    W = slot_limit(N)

    mean_stats = stats.mean if stats is not None else None
    eval_head = (
        (lambda L_, q_, k_, v_: cm.eval_head_direct_matrix(L_, q_, k_, v_))
        if use_direct_matrix
        else (lambda L_, q_, k_, v_: cm.eval_head_indexed(L_, q_, k_, v_, stats=mean_stats))
    )

    def rec(bnd: cm.HeadTickBundle, scale: int) -> int:
        return cm.recover_deterministic(
            bnd, scale=scale, S=S, stats=mean_stats, explicit_tick_limit=explicit_tick_limit
        )

    # ==================================================================
    # LAYERS 1-2: Position-free prefix-mean ranks (work/check_means.py)
    # ==================================================================
    mr = cm.run_mean_rank_two_layers(
        x,
        L,
        A,
        H,
        stats=mean_stats,
        use_direct_matrix=use_direct_matrix,
        explicit_tick_limit=explicit_tick_limit,
    )
    # Strict layer boundary: Layer 3 receives ONLY (tok, rank, D) from Layer 2.
    tok2 = mr.layer2_tok
    rank2 = mr.layer2_rank
    D2 = mr.layer2_D

    # ==================================================================
    # LAYER 3: Uniform broadcast of endpoints E[0..W-1] and pop[0..W-1]
    # ==================================================================
    # Local row-wise pre-encoding from Layer 2 state (tok2, rank2, D2).
    l3_cap_flag: list[list[int]] = [[0] * N for _ in range(W)]
    l3_cap_val: list[list[int]] = [[0] * N for _ in range(W)]
    l3_pop_flag: list[list[int]] = [[0] * N for _ in range(W)]

    for j in range(N):
        Dj = D2[j]
        Gj, wj = block_shape(Dj)
        rj = rank2[j]
        grpj = rj // wj
        tj = tok2[j]
        for g in range(W):
            if rj == block_top(Dj, wj, g):
                l3_cap_flag[g][j] = 1
                l3_cap_val[g][j] = tj
            if grpj == g:
                l3_pop_flag[g][j] = 1

    # Parallel Layer 3 heads: retain copy head + uniform broadcast head.
    l3_keep = eval_head(L, tok2, tok2, [tok2, rank2, D2])
    zeros = [0] * N
    l3_unif = eval_head(L, zeros, zeros, l3_cap_flag + l3_cap_val + l3_pop_flag)

    tok3: list[int] = [0] * N
    rank3: list[int] = [0] * N
    D3: list[int] = [0] * N
    E3: list[list[int]] = [[0] * W for _ in range(N)]
    pop3: list[list[int]] = [[0] * W for _ in range(N)]

    for i in range(N):
        tok3[i] = rec(l3_keep[0][i], 1)
        rank3[i] = rec(l3_keep[1][i], 1)
        D3[i] = rec(l3_keep[2][i], 1)
        for g in range(W):
            cf = rec(l3_unif[g][i], N)
            cv = rec(l3_unif[W + g][i], N)
            assert cf >= 1 and cv % cf == 0, f"L3 endpoint decode error at i={i}, g={g}"
            E3[i][g] = cv // cf
            pop3[i][g] = rec(l3_unif[2 * W + g][i], N)

    D = D3[0]
    G, w = block_shape(D)
    empty_groups_count = 0
    for i in range(N):
        assert D3[i] == D
        assert E3[i] == E3[0]
        assert pop3[i] == pop3[0]
    for g in range(G, W):
        assert pop3[0][g] == 0, f"Expected empty group g={g} >= G={G}, got {pop3[0][g]}"
        empty_groups_count += 1
    if stats is not None:
        stats.empty_group_checks += empty_groups_count

    # ==================================================================
    # LAYER 4: 27 block fetches, own-group copies, uniform .a histogram
    # ==================================================================
    # Strict layer boundary: Layer 4 reads ONLY Layer 3 outputs (tok3, rank3, D3, E3, pop3).
    grp3 = [0] * N
    off3 = [0] * N
    for j in range(N):
        Gj, wj = block_shape(D3[j])
        grp3[j], off3[j] = divmod(rank3[j], wj)

    # Pre-head local schedule computation per row & lane.
    q_assign: list[list[tuple[int, int, int]]] = [[(0, 0, 0)] * N for _ in range(len(LANES))]
    default_fallbacks_count = 0
    for l_idx, (f_lane, w_lane) in enumerate(LANES):
        for j in range(N):
            Gj, _ = block_shape(D3[j])
            qa, qb, qc, used_def = diagonal_job(Gj, M, E3[j], rank3[j], f_lane, w_lane)
            q_assign[l_idx][j] = (qa, qb, qc)
            if used_def:
                default_fallbacks_count += 1
    if stats is not None:
        stats.default_zero_fallbacks += default_fallbacks_count

    # 1. Layer 4 copy head: retains (tok, r, D, pop[grp], q_l.a, q_l.b, q_l.c, pop[q_l.a..c]).
    l4_keep_ch: list[list[int]] = [
        tok3,
        rank3,
        D3,
        [pop3[j][grp3[j]] for j in range(N)],
    ]
    for l_idx in range(len(LANES)):
        qa_ch = [q_assign[l_idx][j][0] for j in range(N)]
        qb_ch = [q_assign[l_idx][j][1] for j in range(N)]
        qc_ch = [q_assign[l_idx][j][2] for j in range(N)]
        pa_ch = [pop3[j][qa_ch[j]] for j in range(N)]
        pb_ch = [pop3[j][qb_ch[j]] for j in range(N)]
        pc_ch = [pop3[j][qc_ch[j]] for j in range(N)]
        l4_keep_ch.extend([qa_ch, qb_ch, qc_ch, pa_ch, pb_ch, pc_ch])

    l4_keep_out = eval_head(L, tok3, tok3, l4_keep_ch)

    # Shared block-cell payloads for all 27 block-fetch heads + own-group marker head.
    blk_marker_ch: list[list[int]] = [[0] * N for _ in range(W)]
    blk_val_ch: list[list[int]] = [[0] * N for _ in range(W)]
    for j in range(N):
        oj = off3[j]
        blk_marker_ch[oj][j] = 1
        blk_val_ch[oj][j] = tok3[j]
    blk_all_ch = blk_marker_ch + blk_val_ch

    # 2. 27 block-fetch heads (9 lanes x 3 blocks) in parallel.
    l4_blk_out: list[list[list[list[cm.HeadTickBundle]]]] = []
    for l_idx in range(len(LANES)):
        lane_blocks: list[list[list[cm.HeadTickBundle]]] = []
        for b_idx in range(3):
            q_vec = [q_assign[l_idx][j][b_idx] for j in range(N)]
            lane_blocks.append(eval_head(L, q_vec, grp3, blk_all_ch))
        l4_blk_out.append(lane_blocks)

    # 3. Own-group copies head: query = own group, key = group, value = one-hot off marker.
    l4_own_copies_out = eval_head(L, grp3, grp3, blk_marker_ch)

    # 4. Uniform per-lane histogram of assigned .a labels (9 * W binary channels).
    l4_route_hist_ch: list[list[int]] = [[0] * N for _ in range(len(LANES) * W)]
    for l_idx in range(len(LANES)):
        base = l_idx * W
        for j in range(N):
            ga = q_assign[l_idx][j][0]
            l4_route_hist_ch[base + ga][j] = 1
    l4_route_hist_out = eval_head(L, zeros, zeros, l4_route_hist_ch)

    # Local Layer 4 decoding & per-slot exact count computation.
    tok4 = [0] * N
    rank4 = [0] * N
    D4 = [0] * N
    own_copies4 = [0] * N
    label_a4: list[list[int]] = [[0] * N for _ in range(len(LANES))]
    route_pop4: list[list[int]] = [[0] * N for _ in range(len(LANES))]
    sent_reuse4: list[list[list[int]]] = [
        [[0] * N for _ in range(W)] for _ in range(len(LANES))
    ]
    sent_strict4: list[list[list[int]]] = [
        [[0] * N for _ in range(W)] for _ in range(len(LANES))
    ]

    T_ret = N * N * N + 1
    empty_slots_count = 0

    for i in range(N):
        ti = rec(l4_keep_out[0][i], 1)
        ri = rec(l4_keep_out[1][i], 1)
        Di = rec(l4_keep_out[2][i], 1)
        own_gpop = rec(l4_keep_out[3][i], 1)
        tok4[i], rank4[i], D4[i] = ti, ri, Di

        Gi, wi = block_shape(Di)
        grpi, offi = divmod(ri, wi)

        # Recover own copies from own-group one-hot marker.
        oc = rec(l4_own_copies_out[offi][i], own_gpop)
        assert oc >= 1, f"Non-positive own_copies={oc} at row {i}"
        assert oc == mr.layer1_copies[i], (
            f"own_copies mismatch at row {i}: L4={oc}, L1={mr.layer1_copies[i]}"
        )
        own_copies4[i] = oc
        if stats is not None:
            stats.own_copies_checks += 1

        if adverse_control == "drop_worker_dedup":
            w_copy = T_ret
        else:
            w_copy = T_ret // oc
            assert w_copy >= 1

        for l_idx, (f_lane, w_lane) in enumerate(LANES):
            ch_base = 4 + 6 * l_idx
            qa = rec(l4_keep_out[ch_base + 0][i], 1)
            qb = rec(l4_keep_out[ch_base + 1][i], 1)
            qc = rec(l4_keep_out[ch_base + 2][i], 1)
            pa = rec(l4_keep_out[ch_base + 3][i], 1)
            pb = rec(l4_keep_out[ch_base + 4][i], 1)
            pc = rec(l4_keep_out[ch_base + 5][i], 1)

            label_a4[l_idx][i] = qa
            route_pop4[l_idx][i] = rec(l4_route_hist_out[l_idx * W + grpi][i], N)

            # Decode the three fetched blocks (tok, mult) per slot.
            def decode_fetched_block(b_idx: int, c_pop: int) -> list[tuple[int, int]]:
                nonlocal empty_slots_count
                blk_bnds = l4_blk_out[l_idx][b_idx]
                cells: list[tuple[int, int]] = []
                for t in range(wi):
                    n_cnt = rec(blk_bnds[t][i], c_pop)
                    z_sum = rec(blk_bnds[W + t][i], c_pop)
                    if n_cnt > 0:
                        assert z_sum % n_cnt == 0, f"L4 slot division remainder at i={i}, t={t}"
                        cells.append((z_sum // n_cnt, n_cnt))
                    else:
                        assert z_sum == 0, f"L4 nonzero token sum for empty slot at i={i}, t={t}"
                        cells.append((0, 0))
                        empty_slots_count += 1
                # Unused padding slots t in wi..W-1 must be empty.
                for t in range(wi, W):
                    assert rec(blk_bnds[t][i], c_pop) == 0
                    assert rec(blk_bnds[W + t][i], c_pop) == 0
                return cells

            blk_a = decode_fetched_block(0, pa)
            blk_b = decode_fetched_block(1, pb)
            blk_c = decode_fetched_block(2, pc)

            # Job ownership check from work/Owner.lean using fetched triple q = (qa, qb, qc).
            f_own, u_own, v_own = owner_code(qa, qb, qc)
            r_own = Gi * u_own + v_own

            if adverse_control == "none" or adverse_control == "drop_worker_dedup":
                pos_ok = (f_lane == f_own) and (ri == r_own)
            elif adverse_control == "drop_face_tie":
                # Drop tie-breaking order: accept ANY face f_lane achieving min(qa, qb, qc)
                # whose shifted (u, v) matches rank ri.
                q_min = min(qa, qb, qc)
                q_f, u_f, v_f = _coords_for_face(qa, qb, qc, f_lane)
                pos_ok = (q_f == q_min) and (ri == Gi * u_f + v_f)
            elif adverse_control == "drop_rank_owner":
                pos_ok = (f_lane == f_own)
            elif adverse_control == "drop_wrap_owner":
                pos_ok = (f_lane == f_own) and (ri == r_own)
            else:
                raise AssertionError(f"Unknown adverse_control: {adverse_control}")

            if not pos_ok:
                continue

            pres_b = [(b, nb) for (b, nb) in blk_b if nb > 0]
            pres_c = [(c, nc) for (c, nc) in blk_c if nc > 0]

            for oa in range(wi):
                a, na = blk_a[oa]
                if na == 0:
                    continue
                cnt_r = 0
                cnt_s = 0
                for b, nb in pres_b:
                    ab = a + b
                    for c, nc in pres_c:
                        s_abc = ab + c
                        if s_abc % M != 0:
                            continue
                        if adverse_control != "drop_wrap_owner" and (s_abc // M) != w_lane:
                            continue
                        cnt_r += nb * nc
                        nb_s = nb - (1 if b == a else 0)
                        nc_s = nc - (1 if c == a else 0) - (1 if c == b else 0)
                        if nb_s > 0 and nc_s > 0:
                            cnt_s += nb_s * nc_s
                pay_r = w_copy * cnt_r
                pay_s = w_copy * cnt_s
                assert 0 <= pay_r <= R and 0 <= pay_s <= R, (
                    f"L4 payload exceeds 2^L={R}: pay_r={pay_r}, pay_s={pay_s}"
                )
                sent_reuse4[l_idx][oa][i] = pay_r
                sent_strict4[l_idx][oa][i] = pay_s

    if stats is not None:
        stats.empty_slot_checks += empty_slots_count

    # ==================================================================
    # LAYER 5: Exact-equality per-lane route aggregation + ceil / (N^3+1)
    # ==================================================================
    # Strict layer boundary: Layer 5 reads ONLY Layer 4 outputs
    # (tok4, rank4, D4, label_a4, route_pop4, sent_reuse4, sent_strict4).
    grp4 = [0] * N
    for i in range(N):
        _, wi = block_shape(D4[i])
        grp4[i] = rank4[i] // wi

    # 1. Layer 5 copy head retains (tok, r, D) and 9 route populations.
    l5_keep_out = eval_head(L, tok4, tok4, [tok4, rank4, D4] + route_pop4)

    # 2. 9 lane aggregation heads in parallel.
    l5_lane_out: list[list[list[cm.HeadTickBundle]]] = []
    for l_idx in range(len(LANES)):
        # Query own group when route_pop > 0, else query own assigned .a label (and ignore).
        q_l5 = [
            grp4[i] if route_pop4[l_idx][i] > 0 else label_a4[l_idx][i]
            for i in range(N)
        ]
        k_l5 = label_a4[l_idx]
        payloads_l5 = sent_reuse4[l_idx] + sent_strict4[l_idx]
        l5_lane_out.append(eval_head(L, q_l5, k_l5, payloads_l5))

    out_reuse = [0] * N
    out_strict = [0] * N
    missing_routes_count = 0

    for i in range(N):
        _ti = rec(l5_keep_out[0][i], 1)
        ri = rec(l5_keep_out[1][i], 1)
        Di = rec(l5_keep_out[2][i], 1)
        _, wi = block_shape(Di)
        offi = ri % wi

        tot_r = 0
        tot_s = 0
        for l_idx in range(len(LANES)):
            rpop = rec(l5_keep_out[3 + l_idx][i], 1)
            if rpop == 0:
                missing_routes_count += 1
                continue
            tot_r += rec(l5_lane_out[l_idx][offi][i], rpop)
            tot_s += rec(l5_lane_out[l_idx][W + offi][i], rpop)

        dec_r = cm.decode_hist(T_ret, tot_r)
        dec_s = cm.decode_hist(T_ret, tot_s)
        if stats is not None and adverse_control == "none":
            stats.record_return_cell(N, tot_r, dec_r)
            stats.record_return_cell(N, tot_s, dec_s)
        out_reuse[i] = dec_r
        out_strict[i] = dec_s

    if stats is not None:
        stats.missing_route_skips += missing_routes_count

    return BlockCountsTrace(
        N=N,
        M=M,
        L=L,
        A=A,
        H=H,
        D=D,
        G=G,
        w=w,
        W=W,
        mult_l1=mr.layer1_copies,
        rank=rank4,
        endpoints=E3[0][:G],
        group_pops=pop3[0][:G],
        own_copies_l4=own_copies4,
        route_pops_l4=route_pop4,
        out_reuse=out_reuse,
        out_strict=out_strict,
        missing_routes_count=missing_routes_count,
        default_fallbacks_count=default_fallbacks_count,
        empty_groups_count=empty_groups_count,
        empty_slots_count=empty_slots_count,
    )


# ----------------------------------------------------------------------
# Independent Oracles (Direct O(N^3) Brute-Force & O(D^2) Counter)
# ----------------------------------------------------------------------


def oracle_bruteforce_counts(
    xs: list[int] | tuple[int, ...], M: int
) -> tuple[list[int], list[int]]:
    """Completely independent O(N^3) ordered index-triple count oracle (no Counter/dicts)."""
    N = len(xs)
    out_r = [0] * N
    out_s = [0] * N
    for i in range(N):
        xi = xs[i]
        cr = 0
        cs = 0
        for j in range(N):
            xij = xi + xs[j]
            ij_ne = i != j
            for k in range(N):
                if (xij + xs[k]) % M == 0:
                    cr += 1
                    if ij_ne and i != k and j != k:
                        cs += 1
        out_r[i] = cr
        out_s[i] = cs
    return out_r, out_s


def oracle_counter_counts(
    xs: list[int] | tuple[int, ...], M: int
) -> tuple[list[int], list[int]]:
    """Independent O(D^2) Counter multiplicity count oracle for both policies."""
    cnt = Counter(xs)
    distinct = list(cnt.keys())
    res_r: dict[int, int] = {}
    res_s: dict[int, int] = {}
    for a in distinct:
        cr = 0
        cs = 0
        for b in distinct:
            c = (-a - b) % M
            nc = cnt.get(c, 0)
            if nc:
                nb = cnt[b]
                cr += nb * nc
                nb_s = nb - (1 if b == a else 0)
                nc_s = nc - (1 if c == a else 0) - (1 if c == b else 0)
                if nb_s > 0 and nc_s > 0:
                    cs += nb_s * nc_s
        res_r[a] = cr
        res_s[a] = cs
    return [res_r[v] for v in xs], [res_s[v] for v in xs]


def verify_intermediate_invariants(
    xs: list[int] | tuple[int, ...], tr: BlockCountsTrace, label: str = ""
) -> None:
    """Verify Layer 1-4 intermediate outputs against Counter and sorted ranks."""
    cnt = Counter(xs)
    uniq = sorted(cnt.keys())
    rank_map = {v: idx for idx, v in enumerate(uniq)}
    D = len(uniq)
    G, w = block_shape(D)
    assert tr.D == D and tr.G == G and tr.w == w, f"{label}: shape mismatch"
    assert tr.mult_l1 == [cnt[v] for v in xs], f"{label}: L1 mult mismatch"
    assert tr.own_copies_l4 == [cnt[v] for v in xs], f"{label}: L4 own_copies mismatch"
    assert tr.rank == [rank_map[v] for v in xs], f"{label}: rank mismatch"
    exp_E = [uniq[block_top(D, w, g)] for g in range(G)]
    assert tr.endpoints == exp_E, f"{label}: endpoints mismatch"
    exp_pop = [0] * G
    for v in xs:
        exp_pop[rank_map[v] // w] += 1
    assert tr.group_pops == exp_pop, f"{label}: group_pops mismatch"


# ----------------------------------------------------------------------
# Representative & Adversarial Test Suite
# ----------------------------------------------------------------------


def make_representative_cases() -> list[tuple[str, int, list[int], int | None, str]]:
    """Deterministic representative suite covering all requested edge & scale regimes.

    Entries: (name, M, xs, H_override, note).
    """
    rng = random.Random(20261213)
    cases: list[tuple[str, int, list[int], int | None, str]] = []

    def add(name: str, M: int, xs: list[int], note: str, H_override: int | None = None) -> None:
        cases.append((name, M, xs, H_override, note))

    # 1. All-equal (D = 1) edge cases
    add("alleq_N1_M1", 1, [0], "N=1, M=1, D=1: reuse=1, strict=0")
    add("alleq_N1_M7_zero", 7, [0], "N=1, D=1, 3*0=0: reuse=1, strict=0")
    add("alleq_N2_M6_wrap", 6, [2, 2], "N=2, D=1, 3*2=M: reuse=4, strict=0")
    add("alleq_N3_M6_wrap", 6, [2, 2, 2], "N=3, D=1, 3*2=M: reuse=9, strict=2")
    add("alleq_N3_M7_miss", 7, [2, 2, 2], "N=3, D=1, no-match: reuse=0, strict=0")
    add("alleq_N4_M1_zeros", 1, [0, 0, 0, 0], "N=4, M=1, D=1: reuse=16, strict=6")
    add("alleq_N17_M51", 51, [17] * 17, "N=17, D=1, 3*17=51: reuse=289, strict=240")

    # 2. Repetitions & strict-vs-reuse exact count separation (all multiplicity patterns)
    add("rep_2a_b_m1", 11, [4, 3], "2*4+3=11, mult=1: reuse>0, strict=0")
    add("rep_2a_b_m2", 11, [4, 4, 3], "2*4+3=11, mult(4)=2: exact strict vs reuse counts")
    add(
        "rep_mixed_mults",
        30,
        [0, 0, 10, 10, 10, 1, 28, 7, 7, 16, 13, 13, 13, 13],
        "mixed mults {1,2,3,4}, reuse>strict>0, reuse>0=strict, and miss",
    )
    add(
        "rep_high_rem_N15",
        12,
        [0] * 3 + [4] * 3 + [8] * 3 + [2] * 3 + [10] * 3,
        "N=15, 5x mult=3, dense wraps & high WeightedReturn remainders",
    )
    add(
        "rep_pow2_and_prime_N24",
        24,
        [0] * 8 + [8] * 5 + [16] * 5 + [4] * 3 + [12] * 2 + [20] * 1,
        "N=24, mults {8,5,5,3,2,1} (pow2 + prime), non-square D=6",
    )

    # 3. Non-square D, partial blocks (empty slots), empty groups (G < W), and missing routes
    add("nonsq_D2_G1_w2", 10, [0, 5, 5], "D=2 (G=1,w=2), r=1>=G^2, empty group g=1,2")
    add("nonsq_D3_G1_w3", 12, [0, 4, 8, 4], "D=3 (G=1,w=3), r=1,2>=G^2, empty groups")
    add("nonsq_D5_G2_w3", 29, [1, 5, 11, 17, 23, 5, 23], "D=5 (G=2,w=3), empty slot + r=4>=G^2")
    add(
        "nonsq_D7_G2_w4",
        41,
        [0, 3, 10, 14, 27, 35, 40, 3, 14],
        "D=7 (G=2,w=4), empty slot + r=4..6>=G^2 + missing routes",
    )
    add(
        "nonsq_D8_G2_w4_default0",
        53,
        [0, 1, 2, 13, 19, 25, 31, 51],
        "D=8 (G=2,w=4), 0 in grp 0 + r=4..7 default (0,0,0) + missing routes",
    )
    add(
        "nonsq_D10_G3_w4_empty2",
        30,
        [0, 1, 2, 5, 10, 15, 18, 20, 25, 29, 10, 20],
        "D=10 (G=3,w=4), 2 empty slots in last block + r=9>=G^2 + dups",
    )
    add(
        "nonsq_D14_G3_w5_default0",
        60,
        [0, 0, 2, 4, 8, 10, 15, 20, 25, 30, 35, 40, 45, 50, 58, 0, 20, 40],
        "D=14 (G=3,w=5), empty slot + r=9..13 default (0,0,0) + multi-0 hits + missing routes",
    )

    # 4. Default all-zeros fallback stress (pool empty AND r >= G^2 with live hits in (0,0,0))
    add(
        "default_zeros_tiny_vals",
        100,
        [0, 0, 0, 1, 2, 3, 4, 5],
        "small vals < M/2: w_lane=1,2 empty pools -> default (0,0,0) while 0+0+0=0 hits",
    )
    add(
        "default_zeros_D9_M1000",
        1000,
        [0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8],
        "D=9 (G=3,w=3), all vals <= 8 << M=1000: all w_lane>=1 default (0,0,0), missing routes",
    )

    # 5. No-match & near-wrap misses
    add(
        "nomatch_nearwrap_M1000",
        1000,
        [1, 332, 499, 665, 995, 997, 999],
        "no-match around M+-1, 2M+-1, 3M-3",
    )
    add(
        "nomatch_dups_M37",
        37,
        [1, 1, 4, 4, 10, 10, 16, 16, 25],
        "no-match with duplicates (all counts 0)",
    )
    add(
        "near_wraps_hits_M1000",
        1000,
        [0, 1, 2, 333, 334, 499, 500, 501, 666, 667, 997, 998, 999, 999, 2, 500],
        "near wraps around 0, M, 2M, 3M-3 with exact hits and +-1 misses",
    )

    # 6. Powers M = N^3 and M = N^4 across N = 4, 8, 16, 32, 64
    for N_val in (4, 8, 16, 32):
        for exp_p, H_std in ((3, 6), (4, 8)):
            M_val = N_val ** exp_p
            # Planted distinct + dups + zero + wraps 0, M, 2M
            xs_p = [rng.randrange(1, M_val) for _ in range(N_val)]
            xs_p[0] = 0
            if N_val >= 4:
                a1 = M_val // 5 + 1
                b1 = M_val // 4 + 2
                c1 = M_val - a1 - b1
                xs_p[1], xs_p[2], xs_p[3] = a1, b1, c1
            if N_val >= 8:
                xs_p[4] = 0
                xs_p[5] = M_val - 7
                xs_p[6] = M_val - 11
                xs_p[7] = 18  # (M-7)+(M-11)+18 = 2M
            if N_val >= 16:
                xs_p[8] = 0  # 3 copies of 0 -> strict 0+0+0
                xs_p[9] = xs_p[1]  # duplicate in s=M triple
                xs_p[10] = M_val // 3
                xs_p[11] = M_val - 2 * (M_val // 3)  # reuse-only if distinct
            if N_val >= 32:
                for k in range(5):
                    xs_p[20 + k] = xs_p[12 + (k % 2)]  # non-square D with dups
            rng.shuffle(xs_p)
            add(
                f"pow_planted_N{N_val}_M_N{exp_p}",
                M_val,
                xs_p,
                f"planted s=0,M,2M + dups, N={N_val}, M=N^{exp_p}, H={H_std}",
                H_override=H_std,
            )

            # Uniform random (likely no-match / sparse)
            xs_u = [rng.randrange(M_val) for _ in range(N_val)]
            add(
                f"pow_unif_N{N_val}_M_N{exp_p}",
                M_val,
                xs_u,
                f"uniform N={N_val}, M=N^{exp_p}, H={H_std}",
                H_override=H_std,
            )

    # Large N = 64 with M = 64^3 and M = 64^4 (exact counts verified via Counter oracle)
    for exp_p, H_std in ((3, 6), (4, 8)):
        N_val = 64
        M_val = N_val ** exp_p
        # All-equal D=1 at N=64
        val_eq = 0 if exp_p == 3 else 12345
        add(
            f"pow_alleq_N64_M_N{exp_p}",
            M_val,
            [val_eq] * N_val,
            f"all-equal D=1, N=64, M=64^{exp_p}, H={H_std}",
            H_override=H_std,
        )
        # Planted multi-wrap + dups + non-square D + default fallback
        xs_64 = [rng.randrange(10, M_val - 10) for _ in range(N_val)]
        xs_64[0], xs_64[1], xs_64[2] = 0, 0, 0
        xs_64[3], xs_64[4], xs_64[5] = 1234, 56789, M_val - 1234 - 56789
        xs_64[6], xs_64[7], xs_64[8] = M_val - 1, M_val - 2, 3
        xs_64[9], xs_64[10] = 1234, M_val - 1  # duplicates in planted triples
        xs_64[11], xs_64[12] = M_val // 5 + 3, M_val - 2 * (M_val // 5 + 3)  # reuse-only
        # Inject repeats to force non-square D < 64 and empty groups
        for k in range(15):
            xs_64[40 + k] = xs_64[15 + (k % 5)]
        rng.shuffle(xs_64)
        add(
            f"pow_planted_dups_N64_M_N{exp_p}",
            M_val,
            xs_64,
            f"planted s=0,M,2M + dups + non-square D, N=64, M=64^{exp_p}, H={H_std}",
            H_override=H_std,
        )
        # No-match / uniform sparse at N=64
        xs_u64 = [rng.randrange(1, M_val) for _ in range(N_val)]
        add(
            f"pow_unif_N64_M_N{exp_p}",
            M_val,
            xs_u64,
            f"uniform N=64, M=64^{exp_p}, H={H_std}",
            H_override=H_std,
        )

    return cases


# ----------------------------------------------------------------------
# Adverse Controls (Dropping Tie-Breaking & Worker Deduplication)
# ----------------------------------------------------------------------


def run_adverse_controls() -> list[str]:
    """Run deliberate negative controls and assert each bug causes exact oracle failure."""
    control_specs: list[tuple[str, str, int, list[int], str]] = [
        (
            "drop_face_tie_q000",
            "drop_face_tie",
            5,
            [0, 0, 0],
            "q=(0,0,0) tied across all 3 faces -> 3x overcount when tie-break dropped",
        ),
        (
            "drop_face_tie_q001",
            "drop_face_tie",
            10,
            [1, 2, 6, 8],
            "D=4 (G=2,w=2): 1+1+8=10 has q=(0,0,1) tied on faces 0 & 1 -> 2x overcount",
        ),
        (
            "drop_face_tie_q010_q100",
            "drop_face_tie",
            12,
            [1, 2, 5, 9],
            "D=4 (G=2,w=2): 1+2+9=12 & permutations hit tied faces -> overcount",
        ),
        (
            "drop_rank_owner_default0",
            "drop_rank_owner",
            100,
            [0, 0, 0, 1, 2, 3, 4, 5],
            "D=6 (G=2,w=3): r=4,5 default (0,0,0) on lane (0,0) overcount 0+0+0=0",
        ),
        (
            "drop_wrap_owner_default0",
            "drop_wrap_owner",
            100,
            [0, 0, 0, 1, 2, 3],
            "small vals: r=0 lanes (0,1),(0,2) default (0,0,0) overcount 0+0+0=0",
        ),
        (
            "drop_worker_dedup_alleq",
            "drop_worker_dedup",
            6,
            [2, 2, 2],
            "all-equal mult=3: dropping floor((N^3+1)/copies) -> 3x overcount",
        ),
        (
            "drop_worker_dedup_mixed",
            "drop_worker_dedup",
            12,
            [0, 0, 4, 4, 8, 8, 2, 10],
            "repeated processors (copies=2): dropping worker dedup -> 2x overcount",
        ),
    ]

    summary_lines: list[str] = []
    for name, mode, M_val, xs, note in control_specs:
        # First confirm faithful algorithm matches direct oracle on the exact same input.
        tr_ok = run_five_layer_counts(xs, M_val, adverse_control="none")
        or_r, or_s = oracle_bruteforce_counts(xs, M_val)
        assert tr_ok.out_reuse == or_r and tr_ok.out_strict == or_s, (
            f"Faithful run failed on control case {name}"
        )

        # Now run degraded control and confirm it strictly overcounts.
        tr_bad = run_five_layer_counts(xs, M_val, adverse_control=mode)
        r_over = sum(b - g for b, g in zip(tr_bad.out_reuse, or_r))
        s_over = sum(b - g for b, g in zip(tr_bad.out_strict, or_s))
        assert tr_bad.out_reuse != or_r and r_over > 0, (
            f"Adverse control {name} ({mode}) failed to trigger reuse mismatch!"
        )
        assert all(b >= g for b, g in zip(tr_bad.out_reuse, or_r))
        assert all(b >= g for b, g in zip(tr_bad.out_strict, or_s))
        summary_lines.append(
            f"- {name} [{mode}]: N={len(xs)}, M={M_val} | "
            f"true_reuse={or_r} vs bad_reuse={tr_bad.out_reuse} (+{r_over}), "
            f"true_strict={or_s} vs bad_strict={tr_bad.out_strict} (+{s_over}) | {note}"
        )

    return summary_lines


# ----------------------------------------------------------------------
# Main Verification Harness
# ----------------------------------------------------------------------


def main() -> int:
    t_start = time.perf_counter()
    stats = CountsTelemetry(mean=cm.MeanTelemetry())

    # ------------------------------------------------------------------
    # Phase 1: Direct O(N^2) matrix + real-softmax rational enclosure vs indexed
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    equiv_cases: list[tuple[str, int, list[int]]] = [
        ("N1_M1", 1, [0]),
        ("N2_M6_alleq", 6, [2, 2]),
        ("N3_M6_alleq", 6, [2, 2, 2]),
        ("N3_M11_dups", 11, [4, 4, 3]),
        ("N5_D5_partial", 29, [1, 5, 11, 17, 23]),
        ("N7_D5_dups", 29, [1, 5, 11, 17, 23, 5, 23]),
        ("N8_D8_default0", 53, [0, 1, 2, 13, 19, 25, 31, 51]),
        ("N8_tiny_default0", 100, [0, 0, 0, 1, 2, 3, 4, 5]),
        ("N7_nomatch", 1000, [1, 332, 499, 665, 995, 997, 999]),
        ("N11_mixed", 30, [0, 0, 10, 10, 10, 1, 28, 7, 7, 16, 13]),
    ]
    matrix_entries = 0
    for name, M_val, xs in equiv_cases:
        tr_idx = run_five_layer_counts(xs, M_val, stats=stats, use_direct_matrix=False)
        tr_mat = run_five_layer_counts(xs, M_val, stats=None, use_direct_matrix=True)
        assert tr_idx == tr_mat, f"Matrix vs indexed mismatch on {name}"
        verify_intermediate_invariants(xs, tr_idx, f"equiv:{name}")
        ob_r, ob_s = oracle_bruteforce_counts(xs, M_val)
        oc_r, oc_s = oracle_counter_counts(xs, M_val)
        assert tr_idx.out_reuse == ob_r == oc_r
        assert tr_idx.out_strict == ob_s == oc_s
        matrix_entries += len(xs)
    t_mat = time.perf_counter() - t0

    # ------------------------------------------------------------------
    # Phase 2: Permutation equivariance (position-free audit)
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    perm_rng = random.Random(999111)
    perm_trials = 0
    for name, M_val, xs in equiv_cases[1:]:
        base = run_five_layer_counts(xs, M_val, stats=None)
        n = len(xs)
        for _ in range(3):
            perm = list(range(n))
            perm_rng.shuffle(perm)
            xs_p = [xs[idx] for idx in perm]
            tr_p = run_five_layer_counts(xs_p, M_val, stats=None)
            assert tr_p.out_reuse == [base.out_reuse[idx] for idx in perm]
            assert tr_p.out_strict == [base.out_strict[idx] for idx in perm]
            assert tr_p.rank == [base.rank[idx] for idx in perm]
            assert tr_p.mult_l1 == [base.mult_l1[idx] for idx in perm]
            assert tr_p.own_copies_l4 == [base.own_copies_l4[idx] for idx in perm]
            assert tr_p.endpoints == base.endpoints
            assert tr_p.group_pops == base.group_pops
            perm_trials += 1
    t_perm = time.perf_counter() - t0

    # ------------------------------------------------------------------
    # Phase 3: Exhaustive tiny sweeps (ordered M^N + shuffled multisets)
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    exh_ordered_grids = [
        (1, (1, 2, 3, 4, 5)),
        (2, (1, 2, 3, 4, 5)),
        (3, (1, 2, 3, 4, 5)),
        (4, (1, 2, 3, 4)),
        (5, (2, 3)),
    ]
    exh_ordered_cases = 0
    exh_ordered_entries = 0
    exh_reuse_sum = 0
    exh_strict_sum = 0
    exh_sep_entries = 0

    for N_val, M_list in exh_ordered_grids:
        for M_val in M_list:
            for xs in itertools.product(range(M_val), repeat=N_val):
                tr = run_five_layer_counts(xs, M_val, stats=stats)
                ob_r, ob_s = oracle_bruteforce_counts(xs, M_val)
                oc_r, oc_s = oracle_counter_counts(xs, M_val)
                assert tr.out_reuse == ob_r == oc_r, f"Reuse fail N={N_val} M={M_val} xs={xs}"
                assert tr.out_strict == ob_s == oc_s, f"Strict fail N={N_val} M={M_val} xs={xs}"
                exh_ordered_cases += 1
                exh_ordered_entries += N_val
                exh_reuse_sum += sum(tr.out_reuse)
                exh_strict_sum += sum(tr.out_strict)
                exh_sep_entries += sum(1 for r, s in zip(tr.out_reuse, tr.out_strict) if r != s)

    exh_mset_grids = [(6, 5), (7, 4)]
    exh_mset_cases = 0
    exh_mset_entries = 0
    mset_rng = random.Random(424242)
    for N_val, M_val in exh_mset_grids:
        for comb in itertools.combinations_with_replacement(range(M_val), N_val):
            xs_list = list(comb)
            mset_rng.shuffle(xs_list)
            tr = run_five_layer_counts(xs_list, M_val, stats=stats)
            ob_r, ob_s = oracle_bruteforce_counts(xs_list, M_val)
            oc_r, oc_s = oracle_counter_counts(xs_list, M_val)
            assert tr.out_reuse == ob_r == oc_r
            assert tr.out_strict == ob_s == oc_s
            exh_mset_cases += 1
            exh_mset_entries += N_val
            exh_reuse_sum += sum(tr.out_reuse)
            exh_strict_sum += sum(tr.out_strict)
            exh_sep_entries += sum(1 for r, s in zip(tr.out_reuse, tr.out_strict) if r != s)
    t_exh = time.perf_counter() - t0

    # ------------------------------------------------------------------
    # Phase 4: Representative & Large-Scale Suite (up to N=64, M=N^4)
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    rep_cases = make_representative_cases()
    rep_lines: list[str] = []
    rep_entries = 0
    rep_bf_checked = 0
    rep_reuse_sum = 0
    rep_strict_sum = 0
    rep_sep_entries = 0

    for name, M_val, xs, H_ov, note in rep_cases:
        N_val = len(xs)
        tr = run_five_layer_counts(xs, M_val, H_override=H_ov, stats=stats)
        verify_intermediate_invariants(xs, tr, name)
        oc_r, oc_s = oracle_counter_counts(xs, M_val)
        assert tr.out_reuse == oc_r, f"Counter reuse mismatch on {name}"
        assert tr.out_strict == oc_s, f"Counter strict mismatch on {name}"

        tag = "counter"
        if N_val <= 32:
            ob_r, ob_s = oracle_bruteforce_counts(xs, M_val)
            assert tr.out_reuse == ob_r, f"Bruteforce reuse mismatch on {name}"
            assert tr.out_strict == ob_s, f"Bruteforce strict mismatch on {name}"
            tag = "counter+bf"
            rep_bf_checked += 1

        r_tot = sum(tr.out_reuse)
        s_tot = sum(tr.out_strict)
        sep = sum(1 for r, s in zip(tr.out_reuse, tr.out_strict) if r != s)
        rep_entries += N_val
        rep_reuse_sum += r_tot
        rep_strict_sum += s_tot
        rep_sep_entries += sep

        rep_lines.append(
            f"- {name}: N={N_val}, M={M_val}, L={tr.L}, A={tr.A}, H={tr.H}, "
            f"D={tr.D}, G={tr.G}, w={tr.w}, W={tr.W} | "
            f"sum_reuse={r_tot}, sum_strict={s_tot}, sep_rows={sep}, "
            f"miss_rt={tr.missing_routes_count}, def0={tr.default_fallbacks_count}, "
            f"emp_g={tr.empty_groups_count}, emp_s={tr.empty_slots_count} "
            f"[{tag}] | {note}"
        )
    t_rep = time.perf_counter() - t0

    # ------------------------------------------------------------------
    # Phase 5: Adverse Controls (Drop Face Tie-Break, Rank/Wrap Owner, Worker Dedup)
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    control_lines = run_adverse_controls()
    t_ctrl = time.perf_counter() - t0

    t_total = time.perf_counter() - t_start

    # Final structural coverage assertions (ensuring every requested regime was exercised).
    assert stats.missing_route_skips > 0
    assert stats.default_zero_fallbacks > 0
    assert stats.empty_group_checks > 0
    assert stats.empty_slot_checks > 0
    assert stats.own_copies_checks == stats.mean.entries
    assert stats.return_cells_checked == 2 * stats.mean.entries
    assert stats.min_ret_slack >= 0

    ms = stats.mean
    f_num, f_den = ms.max_fixed_mean_ratio
    b_num, b_den = ms.max_boundary_mean_ratio
    fs_num, fs_den = ms.max_fixed_scaled_err
    bs_num, bs_den = ms.max_boundary_scaled_err
    hr_num, hr_den = ms.max_hist_rem_ratio
    rr_num, rr_den = stats.max_ret_rem_ratio

    lines: list[str] = [
        "Five-layer position-free exact-counts 3-SUM check (work/check_block_counts.py)",
        "==============================================================================",
        "Status: PASS",
        (
            f"Elapsed: {t_total:.2f}s "
            f"(matrix_equiv={t_mat:.2f}s, perm={t_perm:.2f}s, exhaustive={t_exh:.2f}s, "
            f"representative={t_rep:.2f}s, adverse_controls={t_ctrl:.2f}s)"
        ),
        (
            f"Coverage: cases={ms.cases} (matrix_equiv={len(equiv_cases)}, "
            f"exhaustive={exh_ordered_cases + exh_mset_cases}, representative={len(rep_cases)}), "
            f"entries={ms.entries}, heads={ms.heads}, queries={ms.queries}, channels={ms.channels}"
        ),
        (
            f"Grid & tick weights: L=6*max(2,ceil(log2(max(N+1,M)))) in [{ms.min_L}, {ms.max_L}] "
            f"(S <= 2^{192 * ms.max_L}), c in [{ms.min_c}, {ms.max_c}], "
            f"pow2_c={ms.pow2_c_queries} (exact S%c==0: {ms.pow2_exact_weights}), "
            f"nonpow2_c={ms.nonpow2_c_queries} (S%c>0: {ms.nonpow2_rem_weights})"
        ),
        (
            "Error margins (exact int/Fraction across all 5 layers): "
            f"fixed |y-mu|/(1/4R) <= {cm.format_ratio_sci(f_num, f_den)} ({cm.format_bit_slack(f_num, f_den)} below 1), "
            f"boundary [T_min,T_max] |y-mu|/(1/4R) <= {cm.format_ratio_sci(b_num, b_den)} ({cm.format_bit_slack(b_num, b_den)} below 1)"
        ),
        (
            "Scaled rounding & decode margins: "
            f"fixed max |c*y-V| = {cm.format_ratio_sci(fs_num, fs_den)}, "
            f"boundary max |c*y-V| = {cm.format_ratio_sci(bs_num, bs_den)}; "
            f"L2 IntegerHistogram max rem/(N+1) = {hr_num}/{hr_den} (min slack N-rem = {ms.max_hist_rem_gap}); "
            f"L5 WeightedReturn max rem/(N^3+1) = {rr_num}/{rr_den} (min slack N^3-rem = {stats.min_ret_slack}, cells={stats.return_cells_checked})"
        ),
        (
            f"Deterministic tick recovery: all endpoints [T_min, T_max] matched fixed-grid across {ms.channels} channels"
        ),
        (
            f"Structural coverage: own_copies_verified={stats.own_copies_checks}, "
            f"missing_route_skips={stats.missing_route_skips}, "
            f"default_zero_fallbacks={stats.default_zero_fallbacks}, "
            f"empty_groups={stats.empty_group_checks}, "
            f"empty_slots={stats.empty_slot_checks}"
        ),
        (
            f"Direct O(N^2) matrix + real-softmax rational enclosure vs indexed: "
            f"{len(equiv_cases)} cases ({matrix_entries} entries) exact match"
        ),
        (
            f"Permutation equivariance (position-free audit): "
            f"{perm_trials} shuffled trials across {len(equiv_cases) - 1} cases exact match"
        ),
        "",
        "Exhaustive tiny sweeps (reuse & strict exact counts vs O(N^3) brute-force + Counter):",
        (
            f"- Ordered M^N grids (N=1,2,3 M<=5; N=4 M<=4; N=5 M<=3): "
            f"{exh_ordered_cases} cases, {exh_ordered_entries} entries"
        ),
        (
            f"- Shuffled multiset grids ((N,M) in {tuple(exh_mset_grids)}): "
            f"{exh_mset_cases} cases, {exh_mset_entries} entries"
        ),
        (
            f"- Exhaustive totals: {exh_ordered_cases + exh_mset_cases} cases, "
            f"{exh_ordered_entries + exh_mset_entries} entries "
            f"(sum_reuse={exh_reuse_sum}, sum_strict={exh_strict_sum}, sep_rows={exh_sep_entries})"
        ),
        "",
        (
            f"Representative suite ({len(rep_cases)} cases, {rep_bf_checked} also O(N^3) brute-force checked, "
            f"{rep_entries} entries, sum_reuse={rep_reuse_sum}, sum_strict={rep_strict_sum}, sep_rows={rep_sep_entries}):"
        ),
        *rep_lines,
        "",
        f"Adverse controls ({len(control_lines)} negative controls, all confirmed to fail oracle):",
        *control_lines,
    ]

    report = "\n".join(lines) + "\n"
    out_path = _WORK_DIR / "block_counts_results.txt"
    out_path.write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
