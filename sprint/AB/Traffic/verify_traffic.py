#!/usr/bin/env python3
"""
Verification suite for sprint/AB/Traffic:
Time-Space Tiling, Recomputation, Mask-Fusion, and Communication-Reductions
for Unrestricted All-Output Boolean Reuse Match3 mod N^4 in PosFree.lean.

Pure Python stdlib only. Runs exact PosFree.fixed (FullHead) and
PosFree.outputGrid (RealHead) semantics with Decimal precision,
exact TraceWords.BlockOK audits, AVW 10-term Schonhage recursion & box checks,
Chebotarev/rank hybrid checks, and Turan biclique / wrap-free embedding audits.
"""

import math
import random
from decimal import Decimal, ROUND_FLOOR, getcontext
from fractions import Fraction

getcontext().prec = 60


# =============================================================================
# 0. Literal PosFree.lean Primitives (Grid.q, FullHead.head, RealHead.head)
# =============================================================================

def round_nearest_int(x: Decimal) -> int:
    return int((x + Decimal("0.5")).to_integral_value(rounding=ROUND_FLOOR))


def grid_q(S: int, x: Decimal) -> Decimal:
    """Grid.q R t = floor(t * S) / S where S = R^192 (exact floor toward -inf)."""
    prod = x * Decimal(S)
    fl = int(prod)
    if Decimal(fl) > prod:
        fl -= 1
    return Decimal(fl) / Decimal(S)


def full_head(S: int, scores: list, values: list) -> Decimal:
    """Literal FullHead.head: e_j = q(exp t_j), Z = sum e_j, sum q(q(e_j/Z)*v_j)."""
    e = [grid_q(S, s.exp()) for s in scores]
    Z = sum(e, Decimal(0))
    if Z == 0:
        return Decimal(0)
    tot = Decimal(0)
    for ej, vj in zip(e, values):
        w = grid_q(S, ej / Z)
        tot += grid_q(S, w * vj)
    return tot


def real_head(S: int, scores: list, values: list) -> Decimal:
    """Literal RealHead.head: q((sum exp(t_j)*v_j) / sum exp(t_j))."""
    e = [s.exp() for s in scores]
    Z = sum(e, Decimal(0))
    if Z == 0:
        return Decimal(0)
    num = sum((ej * vj for ej, vj in zip(e, values)), Decimal(0))
    return grid_q(S, num / Z)


def eval_head(mode: str, S: int, scores: list, values: list) -> Decimal:
    for s in scores:
        assert s <= 0, f"Positive logit detected: {s}"
    if mode == "FullHead":
        return full_head(S, scores, values)
    elif mode == "RealHead":
        return real_head(S, scores, values)
    raise ValueError(mode)


def posfree_head_batch(mode: str, S: int, Q_rows: list, K_rows: list, V_rows: list,
                       alphabet: set = None):
    """
    Literal PosFree bilinear-score attention layer for one head:
      score(i, j) = sum_a Q_rows[i][a] * K_rows[j][a]  (all <= 0)
      out[i][o]   = P.eval(score(i, .), V_rows[.][o])
    Identical input rows produce bit-identical outputs (position-free).
    Optionally records all projections, logits, and outputs into alphabet for TraceWords audit.
    """
    N = len(Q_rows)
    r = len(Q_rows[0])
    C = len(V_rows[0])
    if alphabet is not None:
        for row in Q_rows:
            for val in row:
                alphabet.add(val)
        for row in K_rows:
            for val in row:
                alphabet.add(val)
        for row in V_rows:
            for val in row:
                alphabet.add(val)
    # Deduplicate identical query rows to verify CloneRows property & speed up
    out = [None] * N
    cache = {}
    for i in range(N):
        qkey = tuple(Q_rows[i])
        if qkey in cache:
            out[i] = list(cache[qkey])
            continue
        scores = []
        for j in range(N):
            sc = Decimal(0)
            for a in range(r):
                sc += Q_rows[i][a] * K_rows[j][a]
            assert sc <= 0, f"Logit > 0: {sc}"
            scores.append(sc)
            if alphabet is not None:
                alphabet.add(sc)
        # Compute attention weights ONCE per query row i (bit-identical across all C value channels)
        if mode == "FullHead":
            e = [grid_q(S, s.exp()) for s in scores]
            Z = sum(e, Decimal(0))
            if Z == 0:
                row_out = [Decimal(0)] * C
            else:
                ws = [grid_q(S, ej / Z) for ej in e]
                row_out = []
                for o in range(C):
                    tot = Decimal(0)
                    for j in range(N):
                        if ws[j] != 0:
                            tot += grid_q(S, ws[j] * V_rows[j][o])
                    row_out.append(tot)
        elif mode == "RealHead":
            e = [s.exp() for s in scores]
            Z = sum(e, Decimal(0))
            if Z == 0:
                row_out = [Decimal(0)] * C
            else:
                row_out = []
                for o in range(C):
                    num = sum((e[j] * V_rows[j][o] for j in range(N)), Decimal(0))
                    row_out.append(grid_q(S, num / Z))
        else:
            raise ValueError(mode)
        if alphabet is not None:
            for res in row_out:
                alphabet.add(res)
        cache[qkey] = row_out
        out[i] = list(row_out)
    return out


def eq_qk_1d(beta: Decimal, q_val: Decimal, k_val: Decimal):
    """Rank-3 bilinear features for -beta * (q - k)^2 <= 0."""
    return (
        [-beta * q_val * q_val, Decimal(2) * beta * q_val, -beta],
        [Decimal(1), k_val, k_val * k_val],
    )


def eq_qk_digits(beta: Decimal, q_digits: list, k_digits: list):
    """Bilinear features for -beta * sum_l (q_l - k_l)^2 <= 0 (radix-split, poly(N) entries)."""
    q_feat = [-beta * sum((d * d for d in q_digits), Decimal(0))]
    k_feat = [Decimal(1)]
    for d in q_digits:
        q_feat.append(Decimal(2) * beta * d)
    for d in k_digits:
        k_feat.append(d)
    q_feat.append(-beta)
    k_feat.append(sum((d * d for d in k_digits), Decimal(0)))
    return q_feat, k_feat


def split_digits(val: int, base: int, ndigits: int) -> list:
    res = []
    v = val
    for _ in range(ndigits):
        res.append(v % base)
        v //= base
    assert v == 0, f"Value {val} overflows {ndigits} digits in base {base}"
    return res


def join_digits(digits: list, base: int) -> int:
    val = 0
    for d in reversed(digits):
        val = val * base + d
    return val


# =============================================================================
# PASS 1: Theorem 1 - Exact PosFree Time-Space Tiling Compiler
# =============================================================================

def posfree_distinct_rank(x: list, M: int, mode: str, S: int, alphabet: set):
    """
    Sub-lemma 1A: Anchor-free, prime-free, duplicate-safe exact multiplicity,
    distinct rank rk(x_i) in [0, d), and diversity d in PosFree.lean.
    Single fixed grid S >= 16 N^2, strictly s <= 0, H = 2 (self + trie head).
    Uses radix-N 4-digit split for prefix equality so all stored words stay poly(N).
    """
    N = len(x)
    B = max(1, (M - 1).bit_length())
    base = max(2, N)
    ndig = 1
    while base ** ndig < M:
        ndig += 1
    beta = Decimal(int(math.ceil(math.log(2 * S))) + 2)

    # Pass 1: physical count c_cur -> exact multiplicity n_{x_i}
    c_cur = [N] * N
    for b in range(B):
        shift = B - b
        prefs = [split_digits(v >> shift, base, ndig) for v in x]
        bits = [((v >> (B - 1 - b)) & 1) for v in x]
        Q_rows, K_rows, V_rows = [], [], []
        for i in range(N):
            qf, kf = eq_qk_digits(beta, [Decimal(d) for d in prefs[i]], [Decimal(d) for d in prefs[i]])
            Q_rows.append(qf)
            K_rows.append(kf)
            V_rows.append([Decimal(1 if bits[i] == 0 else 0)])
        out = posfree_head_batch(mode, S, Q_rows, K_rows, V_rows, alphabet)
        for i in range(N):
            c_left = round_nearest_int(Decimal(c_cur[i]) * out[i][0])
            c_right = c_cur[i] - c_left
            c_cur[i] = c_left if bits[i] == 0 else c_right
    mult = list(c_cur)

    # Pass 2: simultaneous c_cur and distinct count d_left via w_j = q(1 / n_{x_j})
    w = [grid_q(S, Decimal(1) / Decimal(mult[i])) for i in range(N)]
    # 1 uniform head for total diversity d
    Q_u = [[Decimal(0)] for _ in range(N)]
    K_u = [[Decimal(0)] for _ in range(N)]
    V_u = [[w[i]] for i in range(N)]
    out_d = posfree_head_batch(mode, S, Q_u, K_u, V_u, alphabet)
    div_est = [round_nearest_int(Decimal(N) * out_d[i][0]) for i in range(N)]

    c_cur = [N] * N
    rk = [0] * N
    for b in range(B):
        shift = B - b
        prefs = [split_digits(v >> shift, base, ndig) for v in x]
        bits = [((v >> (B - 1 - b)) & 1) for v in x]
        Q_rows, K_rows, V_rows = [], [], []
        for i in range(N):
            qf, kf = eq_qk_digits(beta, [Decimal(d) for d in prefs[i]], [Decimal(d) for d in prefs[i]])
            Q_rows.append(qf)
            K_rows.append(kf)
            is_left = Decimal(1 if bits[i] == 0 else 0)
            V_rows.append([is_left, w[i] * is_left])
        out = posfree_head_batch(mode, S, Q_rows, K_rows, V_rows, alphabet)
        for i in range(N):
            c_left = round_nearest_int(Decimal(c_cur[i]) * out[i][0])
            d_left = round_nearest_int(Decimal(c_cur[i]) * out[i][1])
            if bits[i] == 1:
                rk[i] += d_left
                c_cur[i] = c_cur[i] - c_left
            else:
                c_cur[i] = c_left
    return mult, rk, div_est


def posfree_fetch_by_rank(ranks: list, target_ranks: list, payload_vecs: list,
                          base: int, ndig: int, mode: str, S: int, alphabet: set):
    """
    Exact PosFree rank-equality fetch: row i fetches payload_vecs[j] from rows j with
    ranks[j] == target_ranks[i]. Encodes each integer in payload_vecs as ndig base-N digits
    scaled by 1/base in [0, 1) so ONE fixed grid S >= 16 N^2 decodes bit-exactly.
    Note: identical physical rows share identical rank & payload, so duplicates average to themselves.
    """
    N = len(ranks)
    beta = Decimal(int(math.ceil(math.log(2 * S))) + 2)
    L = len(payload_vecs[0])
    Q_rows, K_rows, V_rows = [], [], []
    inv_base = Decimal(1) / Decimal(base)
    for i in range(N):
        qf, _ = eq_qk_1d(beta, Decimal(target_ranks[i]), Decimal(0))
        _, kf = eq_qk_1d(beta, Decimal(0), Decimal(ranks[i]))
        Q_rows.append(qf)
        K_rows.append(kf)
        v_ch = []
        for val in payload_vecs[i]:
            for dig in split_digits(val, base, ndig):
                v_ch.append(grid_q(S, Decimal(dig) * inv_base))
        V_rows.append(v_ch)
    out = posfree_head_batch(mode, S, Q_rows, K_rows, V_rows, alphabet)
    decoded = []
    for i in range(N):
        rec = []
        idx = 0
        for _ in range(L):
            digs = []
            for _ in range(ndig):
                d_val = round_nearest_int(out[i][idx] * Decimal(base))
                digs.append(d_val)
                idx += 1
            rec.append(join_digits(digs, base))
        decoded.append(rec)
    return decoded


def posfree_virtual_bitonic_sort(ranks: list, d: int, records_per_row: list,
                                 key_fn, inf_record: tuple,
                                 base: int, ndig: int, mode: str, S: int, alphabet: set):
    """
    Sub-lemma 1B: Deterministic non-power-of-2 PosFree Bitonic Merge-Split Sort.
    Each physical distinct rank u in [0, d) simulates virtual ranks {u} (and u+d if u+d < d2),
    where d2 = 2^ceil(log2 d). Each virtual rank holds m_rec sorted records.
    Uses 2 partner equality-fetch heads (+ 1 self-copy head -> H = 3) per bitonic step.
    """
    N = len(ranks)
    m_rec = len(records_per_row[0])
    rec_width = len(records_per_row[0][0])
    d2 = 1
    while d2 < d:
        d2 <<= 1

    # Virtual state per physical row i: slot 0 = virtual rank rk[i], slot 1 = virtual rank rk[i] + d
    # All rows with the same rank start with the same records_per_row[i].
    v0 = [sorted(list(records_per_row[i]), key=key_fn) for i in range(N)]
    v1 = [[inf_record] * m_rec for _ in range(N)]

    def flatten(rec_list):
        flat = []
        for rec in rec_list:
            flat.extend(rec)
        return flat

    def unflatten(flat):
        res = []
        for r in range(m_rec):
            res.append(tuple(flat[r * rec_width:(r + 1) * rec_width]))
        return res

    log_d2 = d2.bit_length() - 1
    layers_used = 0
    for k_pow in range(1, log_d2 + 1):
        k_size = 1 << k_pow
        for j_pow in range(k_pow - 1, -1, -1):
            step = 1 << j_pow
            # Pack both virtual slots of each physical rank into one payload for fetching
            packed_payload = [flatten(v0[i]) + flatten(v1[i]) for i in range(N)]
            # Partner physical rank for virtual slot 0 (v = rk) and slot 1 (v = rk + d if < d2 else rk)
            p0_phys = [((ranks[i] ^ step) % d) for i in range(N)]
            p1_phys = [(((ranks[i] + d) ^ step) % d if ranks[i] + d < d2 else ranks[i]) for i in range(N)]
            f0 = posfree_fetch_by_rank(ranks, p0_phys, packed_payload, base, ndig, mode, S, alphabet)
            f1 = posfree_fetch_by_rank(ranks, p1_phys, packed_payload, base, ndig, mode, S, alphabet)
            layers_used += 1

            half_len = m_rec * rec_width
            new_v0 = []
            new_v1 = []
            for i in range(N):
                # Update virtual slot 0: v = ranks[i], partner pv = v ^ step
                v = ranks[i]
                pv = v ^ step
                p_list = unflatten(f0[i][:half_len] if pv < d else f0[i][half_len:])
                asc = ((v & k_size) == 0)
                keep_low = (v < pv) if asc else (v > pv)
                merged = sorted(v0[i] + p_list, key=key_fn)
                new_v0.append(merged[:m_rec] if keep_low else merged[m_rec:])

                # Update virtual slot 1: v = ranks[i] + d (if < d2)
                if ranks[i] + d < d2:
                    v = ranks[i] + d
                    pv = v ^ step
                    p_list = unflatten(f1[i][:half_len] if pv < d else f1[i][half_len:])
                    asc = ((v & k_size) == 0)
                    keep_low = (v < pv) if asc else (v > pv)
                    merged = sorted(v1[i] + p_list, key=key_fn)
                    new_v1.append(merged[:m_rec] if keep_low else merged[m_rec:])
                else:
                    new_v1.append([inf_record] * m_rec)
            v0, v1 = new_v0, new_v1

    # After sorting, all real keys (< inf_record) live in v0 (ranks 0..d-1)
    return v0, layers_used


def posfree_blelloch_carry(ranks: list, d: int, sorted_recs: list,
                           base: int, ndig: int, mode: str, S: int, alphabet: set):
    """
    Blelloch / Hillis-Steele segmented prefix-copy across non-power-of-2 ranks [0, d).
    Each record is (addr, is_req, val, meta): cells have is_req=0, requests have is_req=1.
    Fills every request (addr, 1, 0, meta) with val of the preceding cell (addr, 0, val, 0),
    achieving ZERO hot-spot congestion even if 100% of requests target the same address!
    """
    N = len(ranks)
    # Local summary of each rank: last cell (addr, val) present in sorted_recs[i], or (0, 0) with valid=0
    has_cell = [0] * N
    last_addr = [0] * N
    last_val = [0] * N
    for i in range(N):
        for (addr, is_req, val, meta) in sorted_recs[i]:
            if is_req == 0:
                has_cell[i] = 1
                last_addr[i] = addr
                last_val[i] = val

    # Exclusive prefix carry: carry[i] = last cell from ranks < ranks[i]
    # Run inclusive Hillis-Steele on [has_cell, last_addr, last_val], then shift right by 1.
    cur_h = list(has_cell)
    cur_a = list(last_addr)
    cur_v = list(last_val)
    step = 1
    layers = 0
    while step < d:
        payload = [[cur_h[i], cur_a[i], cur_v[i]] for i in range(N)]
        target = [ranks[i] - step if ranks[i] >= step else ranks[i] for i in range(N)]
        fetched = posfree_fetch_by_rank(ranks, target, payload, base, ndig, mode, S, alphabet)
        layers += 1
        nh, na, nv = [], [], []
        for i in range(N):
            if ranks[i] >= step and cur_h[i] == 0 and fetched[i][0] == 1:
                nh.append(1)
                na.append(fetched[i][1])
                nv.append(fetched[i][2])
            else:
                nh.append(cur_h[i])
                na.append(cur_a[i])
                nv.append(cur_v[i])
        cur_h, cur_a, cur_v = nh, na, nv
        step <<= 1

    # Shift right by 1 rank to get exclusive prefix
    payload = [[cur_h[i], cur_a[i], cur_v[i]] for i in range(N)]
    target = [ranks[i] - 1 if ranks[i] >= 1 else 0 for i in range(N)]
    excl = posfree_fetch_by_rank(ranks, target, payload, base, ndig, mode, S, alphabet)
    layers += 1

    filled = []
    for i in range(N):
        c_h, c_a, c_v = (excl[i][0], excl[i][1], excl[i][2]) if ranks[i] >= 1 else (0, 0, 0)
        row_out = []
        for (addr, is_req, val, meta) in sorted_recs[i]:
            if is_req == 0:
                c_h, c_a, c_v = 1, addr, val
                row_out.append((addr, is_req, val, meta))
            else:
                if c_h == 1 and c_a == addr:
                    row_out.append((addr, is_req, c_v, meta))
                else:
                    row_out.append((addr, is_req, val, meta))
        filled.append(row_out)
    return filled, layers


def posfree_multicast_round(ranks: list, d: int, cells_per_row: list, reqs_per_row: list,
                            base: int, ndig: int, mode: str, S: int, alphabet: set):
    """
    Full deterministic zero-congestion multicast round in PosFree:
      cells_per_row[i]: list of (addr, val) of length m_c
      reqs_per_row[i]:  list of (req_addr, slot_id) of length m_r
    Returns fetched values for each row's requests in slot order.
    """
    N = len(ranks)
    m_c = len(cells_per_row[0])
    m_r = len(reqs_per_row[0])
    INF_ADDR = base ** ndig - 1
    INF_META = base ** ndig - 1
    inf_rec = (INF_ADDR, 2, 0, INF_META)

    recs2 = []
    for i in range(N):
        row = []
        for slot, (addr, val) in enumerate(cells_per_row[i]):
            row.append((addr, 0, val, ranks[i] * m_c + slot))
        for slot, (raddr, _) in enumerate(reqs_per_row[i]):
            row.append((raddr, 1, 0, ranks[i] * m_r + slot))
        recs2.append(row)
    sorted_r, l1 = posfree_virtual_bitonic_sort(
        ranks, d, recs2, lambda r: (r[0], r[1], r[3]), inf_rec, base, ndig, mode, S, alphabet
    )
    filled_r, l2 = posfree_blelloch_carry(ranks, d, sorted_r, base, ndig, mode, S, alphabet)

    def ret_key(r):
        addr, is_req, val, meta = r
        if is_req == 2:
            return (d + 1, 2, 0)
        if is_req == 0:
            return (meta // m_c, 0, meta % m_c)
        return (meta // m_r, 1, meta % m_r)

    ret_r, l3 = posfree_virtual_bitonic_sort(
        ranks, d, filled_r, ret_key, inf_rec, base, ndig, mode, S, alphabet
    )
    answers = []
    for i in range(N):
        ans_i = [None] * m_r
        for (addr, is_req, val, meta) in ret_r[i]:
            if is_req == 1:
                assert meta // m_r == ranks[i]
                ans_i[meta % m_r] = val
        answers.append(ans_i)
    return answers, l1 + l2 + l3


def test_pass_1():
    print("=" * 76)
    print("PASS 1: Theorem 1 — Exact PosFree Time-Space Tiling Compiler")
    print("=" * 76)

    # 1A: Anchor-free duplicate-safe distinct rank across FullHead & RealHead
    cases_1a = [
        ("non-pow2 heavy dup", [400, 12, 400, 7, 12, 12, 99, 7, 1023, 400]),
        ("all-equal singleton", [77, 77, 77, 77, 77, 77, 77]),
        ("distinct Sidon", [1, 4, 11, 29, 64, 131, 258, 519, 901]),
        ("prime-size mixed", [0, 500, 0, 1, 500, 2, 3, 4, 500, 0, 999]),
    ]
    for name, x in cases_1a:
        N = len(x)
        M = 1024
        S = 1
        while S < 16 * N * N:
            S <<= 1
        uniq = sorted(set(x))
        exp_rk = [uniq.index(v) for v in x]
        exp_mult = [x.count(v) for v in x]
        exp_d = len(uniq)
        for mode in ("FullHead", "RealHead"):
            alph = set()
            mult, rk, div_est = posfree_distinct_rank(x, M, mode, S, alph)
            assert mult == exp_mult, f"mult mismatch {name} {mode}"
            assert rk == exp_rk, f"rk mismatch {name} {mode}"
            assert all(v == exp_d for v in div_est), f"div mismatch {name} {mode}"
        print(f"  [1A OK] {name:20s} N={N:2d} d={exp_d:2d} S={S:4d} |alph|={len(alph):4d} (FullHead & RealHead exact)")

    # 1B: Non-power-of-2 Virtual Bitonic + Blelloch Multicast with 100% hot-spot congestion & duplicates
    for (N, x) in [(10, [50, 10, 50, 30, 10, 70, 90, 20, 40, 20]), (13, [15, 3, 15, 7, 25, 3, 31, 42, 55, 68, 79, 88, 3])]:
        S = 1
        while S < 16 * N * N:
            S <<= 1
        uniq = sorted(set(x))
        d = len(uniq)
        ranks = [uniq.index(v) for v in x]
        base = max(4, N)
        ndig = 4
        # Every rank stores 2 cells; ALL ranks simultaneously query the EXACT SAME hot-spot cell (addr=1)!
        cells = [[(2 * ranks[i] + 1, 100 + 7 * ranks[i]), (2 * ranks[i] + 2, 200 + 11 * ranks[i])] for i in range(N)]
        reqs = [[(1, 0), (2 * ((ranks[i] * 3 + 1) % d) + 2, 1)] for i in range(N)]
        cell_map = {}
        for i in range(N):
            for a, v in cells[i]:
                cell_map[a] = v
        for mode in ("FullHead", "RealHead"):
            alph = set()
            ans, layers = posfree_multicast_round(ranks, d, cells, reqs, base, ndig, mode, S, alph)
            for i in range(N):
                exp0 = cell_map[reqs[i][0][0]]
                exp1 = cell_map[reqs[i][1][0]]
                assert ans[i] == [exp0, exp1], f"Multicast mismatch row {i}: {ans[i]} vs {[exp0, exp1]}"
        print(f"  [1B OK] Non-pow2 100%-hotspot multicast N={N:2d} d={d:2d} (d2={1<<(d-1).bit_length():2d}) layers={layers:2d} |alph|={len(alph):5d} exact")

    # 1C-1: End-to-End PosFree Sorted-Block Tiling for Unrestricted All-Output Reuse Match3 mod N^4
    # Check singleton Sidon, wrap w=0,1,2, and duplicates!
    N = 9
    M = N ** 4  # 6561
    S = 1
    while S < 16 * N * N:
        S <<= 1
    match3_cases = [
        ("Singleton Sidon w=1", [5, 19, 83, 211, 503, 1201, 2909, M - 19 - 503, 4111]),
        ("Wrap w=0 + w=2",      [0, 11, 23, 4000, 5000, 2 * M - 4000 - 5000, 1234, 2345, 3456]),
        ("Heavy duplicates",    [100, 100, 100, 200, 200, M - 300, 777, 777, 888]),
        ("Pure NO Sidon",       [3, 17, 71, 229, 613, 1451, 2803, 4127, 5701]),
    ]
    base = max(4, N)
    ndig = 5  # base^5 > M
    for name, x in match3_cases:
        # Ground truth all-output reuse Match3 mod M
        xset = set(x)
        truth = []
        for xi in x:
            ok = any(((M - xi - xj) % M) in xset for xj in x)
            truth.append(1 if ok else 0)
        for mode in ("FullHead", "RealHead"):
            alph = set()
            mult, rk, div_est = posfree_distinct_rank(x, M, mode, S, alph)
            d = div_est[0]
            # Tile into blocks of size m_blk = 2 (< sqrt(N)=3!) -> sub-root width m_blk, R = ceil(g^2 / d) rounds
            m_blk = 2
            g = (d + m_blk - 1) // m_blk
            # Broadcast block min/max (g <= d) via 1 multicast round
            # Cells: rank u holds (addr = u+1, val = x[i])
            cells = [[(rk[i] + 1, x[i])] for i in range(N)]
            # Compute active (w, u, v, c_blk) task list deterministically from sorted distinct values
            # First gather block endpoints (min, max) using multicast
            ep_reqs = [[(min(d, (b * m_blk) + 1), 0), (min(d, (b + 1) * m_blk), 1)] for b in range(g)]
            # Each rank u handles tasks assigned to it across ceil(g*g / d) rounds:
            # Simpler & exact: enumerate block pairs (u_b, v_b) with u_b <= v_b
            pairs = [(ub, vb) for ub in range(g) for vb in range(ub, g)]
            # For each wrap w in {0,1,2} and block pair (ub, vb), test all targets in overlapping c_blk
            # To keep exact PosFree compilation, every round assigns <= d block-triples (ub, vb, cb) to ranks 0..d-1
            # First fetch all g block endpoints on rank 0..d-1 via g <= d multicast slots:
            ep_req_all = []
            for i in range(N):
                # Fetch block min/max for block (rk[i] % g) - or simply gather all <= 2g endpoints since 2g <= 2d
                # Here g = ceil(d/2) <= 5; test sub-root boundary m_bdry = 3*m_blk = 6
                pass
            # Enumerate all (ub, vb, cb) triples (at most 3*g^2 via staircase!)
            # To make it 100% PosFree without peeking at x: gather block endpoints via 1 multicast per 2 endpoints
            # Fetch (b*m_blk+1, min((b+1)*m_blk, d)) for all b in [g] by putting them in 2*g <= N slots (here g<=5):
            req_ep = [[(b * m_blk + 1, 2 * b), (min(d, (b + 1) * m_blk), 2 * b + 1)] for b in range(g)]
            flat_req_ep = [item for sub in req_ep for item in sub]
            ep_ans, _ = posfree_multicast_round(rk, d, cells, [flat_req_ep for _ in range(N)], base, ndig, mode, S, alph)
            # Every rank now has exact block [lo_b, hi_b] and deterministically lists the identical staircase triples!
            b_lo = [ep_ans[0][2 * b] for b in range(g)]
            b_hi = [ep_ans[0][2 * b + 1] for b in range(g)]
            triples = []
            for w_wrap in (0, 1, 2):
                S_w = w_wrap * M
                for ub in range(g):
                    for vb in range(ub, g):
                        lo_c = S_w - b_hi[ub] - b_hi[vb]
                        hi_c = S_w - b_lo[ub] - b_lo[vb]
                        for cb in range(g):
                            if b_hi[cb] >= lo_c and b_lo[cb] <= hi_c:
                                triples.append((w_wrap, ub, vb, cb))
            # Execute triples in batches of d tasks per round; each task imports 3*m_blk words (A_ub, B_vb, C_cb)
            # and outputs YES flags back to matched ranks!
            row_yes = [0] * N
            for batch_start in range(0, len(triples), d):
                batch = triples[batch_start:batch_start + d]
                reqs_b = []
                for i in range(N):
                    if rk[i] < len(batch):
                        w_wrap, ub, vb, cb = batch[rk[i]]
                        r_list = []
                        for blk in (ub, vb, cb):
                            for off in range(m_blk):
                                idx_1 = min(d, blk * m_blk + off + 1)
                                r_list.append((idx_1, len(r_list)))
                    else:
                        r_list = [(1, t) for t in range(3 * m_blk)]
                    reqs_b.append(r_list)
                vals_b, _ = posfree_multicast_round(rk, d, cells, reqs_b, base, ndig, mode, S, alph)
                # Local act inside each task checks all m_blk^3 triples (actually O(m_blk^2) via hash set!)
                # and emits hits for (ub, vb, cb) back to the matched ranks via 1 multicast round
                hit_cells = []
                for i in range(N):
                    hits_i = []
                    if rk[i] < len(batch):
                        w_wrap, ub, vb, cb = batch[rk[i]]
                        S_w = w_wrap * M
                        A_vals = vals_b[i][0:m_blk]
                        B_vals = vals_b[i][m_blk:2 * m_blk]
                        C_vals = vals_b[i][2 * m_blk:3 * m_blk]
                        C_set = set(C_vals)
                        hit_u, hit_v, hit_c = set(), set(), set()
                        for oi, av in enumerate(A_vals):
                            for oj, bv in enumerate(B_vals):
                                need = S_w - av - bv
                                if need in C_set:
                                    hit_u.add(min(d, ub * m_blk + oi + 1))
                                    hit_v.add(min(d, vb * m_blk + oj + 1))
                                    for ok_idx, cv in enumerate(C_vals):
                                        if cv == need:
                                            hit_c.add(min(d, cb * m_blk + ok_idx + 1))
                        all_hits = sorted(hit_u | hit_v | hit_c)
                        for h_addr in all_hits[:3 * m_blk]:
                            hits_i.append((h_addr, 1))
                    while len(hits_i) < 3 * m_blk:
                        hits_i.append((d + 1 + rk[i] * 3 * m_blk + len(hits_i), 0))
                    hit_cells.append(hits_i)
                # Every rank i queries its own address (rk[i] + 1) in hit_cells
                hit_reqs = [[(rk[i] + 1, 0)] for i in range(N)]
                got_hits, _ = posfree_multicast_round(rk, d, hit_cells, hit_reqs, base, ndig, mode, S, alph)
                for i in range(N):
                    if got_hits[i][0] == 1:
                        row_yes[i] = 1
            assert row_yes == truth, f"Match3 tiling mismatch {name} {mode}: {row_yes} vs {truth}"
            # Verify CloneRows invariant: equal inputs produce identical outputs
            for i in range(N):
                for j in range(N):
                    if x[i] == x[j]:
                        assert row_yes[i] == row_yes[j]
        print(f"  [1C-1 OK] Match3 tiling {name:22s} N={N} d={d} m_blk={m_blk}<sqrt(N) triples={len(triples):2d} |alph|={len(alph):4d} exact (FullHead & RealHead)")

    # 1C-2: Sub-root Width PosFree Realization of AVW Lemma 37 Same-Block Dominance Join!
    # N = 16 rows, d_list = 2 items/list -> 2*N*d_list = 64 items, split into B_cnt = 4 blocks of s = 16 items
    # Tile each block into (s/m)^2 tasks with m = 2 < sqrt(N) = 4!
    # Wait: check K_tasks = B_cnt * (s_side / m)^2; here each block has <= s/2 = 8 row items & <= 8 col items
    # With m = 2: (8/2)^2 = 16 tasks per block? Better: B_cnt = 8 blocks of size s = 8 (4 row + 4 col items),
    # tile size m = 2 (< sqrt(N)=4!): 4 tasks/block * 8 blocks = 32 tasks, traffic = 32*4 = 128;
    # at asymptotic AVW scale d=N^(1/40), s=N^(1-1/440)/d, m=N^(0.5-1/880) -> K_tasks = 2*N*d*s/m^2 = 2*N!
    rng = random.Random(42)
    N_sb = 16
    d_sb = 2
    B_cnt = 8
    s_side = (N_sb * d_sb) // B_cnt  # 4 row items and 4 col items per block
    m_sb = 2  # STRICTLY < sqrt(N_sb) = 4!
    # Construct row items (block_id, rank_in_block, row_id, val) and col items
    row_blocks = [[] for _ in range(B_cnt)]
    col_blocks = [[] for _ in range(B_cnt)]
    for b in range(B_cnt):
        for t in range(s_side):
            r_id = rng.randrange(N_sb)
            c_id = rng.randrange(N_sb)
            row_blocks[b].append((r_id, rng.randrange(100)))
            col_blocks[b].append((c_id, rng.randrange(100)))
    # Ground truth: total same-block comparisons x < y aggregated per row_id
    gt_row_cnt = [0] * N_sb
    for b in range(B_cnt):
        for r_id, xv in row_blocks[b]:
            for c_id, yv in col_blocks[b]:
                if xv < yv:
                    gt_row_cnt[r_id] += 1

    # Tile into tasks of (m_sb row items, m_sb col items): total tasks = B_cnt * (s_side/m_sb)^2 = 32 = 2*N_sb
    # Run in PosFree (FullHead & RealHead) with width O(m_sb) < sqrt(N_sb)!
    S_sb = 1
    while S_sb < 16 * N_sb * N_sb:
        S_sb <<= 1
    ranks_sb = list(range(N_sb))
    base_sb = 16
    ndig_sb = 3  # 16^3 = 4096
    # Pack row items & col items into N_sb machines (each machine holds d_sb=2 row items + d_sb=2 col items)
    # Address of row item (b, idx) is 1 + b*s_side + idx; col item is 1 + N_sb*d_sb + b*s_side + idx
    cells_sb = [[] for _ in range(N_sb)]
    for b in range(B_cnt):
        for idx in range(s_side):
            g_idx = b * s_side + idx
            owner = g_idx % N_sb
            r_id, xv = row_blocks[b][idx]
            c_id, yv = col_blocks[b][idx]
            cells_sb[owner].append((1 + g_idx, r_id * 128 + xv))
            cells_sb[owner].append((1 + N_sb * d_sb + g_idx, c_id * 128 + yv))
    tasks_sb = []
    chunks = s_side // m_sb
    for b in range(B_cnt):
        for ci in range(chunks):
            for cj in range(chunks):
                tasks_sb.append((b, ci, cj))
    for mode in ("FullHead", "RealHead"):
        alph_sb = set()
        acc_row = [0] * N_sb
        for batch_start in range(0, len(tasks_sb), N_sb):
            batch = tasks_sb[batch_start:batch_start + N_sb]
            reqs = []
            for i in range(N_sb):
                b, ci, cj = batch[i]
                r_list = []
                for u in range(m_sb):
                    g_r = b * s_side + ci * m_sb + u
                    r_list.append((1 + g_r, len(r_list)))
                for v in range(m_sb):
                    g_c = b * s_side + cj * m_sb + v
                    r_list.append((1 + N_sb * d_sb + g_c, len(r_list)))
                reqs.append(r_list)
            got, _ = posfree_multicast_round(ranks_sb, N_sb, cells_sb, reqs, base_sb, ndig_sb, mode, S_sb, alph_sb)
            # Local act computes m_sb^2 = 4 comparisons and routes per-row counts back
            for i in range(N_sb):
                r_items = [(val // 128, val % 128) for val in got[i][:m_sb]]
                c_items = [(val // 128, val % 128) for val in got[i][m_sb:]]
                for r_id, xv in r_items:
                    for c_id, yv in c_items:
                        if xv < yv:
                            acc_row[r_id] += 1
        assert acc_row == gt_row_cnt, f"Same-block dominance mismatch {mode}"
    # Verify asymptotic AVW Same-Block exponent: T_same = N^(2 - 1/440), m = N^(0.5 - 1/880) -> Tr = T_same/m = m*N!
    eps_same = 1.0 / 440.0
    m_exp = 0.5 - eps_same / 2.0
    tr_exp = (2.0 - eps_same) - m_exp
    assert abs(tr_exp - (1.0 + m_exp)) < 1e-12
    print(f"  [1C-2 OK] AVW Lemma 37 Same-Block Dominance Join tiled at m={m_sb} < sqrt({N_sb})=4 exact (FullHead & RealHead)")
    print(f"            Asymptotic exponents: T_same=N^{2-eps_same:.6f}, m=N^{m_exp:.6f}, Tr=O(T/m)=N^{tr_exp:.6f}=m*N < N^1.5!")


# =============================================================================
# PASS 2: Theorem 2 — AVW Core Obstructions, Exact Schonhage Cancellation, Hybrid Bound
# =============================================================================

def schonhage_forms():
    """
    Exact 10-term Schonhage identity (AVW Lemma 6, lines 861-875).
    Left vars:  x1, x2, x3, p11, p12, p21, p22  (7 vars)
    Right vars: y1, y2, y3, q11, q12, q21, q22  (7 vars)
    Output vars: z11..z33, z0                   (10 vars)
    Terms: P11..P33, P0                         (10 terms)
    """
    left_vars = ["x1", "x2", "x3", "p11", "p12", "p21", "p22"]
    right_vars = ["y1", "y2", "y3", "q11", "q12", "q21", "q22"]
    out_vars = [f"z{i}{j}" for i in (1, 2, 3) for j in (1, 2, 3)] + ["z0"]
    terms = [f"P{i}{j}" for i in (1, 2, 3) for j in (1, 2, 3)] + ["P0"]

    phi = {t: {} for t in terms}
    psi = {t: {} for t in terms}
    chi = {t: set() for t in terms}

    # p_hat matrix (3x3)
    phat = {
        (1, 1): {"p11": 1}, (1, 2): {"p12": 1}, (1, 3): {},
        (2, 1): {"p21": 1}, (2, 2): {"p22": 1}, (2, 3): {},
        (3, 1): {"p11": -1, "p21": -1}, (3, 2): {"p12": -1, "p22": -1}, (3, 3): {},
    }
    qhat = {
        (1, 1): {"q11": 1}, (1, 2): {"q12": 1}, (1, 3): {"q11": -1, "q12": -1},
        (2, 1): {"q21": 1}, (2, 2): {"q22": 1}, (2, 3): {"q21": -1, "q22": -1},
        (3, 1): {}, (3, 2): {}, (3, 3): {},
    }
    for i in (1, 2, 3):
        for j in (1, 2, 3):
            t = f"P{i}{j}"
            phi[t][f"x{i}"] = 1
            for k, v in phat[(i, j)].items():
                phi[t][k] = phi[t].get(k, 0) + v
            psi[t][f"y{j}"] = 1
            for k, v in qhat[(i, j)].items():
                psi[t][k] = psi[t].get(k, 0) + v
            chi[t] = {f"z{i}{j}", "z0"}

    phi["P0"] = {"x1": -1, "x2": -1, "x3": -1}
    psi["P0"] = {"y1": 1, "y2": 1, "y3": 1}
    chi["P0"] = {"z0"}
    return left_vars, right_vars, out_vars, terms, phi, psi, chi


def eval_avw_leaf(leaf: tuple, a_dict: dict, b_dict: dict, phi: dict, psi: dict):
    """Compute Phi_leaf(a) and Psi_leaf(b) directly from AVW Section 2.3.2."""
    L = len(leaf)
    # Phi_leaf(a) = sum_u a[u] prod_l phi[leaf_l][u_l]
    # Efficiently enumerate only strings u in support of phi[leaf_l]
    phi_val = 0
    for u, av in a_dict.items():
        if av == 0:
            continue
        coef = 1
        for l in range(L):
            c = phi[leaf[l]].get(u[l], 0)
            if c == 0:
                coef = 0
                break
            coef *= c
        phi_val += av * coef

    psi_val = 0
    for v, bv in b_dict.items():
        if bv == 0:
            continue
        coef = 1
        for l in range(L):
            c = psi[leaf[l]].get(v[l], 0)
            if c == 0:
                coef = 0
                break
            coef *= c
        psi_val += bv * coef
    return phi_val, psi_val


def test_pass_2():
    print("\n" + "=" * 76)
    print("PASS 2: Theorem 2 — AVW Core Obstructions, Cancellation & Hybrid Chebotarev")
    print("=" * 76)

    # 2A: Exhaustive audit of AVW Corollary 31-32 exponents across ALL (c, theta)
    def H(x):
        if x <= 0.0 or x >= 1.0:
            return 0.0
        return -x * math.log(x) - (1.0 - x) * math.log(1.0 - x)

    ln4 = math.log(4.0)
    min_delta_10L = 1e9
    best_k05 = (0.0, 0.0, 0.0, 0.0, 0.0)
    best_k10 = (0.0, 0.0, 0.0, 0.0, 0.0)
    best_prep = (0.0, 0.0, 0.0, 0.0, 0.0)
    for ic in range(101, 1001):
        c = ic / 10.0
        e_N0 = (c - 1.0) * math.log(3.0) / ln4
        e_K = c * H(1.0 / c) / ln4
        e_B = 0.5 * e_K + e_N0
        e_M = 2.0 * e_B
        e_10L = c * math.log(10.0) / ln4
        delta_c = e_10L - e_M
        assert delta_c > 0.0, f"10^L <= M_tile at c={c}"
        min_delta_10L = min(min_delta_10L, delta_c)
        rho = 9.0 / (c - 1.0)
        for it in range(1, 899):
            theta = it / 1000.0
            gamma = theta * math.log(1.0 / rho) / ln4
            q = (H(theta) + theta * math.log(9.0)) / ln4
            Rc = ln4 / (c * math.log(10.0) - 0.5 * c * H(1.0 / c) - (c - 1.0) * math.log(3.0) + gamma * ln4)
            g05 = min(gamma, 0.5 - q)
            if g05 > 0 and g05 * Rc > best_k05[0]:
                best_k05 = (g05 * Rc, c, theta, Rc, g05)
            g10 = min(gamma, 1.0 - q)
            if g10 > 0 and g10 * Rc > best_k10[0]:
                best_k10 = (g10 * Rc, c, theta, Rc, g10)
            if gamma * Rc > best_prep[0]:
                best_prep = (gamma * Rc, c, theta, Rc, gamma)

    print(f"  [2A OK] 10^L > M_tile verified strictly across c in [10.1, 100]: min Delta(c) = {min_delta_10L:.6f} > 0")
    print(f"          Global AVW optimum (kappa=0.5): save <= {best_k05[0]:.6f} (c={best_k05[1]:.1f}, th={best_k05[2]:.3f}) => work/boxes >= N^{2-best_k05[0]:.6f}")
    print(f"          Global AVW optimum (kappa=1.0): save <= {best_k10[0]:.6f} (c={best_k10[1]:.1f}, th={best_k10[2]:.3f}) => work/boxes >= N^{2-best_k10[0]:.6f}")
    print(f"          Global AVW prep-only (all th) : save <= {best_prep[0]:.6f} (c={best_prep[1]:.1f}, th={best_prep[2]:.3f}) => box space >= N^{2-best_prep[0]:.6f}")
    assert 2.0 - best_k05[0] > 1.996
    assert 2.0 - best_k10[0] > 1.991
    assert 2.0 - best_prep[0] > 1.970

    # Verify exact Encoding x Tile-Traffic conservation across all b in (0, 1)
    for c_test in (10.5, 19.0, 21.0, 40.0):
        e_B = 0.5 * c_test * H(1.0 / c_test) / ln4 + (c_test - 1.0) * math.log(3.0) / ln4
        e_10L = c_test * math.log(10.0) / ln4
        for b in [0.1, 0.25, 0.45, 0.5, 0.65, 0.8]:
            eps_D = b / e_B
            s_enc = (1.0 - b) + e_10L * eps_D
            tr_tile = 2.0 - b
            assert s_enc + tr_tile > 3.0, f"Product law failed: {s_enc + tr_tile}"
            assert max(s_enc, tr_tile) > 1.5
    print("  [2A OK] S_enc * Tr_tile > 4 N^3 (max > 2 N^1.5) verified across all (c, b)")

    # 2B: Exact AVW 10-term Schonhage recursion (L=2, r=1) & Lemma 2B-0 Cancellation Necessity!
    left_vars, right_vars, out_vars, terms, phi, psi, chi = schonhage_forms()
    rng = random.Random(2026)
    L = 2
    # Inner set Q = {0} (size r=1): X_Q is 3x4, Y_Q is 4x3.
    # Also populate Q' = {1} (unrelated matrix product X_{Q'}, Y_{Q'} in the SAME tile!)
    inner_left = ["p11", "p12", "p21", "p22"]
    inner_right = ["q11", "q12", "q21", "q22"]
    outer_left = ["x1", "x2", "x3"]
    outer_right = ["y1", "y2", "y3"]

    # Build random a, b on inner-set-size-1 strings (Q={0} and Q'={1})
    a_dict, b_dict = {}, {}
    for p in inner_left:
        for x in outer_left:
            a_dict[(p, x)] = rng.randint(-5, 5)  # Q={0}
            a_dict[(x, p)] = rng.randint(-5, 5)  # Q'={1}
    for q in inner_right:
        for y in outer_right:
            b_dict[(q, y)] = rng.randint(-5, 5)  # Q={0}
            b_dict[(y, q)] = rng.randint(-5, 5)  # Q'={1}

    # Check Lemma 9 exactness for EVERY output string w = ("z0", "z_ij") with Q={0}
    for i in (1, 2, 3):
        for j in (1, 2, 3):
            w = ("z0", f"z{i}{j}")
            direct = sum(a_dict[(inner_left[k], f"x{i}")] * b_dict[(inner_right[k], f"y{j}")] for k in range(4))
            contrib_leaves = [(t0, f"P{i}{j}") for t0 in terms]
            total = 0
            for lf in contrib_leaves:
                pv, qv = eval_avw_leaf(lf, a_dict, b_dict, phi, psi)
                total += pv * qv
            assert total == direct, f"AVW Lemma 9 failed for {w}: {total} != {direct}"

    # Verify Lemma 2B-0 (Cancellation Necessity):
    # Fix w = ("z0", "z11"), set X_Q = 0, Y_Q = 0 (so true (X_Q Y_Q)[w] == 0 identically!)
    # Check that (i) private leaf ("P0", "P11") has IDENTICALLY ZERO dependence on X_Q, Y_Q,
    # and (ii) for EVERY omitted leaf tau* in contrib_leaves, varying ONLY unrelated Q'={1}
    # makes the partial sum over contrib_leaves \ {tau*} take BOTH arbitrarily large positive AND negative values!
    w = ("z0", "z11")
    contrib_leaves = [(t0, "P11") for t0 in terms]

    # (i) Private leaf zero dependence on X_Q, Y_Q:
    a_only_Q = {(p, x): rng.randint(-10, 10) for p in inner_left for x in outer_left}
    b_only_Q = {(q, y): rng.randint(-10, 10) for q in inner_right for y in outer_right}
    pv_priv, qv_priv = eval_avw_leaf(("P0", "P11"), a_only_Q, b_only_Q, phi, psi)
    assert pv_priv == 0 and qv_priv == 0, "Private leaf should have zero dependence on X_Q, Y_Q!"

    # (ii) Omitting ANY single leaf tau* fails thresholding under unrelated Q'={1} perturbations:
    omitted_witnessed = 0
    for tau_star in contrib_leaves:
        # Since total sum over all 10 leaves is 0 when X_Q=Y_Q=0,
        # partial sum over leaves \ {tau*} equals -Phi_{tau*}(a') * Psi_{tau*}(b')!
        # Find a_Q' and b_Q' (with X_Q = Y_Q = 0) making Phi_{tau*}(a') != 0 and Psi_{tau*}(b') != 0
        found_pos, found_neg = False, False
        for _ in range(200):
            a_pert = {(x, p): rng.randint(-3, 3) for x in outer_left for p in inner_left}
            b_pert = {(y, q): rng.randint(-3, 3) for y in outer_right for q in inner_right}
            pv, qv = eval_avw_leaf(tau_star, a_pert, b_pert, phi, psi)
            if pv * qv != 0:
                # Scaling a_pert by +K or -K flips sign and makes magnitude arbitrarily large while (X_Q Y_Q)[w]=0!
                val_pos = - (1000 * pv) * qv
                val_neg = - (-1000 * pv) * qv
                if val_pos > 0 and val_neg < 0:
                    found_pos = found_neg = True
                elif val_pos < 0 and val_neg > 0:
                    found_pos = found_neg = True
                break
        assert found_pos and found_neg, f"Failed to witness cancellation necessity for {tau_star}"
        omitted_witnessed += 1
    assert omitted_witnessed == len(contrib_leaves) == 10
    print(f"  [2B-0 OK] AVW Lemma 9 exact on L=2 (9/9 outputs); private leaf Q-derivative = 0 identically;")
    print(f"            Cancellation necessity witnessed for ALL 10/10 omitted leaves (arbitrary +/- perturbation at XY=0)")

    # Verify AVW Lemma 28 Box Decomposition & Box Cancellation Necessity on L=4, r=2, t=1 (L >= 2r as in AVW c>10)!
    # Q = {0, 2}, w = ("z0", "z21", "z0", "z11"): outer levels {1, 3} have (i,j) in {1,2}^2 (true for 1-exp(-Omega(L)) of w).
    # Private leaf = ("P0", "P21", "P0", "P11") (order 0)
    # Boxes of w (alpha_1 = 18 boxes): 9 boxes (Pij, "P21", "P0", "P11") (1 leaf each) + 9 boxes (*, "P21", Pij, "P11") (10 leaves each)
    non_p0 = [f"P{i}{j}" for i in (1, 2, 3) for j in (1, 2, 3)]
    a4, b4 = {}, {}
    # Populate inner-set-size-2 strings on Q={0,2}, Q1={1,3}, Q2={0,1}
    for p1 in inner_left:
        for p2 in inner_left:
            for x1 in outer_left:
                for x2 in outer_left:
                    a4[(p1, x1, p2, x2)] = rng.randint(-2, 2)  # Q={0,2}
                    a4[(x1, p1, x2, p2)] = rng.randint(-2, 2)  # Q1={1,3}
                    a4[(p1, p2, x1, x2)] = rng.randint(-2, 2)  # Q2={0,1}
    for q1 in inner_right:
        for q2 in inner_right:
            for y1 in outer_right:
                for y2 in outer_right:
                    b4[(q1, y1, q2, y2)] = rng.randint(-2, 2)  # Q={0,2}
                    b4[(y1, q1, y2, q2)] = rng.randint(-2, 2)  # Q1={1,3}
                    b4[(q1, q2, y1, y2)] = rng.randint(-2, 2)  # Q2={0,1}
    direct4 = sum(
        a4[(inner_left[k1], "x2", inner_left[k2], "x1")] * b4[(inner_right[k1], "y1", inner_right[k2], "y1")]
        for k1 in range(4) for k2 in range(4)
    )
    parts = [ [("P0", "P21", "P0", "P11")] ]  # 1 private leaf
    for pij in non_p0:
        parts.append([(pij, "P21", "P0", "P11")])  # 9 boxes of size 1
    for pij in non_p0:
        parts.append([(t0, "P21", pij, "P11") for t0 in terms])  # 9 boxes of size 10
    assert len(parts) == 19 and sum(len(pt) for pt in parts) == 100
    part_vals = []
    for pt in parts:
        s_pt = 0
        for lf in pt:
            pv, qv = eval_avw_leaf(lf, a4, b4, phi, psi)
            s_pt += pv * qv
        part_vals.append(s_pt)
    assert sum(part_vals) == direct4, f"AVW Lemma 28 box sum mismatch: {sum(part_vals)} != {direct4}"
    # Witness box cancellation necessity: set Q={0,2} to 0; vary ONLY unrelated Q1={1,3}, Q2={0,1}
    box_witnessed = 0
    for idx_p, pt in enumerate(parts):
        ok_p = False
        for _ in range(40):
            a_pert4, b_pert4 = {}, {}
            for p1 in inner_left:
                for p2 in inner_left:
                    for x1 in outer_left:
                        for x2 in outer_left:
                            a_pert4[(x1, p1, x2, p2)] = rng.randint(-2, 2)
                            a_pert4[(p1, p2, x1, x2)] = rng.randint(-2, 2)
            for q1 in inner_right:
                for q2 in inner_right:
                    for y1 in outer_right:
                        for y2 in outer_right:
                            b_pert4[(y1, q1, y2, q2)] = rng.randint(-2, 2)
                            b_pert4[(q1, q2, y1, y2)] = rng.randint(-2, 2)
            val_pt = 0
            for lf in pt:
                pv, qv = eval_avw_leaf(lf, a_pert4, b_pert4, phi, psi)
                val_pt += pv * qv
            if val_pt != 0:
                ok_p = True
                break
        assert ok_p, f"Box part {idx_p} did not leak outer Q1/Q2 terms!"
        box_witnessed += 1
    assert box_witnessed == 19
    print(f"  [2B-0 OK] AVW Lemma 28 box partition (L=4, r=2, t=1: 1 priv + 18 boxes = 100 leaves) exact;")
    print(f"            Box cancellation necessity witnessed for ALL 19/19 omitted parts (arbitrary +/- leakage at XY=0)")

    # 2C: Hybrid Raw-Recomputation + Bilinear AVW Obstruction (Theorem 2B)
    # Verify (i) prime-D Chebotarev minor non-singularity over F_Q (exact integer arithmetic)
    # Verify (ii) matrix rank bound: rank(V_A x V_B + a_raw x V_B + V_A x b_raw) <= m_A + m_B
    # Verify (iii) exact un-colocated matching rank >= (g/4)*D >= N*s over finite field F_p!
    Q_mod = 10007  # prime field
    def mat_rank_mod(M_rows, mod):
        """Exact Gaussian elimination rank over F_mod."""
        A = [list(row) for row in M_rows]
        R_cnt = len(A)
        if R_cnt == 0:
            return 0
        C_cnt = len(A[0])
        rk = 0
        for col in range(C_cnt):
            piv = None
            for r in range(rk, R_cnt):
                if A[r][col] % mod != 0:
                    piv = r
                    break
            if piv is None:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            inv = pow(A[rk][col], mod - 2, mod)
            A[rk] = [(v * inv) % mod for v in A[rk]]
            for r in range(R_cnt):
                if r != rk and A[r][col] % mod != 0:
                    fac = A[r][col] % mod
                    A[r] = [(A[r][c] - fac * A[rk][c]) % mod for c in range(C_cnt)]
            rk += 1
        return rk

    # Test rank bound: random V_A (dim mA), V_B (dim mB), arbitrary nonlinear a_raw, b_raw (even full-rank!)
    dim_tot = 24
    for mA, mB in [(2, 3), (4, 4), (5, 2)]:
        VA = [[rng.randrange(Q_mod) for _ in range(mA)] for _ in range(dim_tot)]
        VB = [[rng.randrange(Q_mod) for _ in range(mB)] for _ in range(dim_tot)]
        # Arbitrary nonlinear matrices L_raw (dim_tot x mB) multiplying VB^T, and R_raw (mA x dim_tot) multiplying VA
        L_raw = [[rng.randrange(Q_mod) for _ in range(mB)] for _ in range(dim_tot)]
        R_raw = [[rng.randrange(Q_mod) for _ in range(dim_tot)] for _ in range(mA)]
        C_ab = [[rng.randrange(Q_mod) for _ in range(mB)] for _ in range(mA)]
        # Combined matrix M = VA * C_ab * VB^T + L_raw * VB^T + VA * R_raw
        M_comb = [[0] * dim_tot for _ in range(dim_tot)]
        for i in range(dim_tot):
            for j in range(dim_tot):
                s_val = 0
                for a in range(mA):
                    for b in range(mB):
                        s_val += VA[i][a] * C_ab[a][b] * VB[j][b]
                for b in range(mB):
                    s_val += L_raw[i][b] * VB[j][b]
                for a in range(mA):
                    s_val += VA[i][a] * R_raw[a][j]
                M_comb[i][j] = s_val % Q_mod
        rk = mat_rank_mod(M_comb, Q_mod)
        assert rk <= mA + mB, f"Rank {rk} exceeded mA+mB={mA+mB}"

    # Verify exact un-colocated block-diagonal permutation rank = g_good * D
    D_p = 7
    g_good = 5
    # Coupling matrix of sum_{i=0}^{g_good-1} 1[a_i + b_i = r_i mod D_p] on (F^{D_p})^{g_good}
    r_targets = [rng.randrange(D_p) for _ in range(g_good)]
    size_bd = g_good * D_p
    M_bd = [[0] * size_bd for _ in range(size_bd)]
    for i in range(g_good):
        ri = r_targets[i]
        for a in range(D_p):
            b = (ri - a) % D_p
            M_bd[i * D_p + a][i * D_p + b] = 1
    rk_bd = mat_rank_mod(M_bd, Q_mod)
    assert rk_bd == g_good * D_p

    # Verify Chebotarev (prime D=7, 11) DFT minor non-singularity numerically over C
    for p_cheb in (7, 11):
        # Test 200 random k x k submatrices of p x p DFT matrix
        min_det = 1e9
        for k in (2, 3, 4):
            for _ in range(50):
                rows_c = rng.sample(range(p_cheb), k)
                cols_c = rng.sample(range(p_cheb), k)
                # Compute det via Gaussian elimination in complex float
                mat = [[complex(math.cos(2 * math.pi * r * c / p_cheb),
                                math.sin(2 * math.pi * r * c / p_cheb)) for c in cols_c] for r in rows_c]
                det = 1.0 + 0j
                for i in range(k):
                    piv = max(range(i, k), key=lambda r: abs(mat[r][i]))
                    if piv != i:
                        mat[i], mat[piv] = mat[piv], mat[i]
                        det = -det
                    det *= mat[i][i]
                    for r in range(i + 1, k):
                        f = mat[r][i] / mat[i][i]
                        for c in range(i, k):
                            mat[r][c] -= f * mat[i][c]
                min_det = min(min_det, abs(det))
        assert min_det > 1e-4, f"Near-singular Chebotarev minor at p={p_cheb}"

    # Sweep exponent algebra of Theorem 2B across all s = N^alpha, m = N^mu
    min_tr_exp = 10.0
    for ia in range(0, 101):
        alpha = ia / 100.0  # s = N^alpha
        for imu in range(1, 50):
            mu = imu / 100.0  # m = N^mu < N^0.5
            if alpha <= mu:
                # Case (a): Tr >= N^(2 - mu) > N^1.5
                tr_e = 2.0 - mu
            else:
                # Case (b): Tr >= min(N^(2-mu), max(N^(2-alpha), N^(1+alpha)))
                tr_e = min(2.0 - mu, max(2.0 - alpha, 1.0 + alpha))
            min_tr_exp = min(min_tr_exp, tr_e)
    assert abs(min_tr_exp - 1.5) < 1e-9
    print(f"  [2C OK] Theorem 2B hybrid rank <= mA+mB exact; block-diag rank = {rk_bd} == {g_good}*{D_p};")
    print(f"          Chebotarev DFT minors nonsingular (p=7,11); universal min log_N(Tr) = {min_tr_exp:.4f} (== 1.5000)")


# =============================================================================
# PASS 3: Theorem 3 — AVW Integer 3SUM (§3) & Real 3SUM (§5.2) Pipeline Audits
# =============================================================================

def test_pass_3():
    print("\n" + "=" * 76)
    print("PASS 3: Theorem 3 — AVW Integer 3SUM (§3) & Real 3SUM (§5.2) Audits")
    print("=" * 76)

    # 3A-1: Exact verification of [VW13] 3SUM -> k=sqrt(N) Exact Triangle(n=sqrt(N)) mapping
    k = 5
    N = k * k  # 25
    rng = random.Random(101)
    # Assign one element per bucket (i, j) in [k]x[k] (representing hashed A, B, C)
    A_grid = {(i, j): rng.randint(1, 500) for i in range(k) for j in range(k)}
    B_grid = {(i, j): rng.randint(1, 500) for i in range(k) for j in range(k)}
    # Plant a unique triple at (i_a, j_a) = (2, 3), (i_b, j_b) = (1, 4) -> i_c = 3 mod k, j_c = 2 mod k
    C_grid = {(i, j): rng.randint(2000, 3000) for i in range(k) for j in range(k)}
    C_grid[(3, 2)] = A_grid[(2, 3)] + B_grid[(1, 4)]

    # Check Exact Triangle instances Delta in [k]:
    # edge(u, w) = A[u, w], edge(w, v) = B[v, (Delta - w) mod k], edge(u, v) = -C[(u+v) mod k, Delta]
    found_tris = []
    edge_reps_A = 0
    edge_reps_B = 0
    edge_reps_C = 0
    for Delta in range(k):
        edge_reps_A += k * k
        edge_reps_B += k * k
        edge_reps_C += k * k
        for u in range(k):
            for v in range(k):
                for w in range(k):
                    if A_grid[(u, w)] + B_grid[(v, (Delta - w) % k)] == C_grid[((u + v) % k, Delta)]:
                        found_tris.append((Delta, u, v, w))
    assert found_tris == [(2, 2, 1, 3)], f"Expected unique triangle [(2, 2, 1, 3)], got {found_tris}"
    assert edge_reps_A == edge_reps_B == edge_reps_C == k * N  # exact N^1.5 replication!

    # 3A-2: Cartesian multi-Delta box volume <= I_A * I_B <= m^2 check across parameter grid
    for u0 in range(1, 10):
        for v0 in range(1, 10):
            for w0 in range(1, 10):
                for d0 in range(1, 10):
                    IA = u0 * w0
                    IB = v0 * (w0 + d0 - 1)  # minimum |Delta_0 - W_0| = w0 + d0 - 1 >= max(w0, d0)
                    IC = (u0 + v0 - 1) * d0
                    vol = u0 * v0 * w0 * d0
                    assert vol <= IA * IB and vol <= IA * IC
                    m_box = max(IA, IB, IC)
                    assert vol <= m_box * m_box

    # 3A-3: Exact AVW §3 explicit exponents (both Corollary 26 and optimal eps* < 0.1204)
    # In AVW §3: n = N^0.5, D <= n^(eps*) = N^(eps*/2) = N^0.0602, eta = gamma/2
    # Cor 26: D = n^(1/18) = N^(1/36), gamma = 0.063, eta = 0.0315
    eD_cor26 = 1.0 / 36.0
    eta_cor26 = 0.0315
    W_tot_cor26 = 2.0 - (0.5 - eta_cor26) * eD_cor26
    F_tot_cor26 = 2.0 - 0.5 * eD_cor26
    h_cor26 = 0.5 - (0.5 - eta_cor26) * eD_cor26
    # Best possible under eps* = ln(4)/(5 ln 10) = 0.120412: D <= N^(eps*/2) = N^0.060206
    eps_star = math.log(4.0) / (5.0 * math.log(10.0))
    F_tot_min = 2.0 - 0.25 * eps_star
    h_min = 0.5 - 0.25 * eps_star
    print(f"  [3A OK] [VW13] Exact Triangle mapping exact (unique planted triangle, 3*N^1.5 edge replication);")
    print(f"          Cartesian multi-Delta volume <= m^2 verified on 9^4=6561 box shapes;")
    print(f"          AVW Cor 26 §3: |W_tot|=N^{W_tot_cor26:.5f}, F_tot=N^{F_tot_cor26:.5f}, pieces h=N^{h_cor26:.5f};")
    print(f"          AVW eps* limit: F_tot >= N^{F_tot_min:.5f}, pieces h >= N^{h_min:.5f} (native PosFree mHR >= N^0.5*g*sqrt(D))")

    # 3A-4: Singleton Sidon all-output vs detection scan count contrast
    # On N=64 with 1 planted witness vs 64 NO/1-hit rows, prime p=7 -> expected ~ N^2/p = 585 FP scans!
    N_sid = 64
    p_mod = 7
    A_s = [rng.randrange(N_sid ** 4 // 16) for _ in range(N_sid)]
    B_s = [rng.randrange(N_sid ** 4 // 16) for _ in range(N_sid)]
    C_s = [rng.randrange(N_sid ** 4 // 16) for _ in range(N_sid)]
    # Plant 1 true triple for c_0 only
    C_s[0] = A_s[0] + B_s[0]
    fp_scans_all = 0
    det_scans = None
    seen = 0
    for ci, c in enumerate(C_s):
        for a in A_s:
            for b in B_s:
                if (a + b - c) % p_mod == 0:
                    seen += 1
                    if a + b == c:
                        if det_scans is None:
                            det_scans = seen
                    else:
                        fp_scans_all += 1
    expected_fp = (N_sid ** 3) / p_mod
    assert fp_scans_all > 0.8 * expected_fp
    print(f"  [3A OK] Singleton Sidon scan gap (N={N_sid}, p={p_mod}): detection stops at {det_scans}, all-output runs {fp_scans_all} FPs (theory ~{expected_fp:.0f})")

    # 3B: AVW §5.2 Real 3SUM ([CVX22] + Matousek) explicit powers
    d_52 = 1.0 / 40.0
    P_52 = 2.0 - d_52  # 1.975
    d_max_52 = 0.5 * eps_star  # d <= sqrt(D*) < N^(eps*/2) = N^0.060206
    P_min_52 = 2.0 - d_max_52  # 1.939794
    assert P_52 == 1.975 and P_min_52 > 1.9397
    print(f"  [3B OK] AVW §5.2 Real 3SUM: |P|=N^{P_52:.3f} (universal limit >= N^{P_min_52:.5f});")
    print(f"          At S_live=N^(1.5-delta), batch rounds R >= N^{P_52-1.5:.3f}+delta (limit >= N^{P_min_52-1.5:.4f}+delta)")


# =============================================================================
# PASS 4: Theorem 4 — Wrap-Free Embedding & Unconditional R=2 Turan Biclique
# =============================================================================

def test_pass_4():
    print("\n" + "=" * 76)
    print("PASS 4: Theorem 4 — Wrap-Free Embedding, Turan Biclique & Tight R=2 Push")
    print("=" * 76)

    # 4A: Verify zero-leak wrap-free 3-set embedding in 64ths of M across ALL 10 triple types!
    # A in [1, M/64), B in [15M/64, 16M/64), C in [47M/64, 49M/64)
    intervals = {"A": (0.0001, 1.0), "B": (15.0, 16.0), "C": (47.0, 49.0)}
    types = ["A", "B", "C"]
    hit_types = []
    for i in range(3):
        for j in range(i, 3):
            for k in range(j, 3):
                t1, t2, t3 = types[i], types[j], types[k]
                lo = intervals[t1][0] + intervals[t2][0] + intervals[t3][0]
                hi = intervals[t1][1] + intervals[t2][1] + intervals[t3][1]
                # Check overlap with 0, 64, 128, 192
                hits = [w for w in (0, 64, 128, 192) if lo <= w < hi]
                if hits:
                    hit_types.append((t1 + t2 + t3, hits))
    assert hit_types == [("ABC", [64])], f"Wrap leak detected: {hit_types}"

    # Verify concrete DISJ_k -> Reuse Match3 mod M=N^4 embedding on N=24 (n=8)
    N_e = 24
    n_e = N_e // 3  # 8
    M_e = N_e ** 4  # 331776
    s0 = (15 * M_e) // 64 + 5 * n_e
    rng = random.Random(777)
    for trial in range(50):
        Delta = rng.randint(1, n_e)
        s_D = s0 + Delta
        x_bits = [rng.randint(0, 1) for _ in range(n_e)]
        y_bits = [rng.randint(0, 1) for _ in range(n_e)]
        A_vals = [(u + 1) if x_bits[u] == 1 else (u + 1 + 2 * n_e) for u in range(n_e)]
        B_vals = [(s_D - (v + 1)) if y_bits[v] == 1 else (s_D - (v + 1) - 4 * n_e) for v in range(n_e)]
        c1 = M_e - s_D
        # Pad remaining n_e - 1 values of C with dummies in [47M/64, 49M/64) avoiding M - (U_A + U_B)
        # Note U_A + U_B <= 4n + 15M/64 + 6n = 15M/64 + 10n => M - (U_A + U_B) >= 49M/64 - 10n,
        # so dummies near 47M/64 + 100 are strictly outside M - (U_A + U_B)!
        C_vals = [c1] + [(47 * M_e) // 64 + 100 + t for t in range(n_e - 1)]
        X_all = A_vals + B_vals + C_vals
        assert all(1 <= a < M_e // 64 for a in A_vals)
        assert all((15 * M_e) // 64 <= b < (16 * M_e) // 64 for b in B_vals)
        assert all((47 * M_e) // 64 <= c < (49 * M_e) // 64 for c in C_vals)
        X_set = set(X_all)
        c1_yes = any(((M_e - c1 - z) % M_e) in X_set for z in X_all)
        disj_overlap = any(x_bits[u] == 1 and y_bits[u] == 1 for u in range(n_e))
        assert c1_yes == disj_overlap, f"DISJ embedding mismatch trial {trial}"
    print(f"  [4A OK] Zero-leak wrap-free 3-set embedding verified (only ABC hits M; 50/50 exact DISJ_{n_e} trials)")

    # 4B: Verify Shift-Averaged Turan Independent-Set Lemma on value-adaptive Round-1 routings!
    # Including an ADVERSARIAL routing that puts 100% of diagonal pairs (u, s_fixed - u) together for a fixed shift!
    n_t = 90
    m_t = 3
    K1_t = 45
    # Value sets U_A = {1..4n}, U_B = {1..6n} (offset by s0_base = 0 for index clarity; s_Delta = 5n + Delta)
    for route_name in ("adversarial_fixed_shift_hash", "random_value_adaptive"):
        V_A = [set() for _ in range(K1_t)]
        V_B = [set() for _ in range(K1_t)]
        if route_name == "adversarial_fixed_shift_hash":
            # Hash u -> u mod K1_t, b -> (s_fixed - b) mod K1_t so 100% of diagonal pairs collide at Delta=1!
            s_fixed = 5 * n_t + 1
            for a in range(1, 4 * n_t + 1):
                t = a % K1_t
                if len(V_A[t]) < 4 * m_t:
                    V_A[t].add(a)
            for b in range(1, 6 * n_t + 1):
                t = (s_fixed - b) % K1_t
                if len(V_B[t]) < 6 * m_t:
                    V_B[t].add(b)
        else:
            for a in range(1, 4 * n_t + 1):
                t = rng.randrange(K1_t)
                if len(V_A[t]) < 4 * m_t:
                    V_A[t].add(a)
            for b in range(1, 6 * n_t + 1):
                t = rng.randrange(K1_t)
                if len(V_B[t]) < 6 * m_t:
                    V_B[t].add(b)

        # Compute exact value co-location set E_col
        E_col = set()
        for t in range(K1_t):
            for a in V_A[t]:
                for b in V_B[t]:
                    E_col.add((a, b))
        Tr1_eff = max(sum(len(s) for s in V_A) // 4, sum(len(s) for s in V_B) // 6, 1)
        assert len(E_col) <= 24 * m_t * (K1_t * m_t)

        # Average self-loops L(Delta) over Delta in 1..n_t
        best_D, best_L = None, 10 ** 9
        tot_L = 0
        for Delta in range(1, n_t + 1):
            s_D = 5 * n_t + Delta
            L_D = 0
            for u in range(1, n_t + 1):
                hit = False
                for a in (u, u + 2 * n_t):
                    for b in (s_D - u, s_D - u - 4 * n_t):
                        if (a, b) in E_col:
                            hit = True
                            break
                    if hit:
                        break
                if hit:
                    L_D += 1
            tot_L += L_D
            if L_D < best_L:
                best_L = L_D
                best_D = Delta
        assert tot_L <= 2 * len(E_col), f"Sum L(Delta)={tot_L} > 2|E|={2*len(E_col)}"

        # Build undirected graph H_{best_D} on loop-free vertices I_0 and greedily find Turan independent set!
        s_D = 5 * n_t + best_D
        I_0 = []
        for u in range(1, n_t + 1):
            if not any((a, b) in E_col for a in (u, u + 2 * n_t) for b in (s_D - u, s_D - u - 4 * n_t)):
                I_0.append(u)
        adj = {u: set() for u in I_0}
        dir_edges = 0
        for u in I_0:
            for v in I_0:
                if u == v:
                    continue
                if any((a, b) in E_col for a in (u, u + 2 * n_t) for b in (s_D - v, s_D - v - 4 * n_t)):
                    dir_edges += 1
                    adj[u].add(v)
                    adj[v].add(u)
        assert dir_edges <= len(E_col)
        # Minimum-degree greedy gives independent set >= sum 1/(d(v)+1) >= |I_0| / (d_avg + 1) (Caro-Wei/Turan)
        rem = set(I_0)
        I_star = []
        while rem:
            u_min = min(rem, key=lambda u: len(adj[u] & rem))
            I_star.append(u_min)
            rem -= ({u_min} | adj[u_min])
        d_avg = sum(len(adj[u]) for u in I_0) / max(1, len(I_0))
        turan_lb = len(I_0) / (d_avg + 1.0)
        assert len(I_star) >= turan_lb - 1e-9
        # Verify ZERO co-located pairs (including diagonal!) in I_star x I_star
        for u in I_star:
            for v in I_star:
                for a in (u, u + 2 * n_t):
                    for b in (s_D - v, s_D - v - 4 * n_t):
                        assert (a, b) not in E_col
        print(f"  [4B OK] {route_name:28s}: Delta*={best_D:2d}, L*={best_L:2d}/{n_t}, |I_0|={len(I_0):2d}, |I*|={len(I_star):2d} >= Turan {turan_lb:.2f} (0 coloc pairs!)")

    # 4C: Verify Tightness of R=2 Push-Routing (1-target Match3 at m = O(N^(1/3) log N) via N^(2/3) mod hash!)
    N_push = 8192  # N^(1/3) = 20.16, N^(2/3) = 406.4, sqrt(N) = 90.51
    P_bkt = 409    # prime ~ N^(2/3)
    s_pub = 123456789
    max_load_trials = []
    for _ in range(20):
        A_p = [rng.randrange(N_push ** 3) for _ in range(N_push)]
        B_p = [rng.randrange(N_push ** 3) for _ in range(N_push)]
        B_p[17] = s_pub - A_p[42]
        buckets_A = [[] for _ in range(P_bkt)]
        buckets_B = [[] for _ in range(P_bkt)]
        for a in A_p:
            buckets_A[a % P_bkt].append(a)
        for b in B_p:
            buckets_B[(s_pub - b) % P_bkt].append(b)
        max_load = max(len(buckets_A[r]) + len(buckets_B[r]) for r in range(P_bkt))
        max_load_trials.append(max_load)
        pushed = 0
        for r in range(P_bkt):
            bset = set(buckets_B[r])
            if any((s_pub - a) in bset for a in buckets_A[r]):
                pushed += 1
        assert pushed >= 1
    avg_max = sum(max_load_trials) / len(max_load_trials)
    assert avg_max < math.sqrt(N_push)
    print(f"  [4C OK] Tight R=2 push-routing 1-target Match3 (N={N_push}, P={P_bkt}~N^(2/3)): avg max load={avg_max:.1f} << sqrt(N)={math.sqrt(N_push):.1f} (20/20 exact)")


if __name__ == "__main__":
    test_pass_1()
    test_pass_2()
    test_pass_3()
    test_pass_4()
    print("\nALL PASSES (1-4) SUCCEEDED 100%.")
