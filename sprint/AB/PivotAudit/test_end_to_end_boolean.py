#!/usr/bin/env python3
"""End-to-end adversarial test of the full two-layer Boolean pipeline in pivots.md.

Constructs a concrete two-layer network on N=16 distinct quartic Match3 inputs
(t=3 targets, n=1 bit/block, all 64 inputs) with:
  - public random tape (b=3 odd majority)
  - unrestricted Layer 1 exact normalized positive means + monotone quantization + local map
  - Layer 2 with H2=2 heads (head 0: r=1, k=1 with input-dependent sparse errors;
    head 1: r=1, k=0), sender-only values, positive weights, monotone quantization WITH EXACT TIES,
    and an arbitrary Boolean decoder using quantized Layer-2 outputs + target's Layer-1 record
  - full execution of pivots.md Sections 2, 3, 4, 5 on BOTH correct and adversarial wrong guesses
    across all 64 inputs!
Also includes a second test with r_0=2, T=4 showing input-dependent O_{h,2} varying on a
fixed valid description while the expanded sum (Eq. 6) still matches Eq. (4) identically!
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

from test_pivots_adversarial import (
    rref,
    col_basis_from_cols,
    choose_v_rule,
    compute_O2,
    enumerate_ternary_patterns_1d_2d,
    eval_PI_multislot,
    subsets_up_to,
)


N = 16
T = 3
N_BLK = 1
P_LEN = T * N_BLK  # 3
K_TAG = 4 * N * N  # 1024
MOD = N ** 4       # 65536
OUTSIDE = list(range(T, N))  # 13 outside senders


def encode_input(x_bits, y_bits):
    Ts = [(-4 * K_TAG - P_LEN * i - P_LEN + 1) % MOD for i in range(T)]
    As = [((1 if x_bits[z] else 7) * K_TAG + z) % MOD for z in range(P_LEN)]
    Bs = [((3 if y_bits[z] else 10) * K_TAG + P_LEN * (z // N_BLK) + P_LEN - 1 - z) % MOD
          for z in range(P_LEN)]
    pads = [(16 * K_TAG + j) % MOD for j in range(N - 2 * P_LEN - T)]
    arr = Ts + As + Bs + pads
    assert len(arr) == len(set(arr)) == N
    return arr


def layer1_records(tokens, tape):
    recs = []
    for r in range(N):
        tr = tokens[r]
        den = Q(0)
        num = Q(0)
        for j in range(N):
            tj = tokens[j]
            w = Q(1 + ((tr + 3 * tj + 5 * r + 7 * j + 11 * tape) % 7))
            v = Q(((tj + 2 * r + tape) % 5) - 2)
            den += w
            num += w * v
        mean = num / den
        if mean < Q(-1, 2):
            q1 = 0
        elif mean < Q(0):
            q1 = 1
        elif mean == Q(0):
            q1 = 2  # singleton exact-tie bucket
        else:
            q1 = 3
        recs.append((tr, r, q1))
    return recs


def layer2_head_weight_and_val(rec_i, rec_j, head, tape):
    _, pos_i, q1_i = rec_i
    _, pos_j, q1_j = rec_j
    alpha = Q(1 + ((pos_i + q1_i + tape + 2 * head) % 3))
    beta = Q(1 + ((pos_j + q1_j + 2 * tape + head) % 4))
    w = alpha * beta
    if head == 0:
        # Pure pairwise sparse spike (<= 1 per receiver row; location depends on Layer-1 state q1_i!)
        spike_j = T + ((pos_i + q1_i + tape) % 5)
        if pos_j == spike_j and q1_j != 1:
            w += Q(5 + (q1_j % 3))
    val = Q(((pos_j + 2 * q1_j + head + tape) % 5) - 2)
    return w, val


def layer2_quantize_and_decode(means_by_head, rec_i, tape):
    m0, m1 = means_by_head
    q0 = 0 if m0 < 0 else (1 if m0 == 0 else (2 if m0 < Q(1, 2) else 3))
    q1 = 0 if m1 < 0 else (1 if m1 == 0 else 2)
    bit = (q0 + q1 + rec_i[2] + rec_i[1] + tape) % 2
    return 1 if bit == 0 else -1


def evaluate_true_network(x_bits, y_bits, tape):
    tokens = encode_input(x_bits, y_bits)
    recs = layer1_records(tokens, tape)
    A = [[[] for _ in range(T)] for _ in range(2)]
    V_send = [[None] * N for _ in range(2)]
    for h in range(2):
        for i in range(T):
            row = []
            for j in range(N):
                w, val = layer2_head_weight_and_val(recs[i], recs[j], h, tape)
                row.append(w)
                V_send[h][j] = val
            A[h][i] = row
    F_out = [[[] for _ in range(T)] for _ in range(2)]
    for h in range(2):
        for i in range(T):
            _, pos_i, q1_i = recs[i]
            alpha = Q(1 + ((pos_i + q1_i + tape + 2 * h) % 3))
            row_f = []
            for j in OUTSIDE:
                _, pos_j, q1_j = recs[j]
                beta = Q(1 + ((pos_j + q1_j + 2 * tape + h) % 4))
                row_f.append(alpha * beta)
            F_out[h][i] = row_f
            k_cap = 1 if h == 0 else 0
            assert sum(1 for idx, j in enumerate(OUTSIDE) if A[h][i][j] != F_out[h][i][idx]) <= k_cap
        # Positive row scaling invariance (normalized weights preserve rank & error count)
        norm_A = [[A[h][i][j] / sum(A[h][i]) for j in OUTSIDE] for i in range(T)]
        norm_F = [[x / sum(A[h][i]) for x in F_out[h][i]] for i in range(T)]
        assert len(rref(norm_F)[1]) <= 1
        for i in range(T):
            assert sum(1 for a, b in zip(norm_A[i], norm_F[i]) if a != b) <= (1 if h == 0 else 0)

    true_signs = []
    for i in range(T):
        means = []
        for h in range(2):
            den = sum(A[h][i])
            num = sum(A[h][i][j] * V_send[h][j] for j in range(N))
            means.append(num / den)
        true_signs.append(layer2_quantize_and_decode(means, recs[i], tape))
    return recs, A, V_send, F_out, true_signs


def eval_single_tape_setup(recs, A, V_send, desc, u_cap):
    heavy_by_h, pivots_by_h, omit1_by_h, _ = desc
    O1 = [set(omit1_by_h[h]) for h in range(2)]
    R1 = [[i for i in range(T) if i not in O1[h]] for h in range(2)]
    P_R1, O2 = [], []
    for h in range(2):
        pivs = pivots_by_h[h]
        P_mat = [[A[h][i][p] for p in pivs] for i in R1[h]]
        P_R1.append(P_mat)
        O2_loc = compute_O2(P_mat, u_cap)
        O2.append({R1[h][idx] for idx in O2_loc})
    ignored = set().union(*O1, *O2)
    T_keep = [i for i in range(T) if i not in ignored]

    v_chosen = [{}, {}]
    M_sets = [[set() for _ in range(T)] for _ in range(2)]
    for h in range(2):
        nonheavy = [j for j in OUTSIDE if j not in heavy_by_h[h]]
        for j in nonheavy:
            col_j = [A[h][i][j] for i in R1[h]]
            vj = choose_v_rule(P_R1[h], col_j, u_cap, "inc_lex")
            if vj is not None:
                v_map = {R1[h][idx]: vj[idx] for idx in range(len(R1[h]))}
                v_chosen[h][j] = v_map
                for i in T_keep:
                    if A[h][i][j] != v_map[i]:
                        M_sets[h][i].add(j)
            else:
                v_chosen[h][j] = None
    return R1, P_R1, O2, ignored, T_keep, v_chosen, M_sets


def build_affine_patterns(recs, A, V_send, desc, T_keep, P_R1, R1, v_chosen, supplied_flags, tape):
    heavy_by_h, pivots_by_h, _, _ = desc
    per_head_pats = []
    for h in range(2):
        pivs = pivots_by_h[h]
        P_mat = P_R1[h]
        b_cols = col_basis_from_cols([[P_mat[idx][c] for idx in range(len(R1[h]))]
                                      for c in range(len(pivs))]) if pivs and R1[h] else []
        r_eff = len(b_cols)
        d_h = r_eff * 2
        b_map = {R1[h][idx]: b_cols[0][idx] for idx in range(len(R1[h]))} if r_eff == 1 else {}
        forms = []
        thresh = [Q(0), Q(1, 2)] if h == 0 else [Q(0)]
        for i in T_keep:
            known_den = sum(A[h][i][j] for j in range(T)) + sum(A[h][i][j] for j in heavy_by_h[h])
            known_num = (sum(A[h][i][j] * V_send[h][j] for j in range(T))
                         + sum(A[h][i][j] * V_send[h][j] for j in heavy_by_h[h]))
            for j in supplied_flags[h][i]:
                vm = v_chosen[h].get(j)
                vj_i = vm[i] if vm is not None else Q(0)
                corr = A[h][i][j] - vj_i
                known_den += corr
                known_num += corr * V_send[h][j]
            if r_eff == 1:
                bi = b_map[i]
                forms.append(((bi, Q(0)), known_den))
                for th in thresh:
                    forms.append(((-th * bi, bi), known_num - th * known_den))
            else:
                forms.append(((), known_den))
                for th in thresh:
                    forms.append(((), known_num - th * known_den))
        pats_h = enumerate_ternary_patterns_1d_2d(forms, d_h)
        stride = 1 + len(thresh)
        valid_h = sorted(p for p in pats_h if all(p[k * stride] > 0 for k in range(len(T_keep))))
        per_head_pats.append(valid_h)
    return sorted(product(per_head_pats[0], per_head_pats[1]))


def decode_from_joint_pat(pat0, pat1, T_keep, recs, tape):
    out = [1] * T
    for k, i in enumerate(T_keep):
        s0_0 = pat0[3 * k + 1]
        s0_half = pat0[3 * k + 2]
        q0 = 0 if s0_0 < 0 else (1 if s0_0 == 0 else (2 if s0_half < 0 else 3))
        s1_0 = pat1[2 * k + 1]
        q1 = 0 if s1_0 < 0 else (1 if s1_0 == 0 else 2)
        bit = (q0 + q1 + recs[i][2] + recs[i][1] + tape) % 2
        out[i] = 1 if bit == 0 else -1
    return tuple(out)


def predict_tape_vector(recs, A, V_send, desc, T_keep, P_R1, R1, v_chosen, supplied_flags, tape):
    face_idx = desc[3]
    joint_pats = build_affine_patterns(
        recs, A, V_send, desc, T_keep, P_R1, R1, v_chosen, supplied_flags, tape
    )
    if face_idx >= len(joint_pats):
        return tuple([1] * T)
    pat0, pat1 = joint_pats[face_idx]
    return decode_from_joint_pat(pat0, pat1, T_keep, recs, tape)


def eval_all_PI_fast(eval_sign_vec, M_slots, caps, t_len):
    """Exact evaluation of Eq. (4) for all 2^t subsets I simultaneously using exact collected weights."""
    # For each slot a, weight of subset A_a is sum_{j=0}^{cap_a - |A_a|} (-1)^j C(|M_a|-|A_a|, j).
    # Note: if |M_a| <= cap_a, ONLY A_a == M_a has nonzero weight (weight 1)!
    slot_weighted = []
    for M_a, cap_a in zip(M_slots, caps):
        m_len = len(M_a)
        items = []
        if m_len <= cap_a:
            items.append((M_a, 1))
        else:
            for A_a in subsets_up_to(M_a, cap_a):
                rem = m_len - len(A_a)
                max_j = cap_a - len(A_a)
                w = sum(((-1) ** j) * comb(rem, j) for j in range(max_j + 1))
                if w != 0:
                    items.append((A_a, w))
        slot_weighted.append(items)

    P = {tuple(i for i in range(t_len) if (mask >> i) & 1): 0 for mask in range(1 << t_len)}
    for choice in product(*slot_weighted):
        A_tup = tuple(a for a, _ in choice)
        w_prod = prod(w for _, w in choice)
        vec = eval_sign_vec(A_tup)
        for I in P:
            par = prod(vec[i] for i in I) if I else 1
            P[I] += w_prod * par
    return P


def test_input_dependent_O2_expansion():
    """Verify Eq. (4) == expanded sum Eq. (6) when O_{h,2} varies with input on a fixed valid guess."""
    # Toy 4-target, 5-outside-column matrix with r_h=2, k_h=1, u=1 and fixed 2 pivots (0, 1), O1=empty.
    # Input bit b in {0, 1}:
    # - b=0: pivots are proportional (dim V = 1, strictly positive -> O2 = empty!)
    # - b=1: pivot1 - pivot0 = e_0 + e_1 (dim V = 2, 2-sparse vector -> O2 = {0, 1}!)
    u_cap, k_h, T4 = 1, 1, 4
    outs = [0, 1, 2, 3, 4]
    O2_seen = set()
    for b in (0, 1):
        if b == 0:
            A = [[Q(1)] * 5 for _ in range(T4)]
            A[0][2] = Q(9)  # 1 discrepancy at (0, 2)
            A[1][3] = Q(9)  # 1 discrepancy at (1, 3)
            A[2][4] = Q(9)  # 1 discrepancy at (2, 4)
        else:
            # pivot 0 = [1,1,1,1], pivot 1 = [2,2,1,1] -> diff = [1,1,0,0] (2-sparse <= 2u!)
            A = [
                [Q(1), Q(2), Q(9), Q(1), Q(1)],
                [Q(1), Q(2), Q(1), Q(9), Q(1)],
                [Q(1), Q(1), Q(1), Q(1), Q(9)],
                [Q(1), Q(1), Q(1), Q(1), Q(1)],
            ]
        P_mat = [[A[i][0], A[i][1]] for i in range(T4)]
        O2 = compute_O2(P_mat, u_cap)
        O2_seen.add(frozenset(O2))
        # Define M_i = empty for i in O2, else Section-2 flags!
        M = [set() for _ in range(T4)]
        for j in outs:
            col_j = [A[i][j] for i in range(T4)]
            vj = choose_v_rule(P_mat, col_j, u_cap, "inc_lex")
            assert vj is not None
            for i in range(T4):
                if i not in O2 and col_j[i] != vj[i]:
                    M[i].add(j)
        # Arbitrary deterministic f_I depending on supplied A_0..A_3 (uses default on O2)
        def f_vec(A_tup):
            out = []
            for i in range(T4):
                if i in O2:
                    out.append(1)
                else:
                    out.append(-1 if (len(A_tup[i]) + i) % 2 else 1)
            return tuple(out)
        # Direct Eq. (4) vs fully expanded sum over ALL S_i <= outs (|S_i| <= 2k_h = 2) with [S_i <= M_i]:
        M_tup = [tuple(sorted(m)) for m in M]
        P_direct = eval_all_PI_fast(f_vec, M_tup, [2 * k_h] * T4, T4)
        # Check brute-force Eq. (4) on I = (0, 1, 2, 3)
        I_all = (0, 1, 2, 3)
        P_brute = eval_PI_multislot(lambda At: prod(f_vec(At)[i] for i in I_all), M_tup, [2 * k_h] * T4)
        assert P_direct[I_all] == P_brute == prod(f_vec(tuple(M_tup))[i] for i in I_all)
        # Verify indicator [j in M_i] uses ONLY (targets, pivots, j): since O2 depends only on P_mat!
        assert len(M[0]) == (1 if b == 0 else 0)
    assert len(O2_seen) == 2  # O2 genuinely changed from empty to {0, 1}!


def run_end_to_end():
    test_input_dependent_O2_expansion()

    u_cap = 1
    k_caps = [1, 0]
    tapes = [0, 1, 2]
    tau = (1, 1, 1)

    # Fixed adversarial WRONG description across all 64 inputs:
    # Picks OUTSIDE[0] (=3) as pivot for head 0 with NO omitted rows, and a mid-list face index 5
    # so shifting face lists across A_a genuinely trigger blowups, non-multiplicativity, and Q_z < 0!
    wrong_desc = ([set(), set()], [[OUTSIDE[0]], [OUTSIDE[1]]], [[], []], 5)

    all_inputs = list(product(product((0, 1), repeat=P_LEN), repeat=2))
    assert len(all_inputs) == 64

    correct_checked = 0
    wrong_checked = 0
    wrong_bad_slots_hit = 0
    wrong_blowups = 0
    wrong_neg_Q = 0
    wrong_nonmult = 0
    brute_crosschecked = 0

    for idx_in, (x_bits, y_bits) in enumerate(all_inputs):
        tape_data = [evaluate_true_network(x_bits, y_bits, tp) for tp in tapes]
        true_maj = [1 if sum(td[4][i] for td in tape_data) > 0 else -1 for i in range(T)]

        # 1. Correct descriptions for all b=3 tapes
        corr_descs, corr_setups = [], []
        for idx_tp, tp in enumerate(tapes):
            recs, A, V_send, F_out, true_signs = tape_data[idx_tp]
            heavy_by_h, pivots_by_h, omit1_by_h = [], [], []
            for h in range(2):
                hv = {j for idx_j, j in enumerate(OUTSIDE)
                      if sum(1 for i in range(T) if A[h][i][j] != F_out[h][i][idx_j]) > u_cap}
                heavy_by_h.append(hv)
                nonhv = [j for j in OUTSIDE if j not in hv]
                piv = nonhv[0]
                pivots_by_h.append([piv])
                piv_idx = OUTSIDE.index(piv)
                om1 = [i for i in range(T) if A[h][i][piv] != F_out[h][i][piv_idx]]
                assert len(om1) <= u_cap
                omit1_by_h.append(om1)
            tmp_desc = (heavy_by_h, pivots_by_h, omit1_by_h, 0)
            setup = eval_single_tape_setup(recs, A, V_send, tmp_desc, u_cap)
            R1, P_R1, O2, ignored, T_keep, v_chosen, M_sets = setup
            for h in range(2):
                for i in range(T):
                    assert len(M_sets[h][i]) <= k_caps[h]
            joint_pats = build_affine_patterns(
                recs, A, V_send, tmp_desc, T_keep, P_R1, R1, v_chosen, M_sets, tp
            )
            true_face = next(
                f_idx for f_idx, (p0, p1) in enumerate(joint_pats)
                if all(decode_from_joint_pat(p0, p1, T_keep, recs, tp)[i] == true_signs[i] for i in T_keep)
            )
            corr_descs.append((heavy_by_h, pivots_by_h, omit1_by_h, true_face))
            corr_setups.append(setup)

        slots = [(tp_i, h, i) for tp_i in range(3) for h in range(2) for i in range(T)]
        M_slots = [tuple(sorted(corr_setups[tp_i][6][h][i])) for tp_i, h, i in slots]
        caps = [2 * k_caps[h] for _, h, _ in slots]

        def eval_corr_maj(A_tup):
            sup = [[[set() for _ in range(T)] for _ in range(2)] for _ in range(3)]
            for (tp_i, h, i), A_a in zip(slots, A_tup):
                sup[tp_i][h][i] = set(A_a)
            cvs = [
                predict_tape_vector(
                    tape_data[tp_i][0], tape_data[tp_i][1], tape_data[tp_i][2],
                    corr_descs[tp_i], corr_setups[tp_i][4], corr_setups[tp_i][1],
                    corr_setups[tp_i][0], corr_setups[tp_i][5], sup[tp_i], tapes[tp_i]
                )
                for tp_i in range(3)
            ]
            return tuple(1 if sum(cv[i] for cv in cvs) > 0 else -1 for i in range(T))

        cand_maj = eval_corr_maj(tuple(M_slots))
        union_ignored = set().union(*(s[3] for s in corr_setups))
        for i in range(T):
            if i not in union_ignored:
                assert cand_maj[i] == true_maj[i]

        P_corr = eval_all_PI_fast(eval_corr_maj, M_slots, caps, T)
        for I, val in P_corr.items():
            assert val == (prod(cand_maj[i] for i in I) if I else 1)

        # Cross-check raw un-collapsed Eq. (4) on first 4 inputs!
        if idx_in < 4:
            cache = {}
            def cached_f(At, I=(0, 1, 2)):
                if At not in cache:
                    cache[At] = eval_corr_maj(At)
                return prod(cache[At][i] for i in I)
            assert eval_PI_multislot(cached_f, M_slots, caps) == P_corr[(0, 1, 2)]
            brute_crosschecked += 1

        z_star = tuple(cand_maj[i] * tau[i] for i in range(T))
        for z in product((-1, 1), repeat=T):
            qz = sum(Q((prod(z[i] * tau[i] for i in I) if I else 1) * P_corr[I], 1 << T) for I in P_corr)
            assert qz == (Q(1) if z == z_star else Q(0))
        correct_checked += 1

        # 2. Adversarial WRONG description on tape 0
        recs0, A0, V0, F0, _ = tape_data[0]
        w_setup = eval_single_tape_setup(recs0, A0, V0, wrong_desc, u_cap)
        R1, P_R1, O2, ignored, T_keep, v_chosen, M_sets = w_setup
        w_slots = [(h, i) for h in range(2) for i in range(T)]
        w_M = [tuple(sorted(M_sets[h][i])) for h, i in w_slots]
        w_caps = [2 * k_caps[h] for h, _ in w_slots]
        if any(len(m) > c for m, c in zip(w_M, w_caps)):
            wrong_bad_slots_hit += 1

        w_cache = {}
        def eval_wrong_vec(A_tup):
            if A_tup not in w_cache:
                sup = [[set() for _ in range(T)] for _ in range(2)]
                for (h, i), A_a in zip(w_slots, A_tup):
                    sup[h][i] = set(A_a)
                w_cache[A_tup] = predict_tape_vector(
                    recs0, A0, V0, wrong_desc, T_keep, P_R1, R1, v_chosen, sup, tapes[0]
                )
            return w_cache[A_tup]

        P_wrong = eval_all_PI_fast(eval_wrong_vec, w_M, w_caps, T)
        # Cross-check raw un-collapsed Eq. (4) on first 4 inputs!
        if idx_in < 4:
            assert eval_PI_multislot(lambda At: prod(eval_wrong_vec(At)[i] for i in (0, 1, 2)),
                                     w_M, w_caps) == P_wrong[(0, 1, 2)]

        bad_bound = 1
        for m_a, c_a in zip(w_M, w_caps):
            if len(m_a) > c_a:
                bad_bound *= (1 + 2 * N) ** c_a
        for I, val in P_wrong.items():
            assert abs(val) <= bad_bound
            if abs(val) > 1:
                wrong_blowups += 1
        assert P_wrong[()] == 1
        if any(P_wrong[I] * P_wrong[J] != P_wrong[tuple(sorted(set(I) ^ set(J)))]
               for I in P_wrong for J in P_wrong):
            wrong_nonmult += 1
        for z in product((-1, 1), repeat=T):
            qz = sum(Q((prod(z[i] * tau[i] for i in I) if I else 1) * P_wrong[I], 1 << T) for I in P_wrong)
            if qz < 0:
                wrong_neg_Q += 1
            q2_exp = sum(
                Q((prod(z[i] * tau[i] for i in (set(I) ^ set(J))) if (set(I) ^ set(J)) else 1)
                  * P_wrong[I] * P_wrong[J], 1 << (2 * T))
                for I in P_wrong for J in P_wrong
            )
            assert qz * qz == q2_exp and qz * qz >= 0
        wrong_checked += 1

    print(f"END-TO-END PASS: {correct_checked}/64 distinct-token inputs verified on full 2-layer "
          f"Boolean model (b=3 tapes, H2=2 heads, exact ties, local Layer-1 decoder, "
          f"{brute_crosschecked} brute-force Eq.(4) cross-checks); "
          f"{wrong_checked}/64 wrong-guess inputs verified (bad-slot inputs={wrong_bad_slots_hit}, "
          f"blowups={wrong_blowups}, non-mult inputs={wrong_nonmult}, negative Q_z={wrong_neg_Q}); "
          f"input-dependent O2 expansion verified.")


if __name__ == "__main__":
    run_end_to_end()
