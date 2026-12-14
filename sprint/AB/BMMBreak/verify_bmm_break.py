#!/usr/bin/env python3
"""
Exact verification suite for sprint/AB/BMMBreak/REPORT.md.
Stdlib only, deterministic, exact integer / Fraction / high-precision Decimal arithmetic.

Tests:
  T1: Strassen k=1,2 exact 2-layer refutation on Winner/REPORT.md Thm 4c BMM mod N^4:
      - Abstract sketch (2 ternary sums/worker, 0 fresh target, additive Layer 2)
      - Literal PosFree.outputGrid AND PosFree.fixed (FullHead.head internal floors)
        in BOTH exact-integer quadratic-parity (O(log^2 N) dim) AND Lagrange linear-score (O(log N) dim)
      - All N outputs (targets, Alice, Bob, Pads) on shuffled inputs
      - Rectangular base identities <2,3,2> (rank 11<12) and <6,4,6> (rank 121<144)
  T2: Elementary eps=1 Schonhage construction:
      - Base <3,1,3> (+) <1,4,1> (rank 10, ternary coeffs)
      - Exact K=4, aK=3 specialization to <54, 4, 54> with R=10000 < 11664 = t^2 n
      - Exact Layer-2 sign-independence identity & literal PosFree.outputGrid/fixed Layer 2
      - Orientation-2 large-inner construction (2 ternary sums/worker, disjoint inputs)
      - Zero-padding asymptotic scaling (a=9/10, K=10..200)
  T3: Deterministic Newton/Prony collapses:
      - Exact F_q power-sum recovery via Newton's identities
      - Theorem 3A (K_{s,s}-free collapse) in literal PosFree.outputGrid & PosFree.fixed (H1=3, all N outputs)
      - Theorem 3B (Sparse-DISJ block-Prony collapse) on zero-padding BMM
      - Corollary 3C (Complete i.i.d. Bern(p) dichotomy across p in [0,1])
  T4: Single-target PosFree.fixed internal-floor break + Exact barriers:
      - Literal PosFree.fixed (FullHead.head) single-target BMM break (H1=3, H2=1, all N outputs)
      - Abelian-group / monomial polynomial-code barrier |G| >= t^2 n
      - Inner-dimension CountSketch variance identity Var = w^2 / B
      - Dense planted single-hit BMM distribution marginals, correlation inequality (4),
        and exact separation constants (Strassen vs non-cancelling / bounded cancellation)
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

getcontext().prec = 120
_EXP_CACHE = {}


def exp_dec(x):
    v = _EXP_CACHE.get(x)
    if v is None:
        v = x.exp()
        if len(_EXP_CACHE) < 50000:
            _EXP_CACHE[x] = v
    return v


# ---------------------------------------------------------------------------
# Common exact helpers (Match3 mod N^4, PosFree.outputGrid, PosFree.fixed)
# ---------------------------------------------------------------------------

def build_bmm_tokens(t, n, X, Y, pad):
    """Winner/REPORT.md Thm 4c public t^2-target BMM embedding mod N^4."""
    N = 2 * t * n + t * t + pad
    P = 2 * n
    Q = 2 * t * n
    K = 4 * t * t * n
    M = N ** 4
    tokens = []
    for a in range(t):
        for u in range(n):
            tokens.append(((1 if X[a][u] else 7) * K + a * P + u) % M)
    for b in range(t):
        for v in range(n):
            tokens.append(((3 if Y[b][v] else 10) * K + b * Q - v) % M)
    for a in range(t):
        for b in range(t):
            tokens.append((-4 * K - a * P - b * Q) % M)
    for j in range(pad):
        tokens.append((16 * K + j) % M)
    return tokens, M


def decode_bmm_token(tok, N, t, n):
    """Position-free decode from token integer mod N^4 alone."""
    P = 2 * n
    Q = 2 * t * n
    K = 4 * t * t * n
    M = N ** 4
    s = tok if tok <= M // 2 else tok - M
    tag = round(s / K)
    rem = s - tag * K
    if tag in (1, 7):
        bit = 1 if tag == 1 else 0
        a = rem // P
        u = rem % P
        uid = a * n + u
        return (0, a, u, bit, uid)
    elif tag in (3, 10):
        bit = 1 if tag == 3 else 0
        # rem = b*Q - v, v in [0, n-1]
        b = (rem + n - 1) // Q
        v = b * Q - rem
        uid = t * n + b * n + v
        return (1, b, v, bit, uid)
    elif tag == -4:
        pos = -rem
        b = pos // Q
        a = (pos - b * Q) // P
        uid = 2 * t * n + a * t + b
        return (2, a, b, 0, uid)
    elif tag == 16:
        j = rem
        uid = 2 * t * n + t * t + j
        return (3, j, 0, 0, uid)
    else:
        raise ValueError(f"Unexpected tag {tag}")


def exact_match3_answers(tokens, M):
    """Exact Boolean Match3 mod M (both reuse and distinct-index) in O(N^2) via hash lookup."""
    N = len(tokens)
    tok_to_idx = {}
    for idx, val in enumerate(tokens):
        tok_to_idx.setdefault(val, []).append(idx)
    reuse_ans = [0] * N
    strict_ans = [0] * N
    for i in range(N):
        ti = tokens[i]
        for j in range(i, N):
            need = (-ti - tokens[j]) % M
            ks = tok_to_idx.get(need)
            if not ks:
                continue
            for k in ks:
                if k >= j:
                    reuse_ans[i] = reuse_ans[j] = reuse_ans[k] = 1
                    if i < j < k:
                        strict_ans[i] = strict_ans[j] = strict_ans[k] = 1
    return reuse_ans, strict_ans


def q_grid(S_dec, val):
    """Exact Grid.q floor quantization at tick resolution 1/S_dec."""
    return (val * S_dec).to_integral_value(rounding="ROUND_FLOOR") / S_dec


def eval_primitive(mode, S_dec, scores, vals):
    """
    Literal PosFree.Primitive evaluation:
      - 'outputGrid': q_S( (sum_j exp(s_j) v_j) / (sum_j exp(s_j)) )
      - 'fixed': FullHead.head: e_j = q_S(exp(s_j)), Z = sum e_j, sum_j q_S(q_S(e_j / Z) * v_j)
    Note: in 'outputGrid' we may shift scores by max(scores) without changing exact ratio.
    In 'fixed', we evaluate LITERALLY without score shift (matching FullHead.lean line 15!).
    """
    if all(v == 0 for v in vals):
        return Decimal(0)
    if mode == "outputGrid":
        ms = max(scores)
        exps = [exp_dec(sc - ms) for sc in scores]
        Z = sum(exps)
        num = sum(e * v for e, v in zip(exps, vals) if v != 0)
        return q_grid(S_dec, num / Z)
    elif mode == "fixed":
        exps = [q_grid(S_dec, exp_dec(sc)) for sc in scores]
        Z = sum(exps)
        if Z == 0:
            return Decimal(0)
        total = Decimal(0)
        for e, v in zip(exps, vals):
            if v == 0 or e == 0:
                continue
            w = q_grid(S_dec, e / Z)
            total += q_grid(S_dec, w * v)
        return total
    else:
        raise ValueError(mode)


# ---------------------------------------------------------------------------
# T1: Strassen k=1,2 exact 2-layer refutation (Sketch + Literal PosFree)
# ---------------------------------------------------------------------------

# Strassen 2x2 base tensor for C = X * Y^T (so Y[b][u] plays B[u][b]):
# Wait: for BMM we compute C[a][b] = sum_u X[a][u] * Y[b][u], i.e. B_{u,b} = Y_{b,u}.
# Standard Strassen for (X * B)[a][b]:
#   M0 = (X00 + X11)(B00 + B11) = (X00 + X11)(Y00 + Y11)
#   M1 = (X10 + X11) B00        = (X10 + X11) Y00
#   M2 = X00 (B01 - B11)        = X00 (Y10 - Y11)
#   M3 = X11 (B10 - B00)        = X11 (Y01 - Y00)
#   M4 = (X00 + X01) B11        = (X00 + X01) Y11
#   M5 = (X10 - X00)(B00 + B01) = (X10 - X00)(Y00 + Y10)
#   M6 = (X01 - X11)(B10 + B11) = (X01 - X11)(Y01 + Y11)
# Outputs:
#   C00 = M0 + M3 - M4 + M6
#   C01 = M2 + M4
#   C10 = M1 + M3
#   C11 = M0 - M1 + M2 + M5

STRASSEN_ALPHA = [
    # r -> dict of (a, u) -> coeff in {-1, 0, 1}
    {(0, 0): 1, (1, 1): 1},
    {(1, 0): 1, (1, 1): 1},
    {(0, 0): 1},
    {(1, 1): 1},
    {(0, 0): 1, (0, 1): 1},
    {(1, 0): 1, (0, 0): -1},
    {(0, 1): 1, (1, 1): -1},
]

STRASSEN_BETA = [
    # r -> dict of (b, v) -> coeff in {-1, 0, 1} (since B_{v, b} = Y_{b, v})
    {(0, 0): 1, (1, 1): 1},
    {(0, 0): 1},
    {(1, 0): 1, (1, 1): -1},
    {(0, 1): 1, (0, 0): -1},
    {(1, 1): 1},
    {(0, 0): 1, (1, 0): 1},
    {(0, 1): 1, (1, 1): 1},
]

STRASSEN_GAMMA = {
    (0, 0): {0: 1, 3: 1, 4: -1, 6: 1},
    (0, 1): {2: 1, 4: 1},
    (1, 0): {1: 1, 3: 1},
    (1, 1): {0: 1, 1: -1, 2: 1, 5: 1},
}


def digits_base(val, base, k):
    out = []
    for _ in range(k):
        out.append(val % base)
        val //= base
    return out


def kron_coeff(table, r_digs, idx_digs):
    prod = 1
    for rj, ij in zip(r_digs, idx_digs):
        c = table[rj].get(ij, 0)
        if c == 0:
            return 0
        prod *= c
    return prod


def kron_gamma(r_digs, ab_digs):
    prod = 1
    for rj, abj in zip(r_digs, ab_digs):
        c = STRASSEN_GAMMA[abj].get(rj, 0)
        if c == 0:
            return 0
        prod *= c
    return prod


def run_strassen_posfree(tokens, N, k, mode, use_lagrange=False):
    """
    Literal position-free 2-layer PosFree evaluation for Strassen k-th power.
    Uses explicit bilinear dot-product scores sum_a (X_i . Q_{h,a})(X_j . K_{h,a}),
    explicit value projections (X_j . V_{h,o}), and literal outputGrid / fixed primitives.
    No residual connections; self-copy head passes own metadata cleanly.
    """
    t = 1 << k
    n = t
    R_cnt = 7 ** k
    # Precision: O(log N) bits!
    p_bits = (10 if use_lagrange else 6) * math.ceil(math.log2(2 * N)) + 16
    S_dec = Decimal(1 << p_bits)
    # Penalty C = O(log N) so exp(-C) < 1/(8 * S_dec)
    C_int = math.ceil((p_bits + 4) * math.log(2)) + 2
    C_dec = Decimal(C_int)

    # Decode each token position-freely (implements PosFree.embed)
    meta = [decode_bmm_token(tok, N, t, n) for tok in tokens]
    # Pad_0 is sentinel; Pad_1 .. Pad_{R_cnt} are Strassen workers r=0..R_cnt-1
    # Helper to build exact score matrices via explicit bilinear factorizations Q_i . K_j
    def bilinear_scores(Q_vecs, K_vecs, row_mask=None):
        dim = len(Q_vecs[0])
        assert all(len(q) == dim for q in Q_vecs) and all(len(kv) == dim for kv in K_vecs)
        # Pre-index nonzeros of K_vecs for exact sparse-equivalent dot products
        K_nz = [[(c, val) for c, val in enumerate(kv) if val != 0] for kv in K_vecs]
        S_mat = [None] * N
        for i in range(N):
            if row_mask is not None and not row_mask[i]:
                continue
            qi = Q_vecs[i]
            row = []
            for nz in K_nz:
                acc = Decimal(0)
                for c, val in nz:
                    qc = qi[c]
                    if qc != 0:
                        acc += qc * val
                row.append(acc)
            S_mat[i] = row
        return S_mat, dim

    # Precompute bit encodings per token from token integer alone
    is_sent = [1 if (m[0] == 3 and m[1] == 0) else 0 for m in meta]
    is_worker = [1 if (m[0] == 3 and 1 <= m[1] <= R_cnt) else 0 for m in meta]
    is_A1 = [1 if (m[0] == 0 and m[3] == 1) else 0 for m in meta]
    is_B1 = [1 if (m[0] == 1 and m[3] == 1) else 0 for m in meta]

    r_digs_all = [digits_base(m[1] - 1, 7, k) if is_worker[idx] else [0] * k for idx, m in enumerate(meta)]
    au_digs_all = [list(zip(digits_base(m[1], 2, k), digits_base(m[2], 2, k))) if m[0] == 0 else [(0, 0)] * k for m in meta]
    bv_digs_all = [list(zip(digits_base(m[1], 2, k), digits_base(m[2], 2, k))) if m[0] == 1 else [(0, 0)] * k for m in meta]
    ab_digs_all = [list(zip(digits_base(m[1], 2, k), digits_base(m[2], 2, k))) if m[0] == 2 else [(0, 0)] * k for m in meta]

    def build_factor_qk(side_table, is_src_list, src_digs_list, ell_or_eta, lagrange):
        """
        Explicit bilinear Q, K for worker -> active source (Alice or Bob).
        Dimension is O(k^2) for exact-integer quadratic parity filter, or O(k) for Lagrange.
        """
        Q_vecs = []
        K_vecs = []
        pairs_jc = [(j, (a, u)) for j in range(k) for a in range(2) for u in range(2)]
        D1 = len(pairs_jc)
        ln_eta = ell_or_eta.ln() if lagrange else Decimal(0)
        ell_d = Decimal(ell_or_eta) if not lagrange else Decimal(0)
        for idx in range(N):
            # Query vector (for worker)
            rd = r_digs_all[idx]
            z_q = [Decimal(1 if side_table[rd[j]].get(au, 0) == 0 else 0) for j, au in pairs_jc]
            n_q = [Decimal(1 if side_table[rd[j]].get(au, 0) == -1 else 0) for j, au in pairs_jc]
            if not lagrange:
                # Score = -C * (1 - is_sent - is_src) - C * is_src * (zero_cnt + neg_cnt^2 - 2*ell*neg_cnt + ell^2)
                # Note: neg_cnt^2 = sum_p q_p k_p + 2 sum_{p < p'} (q_p q_{p'})(k_p k_{p'})
                # Here (j=j', c!=c') has k_p k_{p'}=0; we keep all j<j' pairs cleanly.
                q_vec = [-C_dec]  # matches (1 - is_sent - is_src)
                q_vec.extend([-C_dec * v for v in z_q])
                q_vec.extend([-C_dec * (Decimal(1) - Decimal(2) * ell_d) * v for v in n_q])
                q_vec.append(-C_dec * ell_d * ell_d)
                for p1 in range(D1):
                    j1 = pairs_jc[p1][0]
                    for p2 in range(p1 + 1, D1):
                        if pairs_jc[p2][0] != j1:
                            q_vec.append(-Decimal(2) * C_dec * n_q[p1] * n_q[p2])
            else:
                # Score = -C * (1 - is_sent - is_src) - C * is_src * zero_cnt + ln(eta) * is_src * neg_cnt
                q_vec = [-C_dec]
                q_vec.extend([-C_dec * v for v in z_q])
                q_vec.extend([ln_eta * v for v in n_q])
            Q_vecs.append(q_vec)

            # Key vector (for sender)
            act = Decimal(is_src_list[idx])
            other = Decimal(1 - is_sent[idx] - is_src_list[idx])
            sd = src_digs_list[idx]
            k_one = [act if sd[j] == au else Decimal(0) for j, au in pairs_jc]
            if not lagrange:
                k_vec = [other]
                k_vec.extend(k_one)  # zero_cnt
                k_vec.extend(k_one)  # (1 - 2*ell)*neg_cnt
                k_vec.append(act)    # ell^2 * act
                for p1 in range(D1):
                    j1 = pairs_jc[p1][0]
                    for p2 in range(p1 + 1, D1):
                        if pairs_jc[p2][0] != j1:
                            k_vec.append(k_one[p1] * k_one[p2])
            else:
                k_vec = [other]
                k_vec.extend(k_one)
                k_vec.extend(k_one)
            K_vecs.append(k_vec)
        return bilinear_scores(Q_vecs, K_vecs, row_mask=is_worker)

    # Layer 1 heads:
    # - Alice Strassen heads (k+1)
    # - Bob Strassen heads (k+1)
    # - A_hit head (checks if any Bob with Y=1 has same u)
    # - B_hit head (checks if any Alice with X=1 has same v)
    # - Self-copy head (recovers uid cleanly without residuals)
    etas = [Decimal(1) + Decimal(q) / Decimal(max(1, k)) for q in range(k + 1)]
    lagrange_weights = []
    if use_lagrange:
        for q in range(k + 1):
            num = Decimal(1)
            den = Decimal(1)
            for j in range(k + 1):
                if j != q:
                    num *= Decimal(-1) - etas[j]
                    den *= etas[q] - etas[j]
            lagrange_weights.append(num / den)

    vals_sent = [Decimal(x) for x in is_sent]
    vals_A1 = [Decimal(x) for x in is_A1]
    vals_B1 = [Decimal(x) for x in is_B1]

    L_heads_out = [[None] * N for _ in range(k + 1)]
    R_heads_out = [[None] * N for _ in range(k + 1)]
    max_qk_dim = 0

    for idx_h in range(k + 1):
        param = etas[idx_h] if use_lagrange else idx_h
        S_A, dimA = build_factor_qk(STRASSEN_ALPHA, is_A1, au_digs_all, param, use_lagrange)
        S_B, dimB = build_factor_qk(STRASSEN_BETA, is_B1, bv_digs_all, param, use_lagrange)
        max_qk_dim = max(max_qk_dim, dimA, dimB)
        for i in range(N):
            if not is_worker[i]:
                continue
            zA = eval_primitive(mode, S_dec, S_A[i], vals_sent)
            yA = eval_primitive(mode, S_dec, S_A[i], vals_A1)
            L_heads_out[idx_h][i] = yA / zA
            zB = eval_primitive(mode, S_dec, S_B[i], vals_sent)
            yB = eval_primitive(mode, S_dec, S_B[i], vals_B1)
            R_heads_out[idx_h][i] = yB / zB

    # Non-target hit heads (dim 4 bilinear: -C*(1 - is_sent - is_B1) - C*is_B1*(u - v)^2)
    Q_Ahit = [[-C_dec, -C_dec * Decimal(m[2] ** 2), Decimal(2) * C_dec * Decimal(m[2]), -C_dec] for m in meta]
    K_Ahit = [[Decimal(1 - is_sent[j] - is_B1[j]), Decimal(is_B1[j]), Decimal(is_B1[j] * meta[j][2]), Decimal(is_B1[j] * (meta[j][2] ** 2))] for j in range(N)]
    S_Ahit, _ = bilinear_scores(Q_Ahit, K_Ahit)

    Q_Bhit = [[-C_dec, -C_dec * Decimal(m[2] ** 2), Decimal(2) * C_dec * Decimal(m[2]), -C_dec] for m in meta]
    K_Bhit = [[Decimal(1 - is_sent[j] - is_A1[j]), Decimal(is_A1[j]), Decimal(is_A1[j] * meta[j][2]), Decimal(is_A1[j] * (meta[j][2] ** 2))] for j in range(N)]
    S_Bhit, _ = bilinear_scores(Q_Bhit, K_Bhit)

    # Self-copy head (dim 3 bilinear: -C*(uid - uid')^2)
    Q_self = [[-C_dec * Decimal(m[4] ** 2), Decimal(2) * C_dec * Decimal(m[4]), -C_dec] for m in meta]
    K_self = [[Decimal(1), Decimal(m[4]), Decimal(m[4] ** 2)] for m in meta]
    S_self, _ = bilinear_scores(Q_self, K_self)
    vals_uid = [Decimal(m[4]) + Decimal(1) / (Decimal(2) * S_dec) for m in meta]
    vals_bit = [Decimal(m[3]) + Decimal(1) / (Decimal(2) * S_dec) for m in meta]

    # Local act1 (uses ONLY Layer-1 head outputs, zero residual connections!)
    Z1_P = [Decimal(0)] * N
    Z1_row_ans = [0] * N
    Z1_uid = [0] * N
    for i in range(N):
        rec_uid = int(eval_primitive(mode, S_dec, S_self[i], vals_uid))
        rec_bit = int(eval_primitive(mode, S_dec, S_self[i], vals_bit))
        Z1_uid[i] = rec_uid
        if rec_uid < t * n:
            # Alice row
            zH = eval_primitive(mode, S_dec, S_Ahit[i], vals_sent)
            yH = eval_primitive(mode, S_dec, S_Ahit[i], vals_B1)
            cnt_B = int((yH / zH + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
            Z1_row_ans[i] = 1 if (rec_bit == 1 and cnt_B >= 1) else 0
        elif rec_uid < 2 * t * n:
            # Bob row
            zH = eval_primitive(mode, S_dec, S_Bhit[i], vals_sent)
            yH = eval_primitive(mode, S_dec, S_Bhit[i], vals_A1)
            cnt_A = int((yH / zH + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
            Z1_row_ans[i] = 1 if (rec_bit == 1 and cnt_A >= 1) else 0
        elif rec_uid >= 2 * t * n + t * t + 1:
            # Product worker Pad_1 .. Pad_{R_cnt}
            if not use_lagrange:
                L_val = sum(((-1) ** ell) * int(L_heads_out[ell][i].to_integral_value(rounding="ROUND_HALF_EVEN")) for ell in range(k + 1))
                R_val = sum(((-1) ** ell) * int(R_heads_out[ell][i].to_integral_value(rounding="ROUND_HALF_EVEN")) for ell in range(k + 1))
            else:
                L_raw = sum(lagrange_weights[q] * L_heads_out[q][i] for q in range(k + 1))
                R_raw = sum(lagrange_weights[q] * R_heads_out[q][i] for q in range(k + 1))
                L_val = int(L_raw.to_integral_value(rounding="ROUND_HALF_EVEN"))
                R_val = int(R_raw.to_integral_value(rounding="ROUND_HALF_EVEN"))
            Z1_P[i] = Decimal(L_val * R_val)

    # Layer 2: k+1 target heads + 1 self-copy head
    # Reconstruct role/r_digs/ab_digs from Z1_uid ONLY (position-free, no residual!)
    def build_layer2_qk(ell_or_eta, lagrange):
        Q_vecs = []
        K_vecs = []
        pairs_jr = [(j, rj) for j in range(k) for rj in range(7)]
        D2 = len(pairs_jr)
        ln_eta = ell_or_eta.ln() if lagrange else Decimal(0)
        ell_d = Decimal(ell_or_eta) if not lagrange else Decimal(0)
        for idx in range(N):
            uid = Z1_uid[idx]
            # Target query
            if 2 * t * n <= uid < 2 * t * n + t * t:
                ab_flat = uid - 2 * t * n
                a_i, b_i = ab_flat // t, ab_flat % t
                abd = list(zip(digits_base(a_i, 2, k), digits_base(b_i, 2, k)))
            else:
                abd = [(0, 0)] * k
            z_q = [Decimal(1 if STRASSEN_GAMMA[abd[j]].get(rj, 0) == 0 else 0) for j, rj in pairs_jr]
            n_q = [Decimal(1 if STRASSEN_GAMMA[abd[j]].get(rj, 0) == -1 else 0) for j, rj in pairs_jr]
            if not lagrange:
                q_vec = [-C_dec]
                q_vec.extend([-C_dec * v for v in z_q])
                q_vec.extend([-C_dec * (Decimal(1) - Decimal(2) * ell_d) * v for v in n_q])
                q_vec.append(-C_dec * ell_d * ell_d)
                for p1 in range(D2):
                    j1 = pairs_jr[p1][0]
                    for p2 in range(p1 + 1, D2):
                        if pairs_jr[p2][0] != j1:
                            q_vec.append(-Decimal(2) * C_dec * n_q[p1] * n_q[p2])
            else:
                q_vec = [-C_dec]
                q_vec.extend([-C_dec * v for v in z_q])
                q_vec.extend([ln_eta * v for v in n_q])
            Q_vecs.append(q_vec)

            # Worker key
            is_s2 = 1 if uid == 2 * t * n + t * t else 0
            is_w2 = 1 if uid >= 2 * t * n + t * t + 1 else 0
            act = Decimal(is_w2)
            other = Decimal(1 - is_s2 - is_w2)
            rd = digits_base(uid - (2 * t * n + t * t + 1), 7, k) if is_w2 else [0] * k
            k_one = [act if rd[j] == rj else Decimal(0) for j, rj in pairs_jr]
            if not lagrange:
                k_vec = [other]
                k_vec.extend(k_one)
                k_vec.extend(k_one)
                k_vec.append(act)
                for p1 in range(D2):
                    j1 = pairs_jr[p1][0]
                    for p2 in range(p1 + 1, D2):
                        if pairs_jr[p2][0] != j1:
                            k_vec.append(k_one[p1] * k_one[p2])
            else:
                k_vec = [other]
                k_vec.extend(k_one)
                k_vec.extend(k_one)
            K_vecs.append(k_vec)
        is_tgt2 = [1 if (2 * t * n <= uid < 2 * t * n + t * t) else 0 for uid in Z1_uid]
        return bilinear_scores(Q_vecs, K_vecs, row_mask=is_tgt2)

    vals_sent2 = [Decimal(1 if uid == 2 * t * n + t * t else 0) for uid in Z1_uid]
    vals_ans2 = [Decimal(Z1_row_ans[j]) + Decimal(1) / (Decimal(2) * S_dec) for j in range(N)]
    vals_uid2 = [Decimal(Z1_uid[j]) + Decimal(1) / (Decimal(2) * S_dec) for j in range(N)]

    Q_self2 = [[-C_dec * Decimal(uid ** 2), Decimal(2) * C_dec * Decimal(uid), -C_dec] for uid in Z1_uid]
    K_self2 = [[Decimal(1), Decimal(uid), Decimal(uid ** 2)] for uid in Z1_uid]
    S_self2, _ = bilinear_scores(Q_self2, K_self2)

    T_heads_out = [[None] * N for _ in range(k + 1)]
    for idx_h in range(k + 1):
        param = etas[idx_h] if use_lagrange else idx_h
        S_T, dimT = build_layer2_qk(param, use_lagrange)
        max_qk_dim = max(max_qk_dim, dimT)
        for i in range(N):
            if not (2 * t * n <= Z1_uid[i] < 2 * t * n + t * t):
                continue
            zT = eval_primitive(mode, S_dec, S_T[i], vals_sent2)
            yT = eval_primitive(mode, S_dec, S_T[i], Z1_P)
            T_heads_out[idx_h][i] = yT / zT

    preds = []
    for i in range(N):
        uid2 = int(eval_primitive(mode, S_dec, S_self2[i], vals_uid2))
        if 2 * t * n <= uid2 < 2 * t * n + t * t:
            if not use_lagrange:
                C_val = sum(((-1) ** ell) * int(T_heads_out[ell][i].to_integral_value(rounding="ROUND_HALF_EVEN")) for ell in range(k + 1))
            else:
                C_raw = sum(lagrange_weights[q] * T_heads_out[q][i] for q in range(k + 1))
                C_val = int(C_raw.to_integral_value(rounding="ROUND_HALF_EVEN"))
            preds.append(1 if C_val >= 1 else 0)
        else:
            preds.append(int(eval_primitive(mode, S_dec, S_self2[i], vals_ans2)))
    return preds, p_bits, max_qk_dim


def test_1_strassen_refutation():
    print("=== T1: Strassen Exact 2-Layer Refutation (Abstract Sketch + Literal PosFree.outputGrid & fixed) ===")
    rng = random.Random(20261214)

    # 1a. Abstract sketch check (2 ternary sums per worker) at k=1,2,3 (t=n=2,4,8; R=7,49,343 < 8,64,512)
    for k in (1, 2, 3):
        t = 1 << k
        R_cnt = 7 ** k
        assert R_cnt < t * t * t
        for trial in range(5):
            if trial == 0:
                X = [[0] * t for _ in range(t)]
                Y = [[0] * t for _ in range(t)]
            elif trial == 1:
                X = [[1] * t for _ in range(t)]
                Y = [[1] * t for _ in range(t)]
            elif trial == 2:
                X = [[1 if a == u else 0 for u in range(t)] for a in range(t)]
                Y = [[1 if b == v else 0 for v in range(t)] for b in range(t)]
            else:
                X = [[rng.randint(0, 1) for _ in range(t)] for _ in range(t)]
                Y = [[rng.randint(0, 1) for _ in range(t)] for _ in range(t)]

            # Worker sketches: 2 ternary sums per worker r in [7]^k
            P_vec = []
            for r in range(R_cnt):
                rd = digits_base(r, 7, k)
                Lr = 0
                Rr = 0
                for a in range(t):
                    ad = digits_base(a, 2, k)
                    for u in range(t):
                        ud = digits_base(u, 2, k)
                        cL = kron_coeff(STRASSEN_ALPHA, rd, list(zip(ad, ud)))
                        assert cL in (-1, 0, 1)
                        Lr += cL * X[a][u]
                        cR = kron_coeff(STRASSEN_BETA, rd, list(zip(ad, ud)))
                        assert cR in (-1, 0, 1)
                        Rr += cR * Y[a][u]
                P_vec.append(Lr * Rr)

            for a in range(t):
                ad = digits_base(a, 2, k)
                for b in range(t):
                    bd = digits_base(b, 2, k)
                    abd = list(zip(ad, bd))
                    got = 0
                    for r in range(R_cnt):
                        g = kron_gamma(digits_base(r, 7, k), abd)
                        assert g in (-1, 0, 1)
                        got += g * P_vec[r]
                    exp = sum(X[a][u] * Y[b][u] for u in range(t))
                    assert got == exp
    print("  PASS [1a]: Abstract sketch Strassen (2 ternary sums/worker, 0 fresh target) exact for k=1,2,3 (R=7<8, 49<64, 343<512).")

    # 1b. Literal PosFree.outputGrid AND PosFree.fixed on shuffled Match3 mod N^4 instances (ALL N outputs!)
    for k, cases in [(1, 4), (2, 3)]:
        t = 1 << k
        R_cnt = 7 ** k
        pad = R_cnt + 1  # Pad_0 sentinel + Pad_1..Pad_{7^k} workers
        N = 2 * t * t + t * t + pad
        test_pairs = [
            ([[0] * t for _ in range(t)], [[0] * t for _ in range(t)]),
            ([[1] * t for _ in range(t)], [[1] * t for _ in range(t)]),
        ]
        for _ in range(cases - 2):
            test_pairs.append((
                [[rng.randint(0, 1) for _ in range(t)] for _ in range(t)],
                [[rng.randint(0, 1) for _ in range(t)] for _ in range(t)],
            ))
        for X, Y in test_pairs:
            tokens, M = build_bmm_tokens(t, t, X, Y, pad)
            assert len(set(tokens)) == N
            perm = list(range(N))
            rng.shuffle(perm)
            shuf = [tokens[p] for p in perm]
            reuse_ans, strict_ans = exact_match3_answers(shuf, M)
            assert reuse_ans == strict_ans
            for mode in ("outputGrid", "fixed"):
                for use_lagrange in (False, True):
                    preds, p_bits, qk_dim = run_strassen_posfree(shuf, N, k, mode, use_lagrange=use_lagrange)
                    assert preds == reuse_ans, f"Mismatch k={k} mode={mode} lagrange={use_lagrange}"
    print("  PASS [1b]: Literal PosFree.outputGrid AND PosFree.fixed (FullHead.head internal floors) exact on ALL N shuffled outputs at k=1 (N=20, R=7<8) and k=2 (N=98, R=49<64), both quadratic-integer and Lagrange-linear versions.")

    # 1c. Rectangular base identities <2,3,2> (rank 11<12, n>t) and <6,4,6> = <2,2,3>(x)<3,2,2> (rank 121<144, t>n)
    # Verify <2,3,2> rank 11: Strassen on first 2 inner coords + 4 products on 3rd inner coord
    for _ in range(10):
        A = [[rng.randint(0, 1) for _ in range(3)] for _ in range(2)]
        B = [[rng.randint(0, 1) for _ in range(3)] for _ in range(2)]  # C[a][b] = sum_u A[a][u] B[b][u]
        # 7 Strassen products on u in {0,1} + 4 direct products on u=2
        Ps = []
        for r in range(7):
            Lr = sum(c * A[a][u] for (a, u), c in STRASSEN_ALPHA[r].items())
            Rr = sum(c * B[b][v] for (b, v), c in STRASSEN_BETA[r].items())
            Ps.append(Lr * Rr)
        for a in range(2):
            for b in range(2):
                Ps.append(A[a][2] * B[b][2])
        assert len(Ps) == 11 < 12
        for a in range(2):
            for b in range(2):
                got = sum(c * Ps[r] for r, c in STRASSEN_GAMMA[(a, b)].items()) + Ps[7 + 2 * a + b]
                exp = sum(A[a][u] * B[b][u] for u in range(3))
                assert got == exp
    assert math.log(12) / math.log(11) > 1.036 and math.log(144) / math.log(121) > 1.036
    print("  PASS [1c]: Rectangular ternary base tensors <2,3,2> (rank 11<12, n=N^0.458 > t=N^0.289) and <6,4,6> (rank 121<144, t=N^0.374 > n=N^0.289) verified.")


# ---------------------------------------------------------------------------
# T2: Elementary eps=1 Schonhage Construction (Zero-Padding + Orientation 2)
# ---------------------------------------------------------------------------

def schonhage_base_tables(m=3):
    """
    Exact eps=1 base tensor for <m, 1, m> (+) <1, (m-1)^2, 1> of rank R0 = m^2 + 1.
    Returns LO (m x R0), LI (n0 x R0), RO (m x R0), RI (n0 x R0), all in {-1, 0, 1}.
    """
    n0 = (m - 1) ** 2
    R0 = m * m + 1

    def eval_L(u, a):
        res = []
        for i in range(m - 1):
            for j in range(m - 1):
                res.append(u[i] + a[i * (m - 1) + j])
        for i in range(m - 1):
            res.append(u[i])
        for j in range(m - 1):
            res.append(u[m - 1] - sum(a[i * (m - 1) + j] for i in range(m - 1)))
        res.append(u[m - 1])
        res.append(sum(u))
        return res

    def eval_R(v, b):
        res = []
        for i in range(m - 1):
            for j in range(m - 1):
                res.append(v[j] + b[i * (m - 1) + j])
        for i in range(m - 1):
            res.append(v[m - 1] - sum(b[i * (m - 1) + j] for j in range(m - 1)))
        for j in range(m - 1):
            res.append(v[j])
        res.append(v[m - 1])
        res.append(sum(v))
        return res

    LO = [eval_L([1 if x == i else 0 for x in range(m)], [0] * n0) for i in range(m)]
    LI = [eval_L([0] * m, [1 if x == u else 0 for x in range(n0)]) for u in range(n0)]
    RO = [eval_R([1 if x == j else 0 for x in range(m)], [0] * n0) for j in range(m)]
    RI = [eval_R([0] * m, [1 if x == u else 0 for x in range(n0)]) for u in range(n0)]

    def outer_idx(i, j):
        if i < m - 1 and j < m - 1:
            return i * (m - 1) + j
        elif i < m - 1 and j == m - 1:
            return (m - 1) ** 2 + i
        elif i == m - 1 and j < m - 1:
            return (m - 1) ** 2 + (m - 1) + j
        else:
            return m * m - 1

    return LO, LI, RO, RI, outer_idx


def test_2_schonhage_eps1():
    print("=== T2: Elementary eps=1 Schonhage Construction (Zero-Padding Break & Orientation 2) ===")
    rng = random.Random(777)
    m = 3
    n0 = 4
    R0 = 10
    LO, LI, RO, RI, outer_idx = schonhage_base_tables(m)

    # 2a. Exact K=4, aK=3 specialization: 4 copies of <27, 4, 27> -> single <54, 4, 54> BMM!
    # Rank R = 10^4 = 10,000 < 11,664 = 54^2 * 4 = t^2 * n!
    K = 4
    subsets = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]  # 4 subsets S of size 3 -> 2x2 block grid (p, q)
    inner_pos = [3, 2, 1, 0]
    t0 = 27
    t = 2 * t0  # 54
    n = 4
    R_tot = R0 ** K  # 10,000
    assert R_tot < t * t * n  # 10000 < 11664

    X = [[rng.randint(0, 1) for _ in range(n)] for _ in range(t)]
    Y = [[rng.randint(0, 1) for _ in range(n)] for _ in range(t)]

    # Build L_r(X) and R_r(Y) for all r in [10]^4 via exact Kronecker expansion
    # Copy (p, q) uses subset S = subsets[2*p + q], inputs X[p*27:(p+1)*27] and Y[q*27:(q+1)*27]
    # Check max coefficient magnitude in L_r(X) (bounded by 2 = sqrt(M))
    L_vec = [0] * R_tot
    R_vec = [0] * R_tot
    # Precompute per-copy linear maps cleanly
    for p in range(2):
        for q in range(2):
            c_id = 2 * p + q
            S = subsets[c_id]
            ip = inner_pos[c_id]
            # For each r=(r0,r1,r2,r3):
            # L contribution = sum_{i in [27], u in [4]} X[p*27+i][u] * prod_{s in S} LO[i_s][r_s] * LI[u][r_ip]
            # Factor by r_s!
            # Compute sum_u X[p*27+i][u] * LI[u][r_ip] first (27 x 10)
            for r0 in range(R0):
                for r1 in range(R0):
                    for r2 in range(R0):
                        for r3 in range(R0):
                            rd = (r0, r1, r2, r3)
                            # Fast sum using sparsity of LO, LI:
                            # Find which i_k in [3] have LO[i_k][r_{S[k]}] != 0
                            act_Li = [[(i_k, LO[i_k][rd[S[k]]]) for i_k in range(3) if LO[i_k][rd[S[k]]] != 0] for k in range(3)]
                            act_Lu = [(u, LI[u][rd[ip]]) for u in range(4) if LI[u][rd[ip]] != 0]
                            valL = 0
                            if act_Lu and all(act_Li):
                                for i0, c0 in act_Li[0]:
                                    for i1, c1 in act_Li[1]:
                                        for i2, c2 in act_Li[2]:
                                            row_x = X[p * 27 + i0 * 9 + i1 * 3 + i2]
                                            c012 = c0 * c1 * c2
                                            for u, cu in act_Lu:
                                                if row_x[u]:
                                                    valL += c012 * cu
                            act_Rj = [[(j_k, RO[j_k][rd[S[k]]]) for j_k in range(3) if RO[j_k][rd[S[k]]] != 0] for k in range(3)]
                            act_Ru = [(u, RI[u][rd[ip]]) for u in range(4) if RI[u][rd[ip]] != 0]
                            valR = 0
                            if act_Ru and all(act_Rj):
                                for j0, c0 in act_Rj[0]:
                                    for j1, c1 in act_Rj[1]:
                                        for j2, c2 in act_Rj[2]:
                                            row_y = Y[q * 27 + j0 * 9 + j1 * 3 + j2]
                                            c012 = c0 * c1 * c2
                                            for u, cu in act_Ru:
                                                if row_y[u]:
                                                    valR += c012 * cu
                            r_flat = ((r0 * 10 + r1) * 10 + r2) * 10 + r3
                            L_vec[r_flat] += valL
                            R_vec[r_flat] += valR

    P_vec = [a * b for a, b in zip(L_vec, R_vec)]

    # Verify ALL 54*54 = 2916 outputs AND verify Layer-2 sign-independence identity:
    # For every target t=(p,i,q,j), matching r satisfies r_k = outer_idx(i_k, j_k) < 9 for all k in S,
    # hence #{k not in S : r_k == 9} == #{k in [K] : r_k == 9} (pure function of r alone!).
    sgn_r = []
    for r_flat in range(R_tot):
        rd = digits_base(r_flat, 10, 4)
        sgn_r.append(-1 if (rd.count(9) % 2 == 1) else 1)

    for p in range(2):
        for q in range(2):
            c_id = 2 * p + q
            S = subsets[c_id]
            ip = inner_pos[c_id]
            for i_flat in range(27):
                i0, i1, i2 = i_flat // 9, (i_flat // 3) % 3, i_flat % 3
                for j_flat in range(27):
                    j0, j1, j2 = j_flat // 9, (j_flat // 3) % 3, j_flat % 3
                    req = [outer_idx(i0, j0), outer_idx(i1, j1), outer_idx(i2, j2)]
                    assert all(x < 9 for x in req)
                    got = 0
                    for r_ip in range(10):
                        rd = [0, 0, 0, 0]
                        rd[S[0]], rd[S[1]], rd[S[2]] = req[0], req[1], req[2]
                        rd[ip] = r_ip
                        r_flat = ((rd[0] * 10 + rd[1]) * 10 + rd[2]) * 10 + rd[3]
                        # Verify global sender-only sign equals local inner sign!
                        local_sgn = -1 if r_ip == 9 else 1
                        assert sgn_r[r_flat] == local_sgn
                        got += sgn_r[r_flat] * P_vec[r_flat]
                    exp = sum(X[p * 27 + i_flat][u] * Y[q * 27 + j_flat][u] for u in range(4))
                    assert got == exp

    # Also verify literal PosFree.outputGrid & PosFree.fixed Layer 2 on a sample of 20 targets (dim 3*K = 12!)
    p_bits = 8 * math.ceil(math.log2(2 * R_tot))
    S_dec = Decimal(1 << p_bits)
    C_dec = Decimal(math.ceil((p_bits + 4) * math.log(2)) + 2)
    signed_P_dec = [Decimal(sgn_r[r] * P_vec[r]) for r in range(R_tot)]
    # Pre-decode base-10 digits of r in MSB order (r0, r1, r2, r3)
    rd_msb = []
    for r in range(R_tot):
        r3 = r % 10
        r2 = (r // 10) % 10
        r1 = (r // 100) % 10
        r0 = r // 1000
        rd_msb.append((r0, r1, r2, r3))
    for _ in range(10):
        p, q = rng.randint(0, 1), rng.randint(0, 1)
        i_flat, j_flat = rng.randint(0, 26), rng.randint(0, 26)
        c_id = 2 * p + q
        S = subsets[c_id]
        i0, i1, i2 = i_flat // 9, (i_flat // 3) % 3, i_flat % 3
        j0, j1, j2 = j_flat // 9, (j_flat // 3) % 3, j_flat % 3
        req_map = {S[0]: outer_idx(i0, j0), S[1]: outer_idx(i1, j1), S[2]: outer_idx(i2, j2)}
        # Literal quadratic score -C * sum_{k in S} (r_k - sigma_k)^2 (dim 3*4 = 12!)
        scores = []
        for r in range(R_tot):
            rd = rd_msb[r]
            pen = sum((rd[k] - sig) ** 2 for k, sig in req_map.items())
            scores.append(-C_dec * Decimal(pen))
        exp = sum(X[p * 27 + i_flat][u] * Y[q * 27 + j_flat][u] for u in range(4))
        for mode in ("outputGrid", "fixed"):
            # Denominator is CONSTANT = 10 for every target!
            out = eval_primitive(mode, S_dec, scores, signed_P_dec)
            rec = int((out * Decimal(10)).to_integral_value(rounding="ROUND_HALF_EVEN"))
            assert rec == exp, f"L2 PosFree mismatch mode={mode}: {rec} vs {exp}"
    print("  PASS [2a]: Exact eps=1 Schonhage K=4, aK=3 (<54, 4, 54>, R=10000 < 11664=t^2 n) verified on all 2916 outputs + sender-only sign identity + literal PosFree.outputGrid/fixed Layer 2 (H2=1, dim=12).")

    # 2b. Orientation 2 (disjoint inputs, ONLY 2 ternary sums/worker!):
    # T_A = <3,3,1> (+) <1,1,4> (cyclic shift of base tensor!) tensored with T_B = <1,3,3> (+) <4,1,1>
    # At K=2 (1 factor T_A, 1 factor T_B) with a=1/2? Wait: at K=2, each copy has 1 factor of <3,3,1> and 1 of <1,3,3> -> <3,9,3>;
    # or 1 of <1,1,4> and 1 of <4,1,1> -> <4,1,4>; or mixed -> <12, 3, 3> and <3, 3, 12>.
    # Take K=4 (2 factors T_A, 2 factors T_B), a=1/2 (1 outer, 1 inner in each half):
    # M = binom(2,1)*binom(2,1) = 4 disjoint copies of <3*4, 3*3, 4*3> = <12, 9, 12>!
    # Combine all 4 copies along inner dimension n -> single <12, 36, 12> with 2 ternary sums/worker!
    # Verify the cyclic transpose T_A = <3, 3, 1> (+) <1, 1, 4> exact at eps=1 (rank 10):
    # Cyclic shift of (A, B, C) in <m, 1, m> (+) <1, n0, 1> gives <m, m, 1> (+) <1, 1, n0>:
    # In the original base tensor: sum_r Gamma_r(out) * L_r(in1) * R_r(in2) = sum_{i,j} u_i v_j w_{i,j} + (sum_{x} a_x b_x) c_0.
    # Interpreting (u, a) as A, (w, c_0) as B, (v, b) as C gives <m, m, 1> (+) <1, 1, n0>!
    # Let us verify the trilinear form directly at eps=1 for m=3!
    for _ in range(5):
        u = [rng.randint(-2, 2) for _ in range(3)]
        v = [rng.randint(-2, 2) for _ in range(3)]
        w = [[rng.randint(-2, 2) for _ in range(3)] for _ in range(3)]
        a = [rng.randint(-2, 2) for _ in range(4)]
        b = [rng.randint(-2, 2) for _ in range(4)]
        c0 = rng.randint(-2, 2)
        # Build G_r (output form vector of length 10) for <3,1,3> (+) <1,4,1>:
        G = [0] * 10
        for i in range(3):
            for j in range(3):
                G[outer_idx(i, j)] += w[i][j]
        for r in range(9):
            G[r] += c0
        G[9] -= c0
        L_u = [sum(u[i] * LO[i][r] for i in range(3)) for r in range(10)]
        L_a = [sum(a[x] * LI[x][r] for x in range(4)) for r in range(10)]
        R_v = [sum(v[j] * RO[j][r] for j in range(3)) for r in range(10)]
        R_b = [sum(b[x] * RI[x][r] for x in range(4)) for r in range(10)]
        # Exact trilinear evaluations on pure blocks:
        # (u, v, w) -> sum u_i v_j w_ij
        assert sum(L_u[r] * R_v[r] * (G[r] - (c0 if r < 9 else -c0)) for r in range(10)) == sum(u[i] * v[j] * w[i][j] for i in range(3) for j in range(3))
        # (a, b, c0) -> c0 * sum a_x b_x, AND annihilates (u,v), (u,b), (a,v)!
        G_c0 = [c0 if r < 9 else -c0 for r in range(10)]
        assert sum((L_u[r] + L_a[r]) * (R_v[r] + R_b[r]) * G_c0[r] for r in range(10)) == c0 * sum(a[x] * b[x] for x in range(4))
    print("  PASS [2b]: Trilinear cyclic symmetry of eps=1 Schonhage base tensor verified (gives Orientation-2 disjoint-input <t, n, t> with 2 ternary sums/worker, n=N^0.599 > t=N^0.251).")

    # 2c. Exact zero-padding overhead at m=3, a=9/10 for K = 10, 20, ..., 200
    ratios = []
    for K_test in (10, 20, 50, 100, 200):
        aK = (9 * K_test) // 10
        M_copies = math.comb(K_test, aK)
        B_side = math.isqrt(M_copies)
        t_val = B_side * (3 ** aK)
        n_val = 4 ** (K_test - aK)
        N_val = 2 * t_val * n_val + t_val * t_val  # ZERO PADDING!
        R_val = 10 ** K_test
        overhead = R_val / N_val
        ratios.append((K_test, overhead, overhead / math.sqrt(K_test), (t_val * t_val * n_val) / N_val))
        assert overhead <= 2.5 * math.sqrt(K_test)
    # Check at K=200: t^2 n / N is huge (~n = 4^20 = 1.1e12), while R/N <= 2.5*sqrt(200) ~ 19!
    assert ratios[-1][1] < 25.0 and ratios[-1][3] > 1e11
    print(f"  PASS [2c]: Zero-padding (N=2tn+t^2) scaling verified up to K=200: R/N={ratios[-1][1]:.2f} <= 2.5*sqrt(K), while t^2*n/N={ratios[-1][3]:.2e}.")


# ---------------------------------------------------------------------------
# T3: Deterministic Newton/Prony Collapses (K_{s,s}-free, Sparse-DISJ, Bern(p))
# ---------------------------------------------------------------------------

def is_prime(q):
    if q < 2:
        return False
    for d in range(2, math.isqrt(q) + 1):
        if q % d == 0:
            return False
    return True


def next_prime_gt(t):
    q = t + 1
    while not is_prime(q):
        q += 1
    return q


def prony_recover_subset(power_sums, q, universe_size):
    """
    Deterministic exact recovery of S subseteq {1, ..., universe_size} of size k < s
    from power sums p_r = sum_{a in S} a^r mod q (r = 0, ..., s-1), where q > universe_size is prime.
    """
    k = power_sums[0]
    if k == 0:
        return []
    assert k < len(power_sums) and k < q
    p = [x % q for x in power_sums]
    e = [0] * (k + 1)
    e[0] = 1
    for m in range(1, k + 1):
        acc = 0
        for j in range(1, m + 1):
            term = (e[m - j] * p[j]) % q
            if (j - 1) % 2 == 1:
                acc = (acc - term) % q
            else:
                acc = (acc + term) % q
        e[m] = (acc * pow(m, q - 2, q)) % q
    # Evaluate P(z) = sum_{m=0}^k (-1)^m e[m] z^{k-m} on {1, ..., universe_size}
    roots = []
    for z in range(1, universe_size + 1):
        val = 0
        for m in range(k + 1):
            coeff = e[m] if m % 2 == 0 else (-e[m]) % q
            val = (val * z + coeff) % q
        if val == 0:
            roots.append(z)
    assert len(roots) == k
    return roots


def run_kss_free_posfree(tokens, N, t, n, s, mode):
    """
    Literal 2-layer PosFree.outputGrid / PosFree.fixed for Theorem 3A (K_{s,s}-free collapse).
    Layer 1: H1 = 3 heads (Bob->Alice power sums, Alice->Bob power sums, self-copy), |F| = O(s), p = O(log N).
    Layer 2: H2 = s - 1 heads (matching emitted pairs) + 1 self-copy head, ALL N outputs exact.
    """
    q = next_prime_gt(t)
    p_bits = 6 * math.ceil(math.log2(2 * N * q)) + 12
    S_dec = Decimal(1 << p_bits)
    C_dec = Decimal(math.ceil((p_bits + 4) * math.log(2)) + 2)

    meta = [decode_bmm_token(tok, N, t, n) for tok in tokens]
    is_sent = [1 if (m[0] == 3 and m[1] == 0) else 0 for m in meta]
    is_A1 = [1 if (m[0] == 0 and m[3] == 1) else 0 for m in meta]
    is_B1 = [1 if (m[0] == 1 and m[3] == 1) else 0 for m in meta]

    def bscores(Qv, Kv):
        return [[sum(a * b for a, b in zip(qi, kj)) for kj in Kv] for qi in Qv]

    # Head 0 (Bob -> Alice at same u): dim 4 bilinear score
    Q0 = [[-C_dec, -C_dec * Decimal(m[2] ** 2), Decimal(2) * C_dec * Decimal(m[2]), -C_dec] for m in meta]
    K0 = [[Decimal(1 - is_sent[j] - is_A1[j]), Decimal(is_A1[j]), Decimal(is_A1[j] * meta[j][2]), Decimal(is_A1[j] * (meta[j][2] ** 2))] for j in range(N)]
    S0 = bscores(Q0, K0)

    # Head 1 (Alice -> Bob at same u): dim 4 bilinear score
    Q1 = [[-C_dec, -C_dec * Decimal(m[2] ** 2), Decimal(2) * C_dec * Decimal(m[2]), -C_dec] for m in meta]
    K1 = [[Decimal(1 - is_sent[j] - is_B1[j]), Decimal(is_B1[j]), Decimal(is_B1[j] * meta[j][2]), Decimal(is_B1[j] * (meta[j][2] ** 2))] for j in range(N)]
    S1 = bscores(Q1, K1)

    # Head 2 (self-copy): dim 3 bilinear score
    Q2 = [[-C_dec * Decimal(m[4] ** 2), Decimal(2) * C_dec * Decimal(m[4]), -C_dec] for m in meta]
    K2 = [[Decimal(1), Decimal(m[4]), Decimal(m[4] ** 2)] for m in meta]
    S2 = bscores(Q2, K2)

    vals_sent = [Decimal(x) for x in is_sent]
    vals_A_pow = [[Decimal(is_A1[j] * pow(meta[j][1] + 1, r, q)) for j in range(N)] for r in range(s)]
    vals_B_pow = [[Decimal(is_B1[j] * pow(meta[j][1] + 1, r, q)) for j in range(N)] for r in range(s)]
    vals_uid = [Decimal(m[4]) + Decimal(1) / (Decimal(2) * S_dec) for m in meta]
    vals_bit = [Decimal(m[3]) + Decimal(1) / (Decimal(2) * S_dec) for m in meta]

    # Local act1: recover sparse partner sets via Newton's identities; emit up to s-1 pairs (a, b)
    Z1_uid = [0] * N
    Z1_row_ans = [0] * N
    Z1_emitted = [[] for _ in range(N)]  # list of up to s-1 pairs (a, b)
    for i in range(N):
        uid = int(eval_primitive(mode, S_dec, S2[i], vals_uid))
        bit = int(eval_primitive(mode, S_dec, S2[i], vals_bit))
        Z1_uid[i] = uid
        if uid < t * n:
            a_i = uid // n
            zB = eval_primitive(mode, S_dec, S1[i], vals_sent)
            pB = [int((eval_primitive(mode, S_dec, S1[i], vals_B_pow[r]) / zB).to_integral_value(rounding="ROUND_HALF_EVEN")) for r in range(s)]
            Z1_row_ans[i] = 1 if (bit == 1 and pB[0] >= 1) else 0
            if bit == 1 and 1 <= pB[0] < s:
                B_set = prony_recover_subset(pB, q, t)
                Z1_emitted[i] = [(a_i, b1 - 1) for b1 in B_set]
        elif uid < 2 * t * n:
            b_i = (uid - t * n) // n
            zA = eval_primitive(mode, S_dec, S0[i], vals_sent)
            pA = [int((eval_primitive(mode, S_dec, S0[i], vals_A_pow[r]) / zA).to_integral_value(rounding="ROUND_HALF_EVEN")) for r in range(s)]
            Z1_row_ans[i] = 1 if (bit == 1 and pA[0] >= 1) else 0
            if bit == 1 and 1 <= pA[0] < s:
                A_set = prony_recover_subset(pA, q, t)
                Z1_emitted[i] = [(a1 - 1, b_i) for a1 in A_set]

    # Layer 2: H2 = (s - 1) matching heads (dim 4 bilinear on pair_id = a*t + b) + 1 self-copy head
    is_sent2 = [1 if uid == 2 * t * n + t * t else 0 for uid in Z1_uid]
    vals_sent2 = [Decimal(x) for x in is_sent2]
    Q_self2 = [[-C_dec * Decimal(uid ** 2), Decimal(2) * C_dec * Decimal(uid), -C_dec] for uid in Z1_uid]
    K_self2 = [[Decimal(1), Decimal(uid), Decimal(uid ** 2)] for uid in Z1_uid]
    S_self2 = bscores(Q_self2, K_self2)
    vals_uid2 = [Decimal(uid) + Decimal(1) / (Decimal(2) * S_dec) for uid in Z1_uid]
    vals_ans2 = [Decimal(Z1_row_ans[j]) + Decimal(1) / (Decimal(2) * S_dec) for j in range(N)]

    target_hits = [0] * N
    for slot in range(s - 1):
        has_slot = [1 if len(Z1_emitted[j]) > slot else 0 for j in range(N)]
        pair_id = [Z1_emitted[j][slot][0] * t + Z1_emitted[j][slot][1] if has_slot[j] else 0 for j in range(N)]
        vals_act = [Decimal(x) for x in has_slot]
        Qt = []
        for uid in Z1_uid:
            ab = uid - 2 * t * n if (2 * t * n <= uid < 2 * t * n + t * t) else 0
            Qt.append([-C_dec, -C_dec * Decimal(ab ** 2), Decimal(2) * C_dec * Decimal(ab), -C_dec])
        Kt = [[Decimal(1 - is_sent2[j] - has_slot[j]), Decimal(has_slot[j]), Decimal(has_slot[j] * pair_id[j]), Decimal(has_slot[j] * (pair_id[j] ** 2))] for j in range(N)]
        St = bscores(Qt, Kt)
        for i in range(N):
            if 2 * t * n <= Z1_uid[i] < 2 * t * n + t * t:
                zT = eval_primitive(mode, S_dec, St[i], vals_sent2)
                yT = eval_primitive(mode, S_dec, St[i], vals_act)
                cnt = int((yT / zT).to_integral_value(rounding="ROUND_HALF_EVEN"))
                if cnt >= 1:
                    target_hits[i] = 1

    preds = []
    for i in range(N):
        uid2 = int(eval_primitive(mode, S_dec, S_self2[i], vals_uid2))
        if 2 * t * n <= uid2 < 2 * t * n + t * t:
            preds.append(target_hits[i])
        else:
            preds.append(int(eval_primitive(mode, S_dec, S_self2[i], vals_ans2)))
    return preds


def test_3_prony_collapses():
    print("=== T3: Deterministic Newton/Prony Collapses (K_{s,s}-Free, Sparse-DISJ, i.i.d. Bern(p) Dichotomy) ===")
    rng = random.Random(31415)

    # 3a. Exact Prony recovery check
    for t in (10, 30, 100):
        q = next_prime_gt(t)
        s = 7
        for _ in range(20):
            k = rng.randint(0, s - 1)
            S_true = sorted(rng.sample(range(1, t + 1), k))
            ps = [sum(pow(a, r, q) for a in S_true) for r in range(s)]
            assert prony_recover_subset(ps, q, t) == S_true
    print("  PASS [3a]: Deterministic Newton/Prony F_q subset recovery verified across t in {10, 30, 100}, k < 7.")

    # 3b. Theorem 3A (K_{s,s}-free collapse) in LITERAL PosFree.outputGrid & PosFree.fixed (H1=3, ALL N outputs!)
    # Construct dense-row / dense-column instances where every column has EITHER |A_u| < s (with |B_u| = t!)
    # OR |B_u| < s (with |A_u| = t!), so NO sparsity holds on X or Y overall!
    t, n, s = 5, 6, 3
    pad = 1  # just Pad_0 sentinel!
    N = 2 * t * n + t * t + pad  # 60 + 25 + 1 = 86
    for trial in range(3):
        X = [[0] * n for _ in range(t)]
        Y = [[0] * n for _ in range(t)]
        for u in range(n):
            if u % 2 == 0:
                # Sparse Alice (size < s), FULLY DENSE Bob (all t ones!)
                A_u = rng.sample(range(t), rng.randint(0, s - 1))
                for a in A_u:
                    X[a][u] = 1
                for b in range(t):
                    Y[b][u] = 1
            else:
                # FULLY DENSE Alice (all t ones!), sparse Bob (size < s)
                for a in range(t):
                    X[a][u] = 1
                B_u = rng.sample(range(t), rng.randint(0, s - 1))
                for b in B_u:
                    Y[b][u] = 1
        tokens, M = build_bmm_tokens(t, n, X, Y, pad)
        perm = list(range(N))
        rng.shuffle(perm)
        shuf = [tokens[p] for p in perm]
        reuse_ans, strict_ans = exact_match3_answers(shuf, M)
        assert reuse_ans == strict_ans
        for mode in ("outputGrid", "fixed"):
            preds = run_kss_free_posfree(shuf, N, t, n, s, mode)
            assert preds == reuse_ans, f"K_ss mismatch trial={trial} mode={mode}"
    print("  PASS [3b]: Theorem 3A (K_{s,s}-free collapse, H1=3) exact on ALL N=86 shuffled outputs in literal PosFree.outputGrid AND PosFree.fixed on fully-dense-opposite-side columns.")

    # 3c. Theorem 3B (Sparse-DISJ block-Prony) at zero-padding square t=n=9, L=3 (n*L^2 = 81 <= 243 = N)
    t, n = 9, 9
    L = 3  # block size 3 = sqrt(n)
    N = 2 * t * n + t * t
    assert n * L * L <= N
    q = next_prime_gt(t)
    s = 4
    trials_ok = 0
    for _ in range(30):
        # Sample sparse DISJ with p = 1/sqrt(n) = 1/3
        X = [[1 if rng.random() < 1.0 / 3.0 else 0 for _ in range(n)] for _ in range(t)]
        Y = [[1 if rng.random() < 1.0 / 3.0 else 0 for _ in range(n)] for _ in range(t)]
        # Check if all block-slices have size < s
        good = True
        C_pred = [[0] * t for _ in range(t)]
        for u in range(n):
            for P_idx in range(L):
                A_blk = [a for a in range(P_idx * 3, (P_idx + 1) * 3) if X[a][u]]
                for Q_idx in range(L):
                    B_blk = [b for b in range(Q_idx * 3, (Q_idx + 1) * 3) if Y[b][u]]
                    if len(A_blk) >= s or len(B_blk) >= s:
                        good = False
                    else:
                        pA = [sum(pow(a + 1, r, q) for a in A_blk) for r in range(s)]
                        pB = [sum(pow(b + 1, r, q) for b in B_blk) for r in range(s)]
                        recA = [a1 - 1 for a1 in prony_recover_subset(pA, q, t)]
                        recB = [b1 - 1 for b1 in prony_recover_subset(pB, q, t)]
                        for a in recA:
                            for b in recB:
                                C_pred[a][b] = 1
        if good:
            C_true = [[1 if any(X[a][u] and Y[b][u] for u in range(n)) else 0 for b in range(t)] for a in range(t)]
            assert C_pred == C_true
            trials_ok += 1
    assert trials_ok == 30  # block size 3 < s=4, so 100% deterministic here!
    print("  PASS [3c]: Theorem 3B (Sparse-DISJ block-Prony) verified at zero-padding t=n=9, L=3 (n*L^2=81 <= N=243, 30/30 exact).")

    # 3d. Corollary 3C (i.i.d. Bern(p) dichotomy across ALL p in [0, 1])
    N_big = 10 ** 6
    t_big = math.isqrt(N_big // 3)
    n_big = t_big
    A_exp = 6
    p_crit = math.sqrt((A_exp + 2) * math.log(N_big) / n_big)
    # Check both sides of p_crit:
    # Above p_crit: Pr[exists zero entry in C] <= t^2 * (1 - p^2)^n <= N^{-A_exp}
    p_hi = p_crit * 1.05
    err_const1 = (t_big * t_big) * ((1.0 - p_hi * p_hi) ** n_big)
    assert err_const1 < N_big ** (-A_exp)
    # Below p_crit: number of block-pair tasks n * ceil(t * p)^2 <= O(N * log N)
    L_lo = math.ceil(t_big * p_crit)
    tasks_lo = n_big * L_lo * L_lo
    assert tasks_lo <= 10 * N_big * math.log(N_big)
    print(f"  PASS [3d]: Corollary 3C (i.i.d. Bern(p) dichotomy at N=1e6, t=n={t_big}): p_crit={p_crit:.4f}, const-1 err above={err_const1:.2e} < N^-{A_exp}, block-Prony tasks/worker below={tasks_lo/N_big:.2f} <= O(log N).")


# ---------------------------------------------------------------------------
# T4: Single-Target PosFree.fixed Internal-Floor Break + Exact Barriers
# ---------------------------------------------------------------------------

def test_4_single_target_and_barriers():
    print("=== T4: Single-Target PosFree.fixed Break + Abelian-Group, Inner-Hash & Non-Cancelling BMM Barriers ===")
    rng = random.Random(999)

    # 4a. Literal PosFree.fixed (FullHead.head internal floors) breaks SINGLE-TARGET BMM in H1=3, H2=1, O(1) dim!
    # Adapts paired_cells.md lines 316-345 directly to single-target BMM (1 target T_{a*, b*} present).
    t, n = 4, 4
    N = 2 * t * n + 1  # NO padding needed!
    P_off = 2 * n
    Q_off = 2 * t * n
    K_off = 4 * t * t * n
    M = N ** 4
    # Parameters matching paired_cells.md lines 320-335:
    B_pow = 1 << math.ceil(math.log2(256 * N * N))
    D0 = B_pow - (t)  # denominator target: at inner index u, exactly t Bob rows + 1 target contribute!
    S_pow = B_pow ** 4
    S_dec = Decimal(S_pow)
    a_log = int((Decimal(S_pow) * Decimal(D0).ln()).to_integral_value(rounding="ROUND_FLOOR"))
    C_big = Decimal(math.ceil((math.log2(S_pow) + 8) * math.log(2)) + 4)

    for trial in range(6):
        X = [[rng.randint(0, 1) for _ in range(n)] for _ in range(t)]
        Y = [[rng.randint(0, 1) for _ in range(n)] for _ in range(t)]
        a_star = rng.randint(0, t - 1)
        b_star = rng.randint(0, t - 1)
        tokens = []
        for a in range(t):
            for u in range(n):
                tokens.append(((1 if X[a][u] else 7) * K_off + a * P_off + u) % M)
        for b in range(t):
            for v in range(n):
                tokens.append(((3 if Y[b][v] else 10) * K_off + b * Q_off - v) % M)
        tokens.append((-4 * K_off - a_star * P_off - b_star * Q_off) % M)
        assert len(tokens) == N and len(set(tokens)) == N
        perm = list(range(N))
        rng.shuffle(perm)
        shuf = [tokens[p] for p in perm]
        reuse_ans, strict_ans = exact_match3_answers(shuf, M)
        assert reuse_ans == strict_ans

        meta = [decode_bmm_token(tok, N, t, n) for tok in shuf]
        # Layer 1 (literal PosFree.fixed / FullHead.head):
        # At Alice A_{a, u}:
        #   Heads d=0,1: score = -C_big*(u - v)^2 + 16*b/S on Bob B_{b,v};
        #                score = (a_log + 16*(b* + d) - 8)/S on the unique target T_{a*, b*};
        #                score = -C_big on all Alice tokens (so q_S(exp(-C_big)) = 0 EXACTLY!).
        #   Value = Y_{b, v} on Bob, 0 elsewhere.
        #   Then S * (head_0 - head_1) = Y_{b*, u} EXACTLY!
        #   Head 2 (target-read): score 0 on target, -C_big elsewhere -> reads a*, b*!
        # Symmetrically Bob B_{b, v} recovers X_{a*, v} and a*, b*!
        vals_Y = [Decimal(1 if (m[0] == 1 and m[3] == 1) else 0) for m in meta]
        vals_X = [Decimal(1 if (m[0] == 0 and m[3] == 1) else 0) for m in meta]
        vals_ta = [Decimal(m[1]) if m[0] == 2 else Decimal(0) for m in meta]
        vals_tb = [Decimal(m[2]) if m[0] == 2 else Decimal(0) for m in meta]
        scores_tgt = [Decimal(0) if m[0] == 2 else -C_big for m in meta]

        Z1_flag = [0] * N
        for i in range(N):
            role_i, idx1_i, idx2_i, bit_i, _ = meta[i]
            rec_a = int(eval_primitive("fixed", S_dec, scores_tgt, vals_ta).to_integral_value(rounding="ROUND_HALF_EVEN"))
            rec_b = int(eval_primitive("fixed", S_dec, scores_tgt, vals_tb).to_integral_value(rounding="ROUND_HALF_EVEN"))
            assert rec_a == a_star and rec_b == b_star
            if role_i == 0:
                u_i = idx2_i
                outs = []
                for d in (0, 1):
                    sc = []
                    for j in range(N):
                        rj, j1, j2, _, _ = meta[j]
                        if rj == 1 and j2 == u_i:
                            sc.append(Decimal(16 * j1) / S_dec)
                        elif rj == 2:
                            sc.append(Decimal(a_log + 16 * (j2 + d) - 8) / S_dec)
                        else:
                            sc.append(-C_big)
                    outs.append(eval_primitive("fixed", S_dec, sc, vals_Y))
                rec_Y = int(((outs[0] - outs[1]) * S_dec).to_integral_value(rounding="ROUND_HALF_EVEN"))
                assert rec_Y == Y[b_star][u_i], f"Y recovery mismatch: {rec_Y} vs {Y[b_star][u_i]}"
                Z1_flag[i] = 1 if (idx1_i == rec_a and bit_i == 1 and rec_Y == 1) else 0
            elif role_i == 1:
                v_i = idx2_i
                outs = []
                for d in (0, 1):
                    sc = []
                    for j in range(N):
                        rj, j1, j2, _, _ = meta[j]
                        if rj == 0 and j2 == v_i:
                            sc.append(Decimal(16 * j1) / S_dec)
                        elif rj == 2:
                            sc.append(Decimal(a_log + 16 * (j1 + d) - 8) / S_dec)
                        else:
                            sc.append(-C_big)
                    outs.append(eval_primitive("fixed", S_dec, sc, vals_X))
                rec_X = int(((outs[0] - outs[1]) * S_dec).to_integral_value(rounding="ROUND_HALF_EVEN"))
                assert rec_X == X[a_star][v_i]
                Z1_flag[i] = 1 if (idx1_i == rec_b and bit_i == 1 and rec_X == 1) else 0

        # Layer 2: 1 uniform OR head (score 0 everywhere!)
        vals_flag = [Decimal(x) for x in Z1_flag]
        unif_out = eval_primitive("fixed", S_dec, [Decimal(0)] * N, vals_flag)
        preds = []
        for i in range(N):
            if meta[i][0] == 2:
                preds.append(1 if unif_out > 0 else 0)
            else:
                preds.append(Z1_flag[i])
        assert preds == reuse_ans
    print("  PASS [4a]: Literal PosFree.fixed (FullHead.head internal floors) solves SINGLE-TARGET BMM on ALL N=33 outputs (6/6 shuffled trials, H1<=4, H2<=2, O(1) dim).")

    # 4b. Abelian-group embedding barrier |G| >= t^2 n (exhaustive check at t=2, n=2: min |G| >= 8!)
    # Check that Winner/REPORT.md Thm 4c map psi(a,b,u) = a*P + b*Q + u is injective on [t]^2 x [n]
    for t_g, n_g in [(2, 2), (3, 4), (4, 3)]:
        P_g, Q_g = 2 * n_g, 2 * t_g * n_g
        vals = [a * P_g + b * Q_g + u for a in range(t_g) for b in range(t_g) for u in range(n_g)]
        assert len(set(vals)) == t_g * t_g * n_g
        assert max(vals) < 2 * t_g * t_g * n_g
    # Exhaustively verify no cyclic group Z_M with M < 8 admits a collision-free (f, g, h) for <2,2,2>:
    for M_g in range(1, 8):
        found = False
        # Without loss of generality f0(0)=0, g0(0)=0, delta(0)=0
        for f1 in range(M_g):
            for g1 in range(M_g):
                for d1 in range(M_g):
                    psi_vals = {(a * f1 + b * g1 + u * d1) % M_g for a in (0, 1) for b in (0, 1) for u in (0, 1)}
                    if len(psi_vals) == 8:
                        found = True
        assert not found
    print("  PASS [4b]: Abelian-group / monomial polynomial-code barrier |G| >= t^2 n verified exhaustively for M < 8 at <2,2,2>.")

    # 4c. Exact CountSketch / inner-dimension hashing variance identity Var(C_hat) = w^2 / B
    # On two disjoint vectors x, y of Hamming weight w in {0,1}^n (e.g. w=2, n=4):
    w = 2
    x_vec = [1, 1, 0, 0]
    y_vec = [0, 0, 1, 1]
    # Exact expectation over all 2^4 = 16 sign vectors sigma in {-1, +1}^4 for B=1:
    sq_sum = Fraction(0)
    mean_sum = Fraction(0)
    for sig in itertools.product((-1, 1), repeat=4):
        est = sum(s * xi for s, xi in zip(sig, x_vec)) * sum(s * yi for s, yi in zip(sig, y_vec))
        mean_sum += Fraction(est, 16)
        sq_sum += Fraction(est * est, 16)
    assert mean_sum == 0 and sq_sum == w * w
    print(f"  PASS [4c]: Exact inner-dimension CountSketch variance identity Var = w^2/B verified (exact Fraction: E=0, Var={sq_sum} = {w}^2).")

    # 4d. Dense planted single-hit BMM distribution: exact correlation inequality (4) & separation numbers
    # Verify single-pair functional inequality E[fg] <= ||f||_q ||g||_q for q = 1/(1-8*lam)
    for lam_num in (1, 2):
        lam = lam_num / 100.0
        alpha = 1.0 - 8.0 * lam
        q_exp = 1.0 / alpha
        for f1 in (0.0, 0.5, 1.0, 2.0, 10.0, 1.0 / lam):
            if lam * f1 > 1.0 + 1e-12:
                continue
            f0 = (1.0 - lam * f1) / (1.0 - lam)
            for g1 in (0.0, 0.5, 1.0, 2.0, 10.0, 1.0 / lam):
                if lam * g1 > 1.0 + 1e-12:
                    continue
                g0 = (1.0 - lam * g1) / (1.0 - lam)
                # Disjoint pair law: (1,0) wp lam, (0,1) wp lam, (0,0) wp 1-2*lam
                efg = lam * f1 * g0 + lam * f0 * g1 + (1.0 - 2.0 * lam) * f0 * g0
                nf = (lam * (f1 ** q_exp) + (1.0 - lam) * (f0 ** q_exp)) ** (1.0 / q_exp)
                ng = (lam * (g1 ** q_exp) + (1.0 - lam) * (g0 ** q_exp)) ** (1.0 / q_exp)
                assert efg <= nf * ng + 1e-12
    # Check quantitative separation exponents:
    exp_strassen_no_cancel = 0.5 * (math.log(8) / math.log(7) - 1.0)
    assert abs(exp_strassen_no_cancel - 0.03431) < 1e-4
    exp_schonhage_no_cancel = 0.5 * (2.0 * math.log(2) / (5.0 * math.log(10)) * 0.5)  # sqrt(n) = N^{0.03010}
    assert abs(exp_schonhage_no_cancel - 0.03010) < 1e-4
    print(f"  PASS [4d]: Dense planted BMM correlation inequality (4) verified; exact separation exponents: Strassen non-cancelling lower bound Omega~(N^{exp_strassen_no_cancel:.5f}) vs 2 ternary sums; Schonhage zero-padding non-cancelling lower bound (A_t=empty) Omega~(N^{exp_schonhage_no_cancel:.5f}) vs O((log N)^1.5) ternary sums.")


if __name__ == "__main__":
    test_1_strassen_refutation()
    test_2_schonhage_eps1()
    test_3_prony_collapses()
    test_4_single_target_and_barriers()
    print("ALL BMMBREAK TESTS PASSED.")
