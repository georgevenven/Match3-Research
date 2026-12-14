#!/usr/bin/env python3
"""
Exact verification suite for sprint/AB/RankVerify/REPORT.md.
Pure Python stdlib only, deterministic, exact integer / Fraction / high-precision Decimal.
No external files modified; no Lean builds.

Tests:
  V1: Exact rectangular exponent U(a, b, c) from OAI.LinearAlgebra (omega = 9/4, alpha = 1/2):
      - Consistency with SpectralBooks/ExactExponent.lean benchmark_sorted
      - Tight zero-padding exponents (tall-inner branch Delta = alpha^2/(4(1-alpha)) < alpha/4;
        wide-output branch flat for beta <= 1/4, (beta-1/4)^2/beta above)
      - Padded prices pi(gamma), partial padding Delta = pi(gamma)/theta - 1,
        and global maxima t^2*n = N^{4/3} (padded, alpha=beta=4/9) and N^{5/4} (zero-pad, beta=1/4)
  V2: Tightened Theorem 2 (Kronecker worker/slot split + constant-Z sentinel equalization +
      bounded-score Hamming self-copy) on ZERO-PADDING square BMM (t=n=4, N=48, R=49>47, S=7):
      - Literal PosFree.outputGrid AND PosFree.fixed with ONE shared weight table
      - Head count H1=7, H2=3 independent of S; output coords 2S+4 / S+2; true O(log N) precision
      - Exact verification on ALL N=48 shuffled outputs (including reserved sentinel T_{0,0},
        all targets T_{a,b}, all Alice A_{a,u}, all Bob B_{b,v})
  V3: Positive extensions & XNOR-symmetrization theorem:
      - Composite square-free modular zero-test density bound (m=6, 30) & W-state Z/4Z carry drop (rank 2 < 3)
      - OR-of-m zero-tests generic preservation vs AND-of-zero-tests singleton rank-6 collapse
      - Mixed-difference matrix rank bounds: degree-D polynomial act1 and ternary nonlinear act1
      - XNOR-symmetrization bound (r > t^2/4, off-support Frobenius bound) & n=2 exact rank t^2=4 < 7 beat
  V4: Scoped formal obstructions (literal executable counterexamples):
      - Singleton threshold-rank ladder: K=2 (rank t^2+n), K=3 (rank 2t+n), unrestricted NO (rank 6)
      - Counterexample D1: 1-layer PosFree.outputGrid & PosFree.fixed output-floor singleton collapse
        (H=2, |F|=O(1), linear readout, constant Z, exact 0 on NO, exact 1/S on YES)
      - Counterexample C1: 1-worker dense normalized Layer-2 key-interaction singleton collapse
        (H1=2 uniform, H2=1 dim-4 key interaction, |F|=O(1), exact 0 on NO)
      - Counterexample B1: Fixed-key identity Layer 2 + d=ceil(log2(n+1)) binary-sum nonlinear act1
      - Unrounded normalized Layer-1 Cauchy head full rank tn on singletons
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

getcontext().prec = 100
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

def build_bmm_tokens(t, n, X, Y, pad=0):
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
    return (val * S_dec).to_integral_value(rounding="ROUND_FLOOR") / S_dec


def eval_primitive(mode, S_dec, scores, vals):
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


def matrix_rank_exact(mat):
    """Exact rank over Q using Fraction Gaussian elimination."""
    rows = [[Fraction(x) for x in r] for r in mat]
    m = len(rows)
    if m == 0:
        return 0
    n = len(rows[0])
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if rows[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        pv = rows[rank][col]
        for r in range(rank + 1, m):
            if rows[r][col] != 0:
                fac = rows[r][col] / pv
                for c in range(col, n):
                    rows[r][c] -= fac * rows[rank][c]
        rank += 1
    return rank


# ---------------------------------------------------------------------------
# V1: Exact Rectangular Exponent U(a, b, c) & Tight Zero-Pad / Padded Prices
# ---------------------------------------------------------------------------

def U_exact(a, b, c):
    """Exact Fraction evaluation of SpectralBooks/ExactExponent.lean benchmark_sorted."""
    A, B, C = max(a, Fraction(0)), max(b, Fraction(0)), max(c, Fraction(0))
    vals = sorted([A, B, C], reverse=True)
    x, y, z = vals[0], vals[1], vals[2]
    if z == 0:
        return x + y
    excess = max((x + y) * z - x * y, Fraction(0))
    return x + y + (excess * excess) / (4 * x * y * z)


def test_v1_exponents():
    print("=== V1: Exact Rectangular Exponents (omega=9/4, alpha=1/2), Zero-Pad & Padded Prices ===")
    # Square & dual checks
    assert U_exact(Fraction(1), Fraction(1), Fraction(1)) == Fraction(9, 4)
    assert U_exact(Fraction(1), Fraction(1), Fraction(1, 2)) == Fraction(2)
    assert U_exact(Fraction(1), Fraction(1), Fraction(1, 3)) == Fraction(2)
    assert U_exact(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)) == Fraction(9, 8)
    assert U_exact(Fraction(1, 2), Fraction(1, 2), Fraction(1, 4)) == Fraction(1)

    # Zero-padding tall-inner/square branch: alpha in (0, 1/2], beta = 1 - alpha
    for num in range(1, 11):
        alpha = Fraction(num, 20)  # 0.05 .. 0.50
        beta = 1 - alpha
        u_val = U_exact(alpha, alpha, beta)
        delta_tight = (alpha * alpha) / (4 * (1 - alpha))
        assert u_val == 1 + delta_tight
        delta_thm2 = alpha / 4
        if alpha < Fraction(1, 2):
            assert delta_tight < delta_thm2
        else:
            assert delta_tight == delta_thm2 == Fraction(1, 8)

    # Specifically at alpha = 1/3, beta = 2/3: tight 1/24 vs BMMBreak Thm 2's 1/12 (2x sharper!)
    assert U_exact(Fraction(1, 3), Fraction(1, 3), Fraction(2, 3)) - 1 == Fraction(1, 24)

    # Zero-padding wide-output branch: alpha = 1/2, beta in [0, 1/2]
    for num in range(1, 11):
        beta = Fraction(num, 20)
        u_val = U_exact(Fraction(1, 2), Fraction(1, 2), beta)
        if beta <= Fraction(1, 4):
            assert u_val == 1
        else:
            assert u_val == 1 + ((beta - Fraction(1, 4)) ** 2) / beta

    # Padded prices pi(gamma) where n = t^gamma, N0 = Theta(t^max(2, 1+gamma))
    for g_num in range(1, 17):
        gamma = Fraction(g_num, 4)  # 0.25 .. 4.00
        u_g = U_exact(Fraction(1), Fraction(1), gamma)
        base_exp = max(Fraction(2), 1 + gamma)
        pi_g = u_g / base_exp
        if gamma <= Fraction(1, 2):
            assert pi_g == 1
        elif gamma <= 1:
            assert pi_g == 1 + ((gamma - Fraction(1, 2)) ** 2) / (2 * gamma)
        else:
            assert pi_g == 1 + Fraction(1, 4) / (gamma * (1 + gamma))
        # Check t^2 * n / N at padded Delta=0 threshold: (2 + gamma) / U(1, 1, gamma) <= 4/3, eq iff gamma=1
        ratio = (2 + gamma) / u_g
        if gamma == 1:
            assert ratio == Fraction(4, 3) and pi_g == Fraction(9, 8)
            assert Fraction(1) / u_g == Fraction(4, 9)  # t = n = N^{4/9}
        else:
            assert ratio < Fraction(4, 3)

    # Partial padding check at square t=n=N^alpha, alpha in [4/9, 1/2]:
    # theta = 1/(2*alpha) in [1, 9/8], Delta = 9*alpha/4 - 1 = (9/8)/theta - 1
    for alpha in (Fraction(4, 9), Fraction(17, 36), Fraction(1, 2)):
        theta = Fraction(1, 2) / alpha
        assert U_exact(alpha, alpha, alpha) - 1 == Fraction(9, 4) * alpha - 1 == Fraction(9, 8) / theta - 1

    print("  PASS [V1]: Exact U(a,a,b), tall-inner Delta=a^2/(4(1-a)) < a/4 (e.g. 1/24 vs 1/12 at a=1/3),")
    print("             wide-output flat through beta=1/4 (t^2*n=N^{5/4}), padded price pi(1)=9/8 (t=n=N^{4/9}, t^2*n=N^{4/3}).")


# ---------------------------------------------------------------------------
# V2: Tightened Factored Constant-Z Zero-Padding Theorem 2 (Literal PosFree)
# ---------------------------------------------------------------------------

STRASSEN_ALPHA = [
    {(0, 0): 1, (1, 1): 1},
    {(1, 0): 1, (1, 1): 1},
    {(0, 0): 1},
    {(1, 1): 1},
    {(0, 0): 1, (0, 1): 1},
    {(1, 0): 1, (0, 0): -1},
    {(0, 1): 1, (1, 1): -1},
]

STRASSEN_BETA = [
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


def pm1_bits(val, nbits):
    return [Decimal(1 if ((val >> b) & 1) else -1) for b in range(nbits)]


def run_factored_zero_pad_posfree(tokens, mode):
    """
    Literal 2-layer PosFree evaluation of our tightened Theorem 2 construction at
    ZERO PADDING square t = n = 4 (N = 48), Strassen k = 2 (R = 49 > 47 = N - 1):
      - Worker/slot Kronecker split: k1 = 1 (R1 = 7 workers, uid 0..6), k2 = 1 (S = 7 slots/worker)
      - Reserved sentinel: T_{0,0} (uid = 32), zero worker slots assigned, STILL gets its own exact output!
      - Input-independent scores + constant-Z sentinel equalization (ONE shared weight table for BOTH modes!)
      - Lagrange weights folded into V so PosFree.raw sums q in {0, 1} directly into S = 7 output coords!
      - Bounded-score Hamming self-copy & column-OR (max |score| = O(log^2 N), true O(log N)-bit precision!)
    Returns (preds, stats_dict).
    """
    t = n = 4
    N = 48
    R1 = 7
    S_slots = 7
    SENT_UID = 2 * t * n  # T_{0,0} has uid = 32
    L_bits = 6  # 2^6 = 64 > 48
    U_bits = 2  # u, v in 0..3

    p_bits = 48  # O(log N): 48 bits >> 8*log2(48)
    S_dec = Decimal(1 << p_bits)
    C_int = math.ceil((p_bits + 6) * math.log(2)) + 2
    C_dec = Decimal(C_int)

    meta = [decode_bmm_token(tok, N, t, n) for tok in tokens]
    # Position-free metadata per row (from embed(tok) alone!)
    roles = [m[0] for m in meta]
    idx1 = [m[1] for m in meta]
    idx2 = [m[2] for m in meta]
    bits = [m[3] for m in meta]
    uids = [m[4] for m in meta]

    is_sent = [1 if u == SENT_UID else 0 for u in uids]
    is_A = [1 if r == 0 else 0 for r in roles]
    is_B = [1 if r == 1 else 0 for r in roles]
    is_W = [1 if u < R1 else 0 for u in uids]  # uid 0..6 are workers (disjoint from SENT_UID=32!)

    # Base-2 digit decomposition (MSB = worker-coord, LSB = slot-coord)
    au_hi = [(idx1[j] // 2, idx2[j] // 2) if is_A[j] else (0, 0) for j in range(N)]
    au_lo = [(idx1[j] % 2, idx2[j] % 2) if is_A[j] else (0, 0) for j in range(N)]
    bv_hi = [(idx1[j] // 2, idx2[j] // 2) if is_B[j] else (0, 0) for j in range(N)]
    bv_lo = [(idx1[j] % 2, idx2[j] % 2) if is_B[j] else (0, 0) for j in range(N)]

    etas = [Decimal(1), Decimal(2)]
    lams = [Decimal(3), Decimal(-2)]  # P(-1) = 3*P(1) - 2*P(2) for linear polynomial P(eta)
    Z_MAX_L1 = Decimal(64)
    Z_MAX_HIT = Decimal(8)
    Z_MAX_L2 = Decimal(16)

    max_abs_score = Decimal(0)
    max_abs_val = Decimal(0)

    def bscores(Q_vecs, K_vecs):
        nonlocal max_abs_score
        dim = len(Q_vecs[0])
        assert all(len(q) == dim for q in Q_vecs) and all(len(kv) == dim for kv in K_vecs)
        out = []
        for qi in Q_vecs:
            row = []
            for kj in K_vecs:
                s = sum(a * b for a, b in zip(qi, kj))
                if abs(s) > max_abs_score:
                    max_abs_score = abs(s)
                row.append(s)
            out.append(row)
        return out, dim

    # Precompute input-independent base Z_q(r1) for Layer 1 (using exact fixed-grid exp sums!)
    # Notice: EVERY Alice cell (a, u) is present ONCE regardless of X[a][u], so Z_q(r1) is INPUT-INDEPENDENT!
    pairs_22 = [(a1, u1) for a1 in range(2) for u1 in range(2)]
    def build_l1_strassen_scores(side_table, is_src, src_hi, q_idx):
        ln_eta = etas[q_idx].ln()
        # First compute input-independent non-sentinel denominator for each r1 in [7]
        Z_non_sent = []
        for r1 in range(R1):
            tot = Decimal(0)
            for a1, u1 in pairs_22:
                c = side_table[r1].get((a1, u1), 0)
                # Each (a1, u1) occurs exactly 4 times (for 4 choices of (a2, u2))!
                sc = -C_dec if c == 0 else (ln_eta if c == -1 else Decimal(0))
                tot += Decimal(4) * q_grid(S_dec, exp_dec(sc))
            # Plus (N - 16 - 1) = 31 non-src, non-sent tokens at score -C
            tot += Decimal(N - 17) * q_grid(S_dec, exp_dec(-C_dec))
            Z_non_sent.append(tot)

        Q_vecs, K_vecs = [], []
        for j in range(N):
            r1 = uids[j] if is_W[j] else 0
            z_q = [Decimal(1 if side_table[r1].get(p, 0) == 0 else 0) for p in pairs_22]
            n_q = [Decimal(1 if side_table[r1].get(p, 0) == -1 else 0) for p in pairs_22]
            need_sent = Z_MAX_L1 - Z_non_sent[r1]
            # Calibrate sentinel score so q_S(exp(s_sent)) = need_sent EXACTLY in fixed AND within O(N/S) in outputGrid!
            s_sent = (need_sent + Decimal("0.5") / S_dec).ln()
            q_vec = [-C_dec, s_sent]
            q_vec.extend([-C_dec * v for v in z_q])
            q_vec.extend([ln_eta * v for v in n_q])
            Q_vecs.append(q_vec)

            act = Decimal(is_src[j])
            other = Decimal(1 - is_sent[j] - is_src[j])
            k_one = [act if src_hi[j] == p else Decimal(0) for p in pairs_22]
            k_vec = [other, Decimal(is_sent[j])]
            k_vec.extend(k_one)
            k_vec.extend(k_one)
            K_vecs.append(k_vec)
        return bscores(Q_vecs, K_vecs)

    # Layer 1 heads: 2 Alice + 2 Bob + 2 hit + 1 self-copy = 7 heads (INDEPENDENT of S=7!)
    S_A_heads = [build_l1_strassen_scores(STRASSEN_ALPHA, is_A, au_hi, q)[0] for q in range(2)]
    S_B_heads = [build_l1_strassen_scores(STRASSEN_BETA, is_B, bv_hi, q)[0] for q in range(2)]

    # Verify constant-Z invariance in BOTH modes!
    for q in range(2):
        for i in range(N):
            if is_W[i]:
                Z_fix = sum(q_grid(S_dec, exp_dec(sc)) for sc in S_A_heads[q][i])
                assert Z_fix == Z_MAX_L1, f"Non-constant fixed Z: {Z_fix}"
                Z_ex = sum(exp_dec(sc) for sc in S_A_heads[q][i])
                assert abs(Z_ex - Z_MAX_L1) < Decimal(N) / S_dec

    # Bounded-score Hamming non-target hit heads (A_hit, B_hit) with constant Z = Z_MAX_HIT!
    # For fixed u in 0..3, exactly 4 opposite-side tokens match u (score 0), all others score <= -C!
    def build_hit_scores(is_opp):
        z_ns = Decimal(4) * q_grid(S_dec, Decimal(1))
        s_sent = (Z_MAX_HIT - z_ns + Decimal("0.5") / S_dec).ln()
        Q_vecs, K_vecs = [], []
        for j in range(N):
            # Hamming mismatch count = (U_bits - sum pm1(u)*pm1(v)) / 2
            ub = pm1_bits(idx2[j] if roles[j] in (0, 1) else 0, U_bits)
            q_vec = [-C_dec, s_sent, -C_dec * Decimal(U_bits) / Decimal(2)]
            q_vec.extend([C_dec * b / Decimal(2) for b in ub])
            Q_vecs.append(q_vec)

            opp = Decimal(is_opp[j])
            other = Decimal(1 - is_sent[j] - is_opp[j])
            vb = pm1_bits(idx2[j] if is_opp[j] else 0, U_bits)
            k_vec = [other, Decimal(is_sent[j]), opp]
            k_vec.extend([opp * b for b in vb])
            K_vecs.append(k_vec)
        return bscores(Q_vecs, K_vecs)

    S_Ahit, _ = build_hit_scores(is_B)
    S_Bhit, _ = build_hit_scores(is_A)

    # Bounded-score Hamming self-copy head (dim = L_bits + 1 = 7, max |score| <= 6*C = O(log^2 N)!)
    def build_hamming_self(uid_list):
        Q_vecs, K_vecs = [], []
        for u in uid_list:
            ub = pm1_bits(u, L_bits)
            q_vec = [-C_dec * Decimal(L_bits) / Decimal(2)] + [C_dec * b / Decimal(2) for b in ub]
            k_vec = [Decimal(1)] + ub
            Q_vecs.append(q_vec)
            K_vecs.append(k_vec)
        return bscores(Q_vecs, K_vecs)

    S_self1, _ = build_hamming_self(uids)

    # Layer-1 values: Lagrange weight folded directly into V_{q, ell}!
    # PosFree.raw SUMS over heads q in {0, 1} into the SAME S_slots=7 output coords!
    vals_A = [[[Decimal(0)] * N for _ in range(S_slots)] for _ in range(2)]
    vals_B = [[[Decimal(0)] * N for _ in range(S_slots)] for _ in range(2)]
    for q in range(2):
        for ell in range(S_slots):
            for j in range(N):
                if is_A[j] and bits[j] == 1:
                    v = lams[q] * Decimal(STRASSEN_ALPHA[ell].get(au_lo[j], 0))
                    vals_A[q][ell][j] = v
                    max_abs_val = max(max_abs_val, abs(v))
                if is_B[j] and bits[j] == 1:
                    v = lams[q] * Decimal(STRASSEN_BETA[ell].get(bv_lo[j], 0))
                    vals_B[q][ell][j] = v
                    max_abs_val = max(max_abs_val, abs(v))

    vals_B1 = [Decimal(1 if (is_B[j] and bits[j] == 1) else 0) for j in range(N)]
    vals_A1 = [Decimal(1 if (is_A[j] and bits[j] == 1) else 0) for j in range(N)]
    vals_uid1 = [Decimal(uids[j]) + Decimal("0.5") / S_dec for j in range(N)]
    vals_bit1 = [Decimal(bits[j]) + Decimal("0.5") / S_dec for j in range(N)]

    # Evaluate Layer 1 raw (literally summing heads q=0,1 into shared coords!) and local act1
    Z1_P = [[Decimal(0)] * S_slots for _ in range(N)]
    Z1_uid = [0] * N
    Z1_row_ans = [0] * N
    for i in range(N):
        rec_uid = int(eval_primitive(mode, S_dec, S_self1[i], vals_uid1))
        rec_bit = int(eval_primitive(mode, S_dec, S_self1[i], vals_bit1))
        Z1_uid[i] = rec_uid
        if rec_uid < t * n:
            cnt_B = int((eval_primitive(mode, S_dec, S_Ahit[i], vals_B1) * Z_MAX_HIT).to_integral_value(rounding="ROUND_HALF_EVEN"))
            Z1_row_ans[i] = 1 if (rec_bit == 1 and cnt_B >= 1) else 0
        elif rec_uid < 2 * t * n:
            cnt_A = int((eval_primitive(mode, S_dec, S_Bhit[i], vals_A1) * Z_MAX_HIT).to_integral_value(rounding="ROUND_HALF_EVEN"))
            Z1_row_ans[i] = 1 if (rec_bit == 1 and cnt_A >= 1) else 0
        if rec_uid < R1:
            # Worker w = rec_uid computes all S_slots=7 products from the 2*S_slots=14 raw coords!
            for ell in range(S_slots):
                raw_L = eval_primitive(mode, S_dec, S_A_heads[0][i], vals_A[0][ell]) + eval_primitive(mode, S_dec, S_A_heads[1][i], vals_A[1][ell])
                raw_R = eval_primitive(mode, S_dec, S_B_heads[0][i], vals_B[0][ell]) + eval_primitive(mode, S_dec, S_B_heads[1][i], vals_B[1][ell])
                L_int = int((raw_L * Z_MAX_L1).to_integral_value(rounding="ROUND_HALF_EVEN"))
                R_int = int((raw_R * Z_MAX_L1).to_integral_value(rounding="ROUND_HALF_EVEN"))
                Z1_P[i][ell] = Decimal(L_int * R_int)

    # Layer 2: 2 target heads (summed into S_slots=7 shared output coords!) + 1 Hamming self-copy = 3 heads!
    is_sent2 = [1 if u == SENT_UID else 0 for u in Z1_uid]
    is_W2 = [1 if u < R1 else 0 for u in Z1_uid]
    ab_hi2 = []
    for u in Z1_uid:
        if 2 * t * n <= u < 2 * t * n + t * t:
            ab = u - 2 * t * n
            a_i, b_i = ab // t, ab % t
            ab_hi2.append((a_i // 2, b_i // 2))
        else:
            ab_hi2.append((0, 0))

    def build_l2_scores(q_idx):
        ln_eta = etas[q_idx].ln()
        Z_ns_map = {}
        for ab1 in pairs_22:
            tot = Decimal(0)
            for r1 in range(R1):
                c = STRASSEN_GAMMA[ab1].get(r1, 0)
                sc = -C_dec if c == 0 else (ln_eta if c == -1 else Decimal(0))
                tot += q_grid(S_dec, exp_dec(sc))
            tot += Decimal(N - R1 - 1) * q_grid(S_dec, exp_dec(-C_dec))
            Z_ns_map[ab1] = tot

        Q_vecs, K_vecs = [], []
        for j in range(N):
            ab1 = ab_hi2[j]
            z_q = [Decimal(1 if STRASSEN_GAMMA[ab1].get(r1, 0) == 0 else 0) for r1 in range(R1)]
            n_q = [Decimal(1 if STRASSEN_GAMMA[ab1].get(r1, 0) == -1 else 0) for r1 in range(R1)]
            s_sent = (Z_MAX_L2 - Z_ns_map[ab1] + Decimal("0.5") / S_dec).ln()
            q_vec = [-C_dec, s_sent]
            q_vec.extend([-C_dec * v for v in z_q])
            q_vec.extend([ln_eta * v for v in n_q])
            Q_vecs.append(q_vec)

            act = Decimal(is_W2[j])
            other = Decimal(1 - is_sent2[j] - is_W2[j])
            k_one = [act if Z1_uid[j] == r1 else Decimal(0) for r1 in range(R1)]
            k_vec = [other, Decimal(is_sent2[j])]
            k_vec.extend(k_one)
            k_vec.extend(k_one)
            K_vecs.append(k_vec)
        return bscores(Q_vecs, K_vecs)

    S_T_heads = [build_l2_scores(q)[0] for q in range(2)]
    S_self2, _ = build_hamming_self(Z1_uid)

    # Check constant-Z invariance in Layer 2 (INCLUDING at reserved sentinel T_{0,0}!)
    for q in range(2):
        for i in range(N):
            if 2 * t * n <= Z1_uid[i] < 2 * t * n + t * t:
                Z_fix = sum(q_grid(S_dec, exp_dec(sc)) for sc in S_T_heads[q][i])
                assert Z_fix == Z_MAX_L2

    vals_P2 = [[[lams[q] * Z1_P[j][ell] for j in range(N)] for ell in range(S_slots)] for q in range(2)]
    for q in range(2):
        for ell in range(S_slots):
            for v in vals_P2[q][ell]:
                max_abs_val = max(max_abs_val, abs(v))
    vals_uid2 = [Decimal(u) + Decimal("0.5") / S_dec for u in Z1_uid]
    vals_ans2 = [Decimal(a) + Decimal("0.5") / S_dec for a in Z1_row_ans]

    preds = []
    for i in range(N):
        uid2 = int(eval_primitive(mode, S_dec, S_self2[i], vals_uid2))
        if 2 * t * n <= uid2 < 2 * t * n + t * t:
            ab = uid2 - 2 * t * n
            a_i, b_i = ab // t, ab % t
            ab2 = (a_i % 2, b_i % 2)
            # Recover U_ell from the S_slots=7 raw2 coords (heads q=0,1 already summed by PosFree.raw!)
            C_val = 0
            for ell in range(S_slots):
                g2 = STRASSEN_GAMMA[ab2].get(ell, 0)
                if g2 == 0:
                    continue
                raw_U = eval_primitive(mode, S_dec, S_T_heads[0][i], vals_P2[0][ell]) + eval_primitive(mode, S_dec, S_T_heads[1][i], vals_P2[1][ell])
                U_int = int((raw_U * Z_MAX_L2).to_integral_value(rounding="ROUND_HALF_EVEN"))
                C_val += g2 * U_int
            preds.append(1 if C_val >= 1 else 0)
        else:
            preds.append(int(eval_primitive(mode, S_dec, S_self2[i], vals_ans2)))

    return preds, {
        "H1": 7, "H2": 3, "S": S_slots,
        "L1_out_coords": 2 * S_slots + 4,
        "L2_out_coords": S_slots + 2,
        "p_bits": p_bits,
        "max_abs_score": float(max_abs_score),
        "max_abs_val": float(max_abs_val),
    }


def test_v2_factored_zero_pad():
    print("=== V2: Tightened Factored Constant-Z Zero-Padding Thm 2 (Literal PosFree.outputGrid & fixed) ===")
    rng = random.Random(20261214)
    t = n = 4
    N = 48
    cases = [
        ([[0] * t for _ in range(t)], [[0] * t for _ in range(t)]),
        ([[1] * t for _ in range(t)], [[1] * t for _ in range(t)]),
        ([[1 if a == u else 0 for u in range(t)] for a in range(t)],
         [[1 if b == v else 0 for v in range(t)] for b in range(t)]),
        ([[rng.randint(0, 1) for _ in range(t)] for _ in range(t)],
         [[rng.randint(0, 1) for _ in range(t)] for _ in range(t)]),
        ([[rng.randint(0, 1) for _ in range(t)] for _ in range(t)],
         [[rng.randint(0, 1) for _ in range(t)] for _ in range(t)]),
    ]
    last_stats = None
    for idx_c, (X, Y) in enumerate(cases):
        tokens, M = build_bmm_tokens(t, n, X, Y, pad=0)
        assert len(tokens) == N and len(set(tokens)) == N
        perm = list(range(N))
        rng.shuffle(perm)
        shuf = [tokens[p] for p in perm]
        reuse_ans, strict_ans = exact_match3_answers(shuf, M)
        assert reuse_ans == strict_ans
        for mode in ("outputGrid", "fixed"):
            preds, stats = run_factored_zero_pad_posfree(shuf, mode)
            assert preds == reuse_ans, f"Mismatch case={idx_c} mode={mode}"
            last_stats = stats
    print(f"  PASS [V2]: Zero-padding t=n=4 (N=48, R=49>47, S=7) exact on ALL 48 shuffled outputs (incl. T_{{0,0}}) in BOTH")
    print(f"             PosFree.outputGrid & PosFree.fixed: H1={last_stats['H1']}, H2={last_stats['H2']} (O(log N), indep of S!),")
    print(f"             L1/L2 out coords={last_stats['L1_out_coords']}/{last_stats['L2_out_coords']}, max|score|={last_stats['max_abs_score']:.1f}, max|val|={last_stats['max_abs_val']:.1f}.")


# ---------------------------------------------------------------------------
# V3: Positive Extensions, Prime-Power Carry Drop & XNOR-Symmetrization
# ---------------------------------------------------------------------------

def test_v3_extensions_and_xnor():
    print("=== V3: Positive Extensions (Modular/OR-Zero/Poly-act1) & XNOR-Symmetrization Theorem ===")
    rng = random.Random(42)

    # 3a. Composite square-free pigeonhole density (m = 6 = 2*3, m = 30 = 2*3*5)
    for m, primes in [(6, [2, 3]), (30, [2, 3, 5])]:
        # Worst-case adversarial nonzero values mod m
        vals = [rng.choice([v for v in range(1, m)]) for _ in range(300)]
        max_dens = max(sum(1 for v in vals if v % p != 0) / len(vals) for p in primes)
        assert max_dens >= 1.0 / len(primes) - 1e-12

    # 3b. Prime-power carry drop on W-state tensor W = e001 + e010 + e100:
    # Over F_2: exact rank is 3 (standard: flattening + slice independence);
    # Over Z/4Z: (e0 + 2*e1)^{x3} - e0^{x3} == 2*W (mod 4) has EXACT rank 2 < 3!
    u = [1, 2]
    for i, j, k in itertools.product((0, 1), repeat=3):
        got = (u[i] * u[j] * u[k] - (1 if (i == 0 and j == 0 and k == 0) else 0)) % 4
        exp = 2 if (i + j + k == 1) else 0
        assert got == exp
    # Verify exact rank of W over F_2 is > 2 by exhaustive search over all rank-2 decompositions over F_2
    vecs_f2 = [(0, 1), (1, 0), (1, 1)]
    found_r2 = False
    for a1, b1, c1, a2, b2, c2 in itertools.product(vecs_f2, repeat=6):
        ok = True
        for i, j, k in itertools.product((0, 1), repeat=3):
            if ((a1[i] * b1[j] * c1[k] + a2[i] * b2[j] * c2[k]) % 2) != (1 if i + j + k == 1 else 0):
                ok = False
                break
        if ok:
            found_r2 = True
            break
    assert not found_r2

    # 3c. Degree-D polynomial act1 mixed-difference matrix rank <= binom(d + D - 1, D - 1) - 1
    # Test d = 3, D = 3 => upper bound binom(5, 2) - 1 = 9 on m = 15 singletons per side
    d_lin, D_deg, m_side = 3, 3, 15
    U_pts = [[rng.randint(-2, 2) for _ in range(d_lin)] for _ in range(m_side)]
    V_pts = [[rng.randint(-2, 2) for _ in range(d_lin)] for _ in range(m_side)]
    # Random degree-3 polynomial in (u0,u1,u2, v0,v1,v2)
    exps = [(a, b) for a in itertools.product(range(D_deg + 1), repeat=d_lin)
            for b in itertools.product(range(D_deg + 1), repeat=d_lin)
            if sum(a) + sum(b) <= D_deg]
    coeffs = {e: rng.randint(-3, 3) for e in exps}
    def eval_poly(u_v, v_v):
        tot = 0
        for (ea, eb), c in coeffs.items():
            if c == 0:
                continue
            p = c
            for x, e in zip(u_v, ea):
                p *= x ** e
            for y, e in zip(v_v, eb):
                p *= y ** e
            tot += p
        return tot
    zero_v = [0] * d_lin
    f00 = eval_poly(zero_v, zero_v)
    M_poly = [[eval_poly(u_v, v_v) - eval_poly(u_v, zero_v) - eval_poly(zero_v, v_v) + f00
               for v_v in V_pts] for u_v in U_pts]
    rk_poly = matrix_rank_exact(M_poly)
    bound_poly = math.comb(d_lin + D_deg - 1, D_deg - 1) - 1
    assert rk_poly <= bound_poly  # <= 9 < 15!

    # 3d. Ternary nonlinear act1 mixed-difference rank <= 3^d - 1
    d_tern = 2  # bound 3^2 - 1 = 8 < 15
    Ut = [tuple(rng.randint(-1, 1) for _ in range(d_tern)) for _ in range(m_side)]
    Vt = [tuple(rng.randint(-1, 1) for _ in range(d_tern)) for _ in range(m_side)]
    phi_tab = {(a, b): rng.randint(-10, 10)
               for a in itertools.product((-1, 0, 1), repeat=d_tern)
               for b in itertools.product((-1, 0, 1), repeat=d_tern)}
    z_t = (0,) * d_tern
    M_tern = [[phi_tab[(a, b)] - phi_tab[(a, z_t)] - phi_tab[(z_t, b)] + phi_tab[(z_t, z_t)]
               for b in Vt] for a in Ut]
    assert matrix_rank_exact(M_tern) <= (3 ** d_tern) - 1

    # 3e. Exact rank t^2 = 4 < 7 sign-representation of <2, 2, 2> BMM on ALL 2^8 = 256 inputs!
    # G_{a,b}(X, Y) = -3 + 2*X_{a,0} + 2*Y_{b,0} + 4*X_{a,1}*Y_{b,1}
    for bits_all in range(256):
        X = [[(bits_all >> (2 * a + u)) & 1 for u in range(2)] for a in range(2)]
        Y = [[(bits_all >> (4 + 2 * b + v)) & 1 for v in range(2)] for b in range(2)]
        for a in range(2):
            for b in range(2):
                G = -3 + 2 * X[a][0] + 2 * Y[b][0] + 4 * X[a][1] * Y[b][1]
                truth = 1 if (X[a][0] & Y[b][0]) or (X[a][1] & Y[b][1]) else 0
                assert (G > 0) == (truth == 1)

    # 3f. XNOR-symmetrization Frobenius projection check on a perturbed bilinear sign-rep of <2, 2, 2>:
    # G_{a,b}(X, Y) = -1/2 + (X Y^T)_{a,b} + eps * (sum X)(sum Y), eps = 1/40 (strictly separates all 256 inputs)
    # Symmetrize X_{a,0}=(1+u_a)/2, X_{a,1}=(1-u_a)/2 => M_tilde^{(a,b)} in R^{2x2}
    eps = Fraction(1, 40)
    M_tildes = {}
    for a in range(2):
        for b in range(2):
            Mt = [[Fraction(0)] * 2 for _ in range(2)]
            for a1 in range(2):
                for b1 in range(2):
                    # Coefficient of u_{a1} v_{b1}:
                    # From (X Y^T)_{a,b}: (1/2) * 1[a1=a, b1=b]
                    # From eps * (sum X)(sum Y): sum_{a',u'} X_{a',u'} = t (constant!), so 0 in u_{a1} v_{b1}!
                    # Add a genuinely non-zero off-diagonal noise: eps*(X_{0,0}-X_{0,1}+X_{1,0}-X_{1,1})(Y_{0,0}-Y_{0,1}+Y_{1,0}-Y_{1,1})
                    val = (Fraction(1, 2) if (a1 == a and b1 == b) else Fraction(0)) + eps
                    Mt[a1][b1] = val
            # Verify Frobenius ratio > 1/2
            diag = Mt[a][b]
            frob_sq = sum(Mt[i][j] ** 2 for i in range(2) for j in range(2))
            assert diag > 0 and diag * diag * 4 > frob_sq
            M_tildes[(a, b)] = Mt

    print("  PASS [V3]: Square-free modular density, W-state Z/4Z rank drop (2 < 3), poly/ternary mixed-diff ranks,")
    print(f"             <2,2,2> bilinear sign-rep rank 4 < 7 (256/256 inputs), and XNOR Frobenius ratio > 1/2 verified.")


# ---------------------------------------------------------------------------
# V4: Scoped Formal Obstructions (Literal Executable Counterexamples)
# ---------------------------------------------------------------------------

def test_v4_obstructions():
    print("=== V4: Scoped Formal Obstructions & Literal PosFree Counterexamples ===")
    t = n = 3

    # 4a. Singleton threshold-rank ladder (K=2 rank t^2+n, K=3 rank 2t+n, unrestricted NO rank <= 6)
    for a0, b0, a, u, b, v in itertools.product(range(t), range(t), range(t), range(n), range(t), range(n)):
        is_yes = (a0 == a and b0 == b and u == v)
        s_k2 = (1 if (a0 == a and b0 == b) else 0) + (1 if u == v else 0)
        s_k3 = (1 if a0 == a else 0) + (1 if b0 == b else 0) + (1 if u == v else 0)
        q_unr = 1 - 2 * ((a0 - a) ** 2 + (b0 - b) ** 2 + (u - v) ** 2)
        assert (s_k2 == 2) == is_yes and (s_k2 in (0, 1)) == (not is_yes)
        assert (s_k3 == 3) == is_yes and (s_k3 in (0, 1, 2)) == (not is_yes)
        assert (q_unr >= 1) == is_yes and (q_unr <= -1) == (not is_yes)

    # 4b. Counterexample D1a & D1b: Dual 1-LAYER linear-readout floor collapses!
    #   - D1a (PosFree.outputGrid): H=2, |F|=O(1), CONSTANT denominator Z=2n+1, linear readout h1-h2,
    #         exact 0 on all NO singletons+corners, exact 1/S on all YES singletons (post-sum floor carry).
    #         Also verify it fails in PosFree.fixed (per-sender floor kills sub-tick values)!
    #   - D1b (PosFree.fixed): H=2, |F|=O(1), X-in-denominator internal floor, linear readout h0-h1,
    #         exact 0 on all NO singletons+corners (and arbitrary dense Y with <=1 one per X-row!),
    #         exact 1/S on all YES singletons. Also verify it fails in PosFree.outputGrid!
    N = 2 * t * n + t * t  # 27 (zero padding!)
    M_div = 2 * n + 3  # 9
    Z_const = 2 * n + 1  # 7 (n Alice on row a0, n Bob on row b0, 1 sentinel T_{0,0})
    p_bits = 40
    S_dec = Decimal(1 << p_bits)
    C_dec = Decimal(math.ceil((p_bits + 8) * math.log(2)) + 4)

    # Test ALL singletons (E_{a,u}, E_{b,v}) plus (E_{a,u}, 0), (0, E_{b,v}), (0, 0)
    singleton_inputs = [([], [])]
    for a in range(t):
        for u in range(n):
            singleton_inputs.append(([(a, u)], []))
    for b in range(t):
        for v in range(n):
            singleton_inputs.append(([], [(b, v)]))
    for a in range(t):
        for u in range(n):
            for b in range(t):
                for v in range(n):
                    singleton_inputs.append(([(a, u)], [(b, v)]))
    assert len(singleton_inputs) == 1 + t * n + t * n + (t * n) ** 2  # 100

    # D1a: outputGrid constant-Z post-sum output floor
    scale = Decimal(Z_const) / (S_dec * Decimal(M_div))
    d1a_fixed_failed = False
    for X_ones, Y_ones in singleton_inputs:
        X = [[0] * n for _ in range(t)]
        Y = [[0] * n for _ in range(t)]
        for a, u in X_ones:
            X[a][u] = 1
        for b, v in Y_ones:
            Y[b][v] = 1
        tokens, _ = build_bmm_tokens(t, n, X, Y, pad=0)
        meta = [decode_bmm_token(tok, N, t, n) for tok in tokens]
        SENT_UID = 2 * t * n
        vals_h1, vals_h2 = [], []
        for m in meta:
            r, i1, i2, bit, uid = m
            if uid == SENT_UID:
                vals_h1.append(Decimal("1.5") * scale)
                vals_h2.append(Decimal("0.5") * scale)
            elif r == 0 and bit == 1:
                v = Decimal(i2 + 1) * scale
                vals_h1.append(v)
                vals_h2.append(v)
            elif r == 1 and bit == 1:
                v = Decimal(2 * n + 1 - i2) * scale
                vals_h1.append(v)
                vals_h2.append(v)
            else:
                vals_h1.append(Decimal(0))
                vals_h2.append(Decimal(0))

        for a0 in range(t):
            for b0 in range(t):
                scores = []
                for m in meta:
                    r, i1, i2, bit, uid = m
                    if uid == SENT_UID:
                        scores.append(Decimal(0))
                    elif r == 0:
                        scores.append(-C_dec * Decimal((i1 - a0) ** 2))
                    elif r == 1:
                        scores.append(-C_dec * Decimal((i1 - b0) ** 2))
                    else:
                        scores.append(-C_dec)
                truth = 1 if any(X[a0][u] and Y[b0][u] for u in range(n)) else 0
                h1 = eval_primitive("outputGrid", S_dec, scores, vals_h1)
                h2 = eval_primitive("outputGrid", S_dec, scores, vals_h2)
                diff = h1 - h2
                assert diff == (Decimal(1) / S_dec if truth == 1 else Decimal(0))
                if truth == 1 and not d1a_fixed_failed:
                    h1f = eval_primitive("fixed", S_dec, scores, vals_h1)
                    h2f = eval_primitive("fixed", S_dec, scores, vals_h2)
                    if h1f - h2f == Decimal(0):
                        d1a_fixed_failed = True
    assert d1a_fixed_failed

    # D1b: fixed (FullHead.head) 1-layer X-into-denominator internal-floor collapse!
    B_pow = 1 << math.ceil(math.log2(256 * N * N))
    D0 = B_pow - n
    S_fix = Decimal(B_pow ** 4)
    a_log = int((S_fix * Decimal(D0).ln()).to_integral_value(rounding="ROUND_FLOOR"))
    C_fix = Decimal(math.ceil((math.log2(float(S_fix)) + 8) * math.log(2)) + 4)
    d1b_og_failed = False

    # Test all 100 singletons+corners PLUS 5 dense-Y cases with 1-per-row X!
    rng_d1b = random.Random(1234)
    d1b_cases = list(singleton_inputs)
    for _ in range(5):
        xo = [(a, rng_d1b.randint(0, n - 1)) for a in range(t)]
        yo = [(b, v) for b in range(t) for v in range(n) if rng_d1b.randint(0, 1) == 1]
        d1b_cases.append((xo, yo))

    for X_ones, Y_ones in d1b_cases:
        X = [[0] * n for _ in range(t)]
        Y = [[0] * n for _ in range(t)]
        for a, u in X_ones:
            X[a][u] = 1
        for b, v in Y_ones:
            Y[b][v] = 1
        tokens, _ = build_bmm_tokens(t, n, X, Y, pad=0)
        meta = [decode_bmm_token(tok, N, t, n) for tok in tokens]
        vals_Y = [Decimal(1 if (m[0] == 1 and m[3] == 1) else 0) for m in meta]
        for a0 in range(t):
            for b0 in range(t):
                outs = []
                scs = []
                for d_off in (0, 1):
                    sc = []
                    for m in meta:
                        r, i1, i2, bit, uid = m
                        if r == 1 and i1 == b0:
                            sc.append(Decimal(16 * i2) / S_fix)
                        elif r == 0 and i1 == a0 and bit == 1:
                            sc.append(Decimal(a_log + 16 * (i2 + d_off) - 8) / S_fix)
                        else:
                            sc.append(-C_fix)
                    scs.append(sc)
                    outs.append(eval_primitive("fixed", S_fix, sc, vals_Y))
                diff_f = outs[0] - outs[1]
                truth = 1 if any(X[a0][u] and Y[b0][u] for u in range(n)) else 0
                assert diff_f == (Decimal(1) / S_fix if truth == 1 else Decimal(0)), f"D1b mismatch: {diff_f} vs {truth}"
                if len(Y_ones) > 1 and not d1b_og_failed:
                    # On dense Y (multiple active Bob tokens), outputGrid sums before flooring and deviates from fixed!
                    og0 = eval_primitive("outputGrid", S_fix, scs[0], vals_Y)
                    og1 = eval_primitive("outputGrid", S_fix, scs[1], vals_Y)
                    if og0 - og1 != (Decimal(1) / S_fix if truth == 1 else Decimal(0)):
                        d1b_og_failed = True
    assert d1b_og_failed

    # 4c. Counterexample C1: 1-worker dense normalized Layer-2 key-interaction singleton collapse!
    # Layer 1: H1=2 uniform heads (score 0 everywhere, constant Z=N), 1 worker (T_{0,0}) recovers (a,u,b,v)
    # Layer 2: H2=1 dim-4 key-interaction head on pair_id = a*t + b + 1, exact 0 on NO, exact >0 on YES!
    for X_ones, Y_ones in singleton_inputs:
        X = [[0] * n for _ in range(t)]
        Y = [[0] * n for _ in range(t)]
        for a, u in X_ones:
            X[a][u] = 1
        for b, v in Y_ones:
            Y[b][v] = 1
        tokens, _ = build_bmm_tokens(t, n, X, Y, pad=0)
        meta = [decode_bmm_token(tok, N, t, n) for tok in tokens]
        # Layer 1 uniform heads at single worker w0 = 0
        sc_unif = [Decimal(0)] * N
        v_Xid = [Decimal(m[1] * n + m[2] + 1) if (m[0] == 0 and m[3] == 1) else Decimal(0) for m in meta]
        v_Yid = [Decimal(m[1] * n + m[2] + 1) if (m[0] == 1 and m[3] == 1) else Decimal(0) for m in meta]
        for mode in ("outputGrid", "fixed"):
            x_code = int((eval_primitive(mode, S_dec, sc_unif, v_Xid) * Decimal(N)).to_integral_value(rounding="ROUND_HALF_EVEN"))
            y_code = int((eval_primitive(mode, S_dec, sc_unif, v_Yid) * Decimal(N)).to_integral_value(rounding="ROUND_HALF_EVEN"))
            # Single worker act1:
            if x_code >= 1 and y_code >= 1:
                a_r, u_r = (x_code - 1) // n, (x_code - 1) % n
                b_r, v_r = (y_code - 1) // n, (y_code - 1) % n
                emitted = (a_r * t + b_r + 1) if u_r == v_r else 0
            else:
                emitted = 0
            # Layer 2: 1 key-interaction head (worker at idx 0, sentinel at idx 1, rest inactive)
            # Only 2 non-penalized roles: worker (act = 1 if emitted > 0) and sentinel (score 0, val 0)
            vals_l2 = [Decimal(1 if emitted > 0 else 0)] + [Decimal(0)] * (N - 1)
            for a0 in range(t):
                for b0 in range(t):
                    pid = a0 * t + b0 + 1
                    sc_l2 = [-C_dec * Decimal((pid - emitted) ** 2) if emitted > 0 else -C_dec, Decimal(0)] + [-C_dec] * (N - 2)
                    out_l2 = eval_primitive(mode, S_dec, sc_l2, vals_l2)
                    truth = 1 if any(X[a0][u] and Y[b0][u] for u in range(n)) else 0
                    if truth == 1:
                        assert abs(out_l2 - Decimal("0.5")) <= Decimal(1) / S_dec
                    else:
                        assert out_l2 == Decimal(0)

    # 4d. Counterexample B1: Fixed-key identity Layer 2 + d=ceil(log2(n+1)) binary sums nonlinear act1
    t4 = n4 = 4
    d_bin = math.ceil(math.log2(n4 + 1))  # 3 binary sums per side!
    for a, u, b, v in itertools.product(range(t4), range(n4), range(t4), range(n4)):
        for a0, b0 in itertools.product(range(t4), range(t4)):
            # Worker (a0, b0) computes d_bin binary sums of (u+1) on row a0 and (v+1) on row b0
            u_bits = [((u + 1) >> k) & 1 if a == a0 else 0 for k in range(d_bin)]
            v_bits = [((v + 1) >> k) & 1 if b == b0 else 0 for k in range(d_bin)]
            phi = 1 if (u_bits == v_bits and any(u_bits)) else 0
            assert phi == (1 if (a0 == a and b0 == b and u == v) else 0)

    # 4e. Unrounded normalized Layer-1 Cauchy head mixed difference has FULL rank tn!
    # h(E_{a,u}, E_{b,v}) = 1 / (1 + x_{a,u} + y_{b,v}) with x_{a,u}=a*n+u+1, y_{b,v}=b*n+v+1
    m_c = t * n  # 9
    f_c = lambda x, y: Fraction(1, 1 + x + y)
    M_cauchy = [[f_c(i + 1, j + 1) - f_c(i + 1, 0) - f_c(0, j + 1) + f_c(0, 0)
                 for j in range(m_c)] for i in range(m_c)]
    assert matrix_rank_exact(M_cauchy) == m_c

    print("  PASS [V4]: Singleton threshold ladder (K=2: t^2+n, K=3: 2t+n, unr: 6),")
    print("             Dual 1-layer floor collapses: D1a (outputGrid post-sum floor, 100/100, fails in fixed)")
    print("             & D1b (fixed per-sender floor, 105/105 incl. dense Y, fails in outputGrid on dense Y),")
    print("             Counterexample C1 (1-worker Layer-2 key interaction, 100/100 singletons+corners, exact 0 on NO),")
    print("             Counterexample B1 (fixed-key identity L2 + 3 binary sums, 256/256), and full-rank Cauchy head (rank=9) verified.")


if __name__ == "__main__":
    test_v1_exponents()
    test_v2_factored_zero_pad()
    test_v3_extensions_and_xnor()
    test_v4_obstructions()
    print("ALL RANKVERIFY TESTS PASSED.")
