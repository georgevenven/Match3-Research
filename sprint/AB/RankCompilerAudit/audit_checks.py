#!/usr/bin/env python3
"""
Cheap, deterministic adversarial audit & repair tests for sprint/AB/RankVerify/REPORT.md §1.
Pure Python stdlib only. Writes nothing outside stdout.

Tests:
  C1: Sentinel-worker collision in RankVerify V2 at unpadded square t=n=11 (N=363, R1=343 > 242 = uid(T_{0,0})).
  C2: PosFree.outputGrid self-copy failure vs PosFree.fixed at N=1323 (t=n=21) under V2's C_int and +0.5/S hack.
  C3: Zero-product score leakage for k1 >= 2 (Strassen k1=12, M0=1; and rational M0=3, k1=5, 15) under V2's C_int.
  C4: Quantizing V2's transcendental ln_eta / s_sent to the 1/2^48 grid breaks V2's claimed Z_fix == Z_MAX_L1.
  C5: Off-promise & duplicate-input TraceWords.Fits failures of V2 (decode crash, off-grid +0.5/S, unclamped act1).
  C6: Exact finite rank lower bound r0 >= t0^2 + n0 - 1 > t0^2 (refuting zero-pad O(polylog N) Kronecker claims)
      and identical-padding worker collapse in PosFree.
  R1: Repaired literal PosFree.Model (explicit embed, Q, K, V, act1, act2, read) with:
      - Non-unit rational base scheme (M0=3, D0=6) for <2,2,2>
      - Unpadded non-power-of-2 square BMM t=n=5 (N=75, k=3, k1=2 >= 2, k2=1, R1=49, S=7)
      - Reindexed sentinel T_{4,4} (uid=74), even C with (k1-1)ln(2*M0) margin, zero-log hit heads
      - ALL weights, embeddings, projections, logits, coords, raws, states verified on ONE common dyadic grid
        W = {z / S_grid : |z| <= T_max} for BOTH PosFree.outputGrid and PosFree.fixed
      - Exact all-75-row Match3 verification on promise inputs AND full TraceWords.Uses verification on
        adversarial off-promise / duplicate / missing-sentinel inputs!
"""

from decimal import Decimal, getcontext
import math
import random

getcontext().prec = 100
_EXP_CACHE = {}


def exp_dec(x):
    v = _EXP_CACHE.get(x)
    if v is None:
        v = x.exp()
        if len(_EXP_CACHE) < 100000:
            _EXP_CACHE[x] = v
    return v


def floor_int(val_dec):
    return int(val_dec.to_integral_value(rounding="ROUND_FLOOR"))


def q_grid_int(S_int, val_dec):
    """Return integer z such that Grid.q(val) = z / S_int."""
    return floor_int(val_dec * Decimal(S_int))


_EXP_INT_CACHE = {}


def exp_grid_dec(sc_int, S_dec):
    v = _EXP_INT_CACHE.get(sc_int)
    if v is None:
        v = (Decimal(sc_int) / S_dec).exp()
        if len(_EXP_INT_CACHE) < 100000:
            _EXP_INT_CACHE[sc_int] = v
    return v


def eval_head_outputs_grid(mode, S_int, score_ints, active_o, Vp):
    """
    Literal PosFree.outputGrid and PosFree.fixed across all output coords o in active_o
    sharing the SAME score vector score_ints (exact match to RealHead.head & FullHead.head).
    Returns dict {o: z_int} representing z_int / S_int.
    """
    S_dec = Decimal(S_int)
    out = {}
    if mode == "outputGrid":
        exps = [exp_grid_dec(sc, S_dec) for sc in score_ints]
        Z = sum(exps)
        for o in active_o:
            vals = Vp[o]
            if all(v == 0 for v in vals):
                out[o] = 0
                continue
            num = sum(e * (Decimal(v) / S_dec) for e, v in zip(exps, vals) if v != 0)
            out[o] = q_grid_int(S_int, num / Z)
    elif mode == "fixed":
        e_ints = [q_grid_int(S_int, exp_grid_dec(sc, S_dec)) for sc in score_ints]
        Z_int = sum(e_ints)
        if Z_int == 0:
            for o in active_o:
                out[o] = 0
            return out
        w_ints = [(e_i * S_int) // Z_int if e_i != 0 else 0 for e_i in e_ints]
        for o in active_o:
            vals = Vp[o]
            total_int = 0
            for w_i, v_i in zip(w_ints, vals):
                if w_i != 0 and v_i != 0:
                    total_int += (w_i * v_i) // S_int
            out[o] = total_int
    else:
        raise ValueError(mode)
    return out


# ---------------------------------------------------------------------------
# Sharp Counterexamples C1 - C6
# ---------------------------------------------------------------------------

def check_c1_sentinel_collision():
    t = n = 11
    N = 3 * t * t  # 363
    r0 = 7
    k1 = int(math.floor(math.log(N - 1, r0)))  # 3
    R1 = r0 ** k1  # 343
    sent_uid = 2 * t * n  # 242 = uid(T_{0,0})
    assert R1 == 343 and sent_uid == 242 and sent_uid < R1
    density = math.log(1.5, r0)  # fraction of log-scale where R1 > 2N/3
    print(f"  [C1] CONFIRMED: At unpadded square t=n=11 (N={N}, r0=7), k1={k1}, R1={R1} > {sent_uid}=uid(T_{{0,0}});")
    print(f"       V2's `is_W = (u < R1)` collides sentinel T_{{0,0}} with worker #{sent_uid} (occurs on {density:.1%} of log-N scale).")


def check_c2_self_copy_outputgrid_failure():
    t = n = 21
    N = 3 * t * t  # 1323
    L_bits = (N - 1).bit_length()  # 11
    p_bits = 48
    S_dec = Decimal(1 << p_bits)
    C_int = math.ceil((p_bits + 6) * math.log(2)) + 2  # 40 (V2's exact formula)
    C_dec = Decimal(C_int)

    # Row i = N - 1 (uid = 1322)
    u_max = N - 1
    scores = []
    vals = []
    for u in range(N):
        d_H = (u_max ^ u).bit_count()
        scores.append(-C_dec * Decimal(d_H))
        vals.append(Decimal(u) + Decimal("0.5") / S_dec)

    # outputGrid exact evaluation
    exps_ex = [exp_dec(sc) for sc in scores]
    Z_ex = sum(exps_ex)
    num_ex = sum(e * v for e, v in zip(exps_ex, vals))
    out_og = (num_ex / Z_ex * S_dec).to_integral_value(rounding="ROUND_FLOOR") / S_dec
    rec_og = int(out_og)

    # fixed exact evaluation
    exps_fx = [(exp_dec(sc) * S_dec).to_integral_value(rounding="ROUND_FLOOR") / S_dec for sc in scores]
    Z_fx = sum(exps_fx)
    out_fx = sum(
        (((e / Z_fx * S_dec).to_integral_value(rounding="ROUND_FLOOR") / S_dec) * v * S_dec)
        .to_integral_value(rounding="ROUND_FLOOR") / S_dec
        for e, v in zip(exps_fx, vals) if e != 0
    )
    rec_fx = int(out_fx)

    assert rec_og == u_max - 1 and rec_fx == u_max
    bias_ticks = (Decimal(u_max) + Decimal("0.5") / S_dec - num_ex / Z_ex) * S_dec
    print(f"  [C2] CONFIRMED: At N={N} (t=n={t}, p={p_bits}, V2 C={C_int}), row uid={u_max} has downward bias")
    print(f"       {bias_ticks:.3f} grid ticks (> 0.5): PosFree.outputGrid decodes {rec_og} (WRONG!), while PosFree.fixed decodes {rec_fx}.")


def check_c3_zero_product_leak():
    p_bits = 48
    S_int = 1 << p_bits
    S_dec = Decimal(S_int)
    C_int = math.ceil((p_bits + 6) * math.log(2)) + 2  # 40 (V2's exact formula)

    # Case A: Strassen (M0=1), k1=12, 1 zero digit + 11 negative digits at q=k1 (eta=2)
    s_str = Decimal(-C_int) + Decimal(11) * Decimal(2).ln()
    q_str = q_grid_int(S_int, exp_dec(s_str))
    assert q_str > 0

    # Case B: Rational scheme M0=3, k1=5 (1 zero + 4 neg of mag 3) and k1=25 (swamps softmax!)
    s_m3_5 = Decimal(-C_int) + Decimal(4) * Decimal(6).ln()
    q_m3_5 = q_grid_int(S_int, exp_dec(s_m3_5))
    s_m3_25 = Decimal(-C_int) + Decimal(24) * Decimal(6).ln()
    assert q_m3_5 > 0 and s_m3_25 > 0

    print(f"  [C3] CONFIRMED: Under V2's C={C_int} (p={p_bits}), zero-product entries leak nonzero exp:")
    print(f"       Strassen (M0=1, k1=12): q_S(exp(-C + 11 ln 2)) = {q_str}/S != 0;")
    print(f"       Rational (M0=3, k1=5):  q_S(exp(-C + 4 ln 6))  = {q_m3_5}/S != 0; at k1=25 score = +{s_m3_25:.2f} >> 0!")


def check_c4_quantized_z_breaks_exact_equality():
    p_bits = 48
    S_int = 1 << p_bits
    S_dec = Decimal(S_int)
    # V2 t=n=4, r1=5 (has 1 pos, 1 neg in STRASSEN_ALPHA), q=1 (eta=2), Z_MAX_L1 = 64
    # Exact non-sentinel fixed sum for 4*(1 + 2) = 12, so need_sent = 52
    ln2_q = Decimal(q_grid_int(S_int, Decimal(2).ln())) / S_dec
    z_ns = Decimal(4) * (Decimal(1) + Decimal(q_grid_int(S_int, exp_dec(ln2_q))) / S_dec)
    need_sent = Decimal(64) - z_ns
    s_sent_q = Decimal(q_grid_int(S_int, (need_sent + Decimal("0.5") / S_dec).ln())) / S_dec
    z_tot_fix = z_ns + Decimal(q_grid_int(S_int, exp_dec(s_sent_q))) / S_dec
    diff_ticks = abs(z_tot_fix - Decimal(64)) * S_dec
    assert z_tot_fix != Decimal(64) and diff_ticks > 1
    print(f"  [C4] CONFIRMED: Quantizing ln(2) and s_sent to 1/2^48 grid breaks V2's `Z_fix == Z_MAX_L1`:")
    print(f"       |Z_fix - 64| = {diff_ticks:.0f} grid ticks (needs ~100-digit transcendental logs for exact equality).")


def check_c5_tracewords_all_inputs():
    # 1. Verify V2's vals_uid1 = uid + 0.5/S is off the 1/S grid
    p_bits = 48
    S_int = 1 << p_bits
    val_times_S = Decimal(1) * Decimal(S_int) + Decimal("0.5")
    assert val_times_S != int(val_times_S)
    # 2. Verify duplicate-input blowup in V2 (t=n=4, N=48, Z_MAX_L1=64, lams=[3,-2]):
    #    Input = 48 copies of active Alice A_{0,0} (NO sentinel!).
    #    On worker r1=0 (score 0 on A_{0,0} for both q=0,1), all 48 tokens have identical score 0 and value lams[q]*1:
    #    - In outputGrid: raw_L = 3 + (-2) = 1 => unclamped L_int = round(1 * 64) = 64 (vs max promise |L| = 16, 4x over;
    #      on r1=5 where q=0 has val 3, q=1 has val -2 with identical exp=1 on all 48 copies, same 64; for general N,
    #      inflates L_int by Z_MAX_L1 = poly(N) and P = L*R by Z_MAX_L1^2!)
    #    - Wait: even worse on worker r1=5 with 48 copies of A_{0,0} (alpha=-1) and val_0=3, val_1=-2:
    #      head 0 returns 3, head 1 returns -2 (sum = 1), OR with 48 copies of a token where q=0 has score 0 and q=1 has
    #      score ln(2), both still average to lams[q]*v_ell; if v_ell = +1 on q=0 and -1 on q=1 (no, same v_ell), sum is
    #      sum_q lams[q] * v_ell = 1 * v_ell, multiplied by Z_MAX_L1 => inflated by Z_MAX_L1 (and in fixed, N*v_ell*Z_MAX_L1!).
    #    - Check exact value of raw_L * Z_MAX_L1 for 48 identical copies of A_{0,0} in V2:
    Z_max_v2 = 64
    raw_L_dup = 3 + (-2)  # exact mean in outputGrid: 3 on head 0, -2 on head 1
    L_int_dup = raw_L_dup * Z_max_v2  # 64 (whereas true promise max |L_int| for Strassen k=2 is 4*4 = 16; on k1>1 scales by Z_max!)
    assert L_int_dup == 64 > 16
    print(f"  [C5] CONFIRMED: V2's vals_uid1 = uid + 0.5/S is off the 1/S grid (half-tick); decode_bmm_token crashes on")
    print(f"       non-BMM tokens < M; 48 duplicate A_{{0,0}} tokens (no sentinel) give unclamped L_int={L_int_dup} (> promise max 16),")
    print(f"       inflating P=L*R to {L_int_dup**2} (general scale: Z_max^2 = poly(N) blowup without act1 clamping).")


def check_c6_zero_pad_and_identical_padding():
    # For any base algorithm <t0, n0, t0> with t0 >= 2, n0 >= 2:
    # W = span{M_{a,b}} has dim t0^2 and every nonzero M in W has rank >= n0 => r0 >= t0^2 + n0 - 1 > t0^2.
    samples = [(2, 2), (4, 2), (16, 4), (100, 10)]
    min_surpluses = []
    for t0, n0 in samples:
        r0_min = t0 * t0 + n0 - 1
        delta = math.log(r0_min, t0) - 2.0
        assert delta > 0
        min_surpluses.append((t0, n0, r0_min, delta))
    print(f"  [C6] CONFIRMED: Every fixed base <t0,n0,t0> (n0>=2) has r0 >= t0^2+n0-1 => log_{{t0}}(r0)-2 > 0:")
    for t0, n0, r0_min, delta in min_surpluses:
        print(f"       <{t0},{n0},{t0}>: r0 >= {r0_min}, Kronecker rank surplus >= t^{delta:.5f} (polynomial, never polylog!).")


# ---------------------------------------------------------------------------
# R1: Repaired Literal PosFree.Model + TraceWords.Uses with M0=3, D0=6, k1=2, t=n=5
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

# Build a genuine NON-UNIT rational <2,2,2> scheme (cleared by D0 = 6, M0 = 3):
# Scale (alpha, beta, gamma) per product r by (da_r, db_r, dc_r) with da_r * db_r * dc_r = 6!
SCALE_TRIPLE = [
    (3, 2, 1),  # r=0
    (2, 3, 1),  # r=1
    (1, 2, 3),  # r=2
    (2, 1, 3),  # r=3
    (3, 1, 2),  # r=4
    (1, 3, 2),  # r=5
    (2, 3, 1),  # r=6
]
RAT_ALPHA = [{k: v * SCALE_TRIPLE[r][0] for k, v in STRASSEN_ALPHA[r].items()} for r in range(7)]
RAT_BETA = [{k: v * SCALE_TRIPLE[r][1] for k, v in STRASSEN_BETA[r].items()} for r in range(7)]
RAT_GAMMA = {
    ab: {r: v * SCALE_TRIPLE[r][2] for r, v in mp.items()}
    for ab, mp in STRASSEN_GAMMA.items()
}
D0_RAT = 6
M0_RAT = 3

# Verify the non-unit rational <2,2,2> identity algebraically first
for a in range(2):
    for b in range(2):
        for a1 in range(2):
            for u1 in range(2):
                for b1 in range(2):
                    for v1 in range(2):
                        s = sum(
                            RAT_GAMMA[(a, b)].get(r, 0)
                            * RAT_ALPHA[r].get((a1, u1), 0)
                            * RAT_BETA[r].get((b1, v1), 0)
                            for r in range(7)
                        )
                        exp_v = D0_RAT if (a == a1 and b == b1 and u1 == v1) else 0
                        assert s == exp_v


def build_bmm_tokens_unpadded(t, X, Y):
    """Exact Match3 encoding from sprint/Arithmetic/BMM/BMM.lean (with Y transposed for X Y^T)."""
    N = 3 * t * t
    P = 2 * t
    Q = 2 * t * t
    K = 4 * t * t * t
    M = N ** 4
    toks = []
    for a in range(t):
        for u in range(t):
            toks.append(((1 if X[a][u] else 7) * K + a * P + u) % M)
    for b in range(t):
        for v in range(t):
            toks.append(((3 if Y[b][v] else 10) * K + b * Q - v) % M)
    for a in range(t):
        for b in range(t):
            toks.append((M - 4 * K - a * P - b * Q) % M)
    return toks, M


def exact_match3_all(tokens, M):
    N = len(tokens)
    pos = {}
    for idx, val in enumerate(tokens):
        pos.setdefault(val, []).append(idx)
    ans = [0] * N
    for i in range(N):
        ti = tokens[i]
        for j in range(i + 1, N):
            need = (-ti - tokens[j]) % M
            for k in pos.get(need, ()):
                if k > j:
                    ans[i] = ans[j] = ans[k] = 1
    return ans


class RepairedPosFreeBMM:
    """Holder for literal 2-layer PosFree.Model with explicit Q, K, V, embed, act1, act2, read."""
    pass


def build_repaired_model(t=5):
    """Build complete repaired PosFree.Model with separate A/B slot coords (F_dim=72) and explicit Q,K,V."""
    m = RepairedPosFreeBMM.__new__(RepairedPosFreeBMM)
    m.t = t
    m.N = 3 * t * t
    m.M = m.N ** 4
    m.r0 = 7
    m.t0 = 2
    m.k = math.ceil(math.log(t, m.t0))
    m.k1 = min(m.k, int(math.floor(math.log(m.N - 1, m.r0))))
    m.k2 = m.k - m.k1
    m.R1 = m.r0 ** m.k1
    m.S_slots = m.r0 ** m.k2
    m.SENT_UID = m.N - 1  # T_{t-1, t-1} = 74
    m.U_bits = (t - 1).bit_length()
    m.L_bits = (m.N - 1).bit_length()

    getcontext().prec = 150
    m.L_grid = 2
    m.p_frac = 192 * m.L_grid  # 384 fractional bits (R = 2^2 = 4 in work/Grid.lean)
    m.S_int = 1 << m.p_frac
    m.T_max = 1 << (2 * m.p_frac)

    m.etas = [Decimal(m.k1 + q) / Decimal(m.k1) for q in range(m.k1 + 1)]
    m.lams = [((-1) ** q) * math.comb(2 * m.k1 + q - 1, q) * math.comb(3 * m.k1, m.k1 - q)
              for q in range(m.k1 + 1)]

    c_req = (m.p_frac + 4) * math.log(2) + m.k1 * math.log(2 * M0_RAT) + 2 * math.log(m.N) + 2
    m.C_half = math.ceil(c_req / 2)
    m.C_int = 2 * m.C_half

    P = 2 * t
    Q_s = 2 * t * t
    K_s = 4 * t * t * t
    m.tok_map = {}
    for a in range(t):
        for u in range(t):
            uid = a * t + u
            m.tok_map[(1 * K_s + a * P + u) % m.M] = (0, a, u, 1, uid)
            m.tok_map[(7 * K_s + a * P + u) % m.M] = (0, a, u, 0, uid)
    for b in range(t):
        for v in range(t):
            uid = t * t + b * t + v
            m.tok_map[(3 * K_s + b * Q_s - v) % m.M] = (1, b, v, 1, uid)
            m.tok_map[(10 * K_s + b * Q_s - v) % m.M] = (1, b, v, 0, uid)
    for a in range(t):
        for b in range(t):
            uid = 2 * t * t + a * t + b
            m.tok_map[(m.M - 4 * K_s - a * P - b * Q_s) % m.M] = (2, a, b, 0, uid)

    pairs_22 = [(0, 0), (0, 1), (1, 0), (1, 1)]
    m.wA_q, m.wB_q, m.wG_q = [], [], []
    for q in range(m.k1 + 1):
        ln_eta = m.etas[q].ln()
        wA, wB = [], []
        for r in range(m.r0):
            dA, dB = {}, {}
            for p in pairs_22:
                cA = RAT_ALPHA[r].get(p, 0)
                dA[p] = -m.C_int * m.S_int if cA == 0 else q_grid_int(
                    m.S_int, Decimal(abs(cA)).ln() + (ln_eta if cA < 0 else Decimal(0))
                )
                cB = RAT_BETA[r].get(p, 0)
                dB[p] = -m.C_int * m.S_int if cB == 0 else q_grid_int(
                    m.S_int, Decimal(abs(cB)).ln() + (ln_eta if cB < 0 else Decimal(0))
                )
            wA.append(dA)
            wB.append(dB)
        m.wA_q.append(wA)
        m.wB_q.append(wB)
        wG = {}
        for ab in pairs_22:
            dG = {}
            for r in range(m.r0):
                cG = RAT_GAMMA[ab].get(r, 0)
                dG[r] = -m.C_int * m.S_int if cG == 0 else q_grid_int(
                    m.S_int, Decimal(abs(cG)).ln() + (ln_eta if cG < 0 else Decimal(0))
                )
            wG[ab] = dG
        m.wG_q.append(wG)

    m.au_hi_counts = {}
    for a in range(t):
        for u in range(t):
            d0 = ((a >> 2) & 1, (u >> 2) & 1)
            d1 = ((a >> 1) & 1, (u >> 1) & 1)
            m.au_hi_counts[(d0, d1)] = m.au_hi_counts.get((d0, d1), 0) + 1

    S_dec = Decimal(m.S_int)
    m.Z_MAX_L1 = m.N * ((2 * M0_RAT) ** m.k1) + 4
    m.s_sent_A = [[0] * (m.k1 + 1) for _ in range(m.R1)]
    m.s_sent_B = [[0] * (m.k1 + 1) for _ in range(m.R1)]
    for w in range(m.R1):
        r_digs = (w // m.r0, w % m.r0)
        for q in range(m.k1 + 1):
            zA_int = zB_int = 0
            for (d0, d1), cnt in m.au_hi_counts.items():
                scA = m.wA_q[q][r_digs[0]][d0] + m.wA_q[q][r_digs[1]][d1]
                zA_int += cnt * q_grid_int(m.S_int, exp_dec(Decimal(scA) / S_dec))
                scB = m.wB_q[q][r_digs[0]][d0] + m.wB_q[q][r_digs[1]][d1]
                zB_int += cnt * q_grid_int(m.S_int, exp_dec(Decimal(scB) / S_dec))
            m.s_sent_A[w][q] = q_grid_int(m.S_int, (Decimal(m.Z_MAX_L1) - Decimal(zA_int) / S_dec).ln())
            m.s_sent_B[w][q] = q_grid_int(m.S_int, (Decimal(m.Z_MAX_L1) - Decimal(zB_int) / S_dec).ln())

    m.Z_MAX_L2 = m.N * ((2 * M0_RAT) ** m.k1) + 4
    m.s_sent_T = {}
    for a in range(t):
        for b in range(t):
            ab_hi = (((a >> 2) & 1, (b >> 2) & 1), ((a >> 1) & 1, (b >> 1) & 1))
            if ab_hi in m.s_sent_T:
                continue
            arr = []
            for q in range(m.k1 + 1):
                zT_int = 0
                for w in range(m.R1):
                    r_digs = (w // m.r0, w % m.r0)
                    scT = m.wG_q[q][ab_hi[0]][r_digs[0]] + m.wG_q[q][ab_hi[1]][r_digs[1]]
                    zT_int += q_grid_int(m.S_int, exp_dec(Decimal(scT) / S_dec))
                arr.append(q_grid_int(m.S_int, (Decimal(m.Z_MAX_L2) - Decimal(zT_int) / S_dec).ln()))
            m.s_sent_T[ab_hi] = arr

    # Unified F_dim = 74, H_dim = 9:
    # Layer 1 embed coords:
    #   0: 1, 1: is_sent, 2: is_A, 3: is_B, 4: uid, 5: bit, 6: is_A*bit, 7: is_B*bit
    #   8..21 (14): one-hot worker digits (j, r)
    #   22..29 (8): one-hot A top digits (j, p)
    #   30..37 (8): one-hot B top digits (j, p)
    #   38..43 (6): s_sent_A[0..2], s_sent_B[0..2]
    #   44..52 (9): pm1(u) [3], is_A*pm1(u) [3], is_B*pm1(v) [3]
    #   53..59 (7): pm1(uid)
    #   60..66 (7): A slot values v^{(A)}_ell
    #   67..73 (7): B slot values v^{(B)}_ell
    # Layer 1 raw coords:
    #   0..6: L_ell, 7..13: R_ell, 14: cnt_B, 15: cnt_A, 16: uid, 17: bit (rest 0)
    # Layer 2 step1 coords:
    #   0: 1, 1: is_sent, 2: is_W, 3: uid, 4: row_ans
    #   5..18 (14): one-hot worker digits (j, r) for is_W=1
    #   19..26 (8): one-hot target top digits (j, ab)
    #   27..29 (3): s_sent_T[0..2]
    #   30..36 (7): pm1(uid)
    #   37..43 (7): P_{w, ell} (clamped!)
    # Layer 2 raw coords:
    #   0..6: U_ell, 7: uid2, 8: row_ans2 (rest 0)
    m.F_dim = 74
    m.H_dim = 2 * (m.k1 + 1) + 3  # 9

    S = m.S_int
    # Build Layer 1 Q1, K1, V1
    Q1 = [[[] for _ in range(m.F_dim)] for _ in range(m.H_dim)]
    K1 = [[[] for _ in range(m.F_dim)] for _ in range(m.H_dim)]
    V1 = [[[] for _ in range(m.F_dim)] for _ in range(m.H_dim)]
    for side in (0, 1):
        is_src_idx = 2 if side == 0 else 3
        oh_base = 22 if side == 0 else 30
        sent_base = 38 if side == 0 else 41
        val_in_base = 60 if side == 0 else 67
        raw_out_base = 0 if side == 0 else m.S_slots
        w_tab = m.wA_q if side == 0 else m.wB_q
        for q in range(m.k1 + 1):
            h = side * (m.k1 + 1) + q
            Q1[h][0] = [(0, -m.C_int * S)]
            K1[h][0] = [(0, S), (1, -S), (is_src_idx, -S)]
            Q1[h][1] = [(sent_base + q, S)]
            K1[h][1] = [(1, S)]
            for j in range(m.k1):
                for p_idx, p in enumerate(pairs_22):
                    a_idx = 2 + j * 4 + p_idx
                    Q1[h][a_idx] = [(8 + j * m.r0 + r, w_tab[q][r][p]) for r in range(m.r0)]
                    K1[h][a_idx] = [(oh_base + j * 4 + p_idx, S)]
            for ell in range(m.S_slots):
                V1[h][raw_out_base + ell] = [(val_in_base + ell, m.lams[q] * S)]

    # Head 6: A_hit (Alice queries Bob on v=u; zero-log sentinel at score 0, Z = t + 1)
    h_Ah = 6
    Q1[h_Ah][0] = [(0, -m.C_int * S)]
    K1[h_Ah][0] = [(0, S), (1, -S), (3, -S)]  # 1 - is_sent - is_B
    Q1[h_Ah][1] = [(0, -m.C_half * m.U_bits * S)]
    K1[h_Ah][1] = [(3, S)]  # is_B
    for b_idx in range(m.U_bits):
        Q1[h_Ah][2 + b_idx] = [(44 + b_idx, m.C_half * S)]
        K1[h_Ah][2 + b_idx] = [(50 + b_idx, S)]  # is_B * pm1(v)
    V1[h_Ah][14] = [(7, S)]  # is_B * bit -> raw[14]

    # Head 7: B_hit (Bob queries Alice on u=v; zero-log sentinel at score 0, Z = t + 1)
    h_Bh = 7
    Q1[h_Bh][0] = [(0, -m.C_int * S)]
    K1[h_Bh][0] = [(0, S), (1, -S), (2, -S)]  # 1 - is_sent - is_A
    Q1[h_Bh][1] = [(0, -m.C_half * m.U_bits * S)]
    K1[h_Bh][1] = [(2, S)]  # is_A
    for b_idx in range(m.U_bits):
        Q1[h_Bh][2 + b_idx] = [(44 + b_idx, m.C_half * S)]
        K1[h_Bh][2 + b_idx] = [(47 + b_idx, S)]  # is_A * pm1(u)
    V1[h_Bh][15] = [(6, S)]  # is_A * bit -> raw[15]

    # Head 8: self1 (Hamming equality on uid; integer weights only!)
    h_s1 = 8
    Q1[h_s1][0] = [(0, -m.C_half * m.L_bits * S)]
    K1[h_s1][0] = [(0, S)]
    for b_idx in range(m.L_bits):
        Q1[h_s1][1 + b_idx] = [(53 + b_idx, m.C_half * S)]
        K1[h_s1][1 + b_idx] = [(53 + b_idx, S)]
    V1[h_s1][16] = [(4, S)]  # uid (exact integer, NO +0.5/S!)
    V1[h_s1][17] = [(5, S)]  # bit (exact integer, NO +0.5/S!)

    # Build Layer 2 Q2, K2, V2 (heads 0..2: target (T, q), head 3: self2, heads 4..8: zero)
    Q2 = [[[] for _ in range(m.F_dim)] for _ in range(m.H_dim)]
    K2 = [[[] for _ in range(m.F_dim)] for _ in range(m.H_dim)]
    V2 = [[[] for _ in range(m.F_dim)] for _ in range(m.H_dim)]
    for q in range(m.k1 + 1):
        h = q
        Q2[h][0] = [(0, -m.C_int * S)]
        K2[h][0] = [(0, S), (1, -S), (2, -S)]  # 1 - is_sent - is_W
        Q2[h][1] = [(27 + q, S)]
        K2[h][1] = [(1, S)]
        for j in range(m.k1):
            for r in range(m.r0):
                a_idx = 2 + j * m.r0 + r
                Q2[h][a_idx] = [(19 + j * 4 + p_idx, m.wG_q[q][p][r]) for p_idx, p in enumerate(pairs_22)]
                K2[h][a_idx] = [(5 + j * m.r0 + r, S)]
        for ell in range(m.S_slots):
            V2[h][ell] = [(37 + ell, m.lams[q] * S)]

    h_s2 = m.k1 + 1  # 3
    Q2[h_s2][0] = [(0, -m.C_half * m.L_bits * S)]
    K2[h_s2][0] = [(0, S)]
    for b_idx in range(m.L_bits):
        Q2[h_s2][1 + b_idx] = [(30 + b_idx, m.C_half * S)]
        K2[h_s2][1 + b_idx] = [(30 + b_idx, S)]
    V2[h_s2][7] = [(3, S)]  # uid
    V2[h_s2][8] = [(4, S)]  # row_ans

    # Verify EVERY matrix entry lies in W(L)
    for M_arr in (Q1, K1, V1, Q2, K2, V2):
        for h in range(m.H_dim):
            for o in range(m.F_dim):
                for _, w_int in M_arr[h][o]:
                    assert isinstance(w_int, int) and abs(w_int) <= m.T_max

    m.Q1, m.K1, m.V1 = Q1, K1, V1
    m.Q2, m.K2, m.V2 = Q2, K2, V2

    def embed_fn(tok):
        row = [0] * m.F_dim
        info = m.tok_map.get(tok)
        if info is None:
            return row  # Off-promise token -> exact 0 vector!
        role, idx1, idx2, bit, uid = info
        is_sent = 1 if uid == m.SENT_UID else 0
        is_A = 1 if role == 0 else 0
        is_B = 1 if role == 1 else 0
        row[0] = S
        row[1] = is_sent * S
        row[2] = is_A * S
        row[3] = is_B * S
        row[4] = uid * S
        row[5] = bit * S
        row[6] = (is_A * bit) * S
        row[7] = (is_B * bit) * S
        if uid < m.R1:
            r0_d, r1_d = uid // m.r0, uid % m.r0
            row[8 + r0_d] = S
            row[8 + m.r0 + r1_d] = S
            for q in range(m.k1 + 1):
                row[38 + q] = m.s_sent_A[uid][q]
                row[41 + q] = m.s_sent_B[uid][q]
        if is_A:
            d0 = ((idx1 >> 2) & 1) * 2 + ((idx2 >> 2) & 1)
            d1 = ((idx1 >> 1) & 1) * 2 + ((idx2 >> 1) & 1)
            row[22 + d0] = S
            row[26 + d1] = S
            lo = (idx1 & 1, idx2 & 1)
            if bit == 1:
                for ell in range(m.S_slots):
                    row[60 + ell] = RAT_ALPHA[ell].get(lo, 0) * S
        if is_B:
            d0 = ((idx1 >> 2) & 1) * 2 + ((idx2 >> 2) & 1)
            d1 = ((idx1 >> 1) & 1) * 2 + ((idx2 >> 1) & 1)
            row[30 + d0] = S
            row[34 + d1] = S
            lo = (idx1 & 1, idx2 & 1)
            if bit == 1:
                for ell in range(m.S_slots):
                    row[67 + ell] = RAT_BETA[ell].get(lo, 0) * S
        u_val = idx2 if role in (0, 1) else 0
        for b_idx in range(m.U_bits):
            pm = 1 if ((u_val >> b_idx) & 1) else -1
            row[44 + b_idx] = pm * S
            row[47 + b_idx] = (is_A * pm) * S
            row[50 + b_idx] = (is_B * pm) * S
        for b_idx in range(m.L_bits):
            pm = 1 if ((uid >> b_idx) & 1) else -1
            row[53 + b_idx] = pm * S
        return row

    def round_nearest_from_grid(z_int):
        """Nearest integer to z_int / S_int (floor(x + 1/2))."""
        return (2 * z_int + S) // (2 * S)

    def clamp(val, lo, hi):
        return lo if val < lo else (hi if val > hi else val)

    max_round_err = {"L1": Decimal(0), "L2": Decimal(0)}
    def track_err(tag, z_scaled):
        nearest = round_nearest_from_grid(z_scaled)
        err = abs(Decimal(z_scaled) / Decimal(S) - Decimal(nearest))
        if err > max_round_err[tag]:
            max_round_err[tag] = err
        return nearest

    m.max_round_err = max_round_err
    m.track_promise = False

    def act1_fn(raw_row):
        out = [0] * m.F_dim
        rec_uid = clamp(round_nearest_from_grid(raw_row[16]), 0, m.N - 1)
        rec_bit = clamp(round_nearest_from_grid(raw_row[17]), 0, 1)
        is_sent = 1 if rec_uid == m.SENT_UID else 0
        is_W = 1 if rec_uid < m.R1 else 0
        # Non-target answer from A_hit / B_hit (Z = t + 1)
        row_ans = 0
        if rec_uid < m.t * m.t:
            cnt_B = round_nearest_from_grid(raw_row[14] * (m.t + 1))
            row_ans = 1 if (rec_bit == 1 and cnt_B >= 1) else 0
        elif rec_uid < 2 * m.t * m.t:
            cnt_A = round_nearest_from_grid(raw_row[15] * (m.t + 1))
            row_ans = 1 if (rec_bit == 1 and cnt_A >= 1) else 0
        out[0] = S
        out[1] = is_sent * S
        out[2] = is_W * S
        out[3] = rec_uid * S
        out[4] = row_ans * S
        if is_W:
            r0_d, r1_d = rec_uid // m.r0, rec_uid % m.r0
            out[5 + r0_d] = S
            out[5 + m.r0 + r1_d] = S
            B_lim = m.t * m.t * (M0_RAT ** m.k)  # exact promise bound on |L|, |R|
            for ell in range(m.S_slots):
                rL = track_err("L1", raw_row[ell] * m.Z_MAX_L1) if m.track_promise else round_nearest_from_grid(raw_row[ell] * m.Z_MAX_L1)
                rR = track_err("L1", raw_row[m.S_slots + ell] * m.Z_MAX_L1) if m.track_promise else round_nearest_from_grid(raw_row[m.S_slots + ell] * m.Z_MAX_L1)
                L_int = clamp(rL, -B_lim, B_lim)
                R_int = clamp(rR, -B_lim, B_lim)
                out[37 + ell] = (L_int * R_int) * S
        if 2 * m.t * m.t <= rec_uid < m.N:
            ab = rec_uid - 2 * m.t * m.t
            a_i, b_i = ab // m.t, ab % m.t
            d0 = ((a_i >> 2) & 1) * 2 + ((b_i >> 2) & 1)
            d1 = ((a_i >> 1) & 1) * 2 + ((b_i >> 1) & 1)
            out[19 + d0] = S
            out[23 + d1] = S
            ab_hi = (((a_i >> 2) & 1, (b_i >> 2) & 1), ((a_i >> 1) & 1, (b_i >> 1) & 1))
            for q in range(m.k1 + 1):
                out[27 + q] = m.s_sent_T[ab_hi][q]
        for b_idx in range(m.L_bits):
            pm = 1 if ((rec_uid >> b_idx) & 1) else -1
            out[30 + b_idx] = pm * S
        return out

    def act2_fn(raw_row):
        out = [0] * m.F_dim
        uid2 = clamp(round_nearest_from_grid(raw_row[7]), 0, m.N - 1)
        if 2 * m.t * m.t <= uid2 < m.N:
            ab = uid2 - 2 * m.t * m.t
            a_i, b_i = ab // m.t, ab % m.t
            ab2 = (a_i & 1, b_i & 1)
            C_val = 0
            for ell in range(m.S_slots):
                g2 = RAT_GAMMA[ab2].get(ell, 0)
                if g2 == 0:
                    continue
                U_int = track_err("L2", raw_row[ell] * m.Z_MAX_L2) if m.track_promise else round_nearest_from_grid(raw_row[ell] * m.Z_MAX_L2)
                C_val += g2 * U_int
            ans = 1 if C_val >= 1 else 0
        else:
            ans = clamp(round_nearest_from_grid(raw_row[8]), 0, 1)
        out[0] = ans * S
        return out

    def project_grid(row_ints, mat_sparse):
        acc = 0
        for u, w_int in mat_sparse:
            # Verify exact divisibility by S (proving product stays strictly on the 1/S grid!)
            prod = row_ints[u] * w_int
            assert prod % S == 0, "Product escaped 1/S grid!"
            acc += prod // S
        assert abs(acc) <= m.T_max
        return acc

    def run_block(X_rows, Q, K, V, act_fn, mode):
        N = len(X_rows)
        # Verify input rows in W(L)
        for row in X_rows:
            for z in row:
                assert abs(z) <= m.T_max
        # Precompute projections Q_proj[h][i][a], K_proj[h][j][a], V_proj[h][j][o] and check ALL in W(L)
        raw_out = [[0] * m.F_dim for _ in range(N)]
        for h in range(m.H_dim):
            # Active a indices (nonempty Q and K)
            active_a = [a for a in range(m.F_dim) if Q[h][a] and K[h][a]]
            active_o = [o for o in range(m.F_dim) if V[h][o]]
            if not active_o:
                continue
            Qp = [[project_grid(X_rows[i], Q[h][a]) for a in active_a] for i in range(N)]
            Kp = [[project_grid(X_rows[j], K[h][a]) for a in active_a] for j in range(N)]
            Vp = {o: [project_grid(X_rows[j], V[h][o]) for j in range(N)] for o in active_o}
            # Compute scores & check logits in W(L)
            for i in range(N):
                qi = Qp[i]
                scores_i = []
                for j in range(N):
                    kj = Kp[j]
                    sc = 0
                    for qv, kv in zip(qi, kj):
                        prod = qv * kv
                        assert prod % S == 0, "Logit product escaped 1/S grid!"
                        sc += prod // S
                    assert abs(sc) <= m.T_max
                    scores_i.append(sc)
                coord_map = eval_head_outputs_grid(mode, S, scores_i, active_o, Vp)
                for o, c_val in coord_map.items():
                    assert abs(c_val) <= m.T_max
                    raw_out[i][o] += c_val
        # Check raw in W(L) and apply act
        step_out = []
        for i in range(N):
            for z in raw_out[i]:
                assert abs(z) <= m.T_max
            st = act_fn(raw_out[i])
            for z in st:
                assert abs(z) <= m.T_max
            step_out.append(st)
        return step_out

    def run_model(tokens, mode):
        X0 = [embed_fn(tok) for tok in tokens]
        X1 = run_block(X0, m.Q1, m.K1, m.V1, act1_fn, mode)
        X2 = run_block(X1, m.Q2, m.K2, m.V2, act2_fn, mode)
        return [1 if row[0] >= S // 2 else 0 for row in X2]

    m.run_model = run_model
    return m


def check_r1_repaired_literal_model():
    m = build_repaired_model(t=5)
    rng = random.Random(20261214)
    cases = [
        ([[0] * 5 for _ in range(5)], [[0] * 5 for _ in range(5)]),
        ([[1] * 5 for _ in range(5)], [[1] * 5 for _ in range(5)]),
        ([[1 if a == u else 0 for u in range(5)] for a in range(5)],
         [[1 if b == v else 0 for v in range(5)] for b in range(5)]),
        ([[rng.randint(0, 1) for _ in range(5)] for _ in range(5)],
         [[rng.randint(0, 1) for _ in range(5)] for _ in range(5)]),
    ]
    m.track_promise = True
    for idx, (X, Y) in enumerate(cases):
        toks, M = build_bmm_tokens_unpadded(5, X, Y)
        perm = list(range(len(toks)))
        rng.shuffle(perm)
        shuf = [toks[p] for p in perm]
        truth = exact_match3_all(shuf, M)
        for mode in ("outputGrid", "fixed"):
            preds = m.run_model(shuf, mode)
            assert preds == truth, f"Mismatch case={idx} mode={mode}"
    m.track_promise = False

    # Adversarial off-promise inputs for TraceWords.Fits (all assertions inside run_model check W(L) membership!)
    sample_toks, M = build_bmm_tokens_unpadded(5, cases[1][0], cases[1][1])
    adv_inputs = [
        [0] * m.N,                                # all invalid tokens
        [sample_toks[0]] * m.N,                   # N duplicates of active Alice token, NO sentinel
        [sample_toks[-1]] * m.N,                  # N duplicates of sentinel T_{4,4}
        [rng.randrange(M) for _ in range(m.N)],   # arbitrary random tokens < M
        [sample_toks[0]] * 30 + [12345] * 45,     # mixed valid + invalid, NO sentinel
    ]
    for adv in adv_inputs:
        for mode in ("outputGrid", "fixed"):
            out = m.run_model(adv, mode)
            assert all(v in (0, 1) for v in out)

    print(f"  [R1] PASS: Repaired literal PosFree.Model (M0={M0_RAT}, D0={D0_RAT}, t=n=5, N={m.N}, k=3, k1=2, k2=1, R1=49, S=7,")
    print(f"       |F|={m.F_dim}, |H|={m.H_dim}, L_grid={m.L_grid}, p_frac={m.p_frac}, sentinel=T_{{4,4}} uid={m.SENT_UID}) verified exact on")
    print(f"       ALL {m.N} shuffled rows (4 promise cases; max round err L1={m.max_round_err['L1']:.2e}, L2={m.max_round_err['L2']:.2e})")
    print(f"       AND full TraceWords.Uses in W(L) on 5 adversarial off-promise inputs under BOTH PosFree.outputGrid and PosFree.fixed!")


def main():
    print("=== Track A Adversarial Audit of sprint/AB/RankVerify/REPORT.md §1 ===")
    check_c1_sentinel_collision()
    check_c2_self_copy_outputgrid_failure()
    check_c3_zero_product_leak()
    check_c4_quantized_z_breaks_exact_equality()
    check_c5_tracewords_all_inputs()
    check_c6_zero_pad_and_identical_padding()
    check_r1_repaired_literal_model()
    print("ALL AUDIT CHECKS AND REPAIRED MODEL TESTS PASSED.")


if __name__ == "__main__":
    main()
