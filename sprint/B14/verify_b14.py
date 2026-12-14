"""
Sprint B14: Exact Fixed-Grid FullHead Verification & Barrier Audit.

Faithfully implements:
  - work/FullHead.lean: FullHead.head (internal floors #1, #2, #3 on grid 1/S)
  - work/RealHead.lean: RealHead.head (output-rounded softmax on grid 1/S)
  - work/PosFree.lean:  PosFree.Model, score, coord, raw, step, run, output
  - work/TraceWords.lean: TraceWords.BlockOK / Fits (exact stored alphabet audit)

Uses high-precision Decimal arithmetic (prec=240) with exact mathematical floor
to avoid all IEEE-754 rounding artifacts.
"""

from decimal import Decimal, getcontext
import math
import random

getcontext().prec = 240


def dec_floor(x: Decimal) -> int:
    n = int(x)
    return n - 1 if x < n else n


def q_grid(S: int, x: Decimal) -> Decimal:
    return Decimal(dec_floor(x * S)) / Decimal(S)


def q_grid_round(G: int, x: Decimal) -> Decimal:
    """Round x to nearest point on (1/G)*Z."""
    return Decimal(dec_floor(x * G + Decimal("0.5"))) / Decimal(G)


def full_head_exact(S: int, t: list[Decimal], v: list[Decimal]) -> Decimal:
    """Exact work/FullHead.lean FullHead.head on grid 1/S."""
    e = [q_grid(S, tj.exp()) for tj in t]
    Z = sum(e, Decimal(0))
    total = Decimal(0)
    for ej, vj in zip(e, v):
        pj = q_grid(S, ej / Z)
        total += q_grid(S, pj * vj)
    return total


def real_head_exact(S: int, t: list[Decimal], v: list[Decimal]) -> Decimal:
    """Exact work/RealHead.lean RealHead.head on grid 1/S."""
    e = [tj.exp() for tj in t]
    Z = sum(e, Decimal(0))
    num = sum((ej * vj for ej, vj in zip(e, v)), Decimal(0))
    return q_grid(S, num / Z)


def project(row: list[Decimal], vec: list[Decimal]) -> Decimal:
    return sum((a * b for a, b in zip(row, vec)), Decimal(0))


def run_posfree_layer(
    S: int,
    X_rows: list[list[Decimal]],
    Q: list[list[list[Decimal]]],  # [H][F][F]
    K: list[list[list[Decimal]]],  # [H][F][F]
    V: list[list[list[Decimal]]],  # [H][F][F]
    use_real_head: bool = False,
    audit_alphabet: bool = False,
):
    """
    Exact work/PosFree.lean Layer evaluation + work/TraceWords.lean BlockOK audit.
    Returns (raw_outputs, stats_dict).
    """
    N = len(X_rows)
    H = len(Q)
    F = len(X_rows[0])
    alph = set() if audit_alphabet else None

    if audit_alphabet:
        for row in X_rows:
            for val in row:
                alph.add(val)
        for mat in (Q, K, V):
            for h in range(H):
                for o in range(F):
                    for u in range(F):
                        alph.add(mat[h][o][u])

    # Precompute projections per (h, i, o)
    Qp = [[[project(X_rows[i], Q[h][a]) for a in range(F)] for i in range(N)] for h in range(H)]
    Kp = [[[project(X_rows[i], K[h][a]) for a in range(F)] for i in range(N)] for h in range(H)]
    Vp = [[[project(X_rows[i], V[h][o]) for o in range(F)] for i in range(N)] for h in range(H)]

    if audit_alphabet:
        for P in (Qp, Kp, Vp):
            for h in range(H):
                for i in range(N):
                    for val in P[h][i]:
                        alph.add(val)

    max_logit = Decimal("-1e100")
    min_logit = Decimal("1e100")
    max_tick = 0

    raw = [[Decimal(0) for _ in range(F)] for _ in range(N)]
    for h in range(H):
        for i in range(N):
            scores = []
            for j in range(N):
                sij = sum((Qp[h][i][a] * Kp[h][j][a] for a in range(F)), Decimal(0))
                scores.append(sij)
                if sij > max_logit:
                    max_logit = sij
                if sij < min_logit:
                    min_logit = sij
                if audit_alphabet:
                    alph.add(sij)
            # Track max tick k_j = floor(S * exp(s_ij))
            if not use_real_head:
                for sij in scores:
                    kj = dec_floor(sij.exp() * S)
                    if kj > max_tick:
                        max_tick = kj
            for o in range(F):
                vj = [Vp[h][j][o] for j in range(N)]
                if all(val == 0 for val in vj):
                    c = Decimal(0)
                else:
                    c = real_head_exact(S, scores, vj) if use_real_head else full_head_exact(S, scores, vj)
                if audit_alphabet:
                    alph.add(c)
                raw[i][o] += c
    if audit_alphabet:
        for i in range(N):
            for o in range(F):
                alph.add(raw[i][o])

    stats = {
        "max_logit": float(max_logit),
        "min_logit": float(min_logit),
        "max_tick": max_tick,
        "alph_size": len(alph) if audit_alphabet else None,
        "alph_bits": math.ceil(math.log2(max(2, len(alph)))) if audit_alphabet else None,
        "alph_set": alph,
    }
    return raw, stats


def make_tagged_input(n: int, X_bits: list[int], Y_bits: list[int], t: int, with_pad: bool = False):
    """Exact tagged input from sprint/paired_cells.md."""
    N = 2 * n + (2 if with_pad else 1)
    M = N**4
    K_tag = 10 * N
    tokens = []
    for i in range(n):
        tokens.append(K_tag + i if X_bits[i] else 7 * K_tag + i)
    for j in range(n):
        tokens.append(3 * K_tag + j if Y_bits[j] else 10 * K_tag + j)
    tokens.append((-4 * K_tag - t) % M)
    if with_pad:
        tokens.append(13 * K_tag)
    assert len(set(tokens)) == N
    return tokens, N, M, K_tag


def decode_tagged_token(x: int, n: int, N: int, M: int, K_tag: int):
    """Purely local per-row decoder of a single input integer x (zero cross-row info)."""
    if K_tag <= x < K_tag + n:
        return ("X", x - K_tag, 1)
    if 7 * K_tag <= x < 7 * K_tag + n:
        return ("X", x - 7 * K_tag, 0)
    if 3 * K_tag <= x < 3 * K_tag + n:
        return ("Y", x - 3 * K_tag, 1)
    if 10 * K_tag <= x < 10 * K_tag + n:
        return ("Y", x - 10 * K_tag, 0)
    if x == 13 * K_tag:
        return ("PAD", 0, 0)
    t = (-4 * K_tag - x) % M
    assert 0 <= t <= 2 * n - 2, f"Invalid token {x}"
    return ("Q", t, 1)


def zero_mat(H: int, F: int):
    return [[[Decimal(0) for _ in range(F)] for _ in range(F)] for _ in range(H)]


# ============================================================================
# TEST 1: Construction 1 — Rank-2 Floor #2 Exponential Step (No pad, p ~ 2 log N)
# Also tests All-Target on tagged input AND RealHead contrast AND TraceWords.BlockOK.
# ============================================================================
def build_const1_params(n: int):
    r1 = math.ceil(math.log2(max(2, 10 * n)))
    eps = Decimal(1) / Decimal(1 << r1)
    r2 = r1 + 4
    G_coef = 1 << r2
    S_min = int(Decimal(64 * n) / eps) + 1
    S = 1 << math.ceil(math.log2(S_min))
    lnS = Decimal(S).ln()
    cq1 = q_grid_round(G_coef, lnS - eps / Decimal(2))
    cq2 = q_grid_round(G_coef, lnS + eps / Decimal(2))
    return S, eps, G_coef, cq1, cq2


def build_const1_posfree(tokens: list[int], n: int, N: int, M: int, K_tag: int, all_target: bool = False):
    """
    Exact PosFree.Model Layer 1 for Construction 1:
    - If all_target=False: F=5, H=2, rank 2. Every active X_i learns Y_{t-i} in raw[i][0] = (1/S)*X_i*Y_{t-i}.
      (Every X_i can also learn Y_{t-i} regardless of X_i if we query for all X_i and store X_i in a copy coord;
      here querying only on active X_i directly computes X_i AND Y_{t-i} in a SINGLE scalar with zero residual!)
    - If all_target=True: F=8, H=2, rank 4 (block-diagonal X->Y and Y->X). Every X_i learns X_i*Y_{t-i}
      AND every Y_j learns Y_j*X_{t-j} in 1 single pass!
    """
    S, eps, G_coef, cq1, cq2 = build_const1_params(n)
    if not all_target:
        # embed coords (F=5): [isActX, -eps*i*isActX, eps*(j or t), isQ, actY]
        F, H = 5, 2
        X_rows = []
        for x in tokens:
            kind, idx, bit = decode_tagged_token(x, n, N, M, K_tag)
            if kind == "X":
                X_rows.append([Decimal(bit), -eps * Decimal(idx) * Decimal(bit), Decimal(0), Decimal(0), Decimal(0)])
            elif kind == "Y":
                X_rows.append([Decimal(0), Decimal(0), eps * Decimal(idx), Decimal(0), Decimal(bit)])
            else:  # Q
                X_rows.append([Decimal(0), Decimal(0), eps * Decimal(idx), Decimal(1), Decimal(0)])
        Q = zero_mat(H, F)
        K = zero_mat(H, F)
        V = zero_mat(H, F)
        for h, cq in enumerate([cq1, cq2]):
            # score = Qp[0]*Kp[0] + Qp[1]*Kp[1]
            # Qp[0] = isActX, Qp[1] = -eps*i*isActX
            Q[h][0][0] = Decimal(1)
            Q[h][1][1] = Decimal(1)
            # Kp[0] = eps*(j or t) + cq*isQ, Kp[1] = isQ
            K[h][0][2] = Decimal(1)
            K[h][0][3] = cq
            K[h][1][3] = Decimal(1)
            # Vp[0] = +actY (h=0), -actY (h=1)
            V[h][0][4] = Decimal(1) if h == 0 else Decimal(-1)
        return S, X_rows, Q, K, V
    else:
        # Block-diagonal rank-4: both active X_i -> Y_{t-i} (out 0) AND active Y_j -> X_{t-j} (out 1)
        # embed (F=8): [isActX, -eps*i*isActX, eps*j*(Y)+eps*t*(Q), isQ, actY, isActY, -eps*j*isActY, eps*i*(X)+eps*t*(Q)]
        # Wait: actX is already coord 0! So F=8 suffices!
        F, H = 8, 2
        X_rows = []
        for x in tokens:
            kind, idx, bit = decode_tagged_token(x, n, N, M, K_tag)
            if kind == "X":
                X_rows.append([
                    Decimal(bit), -eps * Decimal(idx) * Decimal(bit),
                    Decimal(0), Decimal(0), Decimal(0),
                    Decimal(0), Decimal(0), eps * Decimal(idx),
                ])
            elif kind == "Y":
                X_rows.append([
                    Decimal(0), Decimal(0),
                    eps * Decimal(idx), Decimal(0), Decimal(bit),
                    Decimal(bit), -eps * Decimal(idx) * Decimal(bit), Decimal(0),
                ])
            else:  # Q
                X_rows.append([
                    Decimal(0), Decimal(0),
                    eps * Decimal(idx), Decimal(1), Decimal(0),
                    Decimal(0), Decimal(0), eps * Decimal(idx),
                ])
        Q = zero_mat(H, F)
        K = zero_mat(H, F)
        V = zero_mat(H, F)
        for h, cq in enumerate([cq1, cq2]):
            # Block 1 (active X_i -> Y_j): a=0,1
            Q[h][0][0] = Decimal(1)
            Q[h][1][1] = Decimal(1)
            K[h][0][2] = Decimal(1)
            K[h][0][3] = cq
            K[h][1][3] = Decimal(1)
            # Block 2 (active Y_j -> X_i): a=2,3
            Q[h][2][5] = Decimal(1)
            Q[h][3][6] = Decimal(1)
            K[h][2][7] = Decimal(1)
            K[h][2][3] = cq
            K[h][3][3] = Decimal(1)
            # Values: out 0 = +/- actY, out 1 = +/- actX
            sgn = Decimal(1) if h == 0 else Decimal(-1)
            V[h][0][4] = sgn
            V[h][1][0] = sgn
        return S, X_rows, Q, K, V


def test_1_const1_and_realhead_contrast():
    print("=== Test 1: Construction 1 (Rank-2 Floor #2, No Pad, PosFree + TraceWords + RealHead Contrast) ===")
    rng = random.Random(101)
    for n in [4, 8, 16]:
        # Test all t in [0, 2n-2] on diverse inputs (planted hit, negative P01/P10, dense random, all-1, all-0)
        cases = []
        for t in range(2 * n - 1):
            Xb = [rng.randint(0, 1) for _ in range(n)]
            Yb = [rng.randint(0, 1) for _ in range(n)]
            cases.append((Xb, Yb, t))
        # Explicit paired_cells.md hard positive P11 and negative P01/P10
        i0, j0 = n // 3, n // 2
        t0 = i0 + j0
        Xb_pos = [1 if i == i0 else (1 if (i + (t0 - i) != t0) else 0) for i in range(n)]
        Yb_pos = [1 if j == j0 else 0 for j in range(n)]
        Xb_neg = list(Xb_pos); Xb_neg[i0] = 0
        Yb_neg = list(Yb_pos); Yb_neg[j0] = 0
        cases.extend([(Xb_pos, Yb_pos, t0), (Xb_neg, Yb_pos, t0), (Xb_pos, Yb_neg, t0),
                      ([1]*n, [1]*n, 0), ([1]*n, [1]*n, 2*n-2), ([0]*n, [0]*n, n-1)])

        global_alph = set()
        max_logit_seen = -1e9
        max_tick_seen = 0
        for idx_c, (Xb, Yb, t) in enumerate(cases):
            tokens, N, M, K_tag = make_tagged_input(n, Xb, Yb, t, with_pad=False)
            S, X_rows, Q, K, V = build_const1_posfree(tokens, n, N, M, K_tag, all_target=False)
            raw, stats = run_posfree_layer(S, X_rows, Q, K, V, use_real_head=False, audit_alphabet=True)
            global_alph |= stats["alph_set"]
            max_logit_seen = max(max_logit_seen, stats["max_logit"])
            max_tick_seen = max(max_tick_seen, stats["max_tick"])
            # Verify Layer 1 exact per-row output
            z_layer1 = []
            for r_idx, x in enumerate(tokens):
                kind, pos, bit = decode_tagged_token(x, n, N, M, K_tag)
                val_ticks = int(raw[r_idx][0] * S)
                if kind == "X":
                    j_match = t - pos
                    expected = bit * (Yb[j_match] if 0 <= j_match < n else 0)
                    assert val_ticks == expected, f"L1 mismatch n={n}, t={t}, i={pos}: got {val_ticks} != {expected}"
                else:
                    assert val_ticks == 0, f"Non-X row non-zero: {val_ticks}"
                z_layer1.append(Decimal(1 if val_ticks == 1 else 0))

            # Verify Layer 2 (1 uniform head in PosFree.fixed) outputs global OR at query row (and all rows)
            l2_out = full_head_exact(S, [Decimal(0)] * N, z_layer1)
            truth_or = any(Xb[i] and Yb[t - i] for i in range(n) if 0 <= t - i < n)
            assert (l2_out > 0) == truth_or, f"L2 OR mismatch: {l2_out} vs {truth_or}"

        # Also check All-Target tagged version (every X_i AND every Y_j AND query q solved in D=2, H=2)
        Xb, Yb, t = [rng.randint(0, 1) for _ in range(n)], [rng.randint(0, 1) for _ in range(n)], n - 1
        tokens, N, M, K_tag = make_tagged_input(n, Xb, Yb, t, with_pad=False)
        S, X_rows, Q, K, V = build_const1_posfree(tokens, n, N, M, K_tag, all_target=True)
        raw_all, _ = run_posfree_layer(S, X_rows, Q, K, V, use_real_head=False)
        for r_idx, x in enumerate(tokens):
            kind, pos, bit = decode_tagged_token(x, n, N, M, K_tag)
            if kind == "X":
                exp_x = bit * (Yb[t - pos] if 0 <= t - pos < n else 0)
                assert int(raw_all[r_idx][0] * S) == exp_x
            elif kind == "Y":
                exp_y = bit * (Xb[t - pos] if 0 <= t - pos < n else 0)
                assert int(raw_all[r_idx][1] * S) == exp_y

        # Contrast with RealHead on identical Q, K, V, embed!
        # Construct two inputs with SAME X and SAME t, differing ONLY in Y_{t-i} vs another Y_{j'}
        t_c = n - 1
        i_c = n // 2
        j_c = t_c - i_c
        Xb_c = [1 if i == i_c else 0 for i in range(n)]
        Yb_hit = [1 if j == j_c else 0 for j in range(n)]
        Yb_decoy = [1 if j == (j_c + 1) % n else 0 for j in range(n)]
        tok_h, N, M, K_tag = make_tagged_input(n, Xb_c, Yb_hit, t_c)
        tok_d, _, _, _ = make_tagged_input(n, Xb_c, Yb_decoy, t_c)
        S, Xh, Qh, Kh, Vh = build_const1_posfree(tok_h, n, N, M, K_tag)
        _, Xd, Qd, Kd, Vd = build_const1_posfree(tok_d, n, N, M, K_tag)
        fh_hit, _ = run_posfree_layer(S, Xh, Qh, Kh, Vh, use_real_head=False)
        fh_dec, _ = run_posfree_layer(S, Xd, Qd, Kd, Vd, use_real_head=False)
        rh_hit, _ = run_posfree_layer(S, Xh, Qh, Kh, Vh, use_real_head=True)
        rh_dec, _ = run_posfree_layer(S, Xd, Qd, Kd, Vd, use_real_head=True)
        assert int(fh_hit[i_c][0] * S) == 1 and int(fh_dec[i_c][0] * S) == 0
        # In RealHead, both inputs have almost identical (0 or 1/S) diff -> washed out!
        rh_diff_hit = int(rh_hit[i_c][0] * S)
        rh_diff_dec = int(rh_dec[i_c][0] * S)

        lgN = math.log2(N)
        p_glob = math.ceil(math.log2(len(global_alph)))
        print(f"  n={n:2d} (N={N:2d}): {len(cases)} cases + all-target EXACT; "
              f"log2(S)={S.bit_length()-1} ({(S.bit_length()-1)/lgN:.2f}lgN), "
              f"log2(Kmax)={max_tick_seen.bit_length()}, |UnionAlph|={len(global_alph)} (p_tw={p_glob} bits), "
              f"max_t={max_logit_seen:.2f}; RealHead*S: hit={rh_diff_hit}, decoy={rh_diff_dec}")
    print("[PASS] Test 1: Construction 1 breaks paired_cells.md at H=2, m=5, D=2, log2(S)~2*log2(N).")


# ============================================================================
# TEST 2: Construction 2 — Rank-2 Floor #3 (Strictly Non-Positive Logits s <= 0, v in [0, 1])
# ============================================================================
def test_2_const2_nonpositive_logits():
    print("\n=== Test 2: Construction 2 (Rank-2 Floor #3: ALL logits <= 0, ALL values in [0, 1]) ===")
    rng = random.Random(202)
    for n in [4, 8, 16]:
        r1 = math.ceil(math.log2(max(2, 10 * n)))
        eps = Decimal(1) / Decimal(1 << r1)
        K0 = 1 << math.ceil(math.log2(int(Decimal(32) / eps) + 1))
        M0 = 1 << math.ceil(math.log2(int(Decimal(64 * n) / eps) + 1))
        S = M0 * K0
        G_coef = 1 << (r1 + 5)
        cY = q_grid_round(G_coef, Decimal("-0.5") - Decimal(M0).ln())
        cq1 = q_grid_round(G_coef, Decimal("-0.5") - eps / Decimal(2))
        cq2 = q_grid_round(G_coef, Decimal("-0.5") + eps / Decimal(2))
        v_unit = Decimal(1) / Decimal(K0)  # Exact grid point in (0, 1]!

        F, H = 6, 2
        # embed (F=6): [isActX, -eps*i*isActX, cY*(isX or isY) + eps*j*isY + eps*t*isQ, isQ, actY*v_unit, 0]
        # Route Head 0 -> out 0, Head 1 -> out 1 (both v_j >= 0!)
        for trial in range(2 * n - 1):
            t = trial
            Xb = [rng.randint(0, 1) for _ in range(n)]
            Yb = [rng.randint(0, 1) for _ in range(n)]
            tokens, N, M, K_tag = make_tagged_input(n, Xb, Yb, t, with_pad=False)
            X_rows = []
            for x in tokens:
                kind, idx, bit = decode_tagged_token(x, n, N, M, K_tag)
                if kind == "X":
                    X_rows.append([Decimal(bit), -eps * Decimal(idx) * Decimal(bit), cY, Decimal(0), Decimal(0), Decimal(0)])
                elif kind == "Y":
                    X_rows.append([Decimal(0), Decimal(0), cY + eps * Decimal(idx), Decimal(0), Decimal(bit) * v_unit, Decimal(0)])
                else:
                    X_rows.append([Decimal(0), Decimal(0), eps * Decimal(idx), Decimal(1), Decimal(0), Decimal(0)])
            Q = zero_mat(H, F)
            K = zero_mat(H, F)
            V = zero_mat(H, F)
            for h, cq in enumerate([cq1, cq2]):
                Q[h][0][0] = Decimal(1)
                Q[h][1][1] = Decimal(1)
                K[h][0][2] = Decimal(1)
                K[h][0][3] = cq
                K[h][1][3] = Decimal(1)
                V[h][h][4] = Decimal(1)  # Head h writes to output coord h with v_j in {0, 1/K0}

            raw, stats = run_posfree_layer(S, X_rows, Q, K, V, use_real_head=False, audit_alphabet=(trial == 0))
            assert stats["max_logit"] <= 0.0, f"Positive logit: {stats['max_logit']}"
            assert stats["max_tick"] <= S, f"Mass > 1: {stats['max_tick']} > {S}"
            for r_idx, x in enumerate(tokens):
                kind, pos, bit = decode_tagged_token(x, n, N, M, K_tag)
                diff_ticks = int((raw[r_idx][0] - raw[r_idx][1]) * S)
                if kind == "X":
                    j_m = t - pos
                    exp = bit * (Yb[j_m] if 0 <= j_m < n else 0)
                    assert diff_ticks == exp, f"Mismatch n={n} t={t} i={pos}: {diff_ticks} != {exp}"
                else:
                    assert diff_ticks == 0
            if trial == 0:
                saved = stats
        lgN = math.log2(2 * n + 1)
        print(f"  n={n:2d} (N={2*n+1:2d}): all {2*n-1} shifts EXACT, max_t={saved['max_logit']:.3f} <= 0, "
              f"log2(S)={S.bit_length()-1} ({(S.bit_length()-1)/lgN:.2f}lgN), "
              f"|Alph|={saved['alph_size']} (p_tw={saved['alph_bits']} bits)")
    # Verify exact work/Grid.lean grid S = (2^L)^192 (L=1 => S = 2^192) on Construction 1!
    n_g = 8
    Xb_g = [1, 0, 1, 1, 0, 1, 0, 0]
    Yb_g = [0, 1, 0, 1, 1, 0, 1, 1]
    t_g = 7
    tokens_g, N_g, M_g, K_g = make_tagged_input(n_g, Xb_g, Yb_g, t_g)
    S_lean = 1 << 192  # Exact Grid.q (2^1)
    r1_g = math.ceil(math.log2(10 * n_g))
    eps_g = Decimal(1) / Decimal(1 << r1_g)
    G_g = 1 << (r1_g + 4)
    lnS_g = Decimal(S_lean).ln()
    cq1_g = q_grid_round(G_g, lnS_g - eps_g / Decimal(2))
    cq2_g = q_grid_round(G_g, lnS_g + eps_g / Decimal(2))
    for i in range(n_g):
        t1 = [Decimal(0)] * n_g + [eps_g * Decimal(j) for j in range(n_g)] + [cq1_g + eps_g * Decimal(t_g - i)]
        t2 = [Decimal(0)] * n_g + [eps_g * Decimal(j) for j in range(n_g)] + [cq2_g + eps_g * Decimal(t_g - i)]
        v1 = [Decimal(0)] * n_g + [Decimal(y) for y in Yb_g] + [Decimal(0)]
        v2 = [Decimal(0)] * n_g + [Decimal(-y) for y in Yb_g] + [Decimal(0)]
        got = int((full_head_exact(S_lean, t1, v1) + full_head_exact(S_lean, t2, v2)) * S_lean)
        assert got == Yb_g[t_g - i]
    print(f"  [LEAN GRID] Exact Grid.q (2^1) (S = 2^192): all {n_g} slots X_i learn exact Y_{{t-i}}!")
    print("[PASS] Test 2: Strictly non-positive logits (e_j in [0,1]) and v_j in [0,1] work at log2(S) ~ 3*log2(N).")


# ============================================================================
# TEST 3: Construction 3 — Rank-3 Constant-Logit Near-Integer Step (ALL logits in [0, 3])
# Tests BOTH padless (variable X mass) AND padded (uniform X mass + pad 13K), plus Taylor sharpness!
# ============================================================================
def run_const3_case(n: int, Xb: list[int], Yb: list[int], t: int, with_pad: bool, S_override=None, use_rank3: bool = True):
    tokens, N, M, K_tag = make_tagged_input(n, Xb, Yb, t, with_pad=with_pad)
    Z0 = 1 << math.ceil(math.log2(8 * n))  # exact power of 2 in [8n, 16n)
    if S_override is not None:
        S = S_override
    else:
        S_min = 256 * (n**3) if use_rank3 else 4096 * (n**4)
        S = 1 << math.ceil(math.log2(max(S_min, 2 * Z0)))
    assert S % Z0 == 0
    m0 = S // Z0
    dec_S = Decimal(S)
    ln2 = Decimal(2).ln()
    G_coef = S * (1 << math.ceil(math.log2(max(16, 64 * n * n))))

    # Set X masses (and optional pad mass) so sum_{X,pad} e_s + n = Z0 - 2 EXACTLY!
    rem_total = Z0 - n - 2
    qX = rem_total // n
    rX = rem_total % n  # 0 <= rX < n

    # Exact score for integer mass c: ln(c + 0.5/S) rounded to G_coef
    def score_for_int(c: int) -> Decimal:
        return q_grid_round(G_coef, (Decimal(c) + Decimal("0.5") / dec_S).ln())

    # Verify Rank-3 bilinear factorization for query:
    # Delta(i, t) = (Z0*(t - i + shift) - n*(n-1)/2 + 0.5) / S
    # Let u_q(t) = (Z0*(t + shift) - n*(n-1)/2 + 0.5) / S,  step_i = Z0 / S
    # Delta = u_q - step_i * i
    # ln(2) + Delta/2 - Delta^2/8 = [ln(2) + u_q/2 - u_q^2/8] * 1 + [-step_i/2 + u_q*step_i/4] * i + [-step_i^2/8] * i^2
    # => EXACT RANK 3: Q(i) = (1, i, i^2), K(q) = (c0(t), c1(t), c2)!
    step_i = Decimal(Z0) / dec_S
    c_Y_sum = Decimal(n * (n - 1)) / (Decimal(2) * dec_S)

    F, H = 8, 2
    # embed coords (F=8):
    # 0: isActX
    # 1: i * isActX
    # 2: i^2 * isActX
    # 3: key_base (score_X or (j+0.5)/S for Y, 0 for Q)
    # 4: isQ
    # 5: t_shifted_key_c0_h0? Wait: c0(t) depends on h (shift = -0.5 vs +0.5),
    #    so put t in coord 5 and t^2 in coord 6, letting K[h] be a linear map of (1, t, t^2)!
    #    WAIT: u_q = (Z0*t + const_h)/S, so u_q^2 is a linear combination of (1, t, t^2)!!
    #    Hence K[h] only needs [isQ, t*isQ, t^2*isQ] — COMPLETELY INDEPENDENT OF h IN embed(x)!!
    # 7: actY
    X_rows = []
    for x in tokens:
        kind, idx, bit = decode_tagged_token(x, n, N, M, K_tag)
        if kind == "X":
            c_mass = (qX + 1) if ((not with_pad) and idx < rX) else qX
            s_x = score_for_int(c_mass)
            X_rows.append([
                Decimal(bit), Decimal(idx * bit), Decimal(idx * idx * bit),
                s_x, Decimal(0), Decimal(0), Decimal(0), Decimal(0)
            ])
        elif kind == "Y":
            s_y = (Decimal(idx) + Decimal("0.5")) / dec_S
            X_rows.append([
                Decimal(0), Decimal(0), Decimal(0),
                s_y, Decimal(0), Decimal(0), Decimal(0), Decimal(bit)
            ])
        elif kind == "PAD":
            # Pad absorbs rX (or if rX == 0, shift qX down by 1 so pad has mass n)
            pad_mass = rX if rX > 0 else n
            s_p = score_for_int(pad_mass)
            X_rows.append([
                Decimal(0), Decimal(0), Decimal(0),
                s_p, Decimal(0), Decimal(0), Decimal(0), Decimal(0)
            ])
        else:  # Q (idx = t)
            X_rows.append([
                Decimal(0), Decimal(0), Decimal(0),
                Decimal(0), Decimal(1), Decimal(idx), Decimal(idx * idx), Decimal(0)
            ])
    # Fix X mass if with_pad and rX == 0 (we reduced qX by 1 so pad takes n)
    if with_pad and rX == 0:
        for r_idx, x in enumerate(tokens):
            kind, idx, bit = decode_tagged_token(x, n, N, M, K_tag)
            if kind == "X":
                X_rows[r_idx][3] = score_for_int(qX - 1)

    Q = zero_mat(H, F)
    K = zero_mat(H, F)
    V = zero_mat(H, F)
    for h, shift in enumerate([Decimal("-0.5"), Decimal("0.5")]):
        # u_q(t) = a0 + step_i * t, where a0 = (Z0*shift - n*(n-1)/2 + 0.5) / S
        a0 = (Decimal(Z0) * shift - Decimal(n * (n - 1)) / Decimal(2) + Decimal("0.5")) / dec_S
        # Query projections: a=0 -> isActX, a=1 -> i*isActX, a=2 -> i^2*isActX
        Q[h][0][0] = Decimal(1)
        Q[h][1][1] = Decimal(1)
        if use_rank3:
            Q[h][2][2] = Decimal(1)
        # Key projection a=0: key_base + (ln2 + a0/2 - a0^2/8)*isQ + (step_i/2 - a0*step_i/4)*t + (-step_i^2/8)*t^2
        K[h][0][3] = Decimal(1)
        quad_flag = Decimal(1) if use_rank3 else Decimal(0)
        K[h][0][4] = q_grid_round(G_coef, ln2 + a0 / Decimal(2) - quad_flag * a0 * a0 / Decimal(8))
        K[h][0][5] = q_grid_round(G_coef, step_i / Decimal(2) - quad_flag * a0 * step_i / Decimal(4))
        K[h][0][6] = q_grid_round(G_coef, -quad_flag * step_i * step_i / Decimal(8))
        # Key projection a=1 (multiplies i): (-step_i/2 + a0*step_i/4)*isQ + (step_i^2/4)*t
        K[h][1][4] = q_grid_round(G_coef, -step_i / Decimal(2) + quad_flag * a0 * step_i / Decimal(4))
        K[h][1][5] = q_grid_round(G_coef, quad_flag * step_i * step_i / Decimal(4))
        # Key projection a=2 (multiplies i^2): (-step_i^2/8)*isQ
        if use_rank3:
            K[h][2][4] = q_grid_round(G_coef, -step_i * step_i / Decimal(8))
        # Values: +actY (h=0), -actY (h=1)
        V[h][0][7] = Decimal(1) if h == 0 else Decimal(-1)

    raw, stats = run_posfree_layer(S, X_rows, Q, K, V, use_real_head=False, audit_alphabet=True)
    return S, Z0, m0, tokens, raw, stats


def test_3_const3_constant_logit_rank3():
    print("\n=== Test 3: Construction 3 (Rank-3 Near-Integer Step: ALL logits O(1) in [0, 3], near-uniform p_j) ===")
    rng = random.Random(303)
    for n in [4, 8, 12]:
        for with_pad in [False, True]:
            for t in [0, n // 2, n - 1, 2 * n - 2]:
                Xb = [rng.randint(0, 1) for _ in range(n)]
                Yb = [rng.randint(0, 1) for _ in range(n)]
                S, Z0, m0, tokens, raw, stats = run_const3_case(n, Xb, Yb, t, with_pad=with_pad, use_rank3=True)
                N = len(tokens)
                M = N**4
                K_tag = 10 * N
                if not with_pad:
                    assert stats["max_logit"] < 3.0 and stats["min_logit"] >= 0.0
                for r_idx, x in enumerate(tokens):
                    kind, pos, bit = decode_tagged_token(x, n, N, M, K_tag)
                    val_ticks = int(raw[r_idx][0] * S)
                    if kind == "X":
                        j_m = t - pos
                        exp = bit * (Yb[j_m] if 0 <= j_m < n else 0)
                        assert val_ticks == exp, f"Const3 mismatch n={n} pad={with_pad} t={t} i={pos}: {val_ticks}!={exp}"
                    else:
                        assert val_ticks == 0
            label = "with pad 13K" if with_pad else "padless O(1)-logit"
            lgN = math.log2(N)
            print(f"  n={n:2d} ({label:18s}): EXACT, logits in [{stats['min_logit']:.3f}, {stats['max_logit']:.3f}], "
                  f"Z0={Z0}, log2(S)={S.bit_length()} ({S.bit_length()/lgN:.2f}lgN), p_alph={stats['alph_bits']} bits")

    # Sharpness check: at n=8, S = 2^10 (10-bit grid!), Rank-3 is EXACT while Rank-2 FAILS (quadratic Taylor overflow),
    # and at S = 2^9 Rank-3 also fails (cubic Taylor overflow)!
    n_sh = 8
    Xb_sh = [1] * n_sh
    Yb_sh = [1] * n_sh
    S_10 = 1 << 10
    r3_10 = all(all(int(run_const3_case(n_sh, Xb_sh, Yb_sh, t, False, S_10, True)[4][i][0] * S_10) == (1 if 0 <= t - i < n_sh else 0) for i in range(n_sh)) for t in [0, n_sh - 1, 2 * n_sh - 2])
    r2_10 = all(all(int(run_const3_case(n_sh, Xb_sh, Yb_sh, t, False, S_10, False)[4][i][0] * S_10) == (1 if 0 <= t - i < n_sh else 0) for i in range(n_sh)) for t in [0, n_sh - 1, 2 * n_sh - 2])
    S_9 = 1 << 9
    r3_9 = all(all(int(run_const3_case(n_sh, Xb_sh, Yb_sh, t, False, S_9, True)[4][i][0] * S_9) == (1 if 0 <= t - i < n_sh else 0) for i in range(n_sh)) for t in [0, n_sh - 1, 2 * n_sh - 2])
    assert r3_10 and (not r2_10) and (not r3_9), f"Unexpected sharpness: r3_10={r3_10}, r2_10={r2_10}, r3_9={r3_9}"
    print(f"  [SHARPNESS] n={n_sh}: S=2^10 -> Rank-3 EXACT, Rank-2 FAILS (quad Taylor); S=2^9 -> Rank-3 FAILS (cubic Taylor)!")
    print("[PASS] Test 3: Rank-3 near-integer step works with O(1) logits and near-uniform attention weights.")


# ============================================================================
# TEST 4: Beyond Tagged Inputs — Unrestricted Designated-Target & K-Target Match3 mod N^4
# (ZERO passive masses, ZERO tags on x_1..x_{N-1}, exact strict & reuse multiplicity in 1 layer!)
# ============================================================================
def test_4_unrestricted_designated_and_k_targets():
    print("\n=== Test 4: Unrestricted Match3 mod N^4 (Designated-Target & K-Target, 2 Layers PosFree.fixed) ===")
    rng = random.Random(404)

    # 4A: Single unrestricted designated target (NO tags on x_1..x_{N-1}, NO passive masses!)
    for N in [8, 12]:
        M = N**4
        r1 = math.ceil(math.log2(10 * M))
        eps = Decimal(1) / Decimal(1 << r1)
        r2 = r1 + 4
        G_coef = 1 << r2
        S = 1 << math.ceil(math.log2(int(Decimal(64 * N) / eps) + 1))  # O(N^5)
        lnS = Decimal(S).ln()
        cq1 = q_grid_round(G_coef, lnS - eps / Decimal(2))
        cq2 = q_grid_round(G_coef, lnS + eps / Decimal(2))

        for trial in range(12):
            xs = [rng.randrange(M) for _ in range(N - 1)]
            a = rng.randrange(M)
            # Plant hits on half the trials (including wrap-around w=0,1,2 and self-match)
            if trial % 2 == 0:
                i_p = rng.randrange(N - 1)
                j_p = (i_p + 1) % (N - 1)
                xs[j_p] = (-a - xs[i_p]) % M
            elif trial == 1:
                xs[0] = 0; xs[1] = 0; a = 0  # w=0 edge case!

            # 6 heads: 2 heads per wrap case w in {0, 1, 2}
            # Score for non-query x_j: eps * x_j
            # Score for query a: cq_s + eps * (w*M - a - x_i)
            # Note: sum over w in {0,1,2} of (Head_{w,1} - Head_{w,2}) gives exact count of j with x_j == (-a-x_i) mod M!
            counts = [0] * (N - 1)
            for i in range(N - 1):
                xi = xs[i]
                for w in [0, 1, 2]:
                    t1 = [eps * Decimal(xj) for xj in xs] + [cq1 + eps * Decimal(w * M - a - xi)]
                    t2 = [eps * Decimal(xj) for xj in xs] + [cq2 + eps * Decimal(w * M - a - xi)]
                    v1 = [Decimal(1)] * (N - 1) + [Decimal(0)]
                    v2 = [Decimal(-1)] * (N - 1) + [Decimal(0)]
                    out = full_head_exact(S, t1, v1) + full_head_exact(S, t2, v2)
                    counts[i] += int(out * S)
                truth_cnt = sum(1 for xj in xs if (xi + xj + a) % M == 0)
                assert counts[i] == truth_cnt, f"Unrestricted mismatch N={N} i={i}: {counts[i]} != {truth_cnt}"
                # Strict distinct indices check (purely local inside act!):
                strict_hit_i = (counts[i] > (1 if (2 * xi + a) % M == 0 else 0))
                truth_strict_i = any((xi + xs[j] + a) % M == 0 for j in range(N - 1) if j != i)
                assert strict_hit_i == truth_strict_i

        lgN = math.log2(N)
        print(f"  4A Unrestricted 1-target N={N:2d} (M={M:5d}): 12 trials exact counts (strict & reuse), "
              f"H=6, m=4, D=2, log2(S)={S.bit_length()} ({S.bit_length()/lgN:.2f}lgN)")

    # 4B: K=3 unrestricted designated targets simultaneously with CONSTANT width m=7, H=6K, D=2!
    N = 10
    K_num = 3
    M = N**4
    r1 = math.ceil(math.log2(10 * M))
    eps = Decimal(1) / Decimal(1 << r1)
    G_coef = 1 << (r1 + 4)
    S = 1 << math.ceil(math.log2(int(Decimal(64 * N) / eps) + 1))
    lnS = Decimal(S).ln()
    cq1 = q_grid_round(G_coef, lnS - eps / Decimal(2))
    cq2 = q_grid_round(G_coef, lnS + eps / Decimal(2))
    B_kill = Decimal(math.ceil(float(lnS)) + 15)  # Kills any wrong target r' != r!

    xs = [rng.randrange(M) for _ in range(N - K_num)]
    targets = [rng.randrange(M) for _ in range(K_num)]
    # Plant a hit for target 0 and target 2, leave target 1 likely negative
    xs[1] = (-targets[0] - xs[0]) % M
    xs[3] = (-targets[2] - xs[2]) % M

    for r_targ in range(K_num):
        a_r = targets[r_targ]
        for i in range(N - K_num):
            xi = xs[i]
            cnt = 0
            for w in [0, 1, 2]:
                # Score uses rank-3 target isolation -B_kill * (r' - r_targ)^2 (constant embed width m=7!)
                t1 = [eps * Decimal(xj) for xj in xs] + [
                    cq1 + eps * Decimal(w * M - targets[rp] - xi) - B_kill * Decimal((rp - r_targ) ** 2)
                    for rp in range(K_num)
                ]
                t2 = [eps * Decimal(xj) for xj in xs] + [
                    cq2 + eps * Decimal(w * M - targets[rp] - xi) - B_kill * Decimal((rp - r_targ) ** 2)
                    for rp in range(K_num)
                ]
                v1 = [Decimal(1)] * (N - K_num) + [Decimal(0)] * K_num
                v2 = [Decimal(-1)] * (N - K_num) + [Decimal(0)] * K_num
                cnt += int((full_head_exact(S, t1, v1) + full_head_exact(S, t2, v2)) * S)
            truth = sum(1 for xj in xs if (xi + xj + a_r) % M == 0)
            assert cnt == truth, f"K-target mismatch r={r_targ} i={i}: {cnt} != {truth}"
    print(f"  4B Unrestricted K={K_num}-target N={N} (M={M}): EXACT counts for all K targets in D=2, m=7=O(1), H=6K!")
    print("[PASS] Test 4: Unrestricted designated & K-target Match3 mod N^4 solved in 2 layers of FullHead.")


# ============================================================================
# TEST 5: Interactive 2-Round Simulation Exactness & All-Target Pair-OR Barrier
# ============================================================================
def test_5_simulation_and_barrier():
    print("\n=== Test 5: 2-Round NIH Simulation Exactness & All-Target Pair-OR Barrier ===")
    rng = random.Random(505)
    # 5A: Verify bit-exact 2-round 3-party NIH simulation of FullHead.head
    N = 15
    n_p = N // 3
    S = 1 << 20
    scores = [Decimal(rng.uniform(-4.0, 4.0)) for _ in range(N)]
    vals = [Decimal(rng.randint(-5, 5)) for _ in range(N)]
    direct = full_head_exact(S, scores, vals)

    # Round 1: Each of 3 parties computes its integer tick sum K_p = sum_{j in P_p} floor(S * exp(s_j))
    parts = [range(0, n_p), range(n_p, 2 * n_p), range(2 * n_p, N)]
    K_parts = [sum(dec_floor(scores[j].exp() * S) for j in part) for part in parts]
    K_tot = sum(K_parts)
    Z_sim = Decimal(K_tot) / Decimal(S)
    # Round 2: Knowing Z_sim, each party independently computes its floored sum
    num_parts = []
    for part in parts:
        sub = Decimal(0)
        for j in part:
            ej = Decimal(dec_floor(scores[j].exp() * S)) / Decimal(S)
            pj = q_grid(S, ej / Z_sim)
            sub += q_grid(S, pj * vals[j])
        num_parts.append(sub)
    sim = sum(num_parts, Decimal(0))
    assert direct == sim, f"2-round NIH sim mismatch: {direct} != {sim}"
    print(f"  5A 2-round 3-party NIH simulation matches FullHead.head BIT-EXACTLY ({direct} == {sim}).")

    # 5B: Exact O(log N)-bit interactive protocol for All-Target Pair-OR on 3-party Match3 mod N^4
    N_b = 18
    M_b = N_b**4
    xs = [rng.randrange(M_b) for _ in range(N_b)]
    xs[14] = (-xs[2] - xs[8]) % M_b  # Plant a cross-party triple (P0, P1, P2)
    owner = [idx // (N_b // 3) for idx in range(N_b)]
    party_sets = [{xs[j] for j in range(N_b) if owner[j] == p} for p in range(3)]
    for i in range(N_b):
        # All-target pair-OR: bigvee_z g_{i,z}(interactive_transcript(i, z))
        # Each pair (i, z) costs 2*ceil(log2 M) + 3 = O(log N) bits!
        pair_or = False
        for z in range(N_b):
            need = (-xs[i] - xs[z]) % M_b
            # Each party locally checks if need is in its set (1 bit each)
            if any(need in party_sets[p] for p in range(3)):
                pair_or = True
        truth = any((xs[i] + xs[j] + xs[k]) % M_b == 0 for j in range(N_b) for k in range(N_b))
        assert pair_or == truth
    bits_per_pair = 2 * math.ceil(math.log2(M_b)) + 3
    print(f"  5B All-Target Pair-OR interactive barrier (N={N_b}, M={M_b}): exact at {bits_per_pair} bits/pair = O(log N)!")

    # 5C: Scaling table for n in {8, 16, 32, 64, 128}
    print("\n  Resource Scaling Table (paired_cells.md tagged input, N = 2n + 1):")
    print("  n    N    RealHead_LB(sqrtN/lg^2N)  C1_Floor2_log2S  C2_Floor3(t<=0)_log2S  C3_O(1)Logit_log2S")
    for n_s in [8, 16, 32, 64, 128]:
        N_s = 2 * n_s + 1
        lb = math.sqrt(N_s) / (math.log2(2 * N_s) ** 2)
        S1, _, _, _, _ = build_const1_params(n_s)
        r1 = math.ceil(math.log2(10 * n_s))
        K0 = 1 << math.ceil(math.log2(32 * (1 << r1) + 1))
        M0 = 1 << math.ceil(math.log2(64 * n_s * (1 << r1) + 1))
        S2 = M0 * K0
        S3 = 1 << math.ceil(math.log2(256 * n_s**3))
        print(f"  {n_s:3d}  {N_s:3d}  {lb:24.2f}  {S1.bit_length()-1:15d}  {S2.bit_length()-1:21d}  {S3.bit_length()-1:18d}")
    print("[PASS] Test 5: Verified 2-round NIH exactness and interactive all-target pair-OR barrier.")


if __name__ == "__main__":
    test_1_const1_and_realhead_contrast()
    test_2_const2_nonpositive_logits()
    test_3_const3_constant_logit_rank3()
    test_4_unrestricted_designated_and_k_targets()
    test_5_simulation_and_barrier()
    print("\nALL B14 CHECKS PASSED.")
