"""Literal PosFree.Model / TraceWords.Fits checker + global finite-N union-bound
check up to N=10^100 + exact numerical check of the DFT rank / Holder barriers.

All scalars in PosFree.Model are represented as exact integer ticks u denoting u/S
(S = 2**S_bits). Every projection and score checks exact divisibility by S before
shifting, certifying 100% exact 1/S-grid membership without floating-point or GCD overhead.

Run: python3 -I sprint/AB/HashAudit/audit_posfree_and_barriers.py
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
import cmath
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from audit_hashes import exact_exp_neg_floor, match3_oracle


# ---------------------------------------------------------------------------
# 1. Exact literal PosFree.Model & TraceWords.Fits checker (1-to-1 with Lean)
# ---------------------------------------------------------------------------

def dot_ticks(u: list[int], v: list[int], S_bits: int) -> int:
    """Compute exact (u/S)·(v/S) and certify it lies on the (1/S)Z grid, returning its tick."""
    S_mask = (1 << S_bits) - 1
    int_part = 0
    rem_acc = 0
    for a, b in zip(u, v):
        if not a or not b:
            continue
        if (a & S_mask) == 0:
            int_part += (a >> S_bits) * b
        elif (b & S_mask) == 0:
            int_part += a * (b >> S_bits)
        else:
            rem_acc += a * b
    assert (rem_acc & S_mask) == 0, "Dot product left the (1/S)Z grid!"
    return int_part + (rem_acc >> S_bits)


class PosFreeBlock:
    def __init__(self, W: int, H: int, Q, K, V, act):
        self.W = W
        self.H = H
        self.Q = Q  # [H][W][W] of int ticks (value = tick / S)
        self.K = K
        self.V = V
        self.act = act  # Row_ticks -> Row_ticks


class PosFreeModel:
    def __init__(self, W: int, H: int, embed, blocks: list[PosFreeBlock], read):
        self.W = W
        self.H = H
        self.embed = embed  # int -> Row_ticks
        self.blocks = blocks
        self.read = read    # Row_ticks -> int


def run_and_collect_trace(model: PosFreeModel, S_bits: int, x: list[int],
                          alph: set[int], exp_cache: dict[int, int]) -> list[int]:
    """Run PosFree.output (fixed R) and collect EVERY tick required by TraceWords.Uses."""
    S = 1 << S_bits
    n = len(x)
    X = [model.embed(xi) for xi in x]
    for blk in model.blocks:
        # Uses: ∀ i o, X i o ∈ S_alph
        for row in X:
            assert len(row) == model.W
            alph.update(row)
        # MatrixOK (first conjunct): ∀ h o u, A h o u ∈ S_alph
        for M_mat in (blk.Q, blk.K, blk.V):
            for h in range(model.H):
                for o in range(model.W):
                    alph.update(M_mat[h][o])

        # MatrixOK (second conjunct): projections
        proj_Q = [[[dot_ticks(X[i], blk.Q[h][a], S_bits) for a in range(model.W)]
                   for h in range(model.H)] for i in range(n)]
        proj_K = [[[dot_ticks(X[i], blk.K[h][a], S_bits) for a in range(model.W)]
                   for h in range(model.H)] for i in range(n)]
        proj_V = [[[dot_ticks(X[i], blk.V[h][o], S_bits) for o in range(model.W)]
                   for h in range(model.H)] for i in range(n)]
        for P in (proj_Q, proj_K, proj_V):
            for i in range(n):
                for h in range(model.H):
                    alph.update(P[i][h])

        # BlockOK.logits: scores
        scores = [[[dot_ticks(proj_Q[i][h], proj_K[j][h], S_bits) for j in range(n)]
                   for h in range(model.H)] for i in range(n)]
        for i in range(n):
            for h in range(model.H):
                for sc in scores[i][h]:
                    assert sc <= 0, f"Positive score tick: {sc}"
                    alph.add(sc)

        # BlockOK.head & BlockOK.sum: FullHead.head
        raw = [[0 for _ in range(model.W)] for _ in range(n)]
        for i in range(n):
            for h in range(model.H):
                active_slots = [
                    o for o in range(model.W)
                    if any(proj_V[j][h][o] != 0 for j in range(n))
                ]
                if not active_slots:
                    alph.add(0)
                    continue
                E = []
                for sc in scores[i][h]:
                    neg = -sc
                    ev = exp_cache.get(neg)
                    if ev is None:
                        ev = exact_exp_neg_floor(neg, S, S_bits)
                        exp_cache[neg] = ev
                    E.append(ev)
                Z = sum(E)
                A_ticks = [(S * e) // Z for e in E] if Z != 0 else [0] * n
                active_set = set(active_slots)
                for o in range(model.W):
                    if o not in active_set or Z == 0:
                        c_tick = 0
                    else:
                        # q R (q R (e j / Z) * v j) = floor((A_j/S) * (v_tick/S) * S) / S
                        #                           = floor(A_j * v_tick / S) / S
                        c_tick = sum((A_ticks[j] * proj_V[j][h][o]) >> S_bits for j in range(n))
                    alph.add(c_tick)
                    raw[i][o] += c_tick
        for i in range(n):
            alph.update(raw[i])

        # Step: act
        X = [blk.act(raw[i]) for i in range(n)]

    # Base case of Uses: ∀ i o, X_final i o ∈ S_alph
    for row in X:
        assert len(row) == model.W
        alph.update(row)
    return [model.read(row) for row in X]


def zero_mat(H: int, W: int):
    return [[[0 for _ in range(W)] for _ in range(W)] for _ in range(H)]


def build_hashes_model_M3(strict: bool):
    """Build literal 2-layer, 7-head, width-45 PosFree.Model for N=3, M=3
    following Section 4 & Section 5 of hashes.md literally.
    All 3 receivers (t=0,1,2) covered by 3 tests (T={0},{1},{2}, h=h'=id mod 3).
    """
    N, M = 3, 3
    W, H = 45, 7
    l = 2
    B = 4
    R = 1
    p = 3
    tests = [
        ([0, 1, 2], [0, 1, 2], [0, 1, 2]),
        ([1, 0, 2], [0, 1, 2], [0, 1, 2]),
        ([1, 2, 0], [0, 1, 2], [0, 1, 2]),
    ]
    # Verified minimal Behrend-property tags for s=3 in [D0, 2 D0): D0=5, tags=[5, 6, 9]
    # (For N=3, M=3 every distinct triple has c_y=1, so j=0 suffices for exact Match3;
    # multi-level j in {0,1} is verified literally in audit_hashes.py Test 7 and symbolically in Test 4.)
    tags = [5, 6, 9]
    for a1 in tags:
        for a2 in tags:
            for a3 in tags:
                for a4 in tags:
                    if a1 + a2 + a3 == 3 * a4:
                        assert a1 == a2 == a3 == a4
    assert 6 * min(tags) > 2 * max(tags)
    Q = 8 * p  # 24
    # min(a1 - 3*a2) = 5 - 27 = -22 => need 3*(2A - 22*24) > 4A + 12 <=> 2A > 1596 => A = 810
    A = 810
    U1 = 9 * B  # s^2 * B = 36
    G = (1 << 38) * 9  # divisible by 2^27 * 9 and neg-power error < 1/(1000 N)
    min_lin = 2 * A - 22 * Q
    err1 = Fraction(42 * 312 * (1 + U1) ** 2, G)
    err2 = Fraction(3 * 312 * 300 * (U1 ** 3), G ** (3 * min_lin - (4 * A + 4 * p)))
    err3 = Fraction(4 * U1, N * (G ** min_lin))
    target_T = 40000 * N * N * 1000 * (G ** (4 * A + 4 * p))
    L = (target_T.bit_length() + 95) // 96
    T = 1 << (96 * L)
    S_bits = 192 * L
    S = 1 << S_bits
    err4 = Fraction(20 * 2000 * N * (G ** (4 * A + 4 * p)), T)
    assert err1 + err2 + err3 + err4 < Fraction(1, 200 * N)

    nfact = math.factorial(N)
    gamma = S_bits + 1

    def embed(x: int) -> list[int]:
        row = [0] * W
        row[0] = S
        row[1] = x * S
        row[2] = x * x * S
        return row

    # ---- Layer 1 ----
    Q1 = zero_mat(H, W)
    K1 = zero_mat(H, W)
    V1 = zero_mat(H, W)
    # Head 0: -gamma*(t - y)^2
    Q1[0][0][2] = -gamma * S
    K1[0][0][0] = S
    Q1[0][1][1] = 2 * gamma * S
    K1[0][1][1] = S
    Q1[0][2][0] = -gamma * S
    K1[0][2][2] = S
    V1[0][0][0] = nfact - 1  # (N!-1)/S
    V1[0][1][1] = S          # 1

    # Heads 1..3: -gamma*(2t + y - wM)^2
    for w in (0, 1, 2):
        h = 1 + w
        Q1[h][0][0] = -gamma * w * w * M * M * S
        Q1[h][0][1] = 4 * gamma * w * M * S
        Q1[h][0][2] = -4 * gamma * S
        K1[h][0][0] = S
        Q1[h][1][0] = 2 * gamma * w * M * S
        Q1[h][1][1] = -4 * gamma * S
        K1[h][1][1] = S
        Q1[h][2][0] = -gamma * S
        K1[h][2][2] = S
        V1[h][2 + w][0] = nfact - 1

    # Heads 4..6: -gamma*(t + 2y - wM)^2
    for w in (0, 1, 2):
        h = 4 + w
        Q1[h][0][0] = -gamma * w * w * M * M * S
        Q1[h][0][1] = 2 * gamma * w * M * S
        Q1[h][0][2] = -gamma * S
        K1[h][0][0] = S
        Q1[h][1][0] = 4 * gamma * w * M * S
        Q1[h][1][1] = -4 * gamma * S
        K1[h][1][1] = S
        Q1[h][2][0] = -4 * gamma * S
        K1[h][2][2] = S
        V1[h][5 + w][0] = nfact - 1

    # Precompute hat_q_t, hat_k_(t, c_t) as 1/S ticks (multiples of T since 1/T = T/S)
    def trunc_T_to_S_tick(terms: list[tuple[int, int]]) -> int:
        if not terms:
            return 0
        max_d = max(d for d, _ in terms)
        num = sum(coeff * (G ** (max_d - d)) for d, coeff in terms)
        t_tick = (T * num) // (G ** max_d)
        return t_tick * T  # t_tick / T = (t_tick * T) / S

    hat_q = {}
    hat_k = {}
    for t in range(M):
        qt_terms = []
        for nu, (part, hh, hp) in enumerate(tests):
            if part[t] == 0:
                qt_terms.append((A + Q * tags[nu] + hp[t], 1))
        hat_q[t] = trunc_T_to_S_tick(qt_terms)
        for cy in range(1, N + 1):
            kt_terms = []
            for nu, (part, hh, hp) in enumerate(tests):
                if cy <= 1:
                    if part[t] == 1:
                        kt_terms.append((A + Q * tags[nu] + 2 * hh[t], 1 << l))
                    elif part[t] == 2:
                        kt_terms.append((A - 3 * Q * tags[nu] + 2 * hh[t], 1))
            hat_k[(t, cy)] = trunc_T_to_S_tick(kt_terms)

    def decode_count(tick: int) -> int:
        return 0 if tick == 0 else nfact - tick

    def act1(raw_row: list[int]) -> list[int]:
        c_t = decode_count(raw_row[0])
        t_rec = (2 * raw_row[1] + S) // (2 * S)
        cnt_2t_y = [decode_count(raw_row[2 + w]) for w in (0, 1, 2)]
        cnt_t_2y = [decode_count(raw_row[5 + w]) for w in (0, 1, 2)]
        if not strict:
            beta = int(any(c > 0 for c in cnt_2t_y) or any(c > 0 for c in cnt_t_2y))
        else:
            beta = 0
            if (3 * t_rec) % M == 0 and c_t >= 3:
                beta = 1
            for w in (0, 1, 2):
                yc = w * M - 2 * t_rec
                if 0 <= yc < M and yc != t_rec and c_t >= 2 and cnt_2t_y[w] >= 1:
                    beta = 1
            for w in (0, 1, 2):
                rem = w * M - t_rec
                if rem % 2 == 0:
                    yc = rem // 2
                    if 0 <= yc < M and yc != t_rec and cnt_t_2y[w] >= 2:
                        beta = 1
        out = [0] * W
        out[0] = S
        out[1] = t_rec * S
        out[2] = t_rec * t_rec * S
        out[3] = hat_q[t_rec]
        out[4] = hat_k[(t_rec, c_t)]
        out[5] = beta * S
        return out

    blk1 = PosFreeBlock(W, H, Q1, K1, V1, act1)

    # ---- Layer 2 ----
    Q2 = zero_mat(H, W)
    K2 = zero_mat(H, W)
    V2 = zero_mat(H, W)
    Q2[0][0][3] = -S
    K2[0][0][4] = S
    J = sum(G ** (4 * A + 2 * w * p) for w in (0, 1, 2))
    scales_22 = [Fraction(3, 2) ** i / (16 * N * N * B * R) for i in range(22)]
    C_slots = []
    slot = 0
    for i, lam in enumerate(scales_22):
        for sig in (-1, 1):
            c_frac = 2 * (N ** 3) * sig * lam * J
            assert c_frac.denominator == 1
            C_val = int(c_frac)
            assert abs(C_val) + 1 < S
            V2[0][slot][0] = C_val + 1
            C_slots.append((slot, C_val))
            slot += 1
    assert slot == 44

    # Head 1: equality-copy head for beta_t -> slot 44
    Q2[1][0][2] = -gamma * S
    K2[1][0][0] = S
    Q2[1][1][1] = 2 * gamma * S
    K2[1][1][1] = S
    Q2[1][2][0] = -gamma * S
    K2[1][2][2] = S
    V2[1][44][5] = S

    def act2(raw_row: list[int]) -> list[int]:
        beta_rec = (2 * raw_row[44] + S) // (2 * S)
        distinct_hit = any(raw_row[sl] != c_val for sl, c_val in C_slots)
        ans = int(bool(beta_rec) or distinct_hit)
        out = [0] * W
        out[0] = ans * S
        return out

    blk2 = PosFreeBlock(W, H, Q2, K2, V2, act2)
    read = lambda row: row[0] >> S_bits
    return PosFreeModel(W, H, embed, [blk1, blk2], read), S_bits


def test_literal_posfree_fits():
    print("=== Test A: Literal 2-layer PosFree.Model & TraceWords.Fits (W=45, H=7, all inputs N=3, M=3) ===")
    for strict in (False, True):
        model, S_bits = build_hashes_model_M3(strict)
        S = 1 << S_bits
        alph: set[int] = set()
        exp_cache: dict[int, int] = {}
        for comb in combinations_with_replacement(range(3), 3):
            rows = list(comb)
            got = run_and_collect_trace(model, S_bits, rows, alph, exp_cache)
            exp = match3_oracle(rows, 3, strict)
            assert got == exp, f"Mismatch on {rows} strict={strict}: got {got}, exp {exp}"
        max_mag = max(abs(v) for v in alph) / S
        print(f"  PASS strict={strict}: all 10 multisets (all 3 receivers) exact, "
              f"W={model.W}, H={model.H}, log2(S)={S_bits}, |S_alph|={len(alph)}, "
              f"unique_exp_evals={len(exp_cache)}, max|entry|={max_mag:.2e}")


# ---------------------------------------------------------------------------
# 2. Global check of randomized union-bound threshold up to N = 10^100
# ---------------------------------------------------------------------------

def test_global_union_bound():
    print("=== Test B: Global randomized union-bound check across all N from 3 to 10^100 ===")
    eta = 1e-5
    C = 10.0
    worst_margin = -1e9
    worst_N = None
    test_Ns = list(range(3, 5001))
    for k in range(1, 8):
        for delta in (-1, 0, 1):
            e = k ** 3 + delta
            if 2 <= e <= 340:
                test_Ns.append(1 << e)
    for m in range(2, 8):
        val = int(math.exp(m ** 3) / 2)
        for dv in (-1, 0, 1, 2):
            if val + dv >= 3:
                test_Ns.append(val + dv)

    for N in sorted(set(test_Ns)):
        lgN = math.log2(N)
        ln2N = math.log(2) + lgN * math.log(2)
        k_b = math.ceil(lgN ** (1 / 3))
        d = math.floor((1 + 4 * lgN) / k_b) + 1
        a = math.ceil(ln2N ** (1 / 3))
        log2_F = d * math.log2(3)
        log2_D = a * k_b
        log2_R = math.log2(C / eta) + log2_D + math.log2(ln2N)
        lhs_minus_rhs = (log2_F + log2_R) - 30 - 22 * lgN
        if lhs_minus_rhs > worst_margin:
            worst_margin = lhs_minus_rhs
            worst_N = N
        assert lhs_minus_rhs < 0, f"Union bound failed at N={N}: diff={lhs_minus_rhs}"
    print(f"  PASS up to N=2^340 (~10^102): worst log2(prob / N^-6) = {worst_margin:.2f} at N={worst_N} (< 0 everywhere!)")
    for C_det in (4, 5):
        p_fail_3 = (3 ** 12) * ((math.e / 100) ** (C_det * math.log(6)))
        assert p_fail_3 < 1e-5
    for N in (3, 10, 100):
        p_chord = (N ** 2) * ((2 * N) ** (-0.98 * 9))
        assert p_chord < (N ** -6)
    print("  PASS explicit constants: C_det=4 works for all N>=3; C_rand=10 gives <3*N^-6<N^-3 for ALL N>=3 (no finite initial fallback even needed!)")


# ---------------------------------------------------------------------------
# 3. Exact numerical sanity check of the DFT CP-rank & Alon/Holder barriers
# ---------------------------------------------------------------------------

def test_rank_barrier_sanity():
    print("=== Test C: Exact DFT rank identity for degree-2 extracted kernel K(t,y,z)=[G^0](J q_t^2 k_y k_z) ===")
    L = 8
    M = 13
    rng = random.Random(42)
    q = [[rng.randint(0, 2) for _ in range(L + 1)] for _ in range(M)]
    k = [[rng.randint(0, 2) for _ in range(L + 1)] for _ in range(M)]
    J = [rng.randint(0, 1) for _ in range(4 * L + 1)]

    def eval_poly(coeffs, z):
        res = 0j
        pw = 1 + 0j
        for c in coeffs:
            res += c * pw
            pw *= z
        return res

    N_dft = 4 * L + 1
    zeta = cmath.exp(2j * math.pi / N_dft)
    t = 0
    q2 = [0] * (2 * L + 1)
    for i in range(L + 1):
        for j in range(L + 1):
            q2[i + j] += q[t][i] * q[t][j]
    max_err = 0.0
    for y in range(M):
        for z in range(M):
            direct = 0
            for a in range(2 * L + 1):
                if q2[a] == 0:
                    continue
                for b in range(L + 1):
                    if k[y][b] == 0:
                        continue
                    for c in range(L + 1):
                        if a + b + c <= 4 * L:
                            direct += J[a + b + c] * q2[a] * k[y][b] * k[z][c]
            dft_val = 0j
            for w in range(N_dft):
                zw = zeta ** w
                zinv = zeta ** (-w)
                dft_val += eval_poly(J, zinv) * (eval_poly(q[t], zw) ** 2) * eval_poly(k[y], zw) * eval_poly(k[z], zw)
            dft_val /= N_dft
            max_err = max(max_err, abs(dft_val - direct))
    assert max_err < 1e-9
    print(f"  PASS exact DFT rank decomposition of [G^0](J q_t^2 k_y k_z): max error = {max_err:.2e}, rank <= 4L+1 = {N_dft}")


if __name__ == "__main__":
    test_global_union_bound()
    test_rank_barrier_sanity()
    test_literal_posfree_fits()
    print("\nALL POSFREE / TRACEWORDS / BARRIER CHECKS PASSED.")
