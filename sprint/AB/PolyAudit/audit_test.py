#!/usr/bin/env python3
"""
Independent adversarial audit & exact end-to-end PosFree.fixed verification
for sprint/DeepUpper/polynomial.md (Sections 1-6).

All arithmetic uses exact Python big integers and provably sound alternating-series
enclosures for floor(S * exp(-u)). Zero floating-point arithmetic is used in any
attention head or error check.
"""

from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
import math
import time
from typing import Callable, Dict, List, Optional, Set, Tuple


# ============================================================================
# 1. Exact Number Theory & Exact Fixed-Point Primitive (FullHead.head)
# ============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def first_prime_in_range(lo_exclusive: int, hi_exclusive: int) -> int:
    for p in range(lo_exclusive + 1, hi_exclusive):
        if is_prime(p):
            return p
    raise ValueError(f"No prime in ({lo_exclusive}, {hi_exclusive})")


def primitive_root(p: int) -> int:
    phi = p - 1
    factors = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in factors):
            return g
    raise ValueError(f"No primitive root mod {p}")


def exact_floor_S_exp_neg_rational(u_num: int, S_bits: int, guard: int = 64) -> int:
    """
    Compute floor(S * exp(-u_num / S)) EXACTLY, where S = 2^S_bits and u_num >= 0.
    Uses provable integer enclosures on the alternating Taylor series when 0 < u < 1,
    and proves result = 0 when u >= S_bits + 1 (since S * exp(-(S_bits+1)) = (2/e)^S_bits / e < 1).
    """
    assert u_num >= 0
    if u_num == 0:
        return 1 << S_bits
    if u_num >= ((S_bits + 1) << S_bits):
        return 0
    if u_num >= (1 << S_bits):
        raise ValueError(f"Unexpected intermediate score u in [1, S_bits+1): u_num/S={u_num >> S_bits}")
    while True:
        P_bits = S_bits + guard
        lo = 1 << P_bits
        hi = 1 << P_bits
        sum_lo = lo
        sum_hi = hi
        k = 1
        while True:
            # Sound bit-windowed multiplication:
            # u_lo * 2^sh <= u_num <= u_hi * 2^sh, so dividing by 2^(S_bits - sh) gives exact bounds!
            b_hi = hi.bit_length()
            sh = S_bits - (b_hi + 32)
            if sh > 0:
                rem_bits = S_bits - sh  # = b_hi + 32
                u_lo = u_num >> sh
                u_hi = u_lo + (1 if (u_num != (u_lo << sh)) else 0)
            else:
                rem_bits = S_bits
                u_lo = u_num
                u_hi = u_num

            prod_lo = lo * u_lo
            lo = (prod_lo >> rem_bits) // k

            prod_hi = hi * u_hi
            q_hi = prod_hi >> rem_bits
            if prod_hi != (q_hi << rem_bits):
                q_hi += 1
            hi = (q_hi + k - 1) // k

            if k % 2 == 1:
                sum_lo -= hi
                sum_hi -= lo
                if hi <= (1 << (guard - 4)):
                    res_lo = sum_lo >> guard
                    res_hi = (sum_hi + hi) >> guard
                    if res_lo == res_hi:
                        return res_lo
                    break
            else:
                sum_lo += lo
                sum_hi += hi
                if hi <= (1 << (guard - 4)):
                    res_lo = (sum_lo - hi) >> guard
                    res_hi = sum_hi >> guard
                    if res_lo == res_hi:
                        return res_lo
                    break
            k += 1
        guard *= 2


class ExactExpCache:
    """Cache exact floor(S * exp(-u_num / S)) by u_num (pure math function)."""
    def __init__(self, S_bits: int):
        self.S_bits = S_bits
        self._cache: Dict[int, int] = {}

    def exp_ticks(self, score_ticks: int) -> int:
        assert score_ticks <= 0, f"Positive score detected: {score_ticks}"
        u_num = -score_ticks
        res = self._cache.get(u_num)
        if res is None:
            res = exact_floor_S_exp_neg_rational(u_num, self.S_bits)
            self._cache[u_num] = res
        return res


def full_head_weights(
    scores_ticks: List[int],
    S_bits: int,
    exp_cache: ExactExpCache,
) -> Optional[List[int]]:
    """
    Compute exact normalized weight ticks A_j = floor(S * E_j / Z) where E_j = floor(S * exp(t_j)).
    Returns None when Z == 0 (Lean's totalized 0 / 0 = 0 gives head output 0 for all value slots).
    """
    E = [exp_cache.exp_ticks(s) for s in scores_ticks]
    Z = sum(E)
    if Z == 0:
        return None
    return [(ej << S_bits) // Z for ej in E]


def full_head_ticks_from_weights(A_weights: Optional[List[int]], values_ticks: List[int], S_bits: int) -> int:
    """
    Exact third floor + sum of FullHead.head: sum_j floor(A_j * v_j / S).
    Python's >> S_bits is mathematical floor(x / 2^S_bits) toward -infinity!
    """
    if A_weights is None:
        return 0
    total = 0
    for aj, vj in zip(A_weights, values_ticks):
        if aj != 0 and vj != 0:
            total += (aj * vj) >> S_bits
    return total


def full_head_ticks(
    scores_ticks: List[int],
    values_ticks: List[int],
    S_bits: int,
    exp_cache: ExactExpCache,
    zero_div_counter: Optional[List[int]] = None,
) -> int:
    A = full_head_weights(scores_ticks, S_bits, exp_cache)
    if A is None:
        if zero_div_counter is not None:
            zero_div_counter[0] += 1
        return 0
    return full_head_ticks_from_weights(A, values_ticks, S_bits)


# ============================================================================
# 2. Exact PosFree.Block & PosFree.Model Engine with TraceWords.Fits Tracker
# ============================================================================

@dataclass
class TraceStats:
    """Tracks every real number (stored as exact ticks = val * S) entering TraceWords.Fits."""
    S_bits: int
    alphabet: Set[int]
    per_layer_alphabet: List[Set[int]]
    max_abs_ticks: int = 0
    max_score_ticks: int = -10**30
    zero_div_events: int = 0

    def record(self, layer_idx: int, val_ticks: int) -> None:
        self.alphabet.add(val_ticks)
        if layer_idx < len(self.per_layer_alphabet):
            self.per_layer_alphabet[layer_idx].add(val_ticks)
        a = abs(val_ticks)
        if a > self.max_abs_ticks:
            self.max_abs_ticks = a


@dataclass
class SparseBlockSpec:
    """
    Exact PosFree.Block specification with square matrices Q, K, V : H -> F -> Row F.
    Every weight w is stored as exact integer ticks (w_real * S).
    Every projection (x . w) and every score (sum_a q_a * k_a) is checked to be an exact
    multiple of 1/S with ZERO rounding and ZERO gcd overhead!
    """
    name: str
    num_heads: int
    width: int
    # Q_mat[h][a] = list of (coord_u, weight_ticks)
    Q_mat: List[List[List[Tuple[int, int]]]]
    K_mat: List[List[List[Tuple[int, int]]]]
    V_mat: List[List[List[Tuple[int, int]]]]
    act: Callable[[List[int]], List[int]]  # pure function of ONE raw row (in ticks), NO other args!


def exact_shift_right(val: int, S_bits: int) -> int:
    """Exact division by 2^S_bits; asserts remainder is zero (value lies exactly on 1/S grid)."""
    q = val >> S_bits
    assert (q << S_bits) == val, "Product does not land exactly on the 1/S grid!"
    return q


def run_posfree_model(
    blocks: List[SparseBlockSpec],
    embed: Callable[[int], List[int]],
    read: Callable[[List[int]], int],
    x: List[int],
    S_bits: int,
    exp_cache: ExactExpCache,
    stats: Optional[TraceStats] = None,
) -> List[int]:
    """
    Faithfully executes PosFree.output (PosFree.fixed R) T x on every physical row i in 0..N-1.
    ZERO hidden state: act receives ONLY raw[i], embed receives ONLY x[i], read receives ONLY X_final[i].
    """
    N = len(x)
    X = [embed(xi) for xi in x]

    for l_idx, blk in enumerate(blocks):
        assert all(len(row) == blk.width for row in X)
        if stats is not None:
            for row in X:
                for val in row:
                    stats.record(l_idx, val)
            for mat in (blk.Q_mat, blk.K_mat, blk.V_mat):
                for h_rows in mat:
                    for o_row in h_rows:
                        for _, w in o_row:
                            stats.record(l_idx, w)

        raw = [[0] * blk.width for _ in range(N)]
        zd = 0

        for h in range(blk.num_heads):
            active_o = [o for o in range(blk.width) if blk.V_mat[h][o]]
            if not active_o:
                continue
            active_a = [
                a for a in range(blk.width)
                if blk.Q_mat[h][a] and blk.K_mat[h][a]
            ]

            # Exact projections for head h
            Q_proj_h: List[List[int]] = []
            K_proj_h: List[List[int]] = []
            V_proj_h: Dict[int, List[int]] = {o: [] for o in active_o}

            for i in range(N):
                row = X[i]
                q_row = []
                k_row = []
                for a in active_a:
                    qa_num = 0
                    for u, wt in blk.Q_mat[h][a]:
                        if row[u] != 0:
                            qa_num += row[u] * wt
                    qa = exact_shift_right(qa_num, S_bits)
                    q_row.append(qa)
                    if stats is not None and qa != 0:
                        stats.record(l_idx, qa)

                    ka_num = 0
                    for u, wt in blk.K_mat[h][a]:
                        if row[u] != 0:
                            ka_num += row[u] * wt
                    ka = exact_shift_right(ka_num, S_bits)
                    k_row.append(ka)
                    if stats is not None and ka != 0:
                        stats.record(l_idx, ka)

                Q_proj_h.append(q_row)
                K_proj_h.append(k_row)

                for o in active_o:
                    vo_num = 0
                    for u, wt in blk.V_mat[h][o]:
                        if row[u] != 0:
                            vo_num += row[u] * wt
                    vo = exact_shift_right(vo_num, S_bits)
                    V_proj_h[o].append(vo)
                    if stats is not None and vo != 0:
                        stats.record(l_idx, vo)

            # Evaluate FullHead.head for each receiver i (sharing E, A across output slots o of same head)
            weight_cache: Dict[Tuple[int, ...], Optional[List[int]]] = {}
            for i in range(N):
                q_key = tuple(Q_proj_h[i])
                if q_key in weight_cache:
                    A_weights = weight_cache[q_key]
                    if A_weights is None:
                        zd += len(active_o)
                else:
                    scores_i = []
                    for j in range(N):
                        sc_num = 0
                        for idx_a in range(len(active_a)):
                            qa = Q_proj_h[i][idx_a]
                            ka = K_proj_h[j][idx_a]
                            if qa != 0 and ka != 0:
                                sc_num += qa * ka
                        sc_ticks = exact_shift_right(sc_num, S_bits)
                        assert sc_ticks <= 0, f"Layer {blk.name} head {h}: positive score {sc_ticks}!"
                        if stats is not None:
                            stats.record(l_idx, sc_ticks)
                            if sc_ticks > stats.max_score_ticks:
                                stats.max_score_ticks = sc_ticks
                        scores_i.append(sc_ticks)
                    A_weights = full_head_weights(scores_i, S_bits, exp_cache)
                    weight_cache[q_key] = A_weights
                    if A_weights is None:
                        zd += len(active_o)

                for o in active_o:
                    c_ticks = full_head_ticks_from_weights(A_weights, V_proj_h[o], S_bits)
                    if stats is not None:
                        stats.record(l_idx, c_ticks)
                    raw[i][o] += c_ticks

        if stats is not None:
            stats.zero_div_events += zd
            for i in range(N):
                for o in range(blk.width):
                    stats.record(l_idx, raw[i][o])

        # Apply position-free local row map act to each row independently!
        X = [blk.act(raw[i]) for i in range(N)]

    if stats is not None:
        for row in X:
            for val in row:
                stats.record(len(blocks), val)

    return [read(X[i]) for i in range(N)]


# ============================================================================
# 3. Ground Truth & Helper Functions
# ============================================================================

def match3_ground_truth(x: List[int], M: int, distinct_indices: bool) -> List[int]:
    N = len(x)
    out = [0] * N
    for i in range(N):
        found = 0
        for j in range(N):
            if distinct_indices and j == i:
                continue
            for k in range(N):
                if distinct_indices and (k == i or k == j):
                    continue
                if (x[i] + x[j] + x[k]) % M == 0:
                    found = 1
                    break
            if found:
                break
        out[i] = found
    return out


def compute_lagrange_table(d: int, M: int, p: int) -> List[List[int]]:
    r = [(M + i) % p for i in range(d)]
    Lambda = [[0] * d for _ in range(d)]
    for i in range(d):
        poly = [1]
        denom = 1
        for k in range(d):
            if k == i:
                continue
            rk = r[k]
            denom = (denom * (r[i] - rk)) % p
            new_poly = [0] * (len(poly) + 1)
            for idx, coeff in enumerate(poly):
                new_poly[idx] = (new_poly[idx] - coeff * rk) % p
                new_poly[idx + 1] = (new_poly[idx + 1] + coeff) % p
            poly = new_poly
        inv_d = pow(denom, p - 2, p)
        for j in range(d):
            Lambda[i][j] = (poly[j] * inv_d) % p
    return Lambda


def phase_partition(d: int) -> List[Tuple[List[int], List[int], List[int]]]:
    if d < 3:
        return []
    a = d // 3
    phases = []
    j = 0
    while j < d:
        b = min(a, d - j)
        probes = list(range(j, j + b))
        companions = [(j + b + k) % d for k in range(b)]
        used = set(probes) | set(companions)
        holders = [r for r in range(d) if r not in used]
        assert len(probes) == b >= 1
        assert len(companions) == b >= 1
        assert len(holders) == d - 2 * b >= 1
        assert len(used) == 2 * b
        phases.append((probes, companions, holders))
        j += b
    assert len(phases) <= 5
    return phases


def holder_assigned_coeffs(d: int, holders: List[int], rank: int) -> List[int]:
    if rank not in holders:
        return []
    pos = holders.index(rank)
    h = len(holders)
    res = [j for j in range(pos, d + 1, h)]
    assert len(res) <= 4
    assert len([j for j in res if j < d]) <= 3
    return res


def nearest_int_from_ticks(ticks: int, S_bits: int) -> int:
    half = 1 << (S_bits - 1)
    return (ticks + half) >> S_bits


# ============================================================================
# 4. Build the Complete Repaired 6-Layer PosFree.fixed Model
# ============================================================================

@dataclass
class PolyModelParams:
    N: int
    M: int
    p: int
    G: int
    L: int
    T_bits: int
    S_bits: int
    use_repair_B_fixed_D: bool = True      # Repair B: h_z uses X^{N-j}, fixed D=55N
    use_repair_L4_copy_P: bool = True      # Repair 2: copy P(r_j) through Layer 4
    use_repair_L1_no_zdiv: bool = False    # Optional Repair 3: 5-dim probes eliminate 0/0


def make_literal_params(N: int, **kwargs) -> PolyModelParams:
    M = N ** 4
    p = first_prime_in_range(4 * M, 8 * M)
    G = (1 << 40) * (N ** 12) * (p ** 8)
    rhs = G ** (80 * N)
    L = (rhs.bit_length() + 95) // 96
    while (1 << (96 * L)) < rhs:
        L += 1
    return PolyModelParams(N=N, M=M, p=p, G=G, L=L, T_bits=96 * L, S_bits=192 * L, **kwargs)


def make_tight_valid_params(N: int, **kwargs) -> PolyModelParams:
    M = N ** 4
    p = first_prime_in_range(4 * M, 8 * M)
    U0 = 8 * (N ** 2) * (p ** 2)
    min_G = 24 * 28 * (N ** 3) * ((1 + U0) ** 2) * 16
    unit = 8 * p * (N ** 2)
    G = ((min_G + unit - 1) // unit) * unit
    assert 32 * (N ** 2) < G
    rhs = max(G ** (60 * N), 24 * p * N * 80 * (N ** 3) * (G ** (55 * N)))
    L = (rhs.bit_length() + 95) // 96
    while (1 << (96 * L)) < rhs:
        L += 1
    S_bits = 192 * L
    assert (1 << S_bits) > 2 * math.factorial(N)
    assert (1 << S_bits) > 4 * (N ** 2) * (N + 1)
    return PolyModelParams(N=N, M=M, p=p, G=G, L=L, T_bits=96 * L, S_bits=S_bits, **kwargs)


def build_six_layer_model(
    cfg: PolyModelParams,
    distinct_indices: bool,
) -> Tuple[List[SparseBlockSpec], Callable[[int], List[int]], Callable[[List[int]], int]]:
    N, M, p, G = cfg.N, cfg.M, cfg.p, cfg.G
    T_bits, S_bits = cfg.T_bits, cfg.S_bits
    T = 1 << T_bits
    S = 1 << S_bits
    ONE = 1 << S_bits
    N_fact = math.factorial(N)
    eq_scale = 1 + S_bits  # 1 + log_2 S
    B = (M - 1).bit_length()

    gen = primitive_root(p)
    dlog = [0] * p
    pow_gen = [1] * (p - 1)
    cur = 1
    for e in range(p - 1):
        dlog[cur] = e
        pow_gen[e] = cur
        cur = (cur * gen) % p

    lagrange_tables = {d: compute_lagrange_table(d, M, p) for d in range(1, N + 1)}
    K3 = ((N + 1) * (p - 2)).bit_length()
    K4 = ((N + 1) * (p - 1)).bit_length()

    def floor_T_poly_invG(terms: List[Tuple[int, int]]) -> int:
        nonzero = [(d, c) for d, c in terms if c != 0]
        if not nonzero:
            return 0
        max_d = max(d for d, _ in nonzero)
        num = sum(c * (G ** (max_d - d)) for d, c in nonzero)
        return (num << T_bits) // (G ** max_d)

    sec2_q_T = [T // (G ** (4 * N + i)) for i in range(N)]
    C_sec2 = N * (G ** (5 * N))
    V_sec2_ticks = [C_sec2 + h for h in range(3)]
    count_val_ticks = N_fact - 1

    fact_p = [1] * (N + 1)
    for k in range(1, N + 1):
        fact_p[k] = (fact_p[k - 1] * k) % p
    inv_fact_p = [pow(f, p - 2, p) for f in fact_p]
    inv2_p = pow(2, p - 2, p)

    D_plus = 36 * N
    D_minus = 39 * N

    def C_pm_for_D(D_val: int) -> Tuple[int, int]:
        term_D = (2 * (N ** 3) * (G ** D_val)) // p
        assert (2 * (N ** 3) * (G ** D_val)) % p == 0
        term_p = (2 * (N ** 3) * (G ** D_plus)) // (8 * p * (N ** 2))
        term_m = (2 * (N ** 3) * (G ** D_minus)) // (8 * p * (N ** 2))
        assert (2 * (N ** 3) * (G ** D_plus)) % (8 * p * (N ** 2)) == 0
        assert (2 * (N ** 3) * (G ** D_minus)) % (8 * p * (N ** 2)) == 0
        return term_D + term_p, term_D + term_m

    C_plus_fixed, C_minus_fixed = C_pm_for_D(55 * N)

    def eq3_QK(u1: int, ua: int, ua2: int, v1: int, vb: int, vb2: int):
        sc_t = eq_scale << S_bits
        q_rows = [[(ua2, -sc_t)], [(ua, 2 * sc_t)], [(u1, -sc_t)]]
        k_rows = [[(v1, ONE)], [(vb, ONE)], [(vb2, ONE)]]
        return q_rows, k_rows

    def affine_eq3_QK(u1: int, ut: int, ut2: int, alpha: int, beta: int, c: int):
        sc_t = eq_scale << S_bits
        q_rows = [
            [(ut2, -sc_t * (alpha ** 2)), (ut, sc_t * 2 * alpha * c), (u1, -sc_t * (c ** 2))],
            [(ut, -sc_t * 2 * alpha * beta), (u1, sc_t * 2 * beta * c)],
            [(u1, -sc_t * (beta ** 2))],
        ]
        k_rows = [[(u1, ONE)], [(ut, ONE)], [(ut2, ONE)]]
        return q_rows, k_rows

    def poly5_probe_QK(q_coeff_indices: List[int], k_pow_indices: List[int]):
        sc_t = eq_scale << S_bits
        q_rows = [[(q_coeff_indices[d], -sc_t)] for d in range(5)]
        k_rows = [[(k_pow_indices[d], ONE)] for d in range(5)]
        return q_rows, k_rows

    L1_in_base = 3 + 2 * (B - 1)
    L1_in = L1_in_base + (32 if cfg.use_repair_L1_no_zdiv else 0)
    L1_out = 8 + (B - 1)
    L1_heads = 7 + (B - 1)

    L2_in = 3 + 2 * (B - 1) + (B - 1) + 3 + 1 + B
    L2_out = 2 * B + 4 + (B - 1)
    L2_heads = B + 1

    L3_in = 9 + K3
    L3_out = 3 * K3 + 6
    L3_heads = K3 + 1

    L4_in = 10 + K4
    L4_out = 3 * K4 + (7 if cfg.use_repair_L4_copy_P else 6)
    L4_heads = K4 + 1

    L5_in = 9 + 40
    L5_out = 26
    L5_heads = 21

    L6_in = 14 + (0 if cfg.use_repair_B_fixed_D else 2)
    L6_out = 33
    L6_heads = 16

    width = max(L1_in, L1_out, L2_in, L2_out, L3_in, L3_out, L4_in, L4_out, L5_in, L5_out, L6_in, L6_out)
    num_heads = max(L1_heads, L2_heads, L3_heads, L4_heads, L5_heads, L6_heads)

    def make_empty_mats():
        Q = [[[] for _ in range(width)] for _ in range(num_heads)]
        K = [[[] for _ in range(width)] for _ in range(num_heads)]
        V = [[[] for _ in range(width)] for _ in range(num_heads)]
        return Q, K, V

    def place_QK(Q, K, h, q_rows, k_rows):
        for a, (qr, kr) in enumerate(zip(q_rows, k_rows)):
            Q[h][a] = qr
            K[h][a] = kr

    def rep_probe_targets(t: int) -> List[Optional[int]]:
        targets: List[Optional[int]] = []
        for w in range(3):
            y = w * M - 2 * t
            targets.append(y if 0 <= y < M else None)
        for w in range(3):
            diff = w * M - t
            if diff >= 0 and diff % 2 == 0 and (diff // 2) < M:
                targets.append(diff // 2)
            else:
                targets.append(None)
        return targets

    def embed(t: int) -> List[int]:
        row = [0] * width
        row[0] = ONE
        row[1] = t << S_bits
        row[2] = (t * t) << S_bits
        for l in range(1, B):
            pref = t >> (B - l)
            row[3 + 2 * (l - 1)] = pref << S_bits
            row[3 + 2 * (l - 1) + 1] = (pref * pref) << S_bits
        if cfg.use_repair_L1_no_zdiv:
            base = L1_in_base
            row[base] = (t ** 3) << S_bits
            row[base + 1] = (t ** 4) << S_bits
            for idx, z in enumerate(rep_probe_targets(t)):
                z_eff = t if (z is None or z == t) else z
                s = t + z_eff
                pr = t * z_eff
                coeffs = [pr * pr, -2 * pr * s, s * s + 2 * pr, -2 * s, 1]
                for d_idx, cv in enumerate(coeffs):
                    row[base + 2 + 5 * idx + d_idx] = cv << S_bits
        return row

    # BLOCK 1
    Q1, K1, V1 = make_empty_mats()
    place_QK(Q1, K1, 0, *eq3_QK(0, 1, 2, 0, 1, 2))
    V1[0][0] = [(0, count_val_ticks)]
    V1[0][1] = [(1, ONE)]

    if not cfg.use_repair_L1_no_zdiv:
        for w in range(3):
            place_QK(Q1, K1, 1 + w, *affine_eq3_QK(0, 1, 2, 2, 1, w * M))
            V1[1 + w][2 + w] = [(0, count_val_ticks)]
        for w in range(3):
            place_QK(Q1, K1, 4 + w, *affine_eq3_QK(0, 1, 2, 1, 2, w * M))
            V1[4 + w][5 + w] = [(0, count_val_ticks)]
    else:
        base = L1_in_base
        k_pows = [0, 1, 2, base, base + 1]
        for idx in range(6):
            q_cs = [base + 2 + 5 * idx + d_idx for d_idx in range(5)]
            place_QK(Q1, K1, 1 + idx, *poly5_probe_QK(q_cs, k_pows))
            V1[1 + idx][2 + idx] = [(0, count_val_ticks)]

    for l in range(1, B):
        h = 7 + (l - 1)
        u_p = 3 + 2 * (l - 1)
        place_QK(Q1, K1, h, *eq3_QK(0, u_p, u_p + 1, 0, u_p, u_p + 1))
        V1[h][8 + (l - 1)] = [(0, count_val_ticks)]

    def decode_count(ticks: int) -> int:
        if ticks == 0:
            return 0
        c = N_fact - ticks
        assert 1 <= c <= N
        return c

    def act1(raw_row: List[int]) -> List[int]:
        c_t = decode_count(raw_row[0])
        t = nearest_int_from_ticks(raw_row[1], S_bits)
        assert 0 <= t < M

        targets = rep_probe_targets(t)
        probe_counts: Dict[int, int] = {}
        for idx, z in enumerate(targets):
            if not cfg.use_repair_L1_no_zdiv:
                cz = decode_count(raw_row[2 + idx])
                if z is not None:
                    probe_counts[z] = cz
                else:
                    assert cz == 0
            else:
                tot = decode_count(raw_row[2 + idx])
                if z is not None:
                    probe_counts[z] = c_t if z == t else (tot - c_t)

        z_neg2t = (-2 * t) % M
        c_neg2t = probe_counts.get(z_neg2t, 0)
        half_sols = [z for z in targets[3:] if z is not None]

        if not distinct_indices:
            B_t = 1 if (c_neg2t > 0 or any(probe_counts.get(y, 0) > 0 for y in half_sols)) else 0
        else:
            ok_ttt = ((3 * t) % M == 0) and (c_t >= 3)
            ok_tty = (z_neg2t != t) and (c_t >= 2) and (c_neg2t >= 1)
            ok_tyy = any((y != t) and (probe_counts.get(y, 0) >= 2) for y in half_sols)
            B_t = 1 if (ok_ttt or ok_tty or ok_tyy) else 0

        cand_counts: Dict[int, int] = {}
        if c_neg2t > 0:
            cand_counts[t] = c_t
            cand_counts[z_neg2t] = c_neg2t
        for y in half_sols:
            cy = probe_counts.get(y, 0)
            if cy > 0:
                cand_counts[y] = cy
        L_t = sum(cand_counts.values())

        P_prefs = [decode_count(raw_row[8 + (l - 1)]) for l in range(1, B)]

        out = [0] * width
        out[0] = ONE
        out[1] = t << S_bits
        out[2] = (t * t) << S_bits
        pos = 3
        for l in range(1, B):
            pref = t >> (B - l)
            out[pos] = pref << S_bits
            out[pos + 1] = (pref * pref) << S_bits
            pos += 2
        for l in range(1, B):
            out[pos] = P_prefs[l - 1] << S_bits
            pos += 1
        out[pos] = c_t << S_bits
        out[pos + 1] = B_t << S_bits
        out[pos + 2] = L_t << S_bits
        pos += 3
        wy = (N + 1) // c_t
        out[pos] = wy << S_bits
        pos += 1
        for l in range(B):
            next_bit = (t >> (B - 1 - l)) & 1
            out[pos + l] = (wy if next_bit == 0 else 0) << S_bits
        return out

    blk1 = SparseBlockSpec("Layer1_Counts", num_heads, width, Q1, K1, V1, act1)

    # BLOCK 2
    Q2, K2, V2 = make_empty_mats()
    idx_P1 = 3 + 2 * (B - 1)
    idx_ct2 = idx_P1 + (B - 1)
    idx_Bt2 = idx_ct2 + 1
    idx_Lt2 = idx_ct2 + 2
    idx_wy2 = idx_ct2 + 3
    idx_wybit0 = idx_wy2 + 1

    V2[0][0] = [(idx_wy2, ONE)]
    V2[0][1] = [(idx_wybit0, ONE)]
    for l in range(1, B):
        u_p = 3 + 2 * (l - 1)
        place_QK(Q2, K2, l, *eq3_QK(0, u_p, u_p + 1, 0, u_p, u_p + 1))
        V2[l][2 * l] = [(idx_wy2, ONE)]
        V2[l][2 * l + 1] = [(idx_wybit0 + l, ONE)]

    place_QK(Q2, K2, B, *eq3_QK(0, 1, 2, 0, 1, 2))
    copy_src_2 = [1, idx_ct2, idx_Bt2, idx_Lt2] + [idx_P1 + (l - 1) for l in range(1, B)]
    for k_idx, src in enumerate(copy_src_2):
        V2[B][2 * B + k_idx] = [(src, ONE)]

    def act2(raw_row: List[int]) -> List[int]:
        t = nearest_int_from_ticks(raw_row[2 * B], S_bits)
        c_t = nearest_int_from_ticks(raw_row[2 * B + 1], S_bits)
        B_t = nearest_int_from_ticks(raw_row[2 * B + 2], S_bits)
        L_t = nearest_int_from_ticks(raw_row[2 * B + 3], S_bits)
        P_prefs = [N] + [nearest_int_from_ticks(raw_row[2 * B + 4 + (l - 1)], S_bits) for l in range(1, B)]

        M0 = nearest_int_from_ticks(raw_row[0] * N, S_bits)
        d = (M0 + N) // (N + 1)
        assert 1 <= d <= N

        rank = 0
        for l in range(B):
            if ((t >> (B - 1 - l)) & 1) == 1:
                Ml0 = nearest_int_from_ticks(raw_row[2 * l + 1] * P_prefs[l], S_bits)
                rank += (Ml0 + N) // (N + 1)
        assert 0 <= rank < d

        out = [0] * width
        out[0] = ONE
        out[1] = rank << S_bits
        out[2] = (rank * rank) << S_bits
        out[3] = t << S_bits
        out[4] = c_t << S_bits
        out[5] = d << S_bits
        out[6] = B_t << S_bits
        out[7] = L_t << S_bits
        out[8] = sec2_q_T[rank] << T_bits

        g_vals = [((N + 1) * dlog[(M + j - t) % p]) // c_t for j in range(N)]
        for b in range(K3):
            terms = [(N - j, (g_vals[j] >> b) & 1) for j in range(N)]
            out[9 + b] = floor_T_poly_invG(terms) << T_bits
        return out

    blk2 = SparseBlockSpec("Layer2_Rank", num_heads, width, Q2, K2, V2, act2)

    # BLOCK 3
    Q3, K3_mat, V3 = make_empty_mats()
    for b in range(K3):
        Q3[b][0] = [(8, -ONE)]
        K3_mat[b][0] = [(9 + b, ONE)]
        for h_slot in range(3):
            V3[b][3 * b + h_slot] = [(0, V_sec2_ticks[h_slot])]

    place_QK(Q3, K3_mat, K3, *eq3_QK(0, 1, 2, 0, 1, 2))
    for k_idx, src in enumerate([3, 4, 1, 5, 6, 7]):
        V3[K3][3 * K3 + k_idx] = [(src, ONE)]

    def decode_sec2_bit(y0: int, y1: int, y2: int, own_bit: int) -> int:
        res = [(C_sec2 - y) % N for y in (y0, y1, y2)]
        if res[0] == res[1] or res[0] == res[2]:
            rem = res[0]
        else:
            assert res[1] == res[2], f"No majority in 3 slots: {res}"
            rem = res[1]
        if rem != 0:
            return rem
        return N if own_bit == 1 else 0

    def act3(raw_row: List[int]) -> List[int]:
        t = nearest_int_from_ticks(raw_row[3 * K3], S_bits)
        c_t = nearest_int_from_ticks(raw_row[3 * K3 + 1], S_bits)
        rank = nearest_int_from_ticks(raw_row[3 * K3 + 2], S_bits)
        d = nearest_int_from_ticks(raw_row[3 * K3 + 3], S_bits)
        B_t = nearest_int_from_ticks(raw_row[3 * K3 + 4], S_bits)
        L_t = nearest_int_from_ticks(raw_row[3 * K3 + 5], S_bits)

        own_g = ((N + 1) * dlog[(M + rank - t) % p]) // c_t
        total_B = 0
        for b in range(K3):
            a_b = decode_sec2_bit(raw_row[3 * b], raw_row[3 * b + 1], raw_row[3 * b + 2], (own_g >> b) & 1)
            total_B += a_b << b
        sum_dlog = (total_B + N) // (N + 1)
        P_ri = pow_gen[sum_dlog % (p - 1)]

        out = [0] * width
        out[0] = ONE
        out[1] = rank << S_bits
        out[2] = (rank * rank) << S_bits
        out[3] = t << S_bits
        out[4] = c_t << S_bits
        out[5] = d << S_bits
        out[6] = B_t << S_bits
        out[7] = L_t << S_bits
        out[8] = P_ri << S_bits
        out[9] = sec2_q_T[rank] << T_bits

        Lam = lagrange_tables[d]
        ri = (M + rank) % p
        q_val = (P_ri - pow(ri, d, p)) % p
        g_vals = [
            (((N + 1) * ((Lam[rank][j] * q_val) % p)) // c_t) if j < d else 0
            for j in range(N)
        ]
        for b in range(K4):
            terms = [(N - j, (g_vals[j] >> b) & 1) for j in range(N)]
            out[10 + b] = floor_T_poly_invG(terms) << T_bits
        return out

    blk3 = SparseBlockSpec("Layer3_Eval", num_heads, width, Q3, K3_mat, V3, act3)

    # BLOCK 4
    Q4, K4_mat, V4 = make_empty_mats()
    for b in range(K4):
        Q4[b][0] = [(9, -ONE)]
        K4_mat[b][0] = [(10 + b, ONE)]
        for h_slot in range(3):
            V4[b][3 * b + h_slot] = [(0, V_sec2_ticks[h_slot])]

    place_QK(Q4, K4_mat, K4, *eq3_QK(0, 1, 2, 0, 1, 2))
    copy_src_4 = [3, 4, 1, 5, 6, 7] + ([8] if cfg.use_repair_L4_copy_P else [])
    for k_idx, src in enumerate(copy_src_4):
        V4[K4][3 * K4 + k_idx] = [(src, ONE)]

    def act4(raw_row: List[int]) -> List[int]:
        t = nearest_int_from_ticks(raw_row[3 * K4], S_bits)
        c_t = nearest_int_from_ticks(raw_row[3 * K4 + 1], S_bits)
        rank = nearest_int_from_ticks(raw_row[3 * K4 + 2], S_bits)
        d = nearest_int_from_ticks(raw_row[3 * K4 + 3], S_bits)
        B_t = nearest_int_from_ticks(raw_row[3 * K4 + 4], S_bits)
        L_t = nearest_int_from_ticks(raw_row[3 * K4 + 5], S_bits)
        if cfg.use_repair_L4_copy_P:
            P_ri = nearest_int_from_ticks(raw_row[3 * K4 + 6], S_bits)
            Lam = lagrange_tables[d]
            ri = (M + rank) % p
            q_val = (P_ri - pow(ri, d, p)) % p
            own_g = ((N + 1) * ((Lam[rank][rank] * q_val) % p)) // c_t
        else:
            own_g = 0

        total_B = 0
        for b in range(K4):
            a_b = decode_sec2_bit(raw_row[3 * b], raw_row[3 * b + 1], raw_row[3 * b + 2], (own_g >> b) & 1)
            total_B += a_b << b
        a_rank = ((total_B + N) // (N + 1)) % p

        out = [0] * width
        out[0] = ONE
        out[1] = rank << S_bits
        out[2] = (rank * rank) << S_bits
        out[3] = t << S_bits
        out[4] = c_t << S_bits
        out[5] = d << S_bits
        out[6] = B_t << S_bits
        out[7] = L_t << S_bits
        out[8] = a_rank << S_bits

        phases = phase_partition(d)
        for phi in range(5):
            base = 9 + 8 * phi
            comp_q = 0
            coeff_qs = [0, 0, 0]
            if phi < len(phases):
                probes, companions, holders = phases[phi]
                if rank in companions:
                    comp_q = probes[companions.index(rank)]
                if rank in holders:
                    non_pub = [j for j in holder_assigned_coeffs(d, holders, rank) if j < d]
                    for r_idx, j_val in enumerate(non_pub):
                        coeff_qs[r_idx] = j_val
            out[base] = comp_q << S_bits
            out[base + 1] = (comp_q * comp_q) << S_bits
            for r_idx in range(3):
                cq = coeff_qs[r_idx]
                out[base + 2 + 2 * r_idx] = cq << S_bits
                out[base + 2 + 2 * r_idx + 1] = (cq * cq) << S_bits
        return out

    blk4 = SparseBlockSpec("Layer4_Coeff", num_heads, width, Q4, K4_mat, V4, act4)

    # BLOCK 5
    Q5, K5, V5 = make_empty_mats()
    h_idx = 0
    for phi in range(5):
        base = 9 + 8 * phi
        place_QK(Q5, K5, h_idx, *eq3_QK(0, base, base + 1, 0, 1, 2))
        V5[h_idx][4 * phi] = [(3, ONE)]
        h_idx += 1
        for r_idx in range(3):
            place_QK(Q5, K5, h_idx, *eq3_QK(0, base + 2 + 2 * r_idx, base + 2 + 2 * r_idx + 1, 0, 1, 2))
            V5[h_idx][4 * phi + 1 + r_idx] = [(8, ONE)]
            h_idx += 1

    place_QK(Q5, K5, 20, *eq3_QK(0, 1, 2, 0, 1, 2))
    for k_idx, src in enumerate([3, 4, 1, 5, 6, 7]):
        V5[20][20 + k_idx] = [(src, ONE)]

    def act5(raw_row: List[int]) -> List[int]:
        t = nearest_int_from_ticks(raw_row[20], S_bits)
        c_t = nearest_int_from_ticks(raw_row[21], S_bits)
        rank = nearest_int_from_ticks(raw_row[22], S_bits)
        d = nearest_int_from_ticks(raw_row[23], S_bits)
        B_t = nearest_int_from_ticks(raw_row[24], S_bits)
        L_t = nearest_int_from_ticks(raw_row[25], S_bits)

        out = [0] * width
        out[0] = ONE
        out[1] = rank << S_bits
        out[2] = (rank * rank) << S_bits
        out[3] = d << S_bits
        out[4] = B_t << S_bits
        out[5] = L_t << S_bits

        if d >= 3:
            for w in range(3):
                s_half = (((w * M - t) % p) * inv2_p) % p
                terms = []
                pw = 1
                for deg in range(d + 1):
                    terms.append((12 * N + deg, (pw * inv_fact_p[deg]) % p))
                    pw = (pw * s_half) % p
                out[6 + w] = floor_T_poly_invG(terms) << T_bits

            phases = phase_partition(d)
            inv_ct = pow(c_t, p - 2, p)
            for phi in range(5):
                if phi >= len(phases):
                    out[9 + phi] = 0
                    continue
                probes, companions, holders = phases[phi]
                terms = []
                if rank in probes:
                    neg_t = (-t) % p
                    pw = 1
                    for deg in range(d + 1):
                        terms.append((12 * N + deg, (pw * inv_fact_p[deg] * inv_ct) % p))
                        pw = (pw * neg_t) % p
                    terms.append((27 * N, 1))
                elif rank in companions:
                    u_label = nearest_int_from_ticks(raw_row[4 * phi], S_bits)
                    neg_u = (-u_label) % p
                    pw = 1
                    for deg in range(d + 1):
                        terms.append((12 * N + deg, (-pw * inv_fact_p[deg] * inv_ct) % p))
                        pw = (pw * neg_u) % p
                else:
                    assigned = holder_assigned_coeffs(d, holders, rank)
                    non_pub = [j for j in assigned if j < d]
                    fetched = {
                        j: nearest_int_from_ticks(raw_row[4 * phi + 1 + r_idx], S_bits)
                        for r_idx, j in enumerate(non_pub)
                    }
                    for j in assigned:
                        aj = 1 if j == d else fetched[j]
                        shift = (N - j) if cfg.use_repair_B_fixed_D else (d - j)
                        terms.append((18 * N + shift, (fact_p[j] * aj * inv_ct) % p))
                    terms.append((24 * N, 1))
                    terms.append((27 * N, 1))
                out[9 + phi] = floor_T_poly_invG(terms) << T_bits

        if not cfg.use_repair_B_fixed_D:
            Cp_d, Cm_d = C_pm_for_D(54 * N + d)
            out[14] = Cp_d
            out[15] = Cm_d

        return out

    blk5 = SparseBlockSpec("Layer5_Place", num_heads, width, Q5, K5, V5, act5)

    # BLOCK 6
    Q6, K6, V6 = make_empty_mats()
    for phi in range(5):
        for w in range(3):
            h = 3 * phi + w
            Q6[h][0] = [(6 + w, -ONE)]
            K6[h][0] = [(9 + phi, ONE)]
            if cfg.use_repair_B_fixed_D:
                V6[h][2 * h] = [(0, C_plus_fixed)]
                V6[h][2 * h + 1] = [(0, C_minus_fixed)]
            else:
                V6[h][2 * h] = [(14, ONE)]
                V6[h][2 * h + 1] = [(15, ONE)]

    place_QK(Q6, K6, 15, *eq3_QK(0, 1, 2, 0, 1, 2))
    for k_idx, src in enumerate([3, 4, 5]):
        V6[15][30 + k_idx] = [(src, ONE)]

    def act6(raw_row: List[int]) -> List[int]:
        d = nearest_int_from_ticks(raw_row[30], S_bits)
        B_t = nearest_int_from_ticks(raw_row[31], S_bits)
        L_t = nearest_int_from_ticks(raw_row[32], S_bits)
        if d <= 2:
            ans = B_t
        else:
            Cp, Cm = (C_plus_fixed, C_minus_fixed) if cfg.use_repair_B_fixed_D else C_pm_for_D(54 * N + d)
            A_t = 0
            num_phases = len(phase_partition(d))
            for phi in range(5):
                for w in range(3):
                    h = 3 * phi + w
                    Yp = raw_row[2 * h]
                    Ym = raw_row[2 * h + 1]
                    assert Cp - N <= Yp <= Cp, f"Yp out of [Cp-N, Cp]: diff={Yp - Cp}"
                    assert Cm - N <= Ym <= Cm, f"Ym out of [Cm-N, Cm]: diff={Ym - Cm}"
                    diff = (Yp - Cp) - (Ym - Cm)
                    if phi >= num_phases:
                        assert diff == 0
                    else:
                        assert 0 <= diff <= N
                        A_t += diff
            ans = 1 if (B_t == 1 or A_t > L_t) else 0
        out = [0] * width
        out[0] = ans << S_bits
        return out

    blk6 = SparseBlockSpec("Layer6_Query", num_heads, width, Q6, K6, V6, act6)

    def read(final_row: List[int]) -> int:
        return nearest_int_from_ticks(final_row[0], S_bits)

    return [blk1, blk2, blk3, blk4, blk5, blk6], embed, read


# ============================================================================
# 5. Adversarial Refutation & Standalone Mathematical Identity Tests
# ============================================================================

def test_refutation_1_dynamic_D():
    N = 4
    cfg = make_tight_valid_params(N, use_repair_B_fixed_D=False)
    Cp3 = (2 * (N ** 3) * (cfg.G ** (54 * N + 3))) // cfg.p
    Cp4 = (2 * (N ** 3) * (cfg.G ** (54 * N + 4))) // cfg.p
    assert Cp3 != Cp4 and Cp4 // Cp3 == cfg.G

    M, p = cfg.M, cfg.p
    x = [1, 2, 253, 10]
    U = sorted(set(x))
    d = len(U)
    poly = [1]
    for u in U:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] = (nxt[i] - c * u) % p
            nxt[i + 1] = (nxt[i + 1] + c) % p
        poly = nxt
    t, w, y = 1, 1, 2
    s = (w * M - t) % p
    inv_f = [pow(math.factorial(k), p - 2, p) for k in range(d + 1)]
    E_sy = [(pow(s - y, k, p) * inv_f[k]) % p for k in range(d + 1)]
    H_orig = [0] * (d + 1)
    for j in range(d + 1):
        H_orig[d - j] = (math.factorial(j) * poly[j]) % p
    coeff_d = sum(E_sy[k] * H_orig[d - k] for k in range(d + 1)) % p
    coeff_3 = sum(E_sy[k] * H_orig[3 - k] for k in range(4)) % p
    assert coeff_d == 0 and coeff_3 != 0
    H_rep = [0] * (N + 1)
    for j in range(d + 1):
        H_rep[N - j] = (math.factorial(j) * poly[j]) % p
    coeff_N = sum(E_sy[k] * H_rep[N - k] for k in range(d + 1)) % p
    assert coeff_N == 0
    print(f"[PASS] Refutation 1 verified: D=54N+d varies by factor G ({cfg.G.bit_length()}b); "
          f"fixed D=54N+3 gives coeff={coeff_3}!=0 at root (true coeff_d={coeff_d}); "
          f"Repair B (D=55N) gives exact coeff_N={coeff_N}.")


def test_refutation_2_L4_missing_copy():
    N = 3
    cfg_buggy = make_tight_valid_params(N, use_repair_B_fixed_D=True, use_repair_L4_copy_P=False)
    cfg_fixed = make_tight_valid_params(N, use_repair_B_fixed_D=True, use_repair_L4_copy_P=True)
    cache = ExactExpCache(cfg_buggy.S_bits)
    blks_bug, emb_bug, read_bug = build_six_layer_model(cfg_buggy, distinct_indices=True)
    blks_fix, emb_fix, read_fix = build_six_layer_model(cfg_fixed, distinct_indices=True)

    x = [1, 2, 78]
    gt = match3_ground_truth(x, cfg_buggy.M, distinct_indices=True)
    out_bug = run_posfree_model(blks_bug, emb_bug, read_bug, x, cfg_buggy.S_bits, cache)
    out_fix = run_posfree_model(blks_fix, emb_fix, read_fix, x, cfg_fixed.S_bits, cache)
    assert gt == [1, 1, 1] and out_bug != gt and out_fix == gt
    print(f"[PASS] Refutation 2 verified on x={x}: GT={gt}, without L4 P(r_j) copy={out_bug} (WRONG), "
          f"with L4 P(r_j) copy={out_fix} (EXACT).")


def test_refutation_3_L1_zero_div_and_repair():
    N = 3
    x = [1, 4, 76]
    cfg_orig = make_tight_valid_params(N, use_repair_L1_no_zdiv=False)
    cfg_noz = make_tight_valid_params(N, use_repair_L1_no_zdiv=True)
    cache = ExactExpCache(cfg_orig.S_bits)

    blks_o, emb_o, read_o = build_six_layer_model(cfg_orig, distinct_indices=True)
    st_o = TraceStats(cfg_orig.S_bits, set(), [set() for _ in range(7)])
    out_o = run_posfree_model(blks_o, emb_o, read_o, x, cfg_orig.S_bits, cache, st_o)

    blks_n, emb_n, read_n = build_six_layer_model(cfg_noz, distinct_indices=True)
    st_n = TraceStats(cfg_noz.S_bits, set(), [set() for _ in range(7)])
    out_n = run_posfree_model(blks_n, emb_n, read_n, x, cfg_noz.S_bits, cache, st_n)

    gt = match3_ground_truth(x, cfg_orig.M, distinct_indices=True)
    assert out_o == gt and out_n == gt
    assert st_o.zero_div_events > 0 and st_n.zero_div_events == 0
    print(f"[PASS] Refutation 3 verified on x={x}: original L1 has {st_o.zero_div_events} Z=0 events "
          f"(Lean 0/0=0); 5-dim repair has {st_n.zero_div_events} Z=0 events, same exact output {out_n}.")


def test_exact_identities_and_error_bounds():
    for N in range(3, 18):
        Nf = math.factorial(N)
        S_bits = (2 * Nf).bit_length() + 1
        S = 1 << S_bits
        for c in range(1, N + 1):
            q = S // c
            ticks = c * ((q * (Nf - 1)) // S)
            assert ticks == Nf - c and ticks > 0

    for N in range(3, 65):
        S_bits = N.bit_length()
        S = 1 << S_bits
        assert S > N
        for c in range(0, N + 1):
            y1, y2 = (0, 0) if c == 0 else (c * (S // c), c * (((S // c) * (S - 1)) // S))
            assert y1 - y2 == c

    for N in (3, 4, 5, 6):
        M = N ** 4
        p = first_prime_in_range(4 * M, 8 * M)
        hist = {
            3: [(0, 1), (1, 1), (80, 1)],
            4: [(1, 2), (2, 1), (253, 1)],
            5: [(0, 1), (10, 2), (615, 1), (5, 1)],
            6: [(432, 2), (1080, 1), (1, 1), (2, 1), (1293, 1)],
        }[N]
        U = [y for y, _ in hist]
        c_map = dict(hist)
        d = len(U)
        P_coeffs = [1]
        for y in U:
            nxt = [0] * (len(P_coeffs) + 1)
            for i, a in enumerate(P_coeffs):
                nxt[i] = (nxt[i] - a * y) % p
                nxt[i + 1] = (nxt[i + 1] + a) % p
            P_coeffs = nxt
        fact_p = [math.factorial(k) % p for k in range(d + 1)]
        inv_fact_p = [pow(f, p - 2, p) for f in fact_p]
        inv2 = pow(2, p - 2, p)
        phases = phase_partition(d)

        for use_fixed_D in (False, True):
            D = (55 * N) if use_fixed_D else (54 * N + d)
            for t in U:
                for w in range(3):
                    s = (w * M - t) % p
                    s_half = (s * inv2) % p
                    Qt = {12 * N + k: (pow(s_half, k, p) * inv_fact_p[k]) % p for k in range(d + 1)}
                    for probes, companions, holders in phases:
                        u_polys: Dict[int, Dict[int, int]] = {}
                        b_plus, b_minus = {}, {}
                        for r_idx, y in enumerate(U):
                            inv_c = pow(c_map[y], p - 2, p)
                            ky: Dict[int, int] = {}
                            if r_idx in probes:
                                bp, bm = 0, 1
                                for k in range(d + 1):
                                    ky[12 * N + k] = (pow(-y, k, p) * inv_fact_p[k] * inv_c) % p
                            elif r_idx in companions:
                                bp, bm = 0, 0
                                u_y = U[probes[companions.index(r_idx)]]
                                for k in range(d + 1):
                                    ky[12 * N + k] = (-pow(-u_y, k, p) * inv_fact_p[k] * inv_c) % p
                            else:
                                bp, bm = 1, 1
                                for j in holder_assigned_coeffs(d, holders, r_idx):
                                    sh = (N - j) if use_fixed_D else (d - j)
                                    ky[18 * N + sh] = (fact_p[j] * P_coeffs[j] * inv_c) % p
                            if bp:
                                ky[24 * N] = 1
                            if bm:
                                ky[27 * N] = 1
                            b_plus[y], b_minus[y] = bp, bm
                            uy: Dict[int, int] = {}
                            for d1, v1 in Qt.items():
                                if v1:
                                    for d2, v2 in ky.items():
                                        if v2:
                                            uy[d1 + d2] = uy.get(d1 + d2, 0) + v1 * v2
                            u_polys[y] = uy

                        F1: Dict[int, int] = {}
                        for y in U:
                            cy = c_map[y]
                            for deg, val in u_polys[y].items():
                                F1[deg] = F1.get(deg, 0) + cy * val

                        def coeff_prod(A: Dict[int, int], B: Dict[int, int], target: int) -> int:
                            return sum(va * B[target - da] for da, va in A.items() if (target - da) in B)

                        F1_sq_D = coeff_prod(F1, F1, D)
                        assert F1_sq_D % p == 0
                        assert sum(c_map[y] * coeff_prod(u_polys[y], u_polys[y], D) for y in U) == 0

                        m_plus = sum(c_map[y] * b_plus[y] for y in U)
                        m_minus = sum(c_map[y] * b_minus[y] for y in U)
                        assert 0 < m_plus < N and 0 < m_minus < N

                        vy_map = {}
                        for r_idx, y in enumerate(U):
                            assert coeff_prod(u_polys[y], u_polys[y], D) == 0
                            vy = -2 * N * coeff_prod(u_polys[y], F1, D) + 2 * F1_sq_D
                            vy_map[y] = vy
                            if r_idx in probes:
                                P_val = sum(P_coeffs[j] * pow(s - y, j, p) for j in range(d + 1)) % p
                                ry = (P_val * pow(c_map[y], p - 2, p)) % p
                            elif r_idx in companions:
                                u_y = U[probes[companions.index(r_idx)]]
                                P_val = sum(P_coeffs[j] * pow(s - u_y, j, p) for j in range(d + 1)) % p
                                ry = (-P_val * pow(c_map[y], p - 2, p)) % p
                            else:
                                ry = 0
                            assert (vy + 2 * N * ry) % p == 0
                            assert -2 * (N ** 2) * u_polys[y].get(36 * N, 0) + 2 * N * F1.get(36 * N, 0) == 2 * N * (m_plus - N * b_plus[y])
                            assert -2 * (N ** 2) * u_polys[y].get(39 * N, 0) + 2 * N * F1.get(39 * N, 0) == 2 * N * (m_minus - N * b_minus[y])
                        assert sum(c_map[y] * vy_map[y] for y in U) == 0

                        for r_idx, y in enumerate(U):
                            vy = vy_map[y]
                            for sgn in (-1, 1):
                                e_val = Fraction(sgn, 9 * p * N)
                                fp = math.floor(Fraction(vy, p) + Fraction(m_plus - N * b_plus[y], 4 * p * N) + e_val)
                                fm = math.floor(Fraction(vy, p) + Fraction(m_minus - N * b_minus[y], 4 * p * N) + e_val)
                                if r_idx in probes:
                                    P_zero = 1 if (sum(P_coeffs[j] * pow(s - y, j, p) for j in range(d + 1)) % p == 0) else 0
                                    assert fp - fm == P_zero
                                else:
                                    assert fp - fm == 0

    for N in (3, 4, 5, 6, 8, 10, 20, 50, 100):
        M = N ** 4
        p = first_prime_in_range(4 * M, 8 * M)
        G = (1 << 40) * (N ** 12) * (p ** 8)
        rhs = G ** (80 * N)
        L = (rhs.bit_length() + 95) // 96
        while (1 << (96 * L)) < rhs:
            L += 1
        T = 1 << (96 * L)
        S = T * T
        assert S > 2 * math.factorial(N) and S > 4 * (N ** 2) * (N + 1)
        u2 = Fraction(N, G ** (4 * N))
        C2 = N * (G ** (5 * N))
        assert Fraction(2 * N, G) + 40 * (G ** (5 * N)) * (u2 ** 2) + 8 * u2 / N + Fraction(20 * (C2 + 2), T) < Fraction(1, 4 * N)
        U0 = 8 * (N ** 2) * (p ** 2)
        u4 = Fraction(U0, G ** (24 * N))
        assert Fraction(28 * (N ** 2) * ((1 + U0) ** 2), G) + 300 * (N ** 2) * (G ** (55 * N)) * (u4 ** 3) + Fraction(80 * (N ** 3) * (G ** (55 * N)), T) < Fraction(1, 8 * p * N)
        assert 4 * (N ** 3) * (G ** (55 * N)) * N < S

    print("[PASS] All Section 1-6 algebraic identities, 2-slot O(log N)-bit count, and Section 6 error bounds verified exactly.")


# ============================================================================
# 6. Full End-to-End 6-Layer Exact Execution Suites
# ============================================================================

def run_suite(
    label: str,
    cfg: PolyModelParams,
    cases: List[Tuple[str, List[int]]],
    check_both_variants: bool = True,
    collect_trace: bool = False,
) -> Optional[TraceStats]:
    t0 = time.time()
    exp_cache = ExactExpCache(cfg.S_bits)
    variants = [False, True] if check_both_variants else [True]
    stats_out = None
    for distinct in variants:
        blks, emb, rd = build_six_layer_model(cfg, distinct_indices=distinct)
        stats = TraceStats(cfg.S_bits, set(), [set() for _ in range(7)]) if (collect_trace and distinct) else None
        for cname, x in cases:
            assert len(x) == cfg.N
            gt = match3_ground_truth(x, cfg.M, distinct_indices=distinct)
            got = run_posfree_model(blks, emb, rd, x, cfg.S_bits, exp_cache, stats)
            assert got == gt, (
                f"MISMATCH in {label} ({'distinct' if distinct else 'reuse'}) case={cname} x={x}: "
                f"got={got}, expected={gt}"
            )
        if stats is not None:
            stats_out = stats
    dt = time.time() - t0
    print(f"[PASS] {label}: {len(cases)} adversarial inputs x {len(variants)} variants "
          f"(N={cfg.N}, M={cfg.M}, p={cfg.p}, S_bits={cfg.S_bits}) verified in {dt:.2f}s.")
    return stats_out


def test_blocking_tradeoff():
    N, B_blocks, R = 6, 2, 3
    M = N ** 4
    p = first_prime_in_range(4 * M, 8 * M)
    U0 = 8 * (N ** 2) * (p ** 2)
    unit = 8 * p * (N ** 2)
    G = ((24 * 28 * (N ** 3) * ((1 + U0) ** 2) * 16 + unit - 1) // unit) * unit
    D, D_plus, D_minus = 55 * R, 36 * R, 39 * R
    rhs = 24 * p * N * 80 * (N ** 3) * (G ** D)
    L = (rhs.bit_length() + 95) // 96
    while (1 << (96 * L)) < rhs:
        L += 1
    T_bits, S_bits = 96 * L, 192 * L
    cache = ExactExpCache(S_bits)

    rhs_full = 24 * p * N * 80 * (N ** 3) * (G ** (55 * N))
    L_full = (rhs_full.bit_length() + 95) // 96
    while (1 << (96 * L_full)) < rhs_full:
        L_full += 1
    S_bits_full = 192 * L_full

    fact_p = [math.factorial(k) % p for k in range(R + 1)]
    inv_fact_p = [pow(f, p - 2, p) for f in fact_p]
    inv2 = pow(2, p - 2, p)

    def floor_T_invG(terms):
        nz = [(d, c) for d, c in terms if c != 0]
        if not nz:
            return 0
        md = max(d for d, _ in nz)
        return (sum(c * (G ** (md - d)) for d, c in nz) << T_bits) // (G ** md)

    Cp = (2 * (N ** 3) * (G ** D)) // p + (2 * (N ** 3) * (G ** D_plus)) // (8 * p * (N ** 2))
    Cm = (2 * (N ** 3) * (G ** D)) // p + (2 * (N ** 3) * (G ** D_minus)) // (8 * p * (N ** 2))

    test_xs = [
        [1, 2, 1293, 10, 20, 1266],
        [0, 100, 1196, 432, 864, 1080],
        [5, 11, 23, 47, 99, 201],
    ]
    for x in test_xs:
        U = sorted(set(x))
        c_map = {y: x.count(y) for y in U}
        d = len(U)
        block_polys = []
        for Ub in (U[0:3], U[3:6]):
            poly = [1]
            for y in Ub:
                nxt = [0] * (len(poly) + 1)
                for i, a in enumerate(poly):
                    nxt[i] = (nxt[i] - a * y) % p
                    nxt[i + 1] = (nxt[i + 1] + a) % p
                poly = nxt
            block_polys.append(poly)
        phases = phase_partition(d)
        for t in U:
            A_t = 0
            for poly in block_polys:
                for w in range(3):
                    s_half = (((w * M - t) % p) * inv2) % p
                    q_T = floor_T_invG([(12 * R + k, (pow(s_half, k, p) * inv_fact_p[k]) % p) for k in range(R + 1)])
                    for probes, companions, holders in phases:
                        k_T_by_row = []
                        for r_idx, y in enumerate(U):
                            inv_c = pow(c_map[y], p - 2, p)
                            terms = []
                            if r_idx in probes:
                                neg_y = (-y) % p
                                for k in range(R + 1):
                                    terms.append((12 * R + k, (pow(neg_y, k, p) * inv_fact_p[k] * inv_c) % p))
                                terms.append((27 * R, 1))
                            elif r_idx in companions:
                                u_y = U[probes[companions.index(r_idx)]]
                                neg_u = (-u_y) % p
                                for k in range(R + 1):
                                    terms.append((12 * R + k, (-pow(neg_u, k, p) * inv_fact_p[k] * inv_c) % p))
                            else:
                                pos = holders.index(r_idx)
                                for j in range(pos, R + 1, len(holders)):
                                    terms.append((18 * R + (R - j), (fact_p[j] * poly[j] * inv_c) % p))
                                terms.append((24 * R, 1))
                                terms.append((27 * R, 1))
                            k_T = floor_T_invG(terms)
                            k_T_by_row.extend([k_T] * c_map[y])
                        scores = [-(q_T * kt) for kt in k_T_by_row]
                        A_w = full_head_weights(scores, S_bits, cache)
                        Yp = full_head_ticks_from_weights(A_w, [Cp] * N, S_bits)
                        Ym = full_head_ticks_from_weights(A_w, [Cm] * N, S_bits)
                        A_t += (Yp - Cp) - (Ym - Cm)
            assert A_t == sum(c_map[y] for y in U if (-t - y) % M in c_map)

    print(f"[PASS] Blocking trade-off verified (N=6, B=2, R=3): S_bits dropped from {S_bits_full} "
          f"to {S_bits} ({S_bits / S_bits_full:.2f}x) with 100% exact partner counts.")


def main():
    print("=== Independent Adversarial Audit of sprint/DeepUpper/polynomial.md ===\n")
    test_refutation_1_dynamic_D()
    test_refutation_2_L4_missing_copy()
    test_refutation_3_L1_zero_div_and_repair()
    test_exact_identities_and_error_bounds()

    cfg3_lit = make_literal_params(3, use_repair_B_fixed_D=True, use_repair_L4_copy_P=True)
    cases3 = [
        ("d=1_hit_0", [0, 0, 0]),
        ("d=1_hit_27", [27, 27, 27]),
        ("d=1_miss", [1, 1, 1]),
        ("d=2_rep_tty", [10, 10, 61]),
        ("d=2_rep_tyy", [61, 10, 10]),
        ("d=2_miss", [1, 1, 2]),
        ("d=3_w1_hit", [1, 2, 78]),
        ("d=3_w2_hit", [50, 60, 52]),
        ("d=3_w0_mixed", [0, 40, 41]),
        ("d=3_near_miss", [1, 2, 77]),
        ("d=3_rep_and_dist", [0, 27, 54]),
        ("d=3_permuted", [78, 1, 2]),
    ]
    st3 = run_suite("N=3 LITERAL params (Repair B)", cfg3_lit, cases3, check_both_variants=True, collect_trace=True)
    assert st3 is not None
    print(f"       TraceWords.Fits (N=3, 12 cases): |A|={len(st3.alphabet)}, "
          f"per-layer={[len(s) for s in st3.per_layer_alphabet]}, "
          f"max_score_ticks={st3.max_score_ticks} (<=0), "
          f"max_word_bits={st3.max_abs_ticks.bit_length()} vs S_bits={cfg3_lit.S_bits}.")

    cfg3_repA = make_literal_params(3, use_repair_B_fixed_D=False, use_repair_L4_copy_P=True)
    run_suite("N=3 LITERAL params (Repair A)", cfg3_repA, cases3[:5], check_both_variants=True)

    cfg4_lit = make_literal_params(4, use_repair_B_fixed_D=True, use_repair_L4_copy_P=True)
    cases4 = [
        ("d=1_zero", [0, 0, 0, 0]),
        ("d=2_even_dual_y", [0, 128, 128, 1]),
        ("d=3_mult_211_hit", [10, 10, 20, 226]),
        ("d=3_mult_211_rep_only", [10, 10, 236, 5]),
        ("d=4_w2_hit", [200, 150, 162, 7]),
        ("d=4_near_miss", [200, 150, 161, 7]),
        ("d=4_even_2y_both", [100, 78, 206, 206]),
    ]
    run_suite("N=4 LITERAL params (even M=256)", cfg4_lit, cases4, check_both_variants=True)

    cfg5 = make_tight_valid_params(5, use_repair_B_fixed_D=True, use_repair_L4_copy_P=True)
    cases5 = [
        ("d=5_max_phases_hit", [1, 2, 622, 10, 20]),
        ("d=5_max_phases_w2", [400, 500, 350, 11, 22]),
        ("d=5_max_phases_miss", [1, 2, 621, 10, 20]),
        ("d=4_mult_2111", [100, 100, 425, 3, 7]),
        ("d=3_mult_311", [5, 5, 5, 10, 610]),
    ]
    run_suite("N=5 valid params (d=5 max 5 phases)", cfg5, cases5, check_both_variants=True)

    cfg6 = make_tight_valid_params(6, use_repair_B_fixed_D=True, use_repair_L4_copy_P=True)
    cases6 = [
        ("d=3_dedup_t432_rep_only", [432, 432, 1080, 1080, 7, 7]),
        ("d=4_dedup_t432_plus_dist", [432, 432, 1080, 1, 863, 7]),
        ("d=6_max_4_coeffs_hit", [1, 2, 1293, 100, 200, 996]),
        ("d=6_max_4_coeffs_miss", [1, 3, 10, 40, 150, 500]),
        ("d=6_all_wraps", [0, 0, 1, 1295, 700, 1192]),
    ]
    run_suite("N=6 valid params (M=1296 div by 2&3, d=6)", cfg6, cases6, check_both_variants=True)

    cfg7 = make_tight_valid_params(7, use_repair_B_fixed_D=True, use_repair_L4_copy_P=True)
    cases7 = [
        ("d=7_partial_last_phase_hit", [1, 2, 5, 10, 20, 50, 2350]),
        ("d=7_partial_last_phase_miss", [1, 2, 5, 10, 20, 50, 2349]),
    ]
    run_suite("N=7 valid params (d=7 partial phase b=1)", cfg7, cases7, check_both_variants=True)

    cfg5_lit = make_literal_params(5, use_repair_B_fixed_D=True, use_repair_L4_copy_P=True)
    run_suite("N=5 LITERAL params spot check", cfg5_lit, [cases5[0]], check_both_variants=False)

    test_blocking_tradeoff()
    print("\n=== ALL AUDIT TESTS PASSED ===")


if __name__ == "__main__":
    main()
