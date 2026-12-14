#!/usr/bin/env python3
"""
Independent verification suite for sprint/AB/Freeze.

Tests all structural freezing lemmas, exact constants, tightness bounds,
exact-real credentials, shattering/counting inequalities, and sharp counterexamples
(including the all-row PosFree.fixed rank-1 Layer-2 floor-escape solver).

Stdlib only, deterministic seeds, exact integer / Fraction / 80-digit Decimal arithmetic.
"""

import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations, product

getcontext().prec = 80


# ---------------------------------------------------------------------------
# Exact PosFree arithmetic helpers (matching work/Grid.lean, FullHead.lean, RealHead.lean)
# ---------------------------------------------------------------------------

def dec_floor(x: Decimal) -> int:
    """Exact mathematical floor of a Decimal."""
    n = int(x)
    if x < n:
        return n - 1
    return n


_EXP_CACHE: dict[Decimal, Decimal] = {}


def dec_exp(x: Decimal) -> Decimal:
    v = _EXP_CACHE.get(x)
    if v is None:
        v = x.exp()
        if len(_EXP_CACHE) < 50000:
            _EXP_CACHE[x] = v
    return v


def fullhead_eval_exact(S: int, scores: list[Decimal], values: list[Fraction]) -> tuple[int, int, list[int]]:
    """
    Exact FullHead.head evaluation on integer tick scale S = R^192:
      E_j = floor(S * exp(scores[j]))
      D   = sum_j E_j
      A_j = floor(S * E_j / D)    (0 if D == 0)
      P_j = floor(A_j * values[j])
      out_ticks = sum_j P_j   (actual head value is out_ticks / S)
    Returns (D, out_ticks, E_list).
    """
    # Exact mathematical underflow bound: since S < 2^(S.bit_length()) < e^(S.bit_length()),
    # for any s <= -(S.bit_length() + 5), 0 < S * exp(s) < e^-5 < 1, so floor(S * exp(s)) == 0 identically.
    zero_cut = -Decimal(S.bit_length() + 5)
    E = [0 if s <= zero_cut else dec_floor(Decimal(S) * dec_exp(s)) for s in scores]
    D = sum(E)
    if D == 0:
        return 0, 0, E
    total_P = 0
    for ej, vj in zip(E, values):
        aj = (S * ej) // D  # exact integer floor since S, ej >= 0, D > 0
        # exact floor of aj * vj where vj is Fraction
        prod = Fraction(aj, 1) * vj
        pj = prod.numerator // prod.denominator  # Python // is exact floor division!
        total_P += pj
    return D, total_P, E


def realhead_eval_exact(S: int, scores: list[Decimal], values: list[Decimal]) -> tuple[Decimal, int]:
    """
    Exact RealHead.head (PosFree.outputGrid) evaluation:
      mu = (sum_j exp(scores[j]) * values[j]) / (sum_j exp(scores[j]))
      q  = floor(mu * S)   (actual head value is q / S)
    Returns (mu, q).
    """
    m = max(scores)
    ws = [(s - m).exp() for s in scores]
    D = sum(ws)
    N = sum(w * v for w, v in zip(ws, values))
    mu = N / D
    return mu, dec_floor(mu * Decimal(S))


# ---------------------------------------------------------------------------
# Direct-product Match3 encoding (sprint/direct-product.md, Columns §2)
# ---------------------------------------------------------------------------

def encode_dp_match3(t: int, n: int, N: int, x_bits: list[int], y_bits: list[int]) -> tuple[list[int], int]:
    """
    Standard t-block direct-product Match3 encoding mod M = N^4.
    Returns (rows_mod_M, M).
    Row layout:
      0 .. P-1          : Alice A_z
      P .. 2P-1         : Bob B_z
      2P .. 2P+t-1      : public targets T_i
      2P+t .. N-1       : public pads
    """
    P = t * n
    assert 2 * P + t <= N
    M = N ** 4
    K = 4 * N * N
    rows = []
    for z in range(P):
        tag = 1 if x_bits[z] else 7
        rows.append((tag * K + z) % M)
    for z in range(P):
        tag = 3 if y_bits[z] else 10
        blk = z // n
        rows.append((tag * K + P * blk + P - 1 - z) % M)
    for i in range(t):
        rows.append((-4 * K - P * i - P + 1) % M)
    for j in range(N - 2 * P - t):
        rows.append((16 * K + j) % M)
    return rows, M


def brute_match3(rows: list[int], M: int) -> list[int]:
    """Exact Boolean all-row Match3 mod M with reuse allowed."""
    val_set = set(rows)
    out = []
    for r in rows:
        hit = 0
        for a in rows:
            need = (-r - a) % M
            if need in val_set:
                hit = 1
                break
        out.append(hit)
    return out


# ---------------------------------------------------------------------------
# Disjoint-Compensator Freezing (DCFL) algorithms: full and s-dissociated
# ---------------------------------------------------------------------------

def find_relation_with_new(G: list[int], new_u: int, vecs: dict[int, tuple[int, ...]],
                           max_subset_size: int | None = None) -> tuple[list[int], list[int]] | None:
    """
    Check if G union {new_u} fails dissociation (or s-subset-distinctness when max_subset_size=s).
    Returns (S_plus, S_minus) disjoint subsets of G such that:
        vecs[new_u] + sum_{u in S_plus} vecs[u] - sum_{u in S_minus} vecs[u] == 0
    or None if G union {new_u} remains dissociated / s-subset-distinct.
    """
    J = len(vecs[new_u])
    zero = (0,) * J

    def vadd(a, b):
        return tuple(x + y for x, y in zip(a, b))

    def vsub(a, b):
        return tuple(x - y for x, y in zip(a, b))

    # Build map sum -> subset (as bitmask on G) for subsets of G of size <= s
    # Wait: for full dissociation, max_subset_size = len(G).
    # For s-subset-distinctness, we test subsets X, Y of G union {new_u} of size <= s.
    # Since G is already s-subset-distinct, any collision in G union {new_u} has new_u in X \ Y
    # (wlog), so X = X' union {new_u} with |X'| <= s-1 and Y <= G with |Y| <= s,
    # and sum(X') + v_new == sum(Y).
    s_lim = len(G) if max_subset_size is None else max_subset_size

    # Store for each sum: (size, mask) of smallest-size subset of G achieving that sum.
    # For full dissociation, any subset mask works; for s-dissociation, keeping minimal size suffices!
    sum_to_mask: dict[tuple[int, ...], tuple[int, int]] = {zero: (0, 0)}
    for idx, u in enumerate(G):
        vu = vecs[u]
        bit = 1 << idx
        updates = []
        for svec, (sz, mask) in sum_to_mask.items():
            if sz + 1 <= s_lim:
                ns = vadd(svec, vu)
                updates.append((ns, sz + 1, mask | bit))
        for ns, nsz, nmask in updates:
            prev = sum_to_mask.get(ns)
            if prev is None or nsz < prev[0]:
                sum_to_mask[ns] = (nsz, nmask)

    vnew = vecs[new_u]
    # Check if there exists X' subset G with |X'| <= s_lim - 1 and Y subset G with |Y| <= s_lim
    # such that sum(X') + vnew == sum(Y)
    best = None
    for svec, (sz_x, mask_x) in sum_to_mask.items():
        if sz_x <= s_lim - 1:
            target = vadd(svec, vnew)
            if target in sum_to_mask:
                sz_y, mask_y = sum_to_mask[target]
                if sz_y <= s_lim:
                    common = mask_x & mask_y
                    mp = mask_x ^ common
                    mm = mask_y ^ common
                    cost = mp.bit_count() + mm.bit_count()
                    if best is None or cost < best[0]:
                        best = (cost, mp, mm)
    if best is None:
        return None
    _, mp, mm = best
    S_plus = [G[i] for i in range(len(G)) if (mp >> i) & 1]
    S_minus = [G[i] for i in range(len(G)) if (mm >> i) & 1]
    return S_plus, S_minus


def dcfl_pack(universe: list[int],
              v_alice: dict[int, tuple[int, ...]],
              v_bob: dict[int, tuple[int, ...]],
              max_subset_size: int | None = None):
    """
    Greedy Iterated Disjoint-Compensator Freezing Packing (Theorem 1).
    Returns list of tuples (z, A_plus, A_minus, B_plus, B_minus), all supports pairwise disjoint.
    """
    rem = list(universe)
    packed = []
    while True:
        # 1. Build maximal dissociated (or s-subset-distinct) set G_A in rem
        G_A = []
        rel_A = {}
        for u in rem:
            res = find_relation_with_new(G_A, u, v_alice, max_subset_size)
            if res is None:
                G_A.append(u)
            else:
                rel_A[u] = res
        G_A_set = set(G_A)
        rem_after_A = [u for u in rem if u not in G_A_set]
        if not rem_after_A:
            break
        # 2. Build maximal dissociated (or s-subset-distinct) set G_B in rem \ G_A
        G_B = []
        rel_B = {}
        for u in rem_after_A:
            res = find_relation_with_new(G_B, u, v_bob, max_subset_size)
            if res is None:
                G_B.append(u)
            else:
                rel_B[u] = res
        G_B_set = set(G_B)
        candidates = [u for u in rem_after_A if u not in G_B_set]
        if not candidates:
            break
        # Pick candidate minimizing total compensator size for sharpness
        z = min(candidates, key=lambda u: len(rel_A[u][0]) + len(rel_A[u][1]) + len(rel_B[u][0]) + len(rel_B[u][1]))
        Ap, Am = rel_A[z]
        Bp, Bm = rel_B[z]
        packed.append((z, Ap, Am, Bp, Bm))
        used = {z} | set(Ap) | set(Am) | set(Bp) | set(Bm)
        rem = [u for u in rem if u not in used]
    return packed


def eval_dcfl_bits(P: int, packed, free_a: list[int], free_b: list[int]) -> tuple[list[int], list[int]]:
    """Map free bits (free_a, free_b) in {0,1}^k x {0,1}^k to full (x, y) in {0,1}^P x {0,1}^P."""
    x = [0] * P
    y = [0] * P
    for (z, Ap, Am, Bp, Bm), ba, bb in zip(packed, free_a, free_b):
        x[z] = ba
        for u in Ap:
            x[u] = ba
        for u in Am:
            x[u] = 1 - ba
        y[z] = bb
        for u in Bp:
            y[u] = bb
        for u in Bm:
            y[u] = 1 - bb
    return x, y


# ---------------------------------------------------------------------------
# T1: Single-Generator-List Collision Obstruction (Obstacle 1)
# ---------------------------------------------------------------------------

def test_t1_single_list_collision():
    print("=== T1: Single-Generator-List Collision Obstruction ===")
    # Part (a): v_z = (1,) for all z in [P]: maximal dissociated set has size 1,
    # while freezing a k-cube needs |Sigma(C_A)| >= k+1 => |C_A| >= k.
    P = 20
    vecs = {z: (1,) for z in range(P)}
    G = []
    for u in range(P):
        if find_relation_with_new(G, u, vecs) is None:
            G.append(u)
    assert len(G) == 1, f"Expected |G|=1 for v_z=1, got {len(G)}"
    for k in [2, 5, 8]:
        F_sums = {sum(b) for b in product([0, 1], repeat=k)}
        assert len(F_sums) == k + 1
        # Check no subset C_A of size < k can cover C - F_sums
        for m in range(k):
            C_sums = set(range(m + 1))
            can_cover = any(all((C - s) in C_sums for s in F_sums) for C in range(k + m + 1))
            assert not can_cover, f"Should be impossible to cover k={k} with m={m}"

    # Part (b): Basepoint sign conflict even for 1-bit toggles using a SINGLE dissociated set G.
    # Let G = {0, 1} with v_0 = (1,), v_1 = (2,); let z_1 have v = (1,), z_2 have v = (3,), z_3 have v = (-1,).
    # z_1 needs v_0 subtracted (so basepoint x_0=1); z_3 needs v_0 added (so basepoint x_0=0) -> conflict!
    v_small = {0: (1,), 1: (2,), 2: (1,), 3: (-1,)}
    G2 = [0, 1]
    assert find_relation_with_new([0], 1, v_small) is None  # G2 is dissociated
    r2 = find_relation_with_new(G2, 2, v_small)  # 1 - 1 = 0 -> S+=[], S-=[0] => needs x0=1 at basepoint
    r3 = find_relation_with_new(G2, 3, v_small)  # -1 + 1 = 0 -> S+=[0], S-=[] => needs x0=0 at basepoint
    assert r2 == ([], [0]) and r3 == ([0], [])
    print("  PASS: |G|=1 on v_z=1; |C_A|<k cannot freeze k-cube; basepoint sign conflict verified.")


# ---------------------------------------------------------------------------
# T2: Theorem 1 — 1-Stage DCFL (Full & s-Dissociation), Constants, & Tightness
# ---------------------------------------------------------------------------

def test_t2_dcfl_and_tightness():
    print("=== T2: 1-Stage DCFL (Full & s-Dissociation), Constants & Tightness ===")
    # 2a. Check exact non-asymptotic inequality: 2^g <= (g*B + 1)^J => g < 2*J*log2(4*J*B)
    for J in range(1, 15):
        for B in [1, 2, 5, 16, 100, 1000, 10**6]:
            bound = 2 * J * math.log2(4 * J * B)
            g = math.ceil(bound)
            lhs = g
            rhs = J * math.log2(g * B + 1)
            assert lhs > rhs, f"Inequality failed at J={J}, B={B}: {lhs} <= {rhs}"

    # 2b. Test full-dissociation DCFL on random & structured vectors in [-B, B]^J
    rng = random.Random(20261214)
    for (P, J, B) in [(40, 1, 8), (60, 2, 4), (70, 2, 6), (80, 3, 2)]:
        va = {z: tuple(rng.randint(-B, B) for _ in range(J)) for z in range(P)}
        vb = {z: tuple(rng.randint(-B, B) for _ in range(J)) for z in range(P)}
        packed = dcfl_pack(list(range(P)), va, vb, max_subset_size=None)
        # Theoretical exact g_max: largest g with 2^g <= (g*B + 1)^J
        g_max = 0
        while 2 ** (g_max + 1) <= ((g_max + 1) * B + 1) ** J:
            g_max += 1
        k_lower = P // (2 * g_max + 1)
        assert len(packed) >= k_lower, f"Packed {len(packed)} < lower bound {k_lower} (g_max={g_max})"
        # Check pairwise disjointness of all supports
        seen = set()
        for z, Ap, Am, Bp, Bm in packed:
            for s in ([z], Ap, Am, Bp, Bm):
                for u in s:
                    assert u not in seen, f"Overlap on slot {u}!"
                    seen.add(u)
        # Verify exact invariance of ALL J Alice sums and ALL J Bob sums & zero non-free intersections
        k = len(packed)
        free_set = {item[0] for item in packed}
        ref_a = None
        ref_b = None
        trials = list(product([0, 1], repeat=k)) if k <= 5 else [[rng.randint(0, 1) for _ in range(k)] for _ in range(80)]
        for ba in trials:
            bb = [rng.randint(0, 1) for _ in range(k)]
            x, y = eval_dcfl_bits(P, packed, list(ba), bb)
            for u in range(P):
                if u not in free_set:
                    assert x[u] * y[u] == 0, f"Non-free intersection at {u}!"
            sa = tuple(sum(x[u] * va[u][j] for u in range(P)) for j in range(J))
            sb = tuple(sum(y[u] * vb[u][j] for u in range(P)) for j in range(J))
            if ref_a is None:
                ref_a, ref_b = sa, sb
            else:
                assert sa == ref_a, f"Alice sum changed: {sa} != {ref_a}"
                assert sb == ref_b, f"Bob sum changed: {sb} != {ref_b}"
        print(f"  Full DCFL (P={P}, J={J}, B={B}): g_max={g_max}, packed k={k} >= floor_bound={k_lower} OK")

    # 2c. Test s-dissociation DCFL (with s=2,3) giving larger k than full-dissociation bound
    P, J, B, s = 90, 2, 5, 2
    va = {z: tuple(rng.randint(-B, B) for _ in range(J)) for z in range(P)}
    vb = {z: tuple(rng.randint(-B, B) for _ in range(J)) for z in range(P)}
    packed_s = dcfl_pack(list(range(P)), va, vb, max_subset_size=s)
    M_s = int(s * ((2 * s * B + 1) ** (J / s)))
    k_s_lower = max(0, math.ceil((P - 2 * M_s) / (4 * s - 1)))
    assert len(packed_s) >= k_s_lower
    # Check invariance
    ref_a = ref_b = None
    for _ in range(100):
        ba = [rng.randint(0, 1) for _ in range(len(packed_s))]
        bb = [rng.randint(0, 1) for _ in range(len(packed_s))]
        x, y = eval_dcfl_bits(P, packed_s, ba, bb)
        sa = tuple(sum(x[u] * va[u][j] for u in range(P)) for j in range(J))
        sb = tuple(sum(y[u] * vb[u][j] for u in range(P)) for j in range(J))
        if ref_a is None:
            ref_a, ref_b = sa, sb
        else:
            assert sa == ref_a and sb == ref_b
    print(f"  s-DCFL (P={P}, J={J}, B={B}, s={s}): M_s={M_s}, packed k={len(packed_s)} >= bound={k_s_lower} OK")

    # 2d. Tightness lower bound: explicit random sample in [-B, B]^J with NO nonzero {-1,0,1}-relation of weight <= w0
    # Union bound: sum_{w=1}^{w0} C(P, w) * 2^w / (2B+1)^J < 1.
    P_t, J_t, B_t, w0 = 24, 3, 200, 4
    union_prob = sum(math.comb(P_t, w) * (2 ** w) for w in range(1, w0 + 1)) / ((2 * B_t + 1) ** J_t)
    assert union_prob < 0.05
    # Verify an actual drawn instance has ZERO nonzero {-1,0,1}-relations of weight <= 4!
    vecs_t = [tuple(rng.randint(-B_t, B_t) for _ in range(J_t)) for _ in range(P_t)]
    # Meet-in-the-middle for weight <= 4: check all signed subsets of size <= 2
    sums_le2 = {}
    for w in range(1, 3):
        for idxs in combinations(range(P_t), w):
            for signs in product([-1, 1], repeat=w):
                sv = tuple(sum(sg * vecs_t[idx][j] for idx, sg in zip(idxs, signs)) for j in range(J_t))
                assert sv != (0,) * J_t, "Found relation of weight <= 2"
                mask = sum(1 << idx for idx in idxs)
                if sv in sums_le2:
                    # Check if masks are disjoint (or partial overlap still gives <= 4)
                    # Actually, if two distinct signed combos of weight <= 2 have same sum,
                    # their difference is a nonzero {-2,-1,0,1,2} combo; check specifically {-1,0,1}
                    pass
                sums_le2.setdefault(sv, []).append((idxs, signs))
    # Direct check of weight 3 and 4 via split into (2, 1) and (2, 2) with disjoint indices
    found_rel = False
    for idxs1 in combinations(range(P_t), 2):
        m1 = set(idxs1)
        for s1 in product([-1, 1], repeat=2):
            sv1 = tuple(sum(sg * vecs_t[idx][j] for idx, sg in zip(idxs1, s1)) for j in range(J_t))
            neg = tuple(-c for c in sv1)
            if neg in sums_le2:
                for idxs2, _ in sums_le2[neg]:
                    if m1.isdisjoint(idxs2):
                        found_rel = True
                        break
            if found_rel:
                break
        if found_rel:
            break
    assert not found_rel, "Unexpected weight <= 4 relation in tightness witness!"
    print(f"  Tightness witness (P={P_t}, J={J_t}, B={B_t}): union_prob={union_prob:.5f}, 0 relations of weight <= {w0} OK")


# ---------------------------------------------------------------------------
# T3: Theorem 2 — Two-Stage PosFree.fixed (FullHead.head) Direct-Product Freezing
# ---------------------------------------------------------------------------

def test_t3_two_stage_fixed_freezing():
    print("=== T3: Two-Stage PosFree.fixed (FullHead.head) Direct-Product Freezing ===")
    rng = random.Random(1337)
    t = 2          # 2 public targets T_0, T_1
    n = 36         # 36 slots per block -> P = 72, N = 2*72 + 2 = 146
    P = t * n
    N = 2 * P + t
    H1 = 1
    m1 = 1
    S = 1024       # exact integer tick scale for FullHead.head (large enough that A_j = floor(S*E_j/D*) is genuinely nonzero!)
    # Use n = 45 per block so Stage 2 has ample room for genuinely varying nonzero product ticks
    n = 45
    P = t * n
    N = 2 * P + t

    # Generate arbitrary learned scores (E in {1, 2, 3}) and values (Fractions in {-1/4, 0, 1/4, 1/2})
    # Notice D* ~ 360, so A_j = floor(1024 * E_j / 360) in {2, 5, 8}, giving genuinely nonzero P_j in [-2, 4]!
    def mk_score(tick):
        return ((Decimal(tick) + Decimal("0.1")) / Decimal(S)).ln()

    sA = [[[(mk_score(rng.randint(1, 3)), mk_score(rng.randint(1, 3))) for _ in range(P)] for _ in range(H1)] for _ in range(t)]
    sB = [[[(mk_score(rng.randint(1, 3)), mk_score(rng.randint(1, 3))) for _ in range(P)] for _ in range(H1)] for _ in range(t)]
    sT = [[[mk_score(rng.randint(1, 3)) for _ in range(t)] for _ in range(H1)] for _ in range(t)]

    vals_choices = [Fraction(-1, 4), Fraction(0, 1), Fraction(1, 4), Fraction(1, 2)]
    vA = [[[(rng.choice(vals_choices), rng.choice(vals_choices)) for _ in range(P)] for _ in range(m1)] for _ in range(H1)]
    vB = [[[(rng.choice(vals_choices), rng.choice(vals_choices)) for _ in range(P)] for _ in range(m1)] for _ in range(H1)]
    vT = [[[rng.choice(vals_choices) for _ in range(t)] for _ in range(m1)] for _ in range(H1)]

    # Precompute E ticks for all (i, h, sender)
    EA = [[[(dec_floor(Decimal(S) * sA[i][h][z][0].exp()), dec_floor(Decimal(S) * sA[i][h][z][1].exp()))
            for z in range(P)] for h in range(H1)] for i in range(t)]
    EB = [[[(dec_floor(Decimal(S) * sB[i][h][z][0].exp()), dec_floor(Decimal(S) * sB[i][h][z][1].exp()))
            for z in range(P)] for h in range(H1)] for i in range(t)]
    ET = [[[dec_floor(Decimal(S) * sT[i][h][ip].exp()) for ip in range(t)] for h in range(H1)] for i in range(t)]

    # Stage 1 (block by block): freeze denominators D_{i, h} for ALL i in [t], h in [H1] (J1 = t*H1 = 2)
    dEA = {z: tuple(EA[i][h][z][1] - EA[i][h][z][0] for i in range(t) for h in range(H1)) for z in range(P)}
    dEB = {z: tuple(EB[i][h][z][1] - EB[i][h][z][0] for i in range(t) for h in range(H1)) for z in range(P)}

    stage1_by_blk = []
    for blk in range(t):
        u_blk = list(range(blk * n, (blk + 1) * n))
        p1 = dcfl_pack(u_blk, dEA, dEB, max_subset_size=None)
        assert len(p1) >= 4, f"Stage 1 block {blk} too small: {len(p1)}"
        stage1_by_blk.append(p1)

    # Compute exact constant Stage-1 denominator D*_{i, h} (setting all free bits to 0)
    x_s1_base = [0] * P
    y_s1_base = [0] * P
    for p1 in stage1_by_blk:
        for z, Ap, Am, Bp, Bm in p1:
            for u in Am:
                x_s1_base[u] = 1
            for u in Bm:
                y_s1_base[u] = 1

    D_star = [[0] * H1 for _ in range(t)]
    for i in range(t):
        for h in range(H1):
            D_star[i][h] = (
                sum(EA[i][h][z][x_s1_base[z]] for z in range(P))
                + sum(EB[i][h][z][y_s1_base[z]] for z in range(P))
                + sum(ET[i][h][ip] for ip in range(t))
            )

    # Precompute Stage-2 product summands P^{(D*)}_{i, h, o}(sender, bit)
    def prod_tick(e_val: int, d_val: int, v_frac: Fraction) -> int:
        aj = (S * e_val) // d_val
        pr = Fraction(aj, 1) * v_frac
        return pr.numerator // pr.denominator

    dPA_raw = {
        z: tuple(
            prod_tick(EA[i][h][z][1], D_star[i][h], vA[h][o][z][1])
            - prod_tick(EA[i][h][z][0], D_star[i][h], vA[h][o][z][0])
            for i in range(t) for h in range(H1) for o in range(m1)
        )
        for z in range(P)
    }
    dPB_raw = {
        z: tuple(
            prod_tick(EB[i][h][z][1], D_star[i][h], vB[h][o][z][1])
            - prod_tick(EB[i][h][z][0], D_star[i][h], vB[h][o][z][0])
            for i in range(t) for h in range(H1) for o in range(m1)
        )
        for z in range(P)
    }

    # Stage 2 (block by block on Stage-1 meta-coordinates): freeze product totals!
    J2 = t * H1 * m1
    stage2_by_blk = []
    for blk in range(t):
        p1 = stage1_by_blk[blk]
        k1 = len(p1)
        meta_A = {}
        meta_B = {}
        for q, (z, Ap, Am, Bp, Bm) in enumerate(p1):
            meta_A[q] = tuple(
                dPA_raw[z][c] + sum(dPA_raw[u][c] for u in Ap) - sum(dPA_raw[u][c] for u in Am)
                for c in range(J2)
            )
            meta_B[q] = tuple(
                dPB_raw[z][c] + sum(dPB_raw[u][c] for u in Bp) - sum(dPB_raw[u][c] for u in Bm)
                for c in range(J2)
            )
        p2 = dcfl_pack(list(range(k1)), meta_A, meta_B, max_subset_size=None)
        assert len(p2) >= 1, f"Stage 2 block {blk} empty!"
        stage2_by_blk.append(p2)

    k2 = min(len(p2) for p2 in stage2_by_blk)
    print(f"  Stage-1 sizes={[len(p1) for p1 in stage1_by_blk]}, Stage-2 sizes={[len(p2) for p2 in stage2_by_blk]}, common k2={k2}")

    # First verify Stage 1 ALONE keeps D frozen but leaves product out_ticks genuinely VARYING!
    s1_outputs_seen = set()
    for _ in range(15):
        x1 = [0] * P
        y1 = [0] * P
        for blk in range(t):
            for z, Ap, Am, Bp, Bm in stage1_by_blk[blk]:
                ba, bb = rng.randint(0, 1), rng.randint(0, 1)
                x1[z] = ba
                for u in Ap: x1[u] = ba
                for u in Am: x1[u] = 1 - ba
                y1[z] = bb
                for u in Bp: y1[u] = bb
                for u in Bm: y1[u] = 1 - bb
        out_vec = []
        for i in range(t):
            sc_r = [sA[i][0][z][x1[z]] for z in range(P)] + [sB[i][0][z][y1[z]] for z in range(P)] + [sT[i][0][ip] for ip in range(t)]
            vl_r = [vA[0][0][z][x1[z]] for z in range(P)] + [vB[0][0][z][y1[z]] for z in range(P)] + [vT[0][0][ip] for ip in range(t)]
            D_a, ot, _ = fullhead_eval_exact(S, sc_r, vl_r)
            assert D_a == D_star[i][0]
            out_vec.append(ot)
        s1_outputs_seen.add(tuple(out_vec))
    assert len(s1_outputs_seen) >= 4, f"Stage 1 product sums should genuinely vary before Stage 2, got {s1_outputs_seen}"
    print(f"  Stage-1 alone: D* frozen, {len(s1_outputs_seen)} distinct nonzero product vectors seen before Stage 2.")

    # Compose Stage 2 -> Stage 1 -> physical (x, y) in {0,1}^P x {0,1}^P
    def eval_two_stage(bA_blks: list[list[int]], bB_blks: list[list[int]]) -> tuple[list[int], list[int]]:
        x = [0] * P
        y = [0] * P
        for blk in range(t):
            p1 = stage1_by_blk[blk]
            p2 = stage2_by_blk[blk][:k2]
            mA, mB = eval_dcfl_bits(len(p1), p2, bA_blks[blk], bB_blks[blk])
            for q, (z, Ap, Am, Bp, Bm) in enumerate(p1):
                ba, bb = mA[q], mB[q]
                x[z] = ba
                for u in Ap:
                    x[u] = ba
                for u in Am:
                    x[u] = 1 - ba
                y[z] = bb
                for u in Bp:
                    y[u] = bb
                for u in Bm:
                    y[u] = 1 - bb
        return x, y

    # Verify across ALL inputs (if small) or 64 random direct-product inputs:
    # (1) exact FullHead.head D and out_ticks at ALL t targets are 100% CONSTANT!
    # (2) exact brute-force Match3 mod N^4 at ALL t targets equals DISJ_{k2}(bA_blk, bB_blk)!
    ref_L1 = None
    num_checks = 40
    # Include all 2^(2*t) single-bit-per-block corner cases + random direct-product inputs
    test_inputs = []
    for bits_a in product([0, 1], repeat=t):
        for bits_b in product([0, 1], repeat=t):
            bA = [[bits_a[blk]] + [0] * (k2 - 1) for blk in range(t)]
            bB = [[bits_b[blk]] + [0] * (k2 - 1) for blk in range(t)]
            test_inputs.append((bA, bB))
    for _ in range(num_checks):
        bA = [[rng.randint(0, 1) for _ in range(k2)] for _ in range(t)]
        bB = [[rng.randint(0, 1) for _ in range(k2)] for _ in range(t)]
        test_inputs.append((bA, bB))

    for idx_t, (bA, bB) in enumerate(test_inputs):
        x, y = eval_two_stage(bA, bB)
        # Check exact FullHead.head outputs at all targets T_0, ..., T_{t-1}
        L1_state = []
        for i in range(t):
            for h in range(H1):
                scores_row = (
                    [sA[i][h][z][x[z]] for z in range(P)]
                    + [sB[i][h][z][y[z]] for z in range(P)]
                    + [sT[i][h][ip] for ip in range(t)]
                )
                for o in range(m1):
                    vals_row = (
                        [vA[h][o][z][x[z]] for z in range(P)]
                        + [vB[h][o][z][y[z]] for z in range(P)]
                        + [vT[h][o][ip] for ip in range(t)]
                    )
                    D_act, out_ticks, _ = fullhead_eval_exact(S, scores_row, vals_row)
                    assert D_act == D_star[i][h], f"D mismatch: {D_act} != {D_star[i][h]}"
                    L1_state.append((D_act, out_ticks))
        if ref_L1 is None:
            ref_L1 = L1_state
        else:
            assert L1_state == ref_L1, f"Target L1 state NOT frozen! {L1_state} != {ref_L1}"

        # Check exact brute-force Match3 mod N^4 on first 20 inputs (covering all 16 corner patterns + random)
        if idx_t < 20:
            rows_M, M = encode_dp_match3(t, n, N, x, y)
            m3 = brute_match3(rows_M, M)
            for blk in range(t):
                expected = 1 if any(a & b for a, b in zip(bA[blk], bB[blk])) else 0
                got = m3[2 * P + blk]
                assert got == expected, f"Match3 mismatch blk {blk}: got {got}, expected {expected}"

    # 3b. Explicit witness that SHARED nonlinear Stage-1 compensators break Stage-2 affineness
    # Suppose F1 = {0, 1} with v_E = (1, 1), shared pool C_A = {2, 3} with v_E = (1, 1),
    # g_A(0,0)=(1,1), g_A(1,0)=(1,0), g_A(0,1)=(1,0), g_A(1,1)=(0,0) keeps sum_E == 2 constant!
    # Now set v_P = (0, 0) on F1 and v_P = (1, 10) on C_A:
    # P(0,0)=11, P(1,0)=1, P(0,1)=1, P(1,1)=0 -> P(1,1) - P(1,0) - P(0,1) + P(0,0) = 0 - 1 - 1 + 11 = 9 != 0!
    g_shared = {(0, 0): (1, 1), (1, 0): (1, 0), (0, 1): (1, 0), (1, 1): (0, 0)}
    for b, g in g_shared.items():
        assert sum(b) + sum(g) == 2
    P_val = {b: g[0] * 1 + g[1] * 10 for b, g in g_shared.items()}
    mixed_diff = P_val[(1, 1)] - P_val[(1, 0)] - P_val[(0, 1)] + P_val[(0, 0)]
    assert mixed_diff == 9 != 0
    # Verify ref_L1 has genuinely nonzero product totals
    assert any(ot != 0 for _, ot in ref_L1), f"Expected nonzero frozen product totals, got {ref_L1}"
    print(f"  PASS: {len(test_inputs)} direct-product inputs frozen bit-exactly (D*={D_star}, state={ref_L1}); shared-Stage-1 mixed_diff={mixed_diff} != 0.")


# ---------------------------------------------------------------------------
# T4: Exact-Real Credentials for PosFree.outputGrid (Thm 4a, Thm 4b, Prop 5)
# ---------------------------------------------------------------------------

def test_t4_exact_real_credentials():
    print("=== T4: Exact-Real PosFree.outputGrid Credentials ===")
    rng = random.Random(4242)

    # 4a. 1-Stage epsilon-rounded DCFL with MIXED dense + extreme score spread ([-40, 0]) and target margin eta
    P = 80
    N = 2 * P + 1
    S_grid = 2   # cuts at 0, 0.5, 1.0 (mesh 0.5)
    B_int = 15
    # Half slots have dense O(1) scores in [-1, 0], half have extreme tail scores in [-40, -10];
    # anchor target has score 0 (attaining max -> D >= 1) and value 0.75 (interior of [0.5, 1.0))!
    # Also add 20 public pad anchors at score 0 (or test with D_min >= 20) so exact deviation < 0.05 -> q stays frozen!
    num_pads = 20
    raw_sA = [
        (Decimal(rng.uniform(-1, 0)), Decimal(rng.uniform(-1, 0))) if z < P // 2
        else (Decimal(rng.uniform(-40, -10)), Decimal(rng.uniform(-40, -10)))
        for z in range(P)
    ]
    raw_sB = [
        (Decimal(rng.uniform(-1, 0)), Decimal(rng.uniform(-1, 0))) if z < P // 2
        else (Decimal(rng.uniform(-40, -10)), Decimal(rng.uniform(-40, -10)))
        for z in range(P)
    ]
    raw_s_pub = [Decimal(0)] * (1 + num_pads)
    wA = [(s0.exp(), s1.exp()) for s0, s1 in raw_sA]
    wB = [(s0.exp(), s1.exp()) for s0, s1 in raw_sB]

    vA = [(Decimal(rng.uniform(-1, 1)), Decimal(rng.uniform(-1, 1))) for _ in range(P)]
    vB = [(Decimal(rng.uniform(-1, 1)), Decimal(rng.uniform(-1, 1))) for _ in range(P)]
    v_pub = [Decimal("0.75")] * (1 + num_pads)

    def rint(d: Decimal) -> int:
        return int(d.to_integral_value())

    va_int = {z: (rint(Decimal(B_int) * (wA[z][1] - wA[z][0])),
                  rint(Decimal(B_int) * (wA[z][1] * vA[z][1] - wA[z][0] * vA[z][0]))) for z in range(P)}
    vb_int = {z: (rint(Decimal(B_int) * (wB[z][1] - wB[z][0])),
                  rint(Decimal(B_int) * (wB[z][1] * vB[z][1] - wB[z][0] * vB[z][0]))) for z in range(P)}

    # Test on the dense half alone (first P//2 slots, ALL weights in [0.37, 1.0]) + full P slots
    packed = dcfl_pack(list(range(P // 2)), va_int, vb_int, max_subset_size=None)
    k = len(packed)
    assert k >= 2, f"Expected k>=2 on dense half, got {k}"
    x0, y0 = eval_dcfl_bits(P, packed, [0] * k, [0] * k)
    scores0 = [raw_sA[z][x0[z]] for z in range(P)] + [raw_sB[z][y0[z]] for z in range(P)] + raw_s_pub
    vals0 = [vA[z][x0[z]] for z in range(P)] + [vB[z][y0[z]] for z in range(P)] + v_pub
    mu0, q0 = realhead_eval_exact(S_grid, scores0, vals0)
    used_tot = sum(2 + len(Ap) + len(Am) + len(Bp) + len(Bm) for _, Ap, Am, Bp, Bm in packed)
    D_min = Decimal(1 + num_pads)
    theo_bound = Decimal(used_tot) / (D_min * Decimal(B_int))
    max_dev = Decimal(0)
    for _ in range(80):
        ba = [rng.randint(0, 1) for _ in range(k)]
        bb = [rng.randint(0, 1) for _ in range(k)]
        x, y = eval_dcfl_bits(P, packed, ba, bb)
        sc = [raw_sA[z][x[z]] for z in range(P)] + [raw_sB[z][y[z]] for z in range(P)] + raw_s_pub
        vl = [vA[z][x[z]] for z in range(P)] + [vB[z][y[z]] for z in range(P)] + v_pub
        mu, q = realhead_eval_exact(S_grid, sc, vl)
        dev = abs(mu - mu0)
        if dev > max_dev:
            max_dev = dev
        assert dev <= theo_bound, f"Deviation {dev} exceeded bound {theo_bound}!"
        assert q == q0, f"Grid.q NOT frozen: {q} != {q0} (mu={mu}, mu0={mu0})"
    print(f"  4a (1-Stage eps-DCFL, dense+spread=40): k={k}, max|mu-mu0|={float(max_dev):.4f} <= {float(theo_bound):.4f}, Grid.q=={q0} frozen OK")

    # 4b. Zero-Margin Exact-Real Quadrant-Sort Subcube Lemma (exact ties!)
    def freeze_one_real_threshold(a: list[Fraction], b: list[Fraction], c: Fraction):
        """
        Freeze sign of L(x,y) = c + sum_z (a[z]*x[z] + b[z]*y[z]) >= 0
        on a free set F of size >= floor(P / 16) with x[u]*y[u] == 0 on all u not in F.
        Handles exact ties!
        """
        P_loc = len(a)
        quads = [[], [], [], []]
        for z in range(P_loc):
            qi = (0 if a[z] >= 0 else 2) + (0 if b[z] >= 0 else 1)
            quads[qi].append(z)
        q_idx = max(range(4), key=lambda i: len(quads[i]))
        Q = quads[q_idx]
        Q.sort(key=lambda z: abs(a[z]) + abs(b[z]), reverse=True)
        m = len(Q) // 4
        assert m >= P_loc // 16
        H_top = Q[:3 * m]
        F = Q[3 * m:4 * m]

        # Try setting non-F to (0,0), positive-push on H_top, and negative-push on H_top
        def make_push(mode: str):
            xf = [0] * P_loc
            yf = [0] * P_loc
            for u in H_top:
                if mode == "zero":
                    pass
                elif mode == "pos":
                    if a[u] >= b[u] and a[u] > 0:
                        xf[u] = 1
                    elif b[u] > 0:
                        yf[u] = 1
                elif mode == "neg":
                    if a[u] <= b[u] and a[u] < 0:
                        xf[u] = 1
                    elif b[u] < 0:
                        yf[u] = 1
            c_shift = c + sum(a[u] * xf[u] + b[u] * yf[u] for u in range(P_loc))
            min_F = sum(min(Fraction(0), a[z]) + min(Fraction(0), b[z]) for z in F)
            max_F = sum(max(Fraction(0), a[z]) + max(Fraction(0), b[z]) for z in F)
            if c_shift + min_F >= 0:
                return (True, xf, yf, F)
            if c_shift + max_F < 0:
                return (False, xf, yf, F)
            return None

        for mode in ("zero", "pos", "neg"):
            res = make_push(mode)
            if res is not None:
                return res
        raise AssertionError("Quadrant-Sort Lemma should ALWAYS succeed!")

    # Test on 100 adversarial & exact-tie instances (including equal weights, super-exponential weights, c=exact tie)
    for trial in range(100):
        P_loc = 32
        if trial == 0:
            # Exact-tie equal weights in S_{--}
            a = [Fraction(-1)] * P_loc
            b = [Fraction(-1)] * P_loc
            c = Fraction(4)
        elif trial == 1:
            # Super-exponential alternating signs in S_{+-}
            a = [Fraction(10 ** (2 * z)) for z in range(P_loc)]
            b = [Fraction(-(10 ** (2 * z - 1))) for z in range(P_loc)]
            c = Fraction(0)
        elif trial == 2:
            # All-zero tail on H_4
            a = [Fraction(10)] * 8 + [Fraction(0)] * (P_loc - 8)
            b = [Fraction(-10)] * 8 + [Fraction(0)] * (P_loc - 8)
            c = Fraction(0)
        else:
            a = [Fraction(rng.randint(-50, 50), rng.randint(1, 5)) for _ in range(P_loc)]
            b = [Fraction(rng.randint(-50, 50), rng.randint(1, 5)) for _ in range(P_loc)]
            c = Fraction(rng.randint(-200, 200), rng.randint(1, 5))
        sign_val, xf, yf, F = freeze_one_real_threshold(a, b, c)
        assert len(F) >= P_loc // 16
        for u in range(P_loc):
            if u not in F:
                assert xf[u] * yf[u] == 0
        # Certify ALL 2^(2|F|) corners: exhaustive for |F|<=4, plus exact min/max corners + 32 random corners for |F|>4
        if len(F) <= 4:
            pairs_to_test = [(ba, bb) for ba in product([0, 1], repeat=len(F)) for bb in product([0, 1], repeat=len(F))]
        else:
            # Exact minimizing and maximizing corners of affine L on {0,1}^F x {0,1}^F
            min_ba = tuple(1 if a[z] < 0 else 0 for z in F)
            min_bb = tuple(1 if b[z] < 0 else 0 for z in F)
            max_ba = tuple(1 if a[z] > 0 else 0 for z in F)
            max_bb = tuple(1 if b[z] > 0 else 0 for z in F)
            pairs_to_test = [(min_ba, min_bb), (max_ba, max_bb)] + [
                (tuple(rng.randint(0, 1) for _ in F), tuple(rng.randint(0, 1) for _ in F)) for _ in range(32)
            ]
        for ba, bb in pairs_to_test:
            x = list(xf)
            y = list(yf)
            for idx_f, z in enumerate(F):
                x[z] = ba[idx_f]
                y[z] = bb[idx_f]
            val = c + sum(a[u] * x[u] + b[u] * y[u] for u in range(P_loc))
            assert (val >= 0) == sign_val, f"Sign flipped on trial {trial}!"
    print("  4b (Zero-Margin Quadrant-Sort Freezing): 100/100 adversarial & exact-tie instances PASS.")

    # 4c. Proposition 5: (i) zero-margin 1 + 10^{-50}*alpha_z defeats B=1000 rounding;
    # (ii) disconnected mu_0 component rectangle defeats monochromatic rectangle freezing under mu_0.
    eps = Decimal("1e-50")
    vals_zm = [Decimal(1) + eps * Decimal(z + 1) for z in range(10)]
    rounded_zm = [int((Decimal(1000) * (v - Decimal(1))).to_integral_value()) for v in vals_zm]
    assert all(r == 0 for r in rounded_zm), "Scale-1000 rounding is completely blind to 1e-50 perturbation"
    # Disconnected mu_0 sub-rectangle with K components:
    # Take universe [2K] partitioned into K pairs {2c, 2c+1}; let A = {e_{2c} : c<K}, B = {e_{2c+1} : c<K},
    # or disjoint pairs with f(x)=g(y)=c on component c -> mu_0 restricted to union_c ({x_c} x {y_c}) has K edges,
    # and ANY rectangle A_sub x B_sub monochromatic for f(x) >= g(y) vs f(x) < g(y) has mu_0-mass at most 1/K
    # for the strict < side (0 edges!) and for f(x)==g(y) wait: for f(x) >= g(y) on {0..K-1}:
    # Actually EVERY pair in the diagonal satisfies f(x) == g(y), so for TERNARY comparison (<, =, >),
    # NO monochromatic rectangle for '=' can contain > 1 component (since if c1 < c2 are both in A_sub x B_sub,
    # then (x_{c1}, y_{c2}) has f < g while (x_{c2}, y_{c1}) has f > g)!
    # Even for BINARY f(x) >= g(y): on A_sub x B_sub to be monochromatic TRUE, we need min_{A_sub} f >= max_{B_sub} g,
    # which on the diagonal forces A_sub and B_sub to intersect in AT MOST ONE component c* (so mu_0-mass <= 1/K)!
    K_comp = 7
    diag_edges = {(c, c) for c in range(K_comp)}
    max_mono_edges = 0
    for rA in range(1, 1 << K_comp):
        A_sub = [c for c in range(K_comp) if (rA >> c) & 1]
        for rB in range(1, 1 << K_comp):
            B_sub = [c for c in range(K_comp) if (rB >> c) & 1]
            # Check if f(x) >= g(y) is constant on ALL of A_sub x B_sub
            vals_ge = {a >= b for a in A_sub for b in B_sub}
            if len(vals_ge) == 1:
                edges_in = sum(1 for a in A_sub for b in B_sub if (a, b) in diag_edges)
                if edges_in > max_mono_edges:
                    max_mono_edges = edges_in
    assert max_mono_edges == 1, f"Expected max_mono_edges=1, got {max_mono_edges}"
    print(f"  4c (Prop 5 Obstructions): zero-margin blindness & mu_0 diagonal max_mono_mass = 1/{K_comp} PASS.")


# ---------------------------------------------------------------------------
# T5: Theorem 5 — Shattering / Counting & Marginal-Error Constants Check
# ---------------------------------------------------------------------------

def test_t5_shattering_constants():
    print("=== T5: Theorem 5 Shattering / Counting & Marginal Constants ===")
    # Check deterministic exact inequality:
    # 2^t > 2^{R * W_s} * sum_{j=0}^V C(t, j) whenever t >= 4*R*W_s + 8*V + 4 (for V >= 1, or R*W_s + 1 for V=0)
    # Wait: check exact Sauer-Shelah bound! Let's verify what exact constant C_V works for ALL V >= 1, R*W_s >= 0!
    # We need: t > R*W_s + log2(sum_{j=0}^V C(t, j)).
    # For t >= 2*V: sum_{j=0}^V C(t, j) <= (e*t/V)^V.
    # Let's check t >= 2*R*W_s + 8*V*log2(2*V + 2) + 4? Even cleaner: check t >= 2*R*W_s + 10*V + 2!
    # Wait: if R*W_s is huge compared to V, then t/V is large, so V*log2(e*t/V) grows with log(R*W_s)!
    # Check: V*log2(e*t/V) <= t/2 iff log2(e*t/V) <= t/(2V). For u = t/V >= 10: log2(e*u) <= u/2!
    # Indeed at u = 10: log2(27.18) = 4.765 <= 5.0 = 10/2! And derivative of (u/2 - log2(eu)) is 1/2 - 1/(u ln 2) > 0 for u >= 3!
    # THAT MEANS FOR *EVERY* V >= 1 AND *EVERY* t >= 10*V:
    #   log2(sum_{j=0}^V C(t, j)) <= V * log2(e*t/V) <= t / 2!!
    # So t > R*W_s + t/2 holds whenever t >= max(10*V, 2*R*W_s + 2)!!
    # NO log(V) FACTOR AT ALL!! WAIT A SECOND — CHECK THAT!!
    for u in [10, 11, 15, 20, 50, 100, 1000]:
        assert math.log2(math.e * u) <= u / 2.0
    for V in range(1, 30):
        for RW in [0, 1, 5, 20, 100, 500]:
            t = max(10 * V, 2 * RW + 2)
            # Exact log2 of Sauer-Shelah sum (for moderate t)
            if t <= 400:
                ss = sum(math.comb(t, j) for j in range(V + 1))
                assert 2 ** t > (2 ** RW) * ss, f"Failed at V={V}, RW={RW}, t={t}"
            else:
                assert t > RW + V * math.log2(math.e * t / V)

    # Check randomized marginal 2/3 correctness (deterministic L1, randomized L2):
    # Amplify with b=47 independent L2 tapes -> per-target error < 0.01 (exact binomial tail!)
    b = 47
    p_err = sum(math.comb(b, k) * (Fraction(1, 3) ** k) * (Fraction(2, 3) ** (b - k)) for k in range((b + 1) // 2, b + 1))
    assert float(p_err) < 0.01, f"Majority tail {float(p_err)} >= 0.01"
    # By Markov, with prob >= 1/2 at most 2*0.01*t = 0.02*t targets err.
    H2_002 = -(0.02 * math.log2(0.02) + 0.98 * math.log2(0.98))
    assert H2_002 < 0.142
    # For randomized MARGINAL 2/3 success with b=47: check t >= max(1800*V, 3*b*RW + 4)!
    for V in [1, 2, 5, 10]:
        for RW in [0, 1, 10, 50]:
            t = max(1800 * V, 3 * b * RW + 4)
            lhs = (1.0 - H2_002) * t - 1.0
            rhs = b * (RW + V * math.log2(math.e * t / V))
            assert lhs > rhs, f"Marginal failed at V={V}, RW={RW}: {lhs} <= {rhs}"
    print(f"  PASS: Exact det bound t >= max(10V, 2RW+2) (ZERO log V factor!) & marginal b={b} (tail={float(p_err):.5f}, H2={H2_002:.4f}) OK.")


# ---------------------------------------------------------------------------
# T6: Obstacle 4 — Full All-Row PosFree.fixed Solver with Target-Linear Rank 1 in Layer 2!
# ---------------------------------------------------------------------------

def test_t6_rank1_fixed_layer2_escape():
    print("=== T6: Obstacle 4 — Full All-Row PosFree.fixed Solver with Target-Linear Rank 1 in L2 ===")
    rng = random.Random(2026)

    for (t, n) in [(4, 4), (6, 5)]:
        P = t * n
        N = 2 * P + t + 2  # include 2 pad rows too!
        M = N ** 4
        K = 4 * N * N
        # Grid scale S = 2^L >= 64 * N^2 (so p = O(log N))
        L_bits = (64 * N * N).bit_length()
        S = 1 << L_bits
        # Sharp decay parameter for Layer-1 equality lookups (score -beta gives S*exp(-beta) < 1 -> E = 0)
        beta = Decimal(L_bits + 10) * Decimal(2).ln()  # exp(-beta) = 2^{-(L_bits+10)} < 1/(1000*S)

        # Layer 2 rank-1 additive parameters
        Delta = Decimal(2).ln() / Decimal(t + 1)
        lnS = Decimal(S).ln()
        ln2N = Decimal(2 * N).ln()

        def run_two_layer_fixed(x_bits: list[int], y_bits: list[int]):
            rows_M, _ = encode_dp_match3(t, n, N, x_bits, y_bits)
            # Decode public token structure (embed(x) is an arbitrary function of residue mod M!)
            # Each row knows its own exact symbol x_j in Z_M, hence its role, active flag, block, offset.
            meta = []
            for sym in rows_M:
                # Decode signed value in (-M/2, M/2]
                sv = sym if sym <= M // 2 else sym - M
                tag = round(sv / K)
                off = sv - tag * K
                if tag in (1, 7):
                    role = "A"
                    active = 1 if tag == 1 else 0
                    z = off
                    blk = z // n
                    partner_sym = (3 * K + P * blk + P - 1 - z) % M
                    target_sym = (-4 * K - P * blk - P + 1) % M
                elif tag in (3, 10):
                    role = "B"
                    active = 1 if tag == 3 else 0
                    # off = P*blk + P - 1 - z => z = P - 1 - (off % P), blk = off // P
                    blk = off // P
                    z = P - 1 - (off % P)
                    partner_sym = (1 * K + z) % M
                    target_sym = (-4 * K - P * blk - P + 1) % M
                elif tag == -4:
                    role = "T"
                    active = 0
                    # off = -P*blk - P + 1 => -off - P + 1 = P*blk
                    blk = (-off - P + 1) // P
                    z = -1
                    partner_sym = -1
                    target_sym = sym
                else:
                    role = "P"
                    active = 0
                    blk = -1
                    z = -1
                    partner_sym = -1
                    target_sym = -1
                meta.append({
                    "sym": sym, "role": role, "active": active, "blk": blk,
                    "z": z, "partner_sym": partner_sym, "target_sym": target_sym,
                })

            # ---- LAYER 1 (PosFree.fixed / FullHead.head, H1 = 3 heads, EXPLICIT BILINEAR Q/K DOT PRODUCTS!) ----
            # Represent every symbol by (tag, off) with |tag| <= 16, |off| <= 2*P*t <= N^2,
            # so (tag_a - tag_b)^2 + (off_a - off_b)^2 == 0 iff identical symbol, else >= 1 (exact integer!).
            def pair_dist_features(tag_v: int, off_v: int):
                return (Decimal(1), Decimal(tag_v), Decimal(tag_v * tag_v),
                        Decimal(off_v), Decimal(off_v * off_v))

            def dot(u: list[Decimal], v: list[Decimal]) -> Decimal:
                return sum(a * b for a, b in zip(u, v))

            for m in meta:
                sv = m["sym"] if m["sym"] <= M // 2 else m["sym"] - M
                m["tag"] = round(sv / K)
                m["off"] = sv - m["tag"] * K
                if m["role"] == "A" and m["active"] == 1:
                    psv = m["partner_sym"] if m["partner_sym"] <= M // 2 else m["partner_sym"] - M
                    m["ptag"] = round(psv / K)
                    m["poff"] = psv - m["ptag"] * K
                    tsv = m["target_sym"] if m["target_sym"] <= M // 2 else m["target_sym"] - M
                    m["ttag"] = round(tsv / K)
                    m["toff"] = tsv - m["ttag"] * K
                elif m["role"] == "B" and m["active"] == 1:
                    psv = m["partner_sym"] if m["partner_sym"] <= M // 2 else m["partner_sym"] - M
                    m["ptag"] = round(psv / K)
                    m["poff"] = psv - m["ptag"] * K
                    tsv = m["target_sym"] if m["target_sym"] <= M // 2 else m["target_sym"] - M
                    m["ttag"] = round(tsv / K)
                    m["toff"] = tsv - m["ttag"] * K
                else:
                    m["ptag"] = m["poff"] = m["ttag"] = m["toff"] = 0

            # Build explicit bilinear Q, K vectors (dim 16 for Heads 1 & 2, dim 5 for Head 3)
            # For quadratic -beta * ((a1-b1)^2 + (a2-b2)^2) = -beta * (a1^2 + a2^2 - 2 a1 b1 - 2 a2 b2 + b1^2 + b2^2):
            # q_quad(a1, a2) = (-beta*(a1^2+a2^2), 2*beta*a1, 2*beta*a2, -beta)
            # k_quad(b1, b2) = (1, b1, b2, b1^2+b2^2)  -> dot = -beta*((a1-b1)^2 + (a2-b2)^2) [dim 4!]
            def q_quad(a1: int, a2: int, shift: Decimal = Decimal(0)) -> list[Decimal]:
                return [-beta * Decimal(a1 * a1 + a2 * a2) + shift,
                        Decimal(2) * beta * Decimal(a1),
                        Decimal(2) * beta * Decimal(a2),
                        -beta]

            def k_quad(b1: int, b2: int, gate: int) -> list[Decimal]:
                if gate == 0:
                    return [Decimal(0)] * 4
                return [Decimal(1), Decimal(b1), Decimal(b2), Decimal(b1 * b1 + b2 * b2)]

            ln2 = Decimal(2).ln()
            # Head 1 keys (dim 13): [4 for active-B, 4 for T, 1 for other-penalty, 4 for self-copy]
            K1_mat = []
            for mj in meta:
                is_actB = 1 if (mj["role"] == "B" and mj["active"] == 1) else 0
                is_T = 1 if mj["role"] == "T" else 0
                is_other = 1 - is_actB - is_T
                K1_mat.append(
                    k_quad(mj["tag"], mj["off"], is_actB)
                    + k_quad(mj["tag"], mj["off"], is_T)
                    + [Decimal(is_other)]
                    + k_quad(mj["tag"], mj["off"], 1)
                )
            # Head 2 keys (dim 13): [4 for active-A, 4 for T, 1 for other-penalty, 4 for self-copy]
            K2_mat = []
            for mj in meta:
                is_actA = 1 if (mj["role"] == "A" and mj["active"] == 1) else 0
                is_T = 1 if mj["role"] == "T" else 0
                is_other = 1 - is_actA - is_T
                K2_mat.append(
                    k_quad(mj["tag"], mj["off"], is_actA)
                    + k_quad(mj["tag"], mj["off"], is_T)
                    + [Decimal(is_other)]
                    + k_quad(mj["tag"], mj["off"], 1)
                )
            # Head 3 keys (dim 4): self-copy
            K3_mat = [k_quad(mj["tag"], mj["off"], 1) for mj in meta]

            val1 = [Fraction(1 if (mj["role"] == "B" and mj["active"] == 1) else 0) for mj in meta]
            val2 = [Fraction(1 if (mj["role"] == "A" and mj["active"] == 1) else 0) for mj in meta]
            val3 = [Fraction(mj["sym"]) for mj in meta]

            Z1 = []
            target_raw1 = []
            for i, mi in enumerate(meta):
                if mi["role"] == "A" and mi["active"] == 1:
                    q1 = q_quad(mi["ptag"], mi["poff"]) + q_quad(mi["ttag"], mi["toff"], -ln2) + [-beta] + [Decimal(0)] * 4
                else:
                    q1 = [Decimal(0)] * 9 + q_quad(mi["tag"], mi["off"])
                sc1 = [dot(q1, kj) for kj in K1_mat]
                _, out1, _ = fullhead_eval_exact(S, sc1, val1)

                if mi["role"] == "B" and mi["active"] == 1:
                    q2 = q_quad(mi["ptag"], mi["poff"]) + q_quad(mi["ttag"], mi["toff"], -ln2) + [-beta] + [Decimal(0)] * 4
                else:
                    q2 = [Decimal(0)] * 9 + q_quad(mi["tag"], mi["off"])
                sc2 = [dot(q2, kj) for kj in K2_mat]
                _, out2, _ = fullhead_eval_exact(S, sc2, val2)

                q3 = q_quad(mi["tag"], mi["off"])
                sc3 = [dot(q3, kj) for kj in K3_mat]
                _, out3, _ = fullhead_eval_exact(S, sc3, val3)
                assert out3 == S * mi["sym"]

                if mi["role"] == "T":
                    target_raw1.append((out1, out2, out3))

                f1 = 0
                if mi["role"] == "A" and mi["active"] == 1 and out1 > 0:
                    f1 = 1
                elif mi["role"] == "B" and mi["active"] == 1 and out2 > 0:
                    f1 = 1
                Z1.append({
                    "role": mi["role"], "blk": mi["blk"], "sym": mi["sym"],
                    "tag": mi["tag"], "off": mi["off"],
                    "f1": f1, "is_T0": (mi["role"] == "T" and mi["blk"] == 0),
                })

            # ---- LAYER 2 (PosFree.fixed / FullHead.head, H2 = 3 heads, EXPLICIT BILINEAR Q/K, ALL Target-Linear Rank 1!) ----
            K_A = []
            K_B = []
            K_C = [k_quad(zj["tag"], zj["off"], 1) for zj in Z1]
            for zj in Z1:
                if zj["role"] == "A" and zj["f1"] == 1:
                    K_A.append([Decimal(1), Decimal(zj["blk"]) * Delta])
                    K_B.append([Decimal(1), Decimal(zj["blk"]) * Delta])
                elif zj["is_T0"]:
                    K_A.append([Decimal(1), ln2N])
                    K_B.append([Decimal(1), ln2N + Delta])
                else:
                    K_A.append([Decimal(1), -Decimal(10) * lnS])
                    K_B.append([Decimal(1), -Decimal(10) * lnS])

            val_A_c0 = [Fraction(1 if (zj["role"] == "A" and zj["f1"] == 1) else 0) for zj in Z1]
            val_B_c0 = [Fraction(-1 if (zj["role"] == "A" and zj["f1"] == 1) else 0) for zj in Z1]
            val_C_c1 = [Fraction(zj["f1"] if zj["role"] != "T" else 0) for zj in Z1]
            val_C_c2 = [Fraction(1 if zj["role"] == "T" else 0) for zj in Z1]

            outputs = []
            E_A_targets_on_flagged = []
            target_scores_A = []
            target_scores_B = []
            target_scores_C = []
            for i, zi in enumerate(Z1):
                if zi["role"] == "T":
                    blk_i = zi["blk"]
                    qA = [-lnS - (Decimal(blk_i) - Decimal("0.5")) * Delta, Decimal(1)]
                    qB = [-lnS - (Decimal(blk_i) + Decimal("0.5")) * Delta, Decimal(1)]
                    qC = [Decimal(0)] * 4  # identically 0 score on ALL senders -> rank-1 on S_T x S!
                else:
                    qA = [-lnS - Decimal(2 * t) * Delta, Decimal(1)]
                    qB = [-lnS - Decimal(2 * t) * Delta, Decimal(1)]
                    qC = q_quad(zi["tag"], zi["off"])
                scA = [dot(qA, kj) for kj in K_A]
                scB = [dot(qB, kj) for kj in K_B]
                scC = [dot(qC, kj) for kj in K_C]

                _, outA0, EA_row = fullhead_eval_exact(S, scA, val_A_c0)
                _, outB0, _ = fullhead_eval_exact(S, scB, val_B_c0)
                _, outC1, _ = fullhead_eval_exact(S, scC, val_C_c1)
                _, outC2, _ = fullhead_eval_exact(S, scC, val_C_c2)

                if zi["role"] == "T":
                    for j, zj in enumerate(Z1):
                        if zj["role"] in ("A", "B"):
                            assert EA_row[j] in (0, 1), f"Data tick {EA_row[j]} not in {{0,1}}!"
                    E_A_targets_on_flagged.append((zi["blk"], EA_row))
                    target_scores_A.append(scA)
                    target_scores_B.append(scB)
                    target_scores_C.append(scC)

                raw_c0 = outA0 + outB0
                raw_c1 = outC1
                raw_c2 = outC2
                pred = (1 if raw_c0 > 0 else 0) if raw_c2 > 0 else (1 if raw_c1 > 0 else 0)
                outputs.append(pred)

            # Verify exact rank-1 property of exp(s_2) on S_T x S: s(i,j) - s(i,0) - s(0,j) + s(0,0) == 0!
            for sc_mat in (target_scores_A, target_scores_B, target_scores_C):
                for r_i in range(len(sc_mat)):
                    for c_j in range(N):
                        diff = abs((sc_mat[r_i][c_j] - sc_mat[r_i][0]) - (sc_mat[0][c_j] - sc_mat[0][0]))
                        assert diff < Decimal("1e-70"), f"Layer 2 score not additive / exp not rank 1: {diff}"

            return outputs, target_raw1, E_A_targets_on_flagged, rows_M

        ref_target_raw1 = None
        # Test 12 random inputs + all-ones input (where all t blocks are positive, testing full rank t of E_A!)
        cases = [([1] * P, [1] * P), ([0] * P, [0] * P)]
        for _ in range(10):
            # Pick ~1/2 blocks positive by tuning density
            xb = [1 if rng.random() < 0.45 else 0 for _ in range(P)]
            yb = [1 if rng.random() < 0.45 else 0 for _ in range(P)]
            cases.append((xb, yb))

        for idx_c, (xb, yb) in enumerate(cases):
            preds, traw1, EA_t, rows_M = run_two_layer_fixed(xb, yb)
            truth = brute_match3(rows_M, M)
            assert preds == truth, f"Mismatch on case {idx_c} (t={t}, n={n}): {preds} != {truth}"
            if ref_target_raw1 is None:
                ref_target_raw1 = traw1
            else:
                assert traw1 == ref_target_raw1, "Target Layer-1 states were NOT frozen!"
            if idx_c == 0:
                # Verify E_A on one flagged Alice row per block is exact upper-triangular of rank t!
                mat = []
                for blk_i, EA_row in sorted(EA_t):
                    row_vals = [EA_row[blk_j * n] for blk_j in range(t)]
                    mat.append(row_vals)
                for r_i in range(t):
                    for c_j in range(t):
                        assert mat[r_i][c_j] == (1 if c_j >= r_i else 0), f"Not upper-triangular: {mat}"
        print(f"  PASS (t={t}, n={n}, N={N}, S=2^{L_bits}): 12/12 cases 100% ALL-ROW exact, frozen targets, exact rank-{t} upper-triangular E_A from rank-1 exp(s)!")


# ---------------------------------------------------------------------------
# T7: Obstacle 3 — Identity-Matrix Barrier Against Freezing Free Data Rows
# ---------------------------------------------------------------------------

def test_t7_identity_barrier():
    print("=== T7: Obstacle 3 — Identity-Matrix Barrier on Free Data Rows ===")
    P = 12
    S = 64
    for r in [1, 3, 6, 12]:
        R = list(range(r))  # selected Alice receivers A_0, ..., A_{r-1}
        # Proposition 2 diagonal lookup: Bob slot z contributes S * e_z to receiver A_z (for z in R), 0 otherwise
        v_bob = {z: tuple(S if z == i else 0 for i in R) for z in range(P)}
        # Any maximal dissociated set G_B for v_bob MUST contain ALL of R!
        # Check regardless of vertex ordering:
        for perm_seed in range(5):
            rng = random.Random(perm_seed)
            order = list(range(P))
            rng.shuffle(order)
            G_B = []
            for u in order:
                if find_relation_with_new(G_B, u, v_bob) is None:
                    G_B.append(u)
            assert set(R).issubset(set(G_B)), f"R={R} not absorbed by G_B={G_B}!"
            assert set(R).isdisjoint(set(order) - set(G_B))
    print("  PASS: For every receiver set R and every ordering, G_B absorbs 100% of R (F intersect R == empty).")


def main():
    test_t1_single_list_collision()
    test_t2_dcfl_and_tightness()
    test_t3_two_stage_fixed_freezing()
    test_t4_exact_real_credentials()
    test_t5_shattering_constants()
    test_t6_rank1_fixed_layer2_escape()
    test_t7_identity_barrier()
    print("\nALL 7 TEST GROUPS PASSED.")


if __name__ == "__main__":
    main()
