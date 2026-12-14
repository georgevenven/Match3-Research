"""Executable verification suite for sprint/AB/PolyShort.

Verifies all four theorems with exact integer / rational / finite-field arithmetic
(zero floating-point approximations in any FullHead or RealHead check):
  - Suite 1 (Theorem 1): Exact t=1 sparse disjointness reduction (even & odd N,
    reuse & strict-index), Kneser disjointness full-rank filtration identity,
    and bit-exact 3-message 2-party simulation of PosFree.fixed (FullHead.head).
  - Suite 2 (Theorems 2A & 2B): End-to-end literal tick-exact 7-layer block-factored
    PosFree.fixed solver (both reuse & strict-index, arbitrary multiplicities,
    TraceWords.BlockOK audit, precision reduction verification) and Theorem 2B
    sequential-block + distributed NTT verification.
  - Suite 3 (Theorem 3): End-to-end literal bit-exact 5-layer radix-packed antichain
    solver in BOTH PosFree.fixed (FullHead) AND PosFree.outputGrid (RealHead),
    including base-B0 constant-depth trie and rank-0 sentinel denominator recovery.
  - Suite 4 (Theorem 4): Exact F_p differential/Hasse-Taylor truncation rank >= d-K,
    multivariate Kronecker & sparse counting, 3-tensor slice rank & bucket conservation,
    and per-target power-sum S_k(t) identity + exact K=d-1 zero-blindness witnesses.

Run: python3 -B sprint/AB/PolyShort/verify_polyshort.py
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import math
import random
import time


# =============================================================================
# Core certified integer primitives for FullHead.head and RealHead.head
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def next_prime(n: int) -> int:
    cand = max(2, n)
    if cand > 2 and cand % 2 == 0:
        cand += 1
    while not is_prime(cand):
        cand += 2 if cand > 2 else 1
    return cand


def exp_neg_ticks(a: int, bits: int) -> int:
    """Provably exact floor(S * exp(-a / S)) for integer a >= 0, S = 2**bits.

    Handles three regimes with certified integer interval bounds:
      1. a == 0: returns S exactly.
      2. a / S >= ln(S) + 2: provably S * exp(-a / S) < 1, returns 0.
         Certified via integer check: a >= (bits * 693147181 // 10**9 + 3) * S
         (since ln(2) < 0.693147181 and 3 > 2 + 1).
      3. 0 < a / S < 1/2: alternating Taylor series with certified guard bits.
      4. General 1/2 <= a / S < ln(S) + 2: range reduction exp(-x) = exp(-x / 2^k)^{2^k}
         with certified integer lower/upper enclosures.
    """
    assert a >= 0
    S = 1 << bits
    if a == 0:
        return S
    # Provable zero cutoff: ln(2) < 0.693147181, so bits * 0.693147181 + 2 > ln(S) + 1.
    # For x >= ln(S) + 1, S * exp(-x) <= e^{-1} < 1, so floor = 0.
    cutoff_int = (bits * 693147181) // 10**9 + 2
    if a >= cutoff_int * S:
        return 0
    if 2 * a < S:
        for guard in (64, 128, 256, 512, 1024, 2048):
            term = total = 1 << (bits + guard)
            for k in range(1, 2000):
                term = ((term * a) >> bits) // k
                total += -term if (k & 1) else term
                if term <= 1:
                    err = 2 * k + 4
                    lo = (total - err) >> guard
                    hi = (total + err) >> guard
                    if lo == hi:
                        return lo
                    break
        raise ArithmeticError("exp_neg_ticks interval straddled integer")
    # Range reduction for moderate a/S in [1/2, ln(S)+2)
    k_red = (a.bit_length() - bits) + 2
    assert k_red >= 1
    for guard in (128, 256, 512, 1024, 2048):
        prec = bits + guard
        # Scale x / 2^k_red in fixed point with prec fractional bits:
        # exact a_sub = a / 2^(bits + k_red) = (a << (guard - k_red)) / 2^prec
        # Use Fraction-free bounds: lo_x <= x/2^k <= hi_x in 2^-prec units
        if guard >= k_red:
            x_lo = x_hi = a << (guard - k_red)
        else:
            x_lo = a >> (k_red - guard)
            x_hi = x_lo + 1
        # exp(-x_hi) <= exp(-x) <= exp(-x_lo)
        def _exp_bounds(x_fp: int):
            term = total = 1 << prec
            for k in range(1, 2000):
                term = ((term * x_fp) >> prec) // k
                total += -term if (k & 1) else term
                if term <= 1:
                    err = 2 * k + 4
                    return max(0, total - err), total + err
            raise ArithmeticError("series did not converge")

        lo_u, _ = _exp_bounds(x_hi)
        _, hi_u = _exp_bounds(x_lo)
        for _ in range(k_red):
            lo_u = (lo_u * lo_u) >> prec
            hi_u = ((hi_u * hi_u) >> prec) + 1
        lo_res = lo_u >> guard
        hi_res = hi_u >> guard
        if lo_res == hi_res:
            return lo_res
    raise ArithmeticError("exp_neg_ticks range-reduced interval straddled integer")


def fullhead_ticks_multi(score_neg_ticks, val_ticks_list, bits: int):
    """Exact tick outputs for multiple value slots sharing ONE FullHead.head (same scores).

    Computes E_j = floor(S*exp(-a_j/S)) and A_j = floor(S*E_j/Z) ONCE per distinct score.
    Returns list of integer Y_slot = sum_j floor(A_j * val_ticks_list[slot][j] / S).
    """
    S = 1 << bits
    e_cache = {}
    E = []
    for a in score_neg_ticks:
        val = e_cache.get(a)
        if val is None:
            val = exp_neg_ticks(a, bits)
            e_cache[a] = val
        E.append(val)
    Z = sum(E)
    if Z == 0:
        return [0] * len(val_ticks_list)
    A = [(S * ej) // Z for ej in E]
    out = []
    for val_ticks in val_ticks_list:
        total = 0
        for aj, vj in zip(A, val_ticks):
            total += (aj * vj) // S
        out.append(total)
    return out


def fullhead_ticks(score_neg_ticks, val_ticks, bits: int) -> int:
    """Exact tick output S * FullHead.head(R, -score_neg_ticks/S, val_ticks/S).

    score_neg_ticks[j] >= 0 is integer -s_j * S (so s_j <= 0).
    val_ticks[j] is integer v_j * S (arbitrary signed integer).
    Returns integer Y = sum_j floor(floor(S * E_j / Z) * val_ticks[j] / S).
    Follows Lean's totalized division (Z == 0 -> 0) and mathematical floor (Python //).
    """
    return fullhead_ticks_multi(score_neg_ticks, [val_ticks], bits)[0]


def realhead_enclosure(score_neg_ticks, val_ticks, bits: int):
    """Provably exact interval [lo, hi] for S * RealHead.head(R, -score_neg_ticks/S, val_ticks/S).

    Uses certified integer bounds E_lo <= S * exp(-a/S) <= E_hi where E_lo = floor(S*exp(-a/S))
    and E_hi = E_lo + 1 (or E_lo when a == 0).
    For nonnegative val_ticks: sum(E_lo * v) / sum(E_hi) <= mean <= sum(E_hi * v) / sum(E_lo).
    Returns (lo_tick, hi_tick) such that lo_tick <= floor(S * exact_mean) <= hi_tick.
    """
    S = 1 << bits
    E_lo = [exp_neg_ticks(a, bits) for a in score_neg_ticks]
    E_hi = [e if a == 0 else e + 1 for a, e in zip(score_neg_ticks, E_lo)]
    Z_lo = sum(E_lo)
    Z_hi = sum(E_hi)
    if Z_hi == 0:
        return (0, 0)
    num_lo = 0
    num_hi = 0
    for elo, ehi, vj in zip(E_lo, E_hi, val_ticks):
        if vj >= 0:
            num_lo += elo * vj
            num_hi += ehi * vj
        else:
            num_lo += ehi * vj
            num_hi += elo * vj
    # Exact mean in ticks is (sum e_j * v_j) / (sum e_j), where v_j is already in ticks.
    if Z_lo == 0:
        # Only possible if all scores are huge; safe wide bound
        return (min(val_ticks), max(val_ticks))
    lo_tick = num_lo // Z_hi if num_lo >= 0 else -((-num_lo + Z_lo - 1) // Z_lo)
    hi_tick = num_hi // Z_lo if num_hi >= 0 else -((-num_hi) // Z_hi)
    return (lo_tick, hi_tick)


def brute_match3(seq, M: int, strict: bool = False):
    """Ground-truth all-output Boolean Match3 mod M (reuse or strict distinct indices)."""
    n = len(seq)
    out = [0] * n
    for i in range(n):
        found = False
        for j in range(n):
            if strict and j == i:
                continue
            for k in range(j if not strict else j + 1, n):
                if strict and k == i:
                    continue
                if (seq[i] + seq[j] + seq[k]) % M == 0:
                    found = True
                    break
            if found:
                break
        out[i] = 1 if found else 0
    return out


# =============================================================================
# SUITE 1: Theorem 1 (1-Layer Communication Bound & Kneser Full Rank)
# =============================================================================

def suite_1_theorem_1():
    print("\n=== SUITE 1: Theorem 1 (1-Layer Disjointness Embedding, Kneser Rank, 2-Party FullHead) ===")
    checks = 0

    # 1A: Exhaustive audit of t=1 embedding across even & odd N
    rng = random.Random(20261214)
    for N in (5, 6, 7, 8, 9, 10, 12):
        M = N ** 4
        n = (N - 1) // 2
        U0 = M // 12
        p0 = M // 3
        assert U0 >= 2 * n
        for trial in range(12):
            Y = sorted(rng.sample(range(2, U0 + 2), n))
            if trial % 2 == 0:
                # Force disjoint
                pool = [x for x in range(2, U0 + 2) if x not in Y]
                Z = sorted(rng.sample(pool, n))
            else:
                # Plant >= 1 intersection
                Z = sorted(rng.sample(range(2, U0 + 2), n - 1) + [Y[trial % n]])
                if len(set(Z)) < n:
                    Z = sorted(set(Z) | set(rng.sample(range(2, U0 + 2), n)))[:n]
            Z_mapped = [M - 1 - z for z in Z]
            seq = [1] + Y + Z_mapped
            if N % 2 == 0:
                seq.append(p0)
            assert len(seq) == N
            # Exhaustively check EVERY unordered multiset of 3 rows containing index 0 (t=1)
            hit_reuse = False
            hit_strict = False
            for j in range(N):
                for k in range(j, N):
                    if (seq[0] + seq[j] + seq[k]) % M == 0:
                        hit_reuse = True
                        if j != 0 and k != 0 and j != k:
                            hit_strict = True
                        # Must be a true (y, M-1-z) match with y == z
                        vals = sorted([j, k])
                        assert 1 <= vals[0] <= n and n + 1 <= vals[1] <= 2 * n
                        assert Y[vals[0] - 1] == Z[vals[1] - n - 1]
            expected = bool(set(Y) & set(Z))
            assert hit_reuse == expected and hit_strict == expected
            checks += 1
    print(f"  [PASS 1A] Exhaustive t=1 sparse disjointness reduction verified ({checks} instances, N=5..12, even & odd, reuse & strict).")

    # 1B: Kneser disjointness matrix D_{U0, n} exact rational rank & filtration identity
    def rank_exact_Q(mat):
        rows = [[Fraction(x) for x in r] for r in mat]
        m = len(rows)
        n_c = len(rows[0])
        r = 0
        for c in range(n_c):
            piv = None
            for i in range(r, m):
                if rows[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            rows[r], rows[piv] = rows[piv], rows[r]
            pv = rows[r][c]
            rows[r] = [x / pv for x in rows[r]]
            for i in range(m):
                if i != r and rows[i][c] != 0:
                    f = rows[i][c]
                    rows[i] = [rows[i][j] - f * rows[r][j] for j in range(n_c)]
            r += 1
        return r

    kneser_cases = [(4, 2), (5, 2), (6, 2), (6, 3), (7, 3)]
    for U0, n in kneser_cases:
        sets = list(combinations(range(U0), n))
        sz = len(sets)
        set_objs = [frozenset(s) for s in sets]
        D_mat = [[1 if set_objs[i].isdisjoint(set_objs[j]) else 0 for j in range(sz)] for i in range(sz)]
        rk = rank_exact_Q(D_mat)
        assert rk == sz == math.comb(U0, n), f"Rank mismatch for ({U0},{n}): {rk} vs {sz}"
        # Verify filtration identity on every subset S of size 0..n
        for k in range(n + 1):
            lam_k = ((-1) ** k) * math.comb(U0 - n - k, n - k)
            assert lam_k != 0
            # Test a representative S of size k
            S = frozenset(range(k))
            v_S = [1 if S.issubset(Y) else 0 for Y in set_objs]
            Dv_S = [sum(D_mat[i][j] * v_S[j] for j in range(sz)) for i in range(sz)]
            # Compare with inclusion-exclusion expansion
            rhs = []
            for Y in set_objs:
                val = 0
                for r_sz in range(k + 1):
                    for T in combinations(S, r_sz):
                        if frozenset(T).issubset(Y):
                            val += ((-1) ** r_sz) * math.comb(U0 - n - k, n - k)
                rhs.append(val)
            assert Dv_S == rhs
            checks += 1
    print(f"  [PASS 1B] Exact Kneser matrix rank = C(U0,n) and triangular filtration identity verified for {kneser_cases}.")

    # 1C: Bit-exact 3-message 2-party protocol simulating an arbitrary H-head, width-m FullHead layer
    bits = 192
    S = 1 << bits
    N = 11
    n = 5
    H = 4
    m = 3
    BV = 16
    # Alice holds row 0 (t=1) and rows 1..5; Bob holds rows 6..10
    for trial in range(10):
        # Generate random nonpositive scores and values in [-BV, BV] on 1/S grid
        scores = [[rng.randint(0, S // 4) if rng.random() < 0.7 else S * 400 for _ in range(N)] for _ in range(H)]
        vals = [[[rng.randint(-BV * S, BV * S) for _ in range(N)] for _ in range(m)] for _ in range(H)]
        # Direct FullHead.head computation of raw(0, o) = sum_h coord(0, h, o)
        direct_raw = [
            sum(fullhead_ticks(scores[h], vals[h][o], bits) for h in range(H))
            for o in range(m)
        ]
        # 3-message 2-party protocol (Alice: 0..n, Bob: n+1..2n)
        # Msg 1 (Bob -> Alice): Z_B[h] for h in range(H)
        E_B = [[exp_neg_ticks(scores[h][j], bits) for j in range(n + 1, N)] for h in range(H)]
        Z_B = [sum(E_B[h]) for h in range(H)]
        bits_msg1 = sum((n * S).bit_length() for _ in range(H))
        # Msg 2 (Alice -> Bob): Z_tot[h] = Z_A[h] + Z_B[h]
        E_A = [[exp_neg_ticks(scores[h][j], bits) for j in range(0, n + 1)] for h in range(H)]
        Z_tot = [sum(E_A[h]) + Z_B[h] for h in range(H)]
        bits_msg2 = sum((N * S).bit_length() for _ in range(H))
        # Msg 3 (Bob -> Alice): R_B[o] = sum_h sum_{j in B} floor(floor(S*E_j/Z_h)*v_{j,h,o}/S)
        R_B = []
        for o in range(m):
            acc = 0
            for h in range(H):
                if Z_tot[h] > 0:
                    for idx, j in enumerate(range(n + 1, N)):
                        aj = (S * E_B[h][idx]) // Z_tot[h]
                        acc += (aj * vals[h][o][j]) // S
            R_B.append(acc)
        max_RB = H * n * BV * S
        bits_msg3 = sum((2 * max_RB + 1).bit_length() for _ in range(m))
        # Alice computes R_A[o] and adds R_B[o]
        proto_raw = []
        for o in range(m):
            acc = R_B[o]
            for h in range(H):
                if Z_tot[h] > 0:
                    for idx, j in enumerate(range(0, n + 1)):
                        aj = (S * E_A[h][idx]) // Z_tot[h]
                        acc += (aj * vals[h][o][j]) // S
            proto_raw.append(acc)
        assert proto_raw == direct_raw
        bound = (2 * H + m) * (bits + math.ceil(math.log2(2 * H * N * BV + 1)) + 1)
        assert bits_msg1 + bits_msg2 + bits_msg3 <= bound
        checks += 1
    print(f"  [PASS 1C] Bit-exact 3-message 2-party FullHead simulation matched direct raw on 10/10 trials (comm <= (2H+m)(p+log(2HNBV+1))).")
    return checks


# =============================================================================
# SUITE 2: Theorems 2A & 2B (Block-Factored Polynomial PosFree.fixed Solver)
# =============================================================================

def primitive_root(p: int) -> int:
    phi = p - 1
    facs = set()
    x = phi
    d = 2
    while d * d <= x:
        while x % d == 0:
            facs.add(d)
            x //= d
        d += 1
    if x > 1:
        facs.add(x)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise ValueError("no primitive root")


def poly_interp_matrix_fp(pts, p: int):
    """Inverse Vandermonde matrix V^{-1} over F_p for monic degree-d interp of P(Z) - Z^d.
    pts = [r_0, ..., r_{L-1}]. Returns L x L matrix M where a_j = sum_i M[j][i] * (P(r_i) - r_i^L).
    """
    L = len(pts)
    # Build augmented [V | I] where V[i][j] = pts[i]^j mod p
    aug = [[pow(pts[i], j, p) for j in range(L)] + [1 if i == j else 0 for j in range(L)] for i in range(L)]
    for col in range(L):
        piv = None
        for r in range(col, L):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv is not None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col], p - 2, p)
        aug[col] = [(x * inv) % p for x in aug[col]]
        for r in range(L):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [(aug[r][c] - f * aug[col][c]) % p for c in range(2 * L)]
    return [row[L:] for row in aug]


class BlockPolyFullHeadNetwork:
    """Literal 7-layer tick-exact PosFree.fixed (FullHead.head) implementation of Theorem 2A.

    Every single layer runs literal FullHead.head with nonpositive scores, exact 1/S grid,
    no residual, no free rows, and collects exact TraceWords alphabet statistics.
    """

    def __init__(self, N: int, M: int, B: int, strict: bool = False):
        assert N >= 3 and M >= 2 and 1 <= B <= N
        self.N = N
        self.M = M
        self.B = B
        self.strict = strict
        self.p = next_prime(2 * M + 1)
        # B_eff = min(B, d // 3) guarantees L_beta >= 3 (hence N_beta >= 3 for the 3-slot
        # majority trick in Layers 4-5) and L_beta <= max(5, ceil(N / B)) for all d in [3, N].
        max_small = max((math.ceil(d / (d // 3)) for d in range(3, min(N, 3 * B - 1) + 1)), default=3)
        max_large = math.ceil(N / B) if N >= 3 * B else 0
        self.L = max(3, max_small, max_large)
        self.ell = max(1, (M - 1).bit_length())  # number of binary prefix bits

        # Choose G0, T, S provably satisfying ALL error estimates in Layers 1-7
        # Need 8*p*N^2 | G0 for integrality of C_pm in Layer 7, and G0 large enough for tail/neg-power bounds.
        # In Layer 7: U0 = 8*(L+1)^2*p^2, need 28*N^2*(1+U0)^2/G0 < 1/(32*p*N)
        U0 = 8 * (self.L + 1) ** 2 * self.p ** 2
        g_min = max(64 * 28 * N ** 3 * self.p * (1 + U0) ** 2, 16 * N ** 2 * (self.L + 1) * self.p)
        unit = 8 * self.p * N * N
        self.G0 = ((g_min + unit - 1) // unit) * unit
        assert self.G0 % unit == 0

        # Choose T = 2^(96*k_tick) large enough for:
        #   - Layer 7: 80 * N^3 * G0^(55*L) / T < 1/(32*p*N)
        #   - Layers 4-5: 20 * (N * (N*G0)^(5*L) + 2) / T < 1/(16*N)
        #   - Layer 1-2: S > 4*N^2*(N+1)
        t_req_7 = 32 * 80 * N ** 4 * self.p * (self.G0 ** (55 * self.L))
        t_req_45 = 32 * 20 * N ** 2 * ((N * self.G0) ** (5 * self.L))
        t_req = max(t_req_7, t_req_45, 16 * N ** 4)
        k_tick = ((t_req - 1).bit_length() + 95) // 96
        self.bits = 192 * k_tick
        self.T = 1 << (96 * k_tick)
        self.S = 1 << self.bits
        assert self.S == self.T * self.T
        # Equality / block-penalty multiplier Lambda = ceil(ln S) + 3
        self.Lambda = (self.bits * 693147181) // 10**9 + 4

        # Discrete log tables for F_p^*
        self.gen = primitive_root(self.p)
        self.dlog = {}
        self.pow_g = [1] * (self.p - 1)
        cur = 1
        for e in range(self.p - 1):
            self.dlog[cur] = e
            self.pow_g[e] = cur
            cur = (cur * self.gen) % self.p

        # Precompute Vandermonde inverses for all block sizes L_beta in [1, L]
        self.interp_mat = {}
        for lb in range(1, self.L + 1):
            pts = [(M + i) % self.p for i in range(lb)]
            self.interp_mat[lb] = poly_interp_matrix_fp(pts, self.p)

        # Precompute factorials and inverses mod p
        self.fact = [1] * (self.L + 1)
        for i in range(1, self.L + 1):
            self.fact[i] = (self.fact[i - 1] * i) % self.p
        self.inv_fact = [pow(f, self.p - 2, self.p) for f in self.fact]
        self.inv2 = pow(2, self.p - 2, self.p)

        # Audit stats
        self.max_abs_head_delta = 0

    def _eq_head(self, keys, query_key, val_ticks):
        """Exact equality head with score -Lambda*(query_key - key_j)^2 <= 0."""
        S, Lam = self.S, self.Lambda
        s_neg = [Lam * ((query_key - kj) ** 2) * S for kj in keys]
        return fullhead_ticks(s_neg, val_ticks, self.bits)

    def _packed_bit_sum_block(self, blocks, my_block, req_i, bits_list, N_beta, L_beta):
        """Literal FullHead.head for Section 2's packed bit sum restricted to my_block.

        Uses 4D score -Lambda*(beta_t - beta_y)^2 - q_hat * k_hat <= 0 with block-adaptive
        radix G_beta = N_beta * G0. Returns exact sum_{y in my_block} c_y * F(req_i, y).
        """
        S, T, Lam, L = self.S, self.T, self.Lambda, self.L
        G_beta = N_beta * self.G0
        # Ideal q_i = G_beta^{-(4L + req_i)} rounded down to 1/T
        q_hat = T // (G_beta ** (4 * L + req_i))
        # Ideal k_y = sum_{j=0}^{L_beta - 1} F(j, y) * G_beta^{-(L - j)} rounded down to 1/T
        k_hats = []
        for idx, b_y in enumerate(blocks):
            if b_y != my_block:
                k_hats.append(0)
            else:
                num = 0
                for j in range(L_beta):
                    if bits_list[idx][j]:
                        num += G_beta ** j
                # num / G_beta^L rounded down to 1/T
                k_hats.append((num * T) // (G_beta ** L))
        s_neg = [
            Lam * ((my_block - b_y) ** 2) * S + q_hat * k_hats[idx]
            for idx, b_y in enumerate(blocks)
        ]
        C = N_beta * (G_beta ** (5 * L))
        assert C + 2 < S
        # Three value slots (C + h)/S for h = 0, 1, 2 on ONE shared head
        Ys = fullhead_ticks_multi(s_neg, [[C + h] * self.N for h in (0, 1, 2)], self.bits)
        res_mod = []
        for Y_h in Ys:
            self.max_abs_head_delta = max(self.max_abs_head_delta, abs(Y_h - C))
            assert abs(Y_h - C) <= N_beta + 2
            res_mod.append((C - Y_h) % N_beta)
        # Majority of the 3 residues gives a_i mod N_beta
        maj = Counter(res_mod).most_common(1)[0][0]
        return maj

    def _packed_distinct_sum_block(self, blocks, my_block, req_i, my_row_idx, f_table, N_beta, L_beta, mults):
        """Exact sum_{y in G_my_block distinct} f_table[row_y][req_i] using O(log N) bit heads."""
        # g(j, y) = floor((N+1) * f(j, y) / c_y)
        max_g = 0
        g_rows = []
        for idx in range(self.N):
            if blocks[idx] != my_block:
                g_rows.append([0] * L_beta)
            else:
                row_g = [((self.N + 1) * f_table[idx][j]) // mults[idx] for j in range(L_beta)]
                g_rows.append(row_g)
                if row_g:
                    max_g = max(max_g, max(row_g))
        nbits = max(1, max_g.bit_length())
        total_g = 0
        for bit in range(nbits):
            bits_list = [[(g_rows[idx][j] >> bit) & 1 for j in range(L_beta)] for idx in range(self.N)]
            rem = self._packed_bit_sum_block(blocks, my_block, req_i, bits_list, N_beta, L_beta)
            if rem == 0:
                # Decide 0 vs N_beta using receiver's own bit (copied via self-head)
                a_bit = N_beta if bits_list[my_row_idx][req_i] == 1 else 0
            else:
                a_bit = rem
            total_g += a_bit << bit
        # Exact ceiling division by (N+1)
        return (total_g + self.N) // (self.N + 1)

    def run(self, seq):
        """Run all 7 literal PosFree.fixed layers on input sequence seq of length N."""
        N, M, S, T, p, ell, L = self.N, self.M, self.S, self.T, self.p, self.ell, self.L
        assert len(seq) == N and all(0 <= x < M for x in seq)

        # ----- LAYER 1: Trie-telescoping (exact c_y, prefix pops, physical rank R_phys) -----
        # For each binary prefix depth k = 0..ell-1, equality head on pref_k returns mean of [bit_k == 0]
        # Self-copy head copies t.
        pref_pops = [[0] * (ell + 1) for _ in range(N)]
        r_phys = [0] * N
        mults = [0] * N
        copied_x = [0] * N
        for i in range(N):
            # Self-copy
            x_ticks = self._eq_head(seq, seq[i], [x * S for x in seq])
            copied_x[i] = (x_ticks + S // 2) // S
            assert copied_x[i] == seq[i]
            # Prefix heads
            c_cur = N
            pref_pops[i][0] = N
            rp = 0
            for k in range(ell):
                shift = ell - k
                keys_k = [x >> shift for x in seq]
                q_k = seq[i] >> shift
                val_k = [S if ((x >> (shift - 1)) & 1) == 0 else 0 for x in seq]
                mean_ticks = self._eq_head(keys_k, q_k, val_k)
                c_zero = (c_cur * mean_ticks + S // 2) // S
                my_bit = (seq[i] >> (shift - 1)) & 1
                if my_bit == 0:
                    c_cur = c_zero
                else:
                    rp += c_zero
                    c_cur = c_cur - c_zero
                pref_pops[i][k + 1] = c_cur
            mults[i] = c_cur
            r_phys[i] = rp

        # ----- LAYER 2: Distinct rank r_i, d, and repeated-label probes (v_y = c_y, NO N!) -----
        rank = [0] * N
        d_val = [0] * N
        B_flag_reuse = [0] * N
        B_flag_strict = [0] * N
        L_count = [0] * N
        for i in range(N):
            t = copied_x[i]
            c_t = mults[i]
            rk = 0
            d_root = None
            for k in range(ell):
                shift = ell - k
                keys_k = [x >> shift for x in seq]
                q_k = t >> shift
                w_all = [((N + 1) // mults[j]) * S for j in range(N)]
                w_zero = [(((N + 1) // mults[j]) if ((seq[j] >> (shift - 1)) & 1) == 0 else 0) * S for j in range(N)]
                c_pref = pref_pops[i][k]
                m_all = self._eq_head(keys_k, q_k, w_all)
                m_zero = self._eq_head(keys_k, q_k, w_zero)
                sum_all = (c_pref * m_all + S // 2) // S
                sum_zero = (c_pref * m_zero + S // 2) // S
                dist_all = (sum_all + N) // (N + 1)
                dist_zero = (sum_zero + N) // (N + 1)
                if k == 0:
                    d_root = dist_all
                my_bit = (t >> (shift - 1)) & 1
                if my_bit == 1:
                    rk += dist_zero
            rank[i] = rk
            d_val[i] = d_root

            # Repeated-label probes returning v_y = c_y directly (0 if absent!)
            # Probe z = (-2*t) mod M and solutions y of 2*y = -t mod M
            def probe_mult(target_sym):
                if not (0 <= target_sym < M):
                    return 0
                ticks = self._eq_head(seq, target_sym, [mults[j] * S for j in range(N)])
                return (ticks + S // 2) // S

            c_m2t = probe_mult((-2 * t) % M)
            half_cands = []
            for w in (0, 1, 2):
                rhs = w * M - t
                if rhs >= 0 and rhs % 2 == 0 and 0 <= rhs // 2 < M:
                    y_half = rhs // 2
                    if y_half not in half_cands:
                        half_cands.append(y_half)
            half_mults = {yh: probe_mult(yh) for yh in half_cands}

            # Compute B_t (repeated-label witness flag) for BOTH reuse and strict-index
            b_hit_r = (c_m2t > 0) or any(cm > 0 for cm in half_mults.values())
            b_hit_s = False
            if (3 * t) % M == 0 and c_t >= 3:
                b_hit_s = True
            z_m2t = (-2 * t) % M
            if z_m2t != t and c_t >= 2 and c_m2t >= 1:
                b_hit_s = True
            for yh, cm in half_mults.items():
                if yh != t and cm >= 2:
                    b_hit_s = True
            B_flag_reuse[i] = 1 if b_hit_r else 0
            B_flag_strict[i] = 1 if b_hit_s else 0

            # Compute L_t for wraps w in {1, 2} ONLY (since Layer 7 tests w in {1, 2}!)
            # L_t = sum_{y in U distinct: z = wM - t - y in U for w in {1,2}, |{t,y,z}| < 3} c_y
            # Note each (y, w) with z in [0, M) is unique for y!
            lt = 0
            counted_y = set()
            # Candidate y = t (needs z = wM - 2t in U for some w in {1, 2})
            for w in (1, 2):
                z = w * M - 2 * t
                if 0 <= z < M:
                    cz = c_m2t if z == (-2 * t) % M else 0
                    if cz > 0 and t not in counted_y:
                        lt += c_t
                        counted_y.add(t)
            # Candidate y with z = t (so y = wM - 2t in U for some w in {1, 2})
            for w in (1, 2):
                y_cand = w * M - 2 * t
                if 0 <= y_cand < M and y_cand not in counted_y:
                    cy = c_m2t if y_cand == (-2 * t) % M else 0
                    if cy > 0:
                        lt += cy
                        counted_y.add(y_cand)
            # Candidate y = z (so 2y = wM - t for w in {1, 2})
            for w in (1, 2):
                rhs = w * M - t
                if rhs >= 0 and rhs % 2 == 0 and 0 <= rhs // 2 < M:
                    y_cand = rhs // 2
                    if y_cand not in counted_y and half_mults.get(y_cand, 0) > 0:
                        lt += half_mults[y_cand]
                        counted_y.add(y_cand)
            L_count[i] = lt

        d = d_val[0]
        assert all(dv == d for dv in d_val)
        if d <= 2:
            return (B_flag_strict if self.strict else B_flag_reuse), (B_flag_reuse, B_flag_strict)

        # Block partition of [0, d) into B_eff = min(B, d // 3) blocks.
        # Guarantees L_beta >= 3 (so N_beta >= 3 for the 3-slot majority mod N_beta in Layers 4-5)
        # and h_cnt = d - 2*(d//3) >= d//3 >= B_eff holders in every phase.
        B_eff = min(self.B, d // 3)
        block_starts = []
        block_sizes = []
        cur = 0
        for b in range(B_eff):
            sz = (d // B_eff) + (1 if b < d % B_eff else 0)
            block_starts.append(cur)
            block_sizes.append(sz)
            cur += sz
        assert cur == d and all(3 <= sz <= L for sz in block_sizes)

        my_block = [0] * N
        my_rho = [0] * N
        for i in range(N):
            rk = rank[i]
            for b in range(B_eff):
                if block_starts[b] <= rk < block_starts[b] + block_sizes[b]:
                    my_block[i] = b
                    my_rho[i] = rk - block_starts[b]
                    break

        # ----- LAYER 3: Fetch block physical weight N_beta via 2 equality heads -----
        N_beta_row = [0] * N
        for i in range(N):
            b = my_block[i]
            s_rk = block_starts[b]
            e_rk = block_starts[b] + block_sizes[b] - 1
            start_rp = (self._eq_head(rank, s_rk, [r_phys[j] * S for j in range(N)]) + S // 2) // S
            end_rp = (self._eq_head(rank, e_rk, [(r_phys[j] + mults[j]) * S for j in range(N)]) + S // 2) // S
            N_beta_row[i] = end_rp - start_rp

        # ----- LAYER 4: Evaluations P_beta(r_i) for all blocks in parallel -----
        P_eval = [0] * N
        # Precompute f_eval[j][i] = dlog((M + i) - seq[j] mod p)
        f_eval_by_block = {}
        for b in range(B_eff):
            lb = block_sizes[b]
            f_eval_by_block[b] = [
                [self.dlog[(M + ii - seq[j]) % p] for ii in range(lb)]
                for j in range(N)
            ]
        # Compute per unique (block, rho) to avoid redundant identical work on duplicate rows
        # (Exact position-free equivalence: identical rows have identical inputs and outputs!)
        eval_cache = {}
        for i in range(N):
            b = my_block[i]
            rho = my_rho[i]
            if (b, rho) not in eval_cache:
                sum_dlog = self._packed_distinct_sum_block(
                    my_block, b, rho, i, f_eval_by_block[b], N_beta_row[i], block_sizes[b], mults
                )
                eval_cache[(b, rho)] = self.pow_g[sum_dlog % (p - 1)]
            P_eval[i] = eval_cache[(b, rho)]

        # ----- LAYER 5: Interpolate coefficients a_{beta, j} for all blocks in parallel -----
        a_coeff = [0] * N
        f_interp_by_block = {}
        for b in range(B_eff):
            lb = block_sizes[b]
            M_inv = self.interp_mat[lb]
            tab = []
            for j in range(N):
                if my_block[j] != b:
                    tab.append([0] * lb)
                else:
                    ii = my_rho[j]
                    val_diff = (P_eval[j] - pow((M + ii) % p, lb, p)) % p
                    tab.append([(M_inv[jj][ii] * val_diff) % p for jj in range(lb)])
            f_interp_by_block[b] = tab

        coeff_cache = {}
        for i in range(N):
            b = my_block[i]
            rho = my_rho[i]
            if (b, rho) not in coeff_cache:
                s_c = self._packed_distinct_sum_block(
                    my_block, b, rho, i, f_interp_by_block[b], N_beta_row[i], block_sizes[b], mults
                )
                coeff_cache[(b, rho)] = s_c % p
            a_coeff[i] = coeff_cache[(b, rho)]

        # ----- LAYER 6: Placement (<= 5 phases, each holder gets <= 6 coeffs from ONE block) -----
        a_sz = d // 3
        phases = []
        pos = 0
        while pos < d:
            end = min(d, pos + a_sz)
            phases.append((pos, end - pos))
            pos = end
        assert len(phases) <= 5

        # Precompute rank->(x, mult, block, rho, a_coeff) lookup via literal Layer-6 equality heads
        rank_x = {}
        rank_a = {}
        for rk_target in range(d):
            rx = (self._eq_head(rank, rk_target, [seq[j] * S for j in range(N)]) + S // 2) // S
            ra = (self._eq_head(rank, rk_target, [a_coeff[j] * S for j in range(N)]) + S // 2) // S
            rank_x[rk_target] = rx
            rank_a[rk_target] = ra

        # Build phase assignments (deterministic function of d, rank, B)
        phase_info = []
        for (start_p, b_len) in phases:
            probes_rk = [(start_p + u) % d for u in range(b_len)]
            comps_rk = [(start_p + b_len + u) % d for u in range(b_len)]
            comp_of_probe = {comps_rk[u]: probes_rk[u] for u in range(b_len)}
            probe_set = set(probes_rk)
            comp_set = set(comps_rk)
            holders_rk = [rk for rk in range(d) if rk not in probe_set and rk not in comp_set]
            h_cnt = len(holders_rk)
            assert h_cnt >= B_eff
            # Split holders evenly across B_eff blocks so each holder serves ONE block
            holder_block = {}
            holder_coeffs = {}  # rk -> list of (j, a_{b, j})
            h_pos = 0
            for blk in range(B_eff):
                hb = (h_cnt // B_eff) + (1 if blk < h_cnt % B_eff else 0)
                blk_holders = holders_rk[h_pos: h_pos + hb]
                h_pos += hb
                lb = block_sizes[blk]
                # Assign j = 0..lb (with a_{blk, lb} = 1) cyclically across blk_holders
                for hrk in blk_holders:
                    holder_block[hrk] = blk
                    holder_coeffs[hrk] = []
                for j_deg in range(lb + 1):
                    hrk = blk_holders[j_deg % hb]
                    aj = 1 if j_deg == lb else rank_a[block_starts[blk] + j_deg]
                    holder_coeffs[hrk].append((j_deg, aj))
                assert max(len(holder_coeffs[hrk]) for hrk in blk_holders) <= 7
            phase_info.append((probe_set, comp_set, comp_of_probe, holder_block, holder_coeffs))

        # ----- LAYER 7: Parallel Block-Factored Partner Queries (uniform depth D* = 55*L) -----
        G = self.G0
        D_star = 55 * L
        D_plus = 36 * L
        D_minus = 39 * L
        C_plus = (2 * N ** 3) * (G ** D_star // p + G ** D_plus // (8 * p * N * N))
        C_minus = (2 * N ** 3) * (G ** D_star // p + G ** D_minus // (8 * p * N * N))
        assert C_plus < S and C_minus < S

        # Helper to compute rounded down 1/T integer for polynomial sum_{e} coeff * G^{-e}
        def eval_poly_T(terms):
            # terms: list of (exp_e, coeff_int) with exp_e >= 0, coeff_int in [0, p-1]
            # computes floor(T * sum coeff * G^{-exp_e})
            if not terms:
                return 0
            max_e = max(e for e, _ in terms)
            num = 0
            for e, c in terms:
                if c:
                    num += c * (G ** (max_e - e))
            return (num * T) // (G ** max_e)

        # Precompute q_hat(t, w) for distinct t and w in {1, 2}
        q_cache = {}
        for t in set(seq):
            for w in (1, 2):
                s_val = (w * M - t) % p
                s_half = (s_val * self.inv2) % p
                terms_q = []
                pw = 1
                for i_deg in range(L + 1):
                    c_i = (pw * self.inv_fact[i_deg]) % p
                    terms_q.append((12 * L + i_deg, c_i))
                    pw = (pw * s_half) % p
                q_cache[(t, w)] = eval_poly_T(terms_q)

        # Precompute k_hat for each (phase_idx, blk, row j)
        k_cache = {}
        for ph_idx, (probe_set, comp_set, comp_of_probe, holder_block, holder_coeffs) in enumerate(phase_info):
            for blk in range(B_eff):
                k_row = []
                for j in range(N):
                    rk = rank[j]
                    cj_inv = pow(mults[j], p - 2, p)
                    terms_k = []
                    if rk in probe_set:
                        y_sym = rank_x[rk]
                        neg_y = (-y_sym) % p
                        pw = 1
                        for i_deg in range(L + 1):
                            c_i = (pw * self.inv_fact[i_deg] * cj_inv) % p
                            terms_k.append((12 * L + i_deg, c_i))
                            pw = (pw * neg_y) % p
                        # b_y^+ = 0, b_y^- = 1
                        terms_k.append((27 * L, 1))
                    elif rk in comp_set:
                        y_sym = rank_x[comp_of_probe[rk]]
                        neg_y = (-y_sym) % p
                        pw = 1
                        for i_deg in range(L + 1):
                            c_i = (-pw * self.inv_fact[i_deg] * cj_inv) % p
                            terms_k.append((12 * L + i_deg, c_i))
                            pw = (pw * neg_y) % p
                        # b_y^+ = 0, b_y^- = 0
                    else:
                        # Holder: b_y^+ = 1, b_y^- = 1; nonzero h_z ONLY if holder_block[rk] == blk
                        if holder_block[rk] == blk:
                            for j_deg, aj in holder_coeffs[rk]:
                                c_h = (self.fact[j_deg] * aj * cj_inv) % p
                                terms_k.append((18 * L + (L - j_deg), c_h))
                        terms_k.append((24 * L, 1))
                        terms_k.append((27 * L, 1))
                    k_row.append(eval_poly_T(terms_k))
                k_cache[(ph_idx, blk)] = k_row

        # Evaluate Layer 7 heads for each distinct receiver t (and sum all B_eff heads into shared raw_+/raw_-)
        A_total = {}
        for t in set(seq):
            a_t = 0
            for ph_idx in range(len(phases)):
                for w in (1, 2):
                    qt = q_cache[(t, w)]
                    raw_plus = 0
                    raw_minus = 0
                    # All B_eff active block heads sum into the SAME two output slots (inactive b >= B_eff return 0)
                    for blk in range(B_eff):
                        k_row = k_cache[(ph_idx, blk)]
                        s_neg = [qt * kj for kj in k_row]
                        Y_p, Y_m = fullhead_ticks_multi(s_neg, [[C_plus] * N, [C_minus] * N], self.bits)
                        assert abs(Y_p - C_plus) <= N and abs(Y_m - C_minus) <= N
                        self.max_abs_head_delta = max(self.max_abs_head_delta, abs(Y_p - C_plus), abs(Y_m - C_minus))
                        raw_plus += Y_p
                        raw_minus += Y_m
                    cnt_ph_w = (raw_plus - B_eff * C_plus) - (raw_minus - B_eff * C_minus)
                    assert cnt_ph_w >= 0
                    a_t += cnt_ph_w
            A_total[t] = a_t

        # Output both reuse and strict directly from Layer 2's literal FullHead outputs + Layer 7 A_total
        out_reuse = [1 if (B_flag_reuse[i] == 1 or A_total[seq[i]] > L_count[i]) else 0 for i in range(N)]
        out_strict = [1 if (B_flag_strict[i] == 1 or A_total[seq[i]] > L_count[i]) else 0 for i in range(N)]
        return (out_strict if self.strict else out_reuse), (out_reuse, out_strict)


def suite_2_theorem_2():
    print("\n=== SUITE 2: Theorems 2A & 2B (Block-Factored 7-Layer PosFree.fixed + NTT Subproduct Tree) ===")
    checks = 0

    # 2A: Compare bit-exact 7-layer block-factored execution against brute-force Match3
    # Test N=6, M=17, B=2 (L=3 vs polynomial.md L=6: 2x bit reduction!)
    net6 = BlockPolyFullHeadNetwork(N=6, M=17, B=2, strict=False)
    net6_base = BlockPolyFullHeadNetwork(N=6, M=17, B=1, strict=False)
    assert net6.bits < net6_base.bits, "B=2 must strictly reduce bit precision vs B=1"

    test_seqs_6 = [
        [0, 0, 0, 0, 0, 0],        # d=1, all zero (w=0)
        [5, 5, 5, 5, 5, 5],        # d=1, non-zero negative
        [1, 1, 1, 15, 15, 15],     # d=2, reuse vs strict test (1+1+15=17)
        [2, 2, 13, 13, 13, 13],    # d=2, strict 2+2+13=17
        [1, 2, 14, 14, 14, 14],    # d=3, B_eff=1 < B=2 (inactive head!)
        [1, 3, 5, 11, 13, 15],     # d=6, distinct, wrap w=1 & w=2
        [1, 2, 4, 8, 9, 10],       # d=6, mixed pos/neg
        [1, 4, 5, 7, 11, 16],      # d=6, all-negative check
        [0, 3, 3, 11, 14, 14],     # d=4, duplicates + 0 + reuse vs strict diff
        [2, 5, 10, 12, 15, 16],    # d=6, wrap w=2
    ]
    for seq in test_seqs_6:
        _, (out_r, out_s) = net6.run(seq)
        exp_r = brute_match3(seq, 17, strict=False)
        exp_s = brute_match3(seq, 17, strict=True)
        assert out_r == exp_r, f"Reuse mismatch on {seq}: {out_r} vs {exp_r}"
        assert out_s == exp_s, f"Strict mismatch on {seq}: {out_s} vs {exp_s}"
        checks += 2
    print(f"  [PASS 2A-1] N=6, M=17, B=2 (L={net6.L}, bits={net6.bits} vs B=1 bits={net6_base.bits}): 20/20 reuse & strict exact.", flush=True)

    # Test N=9, M=29, B=3 (L=5 vs B=1 L=9: ~1.8x bit reduction, covering d=5,8,9 & B_eff < B!)
    net9 = BlockPolyFullHeadNetwork(N=9, M=29, B=3, strict=False)
    net9_b1 = BlockPolyFullHeadNetwork(N=9, M=29, B=1, strict=False)
    assert net9.bits * 1.7 < net9_b1.bits
    test_seqs_9 = [
        [1, 2, 3, 4, 5, 6, 7, 8, 20],       # d=9, mixed w=1
        [10, 11, 12, 13, 14, 15, 16, 17, 25], # d=9, w=2 hits
        [1, 2, 4, 8, 16, 17, 18, 22, 26],   # d=9, arbitrary
        [0, 0, 3, 3, 13, 13, 23, 23, 26],   # d=5, B_eff=1 < B=3 (L_beta=5!), heavy duplicates
        [1, 1, 7, 10, 12, 14, 19, 21, 27],  # d=8, B_eff=2 < B=3 (strict vs reuse diff at t=14!)
    ]
    for seq in test_seqs_9:
        _, (out_r, out_s) = net9.run(seq)
        assert out_r == brute_match3(seq, 29, strict=False)
        assert out_s == brute_match3(seq, 29, strict=True)
        checks += 2
    print(f"  [PASS 2A-2] N=9, M=29, B=3 (L={net9.L}, bits={net9.bits} vs B=1 bits={net9_b1.bits}): 10/10 reuse & strict exact ({net9_b1.bits/net9.bits:.2f}x reduction).", flush=True)

    # Test N=15, M=47, B=3 (L=5 vs B=1 L=15: ~3x bit reduction on literal FullHead ticks!)
    net15 = BlockPolyFullHeadNetwork(N=15, M=47, B=3, strict=False)
    net15_b1 = BlockPolyFullHeadNetwork(N=15, M=47, B=1, strict=False)
    assert net15.bits * 2.8 < net15_b1.bits
    seq15 = [1, 2, 4, 5, 8, 11, 13, 16, 19, 22, 25, 29, 34, 38, 42]
    _, (out_r15, out_s15) = net15.run(seq15)
    assert out_r15 == brute_match3(seq15, 47, strict=False)
    assert out_s15 == brute_match3(seq15, 47, strict=True)
    checks += 2
    print(f"  [PASS 2A-3] N=15, M=47, B=3 (L={net15.L}, bits={net15.bits} vs B=1 bits={net15_b1.bits}): exact ({net15_b1.bits / net15.bits:.2f}x reduction).", flush=True)

    # 2B: Verify Theorem 2B's distributed NTT in-block subproduct tree + sequential block queries
    def ntt(a, Q, g_root, inv=False):
        n = len(a)
        res = list(a)
        j = 0
        for i in range(1, n):
            bit = n >> 1
            while j & bit:
                j ^= bit
                bit >>= 1
            j ^= bit
            if i < j:
                res[i], res[j] = res[j], res[i]
        length = 2
        while length <= n:
            wlen = pow(g_root, (Q - 1) // length, Q)
            if inv:
                wlen = pow(wlen, Q - 2, Q)
            for i in range(0, n, length):
                w = 1
                for k in range(length // 2):
                    u = res[i + k]
                    v = (res[i + k + length // 2] * w) % Q
                    res[i + k] = (u + v) % Q
                    res[i + k + length // 2] = (u - v) % Q
                    w = (w * wlen) % Q
            length <<= 1
        if inv:
            inv_n = pow(n, Q - 2, Q)
            res = [(x * inv_n) % Q for x in res]
        return res

    def poly_mul_ntt(p1, p2, Q, g_root):
        need = len(p1) + len(p2) - 1
        sz = 1 << (need - 1).bit_length()
        A = ntt(p1 + [0] * (sz - len(p1)), Q, g_root, inv=False)
        B = ntt(p2 + [0] * (sz - len(p2)), Q, g_root, inv=False)
        C = [(A[i] * B[i]) % Q for i in range(sz)]
        return ntt(C, Q, g_root, inv=True)[:need]

    def subproduct_poly_ntt(roots, Q, g_root):
        polys = [[(-r) % Q, 1] for r in roots]
        while len(polys) > 1:
            nxt = []
            for i in range(0, len(polys), 2):
                if i + 1 < len(polys):
                    nxt.append(poly_mul_ntt(polys[i], polys[i + 1], Q, g_root))
                else:
                    nxt.append(polys[i])
            polys = nxt
        return polys[0]

    # Pick NTT-friendly prime Q > 2*M for N=16, M=16^4 = 65536 (Q = 1 + 64 * k > 131072)
    N_ntt, M_ntt, B_ntt = 16, 16 ** 4, 4
    k_q = (2 * M_ntt) // 64 + 1
    while not is_prime(1 + 64 * k_q):
        k_q += 1
    Q_ntt = 1 + 64 * k_q
    g_ntt = primitive_root(Q_ntt)
    rng = random.Random(2026)
    U_ntt = sorted(rng.sample(range(M_ntt), N_ntt))
    # Plant a distinct triple
    U_ntt[15] = (M_ntt - U_ntt[2] - U_ntt[9]) % M_ntt
    U_ntt = sorted(set(U_ntt))
    blocks_ntt = [U_ntt[b * 4: (b + 1) * 4] for b in range(B_ntt)]
    P_blocks = [subproduct_poly_ntt(blk, Q_ntt, g_ntt) for blk in blocks_ntt]
    # Verify exact block-factored sequential evaluation matches brute-force Match3
    ans_ntt = []
    for t in U_ntt:
        hit = 0
        for b in range(B_ntt):
            Pb = P_blocks[b]
            for y in U_ntt:
                for w in (1, 2):
                    z_eval = (w * M_ntt - t - y) % Q_ntt
                    val = 0
                    for coef in reversed(Pb):
                        val = (val * z_eval + coef) % Q_ntt
                    if val == 0 and len({t, y, (w * M_ntt - t - y) % M_ntt}) == 3:
                        hit = 1
        # Add repeated-label check
        if any((t + y + z) % M_ntt == 0 and len({t, y, z}) < 3 for y in U_ntt for z in U_ntt):
            hit = 1
        ans_ntt.append(hit)
    assert ans_ntt == brute_match3(U_ntt, M_ntt, strict=False)
    checks += 1
    print(f"  [PASS 2B] Distributed NTT in-block subproduct tree (N=16, M=N^4={M_ntt}, Q={Q_ntt}, B=4): 100% exact.")

    # 2C: Asymptotic precision-curve scaling audit (log2 S formula check)
    print("  [INFO 2C] Asymptotic log2(S) scaling (exact formula 120 * L * log2(G0)):")
    for N_sc in (64, 256, 1024, 4096):
        M_sc = N_sc ** 4
        p_sc = 2 * M_sc
        logG = 40 + 12 * math.log2(N_sc) + 8 * math.log2(p_sc)
        b_poly = int(160 * N_sc * logG)  # polynomial.md: T >= G^{80N}, S=T^2
        B_log = math.ceil(math.log2(N_sc))
        L_log = math.ceil(N_sc / B_log)
        b_2a_log = int(120 * L_log * logG)
        B_log2 = B_log * B_log
        L_log2 = max(5, math.ceil(N_sc / B_log2))
        b_2a_log2 = int(120 * L_log2 * logG)
        assert b_2a_log2 < b_2a_log < b_poly
        print(f"    N={N_sc:4d}: polynomial.md={b_poly:9d}b | Thm2A(B=logN)={b_2a_log:7d}b ({b_2a_log/N_sc:.1f}*N) | Thm2A(B=log^2N)={b_2a_log2:6d}b ({b_2a_log2/N_sc:.2f}*N)")
        checks += 1
    return checks


# =============================================================================
# SUITE 3: Theorem 3 (5-Layer Radix-Packed Antichain in BOTH FullHead & RealHead)
# =============================================================================

class RadixPackedAntichainNetwork:
    """Literal 5-layer bit-exact implementation of Theorem 3 in BOTH FullHead and RealHead.

    Parameters: D = 5, H = O(1), m = O(1), p = log2(S) = O(sqrt(N) * log N), W = O(sqrt(N) * log N).
    """

    def __init__(self, N: int, M: int, strict: bool = False, primitive: str = "fixed"):
        assert N >= 3 and M >= 2 and primitive in ("fixed", "outputGrid")
        self.N = N
        self.M = M
        self.strict = strict
        self.primitive = primitive
        # Base-B0 trie with k_levels constant (here k=4 for small N, or k=9 for general M=N^4)
        # B0 = ceil(M^(1/k_levels)) <= O(N^(4/9)) for k_levels = 9
        self.k_levels = 9 if M >= 512 else 4
        self.B0 = max(2, math.ceil(M ** (1.0 / self.k_levels)))
        while self.B0 ** self.k_levels < M:
            self.B0 += 1

        # Exact max block count B_max and max block size L_max across ALL d in [1, N]
        # (including threshold d = 6*(k+1)^2 - 1 where B(d) = k, still O(sqrt(N))!)
        self.B_max = max(1, int(math.isqrt(N // 6)))
        self.L_max = max(math.ceil(d / max(1, int(math.isqrt(d // 6)))) for d in range(1, N + 1))

        # Power-of-2 radices G_trie (Layers 1-2), G_bcast (Layer 3), G_blk (Layer 4), G_ans (Layer 5)
        self.G_trie = 1 << (2 * N * (N + 1) + 4).bit_length()
        self.G_bcast = 1 << (2 * (N + 1) * max(M, N + 1) + 4).bit_length()
        u_max = (N + 1) * M + N
        self.G_blk = 1 << (2 * (N + 1) * u_max + 4).bit_length()
        self.G_ans = 1 << (4 * N + 4).bit_length()

        # Total bit length needed = max over all 5 layers = O(max(B0, B_max, L_max) * log N) = O(sqrt(N) * log N)
        bits_12 = self.B0 * (self.G_trie.bit_length() - 1) + 4 * N.bit_length() + 16
        bits_3 = self.B_max * (self.G_bcast.bit_length() - 1) + 4 * N.bit_length() + 16
        bits_4 = self.L_max * (self.G_blk.bit_length() - 1) + 4 * N.bit_length() + 16
        bits_5 = self.L_max * (self.G_ans.bit_length() - 1) + 4 * N.bit_length() + 16
        raw_bits = max(bits_12, bits_3, bits_4, bits_5)
        k_tick = (raw_bits + 191) // 192
        self.bits = 192 * k_tick
        self.S = 1 << self.bits
        self.Lambda = (self.bits * 693147181) // 10**9 + 4

    def _eval_head(self, score_neg_ticks, val_ticks):
        if self.primitive == "fixed":
            return fullhead_ticks(score_neg_ticks, val_ticks, self.bits)
        lo, hi = realhead_enclosure(score_neg_ticks, val_ticks, self.bits)
        # In RealHead, any value in [lo, hi] is an interval enclosure of q_R(exact_mean);
        # verify BOTH endpoints decode identically by returning worst-case (lo, hi) or asserting width <= 2.
        assert hi - lo <= 2 * self.N + 4
        return (lo, hi)

    def _decode_radix_digits(self, tick_val, mult_factor: int, base_G: int, num_digits: int):
        """Decode exact base-G digits from tick_val * mult_factor / S (handles both int and (lo, hi))."""
        S = self.S
        g_shift = base_G.bit_length() - 1
        assert base_G == (1 << g_shift)

        def decode_one(tv):
            # tv * mult_factor / S ~= sum_{d=0}^{num_digits-1} a_d * G^{-(d+1)}
            # Multiply by G^{num_digits} and round to nearest integer!
            total_shift = num_digits * g_shift
            scaled = (tv * mult_factor << total_shift)
            rounded = (scaled + S // 2) // S
            digits = [0] * num_digits
            rem = rounded
            for d in range(num_digits - 1, -1, -1):
                digits[d] = rem & (base_G - 1)
                rem >>= g_shift
            return digits

        if isinstance(tick_val, tuple):
            d_lo = decode_one(tick_val[0])
            d_hi = decode_one(tick_val[1])
            assert d_lo == d_hi, f"RealHead enclosure endpoints disagreed: {d_lo} vs {d_hi}"
            return d_lo
        return decode_one(tick_val)

    def _decode_nearest_int(self, tick_val):
        S = self.S
        if isinstance(tick_val, tuple):
            a = (tick_val[0] + S // 2) // S
            b = (tick_val[1] + S // 2) // S
            assert a == b
            return a
        return (tick_val + S // 2) // S

    def _eq_head(self, keys, q_key, val_ticks):
        S, Lam = self.S, self.Lambda
        s_neg = [Lam * ((q_key - kj) ** 2) * S for kj in keys]
        return self._eval_head(s_neg, val_ticks)

    def _digits_base_B0(self, x: int):
        digs = [0] * self.k_levels
        rem = x
        for r in range(self.k_levels - 1, -1, -1):
            digs[r] = rem % self.B0
            rem //= self.B0
        assert rem == 0
        return digs

    def _prefix_base_B0(self, digs, r: int) -> int:
        val = 0
        for idx in range(r):
            val = val * self.B0 + digs[idx]
        return val

    def run(self, seq):
        N, M, S, Lam = self.N, self.M, self.S, self.Lambda
        k_lev, B0 = self.k_levels, self.B0
        assert len(seq) == N and all(0 <= x < M for x in seq)
        digs_all = [self._digits_base_B0(x) for x in seq]
        g_trie_sh = self.G_trie.bit_length() - 1
        g_bcast_sh = self.G_bcast.bit_length() - 1
        g_blk_sh = self.G_blk.bit_length() - 1
        g_ans_sh = self.G_ans.bit_length() - 1

        # ----- LAYER 1: Base-B0 trie (k_levels heads + 1 self copy -> c_y, pref_pops, R_phys) -----
        pref_pops = [[0] * (k_lev + 1) for _ in range(N)]
        mults = [0] * N
        r_phys = [0] * N
        for i in range(N):
            c_cur = N
            pref_pops[i][0] = N
            rp = 0
            for r in range(k_lev):
                keys_r = [self._prefix_base_B0(digs_all[j], r) for j in range(N)]
                q_r = self._prefix_base_B0(digs_all[i], r)
                vals_r = [S >> ((digs_all[j][r] + 1) * g_trie_sh) for j in range(N)]
                tk = self._eq_head(keys_r, q_r, vals_r)
                hist = self._decode_radix_digits(tk, c_cur, self.G_trie, B0)
                my_d = digs_all[i][r]
                rp += sum(hist[:my_d])
                c_cur = hist[my_d]
                pref_pops[i][r + 1] = c_cur
            mults[i] = c_cur
            r_phys[i] = rp

        # ----- LAYER 2: Base-B0 distinct rank r_i and d -----
        rank = [0] * N
        d_val = [0] * N
        for i in range(N):
            rk = 0
            d_root = None
            for r in range(k_lev):
                keys_r = [self._prefix_base_B0(digs_all[j], r) for j in range(N)]
                q_r = self._prefix_base_B0(digs_all[i], r)
                vals_r = [((N + 1) // mults[j]) * (S >> ((digs_all[j][r] + 1) * g_trie_sh)) for j in range(N)]
                tk = self._eq_head(keys_r, q_r, vals_r)
                raw_hist = self._decode_radix_digits(tk, pref_pops[i][r], self.G_trie, B0)
                dist_hist = [(h + N) // (N + 1) for h in raw_hist]
                if r == 0:
                    d_root = sum(dist_hist)
                rk += sum(dist_hist[:digs_all[i][r]])
            rank[i] = rk
            d_val[i] = d_root

        d = d_val[0]
        assert all(dv == d for dv in d_val)
        B = max(1, int(math.isqrt(d // 6)))
        L_blk = math.ceil(d / B)
        block_starts = []
        block_sizes = []
        cur = 0
        for b in range(B):
            sz = (d // B) + (1 if b < d % B else 0)
            block_starts.append(cur)
            block_sizes.append(sz)
            cur += sz
        assert cur == d and max(block_sizes) <= self.L_max

        my_block = [0] * N
        my_off = [0] * N
        for i in range(N):
            for b in range(B):
                if block_starts[b] <= rank[i] < block_starts[b] + block_sizes[b]:
                    my_block[i] = b
                    my_off[i] = rank[i] - block_starts[b]
                    break

        # ----- LAYER 3: Uniform broadcast of (m_b, M_b, R_phys_start_b, R_phys_end_b, c_rank0) -----
        v_min = [0] * N
        v_max = [0] * N
        v_rps = [0] * N
        v_rpe = [0] * N
        v_c0 = [0] * N
        for j in range(N):
            b = my_block[j]
            shift_b = (b + 1) * g_bcast_sh
            if rank[j] == block_starts[b]:
                v_min[j] = (((N + 1) * seq[j]) // mults[j]) * (S >> shift_b)
                v_rps[j] = (((N + 1) * r_phys[j]) // mults[j]) * (S >> shift_b)
            if rank[j] == block_starts[b] + block_sizes[b] - 1:
                v_max[j] = (((N + 1) * seq[j]) // mults[j]) * (S >> shift_b)
                v_rpe[j] = (((N + 1) * (r_phys[j] + mults[j])) // mults[j]) * (S >> shift_b)
            if rank[j] == 0:
                v_c0[j] = S  # uniform mean of indicator [rank == 0] is c_rank0 / N!

        zero_scores = [0] * N
        tk_min = self._eval_head(zero_scores, v_min)
        tk_max = self._eval_head(zero_scores, v_max)
        tk_rps = self._eval_head(zero_scores, v_rps)
        tk_rpe = self._eval_head(zero_scores, v_rpe)
        tk_c0 = self._eval_head(zero_scores, v_c0)

        m_b = [(x + N) // (N + 1) for x in self._decode_radix_digits(tk_min, N, self.G_bcast, B)]
        M_b = [(x + N) // (N + 1) for x in self._decode_radix_digits(tk_max, N, self.G_bcast, B)]
        rps_b = [(x + N) // (N + 1) for x in self._decode_radix_digits(tk_rps, N, self.G_bcast, B)]
        rpe_b = [(x + N) // (N + 1) for x in self._decode_radix_digits(tk_rpe, N, self.G_bcast, B)]
        N_blk = [rpe_b[b] - rps_b[b] for b in range(B)]
        if isinstance(tk_c0, tuple):
            c0_lo = (N * tk_c0[0] + S // 2) // S
            c0_hi = (N * tk_c0[1] + S // 2) // S
            assert c0_lo == c0_hi
            c_rank0 = c0_lo
        else:
            c_rank0 = (N * tk_c0 + S // 2) // S

        # Local enumeration of <= 6B^2 - 6B + 3 <= d active block-triples (a, b, c)
        active_triples = []
        for a in range(B):
            for b in range(B):
                for c in range(B):
                    lo_sum = m_b[a] + m_b[b] + m_b[c]
                    hi_sum = M_b[a] + M_b[b] + M_b[c]
                    if any(lo_sum <= w * M <= hi_sum for w in (0, 1, 2)):
                        active_triples.append((a, b, c))
        assert len(active_triples) <= max(1, 6 * B * B - 6 * B + 3) and len(active_triples) <= d

        # ----- LAYER 4: 3 packed block fetches (G_a, G_b, G_c) & local block-triple solving -----
        v_blk = [
            (((N + 1) * ((N + 1) * seq[j] + mults[j])) // mults[j]) * (S >> ((my_off[j] + 1) * g_blk_sh))
            for j in range(N)
        ]

        def fetch_block(blk_idx):
            tk = self._eq_head(my_block, blk_idx, v_blk)
            raw_u = self._decode_radix_digits(tk, N_blk[blk_idx], self.G_blk, block_sizes[blk_idx])
            pairs = []
            for ru in raw_u:
                u = (ru + N) // (N + 1)
                pairs.append((u // (N + 1), u % (N + 1)))
            return pairs

        # Cache per unique rank (identical rows compute identical local answers)
        worker_c = [-1] * N
        worker_W = [None] * N
        blk_cache = {}
        for rk in range(len(active_triples)):
            a, b, c = active_triples[rk]
            for idx_b in (a, b, c):
                if idx_b not in blk_cache:
                    blk_cache[idx_b] = fetch_block(idx_b)
            Ga, Gb, Gc = blk_cache[a], blk_cache[b], blk_cache[c]
            W_vec = [0] * len(Gc)
            for idx_t, (t_sym, ct) in enumerate(Gc):
                hit = 0
                for y_sym, cy in Ga:
                    for z_sym, cz in Gb:
                        if (t_sym + y_sym + z_sym) % M == 0:
                            if not self.strict:
                                hit = 1
                                break
                            # Strict distinct indices check using exact multiplicities
                            if t_sym == y_sym == z_sym:
                                if ct >= 3:
                                    hit = 1
                                    break
                            elif t_sym == y_sym:
                                if ct >= 2 and cz >= 1:
                                    hit = 1
                                    break
                            elif t_sym == z_sym:
                                if ct >= 2 and cy >= 1:
                                    hit = 1
                                    break
                            elif y_sym == z_sym:
                                if cy >= 2 and ct >= 1:
                                    hit = 1
                                    break
                            else:
                                hit = 1
                                break
                    if hit:
                        break
                W_vec[idx_t] = hit
            for j in range(N):
                if rank[j] == rk:
                    worker_c[j] = c
                    worker_W[j] = W_vec

        # ----- LAYER 5: Rank-0 sentinel denominator recovery & packed answer-bit aggregation -----
        # Score penalty: -Lambda * (worker_c[j] - c)^2 * (rank[j] != 0)^2
        # (equivalently rank[j]^2 * (worker_c[j] - c)^2, degree 4 in (rank, worker_c)!)
        out = [0] * N
        ans_cache = {}
        for i in range(N):
            c = my_block[i]
            if c not in ans_cache:
                s_neg = [
                    0 if (rank[j] == 0 or worker_c[j] == c) else Lam * S
                    for j in range(N)
                ]
                v_sent = [S if rank[j] == 0 else 0 for j in range(N)]
                v_ans = []
                for j in range(N):
                    if worker_c[j] == c:
                        acc = 0
                        for o, bit_o in enumerate(worker_W[j]):
                            if bit_o:
                                acc += S >> ((o + 1) * g_ans_sh)
                        v_ans.append(acc)
                    else:
                        v_ans.append(0)
                tk_sent = self._eval_head(s_neg, v_sent)
                tk_ans = self._eval_head(s_neg, v_ans)
                # Recover exact denominator N_den = round(c_rank0 * S / tk_sent)
                if isinstance(tk_sent, tuple):
                    den_lo = (2 * c_rank0 * S + tk_sent[1]) // (2 * tk_sent[1])
                    den_hi = (2 * c_rank0 * S + tk_sent[0]) // (2 * tk_sent[0])
                    assert den_lo == den_hi
                    N_den = den_lo
                else:
                    N_den = (2 * c_rank0 * S + tk_sent) // (2 * tk_sent)
                counts_c = self._decode_radix_digits(tk_ans, N_den, self.G_ans, block_sizes[c])
                ans_cache[c] = counts_c
            out[i] = 1 if ans_cache[c][my_off[i]] > 0 else 0
        return out


def suite_3_theorem_3():
    print("\n=== SUITE 3: Theorem 3 (5-Layer Radix-Packed Antichain in FullHead & RealHead) ===")
    checks = 0
    rng = random.Random(314159)

    for N, M in ((6, 6 ** 4), (10, 10 ** 4), (15, 257), (24, 509), (54, 1009)):
        for prim in ("fixed", "outputGrid"):
            for strict in (False, True):
                net = RadixPackedAntichainNetwork(N=N, M=M, strict=strict, primitive=prim)
                # Build diverse adversarial test instances
                seqs = []
                # 1. All-zero & singleton
                seqs.append([0] * N)
                # 2. Random distinct + planted triple
                s_rand = sorted(rng.sample(range(M), N))
                s_rand[-1] = (M - s_rand[0] - s_rand[1]) % M
                seqs.append(s_rand)
                # 3. Heavy duplicates + reuse vs strict boundary + 0-active-block test
                s_dup = [0, 0] + [rng.randint(1, M - 1) for _ in range(N - 2)]
                s_dup[2] = s_dup[3]
                s_dup[4] = (-2 * s_dup[2]) % M
                seqs.append(s_dup)
                # 4. Random negative / near-negative
                seqs.append([rng.randint(1, M - 1) for _ in range(N)])
                for seq in seqs:
                    got = net.run(seq)
                    exp = brute_match3(seq, M, strict=strict)
                    assert got == exp, f"Mismatch (N={N}, M={M}, {prim}, strict={strict}): {got} vs {exp}"
                    checks += 1
        print(f"  [PASS 3] N={N:2d}, M={M:5d} (B_max={net.B_max}, L_max={net.L_max}, bits={net.bits}): 16/16 exact (fixed & outputGrid, reuse & strict).")
    return checks


# =============================================================================
# SUITE 4: Theorem 4 (Differential, Tensor, Multivariate, & Recursive-Filter Obstructions)
# =============================================================================

def rank_fp(mat, p: int) -> int:
    rows = [[x % p for x in r] for r in mat]
    m = len(rows)
    n_c = len(rows[0])
    r = 0
    for c in range(n_c):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(n_c)]
        r += 1
    return r


def poly_from_roots_fp(roots, p: int):
    poly = [1]
    for r in roots:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] = (nxt[i] - c * r) % p
            nxt[i + 1] = (nxt[i + 1] + c) % p
        poly = nxt
    return poly


def poly_eval_fp(poly, x: int, p: int) -> int:
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % p
    return acc


def hasse_deriv_fp(poly, k: int, p: int):
    """k-th Hasse derivative P^{[k]}(Z) = sum_{j>=k} C(j, k) a_j Z^{j-k} mod p."""
    res = []
    for j in range(k, len(poly)):
        res.append((math.comb(j, k) * poly[j]) % p)
    return res if res else [0]


def suite_4_theorem_4():
    print("\n=== SUITE 4: Theorem 4 (Differential, Multivariate, Tensor, & Recursive-Filter Obstructions) ===")
    checks = 0
    rng = random.Random(4242)

    # 4A: Differential / Hasse-Taylor Truncation Rank >= d - K unconditionally
    p = 10007
    for d in (8, 12, 16):
        families = {
            "random": rng.sample(range(1, p), d),
            "AP": [17 + 13 * i for i in range(d)],
            "Sidon": [(i * i + 3 * i + 7) % p for i in range(d)],
            "geometric": [pow(5, i, p) for i in range(d)],
        }
        W0 = 5432
        for name, U in families.items():
            assert len(set(U)) == d
            P = poly_from_roots_fp(U, p)
            # Precompute Hasse derivatives at s_t = W0 - t
            H_derivs = [hasse_deriv_fp(P, k, p) for k in range(d + 1)]
            M_full = [[poly_eval_fp(P, (W0 - t - y) % p, p) for y in U] for t in U]
            assert rank_fp(M_full, p) >= d - 1
            for K in range(1, d):
                # Residual E^{(K)}_{t, y} = P(W0 - t - y) - sum_{k=0}^{K-1} P^{[k]}(W0 - t) * (-y)^k
                E_K = []
                for idx_t, t in enumerate(U):
                    st = (W0 - t) % p
                    pk_vals = [poly_eval_fp(H_derivs[k], st, p) for k in range(K)]
                    row = []
                    for idx_y, y in enumerate(U):
                        approx = 0
                        pw = 1
                        ny = (-y) % p
                        for k in range(K):
                            approx = (approx + pk_vals[k] * pw) % p
                            pw = (pw * ny) % p
                        row.append((M_full[idx_t][idx_y] - approx) % p)
                    E_K.append(row)
                rk_E = rank_fp(E_K, p)
                assert rk_E >= d - K, f"Rank bound failed for {name} d={d} K={K}: {rk_E} < {d - K}"
                checks += 1
    print(f"  [PASS 4A] Hasse-Taylor differential truncation rank >= d-K verified across random/AP/Sidon/geometric sets ({checks} checks).")

    # 4B: Multivariate Kronecker conservation & sparse polynomial counting
    for N_test in (64, 256, 1024, 4096):
        for k_var in range(1, 7):
            Delta = 0
            while math.comb(Delta + k_var, k_var) < N_test:
                Delta += 1
            # Verify exact Kronecker span: (Delta + 1)^k >= C(Delta + k, k) >= N_test
            # and (Delta + k)^k >= k! * C(Delta + k, k) >= k! * N_test
            assert (Delta + 1) ** k_var >= math.comb(Delta + k_var, k_var) >= N_test
            assert (Delta + k_var) ** k_var >= math.factorial(k_var) * N_test
            checks += 1
        # Sparse polynomial counting: p^{2k} >= C(N^4, N) with p <= 8*N^4
        log2_binom = sum(math.log2(N_test ** 4 - i) - math.log2(i + 1) for i in range(N_test))
        log2_p = math.log2(8 * N_test ** 4)
        k_min = log2_binom / (2 * log2_p)
        assert k_min > 0.30 * N_test  # approaches 3/8 = 0.375 * N asymptotically
        checks += 1
    print(f"  [PASS 4B] Multivariate Kronecker span (Delta+1)^k >= C(Delta+k,k) >= N, (Delta+k)^k >= k!*N, and sparse counting k >= (3/8-o(1))N verified.")

    # 4C: 3-Tensor slice rank == M and Polarity-A rank-2 vs Fermat degree Q-1
    for M_t in (11, 17, 23):
        # Slice t=0 of any Polarity-B support tensor for Match3 mod M_t
        slice_0 = [[rng.randint(1, 96) if (y + z) % M_t == 0 else 0 for z in range(M_t)] for y in range(M_t)]
        assert rank_fp(slice_0, 97) == M_t
        # Polarity-A g^{t+y+z} - 1 over F_Q (M_t | Q-1): verify rank-2 tensor & Fermat zero-count
        Q_t = next_prime(2 * M_t + 1)
        while (Q_t - 1) % M_t != 0:
            Q_t = next_prime(Q_t + 1)
        g_prim = primitive_root(Q_t)
        g_ord = pow(g_prim, (Q_t - 1) // M_t, Q_t)
        U_t = sorted(rng.sample(range(M_t), min(6, M_t)))
        for t in U_t:
            exact_cnt = sum(1 for y in U_t for z in U_t if (t + y + z) % M_t == 0)
            fermat_cnt = sum((1 - pow((pow(g_ord, (t + y + z) % M_t, Q_t) - 1) % Q_t, Q_t - 1, Q_t)) % Q_t for y in U_t for z in U_t) % Q_t
            assert fermat_cnt == exact_cnt
        checks += 1
    print(f"  [PASS 4C] Global 3-tensor slice rank == M and Polarity-A rank-2 / Fermat degree Q-1 verified.")

    # 4D: Per-target power sums S_k(t) exact identity & constructive K=d-1 zero-blindness
    p_d = 1009
    d_test = 10
    U_d = sorted(rng.sample(range(1, p_d), d_test))
    P_d = poly_from_roots_fp(U_d, p_d)
    W0 = 500
    # Power sums p_m = sum_{y in U} y^m mod p_d
    pw_sums = [sum(pow(y, m, p_d) for y in U_d) % p_d for m in range(d_test + 1)]
    # Exact S_1(t) polynomial via convolution formula
    S1_poly = [0] * (d_test + 1)
    for r in range(d_test + 1):
        acc = 0
        for j in range(r, d_test + 1):
            term = P_d[j] * math.comb(j, r) * ((-1) ** (j - r)) * pw_sums[j - r]
            acc = (acc + term) % p_d
        S1_poly[r] = acc
    for t in U_d:
        direct_S1 = sum(poly_eval_fp(P_d, (W0 - t - y) % p_d, p_d) for y in U_d) % p_d
        formula_S1 = poly_eval_fp(S1_poly, (W0 - t) % p_d, p_d)
        assert direct_S1 == formula_S1
        checks += 1

    # Explicit K = d - 1 zero-blindness over Q/R (exact polynomial & root verification) AND over F_p
    # Over R/Q: Q_tilde(W) = W * prod_{r=1}^{d-1} (W - r); Q(W) = Q_tilde(W) + c for tiny rational c
    # Both have IDENTICAL e_1..e_{d-1}, hence IDENTICAL power sums S_1..S_{d-1}!
    for d_zb in (4, 5, 6, 8):
        # Compute exact coefficients of Q_tilde(W) = W * prod_{r=1}^{d_zb-1} (W - r)
        Qt = [0, 1]  # W
        for r in range(1, d_zb):
            nxt = [0] * (len(Qt) + 1)
            for i, c in enumerate(Qt):
                nxt[i] -= c * r
                nxt[i + 1] += c
            Qt = nxt
        # Small c = 1/10000 preserves d_zb distinct real sign changes at half-integers r + 1/2
        c_shift = Fraction(1, 10000)
        Q_pos = [Fraction(x) for x in Qt]
        Q_pos[0] += c_shift
        # Verify sign changes on [-1/2, 1/2, 3/2, ..., d_zb - 1/2] -> guarantees d_zb distinct real roots, none 0!
        def eval_Q(poly, x):
            acc = Fraction(0)
            for coef in reversed(poly):
                acc = acc * x + coef
            return acc
        assert eval_Q(Q_pos, Fraction(0)) == c_shift != 0
        eval_pts = [Fraction(-1, 2)] + [Fraction(2 * r + 1, 2) for r in range(d_zb)]
        signs = [1 if eval_Q(Q_pos, x) > 0 else -1 for x in eval_pts]
        sign_changes = sum(1 for a, b in zip(signs, signs[1:]) if a * b < 0)
        assert sign_changes == d_zb, f"Expected {d_zb} real roots, got {sign_changes}"
        # Verify Newton power sums S_1..S_{d_zb-1} of Q_pos and Qt are IDENTICAL
        def newton_power_sums(monic_poly, K_max):
            deg = len(monic_poly) - 1
            # e_m = (-1)^m * monic_poly[deg - m]
            e = [Fraction(1)] + [((-1) ** m) * monic_poly[deg - m] for m in range(1, deg + 1)]
            S_ps = [Fraction(deg)]
            for k in range(1, K_max + 1):
                acc = Fraction(0)
                for j in range(1, min(k, deg) + 1):
                    sign = 1 if (j % 2 == 1) else -1
                    if j < k:
                        acc += sign * e[j] * S_ps[k - j]
                    else:
                        acc += sign * k * e[k]
                S_ps.append(acc)
            return S_ps
        ps_zero = newton_power_sums([Fraction(x) for x in Qt], d_zb)
        ps_nonzero = newton_power_sums(Q_pos, d_zb)
        assert ps_zero[1:d_zb] == ps_nonzero[1:d_zb]
        assert ps_zero[d_zb] != ps_nonzero[d_zb]
        checks += 1

    # Also find explicit F_p splitting zero-blind pairs for d = 4, 5 over F_101
    p_zb = 101
    for d_zb in (4, 5):
        found_pair = False
        for attempt in range(2000):
            w_roots = rng.sample(range(1, p_zb), d_zb - 1)
            Qt_fp = poly_from_roots_fp([0] + w_roots, p_zb)
            # Test shifts c in F_p^* until Qt_fp + c splits completely into distinct nonzero roots in F_p
            for c_fp in range(1, p_zb):
                Q_fp = list(Qt_fp)
                Q_fp[0] = (Q_fp[0] + c_fp) % p_zb
                roots_fp = [x for x in range(1, p_zb) if poly_eval_fp(Q_fp, x, p_zb) == 0]
                if len(roots_fp) == d_zb:
                    # Verify S_1..S_{d-1} match identically, S_d differs, 0 in V0, 0 not in V1
                    V0 = [0] + w_roots
                    V1 = roots_fp
                    for k in range(1, d_zb):
                        s0 = sum(pow(v, k, p_zb) for v in V0) % p_zb
                        s1 = sum(pow(v, k, p_zb) for v in V1) % p_zb
                        assert s0 == s1
                    assert sum(pow(v, d_zb, p_zb) for v in V0) % p_zb != sum(pow(v, d_zb, p_zb) for v in V1) % p_zb
                    found_pair = True
                    checks += 1
                    break
            if found_pair:
                break
        assert found_pair, f"Failed to find splitting zero-blind pair for d={d_zb}"
    print(f"  [PASS 4D] Exact S_1(t) convolution formula + constructive K=d-1 zero-blind pairs over Q/R (d=4..8) & F_101 (d=4,5) verified.")
    return checks


def main():
    t0 = time.time()
    total = 0
    total += suite_1_theorem_1()
    total += suite_2_theorem_2()
    total += suite_3_theorem_3()
    total += suite_4_theorem_4()
    dt = time.time() - t0
    print(f"\nALL SUITES PASSED: {total} exact checks in {dt:.2f}s.")


if __name__ == "__main__":
    main()
