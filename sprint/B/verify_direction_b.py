#!/usr/bin/env python3
"""
Direction B verification and adversarial test suite for Match3 mod N^4.

Tests:
1. Distributed Butterfly-NTT + Product-Tree + Vandermonde small-sumset Transformer
   (|X+X| <= B*D) with exact overflow certificate (end-to-end simulation of N rows,
   width O(B) per row, O(log^3 N) butterfly layers).
2. Exact-internal-mean signed-cancellation primitive: solves universal Match3
   (forall j, exists k) in 1 head, and adversarial counterexample showing failure
   for existential Match3 (exists j, k).
3. Forster sign-rank barrier for single-layer pairwise logit separation on
   Toeplitz/circulant Match3 instances: verifies n / ||M||_2 = Omega(sqrt(n / log n)).
4. Convolution-3SUM embedding into Match3 mod N^4, telescoping to Exact Triangle on
   n_V = N^{2/3} vertices, Cauchy-Schwarz 1-sparsity certificate, and Sequential 2SUM
   cleanup lemma.
5. Exact exponent audit across FMM (current omega = 2.371339 and ideal omega = 2),
   Alman-VW / Majdoddin thin matrix products, hybrid interval-Fourier, and sketches.
"""

import math
import random
from decimal import Decimal, getcontext
import cmath

# ==============================================================================
# 1. Distributed Small-Sumset Transformer (Butterfly NTT + Vandermonde + Overflow)
# ==============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def find_ntt_prime(min_val: int, pow2_div: int) -> tuple[int, int]:
    """Find prime P >= min_val with pow2_div | (P - 1) and a primitive root."""
    k = max(1, (min_val - 1 + pow2_div - 1) // pow2_div)
    while True:
        p = k * pow2_div + 1
        if p >= min_val and is_prime(p):
            # find primitive root
            phi = p - 1
            factors = set()
            tmp = phi
            d = 2
            while d * d <= tmp:
                while tmp % d == 0:
                    factors.add(d)
                    tmp //= d
                d += 1
            if tmp > 1:
                factors.add(tmp)
            for g in range(2, p):
                if all(pow(g, phi // f, p) != 1 for f in factors):
                    return p, g
        k += 1

def local_ntt(vec: list[int], omega: int, P: int) -> list[int]:
    """Exact radix-2 NTT of power-of-2 length inside a single row's local map."""
    n = len(vec)
    a = vec[:]
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        wlen = pow(omega, n // length, P)
        half = length >> 1
        for i in range(0, n, length):
            w = 1
            for k in range(half):
                u = a[i + k]
                v = (a[i + k + half] * w) % P
                a[i + k] = (u + v) % P
                a[i + k + half] = (u - v) % P
                w = (w * wlen) % P
        length <<= 1
    return a

def butterfly_ntt_distributed(rows_data: list[list[int]], P: int, g: int, invert: bool = False) -> tuple[list[list[int]], int]:
    """
    Simulate an exact distributed 4-step radix-2 NTT of length K = N * W across N = 2^r rows,
    each holding W entries (width O(W)).
    Input layout: row r, col c holds a[r * W + c].
    Output layout: row k2, col k1 holds A[k1 * N + k2].
    Uses 1 bit-reversal permutation layer + log2(N) butterfly attention layers (1 equality head
    of width W per layer), followed by row-local twiddle and local W-point NTT.
    """
    N = len(rows_data)
    assert N & (N - 1) == 0 and N >= 1
    W = len(rows_data[0])
    assert W & (W - 1) == 0 and W >= 1
    K = N * W
    assert (P - 1) % K == 0

    omega_K = pow(g, (P - 1) // K, P)
    if invert:
        omega_K = pow(omega_K, P - 2, P)
    omega_N = pow(omega_K, W, P)
    omega_W = pow(omega_K, N, P)

    state = [row[:] for row in rows_data]
    layers = 0
    logN = N.bit_length() - 1

    def bitrev(x, bits):
        res = 0
        for _ in range(bits):
            res = (res << 1) | (x & 1)
            x >>= 1
        return res

    if logN > 0:
        state = [state[bitrev(i, logN)][:] for i in range(N)]
        layers += 1

    for s in range(logN):
        half = 1 << s
        m = half << 1
        w_m = pow(omega_N, N // m, P)
        next_state = [None] * N
        for i in range(N):
            partner = i ^ half
            pos_in_block = i & (m - 1)
            j = pos_in_block & (half - 1)
            tw = pow(w_m, j, P)
            my_vec = state[i]
            pa_vec = state[partner]
            if pos_in_block < half:
                next_state[i] = [(my_vec[c] + tw * pa_vec[c]) % P for c in range(W)]
            else:
                next_state[i] = [(pa_vec[c] - tw * my_vec[c]) % P for c in range(W)]
        state = next_state
        layers += 1

    for r in range(N):
        vec = [(state[r][c] * pow(omega_K, r * c, P)) % P for c in range(W)]
        out = local_ntt(vec, omega_W, P)
        if invert:
            invK = pow(K, P - 2, P)
            out = [(v * invK) % P for v in out]
        state[r] = out

    return state, layers

def poly_mul_distributed(A: list[int], B: list[int], N: int, W: int, P: int, g: int) -> tuple[list[int], int]:
    """Multiply two polynomials of degree sum < K = N*W using distributed 4-step butterfly NTT."""
    K = N * W
    assert len(A) <= K and len(B) <= K
    a_pad = A + [0] * (K - len(A))
    b_pad = B + [0] * (K - len(B))
    rows_a = [[a_pad[r * W + c] % P for c in range(W)] for r in range(N)]
    rows_b = [[b_pad[r * W + c] % P for c in range(W)] for r in range(N)]
    fa, l1 = butterfly_ntt_distributed(rows_a, P, g, invert=False)
    fb, _ = butterfly_ntt_distributed(rows_b, P, g, invert=False)  # parallel channels in same layers
    fc = [[(fa[r][c] * fb[r][c]) % P for c in range(W)] for r in range(N)]

    omega_K = pow(g, (P - 1) // K, P)
    inv_omega_K = pow(omega_K, P - 2, P)
    inv_omega_W = pow(inv_omega_K, N, P)
    inv_omega_N = pow(inv_omega_K, W, P)
    invK = pow(K, P - 2, P)
    invW = pow(W, P - 2, P)
    invN = pow(N, P - 2, P)

    # Exact reverse of 4-step NTT:
    # 1. Row-local inverse W-point NTT + inverse twiddle
    mid = []
    for k2 in range(N):
        out = local_ntt(fc[k2], inv_omega_W, P)
        mid.append([(out[n2] * invW * pow(inv_omega_K, k2 * n2, P)) % P for n2 in range(W)])
    # 2. Column-wise inverse N-point NTT (1 bitrev + log2 N butterfly layers)
    logN = N.bit_length() - 1
    def bitrev(x, bits):
        res = 0
        for _ in range(bits):
            res = (res << 1) | (x & 1)
            x >>= 1
        return res
    state = [mid[bitrev(i, logN)][:] for i in range(N)] if logN > 0 else mid
    layers = l1 + (1 if logN > 0 else 0)
    for s in range(logN):
        half = 1 << s
        m = half << 1
        w_m = pow(inv_omega_N, N // m, P)
        next_state = [None] * N
        for i in range(N):
            partner = i ^ half
            pos_in_block = i & (m - 1)
            j = pos_in_block & (half - 1)
            tw = pow(w_m, j, P)
            my_vec = state[i]
            pa_vec = state[partner]
            if pos_in_block < half:
                next_state[i] = [(my_vec[c] + tw * pa_vec[c]) % P for c in range(W)]
            else:
                next_state[i] = [(pa_vec[c] - tw * my_vec[c]) % P for c in range(W)]
        state = next_state
        layers += 1
    res = [(state[r][c] * invN) % P for r in range(N) for c in range(W)]
    return res, layers

def small_sumset_match3_distributed(x: list[int], M: int, B: int) -> tuple[str, list[int] | None, dict]:
    """
    End-to-end deterministic small-sumset Match3 counter for |X+X| <= T = B * D_0
    using exact butterfly-NTT polynomial arithmetic over F_P (no randomization).
    Returns ("EXACT", counts, stats) or ("OVERFLOW", None, stats).
    """
    N = len(x)
    assert N & (N - 1) == 0, "N must be a power of 2 for radix-2 butterfly test"
    # Deduplicate to support X with multiplicities (2 passes in Transformer)
    mult = {}
    for v in x:
        mult[v] = mult.get(v, 0) + 1
    D0 = len(mult)
    T = B * D0
    # Candidate bound per bit-refinement level is 6*T (Volume V page 18)
    # Need NTT length K >= 12*T (for squaring/multiplying degree 6*T polynomials)
    W = 1
    while N * W < 12 * T + 4:
        W *= 2
    K = N * W
    P, g = find_ntt_prime(max(N * N + 1, 2 * M + 1), K)

    total_layers = 2  # Pass 1-2: multiplicity & rank
    bit_levels = M.bit_length()

    # Fast finite-field polynomial helpers using our distributed NTT for large degree
    def poly_mul(a, b, trunc=None):
        nonlocal total_layers
        if len(a) + len(b) - 1 <= K:
            c, l = poly_mul_distributed(a, b, N, W, P, g)
            total_layers += l
            return c[:trunc] if trunc is not None else c[:len(a) + len(b) - 1]
        raise ValueError("Degree exceeded K")

    def poly_inv(f, d):
        """Newton iteration for 1/f mod Y^d (log2 d steps, each 2 distributed NTTs)."""
        inv = [pow(f[0], P - 2, P)]
        cur = 1
        while cur < d:
            nxt = min(2 * cur, d)
            f_cut = f[:nxt]
            prod = poly_mul(inv, f_cut, nxt)
            # 2 - prod
            two_minus = [(P - v) % P for v in prod]
            two_minus[0] = (two_minus[0] + 2) % P
            inv = poly_mul(inv, two_minus, nxt)
            cur = nxt
        return inv[:d]

    def build_product_tree(roots):
        """Build subproduct tree for prod_{c in roots} (1 - c*Y). Depth log2(|roots|)."""
        if not roots:
            return [[1]]
        layer = [[1, (-c) % P] for c in roots]
        tree = [layer]
        while len(layer) > 1:
            nxt = []
            for i in range(0, len(layer), 2):
                if i + 1 < len(layer):
                    nxt.append(poly_mul(layer[i], layer[i + 1]))
                else:
                    nxt.append(layer[i])
            tree.append(nxt)
            layer = nxt
        return tree

    def poly_rem(a, b):
        """Polynomial remainder a mod b (exact in F_P; in MPC via Newton division)."""
        a = a[:]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        while len(b) > 1 and b[-1] == 0:
            b.pop()
        if len(a) < len(b):
            return a
        # Standard reversed-poly Newton division (uses poly_inv + poly_mul)
        da, db = len(a) - 1, len(b) - 1
        dq = da - db
        a_rev = a[::-1][:dq + 1]
        b_rev = b[::-1][:dq + 1]
        q_rev = poly_mul(a_rev, poly_inv(b_rev, dq + 1), dq + 1)
        q = q_rev[::-1]
        qb = poly_mul(q, b, da + 1)
        r = [(a[i] - (qb[i] if i < len(qb) else 0)) % P for i in range(db)]
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        return r

    def multipoint_eval(poly, pts):
        """Exact multipoint evaluation of poly(x) at pts using subproduct tree."""
        if not pts:
            return []
        # Subproduct tree for (X - pt)
        layer = [[(-pt) % P, 1] for pt in pts]
        tree = [layer]
        while len(layer) > 1:
            nxt = []
            for i in range(0, len(layer), 2):
                if i + 1 < len(layer):
                    nxt.append(poly_mul(layer[i], layer[i + 1]))
                else:
                    nxt.append(layer[i])
            tree.append(nxt)
            layer = nxt
        rems = [poly_rem(poly, tree[-1][0])]
        for lvl in range(len(tree) - 2, -1, -1):
            nxt_rems = []
            nodes = tree[lvl]
            for i, node in enumerate(nodes):
                parent_rem = rems[i // 2]
                nxt_rems.append(poly_rem(parent_rem, node))
            rems = nxt_rems
        return [r[0] % P if r else 0 for r in rems]

    # Precompute factorials mod P up to 6*T + 2
    max_deg = 6 * T + 2
    fact = [1] * (max_deg + 1)
    for i in range(1, max_deg + 1):
        fact[i] = (fact[i - 1] * i) % P
    inv_fact = [1] * (max_deg + 1)
    inv_fact[max_deg] = pow(fact[max_deg], P - 2, P)
    for i in range(max_deg, 0, -1):
        inv_fact[i - 1] = (inv_fact[i] * i) % P

    # Bit-refinement loop (Volume V page 18)
    live = [0]
    live_counts = {0: N * N}
    for h in range(bit_levels - 1, -1, -1):
        # Refine candidates
        cand_set = set()
        for z in live:
            for d in (0, 1, 2):
                val = 2 * z + d
                if 0 <= val < P:
                    cand_set.add(val)
        cands = sorted(cand_set)
        m_c = len(cands)
        assert m_c <= 6 * T + 3

        # Compute power sums F_t = sum_j (x_j >> h)^t mod P for 0 <= t < m_c
        # via rational generating function sum n_z / (1 - a_z Y) = Num(Y) / Den(Y)
        # Wait: simpler exact formula: Q(Y) = prod_z (1 - a_z Y),
        # and sum_{j=0}^{N-1} 1/(1 - a_j Y) = N - Y * Q'(Y)/Q(Y) if distinct,
        # or with multiplicities n_z: build weighted sum via product tree!
        # Let's do exact weighted sum in product tree (same log2 N depth, width O(1)):
        pref_mult = {}
        for v, cnt in mult.items():
            a = v >> h
            pref_mult[a] = pref_mult.get(a, 0) + cnt
        items = list(pref_mult.items())
        # Each leaf is (num=[cnt], den=[1, -a])
        nodes = [([cnt % P], [1, (-a) % P]) for a, cnt in items]
        while len(nodes) > 1:
            nxt = []
            for i in range(0, len(nodes), 2):
                if i + 1 < len(nodes):
                    n1, d1 = nodes[i]
                    n2, d2 = nodes[i + 1]
                    t1 = poly_mul(n1, d2)
                    t2 = poly_mul(n2, d1)
                    L = max(len(t1), len(t2))
                    num = [((t1[j] if j < len(t1) else 0) + (t2[j] if j < len(t2) else 0)) % P for j in range(L)]
                    den = poly_mul(d1, d2)
                    nxt.append((num, den))
                else:
                    nxt.append(nodes[i])
            nodes = nxt
        num_F, den_F = nodes[0]
        F = poly_mul(num_F, poly_inv(den_F, m_c), m_c)

        # Double moments G_t = sum_{u=0}^t C(t, u) F_u F_{t-u} = t! * [Y^t] (sum F_u/u! Y^u)^2
        ef = [(F[t] * inv_fact[t]) % P for t in range(m_c)]
        ef2 = poly_mul(ef, ef, m_c)
        G = [(ef2[t] * fact[t]) % P for t in range(m_c)]

        # Invert Vandermonde system sum_{c in cands} w_c * c^t = G_t (0 <= t < m_c)
        # Note: sum_{t >= 0} G_t Y^t = sum_{c in cands} w_c / (1 - c Y) = H(Y) / R(Y)
        # where R(Y) = prod_{c in cands} (1 - c Y) and H(Y) = (G(Y) * R(Y)) mod Y^{m_c}.
        # Setting X = 1/Y: R_rev(X) = prod (X - c) = X^{m_c} R(1/X),
        # H_rev(X) = X^{m_c - 1} H(1/X) = sum_c w_c * prod_{c' != c} (X - c').
        # Evaluating H_rev(c) and R_rev'(c) gives w_c = H_rev(c) / R_rev'(c) mod P!
        R_tree = build_product_tree(cands)
        R = R_tree[-1][0]  # degree m_c: R[0] = 1, R[m_c] = prod(-c)
        H = poly_mul(G, R, m_c)  # degree <= m_c - 1
        # Reverse to get R_rev(X) = prod (X - c) and H_rev(X)
        R_rev = R[::-1]  # length m_c + 1, leading coeff 1
        H_rev = H[::-1]  # length m_c
        # Derivative R_rev'(X)
        R_rev_prime = [(R_rev[i] * i) % P for i in range(1, len(R_rev))]
        if not R_rev_prime:
            R_rev_prime = [0]
        h_vals = multipoint_eval(H_rev, cands)
        rp_vals = multipoint_eval(R_rev_prime, cands)
        next_live = []
        next_counts = {}
        for c, hv, rpv in zip(cands, h_vals, rp_vals):
            w = (hv * pow(rpv, P - 2, P)) % P
            if w != 0:
                next_live.append(c)
                next_counts[c] = w
        live = next_live
        live_counts = next_counts
        if len(live) > 2 * T:
            return "OVERFLOW", None, {"layers": total_layers, "width_W": W, "P": P, "stopped_level": h, "live_size": len(live)}

    if len(live) > T:
        return "OVERFLOW", None, {"layers": total_layers, "width_W": W, "P": P, "stopped_level": -1, "live_size": len(live)}

    # Final readout: look up w*M - x_i for w in {0, 1, 2}
    counts = []
    for xi in x:
        tot = 0
        for w in (0, 1, 2):
            target = w * M - xi
            tot += live_counts.get(target, 0)
        counts.append(tot)
    return "EXACT", counts, {"layers": total_layers, "width_W": W, "P": P, "sumset_size": len(live)}

def brute_match3_counts(x: list[int], M: int) -> list[int]:
    N = len(x)
    counts = [0] * N
    sum_freq = {}
    for a in x:
        for b in x:
            s = (a + b) % M
            sum_freq[s] = sum_freq.get(s, 0) + 1
    for i, a in enumerate(x):
        counts[i] = sum_freq.get((-a) % M, 0)
    return counts

def test_small_sumset():
    print("=== Test 1: Distributed Small-Sumset Transformer (Butterfly NTT + Vandermonde) ===")
    # Test 1a: Arithmetic progression (small sumset |X+X| = 2N-1 <= B*N) at M = N^4
    N = 8
    M = N ** 4  # 4096
    x_ap = [(17 + 13 * i) % M for i in range(N)]
    status, counts, stats = small_sumset_match3_distributed(x_ap, M, B=2)
    ref = brute_match3_counts(x_ap, M)
    assert status == "EXACT" and counts == ref, f"AP failed: {status}, {counts} vs {ref}"
    print(f"  [PASS] AP (N={N}, M={M}, B=2): exact counts matched! sumset={stats['sumset_size']}, W={stats['width_W']}, P={stats['P']}")

    # Test 1b: AP + planted matches + duplicates + wraparound 0, M, 2M
    x_mix = [0, 0, 100, 100, 200, M - 100, M - 200, M - 300]
    status, counts, stats = small_sumset_match3_distributed(x_mix, M, B=3)
    ref = brute_match3_counts(x_mix, M)
    assert status == "EXACT" and counts == ref, f"Mixed failed: {status}, {counts} vs {ref}"
    print(f"  [PASS] Mixed+duplicates+wrap (N={N}, M={M}, B=3): exact counts matched! counts={counts}")

    # Test 1c: High-sumset adversarial Sidon / Convolution-3SUM input -> MUST report OVERFLOW
    rng = random.Random(42)
    x_sidon = [rng.randrange(M) for _ in range(N)]
    true_sumset = len({a + b for a in x_sidon for b in x_sidon})
    status, counts, stats = small_sumset_match3_distributed(x_sidon, M, B=2)
    assert true_sumset > 2 * N and status == "OVERFLOW", f"Expected OVERFLOW, got {status} (sumset={true_sumset})"
    print(f"  [PASS] High-sumset adversary (N={N}, true |X+X|={true_sumset} > B*D={2*N}): exact OVERFLOW at bit level {stats['stopped_level']}!")


# ==============================================================================
# 2. Exact-Internal-Mean Signed Cancellation: forall-Match3 vs exists-Match3
# ==============================================================================

def test_exact_mean_signed_cancellation():
    print("\n=== Test 2: Exact-Internal-Mean Signed Cancellation (forall vs exists) ===")
    getcontext().prec = 200
    M = 100
    # Wait: test on a symmetric set X around c = (t - x_0)/2 vs non-symmetric set with a match
    # Set X = {10, 20, 30, 40}, target x_0 = 50, wrap t = 100 -> midpoint c = (100 - 50)/2 = 25
    # Distances |x - 25|: 15 (at 10, 40) and 5 (at 20, 30) -> ALL elements pair up!
    A = Decimal("5")
    def exact_mean_sign(X, xi, t):
        # Exact real arithmetic groups identical exponents (-A * d^2) before summing,
        # so symmetric pairs (c - d, c + d) cancel identically to 0 in R!
        by_d2 = {}
        c2 = t - xi  # 2 * c (exact integer)
        for xj in X:
            two_d = 2 * xj - c2  # exact integer = 2*(xj - c)
            d2 = two_d * two_d
            by_d2[d2] = by_d2.get(d2, 0) + two_d
        num = Decimal(0)
        den = Decimal(0)
        for d2, signed_sum in sorted(by_d2.items()):
            w = (-A * Decimal(d2) / Decimal(4)).exp()
            if signed_sum != 0:
                num += w * (Decimal(signed_sum) / Decimal(2))
        for xj in X:
            two_d = 2 * xj - c2
            den += (-A * Decimal(two_d * two_d) / Decimal(4)).exp()
        return num / den

    X_sym = [10, 20, 30, 40]
    r_sym = exact_mean_sign(X_sym, 50, 100)
    assert r_sym == 0, f"Expected exact 0 for symmetric set, got {r_sym}"
    print(f"  [PASS] Universal symmetry (forall j exists k: x_i+x_j+x_k=t): exact ratio = {r_sym}")

    # Adversarial counterexample for existential Match3:
    # X1 = {10, 21, 40} has a match (10 + 40 = 50, distance 15) PLUS an unmatched element 21 (distance 4 < 15!)
    # X2 = {11, 21, 42} has NO match, PLUS the same unmatched element 21 (distance 4)!
    X1 = [10, 21, 40]  # HAS match (10, 40)
    X2 = [11, 21, 42]  # NO match
    r1 = exact_mean_sign(X1, 50, 100)
    r2 = exact_mean_sign(X2, 50, 100)
    print(f"  [ADVERSARY] X1 (has match at d=15, unmatched at d=4): ratio = {r1:.30f}")
    print(f"  [ADVERSARY] X2 (NO match, unmatched at d=4):          ratio = {r2:.30f}")
    print(f"  [ADVERSARY] |r1 - r2| = {abs(r1 - r2):.3e} (exponentially drowned by unmatched d=4 term!)")
    assert r1 < 0 and r2 < 0 and abs(r1 - r2) < Decimal("1e-50")
    print("  [CONFIRMED] Exists-Match3 witness at d=15 is drowned to <1e-50 by closer unmatched element at d=4!")


# ==============================================================================
# 3. Forster Sign-Rank Spectral Barrier on Circulant / Toeplitz Match3 Matrices
# ==============================================================================

def test_forster_sign_rank_barrier():
    print("\n=== Test 3: Forster Sign-Rank Lower Bound on Circulant Match3 Matrices ===")
    rng = random.Random(12345)
    for n in (64, 256, 1024, 4096):
        # Random +/-1 sequence sigma of length n (encodes C subset {-n+1..0} mod n)
        sigma = [1 if rng.random() < 0.5 else -1 for _ in range(n)]
        # Circulant matrix M_{i,j} = sigma[(i+j) mod n] has eigenvalues = DFT(sigma)
        # Compute exact DFT via Cooley-Tukey radix-2 FFT
        def fft_c(a):
            m = len(a)
            if m == 1:
                return a
            even = fft_c(a[0::2])
            odd = fft_c(a[1::2])
            out = [0j] * m
            for k in range(m // 2):
                t = cmath.exp(-2j * math.pi * k / m) * odd[k]
                out[k] = even[k] + t
                out[k + m // 2] = even[k] - t
            return out
        eigs = fft_c([complex(v, 0) for v in sigma])
        spec_norm = max(abs(z) for z in eigs)
        forster_lb = n / spec_norm
        ratio_sqrt = forster_lb / math.sqrt(n / math.log2(n))
        print(f"  n={n:4d}: ||M||_2 = {spec_norm:7.2f}, Forster sign-rank >= n/||M||_2 = {forster_lb:6.2f} "
              f"(ratio to sqrt(n/log2 n) = {ratio_sqrt:.3f})")
        assert forster_lb >= 0.4 * math.sqrt(n / math.log2(n))
    print("  [CONFIRMED] Single-layer pairwise logit separation requires m = Omega(sqrt(N / log N)) even at M = 2N!")


# ==============================================================================
# 4. Convolution-3SUM -> Match3 mod N^4, Telescoping to Exact Triangle (n_V = N^{2/3}),
#    and Cauchy-Schwarz 1-Sparsity Certificate
# ==============================================================================

def test_conv3sum_and_cauchy_schwarz():
    print("\n=== Test 4: Conv-3SUM Embedding, Exact-Triangle Telescoping, Cauchy-Schwarz ===")
    # 4a: Verify Convolution-3SUM embedding into Match3 mod N^4
    N = 27  # 3^3 so n_V = N^{2/3} = 9 is exact!
    M = N ** 4
    rng = random.Random(99)
    L = N * N  # delta_j in [-L, L], 3L < N^3
    deltas = [rng.randint(-L, L) for _ in range(N)]
    # Plant a guaranteed Conv-3SUM solution at i=5, j=7, k=(-5-7)%N=15
    deltas[15] = -(deltas[5] + deltas[7])
    x = [(j * (N ** 3) + deltas[j]) % M for j in range(N)]

    # Direct Conv-3SUM counts vs Match3 mod N^4 counts
    m3_counts = brute_match3_counts(x, M)
    conv_counts = [0] * N
    for i in range(N):
        for j in range(N):
            k = (-i - j) % N
            if deltas[i] + deltas[j] + deltas[k] == 0:
                conv_counts[i] += 1
    assert m3_counts == conv_counts, "Conv-3SUM embedding mismatch!"
    assert conv_counts[5] >= 1 and conv_counts[7] >= 1 and conv_counts[15] >= 1
    print(f"  [PASS] Conv-3SUM -> Match3 mod N^4 exact match for N={N} (M={M}), planted triple verified!")

    # 4b: Verify Exact Triangle telescoping on n_V = N^{2/3} = 9 vertices (base q = 3)
    q = 3  # N = q^3
    def enc3(a, b, c):
        return (a % q) * (q * q) + (b % q) * q + (c % q)
    # Note: addition in Z_q^3 (componentwise mod q); for Z_N cyclic, we include carries (8 shifts).
    # Verify exact bijection in Z_q^3: x=(0,x2,x3), y=(y1,0,y3), z=(z1,z2,0)
    tri_pairs = set()
    for x2 in range(q):
        for x3 in range(q):
            for y1 in range(q):
                for y3 in range(q):
                    for z1 in range(q):
                        for z2 in range(q):
                            i_v = ((-y1) % q, x2, (x3 - y3) % q)
                            j_v = ((y1 - z1) % q, (-z2) % q, y3)
                            k_v = (z1, (z2 - x2) % q, (-x3) % q)
                            # Check sum is (0,0,0) mod q
                            assert all((i_v[d] + j_v[d] + k_v[d]) % q == 0 for d in range(3))
                            tri_pairs.add((i_v, j_v, k_v))
    assert len(tri_pairs) == N * N, f"Expected N^2={N*N} unique triples, got {len(tri_pairs)}"
    print(f"  [PASS] Exact Triangle telescoping bijection on n_V = N^(2/3) = {q*q} vertices: {len(tri_pairs)} = N^2 unique triples!")

    # 4c: Verify Cauchy-Schwarz deterministic 1-sparsity certificate
    # Nonnegative weights w_t > 0, values s_t: M0*M2 == M1^2 iff all s_t equal!
    for trial in range(100):
        k_items = rng.randint(1, 5)
        vals = [rng.randint(0, 1000) for _ in range(k_items)]
        ws = [rng.randint(1, 20) for _ in range(k_items)]
        M0 = sum(ws)
        M1 = sum(w * s for w, s in zip(ws, vals))
        M2 = sum(w * s * s for w, s in zip(ws, vals))
        is_1sparse = (len(set(vals)) == 1)
        assert (M0 * M2 == M1 * M1) == is_1sparse
    print("  [PASS] Cauchy-Schwarz 1-sparsity certificate verified on 100 random nonnegative multisets!")


# ==============================================================================
# 5. Quantitative Exponent Audit Across All Direction B Routes
# ==============================================================================

def test_exponent_audit():
    print("\n=== Test 5: Quantitative Exponent Audit (Target: W = N^(0.5 - eps)) ===")
    omega_curr = 2.371177  # Alman-Duan-Williams-Xu-Xu-Zhou (arXiv:2404.16349)
    omega_ideal = 2.0

    # 5a: Unweighted Triangle Detection on n_V = N^{2/3} vertices in N-machine MPC via FMM
    exp_unw_curr = 4.0 / 3.0 - 2.0 / omega_curr
    exp_unw_ideal = 4.0 / 3.0 - 2.0 / omega_ideal
    print(f"  Unweighted Triangle on n_V=N^(2/3) via FMM:")
    print(f"    Current omega={omega_curr}: S = N^{exp_unw_curr:.6f} (< 0.500000!)")
    print(f"    Ideal   omega={omega_ideal}:      S = N^{exp_unw_ideal:.6f}")

    # 5b: Weighted Exact Triangle on n_V=N^{2/3} via p-channel Fourier + verify N^2/p false positives
    for label, om in [(f"current omega={omega_curr}", omega_curr), ("ideal omega=2.0", omega_ideal)]:
        base = 4.0 / 3.0 - 2.0 / om
        # Cost = max(p * N^base, N / p) -> minimized at p * N^base = N / p => p = N^((1 - base)/2)
        best_p_exp = (1.0 - base) / 2.0
        best_W_exp = base + best_p_exp
        print(f"  Weighted Exact Triangle ({label}): best p=N^{best_p_exp:.4f} => W = N^{best_W_exp:.4f} (> 0.5!)")

    # 5c: Alman-VW / Majdoddin thin matrix product (D = N^eps, eps < 0.172, |Q| = N^(2 - eps/2))
    eps_maj = 0.172
    q_per_row_exp = 1.0 - eps_maj / 2.0
    print(f"  Majdoddin (2610.17420) thin matmul (eps={eps_maj}): |Q|/N = N^{q_per_row_exp:.4f} (>> N^0.5!)")

    # 5d: Hybrid K-interval split + Fourier/Blocks at M = N^{3/2}
    # For any K = N^kappa: Fourier gives (M/K)/(N/K^2) = N^(0.5 + kappa); Blocks gives (N/K)/sqrt(N/K^2) = N^0.5
    print(f"  Hybrid K-interval split at M=N^1.5: Fourier = N^(0.5+kappa) >= N^0.5; Blocks = N^0.5 (invariant!)")

    # 5e: Replication + Prime Reduction equivalence (Volume II combined)
    # Solving M = T+1 (exact count, pos-free exact-mean) in T^gamma -> M = N^2 in N^(2*gamma) -> M = N^4 in N^(2*gamma + o(1))
    print(f"  Replication (T=9N^2) + Adaptive Primes (N^4->N^2): requires gamma < 0.25 at M = T+1 (currently 1/3).")

if __name__ == "__main__":
    test_small_sumset()
    test_exact_mean_signed_cancellation()
    test_forster_sign_rank_barrier()
    test_conv3sum_and_cauchy_schwarz()
    test_exponent_audit()
    print("\nALL DIRECTION B VERIFICATION AND ADVERSARIAL TESTS PASSED.")
