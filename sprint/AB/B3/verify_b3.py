#!/usr/bin/env python3
"""Sprint AB/B3 Executable Verification & Adversarial Validation Suite.

Track B: All-output Match3 mod M = N^4 in work/PosFree.lean (FullHead = fixed R,
RealHead = outputGrid R) and work/TraceWords.lean (W = m p H L, L = O(log N),
p = O(log N), position-free, arbitrary duplicates).

Stdlib-only, deterministic, zero-float Decimal bit-exact PosFree simulation +
IEEE float64 real-precision audit across all 5 theorems:
  SUITE 1: Theorem 1A-1B — Carry-Free CRT-BBR Trilinear MVF on Full Z_{N^4},
           Native PosFree 2-Server PIR Compilation, Additive-MVF Collapse,
           Hadamard-Coupling F4-Rank Wall, & Razborov-Smolensky Audit.
  SUITE 2: Theorem 2A-2B — Telescoping Carry-Query Adjustment in Genuine
           Carry-Bearing Base-6 Arithmetic (M = 37 * 6^t), Run-Length Transfer
           Matrix, Native PosFree Execution with Cascading Carries, & Tree Wall.
  SUITE 3: Theorem 3A-3B — Distinct-Sidon Single-Triple TV Mass Lemma &
           Multi-Layer (L-Round) Adaptive k-Server PIR Stopping-Time Audit.
  SUITE 4: Theorem 4A-4B — Polynomial/Power-Sum Coded Computing Conservation &
           A17/A18 Mod-P Pre-Filter Crossing Law on Single-Triple Sidon Inputs.
  SUITE 5: Theorem 5     — Deterministic, Strictly s<=0, float64-Safe,
           FullHead & RealHead All-Output Solver for BOTH Reuse & Strict
           Distinct-Index Policies with Arbitrary Duplicates & Sidon Controls.

Usage: python3 -B sprint/AB/B3/verify_b3.py
"""

from decimal import Decimal, getcontext
import math
import os
import random
import time

getcontext().prec = 120


# =============================================================================
# Core PosFree.lean / TraceWords.lean Exact Primitives
# =============================================================================

def grid_q_dec(S_int: int, x: Decimal) -> Decimal:
    """Exact floor(S * x) / S in high-precision Decimal (Grid.q R with S = R^192)."""
    S_dec = Decimal(S_int)
    y = x * S_dec
    fl = int(y)
    if y < fl:
        fl -= 1
    return Decimal(fl) / S_dec


def full_weights_dec(S_int: int, scores):
    """Precompute exact FullHead attention weights w_j = q(q(exp(s_j)) / Z)."""
    e = [grid_q_dec(S_int, s.exp()) for s in scores]
    Z = sum(e, Decimal(0))
    assert Z > 0, "FullHead Z underflowed to 0"
    return [grid_q_dec(S_int, ej / Z) for ej in e]


def full_head_from_weights(S_int: int, weights, values) -> Decimal:
    return sum((grid_q_dec(S_int, w * vj) for w, vj in zip(weights, values)), Decimal(0))


def full_head_dec(S_int: int, scores, values) -> Decimal:
    """PosFree.fixed (FullHead.head): q(e_j), Z = sum e_j, sum q(q(e_j/Z) * v_j)."""
    return full_head_from_weights(S_int, full_weights_dec(S_int, scores), values)


def real_weights_dec(scores):
    """Precompute exact RealHead unrounded softmax weights exp(s_j)/Z."""
    m = max(scores)
    e = [(s - m).exp() for s in scores]
    Z = sum(e, Decimal(0))
    return [ej / Z for ej in e]


def real_head_from_weights(S_int: int, weights, values) -> Decimal:
    return grid_q_dec(S_int, sum((w * vj for w, vj in zip(weights, values)), Decimal(0)))


def real_head_dec(S_int: int, scores, values) -> Decimal:
    """PosFree.outputGrid (RealHead.head): q((sum exp(s_j) v_j) / (sum exp(s_j)))."""
    return real_head_from_weights(S_int, real_weights_dec(scores), values)


def float64_weights(scores_f):
    m = max(scores_f)
    e = [math.exp(s - m) for s in scores_f]
    Z = sum(e)
    return [ej / Z for ej in e]


def float64_head_from_weights(weights_f, values_f) -> float:
    return sum(w * v for w, v in zip(weights_f, values_f))


def float64_head(scores_f, values_f) -> float:
    """Standard IEEE float64 softmax head (log-sum-exp stabilized)."""
    return float64_head_from_weights(float64_weights(scores_f), values_f)


def match3_ground_truth(xs, M):
    """Exact all-row ground truth for BOTH reuse and strict distinct-index Match3 mod M."""
    N = len(xs)
    counts = {}
    for x in xs:
        counts[x] = counts.get(x, 0) + 1
    uniq = sorted(counts.keys())
    uset = set(uniq)

    reuse = []
    strict = []
    for i, xi in enumerate(xs):
        r_hit = False
        s_hit = False
        for y in uniq:
            z = (-xi - y) % M
            if z in uset:
                r_hit = True
                # Check strict multiplicity constraint
                need = {xi: 1}
                need[y] = need.get(y, 0) + 1
                need[z] = need.get(z, 0) + 1
                if all(counts[v] >= req for v, req in need.items()):
                    s_hit = True
                    break
        reuse.append(1 if r_hit else 0)
        strict.append(1 if s_hit else 0)
    return reuse, strict


def build_sidon_single_triple(N, M, seed=42):
    """Construct a distinct Sidon set X in Z_M of size N with EXACTLY ONE unordered matching triple."""
    rng = random.Random(seed)
    # Plant one clean triple (a, b, M - a - b)
    a = rng.randrange(1, M // 4)
    b = rng.randrange(M // 4 + 1, M // 2)
    c = M - a - b
    assert a != b and b != c and a != c and (a + b + c) % M == 0
    X = [a, b, c]
    sums = {(x + y) % M for i, x in enumerate(X) for y in X[i:]}
    Xset = set(X)
    tries = 0
    while len(X) < N:
        tries += 1
        assert tries < 200000, f"Failed to build Sidon set N={N}, M={M}"
        cand = rng.randrange(1, M)
        if cand in Xset:
            continue
        new_sums = {(cand + x) % M for x in X}
        new_sums.add((2 * cand) % M)
        if len(new_sums) != len(X) + 1 or (new_sums & sums):
            continue
        # Ensure no new Match3 triple (reuse or strict)
        bad = False
        if (3 * cand) % M == 0 or (-(2 * cand)) % M in Xset:
            bad = True
        if not bad:
            for x in X:
                t = (-(cand + x)) % M
                if t in Xset or t == cand:
                    bad = True
                    break
        if bad:
            continue
        X.append(cand)
        Xset.add(cand)
        sums |= new_sums
    # Verify Sidon and unique triple
    assert len(set(X)) == N
    assert len(sums) == N * (N + 1) // 2
    triples = []
    for i in range(N):
        for j in range(i, N):
            t = (-(X[i] + X[j])) % M
            if t in Xset:
                tr = tuple(sorted((X[i], X[j], t)))
                if tr not in triples:
                    triples.append(tr)
    assert len(triples) == 1, f"Expected 1 triple, got {triples}"
    return X, triples[0]


# F_4 arithmetic: 0=0, 1=1, 2=gamma, 3=gamma^2=gamma+1 (char 2)
def f4_mul(x: int, y: int) -> int:
    if x == 0 or y == 0:
        return 0
    if x == 1:
        return y
    if y == 1:
        return x
    if x == 2 and y == 2:
        return 3
    if x == 3 and y == 3:
        return 2
    return 1


def f4_rank(mat) -> int:
    m = [row[:] for row in mat]
    rows, cols = len(m), len(m[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = {1: 1, 2: 3, 3: 2}[m[r][c]]
        m[r] = [f4_mul(x, inv) for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [m[i][j] ^ f4_mul(fac, m[r][j]) for j in range(cols)]
        r += 1
    return r


# =============================================================================
# SUITE 1: Theorem 1A & 1B — Carry-Free CRT-BBR Trilinear MVF & Walls
# =============================================================================

def suite_1():
    lines = []
    lines.append("=" * 78)
    lines.append("SUITE 1: Theorem 1A-1B — Carry-Free CRT-BBR Trilinear MVF on Z_{N^4}")
    lines.append("=" * 78)

    # 1A: Verify Vandermonde-Lucas BBR mod-6 polynomial for k=5, 11, 23, 35
    configs = [
        (5, 1, 1),   # 2*3 = 6 > 5, deg = 2
        (11, 2, 1),  # 4*3 = 12 > 11, deg = 3
        (23, 3, 1),  # 8*3 = 24 > 23, deg = 7
        (35, 2, 2),  # 4*9 = 36 > 35, deg = 8
    ]
    for k, a, b in configs:
        d2 = (1 << a) - 1
        d3 = (3 ** b) - 1
        D = max(d2, d3)
        for W in range(k + 1):
            p2 = (1 - sum(math.comb(d2, d) * math.comb(W, d) for d in range(d2 + 1))) % 2
            p3 = (1 - sum(math.comb(d3, d) * math.comb(W, d) for d in range(d3 + 1))) % 3
            p6 = (3 * p2 + 4 * p3) % 6
            if W == 0:
                assert p6 == 0
            else:
                assert p6 in (1, 3, 4), f"Failed BBR at k={k}, W={W}: {p6}"
        # Verify exact z-expansion P(1-z) = sum_{j=0}^D gamma_j e_j(z) mod 6
        gamma = [0] * (D + 1)
        for d in range(D + 1):
            c2 = (1 if d == 0 else 0) - (math.comb(d2, d) if d <= d2 else 0)
            c3 = (1 if d == 0 else 0) - (math.comb(d3, d) if d <= d3 else 0)
            cd = (3 * (c2 % 2) + 4 * (c3 % 3)) % 6
            for j in range(d + 1):
                sign = -1 if (j % 2 == 1) else 1
                gamma[j] = (gamma[j] + cd * sign * math.comb(k - j, d - j)) % 6
        for Z in range(k + 1):
            W = k - Z
            lhs = sum(gamma[j] * math.comb(Z, j) for j in range(D + 1)) % 6
            p2 = (1 - math.comb(W + d2, d2)) % 2
            p3 = (1 - math.comb(W + d3, d3)) % 3
            rhs = (3 * p2 + 4 * p3) % 6
            assert lhs == rhs
    lines.append("[PASS 1A] Vandermonde-Lucas BBR mod-6 polynomial & exact z-expansion verified for k=5,11,23,35")

    # 1B: Bit-exact native PosFree (FullHead == RealHead == float64) CRT-BBR 2-Server PIR on M = 625 = 5^4
    # with Sidon database C + skewed duplicates + positive/negative queries!
    primes = [2, 3, 5, 7, 11]  # prod = 2310 > 2*625 = 1250
    M = 625  # exact 5^4
    # gamma for k=5, a=1, b=1: P(1-z) = (1 + 3*e1(z) + 2*e2(z)) mod 6
    # Build explicit T_2way coordinates:
    # tau=0: constant (v=1, u=1)
    # 1-prime coords: (r, res) -> v=1[q%p_r == res], u = 3 * 1[st%p_r == res]
    # 2-prime coords: (r1, r2, res1, res2) -> v=1[q%p1==res1 & q%p2==res2], u = 2 * 1[st%p1==res1 & st%p2==res2]
    coords_2way = [("const",)]
    for r, p in enumerate(primes):
        for res in range(p):
            coords_2way.append(("1", r, res))
    for r1 in range(len(primes)):
        for r2 in range(r1 + 1, len(primes)):
            for res1 in range(primes[r1]):
                for res2 in range(primes[r2]):
                    coords_2way.append(("2", r1, r2, res1, res2))
    T2 = len(coords_2way)
    assert T2 == 317 and T2 < M

    def encode_v_2way(q_val):
        vec = [1]
        rems = [q_val % p for p in primes]
        for r, p in enumerate(primes):
            for res in range(p):
                vec.append(1 if rems[r] == res else 0)
        for r1 in range(len(primes)):
            for r2 in range(r1 + 1, len(primes)):
                for res1 in range(primes[r1]):
                    for res2 in range(primes[r2]):
                        vec.append(1 if (rems[r1] == res1 and rems[r2] == res2) else 0)
        return vec

    def encode_u_2way(st_val):
        vec = [1]  # gamma_0 = 1
        rems = [st_val % p for p in primes]
        for r, p in enumerate(primes):
            for res in range(p):
                vec.append(3 if rems[r] == res else 0)
        for r1 in range(len(primes)):
            for r2 in range(r1 + 1, len(primes)):
                for res1 in range(primes[r1]):
                    for res2 in range(primes[r2]):
                        vec.append(2 if (rems[r1] == res1 and rems[r2] == res2) else 0)
        return vec

    # Build Sidon database C (size 10, unique sums) with skewed duplicates (reps 1..4)
    X_sidon, planted = build_sidon_single_triple(10, M, seed=11)
    C_dist = X_sidon[:]
    C_reps = [1, 3, 2, 1, 4, 2, 1, 3, 2, 1]
    C_rows = []
    for val, rep in zip(C_dist, C_reps):
        C_rows.extend([val] * rep)
    # Queries: 12 queries (6 positive in M - C_dist, 6 negative outside M - C_dist)
    st_set = {M - s for s in C_dist}
    pos_q = [M - s for s in C_dist[:6]]
    neg_q = [q for q in range(1, M) if q not in st_set][:6]
    Q_rows = pos_q + neg_q

    # Verify exact inner product & Hamming weight W_wt = 1 + 5 + 10 = 16
    for q in Q_rows:
        vq = encode_v_2way(q)
        assert sum(vq) == 16
        for s in C_dist:
            us = encode_u_2way(M - s)
            ip = sum(a * b for a, b in zip(vq, us))
            assert 0 <= ip <= 5 * 16
            W_ham = sum(1 for p in primes if (q - (M - s)) % p != 0)
            assert ip % 6 == (W_ham * W_ham) % 6

    # Native PosFree execution (Layer 0 dedup + Layer 1 Dvir-Gopi F4 eval at z1=0, z2=v(q))
    # Total rows: C_rows (20) + Q_rows (12) = 32 rows (Q_rows act as built-in anchors for C_rows)
    N_tot = len(C_rows) + len(Q_rows)
    Z_anc = len(Q_rows)
    beta = Decimal(int(math.ceil(math.log(16 * (N_tot ** 3)))))  # O(log N)
    S_int = 1 << 48  # p = O(log N)
    alphabet = set()

    # Layer 0: exact multiplicity m_s on C_rows using 2-digit radix-split parabola (M=625 < 25^2)
    base_r = 25
    C_mult_full = []
    C_mult_real = []
    C_mult_f64 = []
    for idx_c, s_val in enumerate(C_rows):
        s0, s1 = s_val % base_r, s_val // base_r
        scores_d, scores_f = [], []
        v_c, v_a = [], []
        for s_other in C_rows:
            o0, o1 = s_other % base_r, s_other // base_r
            dist2 = (s0 - o0) ** 2 + (s1 - o1) ** 2
            sc = -beta * Decimal(dist2)
            assert sc <= 0
            scores_d.append(sc)
            scores_f.append(float(sc))
            v_c.append(Decimal(1))
            v_a.append(Decimal(0))
        for _ in Q_rows:
            scores_d.append(Decimal(0))
            scores_f.append(0.0)
            v_c.append(Decimal(0))
            v_a.append(Decimal(1))
        yc_f = full_head_dec(S_int, scores_d, v_c)
        ya_f = full_head_dec(S_int, scores_d, v_a)
        m_full = int((Decimal(Z_anc) * yc_f / ya_f) + Decimal("0.5"))

        yc_r = real_head_dec(S_int, scores_d, v_c)
        ya_r = real_head_dec(S_int, scores_d, v_a)
        m_real = int((Decimal(Z_anc) * yc_r / ya_r) + Decimal("0.5"))

        yc_64 = float64_head(scores_f, [float(x) for x in v_c])
        ya_64 = float64_head(scores_f, [float(x) for x in v_a])
        m_64 = int(round(Z_anc * yc_64 / ya_64))

        true_m = C_rows.count(s_val)
        assert m_full == true_m and m_real == true_m and m_64 == true_m
        C_mult_full.append(m_full)
        C_mult_real.append(m_real)
        C_mult_f64.append(m_64)
        alphabet.update([yc_f, ya_f])

    # Layer 1: Exact Dvir-Gopi F4 PIR evaluation at z1=0 (uniform) & z2=v(q) (I in [0, 36])
    # Notice: for u in {0,1,2,3} and W_wt = 16: max possible ip = 1 + 5*3 + 10*2 = 36!
    U_C = [encode_u_2way(M - s) for s in C_rows]
    S0_scale = 1 << 16  # integer scaling floor(S0 / m_j) so ALL payloads are exact integers!
    I_max = 36

    # Uniform head at z1=0 gives exact (F(0), grad F(0)) mod 2
    # Sum_{j in C} floor(S0 / m_j) * u_j[tau] -> exact distinct sum mod 2
    F0_val = len(C_dist) % 2
    gradF0 = [0] * T2
    sc0 = [Decimal(0)] * N_tot
    wf0 = full_weights_dec(S_int, sc0)
    wr0 = real_weights_dec(sc0)
    w64_0 = float64_weights([0.0] * N_tot)
    for tau in range(T2):
        vals = [Decimal((S0_scale // m) * (u[tau] % 2)) for u, m in zip(U_C, C_mult_full)] + [Decimal(0)] * Z_anc
        out_f = full_head_from_weights(S_int, wf0, vals)
        out_r = real_head_from_weights(S_int, wr0, vals)
        out_64 = float64_head_from_weights(w64_0, [float(x) for x in vals])
        cnt_f = int((out_f * Decimal(N_tot) / Decimal(S0_scale)) + Decimal("0.5"))
        cnt_r = int((out_r * Decimal(N_tot) / Decimal(S0_scale)) + Decimal("0.5"))
        cnt_64 = int(round(out_64 * N_tot / S0_scale))
        assert cnt_f == cnt_r == cnt_64
        gradF0[tau] = cnt_f % 2

    # For each query q in Q_rows, run heads c in 0..I_max with s = -beta*(I(q, s) - c)^2 <= 0
    # and anchor on Q_rows (s=0), computing exact L1 = F(v(q)) + <grad F(v(q)), v(q)> in F4!
    # Note: <u_s, v_q> mod 2 == I(q, s) mod 2 == c mod 2!
    # So we ONLY need EVEN c in [0, I_max] to compute L1 directly (19 heads instead of 37!!)!
    pir_hits = 0
    for q in Q_rows:
        vq = encode_v_2way(q)
        L0 = F0_val ^ (sum(g * b for g, b in zip(gradF0, vq)) % 2)
        ips = [sum(a * b for a, b in zip(vq, u)) for u in U_C]
        assert max(ips) <= I_max

        L1_f = L1_r = L1_64 = 0
        gam_pow = [1, 2, 3]
        for c in range(0, I_max + 1, 2):  # even c <=> (1 + ip mod 2) == 1 in F2!
            scores_d = [-beta * Decimal((ip - c) ** 2) for ip in ips] + [Decimal(0)] * Z_anc
            scores_f = [float(s) for s in scores_d]
            vals_d = [Decimal(S0_scale // m) for m in C_mult_full] + [Decimal(0)] * Z_anc
            anc_d = [Decimal(0)] * len(C_rows) + [Decimal(1)] * Z_anc

            yf = full_head_dec(S_int, scores_d, vals_d)
            af = full_head_dec(S_int, scores_d, anc_d)
            cf = int((Decimal(Z_anc) * yf / (af * Decimal(S0_scale))) + Decimal("0.5"))

            yr = real_head_dec(S_int, scores_d, vals_d)
            ar = real_head_dec(S_int, scores_d, anc_d)
            cr = int((Decimal(Z_anc) * yr / (ar * Decimal(S0_scale))) + Decimal("0.5"))

            y64 = float64_head(scores_f, [float(x) for x in vals_d])
            a64 = float64_head(scores_f, [float(x) for x in anc_d])
            c64 = int(round(Z_anc * y64 / (a64 * S0_scale)))

            assert cf == cr == c64
            if cf % 2 == 1:
                gp = gam_pow[c % 3]
                L1_f ^= gp
                L1_r ^= gp
                L1_64 ^= gp

        dec = f4_mul(2, L0) ^ L1_f
        truth = 1 if q in st_set else 0
        assert dec == (3 if truth else 0), f"PIR mismatch at q={q}: dec={dec}, truth={truth}"
        pir_hits += truth

    assert pir_hits == 6
    lines.append(
        f"[PASS 1B] Native PosFree CRT-BBR 2-Server PIR on EXACT M=625=5^4 (Sidon C + reps 1..4): "
        f"12/12 exact (pos=6, neg=6), FullHead==RealHead==float64, s<=0, T_2way={T2}<M, I_max={I_max}"
    )

    # 1C: Verify 3-way trilinear tensor Phi(a, b, s) = sum alpha_tau(a)*beta_tau(b)*u_tau(s) mod 6
    # on Sidon set X_sidon (M=625)
    for a in X_sidon[:6]:
        for b in X_sidon[:6]:
            for s in X_sidon:
                st = M - s
                # Direct z_r = 1[a+b == st mod p_r] via rank-1 expansion
                z_vals = []
                for p in primes:
                    ar, br, sr = a % p, b % p, st % p
                    zr = sum(
                        (1 if ar == u else 0) * (1 if br == v else 0) * (1 if sr == (u + v) % p else 0)
                        for u in range(p) for v in range(p)
                    )
                    z_vals.append(zr)
                Z_sum = sum(z_vals)
                e1 = Z_sum
                e2 = Z_sum * (Z_sum - 1) // 2
                phi = (1 + 3 * e1 + 2 * e2) % 6
                if a + b == st:
                    assert phi == 0
                else:
                    assert phi in (1, 3, 4)

    # Asymptotic table showing T_2way and T_3way are N^{o(1)} (strictly sub-N^{0.5} for large N)
    # Using primes up to x ~ 4 ln N, k = pi(x), BBR deg D ~ sqrt(k) (r=2) and k^{1/3} (r=3)
    asymp_rows = []
    for log2N in [256, 1024, 4096, 16384]:
        lnM = 4.0 * log2N * math.log(2.0)
        pk = max(7.0, lnM * 1.05)
        k_est = max(5, int(math.ceil(pk / math.log(pk))))
        D2 = int(math.ceil(math.sqrt(k_est)))
        D3 = int(math.ceil(k_est ** (1.0 / 3.0)))
        # Exact log2 of leading term C(k, D) * pk^D (2-way) and C(k, D) * pk^{2D} (3-way)
        log2_c2 = math.lgamma(k_est + 1) - math.lgamma(D2 + 1) - math.lgamma(k_est - D2 + 1)
        log2_c2 /= math.log(2.0)
        log2_c3 = math.lgamma(k_est + 1) - math.lgamma(D3 + 1) - math.lgamma(k_est - D3 + 1)
        log2_c3 /= math.log(2.0)
        exp2_2way = (log2_c2 + D2 * math.log2(pk)) / log2N
        exp2_3way = (log2_c2 + 2.0 * D2 * math.log2(pk)) / log2N
        exp3_3way = (log2_c3 + 2.0 * D3 * math.log2(pk)) / log2N
        asymp_rows.append((log2N, k_est, D2, exp2_2way, exp2_3way, D3, exp3_3way))
    assert asymp_rows[-1][3] < 0.10 and asymp_rows[-1][4] < 0.16 and asymp_rows[-1][6] < 0.05
    lines.append(
        "[PASS 1C] Exact 3-way CRT-BBR trilinear tensor verified on M=625 Sidon set; "
        f"at log2(N)=16384: log_N(T_2way)={asymp_rows[-1][3]:.4f}, log_N(T_3way, m=6)={asymp_rows[-1][4]:.4f}, "
        f"log_N(T_3way, m=30)={asymp_rows[-1][6]:.4f} (all -> 0 as N -> inf)"
    )

    # 1D: Theorem 1B — Additive-MVF Pigeonhole Collapse + F4-Rank Separation + Razborov-Smolensky
    rng = random.Random(2026)
    # (i) Additive-MVF pigeonhole collapse: |A|=50 > m=6 forces >= 44/50 elements to trigger false zeros
    A_sz, m_mod = 50, 6
    f_map = [rng.randrange(m_mod) for _ in range(A_sz)]
    counts_col = {}
    for c in f_map:
        counts_col[c] = counts_col.get(c, 0) + 1
    non_singleton = sum(1 for c in f_map if counts_col[c] >= 2)
    assert non_singleton >= A_sz - m_mod

    # (ii) F4 rank separation on 64x64 single-triple (hits=1) vs matching (hits=32)
    M_rk = 1100
    A64 = sorted(rng.sample(range(1, 250), 64))
    B64 = sorted(rng.sample(range(1, 250), 64))
    AB64 = {a + b for a in A64 for b in B64}
    avail = [c for c in range(500, M_rk) if (M_rk - c) not in AB64]
    C64 = rng.sample(avail, 63) + [M_rk - (A64[0] + B64[0])]
    C64set = set(C64)
    gam_pow = [1, 2, 3]
    M_F, M_L0, M_L1, M_D = [], [], [], []
    for a in A64:
        rF, r0, r1, rD = [], [], [], []
        for b in B64:
            vF = v0 = v1 = 0
            for s in C64:
                W_ham = sum(1 for p in primes if (a + b - (M_rk - s)) % p != 0)
                phi = (W_ham * W_ham) % 6
                gp = gam_pow[phi % 3]
                vF ^= gp
                if phi % 2 == 0:
                    v0 ^= 1
                    v1 ^= gp
            rF.append(vF); r0.append(v0); r1.append(v1)
            assert (f4_mul(2, v0) ^ v1) == (3 if (M_rk - a - b) in C64set else 0)
            rD.append(1 if (M_rk - a - b) in C64set else 0)
        M_F.append(rF); M_L0.append(r0); M_L1.append(r1); M_D.append(rD)
    rk_D = f4_rank(M_D)
    rk_L0 = f4_rank(M_L0)
    rk_L1 = f4_rank(M_L1)
    rk_F = f4_rank(M_F)
    assert rk_D == 1 and rk_L0 <= 24 and rk_L1 <= rk_L0 + 1 and rk_F >= 60

    # (iii) Razborov-Smolensky false-hit control on N=64, k=5, t=2 (false rate = 1/4 => ~16 false hits!)
    rs_false_hits = 0
    trials_rs = 40
    for _ in range(trials_rs):
        c1 = [rng.randrange(2) for _ in range(5)]
        c2 = [rng.randrange(2) for _ in range(5)]
        for s in C64:
            if s == C64[-1]:
                continue
            y = [1 if (A64[0] + B64[0] - (M_rk - s)) % p != 0 else 0 for p in primes]
            l1 = sum(ci * yi for ci, yi in zip(c1, y)) % 2
            l2 = sum(ci * yi for ci, yi in zip(c2, y)) % 2
            if l1 == 0 and l2 == 0:
                rs_false_hits += 1
    avg_rs_fp = rs_false_hits / trials_rs
    assert 10.0 <= avg_rs_fp <= 22.0  # expected 63 / 4 = 15.75
    lines.append(
        f"[PASS 1D] Theorem 1B walls verified: additive-MVF non-singletons={non_singleton}/50 >= 44; "
        f"64x64 single-triple F4 ranks: D={rk_D}, L0={rk_L0}<=24, L1={rk_L1}<=25, F_C={rk_F}/64 (near-full!); "
        f"Razborov-Smolensky t=2 avg false hits={avg_rs_fp:.2f} (theory 15.75)"
    )
    return "\n".join(lines)


# =============================================================================
# SUITE 2: Theorem 2A & 2B — Carry-Adjusted Base-6 Native PosFree Dvir-Gopi PIR
# =============================================================================

def carry_vectors_base6(a_digits):
    """Exact enumeration of all valid carry vectors c=(c_0..c_t) with c_0=c_t=0 for a + v = b_tilde in base 6, v in {0,1}^t."""
    t = len(a_digits)
    # Forward DP: at step l, c_l in {0,1}; next c_{l+1} = 1[(a_l + c_l + v_l) >= 6] for v_l in {0,1}
    # Reachable next carries from (a_l, c_l):
    #   a_l + c_l <= 4 => next c in {0}
    #   a_l + c_l == 5 => next c in {0, 1} (0 if v_l=0, 1 if v_l=1)
    #   a_l + c_l == 6 => next c in {1} (always carry!)
    dp = {0: [[0]]}
    for l in range(t):
        ndp = {}
        al = a_digits[l]
        for cl, paths in dp.items():
            s = al + cl
            if s <= 4:
                nxt_set = [0]
            elif s == 5:
                nxt_set = [0, 1]
            else:
                nxt_set = [1]
            for nxt in nxt_set:
                if l == t - 1 and nxt != 0:
                    continue
                ndp.setdefault(nxt, []).extend(p + [nxt] for p in paths)
        dp = ndp
    return dp.get(0, [])


def carry_count_transfer_matrix(a_digits):
    """Exact O(t) transfer-matrix count kappa(a) = |C(a)|."""
    # State vector [cnt(c=0), cnt(c=1)]
    c0, c1 = 1, 0
    for al in a_digits:
        if al <= 3:
            # 0->0, 1->0
            c0, c1 = c0 + c1, 0
        elif al == 4:
            # 0->0, 1->{0,1}
            c0, c1 = c0 + c1, c1
        else:  # al == 5
            # 0->{0,1}, 1->1
            c0, c1 = c0, c0 + c1
    return c0  # c_t = 0


def suite_2():
    lines = []
    lines.append("=" * 78)
    lines.append("SUITE 2: Theorem 2A-2B — Carry-Adjusted Base-6 Native PosFree Dvir-Gopi PIR")
    lines.append("=" * 78)

    # 2A: Verify exact telescoping carry identity & transfer matrix count
    rng = random.Random(2027)
    for trial in range(50):
        t = 10
        a_dig = [rng.randrange(6) for _ in range(t - 1)] + [rng.randrange(4)]
        c_list = carry_vectors_base6(a_dig)
        assert len(c_list) == carry_count_transfer_matrix(a_dig)
        a_int = sum(d * (6 ** l) for l, d in enumerate(a_dig))
        v_dig = [rng.randrange(2) for _ in range(t)]
        v_int = sum(d * (6 ** l) for l, d in enumerate(v_dig))
        bt_int = a_int + v_int
        assert bt_int < 6 ** t
        bt_dig = [(bt_int // (6 ** l)) % 6 for l in range(t)]
        matched_c = []
        for c_vec in c_list:
            a_hat = [a_dig[l] + c_vec[l] - 6 * c_vec[l + 1] for l in range(t)]
            v_rec = [bt_dig[l] - a_hat[l] for l in range(t)]
            if all(x in (0, 1) for x in v_rec):
                matched_c.append((c_vec, v_rec))
                # Verify mod-6 congruence: bt - (a + c) == v mod 6
                for l in range(t):
                    assert (bt_dig[l] - (a_dig[l] + c_vec[l])) % 6 == v_rec[l] % 6
        assert len(matched_c) == 1 and matched_c[0][1] == v_dig

    # 2B: Verify run-length vs alternating explosion
    # Run of r consecutive 5s followed by 0 => kappa = r + 1 (linear, NOT 2^r!)
    for r in [4, 8, 12]:
        assert carry_count_transfer_matrix([5] * r + [0]) == r + 1
    # Alternating (5, 3, 5, 3, ...) of length 2k => kappa = 2^k
    for k in [4, 6, 8]:
        assert carry_count_transfer_matrix([5, 3] * k) == (1 << k)
    # Random base-6 digits of length t=36: verify E[log2 kappa(a)] >= t/6
    log2_kappas = [math.log2(carry_count_transfer_matrix([rng.randrange(6) for _ in range(36)] + [0])) for _ in range(400)]
    mean_log2_k = sum(log2_kappas) / len(log2_kappas)
    assert mean_log2_k > 36 / 6.0  # > 6.0 bits
    lines.append(
        f"[PASS 2A-B] Telescoping base-6 carry identity & transfer matrix verified (50/50 exact); "
        f"run(5^12,0)=13<<2^12, alt(5,3)^8=256=2^8, random t=36 E[log2 kappa]={mean_log2_k:.2f} > 6.0=t/6"
    )

    # 2C: Native PosFree (FullHead == RealHead == float64, s<=0, arbitrary duplicates) execution
    # of Carry-Adjusted Base-6 Dvir-Gopi PIR on Grolmusz Z_6^t MVF with GENUINE CASCADING CARRIES!
    # Build Grolmusz degree-2 CRT MVF for m0 = 6 (S_r subsets of size 6? Use m0=7, size 6 => n=7, t=1+7+21=29;
    # or m0=6, size 3? Wait: Grolmusz P2(z) = 1+z+C(z,2) mod 2, P3(z) = z^2 mod 3 vanishes mod 6 iff 6 | z!
    # So take |S_r| = 6 from universe m0 = 8: n = C(8,6) = 28, t = 1 + 8 + 28 = 37!)
    m0 = 8
    pairs = [(i, j) for i in range(m0) for j in range(i + 1, m0)]
    t_mvf = 1 + m0 + len(pairs)  # 37
    subsets = []
    # All 6-subsets of [8]
    def gen_comb(start, cur):
        if len(cur) == 6:
            subsets.append(tuple(cur))
            return
        for i in range(start, m0):
            gen_comb(i + 1, cur + [i])
    gen_comb(0, [])
    assert len(subsets) == 28

    S_mvf_v = []
    S_mvf_u = []
    for S in subsets:
        Sset = set(S)
        v = [1] + [1 if i in Sset else 0 for i in range(m0)] + [1 if (i in Sset and j in Sset) else 0 for i, j in pairs]
        # P(z) = 3*(1+z+C(z,2)) + 4*(z+2*C(z,2)) = 3 + 7z + 11*C(z,2) = 3 + z + 5*C(z,2) mod 6
        u = [3] + [1 if i in Sset else 0 for i in range(m0)] + [5 if (i in Sset and j in Sset) else 0 for i, j in pairs]
        S_mvf_v.append(v)
        S_mvf_u.append(u)

    # Verify MVF property
    for r in range(28):
        for r2 in range(28):
            ip = sum(x * y for x, y in zip(S_mvf_u[r], S_mvf_v[r2])) % 6
            if r == r2:
                assert ip == 0
            else:
                assert ip in (1, 3, 4)

    # Exact O(t) penalty E_MVF(v)
    def E_mvf(v):
        pen = sum(x * (x - 1) for x in v) + (v[0] - 1) ** 2 + (sum(v[1:1 + m0]) - 6) ** 2
        for idx_p, (i, j) in enumerate(pairs):
            pen += (v[1 + m0 + idx_p] - v[1 + i] * v[1 + j]) ** 2
        return pen

    for v in S_mvf_v:
        assert E_mvf(v) == 0

    # Choose subset C of size 10 from S_mvf (with skewed duplicates 1..3),
    # and build A_rows with GENUINE CASCADING BASE-6 CARRIES (runs of 5s and 4s, kappa(a) <= 8!)
    C_idx = list(range(0, 20, 2))  # 10 distinct MVF vectors in C
    C_reps = [1, 2, 3, 1, 2, 1, 3, 2, 1, 2]
    C_phys = []
    for r, rep in zip(C_idx, C_reps):
        C_phys.extend([r] * rep)

    # Construct 6 A-tokens with genuine base-6 carries (specifically placing 5,5,5 runs at coordinates where v_r=1!)
    A_digs = []
    B_digs = []
    A_truth = []
    for q_i in range(6):
        a = [rng.randrange(4) for _ in range(t_mvf)]
        # Plant a carry chain: positions 0, 1, 2 set to 5, 5, 4 (so v[0]=1 ALWAYS triggers cascading carry c1=1, c2=1, and c3=v[2]!)
        a[0] = 5
        a[1] = 5
        a[2] = 4
        a[3] = 2  # stops carry
        k_a = carry_count_transfer_matrix(a)
        assert 2 <= k_a <= 8
        A_digs.append(a)
        if q_i < 3:
            # Positive: pick r in C_idx, form b_tilde = a + v_r in BASE 6 WITH CARRIES!
            r_true = C_idx[q_i]
            a_int = sum(d * (6 ** l) for l, d in enumerate(a))
            v_int = sum(d * (6 ** l) for l, d in enumerate(S_mvf_v[r_true]))
            bt_int = a_int + v_int
            assert bt_int < 6 ** t_mvf
            bt = [(bt_int // (6 ** l)) % 6 for l in range(t_mvf)]
            # Verify genuine cascading carry occurred: bt[0]==0, bt[1]==v[1], carry into pos 2!
            assert bt[0] == 0 and (bt[1] - a[1]) % 6 != S_mvf_v[r_true][1]  # carry genuinely changed digit 1!
            B_digs.append(bt)
            A_truth.append(1)
        else:
            # Negative: pick r NOT in C_idx (still valid MVF + cascading carries!)
            r_neg = 1 + 2 * (q_i - 3)
            assert r_neg not in C_idx
            a_int = sum(d * (6 ** l) for l, d in enumerate(a))
            v_int = sum(d * (6 ** l) for l, d in enumerate(S_mvf_v[r_neg]))
            bt_int = a_int + v_int
            bt = [(bt_int // (6 ** l)) % 6 for l in range(t_mvf)]
            B_digs.append(bt)
            A_truth.append(0)

    # Double-check true Match3 status across all A x B pairs
    C_set_int = {sum(d * (6 ** l) for l, d in enumerate(S_mvf_v[r])) for r in C_idx}
    B_ints = [sum(d * (6 ** l) for l, d in enumerate(bt)) for bt in B_digs]
    for i, a in enumerate(A_digs):
        a_int = sum(d * (6 ** l) for l, d in enumerate(a))
        true_hit = 1 if any((bi - a_int) in C_set_int for bi in B_ints) else 0
        assert true_hit == A_truth[i]

    # Native PosFree execution: Layer 0 dedup C, Layer 1 Dvir-Gopi F4 eval at all carry-adjusted queries z=(a+c) mod 6 and b_tilde,
    # Layer 2 exact O(t)-rank E_MVF(bt - a_hat(c)) + J_b parity OR!
    N_tot = len(C_phys) + len(A_digs) + len(B_digs)
    Z_anc = len(A_digs) + len(B_digs)
    beta = Decimal(int(math.ceil(math.log(16 * (N_tot ** 3)))))
    S_int = 1 << 48
    S0_scale = 1 << 16

    # Layer 0: exact C multiplicities (FullHead == RealHead == float64)
    C_mults = []
    for r in C_phys:
        vr = S_mvf_v[r]
        sc_d = [-beta * Decimal(sum((vr[l] - S_mvf_v[r2][l]) ** 2 for l in range(t_mvf))) for r2 in C_phys] + [Decimal(0)] * Z_anc
        sc_f = [float(x) for x in sc_d]
        vc = [Decimal(1)] * len(C_phys) + [Decimal(0)] * Z_anc
        va = [Decimal(0)] * len(C_phys) + [Decimal(1)] * Z_anc
        mf = int((Decimal(Z_anc) * full_head_dec(S_int, sc_d, vc) / full_head_dec(S_int, sc_d, va)) + Decimal("0.5"))
        mr = int((Decimal(Z_anc) * real_head_dec(S_int, sc_d, vc) / real_head_dec(S_int, sc_d, va)) + Decimal("0.5"))
        m64 = int(round(Z_anc * float64_head(sc_f, [float(x) for x in vc]) / float64_head(sc_f, [float(x) for x in va])))
        assert mf == mr == m64 == C_phys.count(r)
        C_mults.append(mf)

    # Layer 1 helper: exact PosFree Dvir-Gopi evaluation (F(z), grad F(z)) at any z in Z_6^{37}
    def eval_dg_posfree(z):
        ips = [sum(z[l] * S_mvf_u[r][l] for l in range(t_mvf)) for r in C_phys]
        Fz = 0
        gFz = [0] * t_mvf
        gam_pow = [1, 2, 3]
        present_c = sorted(set(ips))
        check_c = present_c + [c for c in [0, 1] if c not in present_c][:1]
        anc_d = [Decimal(0)] * len(C_phys) + [Decimal(1)] * Z_anc
        anc_f = [float(x) for x in anc_d]
        v1_d = [Decimal(S0_scale // m) for m in C_mults] + [Decimal(0)] * Z_anc
        v1_f = [float(x) for x in v1_d]
        for c in check_c:
            sc_d = [-beta * Decimal((ip - c) ** 2) for ip in ips] + [Decimal(0)] * Z_anc
            sc_f = [float(x) for x in sc_d]
            wf = full_weights_dec(S_int, sc_d)
            wr = real_weights_dec(sc_d)
            w64 = float64_weights(sc_f)

            af = full_head_from_weights(S_int, wf, anc_d)
            ar = real_head_from_weights(S_int, wr, anc_d)
            a64 = float64_head_from_weights(w64, anc_f)

            cf = int((Decimal(Z_anc) * full_head_from_weights(S_int, wf, v1_d) / (af * Decimal(S0_scale))) + Decimal("0.5"))
            cr = int((Decimal(Z_anc) * real_head_from_weights(S_int, wr, v1_d) / (ar * Decimal(S0_scale))) + Decimal("0.5"))
            c64 = int(round(Z_anc * float64_head_from_weights(w64, v1_f) / (a64 * S0_scale)))
            assert cf == cr == c64
            gp = gam_pow[c % 3]
            if cf % 2 == 1:
                Fz ^= gp
            if cf > 0:
                for l in range(t_mvf):
                    vl_d = [Decimal((S0_scale // m) * (S_mvf_u[r][l] % 2)) for r, m in zip(C_phys, C_mults)] + [Decimal(0)] * Z_anc
                    gl_f = int((Decimal(Z_anc) * full_head_from_weights(S_int, wf, vl_d) / (af * Decimal(S0_scale))) + Decimal("0.5"))
                    gl_r = int((Decimal(Z_anc) * real_head_from_weights(S_int, wr, vl_d) / (ar * Decimal(S0_scale))) + Decimal("0.5"))
                    assert gl_f == gl_r
                    if gl_f % 2 == 1:
                        gFz[l] ^= gp
        return Fz, gFz

    # Evaluate B states
    B_states = [eval_dg_posfree(bt) for bt in B_digs]
    # Evaluate A carry-adjusted states & run Layer 2 PosFree exact OR across all carry vectors c in C(a)
    nB = len(B_digs)
    Z_anc_L2 = N_tot - nB
    for i, a in enumerate(A_digs):
        c_vecs = carry_vectors_base6(a)
        hit_full = hit_real = hit_64 = 0
        for c_vec in c_vecs:
            z_a = [(a[l] + c_vec[l]) % 6 for l in range(t_mvf)]
            a_hat = [a[l] + c_vec[l] - 6 * c_vec[l + 1] for l in range(t_mvf)]
            Fa, gFa = eval_dg_posfree(z_a)
            # Layer 2: for each j in B, compute exact E_mvf(bt - a_hat) and J0, J1 in F4!
            # L0 = Fa + <gFa, v mod 2>, L1 = Fb + <gFb, v mod 2>
            # gamma*L0 + L1 != 0 iff bit0 or bit1 is odd!
            pen_list = []
            J0_list = []
            J1_list = []
            for j, bt in enumerate(B_digs):
                v = [bt[l] - a_hat[l] for l in range(t_mvf)]
                pen = E_mvf(v)
                pen_list.append(pen)
                Fb, gFb = B_states[j]
                if pen == 0:
                    L0 = Fa
                    L1 = Fb
                    for l in range(t_mvf):
                        if v[l] == 1:
                            L0 ^= gFa[l]
                            L1 ^= gFb[l]
                    dec = f4_mul(2, L0) ^ L1
                    J0_list.append(dec & 1)
                    J1_list.append((dec >> 1) & 1)
                else:
                    J0_list.append(0)
                    J1_list.append(0)
            # Native PosFree Layer-2 head for b in {0,1}, odd target c=1 (general c odd in [1, 2t+3]):
            for J_bits in (J0_list, J1_list):
                sc_d = [-beta * Decimal(pen_list[j] + (J_bits[j] - 1) ** 2) for j in range(nB)] + [Decimal(0)] * Z_anc_L2
                sc_f = [float(x) for x in sc_d]
                val_d = [Decimal(1)] * nB + [Decimal(0)] * Z_anc_L2
                of = full_head_dec(S_int, sc_d, val_d)
                or_ = real_head_dec(S_int, sc_d, val_d)
                o64 = float64_head(sc_f, [float(x) for x in val_d])
                thresh = Decimal(1) / Decimal(2 * N_tot)
                if of >= thresh:
                    hit_full = 1
                if or_ >= thresh:
                    hit_real = 1
                if o64 >= float(thresh):
                    hit_64 = 1
        assert hit_full == hit_real == hit_64 == A_truth[i], f"Base-6 carry A[{i}] mismatch"

    lines.append(
        "[PASS 2C] Native PosFree Carry-Adjusted Base-6 Dvir-Gopi Match3 (t=37, Grolmusz m0=8, "
        "genuine cascading 5-5-4 carries, skewed C reps 1..3): 6/6 exact (3 pos, 3 neg), FullHead==RealHead==float64, s<=0"
    )
    return "\n".join(lines)


# =============================================================================
# SUITE 3: Theorem 3A & 3B — Sidon TV Mass & L-Layer Adaptive k-Server PIR
# =============================================================================

def suite_3():
    lines = []
    lines.append("=" * 78)
    lines.append("SUITE 3: Theorem 3A-3B — Sidon Single-Triple TV Mass & L-Layer k-Server PIR")
    lines.append("=" * 78)

    # 3A: Empirical + exact analytical check of Pr[distinct Sidon] under P and Q at M = N^4
    rng = random.Random(303)
    for N in [16, 32]:
        M = N ** 4
        trials = 400
        sidon_P = 0
        sidon_Q = 0
        for _ in range(trials):
            # P: uniform
            X = [rng.randrange(M) for _ in range(N)]
            if len(set(X)) == N:
                sums = {(X[i] + X[j]) % M for i in range(N) for j in range(i, N)}
                if len(sums) == N * (N + 1) // 2:
                    sidon_P += 1
            # Q: uniform with 1 planted triple (0, 1, 2)
            Y = [rng.randrange(M) for _ in range(N)]
            Y[2] = (-Y[0] - Y[1]) % M
            if len(set(Y)) == N:
                sums = {(Y[i] + Y[j]) % M for i in range(N) for j in range(i, N)}
                if len(sums) == N * (N + 1) // 2:
                    # Check unique matching triple
                    Yset = set(Y)
                    tr_cnt = 0
                    for i in range(N):
                        for j in range(i, N):
                            if (-(Y[i] + Y[j])) % M in Yset:
                                tr_cnt += 1
                    if tr_cnt == 3:  # 3 unordered pairs of the 1 distinct triple
                        sidon_Q += 1
        # Exact union bound floor: 1 - (3*C(N,4) + 3*C(N,3) + C(N,2)) / N^4
        ub_fail = (3 * math.comb(N, 4) + 3 * math.comb(N, 3) + math.comb(N, 2)) / M
        floor_p = 1.0 - ub_fail
        assert floor_p > 0.85
        assert sidon_P / trials > 0.80 and sidon_Q / trials > 0.80
        lines.append(
            f"[PASS 3A] N={N}, M=N^4={M}: exact analytical floor >= {floor_p:.4f} (>7/8-O(1/N)); "
            f"empirical Sidon(P)={sidon_P/trials:.3f}, Sidon+UniqueTriple(Q)={sidon_Q/trials:.3f}"
        )

    # 3B: Exhaustive 3-layer (L=3, k2=1, k3=1) adaptive stopping-time inequality check
    # Over Z_11 (m=11, 1331 states, exact!) with eta=0.7 (thresh = 1.7/11 = 0.1545)
    # so BOTH Q(B) and Q(A\B) are strictly in (0, 1):
    #   bit 1 (Party 2, L1): b1 = 1[x2 in {0, 1, 2}]           (p2=1/3 > thresh if 1; 1/8 < thresh if 0)
    #   bit 2 (Party 3, L2): b2 = 1[(x3 + b1) % 11 in {0,1,2}] (p3=1/3 > thresh if 1; 1/8 < thresh if 0)
    #   bit 3 (Party 2, L3): b3 = 1[(x2 + 2*b2) % 11 == 3]     (p2=1 > thresh if 1; 1/7 < thresh if 0)
    m_g = 11
    eta = 0.7
    thresh = (1.0 + eta) / m_g  # 1.7 / 11 = 0.154545...
    total_P = m_g ** 3
    total_Q = m_g ** 2
    P_B2 = P_B3 = Q_B = Q_A_minus_B = P_A = 0.0
    for x1 in range(m_g):
        for x2 in range(m_g):
            for x3 in range(m_g):
                in_Q = ((x1 + x2 + x3) % m_g == 0)
                wP = 1.0 / total_P
                wQ = (1.0 / total_Q) if in_Q else 0.0

                b1 = 1 if x2 in (0, 1, 2) else 0
                p2_1 = (1.0 / 3.0) if b1 == 1 else (1.0 / 8.0)
                p3_1 = 1.0 / m_g

                b2 = 1 if ((x3 + b1) % m_g) in (0, 1, 2) else 0
                p2_2 = p2_1
                p3_2 = (1.0 / 3.0) if b2 == 1 else (1.0 / 8.0)

                b3 = 1 if ((x2 + 2 * b2) % m_g) == 3 else 0
                cons2 = [v for v in range(m_g) if (1 if v in (0, 1, 2) else 0) == b1 and (1 if ((v + 2 * b2) % m_g) == 3 else 0) == b3]
                p2_3 = 1.0 / len(cons2)
                p3_3 = p3_2

                sig2 = next((t for t, p in [(1, p2_1), (2, p2_2), (3, p2_3)] if p > thresh), 99)
                sig3 = next((t for t, p in [(1, p3_1), (2, p3_2), (3, p3_3)] if p > thresh), 99)
                B2 = (sig2 < 99)
                B3 = (sig3 < 99)
                B = B2 or B3
                A = (b1 == 0 and b2 == 0 and b3 == 0) or (b1 == 1 and b2 == 1)

                if B2:
                    P_B2 += wP
                if B3:
                    P_B3 += wP
                if B:
                    Q_B += wQ
                if A:
                    P_A += wP
                if A and not B:
                    Q_A_minus_B += wQ

    assert 0.2 < Q_B < 0.8 and 0.1 < Q_A_minus_B < 0.7 and 0.1 < P_A < 0.8
    assert Q_B <= (1.0 + eta) * (P_B2 + P_B3) + 1e-12
    assert Q_A_minus_B <= (1.0 + eta) * P_A + 1e-12

    # Check depth threshold L_min(k, delta=0.05) for N = 2^40
    N_exp = 40
    depth_table = []
    for k_srv in [2, 3, 7]:
        L_min = math.ceil((0.55 * N_exp) / math.log2(k_srv + 1))
        depth_table.append((k_srv, L_min))
    assert depth_table[0] == (2, 14) and depth_table[1] == (3, 11) and depth_table[2] == (7, 8)
    lines.append(
        f"[PASS 3B] Exhaustive 1331-state L=3 adaptive stopping-time audit (eta=0.7): "
        f"Q(B)={Q_B:.4f} <= 1.7*(P(B2)+P(B3))={1.7*(P_B2+P_B3):.4f}, "
        f"Q(A\\B)={Q_A_minus_B:.4f} <= 1.7*P(A)={1.7*P_A:.4f}; "
        f"N=2^40 delta=0.05 depth thresholds (k, L_min)={depth_table}"
    )
    return "\n".join(lines)


# =============================================================================
# SUITE 4: Theorem 4A & 4B — Polynomial/Power-Sum Coded Computing & A17/A18 Mod-P
# =============================================================================

def poly_mul_mod(A, B, Q):
    res = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            res[i + j] = (res[i + j] + a * b) % Q
    return res


def poly_eval_mod(P, x, Q):
    acc = 0
    for c in reversed(P):
        acc = (acc * x + c) % Q
    return acc


def rank_fq(mat, Q):
    m = [row[:] for row in mat]
    rows, cols = len(m), len(m[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], Q - 2, Q)
        m[r] = [(x * inv) % Q for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [(m[i][j] - fac * m[r][j]) % Q for j in range(cols)]
        r += 1
    return r


def suite_4():
    lines = []
    lines.append("=" * 78)
    lines.append("SUITE 4: Theorem 4A-4B — Polynomial/Power-Sum Coded Computing & Mod-P Law")
    lines.append("=" * 78)

    # 4A: Characteristic polynomial root destruction vs Power-sum Hadamard squaring & Sidon Hankel rank
    # Use prime Q = 10007, generator g = 5 (ord = 10006, embed Sidon set mod 10006)
    Q_p = 10007
    g_gen = 5
    X_sid, _ = build_sidon_single_triple(24, 10006, seed=77)
    # Split into q = 4 blocks of size L = 6
    blocks = [X_sid[i * 6:(i + 1) * 6] for i in range(4)]
    polys = []
    for blk in blocks:
        P = [1]
        for x in blk:
            gx = pow(g_gen, x, Q_p)
            P = poly_mul_mod(P, [(-gx) % Q_p, 1], Q_p)
        assert len(P) == 7  # degree L=6
        polys.append(P)

    # Linear combination P_comb = sum alpha_u P_u still has degree 6 (breaks disjoint-support conservation!)
    alphas = [1, 3, 7, 11]
    P_comb = [sum(alphas[u] * polys[u][d] for u in range(4)) % Q_p for d in range(7)]
    roots_survived = sum(1 for x in X_sid if poly_eval_mod(P_comb, pow(g_gen, x, Q_p), Q_p) == 0)
    assert roots_survived == 0  # 100% root destruction!

    # Power-sum Hadamard squaring: p_u[k] = sum_{x in X_u} g^{k x} mod Q_p
    K_ps = 2 * 21 + 2  # 2 * C(L+1, 2) + 2 = 44
    p_vecs = [[sum(pow(g_gen, k * x, Q_p) for x in blk) % Q_p for k in range(K_ps)] for blk in blocks]
    # Coded combination p_tilde = sum alpha_u p_u
    p_tilde = [sum(alphas[u] * p_vecs[u][k] for u in range(4)) % Q_p for k in range(K_ps)]
    # Verify exact Hadamard identity: p_tilde[k]^2 == sum_{u,v} alpha_u alpha_v p_{X_u + X_v}[k]
    for k in range(K_ps):
        lhs = (p_tilde[k] * p_tilde[k]) % Q_p
        rhs = 0
        for u in range(4):
            for v in range(4):
                p_uv = sum(pow(g_gen, k * (x + y), Q_p) for x in blocks[u] for y in blocks[v]) % Q_p
                rhs = (rhs + alphas[u] * alphas[v] * p_uv) % Q_p
        assert lhs == rhs

    # Verify exact Hankel rank of block-pair sumset X_0 + X_1 (size L^2 = 36) and X_0 + X_0 (size C(7,2) = 21)
    # Build Hankel matrix H_{a, b} = p_{X_0 + X_0}[a + b] of size 22 x 22
    p00 = [(p_vecs[0][k] * p_vecs[0][k]) % Q_p for k in range(K_ps)]
    H22 = [[p00[a + b] for b in range(22)] for a in range(22)]
    rk_H = rank_fq(H22, Q_p)
    assert rk_H == 21  # exact C(L+1, 2) = 21!
    lines.append(
        f"[PASS 4A] Polynomial/Power-Sum Coded Computing verified (N=24, q=4, L=6, Q={Q_p}): "
        f"linear combo deg=6 destroys {24 - roots_survived}/24 roots; Hadamard squaring exact ({K_ps}/{K_ps}); "
        f"Sidon block-pair Hankel rank={rk_H} == C(L+1,2)=21 (forces K>=L^2 & m*R=Omega(N))"
    )

    # 4B: A17 + A18 Mod-P Pre-Filter Crossing Law on Single-Triple Sidon Input (N=64, M=64^4)
    N = 64
    M = N ** 4
    X64, tr64 = build_sidon_single_triple(N, M, seed=404)
    # Test primes near N^alpha for alpha in [1.25, 1.4, 1.5, 1.6, 5/3, 1.75]
    def next_prime(n):
        n = max(2, int(n))
        while True:
            if all(n % d != 0 for d in range(2, int(math.isqrt(n)) + 1)):
                return n
            n += 1

    crossing_log = []
    for alpha in [1.25, 1.40, 1.50, 1.60, 5.0 / 3.0, 1.75]:
        P_mod = next_prime(N ** alpha)
        # Count total mod-P triples (x_i + x_j + x_k == 0 mod P) and per-target false collisions Delta_P
        rem_cnt = {}
        for x in X64:
            r = x % P_mod
            rem_cnt[r] = rem_cnt.get(r, 0) + 1
        total_modP = 0
        for x in X64:
            for y in X64:
                t = (-x - y) % P_mod
                total_modP += rem_cnt.get(t, 0)
        avg_delta_P = (total_modP - 6) / N  # exclude 6 ordered perms of the 1 true triple
        w_ntt = P_mod / N
        w_list = math.sqrt(N * max(1.0, avg_delta_P))
        min_w = min(w_ntt, w_list)
        crossing_log.append((alpha, P_mod, avg_delta_P, w_ntt, w_list, min_w))
    # Verify crossing peak near alpha = 5/3 where min(w_ntt, w_list) ~ N^{2/3} = 16 >> sqrt(64) = 8
    peak = max(crossing_log, key=lambda row: row[5])
    assert abs(peak[0] - 5.0 / 3.0) < 0.15 and peak[5] > 1.5 * math.sqrt(N)
    # Verify at P = N^{1.75} (above N^{1.5}), avg_delta_P < sqrt(N) = 8 (so M_Omega has rank <= O(N^{0.25}) << sqrt(N),
    # yet w_ntt = P/N = N^{0.75} = 22.6 >> sqrt(N)!)
    assert crossing_log[-1][2] < math.sqrt(N) and crossing_log[-1][3] > 2.5 * math.sqrt(N)
    lines.append(
        f"[PASS 4B] A17+A18 Mod-P Crossing Law verified on N=64 Sidon single-triple (sqrt(N)=8.0, N^(2/3)=16.0): "
        f"peak at alpha={peak[0]:.3f} (P={peak[1]}), Delta_P={peak[2]:.2f}, "
        f"W_NTT={peak[3]:.1f}, W_list={peak[4]:.1f}, min={peak[5]:.1f} >> sqrt(N); "
        f"at alpha=1.75: Delta_P={crossing_log[-1][2]:.2f} < sqrt(N) while W_NTT={crossing_log[-1][3]:.1f}"
    )
    return "\n".join(lines)


# =============================================================================
# SUITE 5: Theorem 5 — Deterministic, Strictly s<=0, float64-Safe, FullHead &
#          RealHead All-Output Solver (Reuse + Strict, Arbitrary Duplicates)
# =============================================================================

def radix4_digits(x: int, base: int):
    d0 = x % base
    x //= base
    d1 = x % base
    x //= base
    d2 = x % base
    d3 = x // base
    return (d0, d1, d2, d3)


def radix4_dist2(a_dig, b_dig) -> int:
    return sum((x - y) ** 2 for x, y in zip(a_dig, b_dig))


def run_deterministic_posfree_match3(xs, M, run_decimal=True):
    """Exact deterministic PosFree.lean solver (FullHead, RealHead, float64) for BOTH
    reuse and strict distinct-index all-output Match3 mod M with arbitrary duplicates.

    Strictly s <= 0, 4-digit radix-split float64-safe logits, integer payloads only
    (zero 1/m_j fractions, zero dummy anchors), L = O(log N), H <= 3, m = O(sqrt(d)).
    """
    N = len(xs)
    bits = max(1, (M - 1).bit_length())
    base_r = max(2, int(math.ceil(M ** 0.25)) + 1)
    beta = Decimal(int(math.ceil(math.log(64 * (N ** 3)))))
    beta_f = float(beta)
    S_int = 1 << 52
    S0_scale = 1 << 18  # >= 16 * N^2 for N <= 128

    def eval_three_modes(sc_d, val_d):
        sc_f = [float(s) for s in sc_d]
        val_f = [float(v) for v in val_d]
        o64 = float64_head(sc_f, val_f)
        if run_decimal:
            of = full_head_dec(S_int, sc_d, val_d)
            or_ = real_head_dec(S_int, sc_d, val_d)
            return of, or_, o64
        return Decimal(str(o64)), Decimal(str(o64)), o64

    # -------------------------------------------------------------------------
    # STAGE 1A: Pass 1 Binary-Trie Exact Physical Subtree Count & Multiplicity
    # L = bits layers, H = 1 head/layer, strictly s <= 0, ZERO anchors!
    # -------------------------------------------------------------------------
    n_sub = [N] * N           # exact known physical size of row i's current prefix node (>= 1!)
    mult_rk = [0] * N         # multiset rank
    sub_history = []          # save n_sub at each level l for Pass 2

    for l in range(bits):
        sub_history.append(n_sub[:])
        shift = bits - 1 - l
        prefs = [x >> (shift + 1) for x in xs]
        pref_digs = [radix4_digits(p, base_r) for p in prefs]
        cur_bits = [(x >> shift) & 1 for x in xs]
        val_bit0 = [Decimal(1 - b) for b in cur_bits]

        next_n = [0] * N
        next_rk = [0] * N
        # Deduplicate computation across identical row states (position-free invariant!)
        cache = {}
        for i in range(N):
            key = (xs[i],)
            if key in cache:
                next_n[i], next_rk[i] = cache[key]
                continue
            pi_d = pref_digs[i]
            sc_d = [-beta * Decimal(radix4_dist2(pi_d, pref_digs[j])) for j in range(N)]
            assert all(s <= 0 for s in sc_d)
            of, or_, o64 = eval_three_modes(sc_d, val_bit0)
            ni = n_sub[i]
            c0_f = int(of * Decimal(ni) + Decimal("0.5"))
            c0_r = int(or_ * Decimal(ni) + Decimal("0.5"))
            c0_64 = int(round(o64 * ni))
            assert c0_f == c0_r == c0_64, f"Pass1 mismatch at l={l}, i={i}: {c0_f}, {c0_r}, {c0_64}"
            if cur_bits[i] == 0:
                nn, nr = c0_f, mult_rk[i]
            else:
                nn, nr = ni - c0_f, mult_rk[i] + c0_f
            next_n[i], next_rk[i] = nn, nr
            cache[key] = (nn, nr)
        n_sub = next_n
        mult_rk = next_rk

    m_phys = n_sub[:]  # exact multiplicity m_i >= 1 for every row i!

    # -------------------------------------------------------------------------
    # STAGE 1B: Pass 2 Binary-Trie Exact Unique Rank u_i in [0, d-1] & Diversity d
    # L = bits layers, H = 1 head/layer, strictly integer payloads floor(S0 / m_j)
    # -------------------------------------------------------------------------
    # Uniform head (1 layer, s=0) gives exact diversity d = round(N * y / S0)
    sc0 = [Decimal(0)] * N
    v_inv_m = [Decimal(S0_scale // m) for m in m_phys]
    df, dr, d64 = eval_three_modes(sc0, v_inv_m)
    d_f = int(df * Decimal(N) / Decimal(S0_scale) + Decimal("0.5"))
    d_r = int(dr * Decimal(N) / Decimal(S0_scale) + Decimal("0.5"))
    d_64 = int(round(d64 * N / S0_scale))
    assert d_f == d_r == d_64 == len(set(xs))
    d = d_f

    u_rk = [0] * N
    for l in range(bits):
        shift = bits - 1 - l
        prefs = [x >> (shift + 1) for x in xs]
        pref_digs = [radix4_digits(p, base_r) for p in prefs]
        cur_bits = [(x >> shift) & 1 for x in xs]
        val_d0 = [Decimal((1 - cur_bits[j]) * (S0_scale // m_phys[j])) for j in range(N)]
        n_lvl = sub_history[l]

        next_u = [0] * N
        cache = {}
        for i in range(N):
            key = (xs[i],)
            if key in cache:
                next_u[i] = cache[key]
                continue
            if cur_bits[i] == 0:
                next_u[i] = u_rk[i]
                cache[key] = u_rk[i]
                continue
            pi_d = pref_digs[i]
            sc_d = [-beta * Decimal(radix4_dist2(pi_d, pref_digs[j])) for j in range(N)]
            of, or_, o64 = eval_three_modes(sc_d, val_d0)
            ni = n_lvl[i]
            d0_f = int(of * Decimal(ni) / Decimal(S0_scale) + Decimal("0.5"))
            d0_r = int(or_ * Decimal(ni) / Decimal(S0_scale) + Decimal("0.5"))
            d0_64 = int(round(o64 * ni / S0_scale))
            assert d0_f == d0_r == d0_64
            next_u[i] = u_rk[i] + d0_f
            cache[key] = next_u[i]
        u_rk = next_u

    # Verify exact sorted unique ranks
    sorted_u = sorted(set(xs))
    for i in range(N):
        assert sorted_u[u_rk[i]] == xs[i]
        assert m_phys[i] == xs.count(xs[i])

    # -------------------------------------------------------------------------
    # STAGE 2: Deterministic Diagonal-Antichain Block Join (Reuse + Strict)
    # -------------------------------------------------------------------------
    B = max(1, int(math.isqrt(d // 6)))
    L_blk = (d + B - 1) // B
    blk_id = [u // L_blk for u in u_rk]
    blk_off = [u % L_blk for u in u_rk]
    blk_sz = [min(L_blk, d - b * L_blk) for b in range(B)]

    # Layer S2.1 (H=1, m=2B, s=0): broadcast exact block min/max boundaries (m_b, M_b)
    # For each block b, min row has u == b*L_blk, max row has u == b*L_blk + blk_sz[b] - 1.
    # Payload on boundary row: (S0 // m_j) * x_j => uniform head recovers exact x_j!
    b_min = [0] * B
    b_max = [0] * B
    for b in range(B):
        u_lo = b * L_blk
        u_hi = u_lo + blk_sz[b] - 1
        v_lo = [Decimal((S0_scale // m_phys[j]) * xs[j]) if u_rk[j] == u_lo else Decimal(0) for j in range(N)]
        v_hi = [Decimal((S0_scale // m_phys[j]) * xs[j]) if u_rk[j] == u_hi else Decimal(0) for j in range(N)]
        of, or_, o64 = eval_three_modes(sc0, v_lo)
        lo_f = int(of * Decimal(N) / Decimal(S0_scale) + Decimal("0.5"))
        lo_r = int(or_ * Decimal(N) / Decimal(S0_scale) + Decimal("0.5"))
        lo_64 = int(round(o64 * N / S0_scale))
        assert lo_f == lo_r == lo_64 == sorted_u[u_lo]
        b_min[b] = lo_f

        of, or_, o64 = eval_three_modes(sc0, v_hi)
        hi_f = int(of * Decimal(N) / Decimal(S0_scale) + Decimal("0.5"))
        hi_r = int(or_ * Decimal(N) / Decimal(S0_scale) + Decimal("0.5"))
        hi_64 = int(round(o64 * N / S0_scale))
        assert hi_f == hi_r == hi_64 == sorted_u[u_hi]
        b_max[b] = hi_f

    # Local act: enumerate all active block triples (a, b, c) for wraps s in {0, M, 2M}
    active_triples = []
    for a in range(B):
        for b in range(B):
            for c in range(B):
                lo_s = b_min[a] + b_min[b] + b_min[c]
                hi_s = b_max[a] + b_max[b] + b_max[c]
                if any(lo_s <= target_s <= hi_s for target_s in (0, M, 2 * M)):
                    active_triples.append((a, b, c))
    # Diagonal-antichain guarantee: <= 1 + 2*(3B^2 - 3B + 1) = 6B^2 - 6B + 3 <= d
    assert len(active_triples) <= max(1, 6 * B * B - 6 * B + 3)
    assert len(active_triples) <= d

    # Layer S2.2 (H=3, m=2*L_blk, s<=0): worker z (unique rank u_rk == z < len(active_triples))
    # fetches ALL (x_{(u)}, min(m_{(u)}, 3)) in blocks G_a, G_b, G_c using exact block equality + known physical block weight
    # Wait: to avoid needing physical block weight n_{G_a}, include a 1-word coordinate recovering n_{G_a} OR
    # use normalized ratio y_val / y_unit where y_unit has payload (S0 // m_j) * 1[blk_off==0]!
    # Since blk_off == 0 exists uniquely in every nonempty block G_a, y_unit = (S0 / n_{G_a})!
    # Therefore y_val / y_unit = exact integer value x_{(a, o)} (and min(m, 3)) with ZERO knowledge of n_{G_a}!!
    worker_reuse = {}   # z -> list of length L_blk
    worker_strict = {}  # z -> list of length L_blk

    def fetch_block_posfree(target_b):
        # Strictly s <= 0 block-ID equality head (target_b in [0, B-1])
        sc_d = [-beta * Decimal((target_b - blk_id[j]) ** 2) for j in range(N)]
        sc_f = [float(s) for s in sc_d]
        wf = full_weights_dec(S_int, sc_d) if run_decimal else None
        wr = real_weights_dec(sc_d) if run_decimal else None
        w64 = float64_weights(sc_f)

        def eval_w(val_d):
            val_f = [float(v) for v in val_d]
            o64 = float64_head_from_weights(w64, val_f)
            if run_decimal:
                return full_head_from_weights(S_int, wf, val_d), real_head_from_weights(S_int, wr, val_d), o64
            return Decimal(str(o64)), Decimal(str(o64)), o64

        v_unit = [Decimal(S0_scale // m_phys[j]) if (blk_id[j] == target_b and blk_off[j] == 0) else Decimal(0) for j in range(N)]
        uf, ur, u64 = eval_w(v_unit)
        vals_out = []
        mults_out = []
        for off in range(blk_sz[target_b]):
            v_x = [Decimal((S0_scale // m_phys[j]) * xs[j]) if (blk_id[j] == target_b and blk_off[j] == off) else Decimal(0) for j in range(N)]
            v_m = [Decimal((S0_scale // m_phys[j]) * min(m_phys[j], 3)) if (blk_id[j] == target_b and blk_off[j] == off) else Decimal(0) for j in range(N)]
            xf, xr, x64 = eval_w(v_x)
            mf, mr, m64 = eval_w(v_m)
            xv_f = int(xf / uf + Decimal("0.5"))
            xv_r = int(xr / ur + Decimal("0.5"))
            xv_64 = int(round(x64 / u64))
            mv_f = int(mf / uf + Decimal("0.5"))
            mv_r = int(mr / ur + Decimal("0.5"))
            mv_64 = int(round(m64 / u64))
            assert xv_f == xv_r == xv_64 == sorted_u[target_b * L_blk + off]
            assert mv_f == mv_r == mv_64 == min(xs.count(xv_f), 3)
            vals_out.append(xv_f)
            mults_out.append(mv_f)
        return vals_out, mults_out

    # Fetch each block once per active block (position-free: every worker with same (a,b,c) gets identical result)
    block_cache = {}
    for z, (a, b, c) in enumerate(active_triples):
        for bb in (a, b, c):
            if bb not in block_cache:
                block_cache[bb] = fetch_block_posfree(bb)
        va, ma = block_cache[a]
        vb, mb = block_cache[b]
        vc, mc = block_cache[c]
        # Local act inside worker z: exact reuse & strict match vectors for block c
        # Build map for b
        b_map = {vb[o]: mb[o] for o in range(len(vb))}
        w_r = [0] * L_blk
        w_s = [0] * L_blk
        for oc in range(len(vc)):
            xc = vc[oc]
            m_xc = mc[oc]
            for oa in range(len(va)):
                xa = va[oa]
                m_xa = ma[oa]
                xb = (-xc - xa) % M
                if xb in b_map:
                    w_r[oc] = 1
                    m_xb = b_map[xb]
                    # Check strict distinct-index validity using capped multiplicities in {1, 2, 3}
                    need = {xc: 1}
                    need[xa] = need.get(xa, 0) + 1
                    need[xb] = need.get(xb, 0) + 1
                    avail_m = {xc: m_xc, xa: m_xa, xb: m_xb}
                    if all(avail_m[k] >= req for k, req in need.items()):
                        w_s[oc] = 1
        worker_reuse[z] = w_r
        worker_strict[z] = w_s

    # Layer S2.3 (H=1, m=2*L_blk, s<=0): target row i (block c_i, offset o_i) attends to
    # all active workers {z : c_z == c_i} plus self-anchor (with value 0) so Z >= 1 ALWAYS!
    # Output >= 1/(2N) iff at least one worker z has w[o_i] == 1!
    ans_reuse = [0] * N
    ans_strict = [0] * N
    # Key for worker j: if u_rk[j] < len(active_triples), worker_c[j] = active_triples[u_rk[j]][2], else -1
    worker_c = [active_triples[u_rk[j]][2] if u_rk[j] < len(active_triples) else -1 for j in range(N)]
    thresh = Decimal(1) / Decimal(2 * N)

    cache_out = {}
    for i in range(N):
        key = (xs[i],)
        if key in cache_out:
            ans_reuse[i], ans_strict[i] = cache_out[key]
            continue
        ci = blk_id[i]
        oi = blk_off[i]
        # Score = 0 if (worker_c[j] == ci) OR (j is self-group: u_rk[j] == u_rk[i])!
        # Achieved in strictly s<=0 rank-4 product-of-quadratics: -beta * (ci - worker_c[j])^2 * (u_rk[i] - u_rk[j])^2?
        # Even simpler (rank-3, strictly s<=0!): use 2 separate heads (or 1 head with score -beta*(ci - worker_c[j])^2 on workers
        # and score -beta*(1/2)^2? Better: use self-block row as anchor by setting key_c(worker) = ci, key_c(non-worker) = B+1,
        # OR simply use Head 0 (s = -beta*(ci - worker_c[j])^2 on workers, s = -beta/4 on self-block rows as anchor!)).
        # Check: if any worker has worker_c[j]==ci, s=0 dominates s=-beta/4 => output >= 1/(2N) if hit;
        # if NO worker has worker_c[j]==ci, self-block anchor at s=-beta/4 has Z >= e^{-beta/4}, value=0 => output = 0!
        # Wait: in FullHead, e^{-beta/4} must not underflow grid 1/S_int: beta/4 ~ 3*ln(4N) << 52*ln(2) => safe!
        sc_d = []
        vr_d = []
        vs_d = []
        for j in range(N):
            if worker_c[j] == ci:
                sc_d.append(Decimal(0))
                z = u_rk[j]
                vr_d.append(Decimal(worker_reuse[z][oi]))
                vs_d.append(Decimal(worker_strict[z][oi]))
            elif u_rk[j] == u_rk[i]:
                sc_d.append(-beta / Decimal(4))  # built-in self anchor!
                vr_d.append(Decimal(0))
                vs_d.append(Decimal(0))
            else:
                # dist >= 1 => score <= -beta
                sc_d.append(-beta)
                vr_d.append(Decimal(0))
                vs_d.append(Decimal(0))
        rf, rr, r64 = eval_three_modes(sc_d, vr_d)
        sf, sr, s64 = eval_three_modes(sc_d, vs_d)
        out_rf = 1 if rf >= thresh else 0
        out_rr = 1 if rr >= thresh else 0
        out_r64 = 1 if r64 >= float(thresh) else 0
        out_sf = 1 if sf >= thresh else 0
        out_sr = 1 if sr >= thresh else 0
        out_s64 = 1 if s64 >= float(thresh) else 0
        assert out_rf == out_rr == out_r64
        assert out_sf == out_sr == out_s64
        ans_reuse[i], ans_strict[i] = out_rf, out_sf
        cache_out[key] = (out_rf, out_sf)

    return ans_reuse, ans_strict, d, B, L_blk, len(active_triples)


def suite_5():
    lines = []
    lines.append("=" * 78)
    lines.append("SUITE 5: Theorem 5 — Deterministic s<=0 float64-Safe All-Output Match3")
    lines.append("         (FullHead & RealHead, Reuse + Strict, Duplicates & Sidon Controls)")
    lines.append("=" * 78)

    # 5A: Multi-block distinct Sidon input with a SINGLE matching triple at EXACT M = N^4 (N=30, M=810000, B=2!)
    N1 = 30
    M1 = N1 ** 4
    X_sid, tr1 = build_sidon_single_triple(N1, M1, seed=505)
    gt_r, gt_s = match3_ground_truth(X_sid, M1)
    assert sum(gt_r) == 3 and sum(gt_s) == 3
    ar, as_, d, B, Lb, n_act = run_deterministic_posfree_match3(X_sid, M1, run_decimal=True)
    assert ar == gt_r and as_ == gt_s and B >= 2 and n_act > 1
    lines.append(
        f"[PASS 5A] Multi-block Sidon single-triple N={N1}, M=N^4={M1}, triple={tr1}: "
        f"30/30 exact (pos=3, neg=27), Reuse==Strict, FullHead==RealHead==float64, s<=0, B={B}, L_blk={Lb}, act_triples={n_act}"
    )

    # 5B: Heavy-duplicate adversarial instance where Reuse != Strict on multiple rows,
    # covering wraps w=0 (x=0 with mult 1 vs 2 vs 3), w=1, w=2, and 2x+y=M (m_x=1 vs 2)!
    M2 = 20 ** 4  # 160000
    # Construct N=20 rows:
    #   - 0 with mult 2 (reuse=1 via 0+0+0, strict=0 since mult<3! Also 0+a+(M-a) if pair exists!)
    #   - a=1000 (mult 1), b=M2-2000 (mult 1): 2*1000 + (M2-2000) = M2 => reuse=1 for both, strict=0 for both!
    #   - c=3000 (mult 2), d=M2-6000 (mult 1): 2*3000 + (M2-6000) = M2 => reuse=1 AND strict=1 for both!
    #   - e=110000 (mult 1), f=110000 (same!), g=2*M2-220000=100000 (mult 1): w=2 wrap, e mult 2 => strict=1!
    #   - h=70000 (mult 1), p=80000 (mult 1), q=10000 (mult 1): 70000+80000+10000=M2 => distinct triple!
    #   - plus 7 inert distinct/duplicate negatives
    X_dup = [
        0, 0,                  # mult 2: 0+0+0 reuse=1, strict=0 (no x + (-x) = M2 pair!)
        1000, M2 - 2000,       # 2*1000 + (M2-2000)=M2: reuse=1, strict=0!
        3000, 3000, M2 - 6000, # 2*3000 + (M2-6000)=M2: reuse=1, strict=1!
        110000, 110000, 100000,# w=2 wrap: 2*110000 + 100000 = 320000 = 2*M2: reuse=1, strict=1!
        70000, 80000, 10000,   # w=1 distinct triple: reuse=1, strict=1!
        12345, 12345, 12345,   # mult 3 negative!
        23456, 34567, 45678, 56789
    ]
    assert len(X_dup) == 20
    gt_r2, gt_s2 = match3_ground_truth(X_dup, M2)
    diff_rows = sum(1 for a, b in zip(gt_r2, gt_s2) if a != b)
    assert diff_rows == 4  # the two 0s + 1000 + (M2-2000)!
    ar2, as2, d2, B2, Lb2, n_act2 = run_deterministic_posfree_match3(X_dup, M2, run_decimal=True)
    assert ar2 == gt_r2 and as2 == gt_s2
    lines.append(
        f"[PASS 5B] Heavy-duplicate Reuse-vs-Strict N=20, M=20^4={M2} (d={d2}, {diff_rows} rows where Reuse!=Strict, "
        f"wraps w=0,1,2): 20/20 exact for BOTH Reuse ({sum(ar2)} pos) & Strict ({sum(as2)} pos), FullHead==RealHead==float64"
    )

    # 5C: Zero-triple Sidon negative control (N=14, M=14^4) + float64 large-M=128^4 control
    N3 = 14
    M3 = N3 ** 4
    X_neg, tr_tmp = build_sidon_single_triple(N3 + 1, M3, seed=606)
    X_neg = [x for x in X_neg if x != tr_tmp[0]]  # remove 1 element of the unique triple => 0 triples!
    assert len(X_neg) == N3
    gt_r3, gt_s3 = match3_ground_truth(X_neg, M3)
    assert sum(gt_r3) == 0 and sum(gt_s3) == 0
    ar3, as3, *_ = run_deterministic_posfree_match3(X_neg, M3, run_decimal=True)
    assert ar3 == gt_r3 and as3 == gt_s3

    # Large-N=128, M=128^4 = 2^28 float64 precision check (unsplit (q-x)^2 fails here, radix-4 stays bit-exact!)
    M_big = 128 ** 4
    q_big = M_big - 1
    x_big = M_big - 2
    unsplit_f64 = float(q_big) ** 2 - 2.0 * float(q_big) * float(x_big) + float(x_big) ** 2
    base_big = 128  # exact base N for M = N^4
    qd = radix4_digits(q_big, base_big)
    xd = radix4_digits(x_big, base_big)
    r4_dist_f64 = sum(float(a) ** 2 - 2.0 * float(a) * float(b) + float(b) ** 2 for a, b in zip(qd, xd))
    assert unsplit_f64 == 0.0 and r4_dist_f64 == 1.0
    lines.append(
        f"[PASS 5C] Zero-triple Sidon control N={N3}, M={M3}: 14/14 all-0 exact; "
        f"M=128^4=2^28 float64 dot-product audit: unsplit={unsplit_f64} (FAIL) vs radix-4={r4_dist_f64} (EXACT)"
    )
    return "\n".join(lines)


def main():
    t0 = time.time()
    out_blocks = [
        "SPRINT AB/B3 — EXECUTABLE VERIFICATION TRANSCRIPT",
        f"Decimal precision: {getcontext().prec} digits",
    ]
    for fn in (suite_1, suite_2, suite_3, suite_4, suite_5):
        out_blocks.append(fn())
    dt = time.time() - t0
    out_blocks.append("=" * 78)
    out_blocks.append(f"ALL SPRINT AB/B3 VERIFICATION & ADVERSARIAL TESTS PASSED ({dt:.2f}s).")
    out_blocks.append("=" * 78)
    transcript = "\n".join(out_blocks) + "\n"
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tests.txt")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(transcript)
    print(transcript, end="")


if __name__ == "__main__":
    main()
