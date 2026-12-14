#!/usr/bin/env python3
"""Sprint AB/B8: referee checks for sprint/AB/B4/REPORT.md.

Standard library only.  Run:  python3 -B sprint/AB/B8/test_b8.py

T1  Position-free equivariance: rows with equal inputs stay identical forever
    (both PosFree primitives, random blocks, random act).  So index roots,
    index parity, designated anchor rows, partner heads i^2^s and
    "first physical representative" dedup are unavailable.
T2  Score rank: -L^2 for a rank-r_W filter costs C(r_W+1,2) score dimensions,
    not r_W (Thm 1A's width formula).
T3  Thm 1B in FullHead: with B4's grid S = 2^ceil(log2(512 N^2 D)) the
    two-head differential test gives false negatives for large N; a grid
    S = Theta(N^3 D) (and a matching beta) repairs it.  RealHead is fine.
T4  Position-free, anchor-free FullHead Prony extraction (repair of Thm 1A for
    exact-max factors): value roots in F_Q (Q > max(M, S N)), weights
    floor(S/k)*multiplicity, exact on duplicate-heavy rows; the empty row
    gives Z = 0 and output 0.  B4's count channel s_0 counts physical copies.
T5  Deterministic counterexample to Thm 2B: for a FIXED choice of
    t = 2 log2 N primes and O(log N) value masks per dyadic rate (B4's
    design), an input with t(K+1)+2 distinct values makes a YES row that no
    channel can resolve, even with an ideal zero-false-positive oracle.
    Control: redrawing primes/masks after the input resolves it (the B4
    probability statement is per input, not for one network).
T6  Proposition 3 instance family: for a Sidon set B in a shifted window and
    every perfect matching pi of B, each B-row has exactly two partners
    (b_pi(i) and M - b_i - b_pi(i)), mod P (B4's oracle, wrap 1) and exactly
    mod M.  This is the fact the counting bound s >= (n/2) log2(n/(eK)) uses.
"""

import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80

PASS = []


def report(tag, ok, msg):
    PASS.append((tag, ok))
    print(f"  [{tag}] {'PASS' if ok else 'FAIL'}: {msg}")


# ---------------------------------------------------------------------------
# Shared helpers
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:  # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    while not is_prime(n):
        n += 1
    return n


# ---------------------------------------------------------------------------
# T1: equivariance of PosFree (work/PosFree.lean: step = act (raw ...))
# ---------------------------------------------------------------------------

def t1_equivariance():
    print("T1  Position-free equivariance (work/PosFree.lean, both primitives)")
    rng = random.Random(81)
    m, H, layers = 5, 2, 3
    S = 2 ** 20  # grid R^192 = S

    def q(x):
        return math.floor(x * S) / S

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def full_head(t, v):  # FullHead.head
        e = [q(math.exp(tj)) for tj in t]
        Z = sum(e)
        return sum(q(q(ej / Z if Z != 0 else 0.0) * vj) for ej, vj in zip(e, v))

    def real_head(t, v):  # RealHead.head = outputGrid
        mx = max(t)
        e = [math.exp(tj - mx) for tj in t]
        return q(sum(a * b for a, b in zip(e, v)) / sum(e))

    def rand_block():
        Qm = [[[rng.uniform(-1, 1) for _ in range(m)] for _ in range(m)] for _ in range(H)]
        Km = [[[rng.uniform(-1, 1) for _ in range(m)] for _ in range(m)] for _ in range(H)]
        Vm = [[[rng.uniform(-1, 1) for _ in range(m)] for _ in range(m)] for _ in range(H)]
        W = [[rng.uniform(-2, 2) for _ in range(m)] for _ in range(m)]
        act = lambda y: [math.tanh(dot(W[o], y)) + 0.1 * y[o] ** 2 for o in range(m)]
        return Qm, Km, Vm, act

    def step(prim, blk, X):
        Qm, Km, Vm, act = blk
        n = len(X)
        out = []
        for i in range(n):
            raw = [0.0] * m
            for h in range(H):
                t = [sum(dot(X[i], Qm[h][a]) * dot(X[j], Km[h][a]) for a in range(m)) for j in range(n)]
                for o in range(m):
                    v = [dot(X[j], Vm[h][o]) for j in range(n)]
                    raw[o] += prim(t, v)
            out.append(act(raw))
        return out

    embed = lambda x: [math.sin(x + k) for k in range(m)]
    xs = [3, 7, 3, 3, 11, 7, 2, 3, 11, 5]  # heavy duplicates, N = 10
    ok_all = True
    for name, prim in (("FullHead", full_head), ("RealHead", real_head)):
        blocks = [rand_block() for _ in range(layers)]
        X = [embed(x) for x in xs]
        for blk in blocks:
            X = step(prim, blk, X)
            for i in range(len(xs)):
                for j in range(len(xs)):
                    if xs[i] == xs[j] and X[i] != X[j]:
                        ok_all = False
        distinct_states = len({tuple(r) for r in X})
        report("T1", ok_all and distinct_states == len(set(xs)),
               f"{name}: after {layers} random layers, rows with equal inputs are bit-identical; "
               f"#distinct row states = #distinct inputs = {distinct_states}")
    print("       => any construction that gives equal-valued rows different keys/values (B4: roots (j+1),\n"
          "          parity j%2, anchor rows j=0/1, partners i^2^s, round-robin rows, first-copy dedup)\n"
          "          is not a PosFree network.")


# ---------------------------------------------------------------------------
# T2: rank of the squared filter
# ---------------------------------------------------------------------------

def frac_rank(rows):
    A = [[Fraction(x) for x in r] for r in rows]
    nr, nc = len(A), len(A[0])
    rank, col = 0, 0
    for col in range(nc):
        piv = next((r for r in range(rank, nr) if A[r][col] != 0), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        for r in range(nr):
            if r != rank and A[r][col] != 0:
                f = A[r][col] / A[rank][col]
                A[r] = [a - f * b for a, b in zip(A[r], A[rank])]
        rank += 1
        if rank == nr:
            break
    return rank


def t2_square_rank():
    print("T2  Rank of -L^2 (Thm 1A score) for a rank-r_W exact filter")
    rng = random.Random(82)
    N, D = 48, 3
    ok = True
    for rW in range(1, 7):
        Pm = [[rng.randint(-6, 6) for _ in range(rW)] for _ in range(N)]
        Qm = [[rng.randint(-6, 6) for _ in range(rW)] for _ in range(N)]
        L = [[sum(a * b for a, b in zip(Pm[i], Qm[j])) for j in range(N)] for i in range(N)]
        Xb = [[rng.randint(0, 1) for _ in range(D)] for _ in range(N)]
        Yb = [[rng.randint(0, 1) for _ in range(D)] for _ in range(N)]
        eps0 = Fraction(1, 16)
        Sc = [[-L[i][j] ** 2 + eps0 * sum(a * b for a, b in zip(Xb[i], Yb[j])) for j in range(N)]
              for i in range(N)]
        r_sq = frac_rank([[-x ** 2 for x in row] for row in L])
        r_sc = frac_rank(Sc)
        want = rW * (rW + 1) // 2
        ok &= (r_sq == want and r_sc == want + D)
        print(f"       r_W={rW}: rank(-L^2)={r_sq} (C(r_W+1,2)={want}); rank(score)={r_sc} "
              f"vs B4 claim D+r_W+1={D + rW + 1}")
    report("T2", ok, "squared filter costs C(r_W+1,2) score dims; B4's 'rank D+r_W+1' is wrong for r_W>=3 "
                     "(Thm 2B must use the linear exact-max score, never -L^2 of a rank-r factor)")


# ---------------------------------------------------------------------------
# T3: Thm 1B differential test in FullHead vs RealHead
# ---------------------------------------------------------------------------

def qd(S, x):
    return Decimal(math.floor(x * S)) / Decimal(S)


def t3_fullhead_precision():
    print("T3  Thm 1B two-head differential test: FullHead grid S=O(N^2 D) is too coarse")
    D = 8
    gamma = Decimal(1) / Decimal(4 * D)
    e_m = (Decimal(-1) / 4).exp()
    e_h = (Decimal(-1) / 4 + gamma).exp()

    def fullhead_diff(S, n, h):
        # n active members of the tested prefix (h of them with (XY)=1, rest 0) plus the
        # anchor; non-members have quantized exp = 0 (checked by caller).
        Z0 = 1 + n  # head 0: anchor and members have score 0 -> q(exp 0) = 1
        y0 = n * qd(S, Decimal(1) / Z0)
        a, b = qd(S, e_m), qd(S, e_h)
        Z1 = a * (1 + n - h) + b * h
        y1 = (n - h) * qd(S, a / Z1) + h * qd(S, b / Z1)
        return y1 - y0

    def realhead_diff(S, n, h, N, beta):
        # exact exp, single output quantization; include all non-members explicitly
        nm_same = N // 2 - 1 - n      # same parity, value 1, score -beta
        nm_other = N // 2 - 1         # opposite parity, value 0, score -beta
        eb = (-beta).exp()
        num0 = n + nm_same * eb
        den0 = 1 + n + (nm_same + nm_other) * eb
        y0 = qd(S, num0 / den0)
        eb1 = (Decimal(-1) / 4 - beta).exp()
        num1 = (n - h) * e_m + h * e_h + nm_same * eb1
        den1 = e_m + (n - h) * e_m + h * e_h + (nm_same + nm_other) * eb1
        y1 = qd(S, num1 / den1)
        return y1 - y0

    all_ok = True
    for lg in range(9, 15):
        N = 2 ** lg
        thr = Decimal(1) / Decimal(128 * N * N * D)
        S_b4 = 2 ** math.ceil(math.log2(512 * N * N * D))
        beta_b4 = Decimal(math.ceil(math.log(256 * N ** 3 * D)))
        assert S_b4 * (-beta_b4).exp() < 1  # non-members vanish in FullHead
        S_fix = 2 ** math.ceil(math.log2(1024 * N ** 3 * D))
        beta_fix = Decimal(math.ceil(math.log(4 * S_fix)))
        assert S_fix * (-beta_fix).exp() < 1
        fn_b4, fn_fix, fn_rh = [], 0, 0
        for n in range(1, N // 2):
            if fullhead_diff(S_b4, n, 1) <= thr:
                fn_b4.append(n)
            if fullhead_diff(S_fix, n, 1) <= thr:
                fn_fix += 1
            if n % 97 == 1 or n == N // 2 - 1:
                if realhead_diff(Decimal(S_b4), n, 1, N, beta_b4) <= thr:
                    fn_rh += 1
            # no-hit rows stay exactly at 0 difference
            if n % 251 == 1:
                assert fullhead_diff(S_b4, n, 0) == 0
        ok_fix = (fn_fix == 0 and fn_rh == 0)
        all_ok &= ok_fix
        ex = f" e.g. n={fn_b4[-1]}" if fn_b4 else ""
        print(f"       N=2^{lg}: FullHead (B4 S=2^{int(math.log2(S_b4))}) false negatives "
              f"{len(fn_b4)}/{N // 2 - 1}{ex}; fixed S=2^{int(math.log2(S_fix))}: {fn_fix}; "
              f"RealHead (B4 S): {fn_rh}")
        if lg >= 12:
            all_ok &= len(fn_b4) > 0
    report("T3", all_ok, "Thm 1B FullHead variant needs S=Theta(N^3 D) (still p=O(log N)); "
                         "B4's S=O(N^2 D) misses single hits from N=2^11 on")


# ---------------------------------------------------------------------------
# T4: position-free anchor-free FullHead Prony extraction (exact-max factors)
# ---------------------------------------------------------------------------

def berlekamp_massey(s, p):
    C, B = [1], [1]
    L, m, b = 0, 1, 1
    for n in range(len(s)):
        d = s[n]
        for i in range(1, L + 1):
            d = (d + C[i] * s[n - i]) % p
        if d == 0:
            m += 1
            continue
        coef = d * pow(b, p - 2, p) % p
        T = C[:]
        if len(C) < len(B) + m:
            C += [0] * (len(B) + m - len(C))
        for i in range(len(B)):
            C[i + m] = (C[i + m] - coef * B[i]) % p
        if 2 * L <= n:
            L, B, b, m = n + 1 - L, T, d, 1
        else:
            m += 1
    return C[:L + 1], L  # connection polynomial C(z) = 1 + c1 z + ... + cL z^L


def rank_mod(rows, p):
    A = [[x % p for x in r] for r in rows]
    nr, nc = len(A), len(A[0])
    rank = 0
    for col in range(nc):
        piv = next((r for r in range(rank, nr) if A[r][col]), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col], p - 2, p)
        A[rank] = [x * inv % p for x in A[rank]]
        for r in range(nr):
            if r != rank and A[r][col]:
                f = A[r][col]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[rank])]
        rank += 1
    return rank


def t4_prony_position_free():
    print("T4  Position-free, anchor-free FullHead Prony extraction (exact-max hit scores)")
    rng = random.Random(84)
    N = 64
    M = N ** 4
    K = 6
    k_hash, r_bits = 4, 40
    S = 2 ** 14                      # grid R^192 = S >= N
    beta = Decimal(math.ceil(math.log(S))) + 2
    assert Decimal(S) * (-beta).exp() < 1
    Q = next_prime(max(M, S * N) + 1)  # injective on values, weights invertible

    def h(y):  # fixed k-sparse hash of a value (no index used)
        rr = random.Random(y * 2654435761 % (2 ** 61))
        return set(rr.sample(range(r_bits), k_hash))

    def extract(xs, u):
        # FullHead, scores beta*(<u, v_j> - k) in {0} U (-inf, -beta]
        scores = [beta * (len(u & h(x)) - k_hash) for x in xs]
        e = [Decimal(math.floor(sc.exp() * S)) / S for sc in scores]  # q(exp t)
        Z = sum(e)
        outs = []
        for r in range(2 * K + 2):
            v = [pow(x, r, Q) for x in xs]
            acc = Decimal(0)
            for ej, vj in zip(e, v):
                wj = Decimal(math.floor((ej / Z) * S)) / S if Z != 0 else Decimal(0)
                acc += Decimal(math.floor(wj * vj * S)) / S
            outs.append(acc)
        t = [int(o * S) % Q for o in outs]   # act: exact integers F*sum(mult*z^r)
        hank = [[t[i + j] for j in range(K + 1)] for i in range(K + 1)]
        if rank_mod(hank, Q) == K + 1:
            return "overflow", t
        C, Lc = berlekamp_massey(t[:2 * K], Q)
        # roots: locator Lambda(z) = z^L C(1/z); act may search all of [0, M);
        # here we test the input values and check that deg(Lambda) roots were found.
        lam = list(reversed(C))
        roots = sorted({x for x in xs if sum(c * pow(x, i, Q) for i, c in enumerate(lam)) % Q == 0})
        assert len(roots) == Lc, "locator roots must all be input values"
        return roots, t

    ok = True
    # case 1: duplicate-heavy, 3 distinct hits with multiplicities 1, 9, 23, padded with duplicate non-hits
    vals = rng.sample(range(M), 12)
    hits = vals[:3]
    xs = [hits[0]] + [hits[1]] * 9 + [hits[2]] * 23 + [vals[3 + (i % 9)] for i in range(N - 33)]
    rng.shuffle(xs)
    u = set().union(*(h(y) for y in hits))
    exp_hits = sorted({x for x in xs if h(x) <= u})  # exact-max hits incl. any Bloom FPs
    got, t = extract(xs, u)
    k_phys = sum(1 for x in xs if h(x) <= u)
    F = S // k_phys
    ok &= (got == exp_hits) and t[0] == (F * k_phys) % Q
    print(f"       duplicate-heavy row: distinct hits {len(exp_hits)}, physical hits {k_phys}; "
          f"recovered {got == exp_hits}; s_0*S = F*k_phys with unknown F=floor(S/k)={F}")
    print(f"         (B4's count channel s_0=k_i would read {k_phys} > K={K} and discard the row)")
    # case 2: empty row: Z = 0 in FullHead (Lean x/0 = 0) -> all outputs 0 -> no candidates
    u_empty = set(range(0, 3))  # covers no k_hash-subset
    got2, t2 = extract(xs, u_empty)
    ok &= (got2 == [] and all(x == 0 for x in t2))
    print(f"       empty row: Z=0, outputs all zero, candidates {got2}")
    # case 3: many-matching row: K+3 distinct hits -> Hankel(K+1) full rank -> overflow flag
    many = vals[:K + 3]
    xs3 = many + [vals[K + 3 + (i % 2)] for i in range(N - len(many))]
    u3 = set().union(*(h(y) for y in many))
    got3, _ = extract(xs3, u3)
    ok &= (got3 == "overflow")
    print(f"       many-matching row ({len(many)} > K distinct hits): {got3} "
          f"(flag is generic, not certain over F_Q; candidates are always verified anyway)")
    report("T4", ok, "exact-max factors -> exact candidate lists in 1 FullHead layer with no anchor, "
                     "no indices, any multiplicities (needs Q > max(M, S*N), width 2K+2)")

    # T4b: the same extraction in RealHead (outputGrid): the head returns the exact average
    # sum_hits v / k_phys up to 1/S; rational reconstruction with denominator <= N gives
    # k^{-1} * sum mult*z^r mod Q, and Prony is scale invariant.
    S_rh = 2 ** math.ceil(math.log2(8 * N * N))
    beta_rh = Decimal(math.ceil(math.log(8 * N ** 3 * Q))) + 1

    def extract_rh(xs, u):
        scores = [beta_rh * (len(u & h(x)) - k_hash) for x in xs]
        e = [sc.exp() for sc in scores]
        Z = sum(e)
        t = []
        for r in range(2 * K):
            v = [pow(x, r, Q) for x in xs]
            avg = sum(ej * vj for ej, vj in zip(e, v)) / Z
            out = Decimal(math.floor(avg * S_rh)) / S_rh          # RealHead output grid
            fr = Fraction(out + Decimal(1) / (2 * S_rh)).limit_denominator(N)
            t.append(fr.numerator * pow(fr.denominator, Q - 2, Q) % Q)
        C, Lc = berlekamp_massey(t, Q)
        lam = list(reversed(C))
        roots = sorted({x for x in xs if sum(c * pow(x, i, Q) for i, c in enumerate(lam)) % Q == 0})
        assert len(roots) == Lc
        return roots

    got_rh = extract_rh(xs, u)
    report("T4b", got_rh == exp_hits,
           f"RealHead variant (S=2^{int(math.log2(S_rh))}, rational reconstruction, no anchor): "
           f"duplicate-heavy row recovered {got_rh == exp_hits}; B4's 'RealHead open for extraction' is not an obstacle")


# ---------------------------------------------------------------------------
# T5: deterministic counterexample to Thm 2B (fixed primes + fixed masks)
# ---------------------------------------------------------------------------

MASK64 = (1 << 64) - 1


def splitmix64(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return z ^ (z >> 31)


class Network:
    """B4 Thm 2B channel structure, fixed once: t primes in [P0, 2P0], wraps {0,1,2},
    dyadic rates 2^-s (s = 0..log2 N) with c_s value masks per rate (c_0 = 1)."""

    def __init__(self, N, delta, seed):
        rng = random.Random(seed)
        lg = int(math.log2(N))
        self.N, self.M = N, N ** 4
        self.K = math.ceil(N ** (0.5 - delta) * lg)
        P0 = math.ceil(N ** (1.5 + delta))
        self.t = 2 * lg
        primes = set()
        while len(primes) < self.t:
            c = rng.randrange(P0, 2 * P0) | 1
            if is_prime(c):
                primes.add(c)
        self.primes = sorted(primes)
        self.masks = [(0, 0)] + [(s, rng.getrandbits(64)) for s in range(1, lg + 1) for _ in range(lg)]
        self._cache = {}

    def has(self, idx, y):
        s, seed = self.masks[idx]
        return s == 0 or (splitmix64(y ^ seed) >> (64 - s)) == 0

    def member(self, y):
        """bitset of masks containing value y"""
        r = self._cache.get(y)
        if r is None:
            r = 1
            for idx in range(1, len(self.masks)):
                s, seed = self.masks[idx]
                if (splitmix64(y ^ seed) >> (64 - s)) == 0:
                    r |= 1 << idx
            self._cache[y] = r
        return r

    def answer_row(self, a, Xd):
        """Ideal zero-false-positive oracle: each channel reports its exact candidate set
        if it has <= K values, and the row verifies candidates exactly."""
        M, K = self.M, self.K
        info = {"channels_with_b": 0, "min_load_with_b": None}
        for P in self.primes:
            for w in (0, 1, 2):
                T = {(w * M - z) % P for z in Xd}
                base = [y for y in Xd if (a + y) % P in T]
                bits = [self.member(y) for y in base]
                for idx in range(len(self.masks)):
                    cand = [y for y, bt in zip(base, bits) if (bt >> idx) & 1]
                    if len(cand) <= K:
                        for y in cand:
                            z = w * M - a - y
                            if 0 <= z < M and z in Xd:
                                return True, info
        return False, info


def t5_deterministic_attack():
    print("T5  Deterministic counterexample to Thm 2B (fixed primes and masks, ideal oracle)")
    N, delta = 2 ** 14, 0.15
    net = Network(N, delta, seed=2024)
    M, K, t = net.M, net.K, net.t
    lg = int(math.log2(N))
    print(f"       network: N={N}, M=2^{int(math.log2(M))}, t={t} primes in [{net.primes[0]}, {net.primes[-1]}], "
          f"K={K}, {len(net.masks)} masks (rates 2^-s, {lg} per rate)")
    adv = random.Random(7)

    # 1. witness b contained in few masks (cost of planting grows like 2^(sum of rates))
    best = None
    for _ in range(300000):
        b = adv.randrange(1, M // 4)
        if any(b % P == 0 or (3 * b) % P == 0 for P in net.primes):
            continue
        sb, bad = 0, False
        for idx in range(1, len(net.masks)):
            s, seed = net.masks[idx]
            if (splitmix64(b ^ seed) >> (64 - s)) == 0:
                sb += s
                if sb > 7:
                    bad = True
                    break
        if not bad and (best is None or sb < best[1]):
            best = (b, sb)
            if sb <= 5:
                break
    b, sb = best
    a = M - 2 * b                      # row value a; a + b + b = M  (reuse witness)
    in_b = [idx for idx in range(len(net.masks)) if (net.member(b) >> idx) & 1]
    print(f"       witness b lies in {len(in_b)} masks (sum of -log2 rates = {sb}); row value a = M - 2b")

    # 2. for every prime, plant K+1 values y = b (mod P), y > b, lying in every mask that contains b
    planted = set()
    for P in net.primes:
        got = 0
        while got < K + 1:
            y = b + P * adv.randrange(1, (M - b) // P)
            if y in planted or y >= M:
                continue
            if all(net.has(idx, y) for idx in in_b):
                planted.add(y)
                got += 1
    Xd = {a, b} | planted

    # 3. make b the only genuine witness value of row a (drop accidental exact solutions)
    def witnesses(a, Xd):
        return {y for y in Xd for w in (0, 1, 2) if 0 <= w * M - a - y < M and (w * M - a - y) in Xd}
    extra = witnesses(a, Xd) - {b}
    while extra:
        Xd -= extra
        extra = witnesses(a, Xd) - {b}
    X_rows = sorted(Xd) + [a] * (N - len(Xd))      # duplicates fill the N physical rows
    assert len(X_rows) == N and witnesses(a, Xd) == {b}
    truth = any((a + y + z) % M == 0 for y in (b,) for z in (b,))
    print(f"       input: {len(Xd)} distinct values (t(K+1)+2 = {t * (K + 1) + 2} <= N = {N}), "
          f"{N - len(Xd)} duplicate rows; row a is YES (a+b+b = M): {truth}")

    # 4. B4 pipeline on row a with the fixed network
    found, _ = net.answer_row(a, Xd)
    # load of every channel that contains b at wrap 1
    loads = []
    for P in net.primes:
        T = {(M - z) % P for z in Xd}
        base = [y for y in Xd if (a + y) % P in T]
        for idx in in_b:
            loads.append(sum(1 for y in base if (net.member(y) >> idx) & 1))
    print(f"       fixed network: channels containing b = {len(loads)}, min load = {min(loads)} > K = {K}; "
          f"row a answered {'YES' if found else 'NO'}")
    ok_attack = truth and not found and min(loads) > K

    # 5. control: same input, primes and masks redrawn after the input is fixed
    ctrl = Network(N, delta, seed=99)
    found_ctrl, _ = ctrl.answer_row(a, Xd)
    print(f"       control (network drawn after the input): row a answered {'YES' if found_ctrl else 'NO'}")
    report("T5", ok_attack and found_ctrl,
           "Thm 2B is a per-input probability statement; no fixed network of B4's form is correct on all "
           "inputs once t(K+1)+2 <= N, i.e. for all large N")

    # 6. asymptotics of the attack size
    print("       attack size t(K+1)+2 versus N (delta = 0.15, K = N^0.35 log2 N, t = 2 log2 N):")
    for e in (14, 16, 20, 24, 30):
        Nn = 2 ** e
        Kn = math.ceil(Nn ** 0.35 * e)
        print(f"         N=2^{e}: {2 * e * (Kn + 1) + 2} = N^{math.log(2 * e * (Kn + 1) + 2, Nn):.3f}")


# ---------------------------------------------------------------------------
# T6: Proposition 3 instance family (global-summary lower bound)
# ---------------------------------------------------------------------------

def greedy_sidon(lo, hi, n, rng):
    """Random greedy Sidon set of n values in [lo, hi): all sums b+b' (b<=b') distinct."""
    B, sums = [], set()
    for _ in range(200000):
        if len(B) == n:
            return B
        c = rng.randrange(lo, hi)
        if c in B:
            continue
        new = [c + b for b in B] + [2 * c]
        if len(set(new)) < len(new) or any(s in sums for s in new):
            continue
        B.append(c)
        sums.update(new)
    raise RuntimeError("Sidon construction failed")


def random_matching(n, rng):
    idx = list(range(n))
    rng.shuffle(idx)
    pi = [0] * n
    for a, b in zip(idx[0::2], idx[1::2]):
        pi[a], pi[b] = b, a
    return pi


def t6_global_summary_instances():
    print("T6  Proposition 3 instances: each B-row has exactly two partners, for every matching")
    rng = random.Random(6)
    M = 2 ** 40
    n, trials = 24, 30

    # mod-P version, wrap 1 (B4's oracle): windows as in the proof.
    P = next_prime(10 ** 6)
    L = P // 16
    m1 = M % P

    def s0_bad(s0):
        d = (m1 - 3 * s0) % P          # 3-sums of B, and 4-sums minus one
        return d <= 3 * L or (d + L) % P <= 5 * L

    s0 = next(s for s in range(P) if not s0_bad(s))

    def z0_bad(z):                     # (B,pad), (C,pad), (pad,pad)
        return ((m1 - z - 2 * s0) % P <= 2 * L or (z - s0 + L) % P <= 3 * L
                or (m1 - 2 * z - s0) % P <= L)

    z0 = next(z for z in range(P) if not z0_bad(z))
    B = greedy_sidon(s0, s0 + L, n, rng)
    ok_p = True
    for _ in range(trials):
        pi = random_matching(n, rng)
        X = set(B) | {M - B[i] - B[pi[i]] for i in range(n) if i < pi[i]} | {z0}
        Xres = {x % P for x in X}
        for i in range(n):
            partners = {y for y in X if (m1 - B[i] - y) % P in Xres}
            ok_p &= partners == {B[pi[i]], M - B[i] - B[pi[i]]}
    print(f"       mod P: P={P}, window L={L}, shift s0={s0}, pad z0={z0}, n={n}, {trials} matchings")

    # exact mod-M version: B in [M/16, M/8), pad M/4, true sums in {M, 2M}.
    Bm = greedy_sidon(M // 16, M // 8, n, rng)
    ok_m = True
    for _ in range(trials):
        pi = random_matching(n, rng)
        X = set(Bm) | {M - Bm[i] - Bm[pi[i]] for i in range(n) if i < pi[i]} | {M // 4}
        for i in range(n):
            partners = {y for y in X if (M - Bm[i] - y) in X or (2 * M - Bm[i] - y) in X}
            ok_m &= partners == {Bm[pi[i]], M - Bm[i] - Bm[pi[i]]}
    print(f"       mod M: M=2^40, B in [M/16, M/8), pad M/4, n={n}, {trials} matchings")
    report("T6", ok_p and ok_m,
           "partner sets are exactly {b_pi(i), M - b_i - b_pi(i)}; so a factor computed from a "
           "global summary sigma separates all (n-1)!! matchings, giving 2^s >= (n/(eK))^(n/2)")


def main():
    print("=" * 78)
    print("Sprint AB/B8 referee checks for sprint/AB/B4/REPORT.md")
    print("=" * 78)
    t1_equivariance()
    t2_square_rank()
    t3_fullhead_precision()
    t4_prony_position_free()
    t5_deterministic_attack()
    t6_global_summary_instances()
    print("-" * 78)
    bad = [t for t, ok in PASS if not ok]
    print("ALL CHECKS PASSED" if not bad else f"FAILED: {bad}")


if __name__ == "__main__":
    main()
