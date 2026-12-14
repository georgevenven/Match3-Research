#!/usr/bin/env python3
"""verify_b6.py -- self-contained checks for sprint/AB/B6/REPORT.md.

Pure Python 3 standard library only.  Run from the workspace root:

    python3 -B sprint/AB/B6/verify_b6.py

Suites
  A  Audit of the B3 CRT-BBR trilinear detector (exact polynomial, sum-coupling,
     exact sizes and the N where they drop below sqrt(N)).
  B  Parity-cube fooling pairs: every statistic modulo a block-missing modulus
     (in particular every order-<=D BBR count) is identical on a YES/NO pair.
  C  3SUM -> all-target Match3 reduction, and the keyed-head RAM simulation lemma
     (literal FullHead / RealHead evaluation vs class tables).
  D  Automaton (OBDD-width) contraction solver: minimal-DFA naming, product DP,
     an exact head-level simulation of the deterministic protocol (FullHead
     semantics, Prony broadcast), instance families, and the Sidon width barrier.
"""
import cmath
import itertools
import math
import random
import sys
import time
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction

T_START = time.time()
RESULTS = []


def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond)))
    tag = "PASS" if cond else "FAIL"
    print(f"  [{tag}] {name}" + (f" -- {detail}" if detail else ""))
    sys.stdout.flush()
    return bool(cond)


def header(title):
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)
    sys.stdout.flush()


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


PRIMES = primes_upto(60000)


def is_prime(n):
    if n < 2:
        return False
    for p in PRIMES[:60]:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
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


def prod(xs):
    r = 1
    for x in xs:
        r *= x
    return r


def match3_bruteforce(X, M):
    """All-target reuse Match3: out[i] = 1 iff exist j,k (reuse allowed) with X[i]+X[j]+X[k] = 0 mod M."""
    vals = sorted(set(X))
    ps = set()
    for ia, a in enumerate(vals):
        for b in vals[ia:]:
            ps.add(a + b)
    out = []
    for x in X:
        ans = 0
        for w in (0, 1, 2):
            if (w * M - x) in ps:
                ans = 1
                break
        out.append(ans)
    return out


# =============================================================================
# SUITE A -- audit of the B3 CRT-BBR trilinear detector
# =============================================================================

def crt_idempotents(outer):
    m = prod(outer)
    es = []
    for q in outer:
        mq = m // q
        es.append(mq * pow(mq, -1, q) % m)
    return m, es


def bbr_choice(k, outer):
    """Exponents a_q minimising D = max_q (q^{a_q} - 1) subject to prod_q q^{a_q} > k."""
    best = None

    def rec(idx, pr, exps):
        nonlocal best
        if idx == len(outer):
            if pr > k:
                D = max(q ** e - 1 for q, e in zip(outer, exps))
                if best is None or D < best[0]:
                    best = (D, tuple(exps))
            return
        q, e, pq = outer[idx], 0, 1
        while True:
            rec(idx + 1, pr * pq, exps + [e])
            if pr * pq > k:
                break
            e += 1
            pq *= q

    rec(0, 1, [])
    return best


def bbr_int(W, outer, exps):
    """Integer-valued polynomial P(W) = sum_q e_q (1 - C(W + q^a - 1, q^a - 1)) of degree D in W."""
    m, es = crt_idempotents(outer)
    tot = 0
    for q, a, e in zip(outer, exps, es):
        L = q ** a - 1
        tot += e * (1 - math.comb(W + L, L))
    return tot


def newton_coeffs(k, outer, exps):
    """c_j with P(k - Z) = sum_j c_j C(Z, j)  (Z = number of primes where a+b == s); exact integers."""
    g = [bbr_int(k - Z, outer, exps) for Z in range(k + 1)]
    cs = []
    for j in range(k + 1):
        cs.append(sum((-1) ** (j - i) * math.comb(j, i) * g[i] for i in range(j + 1)))
    return cs


def esym_upto(vals, D):
    E = [1] + [0] * D
    for v in vals:
        for j in range(D, 0, -1):
            E[j] += E[j - 1] * v
    return E


def detector_sizes(log2N, outer):
    """Exact k, D, T_2way = sum_{|S|<=D} m_S and T_3way = sum m_S^2 for the first-k-primes basis, Q > 2M, M = N^4."""
    M2 = 1 << (4 * log2N + 1)
    ps, Q = [], 1
    for p in PRIMES:
        ps.append(p)
        Q *= p
        if Q > M2:
            break
    k = len(ps)
    D, exps = bbr_choice(k, outer)
    T2 = sum(esym_upto(ps, D))
    T3 = sum(esym_upto([p * p for p in ps], D))
    lnN = log2N * math.log(2)
    return dict(k=k, pk=ps[-1], D=D, exps=exps, e2=math.log(T2) / lnN, e3=math.log(T3) / lnN)


def suite_A():
    header("SUITE A: audit of the B3 CRT-BBR trilinear detector (Theorem A)")
    # A1 exact BBR polynomial and its order-D multilinear expansion
    ok_all = True
    rows = []
    for outer in ((2, 3), (2, 3, 5)):
        m = prod(outer)
        for k in (5, 11, 17, 23, 35, 60):
            D, exps = bbr_choice(k, outer)
            vals = [bbr_int(W, outer, exps) % m for W in range(k + 1)]
            zero_ok = all((v == 0) == (W == 0) for W, v in enumerate(vals))
            # per-prime parts: P mod q == 1[q^a does not divide W]
            part_ok = True
            for q, a in zip(outer, exps):
                for W in range(k + 1):
                    if bbr_int(W, outer, exps) % q != (0 if W % (q ** a) == 0 else 1):
                        part_ok = False
            cs = newton_coeffs(k, outer, exps)
            trunc_ok = all(c == 0 for c in cs[D + 1:])
            ok_all &= zero_ok and part_ok and trunc_ok
            rows.append((m, k, exps, D, sorted(set(vals[1:]))))
    for m, k, exps, D, nz in rows:
        print(f"    m={m:2d} k={k:2d} exps={exps} D={D:2d} nonzero values on W in [1,k]: {nz}")
    check("A1 BBR: P(W)=0 mod m iff W=0; P mod q = 1[q^a !| W]; Newton coefficients vanish above D",
          ok_all, "m in {6,30}, k in {5,11,17,23,35,60}")

    # A2 sum-coupling on the explicit toy basis of B3 Suite 1 (primes 2..11, M = 625)
    basis = [2, 3, 5, 7, 11]
    Q = prod(basis)
    M = 625
    k = len(basis)
    D, exps = bbr_choice(k, (2, 3))
    cs = [c % 6 for c in newton_coeffs(k, (2, 3), exps)]
    subsets = [S for j in range(D + 1) for S in itertools.combinations(range(k), j)]
    mS = [prod(basis[r] for r in S) for S in subsets]
    cS = [cs[len(S)] for S in subsets]
    T2 = sum(mS)
    T3 = sum(m * m for m in mS)

    def Psi(d):
        return sum(c for c, m in zip(cS, mS) if d % m == 0) % 6

    det_ok = True
    for d in range(-(2 * M - 2), 2 * M - 1):
        v = Psi(d)
        W = sum(1 for p in basis if d % p != 0)
        if v != bbr_int(W, (2, 3), exps) % 6:
            det_ok = False
        if (v == 0) != (d == 0) or (d != 0 and v not in (1, 3, 4)):
            det_ok = False
    check("A2a toy detector: Psi(d)=sum_{|S|<=D} c_|S| 1[m_S | d] equals P(W(d)) and vanishes iff d=0",
          det_ok, f"basis {basis}, Q={Q}, M={M}, D={D}, |d|<=2M-2 exhaustive")
    check("A2b toy sizes match B3 Suite 1", T2 == 317, f"T_2way={T2} (B3: 317), T_3way={T3}")

    rng = random.Random(6)
    # explicit 3-way coordinates: alpha_{S,u}(a)=1[a=u], beta_{S,v}(b)=1[b=v], omega_{S,u,v}(s)=c_|S| 1[s=u+v] (mod m_S)
    tri_ok, char_ok, coupling_ok = True, True, True
    triples = []
    for _ in range(60):
        a, b = rng.randrange(M), rng.randrange(M)
        s = a + b if rng.random() < 0.3 else rng.randrange(2 * M - 1)
        triples.append((a, b, s))
    for a, b, s in triples:
        val3 = 0
        for c, m in zip(cS, mS):
            alpha = [1 if a % m == u else 0 for u in range(m)]
            beta = [1 if b % m == v else 0 for v in range(m)]
            for u in range(m):
                if alpha[u]:
                    for v in range(m):
                        if beta[v] and (s - u - v) % m == 0:
                            val3 += c
        if val3 % 6 != Psi(a + b - s):
            tri_ok = False
        # 2-way Hadamard/character form of dimension T_2way
        z = 0j
        for c, m in zip(cS, mS):
            om = cmath.exp(2j * math.pi / m)
            z += c * sum(om ** (j * a) * om ** (j * b) * om ** (-j * s) for j in range(m)) / m
        if abs(z - round(z.real)) > 1e-6 or round(z.real) % 6 != Psi(a + b - s):
            char_ok = False
        # sum coupling: any (a',b') with a'+b' = a+b gives the same value
        a2 = rng.randrange(max(0, a + b - (M - 1)), min(M - 1, a + b) + 1)
        b2 = a + b - a2
        if Psi(a2 + b2 - s) != Psi(a + b - s):
            coupling_ok = False
    check("A2c explicit T_3way coordinates <omega(s), alpha(a) x beta(b)> == Psi(a+b-s)", tri_ok,
          f"{len(triples)} random/planted triples, T_3way={T3}")
    check("A2d character (Hadamard) form of dimension T_2way == Psi(a+b-s)", char_ok)
    check("A2e sum-coupling: value depends on (a,b) only through a+b", coupling_ok)

    # A2f: B3 Thm 1A.2 task (row i holds q_i; decide wM - q_i in C) by one hard-keyed FullHead head per w
    N = 40
    M4 = N ** 4
    Cdb = [rng.randrange(M4) for _ in range(N)]
    qs = []
    for i in range(N):
        if rng.random() < 0.5:
            w = rng.choice((1, 2))
            qs.append(w * M4 - rng.choice(Cdb))
        else:
            qs.append(rng.randrange(2 * M4))
    S = 1 << 8
    member_ok = True
    for i in range(N):
        got = 0
        for w in (0, 1, 2):
            key = w * M4 - qs[i]
            cls = [j for j in range(N) if Cdb[j] == key]          # rows whose key matches (score 0)
            Z = len(cls) * S                                        # FullHead: e_j = q(exp(0)) = 1, mismatches 0
            out = 0 if Z == 0 else sum((S * S // Z) * S // S for _ in cls)  # sum_j q(q(e_j/Z) * 1)
            got |= 1 if out > 0 else 0
        truth = int(any((w * M4 - qs[i]) in set(Cdb) for w in (0, 1, 2)))
        member_ok &= (got == truth)
    check("A2f B3 Thm 1A.2 ('pair-held PIR') is plain membership: 3 hard-keyed FullHead heads decide it",
          member_ok, f"N={N}, M=N^4, W=O(log^2 N) with no CRT-BBR machinery")

    # A3 exact asymptotic sizes and crossovers
    print("    exact sizes, first-k-primes basis with Q > 2M, M = N^4 (B3 Suite 1 used estimates):")
    print("    log2N |   k |    p_k | D(m=6) e2(6)  e3(6)  | D(m=30) e2(30) e3(30)")
    table = {}
    for L in (16, 64, 256, 1024, 4096, 16384):
        r6, r30 = detector_sizes(L, (2, 3)), detector_sizes(L, (2, 3, 5))
        table[L] = (r6, r30)
        print(f"    {L:5d} | {r6['k']:4d} | {r6['pk']:6d} |  {r6['D']:3d}  {r6['e2']:.4f} {r6['e3']:.4f} |"
              f"  {r30['D']:3d}  {r30['e2']:.4f} {r30['e3']:.4f}")
    r6, r30 = table[16384]
    check("A3a exact exponents at log2N=16384 exceed B3's estimates (0.0939, 0.1574, 0.0419)",
          r6['e2'] > 0.0939 and r6['e3'] > 0.1574 and r30['e3'] > 0.0419,
          f"exact: log_N T2(m=6)={r6['e2']:.4f}, log_N T3(m=6)={r6['e3']:.4f}, log_N T3(m=30)={r30['e3']:.4f}")

    cache = {}

    def ev(L, outer, key):
        if (L, outer) not in cache:
            cache[(L, outer)] = detector_sizes(L, outer)
        return cache[(L, outer)][key]

    def crossover(outer, key):
        lo, hi = 16, 32
        while ev(hi, outer, key) >= 0.5:      # exponential search, then bisection
            lo, hi = hi, 2 * hi
            if hi > 16384:
                return None
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ev(mid, outer, key) < 0.5:
                hi = mid
            else:
                lo = mid
        return hi

    cx = {}
    for outer, name in (((2, 3), "m=6"), ((2, 3, 5), "m=30")):
        for key in ("e2", "e3"):
            cx[(name, key)] = crossover(outer, key)
    print("    smallest log2 N (bisection; exponent is not exactly monotone) with T < N^{1/2}:")
    for (name, key), v in cx.items():
        print(f"      {name:5s} {'T_2way' if key == 'e2' else 'T_3way'}: log2 N ~ {v}")
    scan_ok = True
    for L in range(16, 171):
        for outer in ((2, 3), (2, 3, 5)):
            for key in ("e2", "e3"):
                if ev(L, outer, key) < 0.5:
                    scan_ok = False
    check("A3b no variant (m=6, m=30; T_2way, T_3way) is below sqrt(N) for any integer log2 N in [16,170]",
          scan_ok and all(v is None or v > 170 for v in cx.values()),
          "the N^{o(1)} size only beats sqrt(N) beyond N ~ 2^178 (T_2way, m=30) .. 2^1770 (T_3way, m=6)")
    return cx


# =============================================================================
# SUITE B -- parity-cube fooling pairs (Theorem B)
# =============================================================================

def cube_instance(basis, blocks, N, rng, pad="random"):
    Q = prod(basis)
    M = N ** 4
    assert Q > 2 * M
    deltas = [Q // prod(basis[r] for r in J) for J in blocks]
    Delta = sum(deltas)
    assert 2 * Delta < M
    L = len(blocks)
    c0 = rng.randrange(M // 4 + 1, (M - 1) // 3 + 1)
    t = M - 2 * c0
    even, odd = [], []
    for eps in itertools.product((0, 1), repeat=L):
        c = c0 + sum(e * d for e, d in zip(eps, deltas))
        (even if sum(eps) % 2 == 0 else odd).append(c)
    npad = N - 1 - len(even)
    if pad == "random":
        forbidden = {4 * c0 - M, t}
        padv = []
        while len(padv) < npad:
            u = rng.randrange(0, c0 - Delta)
            if u not in forbidden:
                padv.append(u)
    else:
        padv = [t] * npad
    Xp = [t] + even + padv
    Xm = [t] + odd + padv
    return dict(Q=Q, M=M, t=t, c0=c0, deltas=deltas, Delta=Delta, Xp=Xp, Xm=Xm)


def greedy_blocks(primes, T):
    blocks, cur, pr = [], [], 1
    for p in sorted(primes, reverse=True):
        cur.append(p)
        pr *= p
        if pr >= T:
            blocks.append(cur)
            cur, pr = [], 1
    return blocks


def max_L(primes, Q, M):
    best = (0, [])
    for L in range(1, len(primes) + 1):
        T = (2 * L * Q) // M + 1
        bl = greedy_blocks(primes, T)
        if len(bl) >= L:
            chosen = bl[:L]
            if 2 * sum(Q // prod(b) for b in chosen) < M:
                best = (L, chosen)
    return best


def suite_B():
    header("SUITE B: parity-cube fooling pairs (Theorem B)")
    rng = random.Random(2026)
    basis = [41, 43, 47, 53, 59]
    N = 106
    inst = cube_instance(basis, [[i] for i in range(5)], N, rng, pad="random")
    Q, M, t = inst["Q"], inst["M"], inst["t"]
    Xp, Xm = inst["Xp"], inst["Xm"]
    print(f"    basis {basis}, Q={Q}, N={N}, M=N^4={M}, Q/2M={Q / (2 * M):.4f}, L=5 singleton blocks")
    print(f"    deltas={inst['deltas']}, Delta={inst['Delta']} < M/2={M // 2}; c0={inst['c0']}, t=M-2c0={t}")
    check("B1a sizes: |X+| = |X-| = N, all values in [0,M)",
          len(Xp) == N == len(Xm) and all(0 <= x < M for x in Xp + Xm))
    divs = [prod(basis[r] for r in S) for j in range(6) for S in itertools.combinations(range(5), j)]
    eq = {m: Counter(x % m for x in Xp) == Counter(x % m for x in Xm) for m in divs}
    check("B1b residue multisets agree modulo all 31 proper divisors of Q and differ modulo Q",
          all(eq[m] for m in divs if m != Q) and not eq[Q])
    ap, am = match3_bruteforce(Xp, M), match3_bruteforce(Xm, M)
    check("B1c row t is YES in X+ (t + c0 + c0 = M) and NO in X-", ap[0] == 1 and am[0] == 0,
          f"YES rows: X+ {sum(ap)}/{N}, X- {sum(am)}/{N}")
    # B2: BBR statistics at row t: counts C_S(s) = #{(j,k): x_j + x_k = s mod m_S}
    k = len(basis)
    D, exps = bbr_choice(k, (2, 3))
    cs = [c % 6 for c in newton_coeffs(k, (2, 3), exps)]
    sums_p = [a + b for a in Xp for b in Xp]
    sums_m = [a + b for a in Xm for b in Xm]
    stats_equal, full_diff = True, False
    agg = []
    for w in (0, 1, 2):
        s = w * M - t
        if not (0 <= s <= 2 * M - 2):
            continue
        Cp, Cm = {}, {}
        for j in range(5):
            for S in itertools.combinations(range(5), j):
                m = prod(basis[r] for r in S)
                Cp[S] = sum(1 for v in sums_p if (v - s) % m == 0)
                Cm[S] = sum(1 for v in sums_m if (v - s) % m == 0)
                stats_equal &= (Cp[S] == Cm[S])
        fp = sum(1 for v in sums_p if (v - s) % Q == 0)
        fm = sum(1 for v in sums_m if (v - s) % Q == 0)
        full_diff |= (fp != fm)
        A_p = sum(cs[len(S)] * Cp[S] for S in Cp if len(S) <= D)
        A_m = sum(cs[len(S)] * Cm[S] for S in Cm if len(S) <= D)
        agg.append((w, A_p, A_m, fp, fm))
    check("B2a every order-<=4 count C_S(s~) at row t is identical on X+ and X-", stats_equal,
          f"detector order D={D} < L=5; all |S|<=4 checked, w in {{0,1,2}}")
    check("B2b the B3 aggregate sum_{j,k} Psi(x_j+x_k-s~) is identical; only the order-5 (mod Q) count differs",
          all(a == b for _, a, b, _, _ in agg) and full_diff,
          "; ".join(f"w={w}: agg {a}={b}, modQ count {f1} vs {f2}" for w, a, b, f1, f2 in agg))
    # B3: L vs D for the B3 basis (first k primes, minimal Q > 2M)
    print("    B3 basis (first k primes, Q > 2M): greedy block count L vs BBR order D")
    print("    log2N |   k | Q/2M     | D(m=6) D(m=30) |  L  | log_N(min escaping modulus)")
    LD = {}
    for log2N in (16, 24, 32, 48, 64, 128, 256, 512, 1024):
        M_ = 1 << (4 * log2N)
        ps, Qb = [], 1
        for p in PRIMES:
            ps.append(p)
            Qb *= p
            if Qb > 2 * M_:
                break
        kk = len(ps)
        D6 = bbr_choice(kk, (2, 3))[0]
        D30 = bbr_choice(kk, (2, 3, 5))[0]
        L, chosen = max_L(ps, Qb, M_)
        esc = math.log2(prod(min(b) for b in chosen)) / log2N if chosen else 0.0
        LD[log2N] = (kk, D6, D30, L, esc)
        print(f"    {log2N:5d} | {kk:3d} | {Qb / (2 * M_):8.2f} |   {D6:3d}    {D30:3d}   | {L:3d} | {esc:.3f}")
    check("B3a for the B3 basis L > D(m=6) at every tabulated log2N >= 24 (fooling applies), and L/D grows",
          all(LD[x][3] > LD[x][1] for x in (24, 32, 48, 64, 128, 256, 512, 1024))
          and LD[1024][3] / LD[1024][1] > LD[64][3] / LD[64][1],
          f"log2N=16: L={LD[16][3]} <= D={LD[16][1]} (no fooling there); log2N=1024: L={LD[1024][3]}, D={LD[1024][1]}")
    return inst


# =============================================================================
# SUITE C -- 3SUM transfer and the keyed-head simulation lemma (Theorem C)
# =============================================================================

def reduce_3sum(A, B, C):
    n = len(A)
    U = n ** 3
    N = 3 * n
    M = N ** 4
    assert M > 72 * U + 9
    Ap = [8 * (a + U) + 1 for a in A]
    Bp = [8 * (b + U) + 2 for b in B]
    Cp = [M - 16 * U - 3 + 8 * c for c in C]
    return Ap + Bp + Cp, M


def q_floor_num(num, den, S):
    """numerator of q(num/den) on the grid 1/S (num, den >= 0 integers)."""
    return (num * S) // den


def suite_C():
    header("SUITE C: 3SUM -> all-target Match3, and keyed-head RAM simulation (Theorem C)")
    rng = random.Random(33)
    ok, cnt_yes, total = True, 0, 0
    for trial in range(400):
        n = rng.choice((2, 3, 4, 5, 6))
        U = n ** 3
        A = [rng.randint(-U, U) for _ in range(n)]
        B = [rng.randint(-U, U) for _ in range(n)]
        C = [rng.randint(-U, U) for _ in range(n)]
        if trial % 2 == 0:  # plant a solution (keeping the range)
            a, b = rng.choice(A), rng.choice(B)
            if -U <= -(a + b) <= U:
                C[rng.randrange(n)] = -(a + b)
        if trial % 7 == 0:  # extreme values
            A[0], B[0], C[0] = U, -U, rng.choice((U, -U, 0))
        X, M = reduce_3sum(A, B, C)
        ans = match3_bruteforce(X, M)
        pred = ([int(any(a + b + c == 0 for b in B for c in C)) for a in A]
                + [int(any(a + b + c == 0 for a in A for c in C)) for b in B]
                + [int(any(a + b + c == 0 for a in A for b in B)) for c in C])
        ok &= (ans == pred)
        total += 1
        cnt_yes += int(any(pred))
    check("C1 tagged reduction: row answers of Match3(X') = 3SUM participation, OR = 3SUM",
          ok, f"{total} instances (n<=6, values in [-n^3,n^3]), {cnt_yes} YES")

    # C2: keyed-head simulation lemma
    getcontext().prec = 60
    S = 1 << 16
    N = 48
    r = 4
    keys = [tuple(rng.randrange(2) for _ in range(r)) for _ in range(N)]
    V = [rng.randrange(0, 50 * S) for _ in range(N)]  # grid numerators v_j = V_j / S

    def fullhead_literal(beta):
        outs = []
        for i in range(N):
            E = []
            for j in range(N):
                ham = sum(a != b for a, b in zip(keys[i], keys[j]))
                t = Decimal(-beta * ham)
                E.append(int((t.exp() * S).to_integral_value(rounding="ROUND_FLOOR")))
            Z = sum(E)
            o = 0
            for j in range(N):
                wn = q_floor_num(E[j], Z, S)          # numerator of q(e_j / Z)
                o += (wn * V[j]) // S                  # numerator of q(q(e_j/Z) * v_j)
            outs.append(o)
        return outs

    def fullhead_classtable():
        groups = {}
        for j in range(N):
            groups.setdefault(keys[j], []).append(j)
        res = {}
        for key, js in groups.items():
            wn = S // len(js)
            res[key] = sum((wn * V[j]) // S for j in js)
        return [res[keys[i]] for i in range(N)]

    beta = math.ceil(math.log(S)) + 1
    lit = fullhead_literal(beta)
    tab = fullhead_classtable()
    check("C2a FullHead hard-keyed parabola head (beta=ceil(ln S)+1) == O(N m) class table, bit-exact",
          lit == tab, f"N={N}, S=2^16, beta={beta}, {len(set(keys))} key classes")
    lit_small = fullhead_literal(4)
    check("C2b negative control: beta=4 < ln S leaks mismatch mass, class table no longer exact",
          lit_small != tab, f"{sum(a != b for a, b in zip(lit_small, tab))}/{N} rows differ")
    # uniform head == single class
    keys_save = keys[:]
    keys[:] = [()] * N
    check("C2c uniform head (all scores 0) == global class table", fullhead_literal(beta) == fullhead_classtable())
    keys[:] = keys_save
    # RealHead two-tier keyed head with key-side bias b_j
    th1, th0 = Decimal("3.75"), Decimal("-1.5")
    bias = [Decimal(rng.randrange(-200, 200)) / 64 for _ in range(N)]
    vals = [Decimal(v) / S for v in V]
    lit_r = []
    for i in range(N):
        num = den = Decimal(0)
        for j in range(N):
            e = ((th1 if keys[i] == keys[j] else th0) + bias[j]).exp()
            num += e * vals[j]
            den += e
        lit_r.append(int((num / den * S).to_integral_value(rounding="ROUND_FLOOR")))
    Aall = sum(b.exp() * v for b, v in zip(bias, vals))
    Ball = sum(b.exp() for b in bias)
    cls = {}
    for j in range(N):
        a, b = cls.get(keys[j], (Decimal(0), Decimal(0)))
        cls[keys[j]] = (a + bias[j].exp() * vals[j], b + bias[j].exp())
    tab_r = []
    for i in range(N):
        a, b = cls[keys[i]]
        num = th1.exp() * a + th0.exp() * (Aall - a)
        den = th1.exp() * b + th0.exp() * (Ball - b)
        tab_r.append(int((num / den * S).to_integral_value(rounding="ROUND_FLOOR")))
    check("C2d RealHead two-tier keyed head with key bias == class table (per-class and global aggregates)",
          lit_r == tab_r, f"N={N}, theta=(3.75,-1.5)")
    # C3: implied 3SUM exponents
    print("    implied 3SUM time exponent from a keyed solver of width W=N^(1/2-eps) with T_loc<=(mH)^2:")
    for eps in (0.0004, 0.01, 0.05, 0.1, 0.25):
        print(f"      eps={eps:<7} -> 3SUM in n^{2 - 2 * eps:.4f}   (best known: n^1.9992, AVW 2026)")


# =============================================================================
# SUITE D -- automaton (OBDD-width) contraction solver (Theorem D, Proposition E)
# =============================================================================

def min_dfa(codes, n):
    """Bottom-up canonical naming of the minimal layered DFA of the finite language {codes} (n-bit, MSB first).
    Returns levels[r]: prefix -> name (1..R_r) and tables[r]: list of (child0, child1) names (0 = dead)."""
    levels = [None] * (n + 1)
    tables = [None] * (n + 1)
    levels[n] = {c: 1 for c in set(codes)}
    tables[n] = [None]
    for r in range(n - 1, -1, -1):
        pairs = {}
        for pi, nu in levels[r + 1].items():
            pr = pairs.setdefault(pi >> 1, [0, 0])
            pr[pi & 1] = nu
        states = sorted(set(tuple(v) for v in pairs.values()))
        rank = {st: i + 1 for i, st in enumerate(states)}
        levels[r] = {pi: rank[tuple(v)] for pi, v in pairs.items()}
        tables[r] = states
    return levels, tables


def width(tables, n):
    return max(len(tables[r]) for r in range(n + 1))


def sumset_member_bin(tables, n, s):
    """Is s = y + z with y, z in X (reuse allowed)?  Product DP MSB->LSB with required carry."""
    if s < 0 or s >= (1 << (n + 1)):
        return False
    cur = {(1, 1, (s >> n) & 1)}
    for r in range(n):
        si = (s >> (n - 1 - r)) & 1
        tab = tables[r]
        nxt = set()
        for sy, sz, cout in cur:
            if sy > sz:
                continue
            py, pz = tab[sy - 1], tab[sz - 1]
            for by in (0, 1):
                cy = py[by]
                if not cy:
                    continue
                for bz in (0, 1):
                    cz = pz[bz]
                    if not cz:
                        continue
                    cin = si + 2 * cout - by - bz
                    if cin == 0 or cin == 1:
                        nxt.add((min(cy, cz), max(cy, cz), cin))
        cur = nxt
        if not cur:
            return False
    return any(c == 0 for _, _, c in cur)


def match3_bin_dfa(X, M, n, tables):
    cache, out = {}, []
    for x in X:
        if x not in cache:
            ans = 0
            for w in (0, 1, 2):
                s = w * M - x
                if 0 <= s <= 2 * M - 2 and sumset_member_bin(tables, n, s):
                    ans = 1
                    break
            cache[x] = ans
        out.append(cache[x])
    return out


def crt_widths(basis):
    return [(p - 1).bit_length() for p in basis]


def crt_code(x, basis, widths):
    c = 0
    for p, b in zip(basis, widths):
        c = (c << b) | (x % p)
    return c


def sumset_member_crt(tables, basis, widths, s):
    cur = {(1, 1)}
    pos = 0
    for p, b in zip(basis, widths):
        sr = s % p
        maps = {}

        def digit_map(state):
            res, stack = {}, [(state, 0, 0)]
            while stack:
                st, d, val = stack.pop()
                if d == b:
                    res[val] = st
                    continue
                pr = tables[pos + d][st - 1]
                for bit in (0, 1):
                    if pr[bit]:
                        stack.append((pr[bit], d + 1, (val << 1) | bit))
            return res

        nxt = set()
        for sy, sz in cur:
            if sy not in maps:
                maps[sy] = digit_map(sy)
            if sz not in maps:
                maps[sz] = digit_map(sz)
            mz = maps[sz]
            for u, ey in maps[sy].items():
                ez = mz.get((sr - u) % p)
                if ez:
                    nxt.add((ey, ez))
        cur = nxt
        pos += b
        if not cur:
            return False
    return True


def match3_crt_dfa(X, M, basis, widths, tables):
    Q = prod(basis)
    assert Q > 2 * M
    cache, out = {}, []
    for x in X:
        if x not in cache:
            ans = 0
            for w in (0, 1, 2):
                s = w * M - x
                if 0 <= s <= 2 * M - 2 and sumset_member_crt(tables, basis, widths, s):
                    ans = 1
                    break
            cache[x] = ans
        out.append(cache[x])
    return out


# ---- exact head-level simulation of the deterministic protocol (FullHead semantics) ----

def q_grid(x, S):
    """q(t) = floor(t*S)/S on exact rationals."""
    return Fraction(math.floor(x * S), S)


def fullhead_hard_keyed(keys, values, S):
    """FullHead output for a hard parabola head (match score 0, mismatch <= -beta with beta > ln S, so
    q(exp) = 1 on matches and 0 elsewhere -- validated literally in Suite C):
    out_i = sum_{j: key_j = key_i} q( q(1/|K_i|) * v_j ), computed with exact rationals."""
    groups = {}
    for j, k in enumerate(keys):
        groups.setdefault(k, []).append(j)
    res = {}
    for k, js in groups.items():
        w = q_grid(Fraction(1, len(js)), S)
        dim = len(values[js[0]])
        res[k] = tuple(sum(q_grid(w * values[j][d], S) for j in js) for d in range(dim))
    return [res[k] for k in keys]


def berlekamp_massey(s, P):
    C, B = [1], [1]
    L, m, b = 0, 1, 1
    for i in range(len(s)):
        d = s[i]
        for j in range(1, L + 1):
            d = (d + C[j] * s[i - j]) % P
        if d == 0:
            m += 1
            continue
        coef = d * pow(b, P - 2, P) % P
        T = C[:]
        if len(C) < len(B) + m:
            C = C + [0] * (len(B) + m - len(C))
        for j in range(len(B)):
            C[j + m] = (C[j + m] - coef * B[j]) % P
        if 2 * L <= i:
            L, B, b, m = i + 1 - L, T, d, 1
        else:
            m += 1
    return C[:L + 1], L


def solve_mod(A, y, P):
    n = len(A)
    Mx = [row[:] + [yy] for row, yy in zip(A, y)]
    for col in range(n):
        piv = next((r for r in range(col, n) if Mx[r][col] % P), None)
        if piv is None:
            return None
        Mx[col], Mx[piv] = Mx[piv], Mx[col]
        inv = pow(Mx[col][col], P - 2, P)
        Mx[col] = [v * inv % P for v in Mx[col]]
        for r in range(n):
            if r != col and Mx[r][col]:
                f = Mx[r][col]
                Mx[r] = [(a - f * b) % P for a, b in zip(Mx[r], Mx[col])]
    return [Mx[r][n] for r in range(n)]


def prony_decode(sums, P, candidates, N):
    """Recover {tau} and weights from s_t = sum_tau w_tau tau^t mod P (t < len(sums)).
    Root search over the known candidate range (local work O(|candidates| * K))."""
    C, L = berlekamp_massey(sums, P)
    roots = []
    for tau in candidates:
        v = 0
        for c in C:  # reversed polynomial tau^L + C1 tau^{L-1} + ... + C_L
            v = (v * tau + c) % P
        if v == 0:
            roots.append(tau)
    if len(roots) != L or L == 0:
        return None
    A = [[pow(tau, t, P) for tau in roots] for t in range(L)]
    w = solve_mod(A, sums[:L], P)
    if w is None or any(not (1 <= x <= N) for x in w) or sum(w) != N:
        return None
    for t in range(L, len(sums)):  # consistency of the remaining sums
        if sum(wi * pow(tau, t, P) for wi, tau in zip(w, roots)) % P != sums[t]:
            return None
    return dict(zip(roots, w))


def run_protocol(codes, n, R, N, S=None):
    """Deterministic automaton protocol, 2n+1 layers, H = 1 head per layer, exact FullHead semantics.
    Any grid S >= N works (default: smallest power of two >= N).  Returns (tables or None, cost dict)."""
    if S is None:
        S = 1 << max(1, (N - 1).bit_length())      # S >= N
    assert S >= N
    beta = math.ceil(math.log(S)) + 1               # mismatch weight exp(-beta) < 1/S
    P = next_prime(max(N, (R + 1) ** 2) + 1)
    nu = [1] * N
    tables = [None] * (n + 1)
    tables[n] = [None]
    Rprev = 1
    for r in range(n - 1, -1, -1):
        # layer A: class average over rows sharing the r-bit prefix
        keys = [c >> (n - r) for c in codes]
        bits = [(c >> (n - r - 1)) & 1 for c in codes]
        vals = [(1 - b, (1 - b) * nu[j], b, b * nu[j]) for j, b in enumerate(bits)]
        outs = fullhead_hard_keyed(keys, vals, S)
        pairs = []
        for o in outs:
            n0 = o[1] / o[0] if o[0] > 0 else Fraction(0)
            n1 = o[3] / o[2] if o[2] > 0 else Fraction(0)
            assert n0.denominator == 1 and n1.denominator == 1
            pairs.append((int(n0), int(n1)))
        # layer B: uniform head broadcasting power sums of tau = 1 + nu0 + (Rprev+1) nu1
        base = Rprev + 1
        taus = [1 + a + base * b for a, b in pairs]
        pvals = [tuple(pow(tau, e, P) for e in range(2 * R)) for tau in taus]
        bout = fullhead_hard_keyed([0] * N, pvals, S)[0]   # identical at every row
        w = q_grid(Fraction(1, N), S)
        sums = []
        for e in range(2 * R):
            tot = bout[e] / w
            assert tot.denominator == 1
            sums.append(int(tot) % P)
        dec = prony_decode(sums, P, range(1, base * base + 1), N)
        if dec is None:
            return None, dict(fail_level=r)
        states = sorted(((tau - 1) % base, (tau - 1) // base) for tau in dec)
        rank = {st: i + 1 for i, st in enumerate(states)}
        if any(p not in rank for p in pairs):
            return None, dict(fail_level=r)
        nu = [rank[p] for p in pairs]
        tables[r] = states
        Rprev = len(states)
    m = n + 8 + 2 * R + sum(len(tables[r]) for r in range(n))
    maxval = max(P, beta * n, 1 << n)      # x itself may arrive as one coordinate
    p = (S - 1).bit_length() + maxval.bit_length() + 1
    D = 2 * n + 1                          # + one initial block whose act writes bits / nu_n = 1
    return tables, dict(m=m, p=p, H=1, D=D, W=m * p * D, S=S, beta=beta, P=P)


def run_protocol_realhead(codes, n, R, N):
    """Same protocol with RealHead (outputGrid) semantics: q(sum e^t v / sum e^t) with exact reals (Decimal,
    60 digits), mismatch mass not rounded away; decoding by rounding.  S >= 8N(R+1), beta >= ln(8N^2(R+1)^2)+1."""
    getcontext().prec = 60
    S = 1 << (8 * N * (R + 1) - 1).bit_length()
    beta = math.ceil(math.log(8 * N * N * (R + 1) ** 2)) + 1
    P = next_prime(max(N, (R + 1) ** 2) + 1)
    E = [Decimal(-beta * h).exp() for h in range(n + 1)]
    nu = [1] * N
    tables = [None] * (n + 1)
    tables[n] = [None]
    Rprev = 1
    for r in range(n - 1, -1, -1):
        keys = [c >> (n - r) for c in codes]
        bits = [(c >> (n - r - 1)) & 1 for c in codes]
        vals = [(1 - b, (1 - b) * nu[j], b, b * nu[j]) for j, b in enumerate(bits)]
        cls = {}
        for j, k in enumerate(keys):            # per-key sums (exact reordering of the softmax sums)
            s = cls.setdefault(k, [0, 0, 0, 0, 0])
            s[0] += 1
            for d in range(4):
                s[d + 1] += vals[j][d]
        out_by_key = {}
        for k in cls:
            num = [Decimal(0)] * 4
            den = Decimal(0)
            for k2, s in cls.items():
                e = E[bin(k ^ k2).count("1")]
                den += e * s[0]
                for d in range(4):
                    num[d] += e * s[d + 1]
            out_by_key[k] = [Fraction(math.floor(num[d] / den * S), S) for d in range(4)]
        pairs = []
        for k in keys:
            o = out_by_key[k]
            n0 = round(o[1] / o[0]) if o[0] >= Fraction(1, 2 * N) else 0
            n1 = round(o[3] / o[2]) if o[2] >= Fraction(1, 2 * N) else 0
            pairs.append((n0, n1))
        base = Rprev + 1
        taus = [1 + a + base * b for a, b in pairs]
        sums = []
        for e in range(2 * R):
            tot = sum(pow(tau, e, P) for tau in taus)
            out = Fraction(math.floor(Fraction(tot, N) * S), S)      # uniform head: q(average)
            rec = math.ceil(out * N)                                 # unique integer in [N out, N out + N/S)
            sums.append(rec % P)
        dec = prony_decode(sums, P, range(1, base * base + 1), N)
        if dec is None:
            return None
        states = sorted(((tau - 1) % base, (tau - 1) // base) for tau in dec)
        rank = {st: i + 1 for i, st in enumerate(states)}
        if any(p not in rank for p in pairs):
            return None
        nu = [rank[p] for p in pairs]
        tables[r] = states
        Rprev = len(states)
    return tables


def digit_product_instance(a, c, rng, plant=True):
    """Spread digit-product set prod_i A_i (A_i random of size a, binary digit blocks of beta bits)
    plus an optional planted triple; N = a^c (+3), M = N^4."""
    N = a ** c + (3 if plant else 0)
    M = N ** 4
    n = (M - 1).bit_length()
    bb = n // c
    k = bb * (c - 1)
    sets = [rng.sample(range(1 << bb), a) for _ in range(c - 1)]
    sets.append(rng.sample(range((M - 1) >> k), a))
    X = [sum(d << (bb * i) for i, d in enumerate(tup)) for tup in itertools.product(*sets)]
    if plant:
        y, z = rng.randrange(M // 2), rng.randrange(M // 2)
        X += [y, z, M - y - z]
    rng.shuffle(X)
    assert all(0 <= x < M for x in X) and len(X) == N
    return X, M, n


def additive_energy(X):
    vals = sorted(set(X))
    r = Counter(a + b for a in vals for b in vals)
    return sum(v * v for v in r.values())


def random_sidon(N, M, rng):
    X, sums = [], set()
    while len(X) < N:
        x = rng.randrange(M)
        new = {x + y for y in X} | {2 * x}
        if x in X or new & sums or len(new) != len(X) + 1:
            continue
        X.append(x)
        sums |= new
    return X


def is_sidon(X):
    vals = sorted(set(X))
    seen = set()
    for i, a in enumerate(vals):
        for b in vals[i:]:
            if a + b in seen:
                return False
            seen.add(a + b)
    return True


def thin_rectangles_ok(levels, n):
    """Every state with >= 2 suffixes owns a single prefix (the Sidon thinness property)."""
    for r in range(1, n):
        owners = Counter(levels[r].values())          # |P_sigma|
        rep = {}
        for pi, nu in levels[r].items():
            rep.setdefault(nu, pi)
        leaves = Counter(c >> (n - r) for c in levels[n])
        for nu, pi in rep.items():
            if leaves[pi] >= 2 and owners[nu] >= 2:
                return False
    return True


def suite_D(inst_B):
    header("SUITE D: automaton (OBDD-width) contraction solver (Theorem D) and Sidon barrier (Prop. E)")
    rng = random.Random(4242)

    # D1: DFA product DP vs brute force on several families (binary MSB-first)
    fam = []
    for a, c in ((4, 3), (6, 3), (8, 3), (3, 5), (4, 4)):
        X, M, n = digit_product_instance(a, c, rng)
        fam.append((f"digit-product a={a},c={c} +triple", X, M, n))
    for N in (64, 128):
        M = N ** 4
        fam.append((f"random set N={N}", [rng.randrange(M) for _ in range(N)], M, (M - 1).bit_length()))
    # intervals (6 intervals) + planted triple
    N = 96
    M = N ** 4
    X = []
    for _ in range(6):
        st = rng.randrange(M - 20)
        X += list(range(st, st + 15))
    y, z = rng.randrange(M // 2), rng.randrange(M // 2)
    X += [y, z, M - y - z, X[0], X[1], X[2]]
    fam.append((f"6 intervals + triple N={len(X)}", X[:N], N ** 4, (N ** 4 - 1).bit_length()))
    # duplicate-heavy: pool of 12 values incl. a triple, N = 80 rows
    N = 80
    M = N ** 4
    y, z = rng.randrange(M // 2), rng.randrange(M // 2)
    pool = [y, z, M - y - z] + [rng.randrange(M) for _ in range(9)]
    X = [rng.choice(pool) for _ in range(N)]
    fam.append(("duplicate-heavy N=80 (12 values)", X, M, (M - 1).bit_length()))

    print("    family                               |   N |  R  | N^(1/2) | E/N^2 | YES | DFA-DP == brute")
    all_ok = True
    store = {}
    for name, X, M, n in fam:
        levels, tables = min_dfa(X, n)
        R = width(tables, n)
        bf = match3_bruteforce(X, M)
        dp = match3_bin_dfa(X, M, n, tables)
        ok = (bf == dp)
        all_ok &= ok
        En = additive_energy(X) / len(set(X)) ** 2 if len(set(X)) <= 300 else float("nan")
        print(f"    {name:37s}| {len(X):3d} | {R:3d} | {math.sqrt(len(X)):7.2f} | {En:5.2f} | {sum(bf):3d} | {ok}")
        store[name] = (X, M, n, tables, R)
    check("D1 product-automaton DP reproduces all-target Match3 on every row of every family", all_ok)
    dp_rows = [(nm, v[4], len(v[0])) for nm, v in store.items() if nm.startswith("digit-product")]
    check("D1b digit-product widths R <= a + 3 (planted triple adds <= 1 state per element per level)",
          all(R <= int(nm.split("a=")[1].split(",")[0]) + 3 for nm, R, _ in dp_rows),
          ", ".join(f"{nm.split(' +')[0]}: N={N}, R={R}" for nm, R, N in dp_rows))

    # D2: exact head-level protocol simulation
    print("    head-level protocol (FullHead semantics, 2n+1 layers, H=1, Prony broadcast):")
    prot_ok = True
    for name in ("digit-product a=4,c=3 +triple", "digit-product a=6,c=3 +triple",
                 "duplicate-heavy N=80 (12 values)", "6 intervals + triple N=96"):
        X, M, n, tables_true, R = store[name]
        tabs, cost = run_protocol(X, n, R, len(X))
        good = tabs is not None and all(tabs[r] == tables_true[r] for r in range(n))
        ans = match3_bin_dfa(X, M, n, tabs) if good else None
        good = good and ans == match3_bruteforce(X, M)
        prot_ok &= good
        print(f"      {name:34s} N={len(X):3d} R={R:3d} n={n} | m={cost.get('m')} p={cost.get('p')} "
              f"D={cost.get('D')} W={cost.get('W')} | exact={good}")
    check("D2a protocol reconstructs the exact minimal DFA at every row and answers every row correctly", prot_ok)
    X, M, n, tables_true, R = store["digit-product a=4,c=3 +triple"]
    s_ok = True
    for Sx in (len(X), 10 ** 9 + 7, 1 << 64, 7 ** 60):
        tabs, _ = run_protocol(X, n, R, len(X), S=Sx)
        s_ok &= tabs is not None and all(tabs[r] == tables_true[r] for r in range(n))
    check("D2e FullHead protocol is exact for every grid S >= N (S = N, 1e9+7, 2^64, 7^60 tested)", s_ok)
    rh_ok = True
    for name in ("digit-product a=4,c=3 +triple", "duplicate-heavy N=80 (12 values)"):
        X, M, n, tables_true, R = store[name]
        tabs = run_protocol_realhead(X, n, R, len(X))
        rh_ok &= tabs is not None and all(tabs[r] == tables_true[r] for r in range(n))
    check("D2d RealHead (outputGrid) version reconstructs the same DFA (rounding decode, leakage < 1/(4N(R+1)))",
          rh_ok)
    X, M, n, tables_true, R = store["digit-product a=4,c=3 +triple"]
    tabs, cost = run_protocol(X, n, R - 1, len(X))
    differ = tabs is None or any(tabs[r] != tables_true[r] for r in range(n))
    check("D2b negative control: width budget R-1 cannot reconstruct the DFA", differ,
          f"decoder {'flagged level ' + str(cost.get('fail_level')) if tabs is None else 'returned wrong tables'}")
    # literal Decimal FullHead check of one class-average layer of the protocol
    getcontext().prec = 50
    Nn = len(X)
    S = 1 << max(1, (Nn - 1).bit_length())
    beta = math.ceil(math.log(S)) + 1
    r = n // 2
    levels_true, _ = min_dfa(X, n)
    keys = [x >> (n - r) for x in X]
    nu_next = [levels_true[r + 1][x >> (n - r - 1)] for x in X]
    bits = [(x >> (n - r - 1)) & 1 for x in X]
    vals = [(1 - b, (1 - b) * nu_next[j], b, b * nu_next[j]) for j, b in enumerate(bits)]
    lit_ok = True
    sim = fullhead_hard_keyed(keys, vals, S)
    for i in range(Nn):
        E = []
        for j in range(Nn):
            ham = bin(keys[i] ^ keys[j]).count("1")
            E.append(int((Decimal(-beta * ham).exp() * S).to_integral_value(rounding="ROUND_FLOOR")))
        Z = sum(E)
        out = []
        for d in range(4):
            o = Fraction(0)
            for j in range(Nn):
                wq = Fraction((E[j] * S) // Z, S)
                o += q_grid(wq * vals[j][d], S)
            out.append(o)
        lit_ok &= (tuple(out) == sim[i])
    check("D2c literal Decimal FullHead evaluation (all N^2 scores) of a protocol layer == simulation",
          lit_ok, f"N={Nn}, level r={r}, S={S}, beta={beta}")

    # D3: CRT digit system on the Theorem-B fooling pair (t-padded): tiny width, solved exactly
    rngb = random.Random(2026)
    basis = [41, 43, 47, 53, 59]
    instp = cube_instance(basis, [[i] for i in range(5)], 106, rngb, pad="t")
    widths = crt_widths(basis)
    ncrt = sum(widths)
    res = []
    for lab in ("Xp", "Xm"):
        Xc = instp[lab]
        codes = [crt_code(x, basis, widths) for x in Xc]
        levels, tables = min_dfa(codes, ncrt)
        Rc = width(tables, ncrt)
        tabs, cost = run_protocol(codes, ncrt, Rc, len(Xc))
        good = tabs is not None and all(tabs[r] == tables[r] for r in range(ncrt))
        ans = match3_crt_dfa(Xc, instp["M"], basis, widths, tabs) if good else None
        bf = match3_bruteforce(Xc, instp["M"])
        res.append((lab, Rc, good and ans == bf, bf[0], cost.get("W")))
        # same pair in binary
        nb = (instp["M"] - 1).bit_length()
        _, tb = min_dfa(Xc, nb)
        res[-1] += (width(tb, nb),)
    for lab, Rc, good, a0, W, Rb in res:
        print(f"      cube {lab}: CRT-digit width {Rc}, binary width {Rb}, protocol exact={good}, row t -> {a0}, W={W}")
    check("D3 Thm-B fooling pair has CRT-digit width <= 6 and the CRT protocol solves both sides exactly",
          all(Rc <= 6 and good for _, Rc, good, _, _, _ in res) and res[0][3] == 1 and res[1][3] == 0)

    # D4: Proposition E -- Sidon sets have width >= (N-1)/n in every additive digit system
    print("    Sidon width barrier: sum_r R_r >= N-1 and max_r R_r >= (N-1)/n")
    sid_ok = True
    for N in (32, 64, 128, 256):
        M = N ** 4
        n = (M - 1).bit_length()
        Xs = random_sidon(N, M, rng)
        p = next_prime(N)
        Xet = [2 * p * kk + (kk * kk) % p for kk in range(p)]
        for lab, XX in (("random Sidon", Xs), (f"Erdos-Turan p={p}", Xet)):
            Nn = len(XX)
            MM = Nn ** 4
            nn = (MM - 1).bit_length()
            lev, tb = min_dfa(XX, nn)
            tot = sum(len(tb[r]) for r in range(nn))
            Rb = width(tb, nn)
            thin = thin_rectangles_ok(lev, nn)
            ok = is_sidon(XX) and tot >= Nn - 1 and Rb >= (Nn - 1) / nn and thin
            sid_ok &= ok
            print(f"      {lab:22s} N={Nn:3d}: R={Rb:3d} (>= (N-1)/n = {(Nn - 1) / nn:5.2f}), sum R_r={tot} >= {Nn - 1}, thin={thin}")
    # CRT digit system on a random Sidon set
    basis2 = [p for p in PRIMES if p >= 7][:6]
    Qc = prod(basis2)
    Ncrt = int((Qc / 2) ** 0.25) - 1
    Mc = Ncrt ** 4
    Xs = random_sidon(Ncrt, Mc, rng)
    wd = crt_widths(basis2)
    codes = [crt_code(x, basis2, wd) for x in Xs]
    lev, tb = min_dfa(codes, sum(wd))
    tot = sum(len(tb[r]) for r in range(sum(wd)))
    okc = tot >= Ncrt - 1 and thin_rectangles_ok(lev, sum(wd))
    print(f"      random Sidon, CRT digits {basis2}: N={Ncrt}, sum R_r={tot} >= {Ncrt - 1}, width={width(tb, sum(wd))}")
    check("D4 Sidon sets: thin rectangles and sum_r R_r >= N-1 (binary and CRT digit systems)", sid_ok and okc)
    # near-Sidon: sum_r R_r >= N - 1 - n E'/2 with E' = #ordered nontrivial additive quadruples
    ns_ok, info = True, []
    for extra in (1, 2):
        N0 = 300
        M = (N0 + extra) ** 4
        n = (M - 1).bit_length()
        Xs = random_sidon(N0, M, rng)
        while len(Xs) < N0 + extra:
            x, y, x2 = rng.sample(Xs[:N0], 3)
            y2 = x + y - x2
            if 0 <= y2 < M and y2 not in Xs:
                Xs.append(y2)
        Nn = len(Xs)
        Ep = additive_energy(Xs) - (2 * Nn * Nn - Nn)
        _, tb = min_dfa(Xs, n)
        tot = sum(len(tb[r]) for r in range(n))
        ns_ok &= tot >= Nn - 1 - n * Ep / 2
        info.append(f"N={Nn}, E'={Ep}, sum R_r={tot} >= {Nn - 1 - n * Ep / 2:.0f}")
    check("D4c near-Sidon bound sum_r R_r >= N-1-nE'/2 on Sidon sets with planted additive quadruples",
          ns_ok, "; ".join(info))
    nonthin = not thin_rectangles_ok(min_dfa(store["digit-product a=4,c=3 +triple"][0],
                                             store["digit-product a=4,c=3 +triple"][2])[0],
                                     store["digit-product a=4,c=3 +triple"][2])
    check("D4b control: the low-width digit-product family is far from Sidon (fat rectangles exist)", nonthin)

    # D5: asymptotic crossover of the explicit bound W <= (n+8+(n+2)R) * p * 2n against sqrt(N)
    print("    explicit bound W(N,R) <= (n+8+(n+2)R) * (5 log2 N + 2) * (2n+1) with n = 4 log2 N (as in run_protocol):")
    for cexp in (3, 4, 8):
        L = 8
        while True:
            n = 4 * L
            R = 2 ** (L / cexp)
            p = 5 * L + 2          # log2 S + bitlength(max(P, beta n, 2^n)) + 1 with S ~ N, P < 2^n
            W = (n + 8 + (n + 2) * R) * p * (2 * n + 1)
            if W < 2 ** (L / 2) or L > 4000:
                break
            L += 1
        print(f"      R = N^(1/{cexp}): W < sqrt(N) from log2 N ~ {L}")


def main():
    cx = suite_A()
    inst = suite_B()
    suite_C()
    suite_D(inst)
    npass = sum(1 for _, ok in RESULTS if ok)
    print("\n" + "=" * 78)
    print(f"SUMMARY: {npass}/{len(RESULTS)} checks passed in {time.time() - T_START:.1f}s")
    for name, ok in RESULTS:
        if not ok:
            print(f"  FAILED: {name}")
    print("=" * 78)
    return 0 if npass == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
