#!/usr/bin/env python3
"""Sprint AB/A4 verification: face broadcast, private block bits, and barriers.

Usage:  python3 -B sprint/AB/A4/verify_a4.py   (stdlib only, deterministic seeds)
Writes the transcript to tests.txt next to this script.

Tests (numbering follows REPORT.md):
  T1  Lemma 2 tag design: brute-force classification of every zero-sum triple
      (with index reuse) over ALL possible row values, several (T, R).
  T2  Lemma 1 (face broadcast): for random low-linear-rank second-layer heads the
      rounded exact softmax means at every receiver are recovered from the
      receiver's own coefficients plus the ternary sign vector of the global
      vector Lambda (exact Fractions, ties included, normalizer included).
  T3  Face-count bound (L+1)^(2d) >= exact face count of generic arrangements.
  T4  Fourier identity Pr[U=y] = 2^-T sum_S E[chi_S] (exact enumeration) and the
      closing inequality 2^-T[(1+rho)^T+(9/8)^T] <= 2(9/16)^T for rho <= 1/8.
  T5  Proposition 2: an explicit 2-layer outputGrid-style network (exact softmax
      in 80-digit Decimal, output rounding 2^-20) with O(1) width/heads solves
      all-row Match3 on the block law; its layer-2 target-read head has 3T+1
      distinct key vectors.  Shows the rank hypothesis cannot be dropped.
  T6  Proposition 3: cell-model NTT with GENUINE softmax semantics (positive
      receiver-dependent weights, receiver-independent values, scalar
      normalizer, output rounding) computes every convolution count exactly
      with O(log n)-bit cells; its score matrix ln(g^{-tz} mod P) has high rank.
  T7  Proposition 4: Reed-Solomon answers.  n first-layer-style b=O(log N)-bit
      answers at n distinct query points jointly determine Bob's set, so the
      output vector can be a function of the targets' joint states.
"""
import itertools
import math
import os
import random
from decimal import Decimal, getcontext
from fractions import Fraction

OUT = []


def log(s=""):
    OUT.append(s)
    print(s)


def check(cond, msg):
    if not cond:
        log("FAIL: " + msg)
        raise SystemExit(1)


# ---------------------------------------------------------------- T1
def tag_values(T, R):
    """Signed representatives of Lemma 2's alphabet."""
    Q = 2 * R + 1
    S1 = 10 * T * T + 1
    S2 = S1 + 10 * T * T
    sig = [S1 + t for t in range(T)]
    tau = [S2 + (T + 1) * t for t in range(T)]
    rows = []  # (signed value, kind, block, offset)
    for t in range(T):
        for u in range(R):
            rows.append((Q * sig[t] + u, "A", t, u))
        for w in range(R):
            rows.append((Q * tau[t] + R - w, "B", t, w))
        rows.append((-(Q * (sig[t] + tau[t]) + R), "C", t, None))
    rows.append((0, "P", None, None))
    V = max(abs(v) for v, *_ in rows)
    return rows, V


def test_tags():
    log("T1  Lemma 2 tag design: exhaustive zero-sum classification")
    for T, R in [(1, 7), (2, 6), (3, 5), (4, 4), (5, 3)]:
        rows, V = tag_values(T, R)
        bound = 320 * R * T * T
        check(3 * V <= bound, f"3V={3*V} exceeds 320 R T^2={bound}")
        vals = sorted(set(v for v, *_ in rows))
        info = {}
        for v, k, t, o in rows:
            info[v] = (k, t, o)
        vset = set(vals)
        found = 0
        for i, x in enumerate(vals):
            for y in vals[i:]:
                z = -(x + y)
                if z < y or z not in vset:
                    continue
                found += 1
                kinds = sorted([info[x], info[y], info[z]], key=lambda q: q[0])
                ks = "".join(q[0] for q in kinds)
                if ks == "PPP":
                    continue
                check(ks == "ABC", f"unexpected zero-sum triple kinds {ks} {x,y,z}")
                a, b, c = kinds
                check(a[1] == b[1] == c[1], "cross-block triple")
                check(a[2] == b[2], "u != w but sum zero")
        # every (t,u=w) triple must indeed be found
        expect = T * R + 1
        check(found == expect, f"found {found} triples, expected {expect}")
        log(f"    T={T} R={R}: |alphabet|={len(vals)}, zero-sum multisets={found} "
            f"(= T*R matched + pad), 3V={3*V} <= 320RT^2={bound}  OK")
    # the modulus condition 3V < M with R = floor(M/(400 T^2)), M = N^4
    for N in [50, 200, 1000, 10**4]:
        M = N ** 4
        for T in [1, 2, int(N ** 0.25)]:
            R = M // (400 * T * T)
            Q = 2 * R + 1
            S1 = 10 * T * T + 1
            S2 = S1 + 10 * T * T
            V = Q * (S1 + S2 + (T - 1) * (T + 2)) + R
            check(3 * V < M, f"modulus condition fails N={N} T={T}")
    log("    3V < M = N^4 with R = floor(M/(400T^2)) for N in {50,200,1e3,1e4}  OK")


# ---------------------------------------------------------------- T2
def q_grid(x, S):
    return Fraction(math.floor(x * S), S)


def test_face_broadcast():
    log("T2  Lemma 1: rounded means recovered from (receiver coeffs, face of Lambda)")
    rng = random.Random(4)
    trials = 0
    for trial in range(300):
        r = rng.randint(1, 4)
        m = rng.randint(1, 3)
        S = 2 ** rng.randint(1, 4)
        nrows = rng.randint(2, 12)
        # source classes (keys take r values) and receiver coefficients phi > 0
        cls = [rng.randrange(r) for _ in range(nrows)]
        vals = [[Fraction(rng.randint(-3, 3), rng.choice([1, 2, 4])) for _ in range(m)]
                for _ in range(nrows)]
        # psi may be any reals as long as the product kernel is positive; use
        # indicator classes scaled by positive rationals (covers keys-in-r-values)
        scale = [Fraction(rng.randint(1, 5), rng.randint(1, 3)) for _ in range(nrows)]
        receivers = [[Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(r)]
                     for _ in range(6)]
        # global vector Lambda
        Nl = [[sum(scale[j] * vals[j][o] for j in range(nrows) if cls[j] == l)
               for o in range(m)] for l in range(r)]
        Dl = [sum(scale[j] for j in range(nrows) if cls[j] == l) for l in range(r)]
        lo = min(min(v) for v in vals)
        hi = max(max(v) for v in vals)
        cuts = [Fraction(k, S) for k in range(math.floor(lo * S), math.ceil(hi * S) + 1)]
        for phi in receivers:
            for o in range(m):
                num = sum(phi[cls[j]] * scale[j] * vals[j][o] for j in range(nrows))
                den = sum(phi[cls[j]] * scale[j] for j in range(nrows))
                truth = q_grid(num / den, S)
                # decode from signs of the linear forms sum_l phi_l (N_lo - th D_l)
                best = None
                for th in cuts:
                    lin = sum(phi[l] * (Nl[l][o] - th * Dl[l]) for l in range(r))
                    sgn = (lin > 0) - (lin < 0)
                    if sgn >= 0:  # mean >= th  (closed cut, floor convention)
                        best = th
                check(best == truth, "face decoding mismatch")
                trials += 1
    log(f"    {trials} receiver-coordinate decodings exact (ties included)  OK")


# ---------------------------------------------------------------- T3
def generic_faces(L, d):
    # number of faces of a simple (generic) affine arrangement of L hyperplanes in R^d
    tot = 0
    for k in range(d + 1):  # face dimension k
        # flats of dimension k: C(L, d-k); cells of induced arrangement of L-(d-k) planes in R^k
        tot += math.comb(L, d - k) * sum(math.comb(L - d + k, i) for i in range(k + 1))
    return tot


def test_face_count():
    log("T3  face-count bound (L+1)^(2d) vs generic-arrangement face numbers")
    worst = 0.0
    for d in range(1, 7):
        for L in range(d, 60):
            f = generic_faces(L, d)
            check(f <= (L + 1) ** (2 * d), f"face bound fails L={L} d={d}")
            worst = max(worst, math.log(f) / math.log((L + 1) ** (2 * d)))
    log(f"    all d<=6, L<60 satisfy bound; max log-ratio {worst:.3f}  OK")


# ---------------------------------------------------------------- T4
def test_fourier():
    log("T4  Fourier identity and closing inequality")
    rng = random.Random(7)
    for T in range(1, 6):
        # random joint law of (U, y) on {0,1}^T x {0,1}^T
        pts = [(tuple(rng.randint(0, 1) for _ in range(T)), tuple(rng.randint(0, 1) for _ in range(T)))
               for _ in range(40)]
        wts = [Fraction(rng.randint(1, 9)) for _ in pts]
        Z = sum(wts)
        lhs = sum(w for (U, y), w in zip(pts, wts) if U == y) / Z
        rhs = Fraction(0)
        for S in itertools.product([0, 1], repeat=T):
            e = sum(w * (-1) ** sum(S[t] * (U[t] + y[t]) for t in range(T))
                    for (U, y), w in zip(pts, wts)) / Z
            rhs += e
        rhs /= 2 ** T
        check(lhs == rhs, "Fourier identity")
    for T in range(1, 400):
        rho = 0.125
        val = 2.0 ** (-T) * ((1 + rho) ** T + (9 / 8) ** T)
        check(val <= 2 * (9 / 16) ** T * (1 + 1e-12), f"closing inequality T={T}")
    h = lambda x: -x * math.log2(x) - (1 - x) * math.log2(1 - x)
    check(h(0.1) < math.log2(16 / 9), "per-target-error remark")
    log(f"    identity exact for T<=5; closing inequality T<400; "
        f"H2(0.1)={h(0.1):.3f} < log2(16/9)={math.log2(16/9):.3f}  OK")


# ---------------------------------------------------------------- T5
getcontext().prec = 80
LBIG = Decimal(60)
SGRID = 2 ** 20


def dexp(x):
    x = Decimal(x)
    if x < Decimal(-5000):
        return Decimal(0)  # true weight < e^-5000: far below every margin used
    return x.exp()


def qd(x):
    return Decimal(math.floor(x * SGRID)) / SGRID


def softmean(scores, values):
    w = [dexp(s) for s in scores]
    den = sum(w)
    return [sum(wi * v[o] for wi, v in zip(w, values)) / den for o in range(len(values[0]))]


def match3_truth(xs, M):
    vs = set(x % M for x in xs)
    out = []
    for x in xs:
        ok = False
        for y in vs:
            if (-(x + y)) % M in vs:
                ok = True
                break
        out.append(ok)
    return out


def build_block_input(T, n, R, planted, rng):
    Q = 2 * R + 1
    S1 = 10 * T * T + 1
    S2 = S1 + 10 * T * T
    rows = []
    for t in range(T):
        u = [rng.randrange(R) for _ in range(n)]
        w = [rng.randrange(R) for _ in range(n)]
        if planted[t]:
            val = rng.randrange(R)
            u[rng.randrange(n)] = val
            w[rng.randrange(n)] = val
        for x in u:
            rows.append(dict(s=Q * (S1 + t) + x, kind="A", blk=t))
        for y in w:
            rows.append(dict(s=Q * (S2 + (T + 1) * t) + R - y, kind="B", blk=t))
        rows.append(dict(s=-(Q * ((S1 + t) + (S2 + (T + 1) * t)) + R), kind="C", blk=t))
    for row in rows:
        row["gamma"] = -(Q * ((S1 + row["blk"]) + (S2 + (T + 1) * row["blk"])) + R)
    return rows


def ind(row, k):
    return 1 if row["kind"] == k else 0


def test_rank_T_solver():
    log("T5  Proposition 2: O(1)-width 2-layer solver on the block law (rank 3T+1)")
    rng = random.Random(11)
    L = LBIG
    total_rows = 0
    min_margin = Decimal(1)
    for trial in range(10):
        T = rng.randint(2, 4)
        n = rng.randint(2, 4)
        R = rng.choice([3, 4, 6])  # tiny alphabet => accidental hits occur too
        planted = [rng.randint(0, 1) for _ in range(T)]
        rows = build_block_input(T, n, R, planted, rng)
        N = len(rows)
        M = N ** 4
        # --- layer 1 (three heads; scores are explicit bilinear forms, see report)
        states = []
        for x in rows:
            s1, s2, s3 = [], [], []
            for y in rows:
                A = x["s"] + x["gamma"]
                sc1 = (ind(x, "A") * (ind(y, "B") * (-L * (A + y["s"]) ** 2)
                       + ind(y, "C") * (-L / 2 - L * (y["s"] - x["gamma"]) ** 2)
                       + ind(y, "A") * (-2 * L)))
                sc2 = (ind(x, "B") * (ind(y, "A") * (-L * (A + y["s"]) ** 2)
                       + ind(y, "C") * (-L / 2 - L * (y["s"] - x["gamma"]) ** 2)
                       + ind(y, "B") * (-2 * L)))
                sc3 = -L * (x["s"] - y["s"]) ** 2
                s1.append(sc1)
                s2.append(sc2)
                s3.append(sc3)
            m1 = softmean(s1, [[ind(y, "B")] for y in rows])[0]
            m2 = softmean(s2, [[ind(y, "A")] for y in rows])[0]
            m3 = softmean(s3, [[ind(y, "A"), ind(y, "B"), ind(y, "C"),
                                Decimal(y["blk"]) / 1024] for y in rows])
            q1, q2 = qd(m1), qd(m2)
            if x["kind"] == "A":
                min_margin = min(min_margin, abs(m1 - Decimal("0.5")))
            if x["kind"] == "B":
                min_margin = min(min_margin, abs(m2 - Decimal("0.5")))
            st = dict(isA=int(round(qd(m3[0]))), isB=int(round(qd(m3[1]))),
                      isC=int(round(qd(m3[2]))), blk=int(round(qd(m3[3]) * 1024)),
                      f1=int(q1 >= Decimal("0.5")), f2=int(q2 >= Decimal("0.5")))
            check(st["isA"] == ind(x, "A") and st["blk"] == x["blk"], "copy head")
            states.append(st)
        # --- layer 2: head 4 (target read), head 5 (state copy for A/B rows)
        keys4 = set()
        outs = []
        for z in states:
            sc4, sc5 = [], []
            for zz in states:
                if z["isC"]:
                    d2 = (zz["blk"] - z["blk"]) ** 2
                    sc4.append(zz["isA"] * (L * zz["f1"] - 4 * L * d2)
                               + zz["isC"] * (L / 2 - 4 * L * d2) - 2 * L * zz["isB"])
                    sc5.append(Decimal(0))
                else:
                    sc4.append(Decimal(0))
                    diff = sum((z[k] - zz[k]) ** 2 for k in ("isA", "isB", "isC", "blk", "f1", "f2"))
                    sc5.append(-L * diff)
            for zz in states:
                keys4.add((zz["isA"], zz["isA"] * zz["f1"], zz["isA"] * zz["blk"],
                           zz["isA"] * zz["blk"] ** 2, zz["isC"], zz["isC"] * zz["blk"],
                           zz["isC"] * zz["blk"] ** 2, zz["isB"]))
            m4 = softmean(sc4, [[zz["isA"] * zz["f1"]] for zz in states])[0]
            m5 = softmean(sc5, [[zz["f1"], zz["f2"]] for zz in states])
            if z["isC"]:
                min_margin = min(min_margin, abs(m4 - Decimal("0.5")))
                outs.append(qd(m4) >= Decimal("0.5"))
            elif z["isA"]:
                outs.append(qd(m5[0]) >= Decimal("0.5"))
            else:
                outs.append(qd(m5[1]) >= Decimal("0.5"))
        truth = match3_truth([row["s"] for row in rows], M)
        check(outs == truth, f"solver wrong on trial {trial}")
        check(len(keys4) <= 3 * T + 1, "too many layer-2 keys")
        total_rows += N
        log(f"    trial {trial}: T={T} n={n} R={R} N={N} planted={planted} "
            f"positives={sum(truth)} distinct head-4 keys={len(keys4)} <= 3T+1  OK")
    log(f"    all {total_rows} row outputs equal brute-force Match3 mod N^4; "
        f"min |mean-1/2| = {float(min_margin):.3e}")


# ---------------------------------------------------------------- T6
def is_prime(p):
    if p < 2:
        return False
    i = 2
    while i * i <= p:
        if p % i == 0:
            return False
        i += 1
    return True


def element_of_order(P, k):
    for h in range(2, P):
        g = pow(h, (P - 1) // k, P)
        if all(pow(g, k // f, P) != 1 for f in range(2, k + 1) if k % f == 0 and is_prime(f)):
            return g
    raise ValueError


def decimal_rank(rowsM, tol):
    A = [[Decimal(v) for v in r] for r in rowsM]
    rank = 0
    ncols = len(A[0])
    for c in range(ncols):
        piv = max(range(rank, len(A)), key=lambda i: abs(A[i][c]), default=None)
        if piv is None or abs(A[piv][c]) < tol:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        for i in range(len(A)):
            if i != rank and A[i][c] != 0:
                f = A[i][c] / A[rank][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[rank])]
        rank += 1
        if rank == len(A):
            break
    return rank


def test_ntt_barrier():
    log("T6  Proposition 3: genuine-softmax NTT in the public-target cell model")
    rng = random.Random(5)
    for n, P in [(4, 17), (8, 97), (16, 97), (32, 193)]:
        L2 = 2 * n
        check(is_prime(P) and (P - 1) % L2 == 0 and P > n, "prime choice")
        g = element_of_order(P, L2)
        ginv = pow(g, P - 2, P)
        inv2n = pow(L2, P - 2, P)
        cells_bits = 2 * math.ceil(math.log2(P))
        for trial in range(25):
            X = [rng.randint(0, 1) for _ in range(n)]
            Y = [rng.randint(0, 1) for _ in range(n)]
            A = [sum(X[i] * pow(g, i * z, P) for i in range(n)) % P for z in range(L2)]
            B = [sum(Y[j] * pow(g, j * z, P) for j in range(n)) % P for z in range(L2)]
            u = [(A[z] * B[z]) % P for z in range(L2)]  # worker value numerators
            for t in range(L2 - 1):
                w = [pow(ginv, t * z, P) for z in range(L2)]  # positive integer weights
                check(all(1 <= x < P for x in w), "weights positive")
                Dt = sum(w)
                mean = Fraction(sum(wz * uz for wz, uz in zip(w, u)), P * Dt)
                s = math.ceil(math.log2(2 * P * Dt)) + 1
                S = 2 ** s
                q = q_grid(mean, S)
                Nt = round(q * P * Dt)
                count = (Nt * inv2n) % P
                truth = sum(X[i] * Y[t - i] for i in range(n) if 0 <= t - i < n)
                check(count == truth, f"NTT softmax count wrong n={n} t={t}")
        # rank of the score matrix ln(w(t,z))
        getcontext().prec = 60
        Mx = [[Decimal(pow(ginv, t * z, P)).ln() for z in range(L2)] for t in range(L2 - 1)]
        rk = decimal_rank(Mx, Decimal(10) ** -30)
        getcontext().prec = 80
        log(f"    n={n} P={P}: all counts exact on 25 random (X,Y) x {L2-1} targets; "
            f"cell bits={cells_bits}, grid bits<={s}; rank ln-score matrix={rk} of {L2-1} rows  OK")


# ---------------------------------------------------------------- T7
def poly_from_roots(roots, P):
    c = [1]
    for b in roots:
        nc = [0] * (len(c) + 1)
        for i, a in enumerate(c):
            nc[i] = (nc[i] - b * a) % P
            nc[i + 1] = (nc[i + 1] + a) % P
        c = nc
    return c  # low to high, monic


def solve_mod(Amat, bvec, P):
    n = len(Amat)
    M = [row[:] + [bv] for row, bv in zip(Amat, bvec)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] % P)
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], P - 2, P)
        M[c] = [(v * inv) % P for v in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % P for a, b in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def test_reed_solomon():
    log("T7  Proposition 4: joint first-layer answers can determine the inputs")
    rng = random.Random(9)
    P = 1000003
    for trial in range(20):
        n = rng.randint(3, 12)
        Bset = rng.sample(range(P), n)
        queries = rng.sample(range(P), n)
        answers = []
        for q in queries:  # Bob's b-bit answer at query q: prod_{b in B} (q - b) mod P
            a = 1
            for b in Bset:
                a = (a * (q - b)) % P
            answers.append(a)
        # decode: unknown lower coefficients c_0..c_{n-1} of the monic polynomial
        Amat = [[pow(q, i, P) for i in range(n)] for q in queries]
        bvec = [(a - pow(q, n, P)) % P for a, q in zip(answers, queries)]
        coeffs = solve_mod(Amat, bvec, P) + [1]
        check(coeffs == poly_from_roots(Bset, P), "RS decode")
    log(f"    20 random sets: n answers of {math.ceil(math.log2(P))} bits at n distinct "
        f"query points recover Bob's set exactly  OK")


def main():
    test_tags()
    test_face_broadcast()
    test_face_count()
    test_fourier()
    test_rank_T_solver()
    test_ntt_barrier()
    test_reed_solomon()
    log("ALL A4 TESTS PASSED")
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "tests.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")


if __name__ == "__main__":
    main()
