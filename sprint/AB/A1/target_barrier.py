#!/usr/bin/env python3
"""Exact checks of Theorem A (sparse-lookup collapse) in REPORT.md.

Usage:  python3 -B sprint/AB/A1/target_barrier.py          (about a minute)

A generic evaluator of work/PosFree.lean is implemented below:
    score h u v   = sum_a <u,Q h a> <v,K h a>            (at most |F| terms)
    coord i h o   = q_R( sum_j e^{score} <X_j,V h o> / sum_j e^{score} )
    raw i o       = sum_h coord i h o ,   step i = act(raw i),  out = read
with the outputGrid primitive q_R(t) = floor(t R^192)/R^192 at R = 4, computed
EXACTLY (no floating point; see class Grid).  Two networks are built as
explicit Q/K/V matrices and compared with brute-force all-output Match3
(reuse policy: row i answers 1 iff x_i+x_j+x_k = 0 mod M for some j,k):

 * NET_P: the paired-cells cube of sprint/paired_cells.md with a public list
   C0 of r target values; exhaustive over all inputs and all t in C0.
 * NET_H: any input whose solution triples all meet a public set T of r
   residues; tested on random planted inputs with duplicates, reuse triples
   and decoy symbols placed symmetrically around lookup points.

Both have depth 2, |F| = O(r), |H| = O(r), integer Q/K/V entries and integer
logits, so W = |F| p |H| D = O(r^2 p) with p = O(log N) (REPORT.md, Thm A).
"""
import itertools
import random
import sys
from fractions import Fraction

R = 4
GRID = R ** 192          # q_R has resolution 1/GRID = 2^-384
G = 512                  # every logit is a multiple of G
# e^512 > 2^738, from e > 2.718 and an integer comparison
assert 2718 ** 512 > 2 ** 738 * 1000 ** 512
XBITS = 738              # x = e^-G < 2^-XBITS


class Grid:
    """Exact outputGrid head.

    Logits are multiples of G: s_j = smax - G k_j, k_j >= 0 integers.  With
    x = e^-G < 2^-738 and per-level sums A_k (values) and B_k (counts),
        mean >= g/GRID  iff  P_g(x) = sum_k x^k (GRID A_k - g B_k) >= 0.
    If sum_k |coef| < 2^738 then sign P_g(x) = sign of the first nonzero
    coefficient (the tail is below x^(k0+1) sum|coef| < x^k0), and P_g = 0
    iff all coefficients vanish.  P_g decreases in g, so
    floor(GRID * mean) = max{ g : P_g(x) >= 0 } is decided exactly.
    """

    @staticmethod
    def sign(levels, g):
        coef = [GRID * A - g * B for (A, B) in levels]
        assert sum(abs(c) for c in coef) < 2 ** XBITS
        for c in coef:
            if c:
                return 1 if c > 0 else -1
        return 0

    @staticmethod
    def head(scores, values):
        smax = max(scores)
        depth = {}
        for s, v in zip(scores, values):
            assert isinstance(s, int) and (smax - s) % G == 0
            k = (smax - s) // G
            A, B = depth.get(k, (0, 0))
            depth[k] = (A + v, B + 1)
        levels = [depth[k] for k in sorted(depth)]
        A0, B0 = levels[0]
        f = (GRID * A0) // B0
        lo, hi = f - 2, f + 2
        assert Grid.sign(levels, lo) >= 0 and Grid.sign(levels, hi) < 0
        g = lo
        while Grid.sign(levels, g + 1) >= 0:
            g += 1
        return Fraction(g, GRID)


WORDS = None   # when a set, collects every number TraceWords.Uses must contain


def note(*xs):
    if WORDS is not None:
        WORDS.update(Fraction(x) for x in xs)


def nearest(x):
    """Nearest integer to a Fraction (ties up)."""
    x = Fraction(x)
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def dot(u, vec):
    return sum(c * u[f] for f, c in vec.items())


class Block:
    """Q[h], K[h]: lists of linear forms (dict feature->int), paired termwise;
    V[h]: dict output feature -> linear form; act: row -> row."""

    def __init__(self, F, Q, K, V, act):
        assert set(Q) == set(K) and all(len(Q[h]) == len(K[h]) <= len(F) for h in Q)
        self.F, self.Q, self.K, self.V, self.act = F, Q, K, V, act

    def score(self, h, u, v):
        return sum(dot(u, q) * dot(v, k) for q, k in zip(self.Q[h], self.K[h]))

    def audit(self, X):
        """Matrix entries (all |F|^2 per form) and projections of every row."""
        forms = [f for h in self.Q for f in self.Q[h] + self.K[h]] + \
                [f for h in self.V for f in self.V[h].values()]
        note(0, *[c for f in forms for c in f.values()])
        for x in X:
            note(*x.values())
            note(*[dot(x, f) for f in forms])

    def step(self, X):
        if WORDS is not None:
            self.audit(X)
        out = []
        for u in X:
            raw = {f: Fraction(0) for f in self.F}
            for h in self.Q:
                sc = [self.score(h, u, v) for v in X]
                note(*sc)
                for o, vec in self.V[h].items():
                    c = Grid.head(sc, [dot(v, vec) for v in X])
                    note(c)
                    raw[o] += c
            note(*raw.values())
            st = self.act(raw)
            assert set(st) <= set(self.F)
            out.append({f: st.get(f, 0) for f in self.F})
        return out


def run(F, embed, blocks, read, xs):
    assert all(set(embed(x)) <= set(F) for x in xs)
    X = [{f: embed(x).get(f, 0) for f in F} for x in xs]
    for B in blocks:
        X = B.step(X)
    for x in X:
        note(*x.values())
    return [read(z) for z in X]


def match3(xs, M):
    vals = set(xs)
    return [1 if any(((-x - y) % M) in vals for y in vals) else 0 for x in xs]


def e(f, c=1):
    return {f: c}


# ---------------------------------------------------------------- NET_P ----
TYPES = ["A1", "A0", "B1", "B0", "T", "P"]


def paired_family(N):
    n = (N - 1) // 2
    K = 10 * N
    return n, K, N ** 4, (N - 2 * n - 1 == 1)


def paired_symbols(N, X, Y, t):
    n, K, M, pad = paired_family(N)
    xs = [K + i if X[i] else 7 * K + i for i in range(n)]
    xs += [3 * K + j if Y[j] else 10 * K + j for j in range(n)]
    xs.append((-4 * K - t) % M)
    if pad:
        xs.append(13 * K)
    assert len(xs) == N
    return xs


def net_P(N, C0, partner=True, cut=0):
    n, K, M, pad = paired_family(N)
    r = len(C0)
    F = (["one"] + ["t" + T for T in TYPES] + ["idx", "idx2", "bit", "isA", "isB", "tt", "own"]
         + ["pb%d" % c for c in range(r)] + ["tpos%d" % c for c in range(r)]
         + ["flag%d" % c for c in range(r)])

    def embed(sym):
        if K <= sym < K + n:
            typ, idx, bit = "A1", sym - K, 1
        elif 7 * K <= sym < 7 * K + n:
            typ, idx, bit = "A0", sym - 7 * K, 0
        elif 3 * K <= sym < 3 * K + n:
            typ, idx, bit = "B1", sym - 3 * K, 1
        elif 10 * K <= sym < 10 * K + n:
            typ, idx, bit = "B0", sym - 10 * K, 0
        elif sym == 13 * K:
            typ, idx, bit = "P", 0, 0
        else:
            typ, idx, bit = "T", (-sym - 4 * K) % M, 0
        return {"one": 1, "t" + typ: 1, "idx": idx, "idx2": idx * idx, "bit": bit,
                "isA": int(typ in ("A1", "A0")), "isB": int(typ in ("B1", "B0"))}

    # copy score  G(2 idx_u idx_v - idx_v^2 + <type_u,type_v>): peak at own row
    copyQ = [e("idx", 2 * G), e("one", -G)] + [e("t" + T, G) for T in TYPES]
    copyK = [e("idx"), e("idx2")] + [e("t" + T) for T in TYPES]
    Q1 = {"copy": copyQ, "tread": [e("one", G)]}
    K1 = {"copy": copyK, "tread": [e("tT")]}
    V1 = {"copy": dict([("t" + T, e("t" + T)) for T in TYPES] + [("idx", e("idx")), ("bit", e("bit"))]),
          "tread": {"tt": e("idx")}}
    for c, tp in enumerate(C0):
        # u = tp - idx_u ; score G(2 u idx_v - idx_v^2 + [partner side])
        pg = G if partner else 0
        Q1["look%d" % c] = [{"one": 2 * G * tp, "idx": -2 * G}, e("one", -G), e("isA", pg), e("isB", pg)]
        K1["look%d" % c] = [e("idx"), e("idx2"), e("isB"), e("isA")]
        V1["look%d" % c] = {"pb%d" % c: e("bit")}

    def act1(raw):
        oh = [nearest(raw["t" + T]) for T in TYPES]
        assert sorted(oh) == [0] * 5 + [1]
        typ = TYPES[oh.index(1)]
        idx, tt = nearest(raw["idx"]), nearest(raw["tt"])
        z = {"one": 1, "t" + typ: 1, "idx": idx, "idx2": idx * idx}
        flags = [0] * r
        if typ in ("A1", "B1"):
            for c, tp in enumerate(C0):
                flags[c] = int(0 <= tp - idx < n and nearest(raw["pb%d" % c]) == 1)
            if tt in C0:
                z["own"] = flags[C0.index(tt)]
        if typ == "T":
            z["tpos%d" % C0.index(idx)] = 1
        for c in range(r):
            z["flag%d" % c] = flags[c]
        return z

    Q2 = {"copy": copyQ, "or": []}
    K2 = {"copy": copyK, "or": []}
    V2 = {"copy": dict([("t" + T, e("t" + T)) for T in TYPES] + [("own", e("own"))]
                       + [("tpos%d" % c, e("tpos%d" % c)) for c in range(r)]),
          "or": {"flag%d" % c: e("flag%d" % c) for c in range(r)}}

    def act2(raw):
        z = {"t" + T: nearest(raw["t" + T]) for T in TYPES}
        z["own"] = nearest(raw["own"])
        for c in range(r):
            z["tpos%d" % c] = nearest(raw["tpos%d" % c])
            z["flag%d" % c] = int(raw["flag%d" % c] > cut)
        return z

    def read(z):
        if z["tT"] == 1:
            c = [z["tpos%d" % c] for c in range(r)].index(1)
            return z["flag%d" % c]
        return z["own"]

    blocks = [Block(F, Q1, K1, V1, act1), Block(F, Q2, K2, V2, act2)]
    H = max(len(Q1), len(Q2))
    return F, embed, blocks, read, H


def check_P(N, C0, quiet=False, **kw):
    n, K, M, pad = paired_family(N)
    F, embed, blocks, read, H = net_P(N, list(C0), **kw)
    cnt = 0
    for X in itertools.product([0, 1], repeat=n):
        for Y in itertools.product([0, 1], repeat=n):
            for t in C0:
                xs = paired_symbols(N, X, Y, t)
                want = match3(xs, M)
                assert want[2 * n] == int(any(X[i] and Y[t - i] for i in range(n) if 0 <= t - i < n))
                got = run(F, embed, blocks, read, xs)
                if got != want:
                    if not quiet:
                        print("NET_P MISMATCH", N, C0, X, Y, t, got, want)
                    return False
                cnt += 1
    print(f"NET_P N={N:2d} C0={list(C0)}: {cnt} inputs, all {N} rows correct;"
          f" |F|={len(F)} |H|={H} D=2")
    return True


# ---------------------------------------------------------------- NET_H ----
def net_H(N, M, T, tiebreak=True, use_or=True):
    r = len(T)
    F = (["one", "a", "a2", "cy", "own"] + ["w%d" % c for c in range(r)] + ["pi%d" % c for c in range(r)]
         + ["lk%d" % c for c in range(r)] + ["pr%d" % c for c in range(r)] + ["flag%d" % c for c in range(r)])

    def embed(a):
        z = {"one": 1, "a": a, "a2": a * a}
        for c, tau in enumerate(T):
            z["w%d" % c] = (-tau - a) % M
            z["pi%d" % c] = int(a == tau)
        return z

    # copy: G(4M a y - 2M y^2) peaks exactly at y = a (present: own row)
    copyQ, copyK = [e("a", 4 * M * G), e("one", -2 * M * G)], [e("a"), e("a2")]
    Q1, K1 = {"copy": copyQ}, {"copy": copyK}
    V1 = {"copy": dict([("cy", e("a"))] + [("pi%d" % c, e("pi%d" % c)) for c in range(r)])}
    for c, tau in enumerate(T):
        # lookup of w: G((4M w + 1) y - 2M y^2): nearest symbol to w, ties -> larger y
        Q1["lk%d" % c] = [{"w%d" % c: 4 * M * G, "one": G if tiebreak else 0}, e("one", -2 * M * G)]
        K1["lk%d" % c] = [e("a"), e("a2")]
        V1["lk%d" % c] = {"lk%d" % c: e("a")}
        Q1["pr%d" % c] = [e("one", (4 * M * tau + 1) * G), e("one", -2 * M * G)]
        K1["pr%d" % c] = [e("a"), e("a2")]
        V1["pr%d" % c] = {"pr%d" % c: e("a")}

    def act1(raw):
        a = nearest(raw["cy"])
        z = {"one": 1, "a": a, "a2": a * a}
        own = 0
        for c, tau in enumerate(T):
            z["pi%d" % c] = nearest(raw["pi%d" % c])
            flag = int(nearest(raw["lk%d" % c]) == (-tau - a) % M)
            pres = int(nearest(raw["pr%d" % c]) == tau)
            z["flag%d" % c] = flag
            own |= flag & pres
        z["own"] = own
        return z

    Q2 = {"copy": copyQ, "or": [] if use_or else copyQ}
    K2 = {"copy": copyK, "or": [] if use_or else copyK}
    V2 = {"copy": dict([("own", e("own"))] + [("pi%d" % c, e("pi%d" % c)) for c in range(r)]),
          "or": {"flag%d" % c: e("flag%d" % c) for c in range(r)}}

    def act2(raw):
        z = {"own": nearest(raw["own"])}
        for c in range(r):
            z["pi%d" % c] = nearest(raw["pi%d" % c])
            z["flag%d" % c] = int(raw["flag%d" % c] > 0)
        return z

    def read(z):
        for c in range(r):
            if z["pi%d" % c] == 1:
                return z["flag%d" % c]
        return z["own"]

    blocks = [Block(F, Q1, K1, V1, act1), Block(F, Q2, K2, V2, act2)]
    H = max(len(Q1), len(Q2))
    return F, embed, blocks, read, H


def hits(xs, M, T):
    """True iff every solution triple (values, reuse allowed) meets T."""
    S = set(xs)
    Ts = set(T)
    for a in S:
        for b in S:
            c = (-a - b) % M
            if c in S and not ({a, b, c} & Ts):
                return False
    return True


def planted(N, M, T, rng):
    while True:
        xs = []
        for _ in range(rng.randint(0, 3)):
            tau = rng.choice(T)
            kind = rng.random()
            if kind < 0.55:
                a = rng.randrange(M)
                xs += [a, (-tau - a) % M]
            elif kind < 0.7 and M % 2 == 1:
                xs.append((-tau) * pow(2, -1, M) % M)  # 2a + tau = 0
            elif kind < 0.85:
                xs.append((-2 * tau) % M)              # a + 2 tau = 0
            else:
                a = rng.randrange(M)                   # decoys around w = -tau-a
                w, d = (-tau - a) % M, rng.randint(1, 3)
                xs += [a, (w - d) % M, (w + d) % M]
            if rng.random() < 0.75:
                xs.append(tau)
        while len(xs) < N:
            if xs and rng.random() < 0.3:
                xs.append(rng.choice(xs))              # duplicates
            else:
                xs.append(rng.randrange(M))
        xs = xs[:N]
        rng.shuffle(xs)
        if hits(xs, M, T):
            return xs


def check_H(N, r, trials, rng, quiet=False, **kw):
    M = N ** 4
    pos = 0
    for _ in range(trials):
        T = rng.sample(range(M), r)
        F, embed, blocks, read, H = net_H(N, M, T, **kw)
        xs = planted(N, M, T, rng)
        want = match3(xs, M)
        got = run(F, embed, blocks, read, xs)
        pos += sum(want)
        if got != want:
            if not quiet:
                print("NET_H MISMATCH", N, T, xs, got, want)
            return False
    print(f"NET_H N={N:2d} r={r}: {trials} planted inputs, all rows correct"
          f" ({pos} positive rows); |F|={len(F)} |H|={H} D=2")
    return True


def degree_top(n):
    """Top multilinear coefficient of OR_i X_i Y_i on 2n variables."""
    m = 2 * n
    full = (1 << m) - 1
    top = 0
    for z in range(1 << m):
        f = int(any((z >> i) & (z >> (n + i)) & 1 for i in range(n)))
        top += (-1) ** bin(full ^ z).count("1") * f
    return top


if __name__ == "__main__":
    ok = True
    for N, C0s in [(7, [(2,), (0,), (4,), (1, 3), (0, 2, 4)]),
                   (8, [(2,), (0, 4)]),
                   (9, [(3,), (0, 3, 6), (1, 2, 5, 6)]),
                   (11, [(4,), (1, 7)])]:
        for C0 in C0s:
            ok &= check_P(N, C0)
    # TraceWords audit: every number Uses must contain, over a whole family
    for label, test in [("NET_P N=11 C0=(1,7), all inputs", lambda: check_P(11, (1, 7), True)),
                        ("NET_H N=9 r=2, 200 planted inputs",
                         lambda: check_H(9, 2, 200, random.Random(7), True))]:
        WORDS = set()
        good = test()
        ints = sum(1 for w in WORDS if w.denominator == 1)
        big = max(abs(w) for w in WORDS)
        print(f"words {label}: |S| = {len(WORDS)} ({ints} integers, max |w| = {big}),"
              f" so p = {len(WORDS).bit_length()} bits suffice")
        ok &= good
    WORDS = None
    rng = random.Random(20261214)
    for N, r, trials in [(5, 1, 300), (6, 2, 300), (7, 1, 300), (7, 3, 200), (9, 2, 200)]:
        ok &= check_H(N, r, trials, rng)
    for n in range(1, 6):
        top = degree_top(n)
        ok &= (top != 0)
        print(f"n={n}: top coefficient of OR_i X_iY_i is {top:+d}  (degree 2n)")
    # mutants: each broken variant must be caught by the same tests
    mutants = [
        ("NET_P without partner-side score term", lambda: check_P(9, (3,), True, partner=False)),
        ("NET_P with majority cut 1/2 instead of OR", lambda: check_P(9, (3,), True, cut=Fraction(1, 2))),
        ("NET_H lookup without tie-break", lambda: check_H(7, 1, 300, random.Random(1), True, tiebreak=False)),
        ("NET_H target reads own flag only (no OR)", lambda: check_H(7, 1, 300, random.Random(2), True, use_or=False)),
    ]
    for name, test in mutants:
        caught = not test()
        ok &= caught
        print(f"mutant caught: {caught}  ({name})")
    print("ALL OK" if ok else "FAILURES")
    sys.exit(0 if ok else 1)
