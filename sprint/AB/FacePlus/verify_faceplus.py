#!/usr/bin/env python3
"""Small exact checks for sprint/AB/FacePlus/REPORT.md (pure Python, no packages).

A   The construction of Geometry/face.md, step by step: kernel c, face S,
    H_y(A), minimal A_y, eq. (4), at most r rows per group, byColumn copies.
    Final product must equal [y cap S subseteq z]; degrees checked.
A2  Short-column refinement (completion only for |y| < m-d), row subfamily,
    and negative controls (non-minimal A, count failure, long columns).
B   Dense row class + shattering + face (Theorem 1).
C   Pattern inversion through shattered monomials (Theorem 2).
D   Product terms have completion rank <= |D|+1 on DISJ (Theorem 3); face run.
E   Arithmetic: constants of face.md Sec. 4, shattering sizes, equality
    matrices inside DISJ.
"""
import itertools
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction

# ---------------------------------------------------------------- fields
class GF:
    def __init__(self, p):
        self.p, self.name, self.zero, self.one = p, f"F{p}", 0, 1
    def c(self, a): return a % self.p
    def add(self, a, b): return (a + b) % self.p
    def sub(self, a, b): return (a - b) % self.p
    def mul(self, a, b): return (a * b) % self.p
    def neg(self, a): return (-a) % self.p
    def inv(self, a):
        if a % self.p == 0:
            raise ZeroDivisionError
        return pow(a, self.p - 2, self.p)
    def iz(self, a): return a % self.p == 0
    def rand(self, rng): return rng.randrange(self.p)
    def randnz(self, rng): return rng.randrange(1, self.p)

class QQ:
    name, zero, one = "Q", Fraction(0), Fraction(1)
    def c(self, a): return Fraction(a)
    def add(self, a, b): return a + b
    def sub(self, a, b): return a - b
    def mul(self, a, b): return a * b
    def neg(self, a): return -a
    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError
        return 1 / Fraction(a)
    def iz(self, a): return a == 0
    def rand(self, rng): return Fraction(rng.randint(-4, 4))
    def randnz(self, rng):
        v = 0
        while v == 0:
            v = rng.randint(-4, 4)
        return Fraction(v)

def dot(K, a, b):
    s = K.zero
    for x, y in zip(a, b):
        if not K.iz(x) and not K.iz(y):
            s = K.add(s, K.mul(x, y))
    return s

# ---------------------------------------------------------- linear algebra
def rref(K, rows, ncols):
    A = [list(r) for r in rows]
    piv, ri, nr = [], 0, len(A)
    for col in range(ncols):
        if ri == nr:
            break
        pr = next((i for i in range(ri, nr) if not K.iz(A[i][col])), None)
        if pr is None:
            continue
        A[ri], A[pr] = A[pr], A[ri]
        iv = K.inv(A[ri][col])
        A[ri] = [K.mul(iv, x) for x in A[ri]]
        R = A[ri]
        for i in range(nr):
            if i != ri:
                f = A[i][col]
                if not K.iz(f):
                    A[i] = [K.sub(x, K.mul(f, y)) for x, y in zip(A[i], R)]
        piv.append(col)
        ri += 1
    return A[:ri], piv

def nullspace(K, rows, ncols):
    R, piv = rref(K, rows, ncols)
    ps, basis = set(piv), []
    for fc in range(ncols):
        if fc in ps:
            continue
        v = [K.zero] * ncols
        v[fc] = K.one
        for i, pc in enumerate(piv):
            v[pc] = K.neg(R[i][fc])
        basis.append(v)
    return basis

def rank(K, rows):
    if not rows:
        return 0
    return len(rref(K, rows, len(rows[0]))[1])

class IncBasis:
    """Greedy independent subset, rows kept fully reduced."""
    def __init__(self, K):
        self.K, self.rows, self.idx = K, [], []
    def add(self, v, tag):
        K, w = self.K, list(v)
        for pc, row in self.rows:
            f = w[pc]
            if not K.iz(f):
                w = [K.sub(a, K.mul(f, b)) for a, b in zip(w, row)]
        pc = next((i for i, a in enumerate(w) if not K.iz(a)), None)
        if pc is None:
            return False
        iv = K.inv(w[pc])
        w = [K.mul(iv, a) for a in w]
        new = []
        for p, row in self.rows:
            f = row[pc]
            if not K.iz(f):
                row = [K.sub(a, K.mul(f, b)) for a, b in zip(row, w)]
            new.append((p, row))
        new.append((pc, w))
        self.rows = new
        self.idx.append(tag)
        return True

def solve_in_span(K, vecs, w):
    k = len(vecs)
    rows = [[vecs[j][i] for j in range(k)] + [w[i]] for i in range(len(w))]
    R, piv = rref(K, rows, k + 1)
    if k in piv:
        return None
    lam = [K.zero] * k
    for i, pc in enumerate(piv):
        lam[pc] = R[i][k]
    return lam

# ------------------------------------------------------------------- sets
def subsets(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & mask

def supersets_within(t, S):
    for s in subsets(S & ~t):
        yield s | t

def slice_rows(n, m):
    return [X for X in range(1 << n) if X.bit_count() == m]

def tail(n, k):
    """sum_{i<k} C(n,i)"""
    return sum(math.comb(n, i) for i in range(max(k, 0)))

# ------------------------------------------------------------- reporting
RESULTS = []
def report(name, ok, info=""):
    RESULTS.append((name, ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ""))
    sys.stdout.flush()

# ------------------------------------------------------ the face pipeline
def face_pipeline(K, n, m, d, rows, u, Mf, U, V, rng, short=False,
                  force_full_A=False):
    """Geometry/face.md Secs. 1-3 on rows (m-sets, complemented coordinates).

    u[X] is the completion vector, Mf(X,y) the matrix (zero unless y <= X),
    (U,V) a sparse factorization of Mf on rows x all y in [0,2^n).
    short=True: long columns (|y cap S| >= m-d) are served by one trivial
    copy, so the completion is used only on short columns.
    """
    res = {}
    r = len(u[rows[0]])
    smallT = [T for T in range(1 << n) if T.bit_count() < m - d]
    res["eqs"], res["unknowns"] = r * len(smallT), len(rows)
    eqs = []
    for T in smallT:
        inc = [(X & T) == T for X in rows]
        for j in range(r):
            eqs.append([u[X][j] if i else K.zero for X, i in zip(rows, inc)])
    basis = nullspace(K, eqs, len(rows))
    res["kernel"] = len(basis)
    if not basis:
        res["ok"] = False
        return res
    c = [K.zero] * len(rows)
    for vec in basis:
        co = K.randnz(rng)
        c = [K.add(a, K.mul(co, b)) for a, b in zip(c, vec)]
    if all(K.iz(a) for a in c):
        c = basis[0]
    cX = dict(zip(rows, c))
    supp = [X for X in rows if not K.iz(cX[X])]
    ok_cancel = True
    for T in smallT:
        acc = [K.zero] * r
        for X in supp:
            if (X & T) == T:
                acc = [K.add(a, K.mul(cX[X], b)) for a, b in zip(acc, u[X])]
        if any(not K.iz(a) for a in acc):
            ok_cancel = False
    res["cancel"] = ok_cancel
    S = rng.choice(supp)
    subS = list(subsets(S))
    above = {A: [X for X in supp if (X & A) == A] for A in subS}
    H = {}
    for t in subS:
        for A in supersets_within(t, S):
            acc = K.zero
            for X in above[A]:
                acc = K.add(acc, K.mul(cX[X], Mf(X, t)))
            H[(t, A)] = acc
    hs_ok = small_ok = True
    for t in subS:
        if short and t.bit_count() >= m - d:
            continue
        if K.iz(H[(t, S)]) or H[(t, S)] != K.mul(cX[S], Mf(S, t)):
            hs_ok = False
        for A in supersets_within(t, S):
            if A.bit_count() < m - d and not K.iz(H[(t, A)]):
                small_ok = False
    res["H_S"], res["H_small"] = hs_ok, small_ok
    Ach, minA_ok = {}, True
    for t in subS:
        if short and t.bit_count() >= m - d:
            continue
        if force_full_A:
            Ach[t] = S
            continue
        cands = [A for A in supersets_within(t, S) if not K.iz(H[(t, A)])]
        if not cands:
            minA_ok = False
            continue
        A = min(cands, key=lambda A: (A.bit_count(), A))
        if A.bit_count() < m - d:
            minA_ok = False
        Ach[t] = A
    res["minA"] = minA_ok
    Q = sum(math.comb(m, i) for i in range(d + 1))
    copies = sorted(set(Ach.values()))
    res["copies"], res["Q"] = len(copies), Q
    sgn = lambda A, z: K.one if (A & ~z).bit_count() % 2 == 0 else K.neg(K.one)
    eq4 = True
    for t, A in Ach.items():
        for z in subS:
            lhs = K.zero
            for X in supp:
                if (X & A) == (z & A):
                    lhs = K.add(lhs, K.mul(cX[X], Mf(X, t)))
            rhs = K.mul(sgn(A, z), H[(t, A)]) if (t & ~z) == 0 else K.zero
            if lhs != rhs:
                eq4 = False
    res["eq4"] = eq4
    Unew = {z: {} for z in subS}
    group_ok, maxB = True, 0
    for A in copies:
        assigned = [t for t, AA in Ach.items() if AA == A]
        cache = {}
        for z in subS:
            g = z & A
            if g not in cache:
                G = [X for X in rows if (X & A) == g]
                w = [K.zero] * r
                for X in G:
                    if not K.iz(cX[X]):
                        w = [K.add(a, K.mul(cX[X], b)) for a, b in zip(w, u[X])]
                ib = IncBasis(K)
                for X in G:
                    if len(ib.idx) == r:
                        break
                    ib.add(u[X], X)
                B = ib.idx
                lam = solve_in_span(K, [u[X] for X in B], w)
                if lam is None:
                    group_ok, lam = False, [K.zero] * len(B)
                maxB = max(maxB, len(B))
                for t in assigned:
                    lhs = K.zero
                    for X in G:
                        if not K.iz(cX[X]):
                            lhs = K.add(lhs, K.mul(cX[X], Mf(X, t)))
                    rhs = K.zero
                    for X, l in zip(B, lam):
                        rhs = K.add(rhs, K.mul(l, Mf(X, t)))
                    if lhs != rhs:
                        group_ok = False
                cache[g] = (B, lam)
            B, lam = cache[g]
            s = sgn(A, z)
            for X, l in zip(B, lam):
                co = K.mul(s, l)
                if K.iz(co):
                    continue
                for lab, val in U[X].items():
                    key = (A, lab)
                    Unew[z][key] = K.add(Unew[z].get(key, K.zero), K.mul(co, val))
    res["group"], res["rows_per_group"] = group_ok, maxB
    Vnew = {}
    for y in range(1 << n):
        t = y & S
        if t in Ach:
            A = Ach[t]
            hinv = K.inv(H[(t, A)])
            Vnew[y] = {(A, lab): K.mul(hinv, val) for lab, val in V[t].items()
                       if not K.iz(val)}
        else:
            Vnew[y] = {("long", t): K.one}
    if short:
        for z in subS:
            for t2 in subsets(z):
                if t2.bit_count() >= m - d:
                    Unew[z][("long", t2)] = K.one
    for z in subS:
        Unew[z] = {k: v for k, v in Unew[z].items() if not K.iz(v)}
    final = True
    for z in subS:
        Uz = Unew[z]
        for y in range(1 << n):
            Vy = Vnew[y]
            s = K.zero
            small, big = (Uz, Vy) if len(Uz) <= len(Vy) else (Vy, Uz)
            for k, v in small.items():
                if k in big:
                    s = K.add(s, K.mul(v, big[k]))
            target = K.one if ((y & S) & ~z) == 0 else K.zero
            if s != target:
                final = False
    res["final"] = final
    a = max(len(U[X]) for X in rows)
    b = max(len(V[y]) for y in range(1 << n))
    res["a"], res["b"] = a, b
    res["rowdeg"] = max(len(Unew[z]) for z in subS)
    res["coldeg"] = max(len(Vnew[y]) for y in range(1 << n))
    res["rowbound"] = r * a * Q + (Q if short else 0)
    res["deg"] = (res["rowdeg"] <= res["rowbound"] and res["coldeg"] <= max(b, 1)
                  and maxB <= r and len(copies) <= Q)
    res["ok"] = all(res[k] for k in ("cancel", "H_S", "H_small", "minA", "eq4",
                                     "group", "final", "deg"))
    return res

def fmt(res):
    keys = ["eqs", "unknowns", "kernel", "copies", "Q", "rows_per_group", "a",
            "b", "rowdeg", "rowbound", "coldeg"]
    bad = [k for k in ("cancel", "H_S", "H_small", "minA", "eq4", "group",
                       "final", "deg") if k in res and not res[k]]
    s = " ".join(f"{k}={res[k]}" for k in keys if k in res)
    return s + (f" failed={bad}" if bad else "")

# ------------------------------------------------------- factorizations
def fact_rowid(K, n, rows, Mf):
    U = {X: {("r", X): K.one} for X in rows}
    V = {y: {} for y in range(1 << n)}
    for X in rows:
        for y in subsets(X):
            val = Mf(X, y)
            if not K.iz(val):
                V[y][("r", X)] = val
    return U, V

def fact_colid(K, n, rows, Mf):
    U = {}
    for X in rows:
        U[X] = {}
        for y in subsets(X):
            val = Mf(X, y)
            if not K.iz(val):
                U[X][("c", y)] = val
    V = {y: {("c", y): K.one} for y in range(1 << n)}
    return U, V

def fact_kron(K, n, rows, u, v):
    """[y<=X]<u_X,v_y> = sum_{j,I} u_X[j][I<=X^c] * (-1)^|I| v_y[j][I<=y]."""
    full, r = (1 << n) - 1, len(u[rows[0]])
    U, V = {}, {}
    for X in rows:
        U[X] = {(j, I): u[X][j] for I in subsets(full & ~X) for j in range(r)
                if not K.iz(u[X][j])}
    for y in range(1 << n):
        dd = {}
        for I in subsets(y):
            sg = K.one if I.bit_count() % 2 == 0 else K.neg(K.one)
            for j in range(r):
                if not K.iz(v[y][j]):
                    dd[(j, I)] = K.mul(sg, v[y][j])
        V[y] = dd
    return U, V

def check_fact(K, n, rows, Mf, U, V):
    for X in rows:
        UX = U[X]
        for y in range(1 << n):
            Vy, s = V[y], K.zero
            small, big = (UX, Vy) if len(UX) <= len(Vy) else (Vy, UX)
            for k, val in small.items():
                if k in big:
                    s = K.add(s, K.mul(val, big[k]))
            if s != Mf(X, y):
                return False
    return True

# ------------------------------------------------------------- weights
GAMMAS = {"F2": None, "F3": ([0, 1], [0, 1]), "F5": ([0, 1, 2], [0, 1, 3]),
          "F7": ([0, 1, 2, 4], [0, 1, 2, 4]), "Q": ([1, 2, 3], [1, 2, 3]),
          "F101": ([1, 2, 3], [1, 2, 3]), "F10007": ([1, 2, 3], [1, 2, 3])}

def make_weight(K, n, rows, family, r, rng):
    """Rank-r completion u,v that is nonzero on all inclusion pairs y <= X."""
    allY = range(1 << n)
    if family == "pos":
        u = {X: [Fraction(rng.randint(1, 4)) for _ in range(r)] for X in rows}
        v = {y: [Fraction(rng.randint(1, 4)) for _ in range(r)] for y in allY}
    elif family == "generic":
        for _ in range(500):
            u = {X: [K.rand(rng) for _ in range(r)] for X in rows}
            v = {y: [K.rand(rng) for _ in range(r)] for y in allY}
            if all(not K.iz(dot(K, u[X], v[y])) for X in rows for y in subsets(X)):
                break
        else:
            raise RuntimeError("generic weight not found")
    else:  # mixed: alpha beta (1 + gamma delta) + hidden terms vanishing on support
        gam = GAMMAS[K.name] if r >= 2 else None
        J = r - (2 if gam else 1)
        ks = [rng.randrange(n) for _ in range(J)]
        u, v = {}, {}
        for X in rows:
            al = K.randnz(rng)
            vec = [al] + ([K.mul(al, K.c(rng.choice(gam[0])))] if gam else [])
            vec += [K.zero if (X >> k) & 1 else K.rand(rng) for k in ks]
            u[X] = vec
        for y in allY:
            be = K.randnz(rng)
            vec = [be] + ([K.mul(be, K.c(rng.choice(gam[1])))] if gam else [])
            vec += [K.rand(rng) if (y >> k) & 1 else K.zero for k in ks]
            v[y] = vec
    for X in rows:
        for y in subsets(X):
            assert not K.iz(dot(K, u[X], v[y])), "weight vanishes on support"
    return u, v

# ================================================================= Part A
def part_A():
    print("\n=== Part A: the construction of Geometry/face.md, exactly ===")
    rng = random.Random(20261214)
    cases = [(6, 3, 1, 2), (7, 3, 1, 4), (7, 4, 2, 4), (8, 4, 2, 7),
             (8, 5, 2, 1), (9, 5, 2, 2)]
    fields = [QQ(), GF(2), GF(3), GF(5), GF(7), GF(101), GF(10007)]
    for (n, m, d, r) in cases:
        rows = slice_rows(n, m)
        assert r * tail(n, m - d) < math.comb(n, m)
        for K in fields:
            fams = ["mixed"]
            if K.name == "Q":
                fams = ["pos", "mixed"] if n <= 8 else ["pos"]
            if K.name == "F10007":
                fams = ["generic", "mixed"]
            for fam in fams:
                u, v = make_weight(K, n, rows, fam, r, rng)
                Mtab = {}
                for X in rows:
                    for y in subsets(X):
                        Mtab[(X, y)] = dot(K, u[X], v[y])
                Mf = lambda X, y, T=Mtab, K=K: T.get((X, y), K.zero)
                facts = ["rowid", "colid"] + (["kron"] if n <= 7 else [])
                if K.name == "Q" and n >= 8:
                    facts = ["colid"]
                for fa in facts:
                    if fa == "rowid":
                        U, V = fact_rowid(K, n, rows, Mf)
                    elif fa == "colid":
                        U, V = fact_colid(K, n, rows, Mf)
                    else:
                        U, V = fact_kron(K, n, rows, u, v)
                    okf = check_fact(K, n, rows, Mf, U, V)
                    res = face_pipeline(K, n, m, d, rows, u, Mf, U, V, rng)
                    report(f"A n={n} m={m} d={d} r={r} {K.name} {fam} {fa}",
                           okf and res["ok"], fmt(res))

# ================================================================ Part A2
def part_A2():
    print("\n=== Part A2: short columns, subfamily, negative controls ===")
    rng = random.Random(7)
    n, m, d, r = 8, 4, 2, 4
    rows = slice_rows(n, m)
    for K in [QQ(), GF(3), GF(10007)]:
        u, v = make_weight(K, n, rows, "mixed", r, rng)
        Mtab = {}
        for X in rows:
            for y in subsets(X):
                Mtab[(X, y)] = (dot(K, u[X], v[y]) if y.bit_count() < m - d
                                else K.rand(rng))
        Mf = lambda X, y, T=Mtab, K=K: T.get((X, y), K.zero)
        U, V = fact_colid(K, n, rows, Mf)
        res = face_pipeline(K, n, m, d, rows, u, Mf, U, V, rng, short=True)
        report(f"A2 short-column mode, long entries arbitrary, {K.name}",
               res["ok"], fmt(res))
        res2 = face_pipeline(K, n, m, d, rows, u, Mf, U, V, rng, short=False)
        report(f"A2 negative control: plain face.md on same matrix fails, {K.name}",
               not res2.get("ok", False), fmt(res2))
    # subfamily of rows
    for K in [GF(7), QQ()]:
        sub = sorted(rng.sample(rows, 50))
        assert r * tail(n, m - d) < len(sub)
        u, v = make_weight(K, n, sub, "mixed", r, rng)
        Mtab = {(X, y): dot(K, u[X], v[y]) for X in sub for y in subsets(X)}
        Mf = lambda X, y, T=Mtab, K=K: T.get((X, y), K.zero)
        U, V = fact_rowid(K, n, sub, Mf)
        res = face_pipeline(K, n, m, d, sub, u, Mf, U, V, rng)
        report(f"A2 row subfamily |rows|=50 of 70, {K.name}", res["ok"], fmt(res))
    # negative control: non-minimal A breaks eq. (4)
    K = QQ()
    n, m, d, r = 7, 4, 2, 4
    rows = slice_rows(n, m)
    u, v = make_weight(K, n, rows, "pos", r, rng)
    Mtab = {(X, y): dot(K, u[X], v[y]) for X in rows for y in subsets(X)}
    Mf = lambda X, y: Mtab.get((X, y), K.zero)
    U, V = fact_colid(K, n, rows, Mf)
    res = face_pipeline(K, n, m, d, rows, u, Mf, U, V, rng, force_full_A=True)
    report("A2 negative control: A=S instead of minimal A breaks eq. (4)",
           not res["eq4"], fmt(res))
    # sharper count (char 0 or > m): only |T| = m-d-1 equations are independent
    K = GF(10007)
    n, m, d = 6, 3, 1
    rows = slice_rows(n, m)
    for r, expect in ((3, True), (4, False)):
        u, v = make_weight(K, n, rows, "generic", r, rng)
        Mtab = {(X, y): dot(K, u[X], v[y]) for X in rows for y in subsets(X)}
        Mf = lambda X, y, T=Mtab: T.get((X, y), K.zero)
        U, V = fact_colid(K, n, rows, Mf)
        res = face_pipeline(K, n, m, d, rows, u, Mf, U, V, rng)
        top = r * math.comb(n, m - d - 1)
        if expect:
            report(f"A2 sharper count: r*sum_(i<m-d)C(n,i)={r * tail(n, m - d)} >= "
                   f"C(n,m)={math.comb(n, m)} but r*C(n,m-d-1)={top} < C(n,m): "
                   "construction still succeeds", res["ok"], fmt(res))
        else:
            report(f"A2 negative control: r*C(n,m-d-1)={top} >= C(n,m) gives no "
                   "kernel (generic)", res["kernel"] == 0, fmt(res))

# ================================================================= Part B
def part_B():
    print("\n=== Part B: dense row class + shattering + face (Theorem 1) ===")
    rng = random.Random(99)
    K = QQ()
    n, T, r = 10, 6, 2
    N = 1 << n
    color = [rng.randrange(T) for _ in range(N)]
    ux = {x: [Fraction(rng.randint(1, 4)) for _ in range(r)] for x in range(N)}
    vk = {(k, y): [Fraction(rng.randint(1, 4)) for _ in range(r)]
          for k in range(T) for y in range(N)}
    Z = lambda x, y: dot(K, ux[x], vk[(color[x], y)])
    sizes = Counter(color)
    ks = max(range(T), key=lambda k: sizes[k])
    cls = [x for x in range(N) if color[x] == ks]
    mSS = max(mm for mm in range(n + 1) if len(cls) > tail(n, mm))
    best = None
    for S in sorted(range(N), key=lambda s: -s.bit_count()):
        if len({x & S for x in cls}) == (1 << S.bit_count()):
            best = S
            break
    n2 = best.bit_count()
    report("B largest class shatters a set at least the Sauer-Shelah size",
           n2 >= mSS, f"|class|={len(cls)} guaranteed={mSS} found={n2}")
    sp = [i for i in range(n) if (best >> i) & 1]
    spread = lambda w: sum(((w >> j) & 1) << sp[j] for j in range(n2))
    rho = {}
    for xp in range(1 << n2):
        xs = spread(xp)
        rho[xp] = next(x for x in cls if (x & best) == xs)
    kap = {yp: spread(yp) for yp in range(1 << n2)}
    ok = True
    for xp in range(1 << n2):
        for yp in range(1 << n2):
            if ((rho[xp] & kap[yp]) == 0) != ((xp & yp) == 0):
                ok = False
    report("B sub-instance is a copy of R_{n'} (rows in the class, columns 0 off S)", ok)
    Wsub = [[Z(rho[xp], kap[yp]) for yp in range(1 << n2)] for xp in range(1 << n2)]
    rk_sub = rank(K, Wsub)
    xs_s = rng.sample(range(N), 40)
    ys_s = rng.sample(range(N), 40)
    rk_glob = rank(K, [[Z(x, y) for y in ys_s] for x in xs_s])
    report("B weight has rank <= r on the sub-instance, larger globally",
           rk_sub <= r < rk_glob, f"rank_sub={rk_sub} rank_40x40_global={rk_glob}")
    full2 = (1 << n2) - 1
    choice = None
    for mm in range(n2 // 2, n2 + 1):
        ds = [dd for dd in range(1, mm) if r * tail(n2, mm - dd) < math.comb(n2, mm)]
        if ds:
            choice = (mm, min(ds))
            break
    m, d = choice
    rows = slice_rows(n2, m)
    uF = {X: ux[rho[full2 & ~X]] for X in rows}
    Mtab = {}
    okc = True
    for X in rows:
        for y in subsets(X):
            val = Z(rho[full2 & ~X], kap[y])
            Mtab[(X, y)] = val
            if val != dot(K, uF[X], vk[(ks, kap[y])]) or val == 0:
                okc = False
    Mf = lambda X, y: Mtab.get((X, y), K.zero)
    U, V = fact_colid(K, n2, rows, Mf)
    res = face_pipeline(K, n2, m, d, rows, uF, Mf, U, V, rng)
    report(f"B face.md on the sub-instance n'={n2} m={m} d={d}", okc and res["ok"],
           fmt(res))

# ================================================================= Part C
def shattered(P, L):
    return [A for A in range(1 << L)
            if len({p & A for p in P}) == (1 << A.bit_count())]

def mono_cols(K, P, sets):
    return {A: [K.one if (p & A) == A else K.zero for p in P] for A in sets}

def part_C():
    print("\n=== Part C: pattern inversion via shattered monomials (Theorem 2) ===")
    rng = random.Random(5)
    ok, cnt = True, 0
    for trial in range(300):
        L = rng.randint(1, 7)
        P = sorted(set(rng.randrange(1 << L) for _ in range(rng.randint(1, 1 << L))))
        Sh = shattered(P, L)
        if len(Sh) < len(P):
            ok = False
        for K in (QQ(), GF(2), GF(3)):
            cols = mono_cols(K, P, Sh)
            M = [[cols[A][i] for A in Sh] for i in range(len(P))]
            if rank(K, M) != len(P):
                ok = False
        cnt += 1
    report("C lemma: shattered monomials span all functions on P (Q, F2, F3)",
           ok, f"{cnt} random set systems; also |Sh(P)| >= |P|")
    for (K, kind) in [(QQ(), "random"), (GF(10007), "random"),
                      (QQ(), "overlap1"), (GF(10007), "overlap1")]:
        n = 5
        N = 1 << n
        if kind == "random":
            L = 5
            f, g = [], []
            for l in range(L):
                Kl = rng.choice([2, 3, 4])
                f.append([None if rng.random() < .2 else rng.randrange(Kl) for _ in range(N)])
                g.append([None if rng.random() < .2 else rng.randrange(Kl) for _ in range(N)])
        else:
            L = n + 1
            h = [rng.randrange(4) for _ in range(N)]
            f = [[h[x] if x.bit_count() == l else None for x in range(N)] for l in range(L)]
            g = [[h[(y * 7 + l) % N] for y in range(N)] for l in range(L)]
        for _ in range(1000):
            if K.name == "Q":
                w0 = Fraction(1)
                w = [[Fraction(rng.randint(1, 5)) for _ in range(4)] for _ in range(L)]
            else:
                w0 = K.rand(rng)
                w = [[K.rand(rng) for _ in range(4)] for _ in range(L)]
            val, good = {}, True
            for x in range(N):
                for y in range(N):
                    if x & y:
                        continue
                    s, z = 0, w0
                    for l in range(L):
                        if f[l][x] is not None and f[l][x] == g[l][y]:
                            s |= 1 << l
                            z = K.add(z, w[l][f[l][x]])
                    if K.iz(z):
                        good = False
                    if (x, s) in val and val[(x, s)][1] != z:
                        good = False
                    val[(x, s)] = (y, z)
            if good:
                break
        Pset = sorted({s for (x, s) in val})
        Sh = shattered(Pset, L)
        cols = mono_cols(K, Pset, Sh)
        ib = IncBasis(K)
        for A in Sh:
            if len(ib.idx) == len(Pset):
                break
            ib.add(cols[A], A)
        basisA = ib.idx
        Mon = [[cols[A][i] for A in basisA] for i in range(len(Pset))]
        pidx = {p: i for i, p in enumerate(Pset)}
        aug = [row[:] for row in Mon]
        for x in range(N):
            for i, p in enumerate(Pset):
                aug[i].append(K.inv(val[(x, p)][1]) if (x, p) in val else K.zero)
        R, piv = rref(K, aug, len(Pset))
        inv_ok = piv == list(range(len(Pset)))
        cx = {x: [R[i][len(Pset) + x] for i in range(len(Pset))] for x in range(N)}
        UP = {x: {} for x in range(N)}
        VP = {y: {} for y in range(N)}
        for ai, A in enumerate(basisA):
            ls = [l for l in range(L) if (A >> l) & 1]
            for x in range(N):
                if K.iz(cx[x][ai]):
                    continue
                labs = tuple(f[l][x] for l in ls)
                if None not in labs:
                    UP[x][(A, labs)] = cx[x][ai]
            for y in range(N):
                labs = tuple(g[l][y] for l in ls)
                if None not in labs:
                    VP[y][(A, labs)] = K.one
        def Zxy(x, y):
            s = 0
            for l in range(L):
                if f[l][x] is not None and f[l][x] == g[l][y]:
                    s |= 1 << l
            return val[(x, s)][1]
        U = {x: {("c", y): Zxy(x, y) for y in range(N) if x & y == 0} for x in range(N)}
        V = {y: {("c", y): K.one} for y in range(N)}
        U2 = {x: {(l1, l2): K.mul(a1, a2) for l1, a1 in U[x].items()
                  for l2, a2 in UP[x].items()} for x in range(N)}
        V2 = {y: {(l1, l2): K.mul(b1, b2) for l1, b1 in V[y].items()
                  for l2, b2 in VP[y].items()} for y in range(N)}
        good_R = True
        for x in range(N):
            for y in range(N):
                s = K.zero
                for k, a_ in U2[x].items():
                    if k in V2[y]:
                        s = K.add(s, K.mul(a_, V2[y][k]))
                if s != (K.one if x & y == 0 else K.zero):
                    good_R = False
        a = max(len(U[x]) for x in range(N))
        b = max(len(V[y]) for y in range(N))
        degP = max(max(len(UP[x]) for x in range(N)), max(len(VP[y]) for y in range(N)))
        ra = max(len(U2[x]) for x in range(N))
        rb = max(len(V2[y]) for y in range(N))
        vc = max(A.bit_count() for A in Sh)
        ss = sum(math.comb(L, i) for i in range(vc + 1))
        extra = ""
        if kind == "overlap1":
            extra = f" |P|<=L+1={L + 1}"
        ok_all = (good and inv_ok and good_R and len(basisA) == len(Pset)
                  and degP <= len(Pset) and ra <= len(Pset) * a
                  and rb <= len(Pset) * b and len(Pset) <= ss
                  and (kind != "overlap1" or len(Pset) <= L + 1))
        report(f"C pipeline {kind} L={L} over {K.name}: (R.Z) * Phi = R_n exactly",
               ok_all, f"|P|={len(Pset)} 2^L={1 << L} VC={vc} SauerShelah={ss} "
               f"a={a} b={b} out=({ra},{rb}){extra}")
    # overlap example at larger n, only the pattern count
    n = 8
    N = 1 << n
    L = n + 1
    h = [rng.randrange(16) for _ in range(N)]
    P = set()
    for x in range(N):
        for y in subsets((N - 1) & ~x):
            s = 0
            if h[x] == h[(y * 5 + x.bit_count()) % N]:
                s = 1 << x.bit_count()
            P.add(s)
    report("C overlap-1 family n=8, L=9: number of DISJ patterns <= L+1",
           len(P) <= L + 1, f"|P|={len(P)} vs 2^L={1 << L}")

# ================================================================ Part C2
def pattern_inverse(K, N, L, f, g, Fval):
    """Factorization (UP,VP) of Phi with Phi(x,y) = 1/F(x, sigma(x,y)) on DISJ,
    built from |P| shattered monomials (Theorem 2)."""
    def sig(x, y):
        s = 0
        for l in range(L):
            if f[l][x] is not None and f[l][x] == g[l][y]:
                s |= 1 << l
        return s
    Px = {x: {sig(x, y) for y in subsets((N - 1) & ~x)} for x in range(N)}
    Pset = sorted(set().union(*Px.values()))
    Sh = shattered(Pset, L)
    cols = mono_cols(K, Pset, Sh)
    ib = IncBasis(K)
    for A in Sh:
        if len(ib.idx) == len(Pset):
            break
        ib.add(cols[A], A)
    basisA = ib.idx
    aug = [[cols[A][i] for A in basisA] for i in range(len(Pset))]
    for x in range(N):
        for i, p in enumerate(Pset):
            aug[i].append(K.inv(Fval(x, p)) if p in Px[x] else K.zero)
    R, piv = rref(K, aug, len(Pset))
    ok = piv == list(range(len(Pset))) and len(basisA) == len(Pset)
    UP = {x: {} for x in range(N)}
    VP = {y: {} for y in range(N)}
    for ai, A in enumerate(basisA):
        ls = [l for l in range(L) if (A >> l) & 1]
        for x in range(N):
            co = R[ai][len(Pset) + x]
            labs = tuple(f[l][x] for l in ls)
            if not K.iz(co) and None not in labs:
                UP[x][(A, labs)] = co
        for y in range(N):
            labs = tuple(g[l][y] for l in ls)
            if None not in labs:
                VP[y][(A, labs)] = K.one
    return UP, VP, len(Pset), ok, sig

def hadamard(K, U, V, UP, VP):
    U2 = {x: {(l1, l2): K.mul(a1, a2) for l1, a1 in U[x].items()
              for l2, a2 in UP[x].items()} for x in U}
    V2 = {y: {(l1, l2): K.mul(b1, b2) for l1, b1 in V[y].items()
              for l2, b2 in VP[y].items()} for y in V}
    return U2, V2

def part_C2():
    print("\n=== Part C2: multiplier composition (Cor. 2.4): divide by F(sigma), then face ===")
    rng = random.Random(11)
    for K in (QQ(), GF(10007)):
        n, m, d, r, L = 7, 3, 1, 2, 3
        N, full = 1 << n, (1 << n) - 1
        f, g = [], []
        for l in range(L):
            Kl = rng.choice([2, 3])
            f.append([None if rng.random() < .2 else rng.randrange(Kl) for _ in range(N)])
            g.append([None if rng.random() < .2 else rng.randrange(Kl) for _ in range(N)])
        w = [[K.c(rng.randint(1, 4)) for _ in range(3)] for _ in range(L)]
        def Fval(x, s, w=w, f=f, K=K):
            z = K.one
            for l in range(L):
                if (s >> l) & 1:
                    z = K.add(z, w[l][f[l][x]])
            return z
        uW = {x: [K.c(rng.randint(1, 4)) for _ in range(r)] for x in range(N)}
        vW = {y: [K.c(rng.randint(1, 4)) for _ in range(r)] for y in range(N)}
        UP, VP, nP, okinv, sig = pattern_inverse(K, N, L, f, g, Fval)
        Zxy = lambda x, y: K.mul(dot(K, uW[x], vW[y]), Fval(x, sig(x, y)))
        U = {x: {("c", y): Zxy(x, y) for y in subsets(full & ~x)} for x in range(N)}
        V = {y: {("c", y): K.one} for y in range(N)}
        a = max(len(U[x]) for x in U)
        b = max(len(V[y]) for y in V)
        U2, V2 = hadamard(K, U, V, UP, VP)
        good = True
        for x in range(N):
            for y in range(N):
                s_ = K.zero
                for k, a_ in V2[y].items():
                    if k in U2[x]:
                        s_ = K.add(s_, K.mul(U2[x][k], a_))
                want = dot(K, uW[x], vW[y]) if x & y == 0 else K.zero
                if s_ != want:
                    good = False
        a2 = max(len(U2[x]) for x in U2)
        b2 = max(len(V2[y]) for y in V2)
        rows = slice_rows(n, m)
        U3 = {X: U2[full & ~X] for X in rows}
        V3 = {y: V2[y] for y in range(N)}
        uF = {X: uW[full & ~X] for X in rows}
        Mf = lambda X, y: dot(K, uW[full & ~X], vW[y]) if (y & ~X) == 0 else K.zero
        okf = check_fact(K, n, rows, Mf, U3, V3)
        res = face_pipeline(K, n, m, d, rows, uF, Mf, U3, V3, rng)
        report(f"C2 R.(W.F(sigma)) * Phi = R.W, then face.md -> R_{m}, {K.name}",
               okinv and good and okf and res["ok"] and a2 <= nP * a and b2 <= nP * b,
               f"|P|={nP} (a,b)=({a},{b}) after division=({a2},{b2}); " + fmt(res))

# ================================================================= Part D
def rank1_factor(K, c):
    """c[x][y] rank<=1 2x2 -> (alpha, beta) or None if c==0."""
    for i in range(2):
        for j in range(2):
            if not K.iz(c[i][j]):
                al = [c[x][j] for x in range(2)]
                iv = K.inv(c[i][j])
                be = [K.mul(c[i][y], iv) for y in range(2)]
                return al, be
    return None

def product_completion(K, tables, n):
    """tables[i] = (t00, t10, t01) values of beta_i at (x_i,y_i).
    Returns (D, uvec, vvec) functions with <u(x),v(y)> = prod beta on DISJ,
    length |D|+1, or None if the term vanishes on DISJ."""
    D = [i for i in range(n) if K.iz(tables[i][0]) and not K.iz(tables[i][1])
         and not K.iz(tables[i][2])]
    al, be = {}, {}
    for i in range(n):
        if i in D:
            continue
        t00, t10, t01 = tables[i]
        t11 = K.mul(K.mul(t10, t01), K.inv(t00)) if not K.iz(t00) else K.zero
        f = rank1_factor(K, [[t00, t01], [t10, t11]])
        if f is None:
            return None
        al[i], be[i] = f
    Dm = sum(1 << i for i in D)
    nD = len(D)
    def uvec(x):
        a = K.one
        for i in al:
            a = K.mul(a, al[i][(x >> i) & 1])
        for i in D:
            a = K.mul(a, tables[i][1] if (x >> i) & 1 else tables[i][2])
        j = (x & Dm).bit_count()
        return [a if k == j else K.zero for k in range(nD + 1)]
    def vvec(y):
        b = K.one
        for i in be:
            b = K.mul(b, be[i][(y >> i) & 1])
        k = nD - (y & Dm).bit_count()
        return [b if kk == k else K.zero for kk in range(nD + 1)]
    return D, uvec, vvec

def product_value(K, tables, x, y):
    v = K.one
    for i, (t00, t10, t01) in enumerate(tables):
        xi, yi = (x >> i) & 1, (y >> i) & 1
        v = K.mul(v, t00 if (xi, yi) == (0, 0) else (t10 if xi else t01))
    return v

def part_D():
    print("\n=== Part D: product terms are thin on DISJ (Theorem 3) ===")
    rng = random.Random(3)
    K = QQ()
    ok, maxgap = True, 0
    for trial in range(80):
        n = rng.randint(1, 5)
        tables = []
        for i in range(n):
            kind = rng.random()
            if kind < .4:
                tables.append((K.zero, K.c(rng.randint(1, 3)), K.c(rng.randint(1, 3))))
            elif kind < .55:
                z = rng.choice([(0, rng.randint(1, 3)), (rng.randint(1, 3), 0), (0, 0)])
                tables.append((K.zero, K.c(z[0]), K.c(z[1])))
            else:
                tables.append(tuple(K.c(rng.randint(-2, 3)) for _ in range(3)))
        out = product_completion(K, tables, n)
        N = 1 << n
        if out is None:
            if any(not K.iz(product_value(K, tables, x, y)) for x in range(N)
                   for y in range(N) if x & y == 0):
                ok = False
            continue
        D, uvec, vvec = out
        W = [[dot(K, uvec(x), vvec(y)) for y in range(N)] for x in range(N)]
        for x in range(N):
            for y in range(N):
                if x & y == 0 and W[x][y] != product_value(K, tables, x, y):
                    ok = False
        rk = rank(K, W)
        if rk > len(D) + 1:
            ok = False
        maxgap = max(maxgap, len(D))
    report("D lemma: every product term agrees on DISJ with rank <= |D|+1",
           ok, f"80 random terms, max |D| seen={maxgap}")
    ok = True
    for n in range(1, 8):
        chain = [(1 << i) - 1 for i in range(n + 1)]
        full = (1 << n) - 1
        for i, xi in enumerate(chain):
            for j, xj in enumerate(chain):
                yj = full & ~xj
                spec = (xi & yj) == 0
                if spec != (i <= j):
                    ok = False
                if spec and ((yj == full & ~xi) != (i == j)):
                    ok = False
    report("D prod_i(x_i+y_i) = [y = complement x] on DISJ: any completion has rank"
           " >= n+1 (triangular chain), and n+1 suffices", ok, "n=1..7")
    # face run on a sum of product terms of huge global rank
    K = GF(1000003)
    n, m, d = 10, 5, 3
    full = (1 << n) - 1
    terms = []
    terms.append([(K.c(rng.randint(1, 3)), K.c(rng.randint(1, 3)), K.c(rng.randint(1, 3)))
                  for _ in range(n)])
    for size in (10, 4, 2):
        D = rng.sample(range(n), size)
        t = []
        for i in range(n):
            if i in D:
                t.append((K.zero, K.c(rng.randint(1, 3)), K.c(rng.randint(1, 3))))
            else:
                t.append((K.c(rng.randint(1, 3)), K.c(rng.randint(0, 3)),
                          K.c(rng.randint(0, 3))))
        terms.append(t)
    comps = [product_completion(K, t, n) for t in terms]
    r = sum(len(cp[0]) + 1 for cp in comps)
    glob = sum(2 ** len(cp[0]) for cp in comps)
    assert r * tail(n, m - d) < math.comb(n, m), r
    uf = lambda x: [a for cp in comps for a in cp[1](x)]
    vf = lambda y: [b for cp in comps for b in cp[2](y)]
    rows = slice_rows(n, m)
    uF = {X: uf(full & ~X) for X in rows}
    vF = {y: vf(y) for y in range(1 << n)}
    Mtab, okc = {}, True
    for X in rows:
        x = full & ~X
        for y in subsets(X):
            z = K.zero
            for t in terms:
                z = K.add(z, product_value(K, t, x, y))
            if K.iz(z) or z != dot(K, uF[X], vF[y]):
                okc = False
            Mtab[(X, y)] = z
    Mf = lambda X, y: Mtab.get((X, y), K.zero)
    U, V = fact_colid(K, n, rows, Mf)
    t0 = time.time()
    res = face_pipeline(K, n, m, d, rows, uF, Mf, U, V, rng)
    report(f"D face.md on 1+3 product terms, |D|=(0,10,4,2), n={n} m={m} d={d}",
           okc and res["ok"],
           f"completion rank r={r} (Kronecker bound {glob}); " + fmt(res)
           + f"; {time.time() - t0:.1f}s")

# ================================================================= Part E
def part_E():
    print("\n=== Part E: arithmetic ===")
    ok = True
    for D in range(1, 25):
        m, d = 128 * D, D
        for n in (384 * D, 384 * D + 383):
            lhs = (2 ** D) * tail(n, m - d)
            if not lhs < math.comb(n, m):
                ok = False
        Qv = sum(math.comb(128 * D, i) for i in range(D + 1))
        if not (128 ** (127 * D) * Qv <= 129 ** (128 * D) <= 2 ** (898 * D)
                and Qv <= 2 ** (9 * D) and 2 ** (100 * D) <= 3 ** (64 * D)):
            ok = False
    report("E face.md Sec.4: (1) with r=2^D at n=384D and 384D+383, Q<=2^{9D}, "
           "129^{128D}<=2^{898D}, 2^{100D}<=3^{64D}", ok, "D=1..24")
    report("E 5(sqrt5-2) >= 1", 5 * (math.sqrt(5) - 2) >= 1,
           f"{5 * (math.sqrt(5) - 2):.4f}")
    g0 = (math.sqrt(5) - 2) * math.log2(3) / 2
    print(f"    gamma0 = (sqrt5-2) log2(3)/2 = {g0:.5f}")
    n = 3840
    rowsout = []
    pre = [0]
    for i in range(n + 1):
        pre.append(pre[-1] + math.comb(n, i))
    two_n = 2 ** n
    for k in (0, 960, 1920, 2880, 3456):
        T = 2 ** k
        mp = max(mm for mm in range(n + 1) if T * pre[mm] < two_n)
        rowsout.append(f"log2T={k}: m'={mp} (m'/n={mp / n:.3f}, floor(m'/384)={mp // 384})")
    report("E Theorem 1 shattering size m'(n=3840,T)", True, "; ".join(rowsout))
    # largest equality matrix inside DISJ, n=1,2 (brute force)
    res = []
    for n in (1, 2):
        N = 1 << n
        best = 0
        labs = range(N + 1)  # N = "none"
        for f in itertools.product(labs, repeat=N):
            for g in itertools.product(labs, repeat=N):
                cnt, okk = 0, True
                for x in range(N):
                    if f[x] == N:
                        continue
                    for y in range(N):
                        if g[y] == f[x]:
                            if x & y:
                                okk = False
                                break
                            cnt += 1
                    if not okk:
                        break
                if okk and cnt > best:
                    best = cnt
        res.append((n, best, 2 ** (1.5 * n)))
    report("E equality matrix inside DISJ has <= 2^{1.5n} ones (brute force n=1,2)",
           all(b <= c for _, b, c in res),
           "; ".join(f"n={a}: max={b} <= {c:.2f}, DISJ has {3 ** a}" for a, b, c in res))

def main():
    t0 = time.time()
    part_A()
    part_A2()
    part_B()
    part_C()
    part_C2()
    part_D()
    part_E()
    npass = sum(1 for _, o in RESULTS if o)
    print(f"\nSUMMARY: {npass}/{len(RESULTS)} checks passed in {time.time() - t0:.0f}s")
    return 0 if npass == len(RESULTS) else 1

if __name__ == "__main__":
    sys.exit(main())
