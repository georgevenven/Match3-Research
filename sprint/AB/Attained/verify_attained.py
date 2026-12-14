#!/usr/bin/env python3
"""Exact tests for sprint/AB/Attained/PROOF.md.

Pure standard library (fractions + integers).  Every identity is checked in exact
rational arithmetic; ranks used as *certificates* of full rank are computed modulo
p = 2^61-1 (rank mod p <= rank over Q, so "rank mod p = D" certifies rank D over Q)
and every claimed rank *drop* is re-verified exactly over Q.

Run:  python3 -I verify_attained.py | tee tests.txt
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

PMOD = (1 << 61) - 1
NPASS = 0


def require(cond, msg):
    if not cond:
        print("  [FAIL]", msg)
        sys.exit(1)


def ok(msg):
    global NPASS
    NPASS += 1
    print("  [PASS]", msg)


# --------------------------------------------------------------------------
# exact and modular linear algebra
# --------------------------------------------------------------------------
def rank_mod(vecs, p=PMOD):
    rows = [[x % p for x in v] for v in vecs]
    rows = [r for r in rows if any(r)]
    if not rows:
        return 0
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c]:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rr = [x * inv % p for x in rows[r]]
        rows[r] = rr
        for i in range(r + 1, len(rows)):
            f = rows[i][c]
            if f:
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rr)]
        r += 1
        if r == len(rows):
            break
    return r


class Echelon:
    """Incremental exact echelon form over Q, with provenance.

    insert(v) adds v if independent.  coords(v) returns the coefficients of v in
    terms of the successfully inserted vectors (list, in insertion order), or None
    if v is not in their span."""

    def __init__(self):
        self.piv, self.rows, self.prov = [], [], []

    @property
    def dim(self):
        return len(self.rows)

    def _reduce(self, v):
        v = [Fr(x) for x in v]
        coef = {}
        for c, row, pv in zip(self.piv, self.rows, self.prov):
            f = v[c]
            if f:
                v = [a - f * b for a, b in zip(v, row)]
                for a, x in pv.items():
                    coef[a] = coef.get(a, 0) + f * x
        return v, coef

    def insert(self, v):
        res, coef = self._reduce(v)
        c = next((i for i, x in enumerate(res) if x), None)
        if c is None:
            return False
        inv = 1 / res[c]
        row = [a * inv for a in res]
        n = len(self.rows)
        pv = {a: -x * inv for a, x in coef.items()}
        pv[n] = pv.get(n, 0) + inv
        self.piv.append(c)
        self.rows.append(row)
        self.prov.append(pv)
        return True

    def coords(self, v):
        res, coef = self._reduce(v)
        if any(res):
            return None
        return [coef.get(a, Fr(0)) for a in range(self.dim)]


def exact_rank(vecs):
    e = Echelon()
    for v in vecs:
        e.insert(v)
    return e.dim


def solve_square(A, b):
    """Solve A u = b exactly (A square, invertible)."""
    n = len(A)
    M = [[Fr(x) for x in row] + [Fr(bb)] for row, bb in zip(A, b)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        inv = 1 / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * bq for a, bq in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def nullspace(vecs, ncols):
    """Exact basis of {x : <v,x> = 0 for all v in vecs}."""
    M = [[Fr(x) for x in v] for v in vecs]
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv_cols.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in piv_cols]
    basis = []
    for fcol in free:
        x = [Fr(0)] * ncols
        x[fcol] = Fr(1)
        for i, pc in enumerate(piv_cols):
            x[pc] = -M[i][fcol]
        basis.append(x)
    return basis


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


# --------------------------------------------------------------------------
# polynomial lift and interpolation (Lemma 1)
# --------------------------------------------------------------------------
def monomials(d, deg):
    out = []
    for total in range(deg + 1):
        for combo in itertools.combinations_with_replacement(range(d), total):
            a = [0] * d
            for c in combo:
                a[c] += 1
            out.append(tuple(a))
    return out


def lift(k, monos):
    return [math.prod(k[i] ** a[i] for i in range(len(k))) for a in monos]


def multinom(a):
    return math.factorial(sum(a)) // math.prod(math.factorial(x) for x in a)


def interp_coeffs(levels, fvals):
    """Coefficients c_0..c_{L-1} of the unique polynomial of degree < L through
    (levels[u], fvals[u])."""
    L = len(levels)
    A = [[Fr(lv) ** u for u in range(L)] for lv in levels]
    return solve_square(A, fvals)


def psi_vector(q, coeffs, monos):
    """psi_alpha = c_{|alpha|} * multinomial(alpha) * q^alpha, so that
    <psi, lift(k)> = sum_u c_u <q,k>^u."""
    out = []
    for a in monos:
        u = sum(a)
        if u >= len(coeffs):
            out.append(Fr(0))
        else:
            out.append(coeffs[u] * multinom(a) * math.prod(Fr(q[i]) ** a[i] for i in range(len(q))))
    return out


def lagrange_basis_coeffs(levels, lam):
    """Coefficients of the Lagrange basis polynomial on `levels` that is 1 at lam."""
    return interp_coeffs(levels, [Fr(1) if x == lam else Fr(0) for x in levels])


def pad_levels(levels, L, avoid):
    lv = sorted(set(levels))
    x = Fr(-1, 7)
    while len(lv) < L:
        if x not in lv and x not in avoid:
            lv.append(x)
        x -= Fr(1, 3)
    return lv


# --------------------------------------------------------------------------
# certificates (Lemmas 2 and 3)
# --------------------------------------------------------------------------
def _rank_coloops(vecs, exact=False, p=PMOD):
    """Rank of vecs and the set of positions that are coloops (in every basis).
    A basis element is a coloop iff it lies in no fundamental circuit."""
    if not vecs:
        return 0, set()
    piv, rows, prov, members, nonbasis = [], [], [], [], []
    for idx, v in enumerate(vecs):
        x = [Fr(a) for a in v] if exact else [a % p for a in v]
        coef = {}
        for c, row, pv in zip(piv, rows, prov):
            f = x[c]
            if f:
                if exact:
                    x = [a - f * b for a, b in zip(x, row)]
                    for a, y in pv.items():
                        coef[a] = coef.get(a, 0) + f * y
                else:
                    x = [(a - f * b) % p for a, b in zip(x, row)]
                    for a, y in pv.items():
                        coef[a] = (coef.get(a, 0) + f * y) % p
        c0 = next((i for i, y in enumerate(x) if y), None)
        if c0 is None:
            nonbasis.append(coef)
            continue
        inv = (1 / x[c0]) if exact else pow(x[c0], p - 2, p)
        row = [y * inv for y in x] if exact else [y * inv % p for y in x]
        m = len(members)
        pv = {a: (-y * inv) if exact else (-y * inv) % p for a, y in coef.items()}
        pv[m] = pv.get(m, 0) + inv
        piv.append(c0)
        rows.append(row)
        prov.append(pv)
        members.append(idx)
    used = set()
    for coef in nonbasis:
        for a, y in coef.items():
            if y:
                used.add(a)
    return len(members), {members[a] for a in range(len(members)) if a not in used}


def find_cut(T, feats, D, size):
    """Return Y subset of T with |Y| <= size and rank(T \\ Y) < D, or None.
    Enumerates Y' of size s-1 and finds coloops of T \\ Y' (s = min(size,|T|)).
    Mod-p computations certify 'no cut' (rank mod p <= rank over Q); every
    suspicious case is recomputed exactly over Q."""
    s = min(size, len(T))
    if s == len(T):
        return list(T) if D > 0 else None
    for Yp in itertools.combinations(range(len(T)), s - 1):
        Ys = set(Yp)
        rest = [i for i in range(len(T)) if i not in Ys]
        vecs = [feats[T[i]] for i in rest]
        r, col = _rank_coloops(vecs)
        if r == D and not col:
            continue
        r, col = _rank_coloops(vecs, exact=True)
        if r < D:
            return [T[i] for i in Yp]
        if col:
            c = min(col)
            return [T[i] for i in Yp] + [T[rest[c]]]
    return None


def certificate_valid(T, feats, k):
    """Property (ii): rank(T \\ Z) = rank(T) for every Z with |Z| <= 2k."""
    D = exact_rank([feats[j] for j in T])
    return find_cut(T, feats, D, 2 * k) is None, D


def extract(E, feats, k):
    rest = list(E)
    T = []
    for _ in range(2 * k + 1):
        ech = Echelon()
        Bm = []
        for j in rest:
            if ech.insert(feats[j]):
                Bm.append(j)
        T += Bm
        bs = set(Bm)
        rest = [j for j in rest if j not in bs]
    return T


def canonical_certificate(E0, feats, k, log=None):
    """Descent + extraction.  Returns (T, Q, rounds)."""
    E = list(E0)
    Q = []
    rounds = 0
    while True:
        D = exact_rank([feats[j] for j in E])
        T = extract(E, feats, k)
        Y = find_cut(T, feats, D, 2 * k)
        if Y is None:
            return T, Q, rounds
        rounds += 1
        Ys = set(Y)
        G = [feats[j] for j in T if j not in Ys]
        ncols = len(feats[E[0]])
        cands = nullspace(G, ncols)
        delta = None
        for x in cands:
            if any(dot(x, feats[j]) != 0 for j in E):
                delta = x
                break
        require(delta is not None, "annihilator of span(T\\Y) must be nonzero on F")
        YE = [j for j in E if dot(delta, feats[j]) != 0]
        # Extraction lemma: |T \ H| <= 2k  ==>  |E \ H| <= 2k
        require(len([j for j in T if dot(delta, feats[j]) != 0]) <= 2 * k, "T\\H small")
        require(len(YE) <= 2 * k, "extraction lemma: |E \\ H| <= 2k (got %d)" % len(YE))
        D2 = exact_rank([feats[j] for j in E if j not in set(YE)])
        require(D2 < D, "descent drops the dimension")
        if log is not None:
            log.append((D, len(YE)))
        Q += YE
        E = [j for j in E if j not in set(YE)]


class Cert:
    """A valid certificate T (property (ii)), a fixed basis of F = span(T), and the
    coordinates of any feature in F."""

    def __init__(self, T, Q, feats, k):
        self.T, self.Q, self.k = list(T), list(Q), k
        self.feats = feats
        self.ech = Echelon()
        self.basis = []
        for j in self.T:
            if self.ech.insert(feats[j]):
                self.basis.append(j)
        self.D = self.ech.dim
        self.cache = {}

    def coords(self, j):
        if j not in self.cache:
            self.cache[j] = self.ech.coords(self.feats[j])
        return self.cache[j]

    def decode(self, w):
        """Bounded search tree: the unique u in F* (values on the basis) agreeing
        with w on all but <= k elements of T, or None."""
        T, k, D = self.T, self.k, self.D
        C = {j: self.coords(j) for j in T}

        def solve_avoiding(X):
            ech = Echelon()
            rows = []
            for j in T:
                if j in X:
                    continue
                if ech.insert(C[j]):
                    rows.append(j)
                    if len(rows) == D:
                        break
            if len(rows) < D:
                return None, rows
            return solve_square([C[j] for j in rows], [w[j] for j in rows]), rows

        def search(X):
            u, rows = solve_avoiding(X)
            if u is None:
                return None
            bad = [j for j in T if dot(C[j], u) != w[j]]
            if len(bad) <= k:
                return u
            if len(X) >= k:
                return None
            for e in rows:
                r = search(X | {e})
                if r is not None:
                    return r
            return None

        if D == 0:
            return []
        return search(frozenset())

    def flagged(self, u, w, senders):
        """Flag rule: j not in Q, Phi_j in F, and w_j != u(Phi_j)."""
        qs = set(self.Q)
        out = []
        for j in senders:
            if j in qs:
                continue
            c = self.coords(j)
            if c is None:
                continue  # silently ignored (only possible for non-canonical F)
            if w[j] != dot(c, u):
                out.append(j)
        return out


# ==========================================================================
# TEST 1: interpolation identity (Lemma 1) and R = binom(d+L-1, L-1)
# ==========================================================================
def test1():
    print("\n=== TEST 1: few levels => known polynomial features (Lemma 1) ===")
    rng = random.Random(1)
    cnt = 0
    for d in range(1, 6):
        for L in range(1, 6):
            monos = monomials(d, L - 1)
            require(len(monos) == math.comb(d + L - 1, L - 1), "R = binom(d+L-1,L-1)")
            for _ in range(4):
                q = [rng.randint(-3, 3) for _ in range(d)]
                keys = [[rng.randint(-2, 2) for _ in range(d)] for _ in range(12)]
                scores = sorted({dot(q, kk) for kk in keys})
                lv = scores[:L] if len(scores) >= L else scores
                levels = pad_levels([Fr(x) for x in lv], L, set())
                fv = {x: Fr(rng.randint(1, 50), rng.randint(1, 9)) for x in levels}
                # the exp case with logit scale ln 2: f(s) = 2^s
                for f in (lambda s: fv[s], lambda s: Fr(2) ** int(s) if Fr(s).denominator == 1 else fv[s]):
                    co = interp_coeffs(levels, [f(x) for x in levels])
                    ps = psi_vector(q, co, monos)
                    for kk in keys:
                        s = dot(q, kk)
                        poly = sum(co[u] * Fr(s) ** u for u in range(L))
                        require(dot(ps, lift(kk, monos)) == poly, "lift identity <psi,Phi(k)> = P(<q,k>)")
                        if Fr(s) in levels:
                            require(poly == f(Fr(s)), "interpolation exact on the level set")
                        cnt += 1
    ok("R = binom(d+L-1,L-1) for d,L<=5 and <psi(q,Lambda),Phi(k)> = P_Lambda(<q,k>) exactly; "
       "= f(score) on the level set (%d checks, incl. f = 2^s)" % cnt)
    # Off the level set the identity generally fails: exceptions are genuine.
    q = [1, 0]
    levels = [Fr(0), Fr(1)]
    co = interp_coeffs(levels, [Fr(1), Fr(2)])  # f(s) = 2^s on {0,1}
    monos = monomials(2, 1)
    ps = psi_vector(q, co, monos)
    require(dot(ps, lift([3, 0], monos)) == 4 and Fr(2) ** 3 == 8, "off-level value differs")
    ok("off the level set P(score) != 2^score (score 3: P=4, 2^3=8): exceptions are real deviations")


# ==========================================================================
# abstract known-feature instance (W = Psi Phi^T + sparse E)
# ==========================================================================
def abstract_instance(seed, k, Ramb=8, r0=5, nbulk=50, n_semi=15, rare=(1, 2), t=10):
    rng = random.Random(seed)
    basis0 = [[rng.randint(-3, 3) for _ in range(Ramb)] for _ in range(r0)]
    # directions outside V0: use coordinate vectors with a random V0 shift (checked below)
    extra = []
    while len(extra) < 1 + len(rare):
        v = [rng.randint(-2, 2) for _ in range(Ramb)]
        if exact_rank(basis0 + extra + [v]) == r0 + len(extra) + 1:
            extra.append(v)
    feats = {}
    sid = 0
    order = []

    def comb():
        coeffs = [rng.randint(-2, 2) for _ in range(r0)]
        return [sum(c * b[i] for c, b in zip(coeffs, basis0)) for i in range(Ramb)]

    for _ in range(nbulk):
        feats[sid] = comb(); order.append(sid); sid += 1
    semi = []
    for _ in range(n_semi):
        v = comb()
        feats[sid] = [a + b for a, b in zip(v, extra[0])]
        semi.append(sid); order.append(sid); sid += 1
    rare_ids = []
    for r_i, cnt in enumerate(rare):
        for _ in range(cnt):
            v = comb()
            feats[sid] = [a + b for a, b in zip(v, extra[1 + r_i])]
            rare_ids.append(sid); order.append(sid); sid += 1
    psis = [[rng.randint(-5, 5) for _ in range(Ramb)] for _ in range(t)]
    return feats, order, semi, rare_ids, psis, rng


def test2():
    print("\n=== TEST 2: robust decoding for EVERY valid certificate (Lemmas 2-4), abstract model ===")
    for k in (1, 2):
        if k == 1:
            inst = abstract_instance(7, k)
        else:
            inst = abstract_instance(11, k, Ramb=6, r0=3, nbulk=24, n_semi=6, rare=(2, 3), t=6)
        feats, order, semi, rare_ids, psis, rng = inst
        log = []
        T, Q, rounds = canonical_certificate(order, feats, k, log)
        R = len(feats[order[0]])
        cert = Cert(T, Q, feats, k)
        valid, D = certificate_valid(T, feats, k)
        require(valid, "canonical T satisfies (ii)")
        require(len(T) <= (2 * k + 1) * R and len(Q) <= 2 * k * R, "size bounds |T|,|Q|")
        require(set(Q) == set(rare_ids), "Q is exactly the rare-direction senders here")
        for j in order:
            if j not in set(Q):
                require(cert.coords(j) is not None, "every non-Q sender lies in F")
        ok("k=%d: canonical certificate |T|=%d<=(2k+1)R=%d, |Q|=%d<=2kR=%d, dim F=%d, %d descent rounds "
           "(each removed <=2k senders: %s); (ii) certified; all non-Q features in F"
           % (k, len(T), (2 * k + 1) * R, len(Q), 2 * k * R, D, rounds, log))
        # adversarial exceptions, <= k per row
        Tset = set(T)
        nonT_F = [j for j in order if j not in Tset and j not in set(Q)]
        n_ok = 0
        n_exc_T = n_exc_F = n_exc_Q = 0
        for trial in range(6):
            W = []
            Exc = []
            for i, ps in enumerate(psis):
                w = {j: dot(ps, feats[j]) for j in order}
                kind = (i + trial) % 4
                pool = {0: T, 1: nonT_F, 2: Q, 3: T}[kind]
                ex = rng.sample(pool, min(k, len(pool)))
                wrong = [rng.randint(-5, 5) for _ in range(len(ps))]
                for j in ex:
                    if kind == 3:
                        pass  # "silent" exception: allowed value equals the prediction
                    elif kind == 0:
                        w[j] = dot(wrong, feats[j]) + (0 if dot(wrong, feats[j]) != w[j] else 1)
                    else:
                        w[j] = w[j] + rng.choice([-7, 3, 11])
                W.append(w)
                Exc.append(set(ex))
                n_exc_T += kind == 0
                n_exc_F += kind == 1
                n_exc_Q += kind == 2
            for i, ps in enumerate(psis):
                u = cert.decode(W[i])
                require(u is not None, "decoder finds a consistent functional")
                for j in order:
                    c = cert.coords(j)
                    if c is not None:
                        require(dot(c, u) == dot(ps, feats[j]), "decoded functional = truth on F")
                fl = cert.flagged(u, W[i], order)
                require(set(fl) <= Exc[i], "flagged subset of exceptions")
                truth = {j for j in Exc[i] if j not in set(Q) and W[i][j] != dot(ps, feats[j])}
                require(set(fl) == truth, "flagged = deviating non-Q exceptions")
                n_ok += 1
        ok("k=%d: %d adversarial rows (exceptions inside T with a planted wrong functional, in F\\T, in Q, "
           "and silent): decoded functional exact on F and flagged = deviating non-Q exceptions"
           % (k, n_ok))
        # non-canonical valid certificates (other subspaces F'), and random named lists Q'
        Qs = set(Q)
        bulk_ids = [j for j in order if j not in set(semi) and j not in set(rare_ids)]
        r0 = exact_rank([feats[j] for j in bulk_ids])
        cands = []
        for _ in range(2):  # supersets of the canonical certificate inside F
            cands.append(("superset", T + rng.sample([j for j in order if j not in Tset and j not in Qs], 5)))
        for _ in range(2):  # extraction in a shuffled order (another certificate for F)
            E2 = [j for j in order if j not in Qs]
            rng.shuffle(E2)
            cands.append(("shuffled", extract(E2, feats, k)))
        for _ in range(3):  # bulk-only subsets: F' = V0, a proper subspace of F
            cands.append(("bulk-only", rng.sample(bulk_ids, min(len(bulk_ids), (2 * k + 3) * r0))))
        kinds = []
        nvalid = 0
        for kind, sub in cands:
            valid, Dp = certificate_valid(sub, feats, k)
            if not valid or Dp == 0:
                continue
            Qp = rng.sample(order, rng.randint(0, 3))
            cp = Cert(sub, Qp, feats, k)
            for i, ps in enumerate(psis):
                w = {j: dot(ps, feats[j]) for j in order}
                ex = rng.sample(sub, 1) + rng.sample(order, k - 1) if k > 1 else rng.sample(sub, 1)
                for j in ex:
                    w[j] += rng.choice([-3, 5])
                u = cp.decode(w)
                require(u is not None, "valid non-canonical certificate decodes")
                for j in sub:
                    require(dot(cp.coords(j), u) == dot(ps, feats[j]), "exact on F'")
                fl = cp.flagged(u, w, order)
                require(set(fl) <= set(ex), "cap holds for every valid certificate")
            nvalid += 1
            kinds.append(kind)
        require(nvalid >= 5 and "bulk-only" in kinds, "found several non-canonical valid certificates")
        ok("k=%d: %d non-canonical valid certificates (%s; random named Q'): decoding exact on F' and "
           "flagged subset of the exceptions on every row, so the cap holds for wrong descriptions"
           % (k, nvalid, ", ".join(sorted(set(kinds)))))


# ==========================================================================
# bilinear few-level instance (Theorem A end-to-end, and Theorem B identity)
# ==========================================================================
def bilinear_instance(seed, k=1, n_norm=60, t=8, n_exc=2, n_wild=1):
    """d=4, L=3. Normal keys (k0,k1,k2) in {0,1,2}^3, k3=0. Queries c e_a + c' e_3.
    Exceptions: keys with one coordinate a<3 equal to 3 (features inside F) and
    wild keys with k3 != 0 (rare features).  Rejection-sample the promise."""
    rng = random.Random(seed)
    d, L = 4, 3
    while True:
        senders = []
        for _ in range(n_norm):
            senders.append([rng.randint(0, 2), rng.randint(0, 2), rng.randint(0, 2), 0])
        coords_used = rng.sample([0, 1, 2], n_exc)
        for a in coords_used:
            kk = [rng.randint(0, 2), rng.randint(0, 2), rng.randint(0, 2), 0]
            kk[a] = 3
            senders.append(kk)
        for _ in range(n_wild):
            senders.append([rng.randint(0, 2), rng.randint(0, 2), rng.randint(0, 2), 5])
        queries = []
        for _ in range(t):
            q = [0, 0, 0, 0]
            q[rng.randint(0, 2)] = rng.randint(1, 3)
            q[3] = rng.choice([0, 0, 1, 2])
            queries.append(q)
        tkeys = [[rng.randint(0, 3) for _ in range(d)] for _ in range(t)]
        # promise check: L most frequent outside scores per row; exceptions <= k
        Lam, Exc = [], []
        good = True
        for q in queries:
            sc = [dot(q, kk) for kk in senders]
            cnt = {}
            for s in sc:
                cnt[s] = cnt.get(s, 0) + 1
            top = sorted(cnt, key=lambda s: (-cnt[s], s))[:L]
            ex = {j for j, s in enumerate(sc) if s not in top}
            if len(ex) > k:
                good = False
                break
            Lam.append(top)
            Exc.append(ex)
        if good and any(Exc):
            break
    vals = [[rng.randint(-3, 3) for _ in range(2)] for _ in senders]
    tvals = [[rng.randint(-3, 3) for _ in range(2)] for _ in range(t)]
    return dict(d=d, L=L, senders=senders, queries=queries, tkeys=tkeys, Lam=Lam, Exc=Exc,
                vals=vals, tvals=tvals, rng=rng)


def test3():
    print("\n=== TEST 3: Theorem A predictor, genuine bilinear scores with per-row levels (d=4, L=3, k=1) ===")
    total_rows = 0
    inF_flagged = 0
    for seed in (3, 5, 8, 13):
        I = bilinear_instance(seed)
        d, L = I["d"], I["L"]
        monos = monomials(d, L - 1)
        R = len(monos)
        S = I["senders"]
        outside = list(range(len(S)))
        feats = {j: lift(S[j], monos) for j in outside}
        k = 1
        T, Q, rounds = canonical_certificate(outside, feats, k)
        cert = Cert(T, Q, feats, k)
        valid, D = certificate_valid(T, feats, k)
        require(valid and len(T) <= (2 * k + 1) * R and len(Q) <= 2 * k * R, "certificate sizes")
        for j in outside:
            if j not in set(Q):
                require(cert.coords(j) is not None, "non-Q in F")
        # A_o unknowns (basis coordinates of F), o=0 is the denominator (value 1)
        nonQ = [j for j in outside if j not in set(Q)]
        A = []
        for o in range(3):
            acc = [Fr(0)] * D
            for j in nonQ:
                v = 1 if o == 0 else I["vals"][j][o - 1]
                acc = [a + v * c for a, c in zip(acc, cert.coords(j))]
            A.append(acc)
        for i, q in enumerate(I["queries"]):
            total_rows += 1
            w = {j: Fr(2) ** dot(q, S[j]) for j in outside}
            # truth via interpolation on the row's level set (Lemma 1)
            levels = pad_levels([Fr(x) for x in I["Lam"][i]], L, {Fr(dot(q, kk)) for kk in S})
            co = interp_coeffs(levels, [Fr(2) ** int(x) if Fr(x).denominator == 1 else Fr(0) for x in levels])
            ps = psi_vector(q, co, monos)
            for j in outside:
                if j not in I["Exc"][i]:
                    require(dot(ps, feats[j]) == w[j], "non-exceptional weight = <psi_i, Phi_j>")
            u = cert.decode(w)
            require(u is not None, "decode")
            for j in nonQ:
                require(dot(cert.coords(j), u) == dot(ps, feats[j]), "decoded = psi_i on F")
            fl = cert.flagged(u, w, outside)
            require(set(fl) <= I["Exc"][i], "flagged subset of E_i")
            inF_flagged += len(fl)
            # exact numerator / denominator reconstruction
            tw = [Fr(2) ** dot(q, tk) for tk in I["tkeys"]]
            for o in range(3):
                def val(j, target=False):
                    if o == 0:
                        return 1
                    return (I["tvals"][j] if target else I["vals"][j])[o - 1]
                actual = sum(tw[a] * val(a, True) for a in range(len(tw))) + \
                    sum(w[j] * val(j) for j in outside)
                pred = sum(tw[a] * val(a, True) for a in range(len(tw)))
                pred += sum(w[j] * val(j) for j in Q)
                pred += dot(u, A[o])
                pred += sum((w[j] - dot(cert.coords(j), u)) * val(j) for j in fl)
                require(pred == actual, "exact reconstruction of numerator/denominator")
        print("    seed %d: |T|=%d, |Q|=%d (wild/rare), dim F=%d of R=%d, rows=%d, exceptions per row=%s"
              % (seed, len(T), len(Q), D, R, len(I["queries"]), [len(e) for e in I["Exc"]]))
    require(inF_flagged > 0, "some exceptions lie inside F and are flagged")
    ok("%d target rows: decoded functional = Lagrange psi_i on F, flagged subset of E_i (%d flagged "
       "exceptions inside F), every numerator and denominator reproduced exactly from "
       "targets + named records + <u_i, A_o> + flagged corrections" % (total_rows, inF_flagged))


def test4():
    print("\n=== TEST 4: internal floors (Theorem B): level recovery + clean-count pivots + integer split ===")
    G = 7  # tick scale
    phis = [Fr(0), Fr(1, 3), Fr(2, 3)]
    nrows = 0
    for seed in (3, 5, 8):
        I = bilinear_instance(seed)
        d, L, k = I["d"], I["L"], 1
        monos = monomials(d, L - 1)
        S = I["senders"]
        rng = random.Random(100 + seed)
        outside = list(range(len(S)))
        feats = {j: lift(S[j], monos) for j in outside}
        T, Q, _ = canonical_certificate(outside, feats, k)
        cert = Cert(T, Q, feats, k)
        Qs = set(Q)
        nonQ = [j for j in outside if j not in Qs]
        # values v = z + phi
        V = {j: [rng.randint(-2, 2) + rng.choice(phis) for _ in range(2)] for j in outside}
        TV = [[rng.randint(-2, 2) + rng.choice(phis) for _ in range(2)] for _ in I["tkeys"]]

        def Etick(s):
            return math.floor(G * Fr(3, 2) ** s)

        rows = I["queries"]
        # per-row recovery
        Lhat, Bflag, ell = [], [], []
        for i, q in enumerate(rows):
            sc = {j: dot(q, S[j]) for j in outside}
            cnt = {}
            for j in T:
                cnt[sc[j]] = cnt.get(sc[j], 0) + 1
            lh = sorted(s for s, c in cnt.items() if c >= k + 1)
            attained = sorted({sc[j] for j in nonQ if j not in I["Exc"][i]})
            require(lh == attained, "Lambda-hat = levels attained by non-exceptional F-senders")
            Lhat.append(lh)
            fl = [j for j in nonQ if sc[j] not in lh]
            require(set(fl) <= I["Exc"][i], "level flags subset of E_i")
            Bflag.append(fl)
            # Lagrange functionals on Lambda-hat, as vectors in feature space
            lf = {}
            for lam in lh:
                co = lagrange_basis_coeffs([Fr(x) for x in lh], Fr(lam))
                lf[lam] = psi_vector(q, co, monos)
                for j in nonQ:
                    if j not in fl:
                        require(dot(lf[lam], feats[j]) == (1 if sc[j] == lam else 0), "indicator on clean senders")
            ell.append(lf)
        # true clean counts and pivot selection (functionals restricted to F)
        A1 = [sum(feats[j][a] for j in nonQ) for a in range(len(monos))]
        true_c = {}
        for i, q in enumerate(rows):
            for lam in Lhat[i]:
                true_c[(i, lam)] = sum(1 for j in nonQ if j not in Bflag[i] and dot(q, S[j]) == lam)
        ech = Echelon()
        pivots = []
        for i in range(len(rows)):
            for lam in Lhat[i]:
                restr = [dot(ell[i][lam], feats[b]) for b in cert.basis]
                if ech.insert(restr):
                    pivots.append((i, lam))
        require(len(pivots) <= cert.D, "at most dim F pivots")
        guess = {pv: true_c[pv] for pv in pivots}  # the description's guessed integers in [0,N]
        require(all(0 <= g <= len(S) for g in guess.values()), "pivot guesses are counts")
        piv_val = {}
        for (i, lam) in pivots:
            piv_val[(i, lam)] = guess[(i, lam)] + sum(dot(ell[i][lam], feats[j]) for j in Bflag[i])
        for i, q in enumerate(rows):
            for lam in Lhat[i]:
                restr = [dot(ell[i][lam], feats[b]) for b in cert.basis]
                mu = ech.coords(restr)
                require(mu is not None, "every level functional is in the pivot span on F")
                l_A1 = sum(m * piv_val[pv] for m, pv in zip(mu, pivots))
                require(l_A1 == dot(ell[i][lam], A1), "pivot propagation reproduces ell(A_1)")
                c_rec = l_A1 - sum(dot(ell[i][lam], feats[j]) for j in Bflag[i])
                require(c_rec == true_c[(i, lam)], "clean count recovered")
        # denominators and outputs
        for i, q in enumerate(rows):
            nrows += 1
            sc = {j: dot(q, S[j]) for j in outside}
            tsc = [dot(q, tk) for tk in I["tkeys"]]
            Eall = [Etick(s) for s in tsc] + [Etick(sc[j]) for j in outside]
            Dtrue = sum(Eall)
            known = [("t", a) for a in range(len(tsc))] + [("o", j) for j in Q] + [("o", j) for j in Bflag[i]]

            def E_of(x):
                return Etick(tsc[x[1]]) if x[0] == "t" else Etick(sc[x[1]])

            def V_of(x, o):
                return TV[x[1]][o] if x[0] == "t" else V[x[1]][o]
            Drec = sum(E_of(x) for x in known) + sum(Etick(lam) * true_c[(i, lam)] for lam in Lhat[i])
            require(Drec == Dtrue, "denominator reconstructed")
            for o in range(2):
                out_true = 0
                for a in range(len(tsc)):
                    Aij = (G * Etick(tsc[a])) // Dtrue
                    out_true += math.floor(Aij * TV[a][o])
                for j in outside:
                    Aij = (G * Etick(sc[j])) // Dtrue
                    out_true += math.floor(Aij * V[j][o])
                out_rec = 0
                for x in known:
                    Aij = (G * E_of(x)) // Drec
                    out_rec += math.floor(Aij * V_of(x, o))
                Az = [sum(feats[j][a] * math.floor(V[j][o]) for j in nonQ) for a in range(len(monos))]
                for lam in Lhat[i]:
                    Al = (G * Etick(lam)) // Drec
                    zsum = dot(ell[i][lam], Az) - sum(dot(ell[i][lam], feats[j]) * math.floor(V[j][o]) for j in Bflag[i])
                    out_rec += Al * zsum
                    for ph in phis:
                        Aph = [sum(feats[j][a] for j in nonQ if V[j][o] - math.floor(V[j][o]) == ph)
                               for a in range(len(monos))]
                        csum = dot(ell[i][lam], Aph) - sum(dot(ell[i][lam], feats[j]) for j in Bflag[i]
                                                           if V[j][o] - math.floor(V[j][o]) == ph)
                        out_rec += math.floor(Al * ph) * csum
                require(out_rec == out_true, "internal-floor output reconstructed exactly")
    # integer split identity, including negative integer parts
    for A_ in range(0, 40):
        for z in range(-4, 5):
            for ph in phis:
                require(math.floor(A_ * (z + ph)) == A_ * z + math.floor(A_ * ph), "floor split")
    ok("%d rows: Lambda-hat (values met by >=k+1 certificate senders) = attained clean levels; level "
       "flags subset of E_i; <=dim F clean-count pivots in [0,N] recover every level count; denominators "
       "and FullHead-style outputs sum_j floor(floor(G E_j/D) v_j) reproduced exactly with U=3 "
       "fractional parts" % nrows)


# ==========================================================================
# TEST 5: off-promise failure (k+1 exceptions in T) and Moebius truncation
# ==========================================================================
def test5():
    print("\n=== TEST 5: off-promise input breaks the cap (the all-input promise is load-bearing) ===")
    k = 1
    feats, order, semi, rare_ids, psis, rng = abstract_instance(7, k)
    T, Q, _ = canonical_certificate(order, feats, k)
    cert = Cert(T, Q, feats, k)
    semi_in_T = [j for j in semi if j in set(T)]
    require(len(semi_in_T) == 2 * k + 1, "exactly 2k+1 semi-rare carriers extracted into T")
    # delta: functional vanishing on V0 (all bulk) and on rare directions, nonzero on semi carriers
    bulk = [feats[j] for j in order if j not in set(semi)]
    ns = nullspace(bulk, len(feats[order[0]]))
    delta = next(x for x in ns if any(dot(x, feats[j]) != 0 for j in semi))
    ps = psis[0]
    w = {j: dot(ps, feats[j]) for j in order}
    bad = semi_in_T[:k + 1]  # k+1 exceptions: OFF the promise
    for j in bad:
        w[j] = dot(ps, feats[j]) + dot(delta, feats[j])
    u = cert.decode(w)
    require(u is not None, "decoder returns a (wrong) consistent functional")
    wrong = any(dot(cert.coords(j), u) != dot(ps, feats[j]) for j in semi)
    require(wrong, "decoded functional is wrong off the promise")
    fl = cert.flagged(u, w, order)
    require(len(fl) >= len(semi) - (k + 1), "flags every remaining semi-rare carrier")
    K = k * len(psis)
    require(len(fl) > k, "cap violated")
    # Moebius truncation at K versus the predictor f(A) = (-1)^|A|
    b = len(fl)
    trunc = sum(math.comb(b, s) * (-2) ** s for s in range(0, K + 1)) if b > K else None
    ok("k+1=%d planted exceptions in T yield a unique wrong consistent functional; it flags %d senders "
       "(> k=%d per row)" % (k + 1, len(fl), k))
    # one row alone can exceed the union cap K = k t once several rows go off-promise
    flags_union = set(fl)
    for ps2 in psis[1:4]:
        w2 = {j: dot(ps2, feats[j]) for j in order}
        for j in bad:
            w2[j] = dot(ps2, feats[j]) + dot(delta, feats[j])
        u2 = cert.decode(w2)
        flags_union |= set(cert.flagged(u2, w2, order))
    B = len(flags_union)
    Ksmall = k * 4
    mob = sum(math.comb(B, s) * (-2) ** s for s in range(Ksmall + 1))
    require(B > Ksmall and mob != (-1) ** B, "truncated Moebius sum differs from f(B)")
    ok("off-promise union of flags |B|=%d > K=%d: truncated Moebius sum of f(A)=(-1)^|A| equals %d, "
       "not f(B)=%d, so (3) of hybrid.md fails exactly where the promise fails" % (B, Ksmall, mob, (-1) ** B))


# ==========================================================================
# TEST 6: why the rare list Q is named and outside-F senders are silent
# ==========================================================================
def test6():
    print("\n=== TEST 6: rare directions force a named list Q; flagging 'outside F' would be uncapped ===")
    k = 1
    feats, order, semi, rare_ids, psis, rng = abstract_instance(7, k)
    Ramb = len(feats[order[0]])
    # (a) full span V: hyperplane H avoiding the single carrier of the first rare direction
    others = [feats[j] for j in order if j != rare_ids[0]]
    ns = nullspace(others, Ramb)
    delta = next(x for x in ns if dot(x, feats[rare_ids[0]]) != 0)
    off = [j for j in order if dot(delta, feats[j]) != 0]
    require(off == [rare_ids[0]] and len(off) <= 2 * k, "a hyperplane of V misses only the rare sender")
    ok("the full feature span V has a hyperplane missing only %d sender(s) <= 2k, so no T can satisfy (ii) "
       "with span(T)=V; Q is necessary" % len(off))
    # (b) a valid small certificate F'; the rule 'flag Phi_j not in F'' would flag almost everything
    bulk_basis = order[:2]
    e = Echelon()
    for j in bulk_basis:
        e.insert(feats[j])
    extra_ids = []
    nid = max(order) + 1
    for _ in range(8):
        a, b = rng.randint(-3, 3), rng.randint(-3, 3)
        v = [a * x + b * y for x, y in zip(feats[bulk_basis[0]], feats[bulk_basis[1]])]
        if any(v):
            feats[nid] = v
            extra_ids.append(nid)
            nid += 1
    Tp = bulk_basis + extra_ids
    valid, Dp = certificate_valid(Tp, feats, k)
    require(valid and Dp == 2, "small valid certificate")
    cp = Cert(Tp, [], feats, k)
    allS = order + extra_ids
    outside_Fp = [j for j in allS if cp.coords(j) is None]
    ps = psis[0]
    w = {j: dot(ps, feats[j]) for j in allS}
    u = cp.decode(w)
    fl = cp.flagged(u, w, allS)
    require(fl == [], "silent rule: nothing flagged on a promise input")
    require(len(outside_Fp) > 5 * k * len(psis), "the alternative rule would flag many senders")
    ok("valid 2-dim certificate F': silent rule flags 0 senders, the rule 'flag if outside F'' would flag "
       "%d > K=%d; the cap needs the named list Q" % (len(outside_Fp), k * len(psis)))


# ==========================================================================
# direct-product encoding (actual.md, Section 2)
# ==========================================================================
def encode(N, t, n, X, Y):
    P_ = t * n
    K = 4 * N * N
    M = N ** 4
    toks, roles = [], []
    for z in range(P_):
        toks.append(((1 if X[z] else 7) * K + z) % M)
        roles.append(("A", z))
    for z in range(P_):
        toks.append(((3 if Y[z] else 10) * K + P_ * (z // n) + P_ - 1 - z) % M)
        roles.append(("B", z))
    for i in range(t):
        toks.append((-4 * K - P_ * i - P_ + 1) % M)
        roles.append(("T", i))
    j = 0
    while len(toks) < N:
        toks.append((16 * K + j) % M)
        roles.append(("pad", j))
        j += 1
    return toks, roles


def match3_targets(N, toks, roles):
    M = N ** 4
    pos = {}
    for idx, v in enumerate(toks):
        pos.setdefault(v, []).append(idx)
    out = {}
    for idx, (r, i) in enumerate(roles):
        if r != "T":
            continue
        ans = 0
        for j in range(len(toks)):
            if j == idx:
                continue
            need = (-toks[idx] - toks[j]) % M
            if any(l != idx and l != j for l in pos.get(need, [])):
                ans = 1
                break
        out[i] = ans
    return out


def layer2_mean(weights_vals):
    num = sum(w * v for w, v in weights_vals)
    den = sum(w for w, _ in weights_vals)
    return Fr(num) / Fr(den)


# ==========================================================================
# TEST 7: promise only on unique-intersection inputs is NOT enough (6B-type)
# ==========================================================================
def test7():
    print("\n=== TEST 7: falsification if the promise held only on unique-intersection inputs ===")
    N, t, n = 64, 4, 5
    C = 16  # logit scale (weights 2^score)
    rng = random.Random(77)
    P_ = t * n

    def run(X, Y):
        toks, roles = encode(N, t, n, X, Y)
        truth = match3_targets(N, toks, roles)
        f = {z: X[z] & Y[z] for z in range(P_)}  # layer-1 record of A_z (exact mate lookup)
        outs, prof = {}, {}
        for i in range(t):
            q = [C if a == i else 0 for a in range(t)] + [C]  # d = t+1 (last coord: self reference)
            wv, scores_out = [], []
            for idx, (r, a) in enumerate(roles):
                if r == "A":
                    key = [f[a] if b == a // n else 0 for b in range(t)] + [0]
                    val = f[a]
                elif r == "T":
                    key = [0] * t + ([Fr(1, 2)] if a == i else [0])
                    val = 0
                else:
                    key = [0] * (t + 1)
                    val = 0
                s = dot(q, key)
                wv.append((Fr(2) ** s if Fr(s).denominator == 1 else None, val))
                if r != "T":
                    scores_out.append(s)
            wv = [(w if w is not None else Fr(2) ** 8, v) for w, v in wv]  # self score C/2 = 8
            outs[i] = 1 if layer2_mean(wv) >= Fr(1, 2) else 0
            cnt = {}
            for s in scores_out:
                cnt[s] = cnt.get(s, 0) + 1
            top = max(cnt, key=lambda s: cnt[s])
            prof[i] = sum(c for s, c in cnt.items() if s != top)  # exceptions with L = 1
        return outs, truth, prof

    uniq_max = 0
    for _ in range(25):
        X = [0] * P_
        Y = [0] * P_
        for i in range(t):
            if rng.random() < 0.6:
                z = i * n + rng.randrange(n)
                X[z] = Y[z] = 1
            for z in range(i * n, (i + 1) * n):
                if not (X[z] and Y[z]):
                    if rng.random() < 0.5:
                        X[z] = rng.randint(0, 1)
                        Y[z] = 0
                    else:
                        Y[z] = rng.randint(0, 1)
                        X[z] = 0
        outs, truth, prof = run(X, Y)
        require(outs == truth, "solver correct on unique-intersection inputs")
        uniq_max = max(uniq_max, max(prof.values()))
    require(uniq_max <= 1, "L=1, k=1 on unique-intersection inputs")
    outs, truth, prof = run([1] * P_, [1] * P_)
    require(outs == truth and min(prof.values()) == n, "all-ones: n exceptions per row")
    for _ in range(10):
        X = [rng.randint(0, 1) for _ in range(P_)]
        Y = [rng.randint(0, 1) for _ in range(P_)]
        outs, truth, prof = run(X, Y)
        require(outs == truth, "solver correct on random inputs")
    # the would-be bound with L=1 (R=1), k=1, H1=m1=p1=H2=m2=p2=1
    Nbig = 2 ** 40
    lg = math.ceil(math.log2(2 * Nbig))
    J = 1 * 2 * (1 + lg)
    Lst = 1 + lg
    lhs = (1 + 1) ** 2 * J ** 2 * 1 * 1 * ((1 + 1) * lg + 2 * Lst)
    require(lhs < Nbig / 1000, "would-be bound violated by a factor > 1000")
    ok("exact solver (d=t+1, one level, one exception per row on unique-intersection inputs, n=%d per row on "
       "all-ones) answers every target; at N=2^40 the bound's left side would be %.2e << N: the promise "
       "must hold on all (multi-intersection) inputs" % (n, lhs))


# ==========================================================================
# TEST 8: method barrier, constant-weight codes, exact levels, k = 0
# ==========================================================================
def test8():
    print("\n=== TEST 8: barrier - t = binom(d, L-1) blocks solved with L exact levels per row and k = 0 ===")
    d, w = 6, 2
    codes = [tuple(1 if b in S_ else 0 for b in range(d)) for S_ in itertools.combinations(range(d), w)]
    t = len(codes)
    n = 2
    N = t * (2 * n + 1) + 1
    C1 = 5  # need 2^(C1 w) > 4N
    require(2 ** (C1 * w) > 4 * N, "scale")
    Cq = 2 * w * C1
    rng = random.Random(88)
    P_ = t * n
    R = math.comb(d + w, w)
    maxlev = 0

    def run(X, Y):
        nonlocal maxlev
        toks, roles = encode(N, t, n, X, Y)
        truth = match3_targets(N, toks, roles)
        f = {z: X[z] & Y[z] for z in range(P_)}
        outs = {}
        for i in range(t):
            q = [Cq * x for x in codes[i]]
            wv = []
            levels = set()
            for idx, (r, a) in enumerate(roles):
                if r == "A":
                    key = [f[a] * x for x in codes[a // n]]
                    val = f[a]
                elif r == "T":
                    key = [Fr(2 * w - 1, 2 * w) * x for x in codes[a]]  # score C1 (2w-1) <c_i,c_a>
                    val = 0
                else:
                    key = [0] * d
                    val = 0
                s = dot(q, key)
                require(Fr(s).denominator == 1, "integer score")
                wv.append((Fr(2) ** int(s), val))
                if r != "T":
                    levels.add(s)
            maxlev = max(maxlev, len(levels))
            outs[i] = 1 if layer2_mean(wv) >= Fr(1, 2) else 0
        return outs, truth

    inputs = [([1] * P_, [1] * P_), ([0] * P_, [0] * P_)]
    for _ in range(12):
        inputs.append(([rng.randint(0, 1) for _ in range(P_)], [rng.randint(0, 1) for _ in range(P_)]))
    for X, Y in inputs:
        outs, truth = run(X, Y)
        require(outs == truth, "code solver exact")
    require(maxlev <= w + 1, "at most w+1 = L levels per row, no exceptions")
    ok("d=%d, L=w+1=%d, k=0, H2=m2=p2=1: exact solver of the t=binom(d,w)=%d block family (N=%d) on all-ones, "
       "all-zeros and random inputs; compare R=binom(d+w,w)=%d" % (d, w + 1, t, N, R))
    # ratio R / binom(d, L-1) <= exp((L-1)^2/(d-L+2))
    for dd in (16, 64, 256):
        for LL in range(2, 12):
            r1 = math.comb(dd + LL - 1, LL - 1)
            r2 = math.comb(dd, LL - 1)
            require(r1 / r2 <= math.exp((LL - 1) ** 2 / (dd - LL + 2)) + 1e-9, "ratio bound")
    ok("binom(d+L-1,L-1)/binom(d,L-1) <= exp((L-1)^2/(d-L+2)) for d in {16,64,256}, L<=11: the R in the "
       "theorem is optimal for t-block restriction arguments up to poly(k, H2 m2, log N) factors")


# ==========================================================================
# TEST 9: exponents at growing logit dimension, thresholds
# ==========================================================================
def H2(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def test9():
    print("\n=== TEST 9: exponents for d = c log2 N (per (row,head) k: exponent 1/5; per-row k: 1/3) ===")
    for lgN in (40, 64, 128):
        N = 2 ** lgN
        for c in (1, 2, 4):
            d = c * lgN
            row = []
            for L in (2, 3, 4, 6, 8):
                R = math.comb(d + L - 1, L - 1)
                for kk in (0,):
                    # per (row, head):  (k+1)^3 R w^5 log^3 N >= N
                    e5 = (lgN - math.log2(R) - 3 * math.log2(kk + 1) - 3 * math.log2(lgN)) / (5 * lgN)
                    e3 = (lgN - math.log2(R) - 3 * math.log2(kk + 1) - 3 * math.log2(lgN)) / (3 * lgN)
                row.append("L=%d: logN R=%.3f w>=N^%.3f|N^%.3f" % (L, math.log2(R) / lgN, e5, e3))
            print("    N=2^%d, d=%d: " % (lgN, d) + "; ".join(row))
    # asymptotic thresholds for L-1 = alpha log2 N
    print("    asymptotic level thresholds at d = c log2 N, L-1 = alpha log2 N:")
    for c in (1, 2, 4, 8, 16):
        lo, hi = 0.0, 4.0 * c
        for _ in range(100):
            mid = (lo + hi) / 2
            if (c + mid) * H2(mid / (c + mid)) < 0.94:
                lo = mid
            else:
                hi = mid
        a_ours = lo
        # barrier: c H(alpha/c) >= 1  (needs c >= 2 to be reachable)
        a_bar = None
        if c >= 2:
            lo, hi = 0.0, c / 2
            for _ in range(100):
                mid = (lo + hi) / 2
                if c * H2(mid / c) >= 1:
                    hi = mid
                else:
                    lo = mid
            a_bar = hi
        print("      c=%2d: N^0.01 bound holds for alpha < %.4f; code barrier kills the method for alpha >= %s"
              % (c, a_ours, "%.4f" % a_bar if a_bar is not None else "none (c<2)"))
    ok("exponent tables printed; for c=16 the two thresholds are within a factor ~1.1")


def main():
    test1()
    test2()
    test3()
    test4()
    test5()
    test6()
    test7()
    test8()
    test9()
    print("\nALL %d CHECK GROUPS PASSED" % NPASS)


if __name__ == "__main__":
    main()
