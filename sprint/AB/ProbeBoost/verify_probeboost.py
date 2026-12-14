#!/usr/bin/env python3
"""
verify_probeboost.py -- stdlib-only checks for sprint/AB/ProbeBoost/REPORT.md

Run:  python3 -B verify_probeboost.py          (a few minutes; transcript: tests.txt)

S1  Theorem PB1.  The code-addressed multi-probe head of AB/B2 Thm B2.1, now with
    INPUT-DEPENDENT probe sets and FRESH codes drawn after the input (and the
    probe sets) are fixed.  Literal one-block PosFree simulation: probe head +
    copy head, FullHead (`fixed R`) with exact grid arithmetic and RealHead
    (`outputGrid R`) with certified floors, at g = 48 and at the minimal grid.
    Per-input certificates are checked exactly: (A) G_P - (m/2) I is positive
    definite (LDL^T over the rationals), (B) realized off-set logit gap >= Gamma1
    on the keys that are actually present, (C) copy gap >= Gamma2 on the values
    that are actually present.  The act decodes presence (least squares) and the
    copied probe list; both are compared with the truth on every row.  Keys are
    either the values themselves or bucket ids of a near-additive hash
    ("coded indicator samples").
S2  Fixed codes against probe sets chosen after the code is known.  A code that
    passes S1-style certificates on random inputs is broken by a greedy adversary;
    a literal FullHead run on the resulting input decodes an absent candidate as
    present (a false YES).  Fresh codes on the same input decode correctly.
S3  Sparse Probe Machine (SPM) interpreter, and the best hash-partition pipeline
    found (near-additive buckets, rank-assigned bucket-pair workers, coded bucket
    reads, summed hit bitmaps): all-target reuse Match3 mod N^4 vs brute force.
S4  3SUM -> all-target reuse Match3 mod N^4 (tags T, 3T, -4T with T = 2U):
    tag lemma by brute force, and end-to-end 3SUM decisions through the SPM.
S5  Work accounting.  (a) the S3 pipeline: max read width ~ sqrt(N), simulation
    work ~ N^2 (the sharp point of the work-transfer theorem); (b) light-logic
    target-centric refinement with occupancy probes: Theta(N) probes per target.

Helper routines dexp / floor_exp_scaled / solve_frac / is_pd_exact / real_floor
are adapted from sprint/AB/B2/verify_b2.py.
"""
import math
import random
import sys
import time
from collections import Counter
from decimal import Decimal, getcontext, ROUND_FLOOR
from fractions import Fraction

getcontext().prec = 200
FAILS = []


def check(cond, msg):
    print(("  PASS  " if cond else "  FAIL  ") + msg)
    sys.stdout.flush()
    if not cond:
        FAILS.append(msg)


# --------------------------------------------------------------------------
# exact helpers (adapted from AB/B2)
# --------------------------------------------------------------------------
def dexp(fr):
    """exp of a Fraction as a 200-digit Decimal."""
    return (Decimal(fr.numerator) / Decimal(fr.denominator)).exp()


def floor_exp_scaled(t, bits):
    """floor(exp(t) * 2^bits) for rational t, plus a tie flag (Lindemann: exp(t)
    is transcendental for rational t != 0, so only a near-integer Decimal value
    could mislead the floor; that case is flagged)."""
    if t == 0:
        return 1 << bits, False
    v = dexp(t) * (Decimal(2) ** bits)
    f = v.to_integral_value(rounding=ROUND_FLOOR)
    frac = v - f
    return int(f), (frac < Decimal("1e-150") or frac > 1 - Decimal("1e-150"))


def solve_frac(A, b):
    n = len(A)
    T = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if T[i][c] != 0)
        T[c], T[p] = T[p], T[c]
        piv = T[c][c]
        rowc = T[c]
        for i in range(n):
            if i != c and T[i][c] != 0:
                f = T[i][c] / piv
                rowi = T[i]
                for j in range(c, n + 1):
                    rowi[j] -= f * rowc[j]
    return [T[i][n] / T[i][i] for i in range(n)]


def is_pd_exact(G, tau):
    n = len(G)
    A = [[Fraction(G[i][j]) - (tau if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        if A[c][c] <= 0:
            return False
        for i in range(c + 1, n):
            if A[i][c]:
                f = A[i][c] / A[c][c]
                for j in range(c, n):
                    A[i][j] -= f * A[c][j]
    return True


def solve_float(A, b):
    n = len(A)
    T = [list(map(float, A[i])) + [float(b[i])] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(T[i][c]))
        T[c], T[p] = T[p], T[c]
        for i in range(n):
            if i != c and T[i][c] != 0.0:
                f = T[i][c] / T[c][c]
                for j in range(c, n + 1):
                    T[i][j] -= f * T[c][j]
    return [T[i][n] / T[i][i] for i in range(n)]


def real_floor(groups, g, num, den, C, vmax):
    """Certified RealHead coordinate floor(2^g * sum e_x v_x / sum e_x).
    num/den is computed from exponentials floor(exp(t) 2^320); the floor is
    certified unless the error interval contains a grid point.  Exact path when
    all logit groups have the same mean value.  Returns (value, tie_flag)."""
    qv, rem = divmod(num << g, den)
    lim = 2 * C * vmax * (1 << g) + 1
    if lim < rem < den - lim:
        return qv, False
    means = set()
    for _, members in groups:
        A = sum(c * v for c, v in members)
        Cg = sum(c for c, _ in members)
        means.add(Fraction(A, Cg))
    if len(means) == 1:
        r = means.pop()
        exact = math.floor(r * (1 << g))
        return exact, exact != qv
    return qv, True


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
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


def brute(X, M):
    S = set(X)
    return [any(((-a - y) % M) in S for y in S) for a in X]


# --------------------------------------------------------------------------
# lazily sampled +-1 codes (bit t set <=> coordinate t is -1).  A Code object is
# created AFTER the input and the probe sets of the pass are fixed: fresh coins.
# --------------------------------------------------------------------------
class Code:
    def __init__(self, m, rng):
        self.m, self.rng, self.bits, self._pm = m, rng, {}, {}

    def b(self, x):
        v = self.bits.get(x)
        if v is None:
            v = self.rng.getrandbits(self.m)
            self.bits[x] = v
        return v

    def ip(self, x, y):
        return self.m - 2 * (self.b(x) ^ self.b(y)).bit_count()

    def pm(self, x):
        v = self._pm.get(x)
        if v is None:
            bb = self.b(x)
            v = [1 - 2 * ((bb >> t) & 1) for t in range(self.m)]
            self._pm[x] = v
        return v


def dyadic_ceil(v, bits):
    return Fraction(math.ceil(v * (1 << bits)), 1 << bits)


def m_theory(N, rho, eta):
    """Theorem PB1 code length: m >= 16 rho ln(3 N^2 / eta) covers (A), (B), (C)."""
    return math.ceil(16 * rho * math.log(3 * N * N / eta))


# --------------------------------------------------------------------------
# near-additive affine hash (sprint/two_pass.py section 2.2)
# --------------------------------------------------------------------------
class AffineHash:
    def __init__(self, M, q, rng, Pr=None):
        self.M, self.q = M, q
        self.P = Pr if Pr is not None else next_prime(2 * M + 1)
        self.al = rng.randrange(1, self.P)
        self.be = rng.randrange(self.P)

    def r(self, x):
        return (self.al * x + self.be) % self.P

    def h(self, x, q=None):
        q = self.q if q is None else q
        return (q * self.r(x)) // self.P

    def t(self, w, q=None):
        q = self.q if q is None else q
        rw = (self.al * w * self.M + 3 * self.be) % self.P
        return (q * rw) // self.P

    def targets(self, u, v, q=None):
        """target buckets of a pair of partner buckets (u, v): h(a)+u+v = t_w - c."""
        q = self.q if q is None else q
        return sorted({(self.t(w, q) - c - u - v) % q for w in range(3) for c in range(3)})


# ==========================================================================
# S1  Theorem PB1: fresh-code multi-probe head with input-dependent probe sets
# ==========================================================================
def head_weights_full(logits, cnt, g):
    """FullHead: E = floor(exp(t) 2^g); Z = sum cnt E; W = floor(E 2^g / Z) (= q(E/Z) 2^g)."""
    E, tie = {}, False
    for k, t in logits.items():
        E[k], tf = floor_exp_scaled(t, g)
        tie |= tf
    Z = sum(cnt[k] * E[k] for k in logits)
    return {k: (E[k] << g) // Z for k in logits}, tie


class PB1Pass:
    """One pass of the Theorem PB1 block on a fixed input and fixed probe sets.
    keyof: value -> key identity (value itself, or a bucket id).
    probes: value -> list P (distinct keys, P[0] = keyof(value))."""

    def __init__(self, N, M, X, keyof, probes, m, m2, rng):
        self.N, self.M, self.m, self.m2 = N, M, m, m2
        self.cnt_val = Counter(X)
        self.vals = sorted(self.cnt_val)
        self.keyof = keyof
        self.cnt_key = Counter()
        for x, c in self.cnt_val.items():
            self.cnt_key[keyof(x)] += c
        self.keys = sorted(self.cnt_key)
        self.probes = probes
        self.rho = max(len(P) for P in probes.values())
        # fresh public coins of this pass: drawn only now
        self.code = Code(m, rng)
        self.ccode = Code(m2, rng)
        # public parameters (fixed functions of N, M, m, m2: no input dependence)
        self.Gamma1 = math.log(32 * N * N)
        self.lam = dyadic_ceil(2 * self.Gamma1 + 0.25, 10)        # rho_off = 1/2 in the proof
        self.Gamma2 = math.log(8 * N * M)
        self.lam2 = dyadic_ceil(self.Gamma2 / (m2 / 2), 16)        # copy gap >= lam2 * m2/2
        self._calibrate()

    def _calibrate(self):
        code, ccode = self.code, self.ccode
        self.row, self.gcache = {}, {}
        certA = True
        for a in self.vals:
            P = self.probes[a]
            G = [[code.ip(y, z) for z in P] for y in P]
            certA &= is_pd_exact(G, Fraction(self.m, 2))
            alpha = solve_frac(G, [1] * len(P))
            self.row[a] = dict(P=P, G=G, alpha=alpha)
        self.certA = certA
        # (C) copy separation on the values that are present
        dmax = 0
        for i, x in enumerate(self.vals):
            for y in self.vals[i + 1:]:
                dmax = max(dmax, abs(ccode.ip(x, y)))
        self.copy_gap = self.lam2 * (self.m2 - dmax)
        self.certC = self.copy_gap >= self.Gamma2
        # copied payload of each value: (x, P padded to rho)
        self.payload = {}
        for x in self.vals:
            P = self.probes[x]
            self.payload[x] = [x] + P + [P[0]] * (self.rho - len(P))

    def grid_data(self, g):
        """Query and logits ON THE RUN'S GRID 2^-g (as in B2): beta = Q(lam G^-1 1),
        Q(t) = floor(t 2^g) / 2^g; query coordinates sum_i beta_i k_i[t] and logits
        <q, k_x> - lam are then grid points.  Also returns the largest |grid value|
        among query coordinates and logits, for the word budget."""
        gd = self.gcache.get(g)
        if gd is not None:
            return gd
        assert g >= 16  # lam has 10 and lam2 has 16 fractional bits
        code, den = self.code, 1 << g
        lam_num = self.lam * den
        assert lam_num.denominator == 1
        lam_num = int(lam_num)
        rows, certB, vmax, tmax = {}, True, Fraction(0), None
        for a in self.vals:
            R = self.row[a]
            P = R["P"]
            beta = [math.floor(self.lam * al * den) for al in R["alpha"]]
            def logit(k, beta=beta, P=P):
                return Fraction(sum(bn * code.ip(y, k) for bn, y in zip(beta, P)) - lam_num, den)
            tP = [logit(z) for z in P]
            Ps = set(P)
            t1 = {k: logit(k) for k in self.keys}
            off = [t1[k] for k in self.keys if k not in Ps]
            if off and min(tP) - max(off) < self.Gamma1:
                certB = False
            pms = [code.pm(y) for y in P]
            qmax = max(abs(sum(bn * pm[t] for bn, pm in zip(beta, pms))) for t in range(self.m))
            vmax = max(vmax, Fraction(qmax, den), max(abs(v) for v in t1.values()), max(abs(v) for v in tP))
            tm = max(max(t1.values()), max(tP))
            tmax = tm if tmax is None else max(tmax, tm)
            rows[a] = dict(tP=tP, t1=t1)
        gd = self.gcache[g] = dict(rows=rows, certB=certB, vmax=vmax, tmax=tmax)
        return gd

    def cert_at(self, g):
        return (self.certA, self.grid_data(g)["certB"], self.certC)

    # ---------------------------------------------------------------- one row
    def run_row(self, a, prim, g):
        N, M, m = self.N, self.M, self.m
        R = self.row[a]
        P, G = R["P"], R["G"]
        gr = self.grid_data(g)["rows"][a]
        tP, t1 = gr["tP"], gr["t1"]
        code, ccode = self.code, self.ccode
        keys, ck = self.keys, self.cnt_key
        vals, cv = self.vals, self.cnt_val
        Gg = 1 << g
        t2 = {x: self.lam2 * (ccode.ip(a, x) - self.m2) for x in vals}
        ties = 0
        if prim == "full":
            W1, tf1 = head_weights_full(t1, ck, g)
            W2, tf2 = head_weights_full(t2, cv, g)
            ties += tf1 + tf2
            # o_t = sum_k c_k W_k k_k[t] / 2^g exactly (values +-1 on the grid)
            bvec = [Fraction(sum(ck[k] * W1[k] * code.ip(y, k) for k in keys), Gg) for y in P]
            copied = [Fraction(sum(cv[x] * W2[x] * self.payload[x][c] for x in vals), Gg)
                      for c in range(self.rho + 1)]
        else:
            C = sum(cv.values())
            E1 = {k: floor_exp_scaled(t1[k], 320)[0] for k in keys}
            den1 = sum(ck[k] * E1[k] for k in keys)
            byl = {}
            for k in keys:
                byl.setdefault(t1[k], []).append(k)
            pms = {k: code.pm(k) for k in keys}
            lim = 2 * C * (1 << g) + 1
            o = []
            for t in range(m):
                num = 0
                for k in keys:
                    num += ck[k] * E1[k] * pms[k][t]
                qv, rem = divmod(num << g, den1)
                if not (lim < rem < den1 - lim):
                    groups = [(lv, [(ck[k], pms[k][t]) for k in mem]) for lv, mem in byl.items()]
                    qv, tf = real_floor(groups, g, num, den1, C, 1)
                    ties += tf
                o.append(qv)
            bvec = []
            for y in P:
                pmy = code.pm(y)
                bvec.append(Fraction(sum(o[t] if pmy[t] > 0 else -o[t] for t in range(m)), Gg))
            E2 = {x: floor_exp_scaled(t2[x], 320)[0] for x in vals}
            den2 = sum(cv[x] * E2[x] for x in vals)
            byl2 = {}
            for x in vals:
                byl2.setdefault(t2[x], []).append(x)
            copied = []
            for c in range(self.rho + 1):
                num2 = sum(cv[x] * E2[x] * self.payload[x][c] for x in vals)
                groups2 = [(lv, [(cv[x], self.payload[x][c]) for x in mem]) for lv, mem in byl2.items()]
                qv, tf = real_floor(groups2, g, num2, den2, C, M)
                ties += tf
                copied.append(Fraction(qv, Gg))
        # ------------- act: only raw output + public codes/parameters --------------
        got = [math.floor(v + Fraction(1, 2)) for v in copied]
        copy_ok = got == self.payload[a]
        copy_err = max(abs(v - w) for v, w in zip(copied, self.payload[a]))
        Pdec = got[1:1 + len(P)]  # the act re-derives P from the copied list
        uhat = solve_frac(G, bvec)
        T_hi = max(tP)
        zmax = N * (dexp(T_hi) + Decimal(1) / Decimal(32 * N * N))  # e^{-Gamma1} bound off P
        theta = [Fraction(dexp(ty) / zmax) / 2 for ty in tP]
        present = [u >= th for u, th in zip(uhat, theta)]
        truth = [y in ck for y in P]
        wrong = sum(1 for p, tr in zip(present, truth) if p != tr)
        pmin, amax = None, Fraction(0)
        for u, th, tr in zip(uhat, theta, truth):
            if tr:
                pmin = u / th if pmin is None else min(pmin, u / th)
            else:
                amax = max(amax, abs(u) / th)
        return dict(present=dict(zip(P, present)), wrong=wrong, copy_ok=copy_ok and Pdec == P,
                    copy_err=copy_err, ties=ties, pmin=pmin, amax=amax)


def s1_inputs(N, M, rng):
    fams = []
    pool = [rng.randrange(M) for _ in range(max(2, N // 2))]
    fams.append(("random-multiset", [rng.choice(pool) for _ in range(N)]))
    base = [rng.randrange(M) for _ in range(N - 6)]
    for _ in range(2):  # two planted triples
        a, y = rng.randrange(M), rng.randrange(M)
        base += [a, y, (-a - y) % M]
    rng.shuffle(base)
    fams.append(("random+2planted", base))
    d = rng.choice([1, 2, 3])
    vals = [rng.randrange(M) for _ in range(d)]
    fams.append(("heavy-dup-d%d" % d, [rng.choice(vals) for _ in range(N)]))
    ex = []
    if M % 3 == 0:
        ex.append(M // 3)
    y = rng.randrange(1, M)
    ex += [y, (-2 * y) % M]
    X = ex + [rng.randrange(M) for _ in range(N - len(ex))]
    rng.shuffle(X)
    fams.append(("reuse-witness", X))
    return fams


def s1_probes(mode, X, M, rho, rng, keyof=None, hsh=None, K=None):
    """Input-dependent probe sets (functions of X and of earlier coins only)."""
    S = sorted(set(X))
    probes, cand = {}, {}
    for a in S:
        if mode == "3sum":
            others = [y for y in S if y != a]
            Y = rng.sample(others, min(len(others), (rho - 1) // 2))
            P = [a]
            for y in Y:
                for z in (y, (-a - y) % M):
                    if z not in P:
                        P.append(z)
            P = P[:rho]
            cand[a] = [y for y in Y if y in P and (-a - y) % M in P]
        elif mode == "mixed":
            others = [y for y in S if y != a]
            pres = rng.sample(others, min(len(others), (rho - 1) // 2))
            P = [a] + pres
            while len(P) < rho:
                z = rng.randrange(M)
                if z not in P:
                    P.append(z)
        elif mode == "dense":
            others = [y for y in S if y != a]
            P = [a] + others[: rho - 1]
            while len(P) < rho:
                z = rng.randrange(M)
                if z not in P:
                    P.append(z)
        elif mode == "bucket":
            ha = keyof(a)
            P = [ha]
            for y in rng.sample(S, min(len(S), rho)):
                for tb in hsh.targets(ha, keyof(y), K)[:2]:  # partner buckets of a's diagonal
                    if tb not in P and len(P) < rho:
                        P.append(tb)
            while len(P) < rho:
                z = rng.randrange(K)
                if z not in P:
                    P.append(z)
        probes[a] = P
    return probes, cand


def s1():
    print("\nS1  Theorem PB1: fresh codes, input-dependent probe sets, literal FullHead/RealHead")
    rng = random.Random(20261214)
    eta = 0.05
    configs = [(12, 8, "theory"), (16, 10, "theory"), (12, 8, "lean")]
    tot_rows = tot_runs = tot_wrong = tot_copy = tot_ties = tot_inputs = 0
    cert_fail_runs = cert_fail_wrong = 0
    pmin_all, amax_all, cerr_all = None, Fraction(0), Fraction(0)
    yes_rows = 0
    vmax_all, tmax_all = Fraction(0), Fraction(-10 ** 9)
    budget = []
    for N, rho, kind in configs:
        M = N ** 4
        m = m_theory(N, rho, eta) if kind == "theory" else math.ceil(6 * rho * math.log(3 * N * N / eta))
        m2 = math.ceil(16 * math.log(3 * N * N / eta))
        gmin = math.ceil(math.log2(8 * N * M))
        print("  config N=%d M=N^4 rho=%d m=%d (%s) m2=%d grids g in {48, %d}" % (N, rho, m, kind, m2, gmin))
        budget.append((N, M, gmin))
        t0 = time.time()
        cfg_runs = cfg_wrong = cfg_cert = 0
        for rep in range(2 if kind == "theory" else 1):
            for fam, X in s1_inputs(N, M, rng):
                modes = ["3sum", "mixed", "dense", "bucket"] if kind == "theory" else ["3sum", "bucket"]
                for mode in modes:
                    if mode == "bucket":
                        K = 2 * N
                        hsh = AffineHash(M, K, rng)
                        keyof = (lambda h: (lambda x: h.h(x)))(hsh)
                        probes, cand = s1_probes(mode, X, M, rho, rng, keyof, hsh, K)
                    else:
                        keyof = lambda x: x
                        probes, cand = s1_probes(mode, X, M, rho, rng)
                    # fresh codes drawn only now (after X and the probe sets)
                    ps = PB1Pass(N, M, X, keyof, probes, m, m2, rng)
                    certified = all(all(ps.cert_at(g)) for g in (48, gmin))
                    for g in (48, gmin):
                        vmax_all = max(vmax_all, ps.grid_data(g)["vmax"])
                        tmax_all = max(tmax_all, ps.grid_data(g)["tmax"])
                    cfg_cert += certified
                    tot_inputs += 1
                    for prim in ("full", "real"):
                        for g in (48, gmin):
                            tot_runs += 1
                            cfg_runs += 1
                            wrong_here = 0
                            for a in ps.vals:
                                r = ps.run_row(a, prim, g)
                                tot_rows += ps.cnt_val[a]
                                wrong_here += r["wrong"]
                                tot_copy += (not r["copy_ok"])
                                tot_ties += r["ties"]
                                if r["pmin"] is not None:
                                    pmin_all = r["pmin"] if pmin_all is None else min(pmin_all, r["pmin"])
                                amax_all = max(amax_all, r["amax"])
                                cerr_all = max(cerr_all, r["copy_err"])
                                if mode == "3sum":
                                    dec = any(r["present"][y] and r["present"][(-a - y) % M] for y in cand[a])
                                    tru = any(y in ps.cnt_key and (-a - y) % M in ps.cnt_key for y in cand[a])
                                    wrong_here += (dec != tru)
                                    yes_rows += tru
                            tot_wrong += wrong_here
                            cfg_wrong += wrong_here
                            if not certified:
                                cert_fail_runs += 1
                                cert_fail_wrong += wrong_here
        print("    inputs x modes certified %d / %d, runs %d, errors %d  (%.1fs)"
              % (cfg_cert, cfg_runs // 4, cfg_runs, cfg_wrong, time.time() - t0))
        if kind == "theory":
            check(cfg_cert == cfg_runs // 4, "N=%d: per-input certificates (A),(B),(C) hold on every input at the Theorem PB1 length m=%d" % (N, m))
    check(tot_wrong == 0, "all %d runs (%d physical rows): presence decoding and candidate bits exact" % (tot_runs, tot_rows))
    check(tot_copy == 0, "copy head returns the row value and its whole input-dependent probe list exactly")
    check(tot_ties == 0, "no rounding ties (every RealHead floor certified)")
    print("    margins: present uhat/theta >= %.3f, absent |uhat|/theta <= %.2e, copy error <= %.2e, YES candidate rows %d"
          % (float(pmin_all), float(amax_all), float(cerr_all), yes_rows))
    check(pmin_all is not None and pmin_all > 1 and amax_all < 1, "decode margins strictly on the correct side of the threshold")
    # word budget (TraceWords-style single alphabet: grid points k/2^g with |k| < 2^(p-1))
    lims = ", ".join("N=%d: p=%d at g=%d, p=%d at g=48" % (N, g + math.ceil(math.log2(M)) + 1, g, 48 + math.ceil(math.log2(M)) + 1)
                     for N, M, g in budget[:2])
    print("    query coordinates and logits are 2^-g grid points with |value| <= %.2f and max logit %.2e, so softmax sums Z <= N e^max < 2N;"
          " |probe output| <= 1, |copy output| < M; alphabet {k/2^g : |k| < 2^(p-1)}, p = g + ceil(log2 M) + 1 (%s)"
          % (float(vmax_all), float(tmax_all), lims))
    check(all(vmax_all < 2 ** math.ceil(math.log2(M)) and 2 * N < M for N, M, g in budget) and tmax_all < Fraction(1, 2),
          "every grid value of every run fits one alphabet of p = g + ceil(log2 M) + 1 bits")
    print("    lean length (m = 6 rho ln(3N^2/eta)): certificate failures in %d runs, errors there %d" % (cert_fail_runs, cert_fail_wrong))


def s1b():
    print("\nS1b Two chained passes: pass-2 probe sets computed from pass-1 DECODED outputs, fresh codes per pass")
    rng = random.Random(9090)
    eta = 0.05
    runs = wrong = filt_total = filt_kept = 0
    yes = 0
    for N, rho in ((12, 8), (16, 8)):
        M = N ** 4
        m = m_theory(N, rho, eta)
        m2 = math.ceil(16 * math.log(3 * N * N / eta))
        gmin = math.ceil(math.log2(8 * N * M))
        for rep in range(4):
            X = [rng.randrange(M) for _ in range(N - 3)]
            a0, y0 = rng.randrange(M), rng.randrange(M)
            X += [a0, y0, (-a0 - y0) % M]
            rng.shuffle(X)
            S = sorted(set(X))
            K = 2 * N
            hsh = AffineHash(M, K, rng)
            keyof = lambda x, h=hsh: h.h(x)
            # each row knows a sample Y_a of identities (from earlier reads); pass 1 asks
            # for the occupancy of the buckets of the partners -a-y (coded indicator sample)
            Y = {}
            P1 = {}
            for a in S:
                others = [y for y in S if y != a]
                Y[a] = rng.sample(others, min(len(others), rho - 1))
                if a == a0:
                    Y[a] = [y0] + [y for y in Y[a] if y != y0][: rho - 2]
                P = [keyof(a)]
                for y in Y[a]:
                    b = keyof((-a - y) % M)
                    if b not in P and len(P) < rho:
                        P.append(b)
                P1[a] = P
            for prim, g in (("full", 48), ("real", gmin)):
                ps1 = PB1Pass(N, M, X, keyof, P1, m, m2, rng)          # pass-1 coins
                P2 = {}
                for a in S:
                    r1 = ps1.run_row(a, prim, g)
                    occ = {b for b, pr in r1["present"].items() if pr}
                    keep = [y for y in Y[a] if keyof((-a - y) % M) in occ]
                    filt_total += len(Y[a])
                    filt_kept += len(keep)
                    P = [a]
                    for y in keep:
                        z = (-a - y) % M
                        if z not in P and len(P) < rho:
                            P.append(z)
                    P2[a] = (P, keep)
                ps2 = PB1Pass(N, M, X, lambda v: v, {a: P2[a][0] for a in S}, m, m2, rng)  # fresh pass-2 coins
                for a in S:
                    r2 = ps2.run_row(a, prim, g)
                    dec = any(r2["present"][(-a - y) % M] for y in P2[a][1])
                    tru = any(((-a - y) % M) in set(X) for y in Y[a])
                    wrong += (dec != tru) + r2["wrong"] + (not r2["copy_ok"])
                    yes += tru
                runs += 1
                wrong += 0 if all(ps1.cert_at(g)) and all(ps2.cert_at(g)) else 1
    print("    %d two-pass runs, pass-1 filter kept %d / %d candidates, YES candidate rows %d" % (runs, filt_kept, filt_total, yes))
    check(wrong == 0, "adaptive two-pass pipeline exact (certificates in both passes, FullHead g=48 and RealHead minimal grid)")


# ==========================================================================
# S2  fixed codes vs probe sets chosen after the code
# ==========================================================================
def proj_sum(code, P, x):
    """<w_P, k_x> = 1^T G_P^{-1} K_P^T k_x  (float)."""
    G = [[code.ip(y, z) for z in P] for y in P]
    c = solve_float(G, [code.ip(y, x) for y in P])
    return sum(c)


def s2():
    print("\nS2  Fixed code vs probe sets chosen after the code (deterministic-model obstruction)")
    rng = random.Random(777)
    N, rho, eta = 32, 16, 0.05
    M = N ** 4
    m = m_theory(N, rho, eta)
    code = Code(m, rng)   # FIXED: drawn before the adversary acts
    # 1) the fixed code is good for inputs drawn independently of it
    ok_inputs, n_in = 0, 6
    worst = -1.0
    for _ in range(n_in):
        X = [rng.randrange(M) for _ in range(N)]
        S = sorted(set(X))
        okB = True
        for a in S:
            others = [y for y in S if y != a]
            P = [a] + rng.sample(others, (rho - 1) // 2)
            while len(P) < rho:
                z = rng.randrange(M)
                if z not in P:
                    P.append(z)
            for xk in S:
                if xk not in P:
                    s = proj_sum(code, P, xk)
                    worst = max(worst, s)
                    okB &= s <= 0.5
        ok_inputs += okB
    print("    N=%d rho=%d m=%d: max <w_P,k_x> over independent inputs = %.3f" % (N, rho, m, worst))
    check(ok_inputs == n_in, "fixed code satisfies condition (B) on %d/%d inputs drawn independently of it" % (ok_inputs, n_in))
    # 2) adversary: knows the code, picks a, a leaking key x and P = {a} u P' greedily
    pool, seen = [], set()
    while len(pool) < 20000:
        z = rng.randrange(M)
        if z not in seen:
            seen.add(z)
            pool.append(z)
    a = pool[0]
    best = (-1.0, None, None)
    for x in pool[1:40]:
        if x % 2 == 0:
            continue  # leaking key is unmarked (odd); probe members p need -a-p even (marked)
        cands = [p for p in pool[1:] if p != x and ((-a - p) % M) % 2 == 0]
        cands.sort(key=lambda p: -code.ip(p, x))
        cands = cands[:300]
        P = [a]
        for _ in range(rho - 1):
            bp, bs = None, -1e9
            for p in cands:
                if p in P:
                    continue
                s = proj_sum(code, P + [p], x)
                if s > bs:
                    bs, bp = s, p
            P.append(bp)
        s = proj_sum(code, P, x)
        if s > best[0]:
            best = (s, x, P)
    s, x, P = best
    G = [[code.ip(y, z) for z in P] for y in P]
    s_exact = sum(solve_frac(G, [code.ip(y, x) for y in P]))
    print("    greedy adversary (pool 20000, 300 candidates): <w_P, k_x> = %.4f exactly; needed <= 1/2" % float(s_exact))
    check(s_exact > Fraction(1, 2), "a probe set chosen after the code violates condition (B) at the same m")
    fails, trials = 0, 300
    for _ in range(trials):
        fc = Code(m, rng)
        if proj_sum(fc, P, x) > 0.5:
            fails += 1
    print("    same (P, x) with fresh codes: violation in %d / %d draws (Hoeffding bound e^{-m/16rho} = %.1e)"
          % (fails, trials, math.exp(-m / (16 * rho))))
    check(fails == 0, "fresh codes: condition (B) never violated for the adversarial pattern")
    # 3) literal FullHead consequence on a legitimate input.  Public input-dependent
    #    pipeline rule: P_v = [v] + sorted{-v-y : y in supp X, y != v, y even}.
    ys = sorted(((-a - p) % M) for p in P[1:])
    X = [a] + ys + [x] * (N - 1 - len(ys))
    S = sorted(set(X))
    rule = lambda v: ([v] + sorted(((-v - y) % M) for y in S if y != v and y % 2 == 0))[:rho]
    probes = {v: rule(v) for v in S}
    assert probes[a][0] == a and sorted(probes[a][1:]) == sorted(P[1:])
    m2 = math.ceil(16 * math.log(3 * N * N / eta))
    ps = PB1Pass(N, M, X, lambda v: v, probes, m, m2, rng)
    ps.code = code    # the fixed code
    ps._calibrate()
    r = ps.run_row(a, "full", 48)
    tru_any = any(((-a - y) % M) in set(X) for y in set(X))
    false_pres = [p for p in probes[a][1:] if r["present"][p]]
    print("    input: row a, %d probe-generating rows, key x with multiplicity %d; certificate (B): %s"
          % (len(ys), X.count(x), ps.cert_at(48)[1]))
    print("    FullHead g=48 with the fixed code: %d absent candidates decoded present (e.g. %s); true bit of a: %s"
          % (len(false_pres), false_pres[:2], tru_any))
    check(len(false_pres) > 0 and not tru_any,
          "fixed code: literal FullHead run decodes an absent candidate as present, so row a outputs a false YES")
    # 4) fresh codes drawn after this input decode correctly
    good, reps = 0, 4
    for _ in range(reps):
        fp = PB1Pass(N, M, X, lambda v: v, probes, m, m2, rng)
        rr = fp.run_row(a, "full", 48)
        good += (rr["wrong"] == 0 and all(fp.cert_at(48)))
    check(good == reps, "fresh codes drawn after this input: %d/%d exact decodes with all certificates" % (good, reps))


# ==========================================================================
# S3  Sparse Probe Machine interpreter and the hash-partition pipeline
# ==========================================================================
class SPM:
    """Rows are simulated per distinct value (identical inputs give identical rows).
    Publications: (key, payload) with payload an int/Fraction (summed), a tuple
    (summed coordinatewise) or ('item', v) (set read).  Requests:
      ('count', key) ('sum', key) ('set', key) ('prefix', family, threshold).
    Every request is answerable from a hash table / sorted array built from the
    publications: this is what makes the machine sparse-simulable."""

    def __init__(self, X):
        self.cnt = Counter(X)
        self.vals = sorted(self.cnt)
        self.st = dict(layers=0, max_read=0, max_logic=0, total_work=0, max_pub=0)

    def layer(self, states, publish, request, update):
        table, fam = {}, {}
        work = 0
        for x in self.vals:
            pubs = publish(states[x])
            self.st["max_pub"] = max(self.st["max_pub"], len(pubs))
            n = self.cnt[x]
            for key, pay in pubs:
                e = table.get(key)
                if e is None:
                    e = table[key] = [0, None, set()]
                e[0] += n
                if isinstance(pay, tuple) and pay and pay[0] == "item":
                    e[2].add(pay[1])
                    work += 1
                elif isinstance(pay, tuple):
                    if e[1] is None:
                        e[1] = [0] * len(pay)
                    for i, v in enumerate(pay):
                        e[1][i] += n * v
                    work += len(pay)
                else:
                    e[1] = (e[1] or 0) + n * pay
                    work += 1
                if isinstance(key, tuple) and key and key[0] == "ord":
                    fam.setdefault("ord", []).append((key[1], n * pay))
        pref = {}
        for f, lst in fam.items():
            lst.sort()
            acc, keys, sums = 0, [], []
            for k, v in lst:
                keys.append(k)
                sums.append(acc)
                acc += v
            pref[f] = (keys, sums, acc)
        new = {}
        for x in self.vals:
            ans, words = [], 0
            for rq in request(states[x]):
                kind = rq[0]
                if kind == "count":
                    e = table.get(rq[1])
                    ans.append(e[0] if e else 0)
                    words += 1
                elif kind == "sum":
                    e = table.get(rq[1])
                    s = e[1] if e else None
                    ans.append(s)
                    words += len(s) if isinstance(s, list) else 1
                elif kind == "set":
                    e = table.get(rq[1])
                    s = sorted(e[2]) if e else []
                    ans.append(s)
                    words += max(1, len(s))
                elif kind == "prefix":
                    keys, sums, _ = pref[rq[1]]
                    lo, hi = 0, len(keys)
                    while lo < hi:  # first index with key >= threshold
                        mid = (lo + hi) // 2
                        if keys[mid] < rq[2]:
                            lo = mid + 1
                        else:
                            hi = mid
                    ans.append(sums[lo] if lo < len(keys) else pref[rq[1]][2])
                    words += 1
            new[x], ops = update(states[x], ans)
            self.st["max_read"] = max(self.st["max_read"], words)
            self.st["max_logic"] = max(self.st["max_logic"], ops)
            work += words + ops
        self.st["layers"] += 1
        self.st["total_work"] += work
        return new


def spm_match3(X, M, seed):
    """All-target reuse Match3 mod M on the SPM: the best hash-partition pipeline.
    L1 multiplicities; L2 distinct count d and distinct rank (prefix read);
    L3 near-additive buckets, rank-assigned bucket-pair workers read <= 11
    bucket sets and check all pairs; L4 summed hit bitmaps per target bucket."""
    rng = random.Random(seed)
    spm = SPM(X)
    st = {x: {"x": x} for x in spm.vals}
    hsh = AffineHash(M, 1, rng)

    def upd1(s, ans):
        s = dict(s)
        s["n"] = ans[0]
        return s, 1
    st = spm.layer(st, lambda s: [(("val", s["x"]), 1)], lambda s: [("count", ("val", s["x"]))], upd1)

    def pub2(s):
        f = Fraction(1, s["n"])
        return [(("all",), f), (("ord", s["x"]), f)]

    def upd2(s, ans):
        s = dict(s)
        d = int(ans[0])
        s["d"], s["rank"] = d, int(ans[1])
        q = 1
        while (q + 1) * (q + 2) // 2 <= d:
            q += 1
        s["q"] = q
        s["b"] = hsh.h(s["x"], q)
        return s, 4 + q
    st = spm.layer(st, pub2, lambda s: [("sum", ("all",)), ("prefix", "ord", s["x"])], upd2)

    def task_of(rank, q):
        # tasks = unordered bucket pairs u <= v in lexicographic order
        idx = rank
        for u in range(q):
            row = q - u
            if idx < row:
                return u, u + idx
            idx -= row
        return None

    def req3(s):
        rq = [("set", ("bkt", s["b"]))]
        tk = task_of(s["rank"], s["q"])
        if tk is not None:
            u, v = tk
            rq.append(("set", ("bkt", u)))
            rq.append(("set", ("bkt", v)))
            for tb in hsh.targets(u, v, s["q"]):
                rq.append(("set", ("bkt", tb)))
        return rq

    def upd3(s, ans):
        s = dict(s)
        own = ans[0]
        s["idx"] = own.index(s["x"])
        ops = len(own)
        s["hits"] = {}
        tk = task_of(s["rank"], s["q"])
        if tk is not None:
            u, v = tk
            Bu, Bv = ans[1], set(ans[2])
            tbs = hsh.targets(u, v, s["q"])
            for tb, Bt in zip(tbs, ans[3:]):
                bits = [0] * len(Bt)
                for i, t in enumerate(Bt):
                    for y in Bu:
                        ops += 1
                        if (-t - y) % M in Bv:
                            bits[i] = 1
                            break
                if any(bits):
                    s["hits"][tb] = tuple(bits)
        return s, ops
    st = spm.layer(st, lambda s: [(("bkt", s["b"]), ("item", s["x"]))], req3, upd3)

    def pub4(s):
        return [(("hit", tb), bits) for tb, bits in s["hits"].items()]

    def upd4(s, ans):
        s = dict(s)
        bm = ans[0]
        s["out"] = bool(bm is not None and bm[s["idx"]] > 0)
        return s, 1
    st = spm.layer(st, pub4, lambda s: [("sum", ("hit", s["b"]))], upd4)
    return [st[x]["out"] for x in X], spm.st


def s3():
    print("\nS3  SPM interpreter: hash-partition pipeline for all-target reuse Match3 mod N^4")
    rng = random.Random(31337)
    total = bad = 0
    yes = 0
    fams = Counter()
    for N in (8, 12, 16, 24, 32, 48, 64):
        M = N ** 4
        for rep in range(6):
            kind = rep % 6
            if kind == 0:
                X = [rng.randrange(M) for _ in range(N)]
                name = "random"
            elif kind == 1:
                X = [rng.randrange(M) for _ in range(N - 3)]
                a0, y0 = rng.randrange(M), rng.randrange(M)
                X += [a0, y0, (-a0 - y0) % M]
                name = "planted"
            elif kind == 2:
                vals = [rng.randrange(M) for _ in range(rng.choice([1, 2, 3, 5]))]
                X = [rng.choice(vals) for _ in range(N)]
                name = "heavy-dup"
            elif kind == 3:
                y0 = rng.randrange(M)
                X = [y0, (-2 * y0) % M] + ([M // 3] if M % 3 == 0 else []) + [rng.randrange(M) for _ in range(N)]
                X = X[:N]
                name = "reuse"
            elif kind == 4:  # additive structure: arithmetic progression (many YES rows)
                s0, dlt = rng.randrange(M), rng.randrange(1, M)
                X = [(s0 + i * dlt) % M for i in range(N)]
                X[-1] = (-X[0] - X[1]) % M
                name = "progression"
            else:  # many planted triples sharing elements
                X = []
                while len(X) < N:
                    a0, y0 = rng.randrange(M), rng.randrange(M)
                    X += [a0, y0, (-a0 - y0) % M]
                X = X[:N]
                name = "dense-planted"
            rng.shuffle(X)
            out, st = spm_match3(X, M, rng.randrange(1 << 30))
            tru = brute(X, M)
            total += 1
            fams[name] += 1
            yes += sum(tru)
            if out != tru:
                bad += 1
    check(bad == 0, "SPM pipeline equals brute force on %d inputs (%d YES rows; families %s)"
          % (total, yes, dict(fams)))


# ==========================================================================
# S4  3SUM -> all-target reuse Match3 mod N^4
# ==========================================================================
def three_sum_instance(n, rng, plant):
    U = n ** 3
    A = [rng.randint(-U, U) for _ in range(n)]
    B = [rng.randint(-U, U) for _ in range(n)]
    C = [rng.randint(-U, U) for _ in range(n)]
    if plant:
        for _ in range(50):
            i, j = rng.randrange(n), rng.randrange(n)
            c = -(A[i] + B[j])
            if -U <= c <= U:
                C[rng.randrange(n)] = c
                break
    return A, B, C, U


def tag(A, B, C, U, N):
    M = N ** 4
    T = 2 * U
    return [(a + T) % M for a in A] + [(b + 3 * T) % M for b in B] + [(c - 4 * T) % M for c in C], M


def s4():
    print("\nS4  3SUM (values |v| <= n^3) -> all-target reuse Match3 mod N^4, N = 3n")
    rng = random.Random(4242)
    lemma_bad = e2e_bad = cnt = yes = 0
    for n in (3, 4, 5, 8, 11, 16, 21):
        N = 3 * n
        for rep in range(8):
            A, B, C, U = three_sum_instance(n, rng, plant=(rep % 2 == 0))
            X, M = tag(A, B, C, U, N)
            truth = any(a + b + c == 0 for a in A for b in B for c in C)
            cls = [0] * n + [1] * n + [2] * n
            # tag lemma: every zero triple (index reuse allowed) has one row of each class
            for i in range(N):
                for j in range(N):
                    for k in range(N):
                        if (X[i] + X[j] + X[k]) % M == 0 and sorted((cls[i], cls[j], cls[k])) != [0, 1, 2]:
                            lemma_bad += 1
            out, _ = spm_match3(X, M, rng.randrange(1 << 30))
            cnt += 1
            yes += truth
            if any(out) != truth or out != brute(X, M):
                e2e_bad += 1
    check(lemma_bad == 0, "tag lemma: every zero-sum triple mod N^4 (reuse allowed) uses one A, one B, one C row")
    check(e2e_bad == 0, "3SUM decided through the SPM solver on %d instances (%d YES), all-target bits exact" % (cnt, yes))


# ==========================================================================
# S5  work accounting
# ==========================================================================
def fit_slope(xs, ys):
    lx = [math.log(v) for v in xs]
    ly = [math.log(v) for v in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


def s5():
    print("\nS5  Work accounting")
    rng = random.Random(55)
    Ns, reads, logics, works = [], [], [], []
    print("    (a) S3 pipeline on random inputs:   N   max-read  max-logic  total-work  work/N^2")
    for N in (64, 128, 256, 512, 1024, 2048):
        M = N ** 4
        X = [rng.randrange(M) for _ in range(N)]
        out, st = spm_match3(X, M, rng.randrange(1 << 30))
        assert out == brute(X, M)
        Ns.append(N)
        reads.append(st["max_read"])
        logics.append(st["max_logic"])
        works.append(st["total_work"])
        print("        %6d %9d %10d %11d %9.3f" % (N, st["max_read"], st["max_logic"], st["total_work"], st["total_work"] / N ** 2))
    sr, sl, sw = fit_slope(Ns, reads), fit_slope(Ns, logics), fit_slope(Ns, works)
    print("        log-log slopes: read %.3f, logic %.3f, total work %.3f" % (sr, sl, sw))
    check(0.4 < sr < 0.6 and 0.85 < sl < 1.15 and 1.85 < sw < 2.15,
          "read width ~ N^0.5, per-row logic ~ N = read^2, simulation work ~ N^2 (sharp point of Thm PB3)")
    # (b) light-logic target-centric refinement with occupancy probes
    print("    (b) target-centric dyadic refinement (occupancy probes only):  N   probes/target  /N")
    ratios = []
    for N in (256, 512, 1024, 2048, 4096):
        M = N ** 4
        X = [rng.randrange(M) for _ in range(N)]
        hsh = AffineHash(M, 1, rng)
        rx = {x: hsh.r(x) for x in X}
        tot = 0
        targets = X[:8]
        kmax = math.ceil(math.log2(64 * N * N))
        for a in targets:
            alive = {0}
            probes = 0
            for k in range(1, kmax + 1):
                q = 1 << k
                occ = {(q * rx[x]) // hsh.P for x in X}
                ha = (q * rx[a]) // hsh.P
                tw = [hsh.t(w, q) for w in range(3)]
                nxt = set()
                for b0 in alive:
                    for b in (2 * b0, 2 * b0 + 1):
                        probes += 1
                        if b not in occ:
                            continue
                        partners = {(t - c - ha - b) % q for t in tw for c in range(3)}
                        probes += len(partners)
                        if partners & occ:
                            nxt.add(b)
                alive = nxt
                if not alive:
                    break
            tot += probes
        pt = tot / len(targets)
        ratios.append(pt / N)
        print("        %6d %14.0f %6.1f" % (N, pt, pt / N))
    check(max(ratios) / min(ratios) < 1.6, "light-logic refinement costs Theta(N) occupancy probes per target (ratio spread %.2f)"
          % (max(ratios) / min(ratios)))


if __name__ == "__main__":
    t0 = time.time()
    which = sys.argv[1:] or ["s1", "s1b", "s2", "s3", "s4", "s5"]
    for name in which:
        globals()[name]()
    print("\n%s  (%d failure(s), %.0fs)" % ("ALL CHECKS PASS" if not FAILS else "FAILURES", len(FAILS), time.time() - t0))
    sys.exit(1 if FAILS else 0)
