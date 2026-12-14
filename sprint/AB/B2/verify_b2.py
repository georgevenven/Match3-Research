#!/usr/bin/env python3
"""
verify_b2.py -- stdlib-only checks for sprint/AB/B2/REPORT.md

Run:  python3 verify_b2.py          (a few minutes; transcript in tests.txt)

S1  Random-universe statistics: R_U against |U|^2/M, additive triples inside U,
    and how Sidon random N-subsets of U are (the "sparse Sidon" family).
S2  Certify the code-addressed multi-probe head on ALL (a, x) in U x U:
    exact off-set score gap, exact G_P >= (m/2) I by an LDL^T check in
    rationals, and the copy-head gap.
S3  End-to-end exact simulation of the depth-1, two-head PosFree model
    under FullHead (`fixed R`) and RealHead (`outputGrid R`) on a 2^-g grid,
    compared with brute force: random multisets, heavy duplicates, sparse
    Sidon with planted isolated hits, adversarial maximal-candidate rows,
    and index-reuse witnesses (3a = 0, a + 2y = 0).
S4  Code length needed by the calibrated multi-probe query against the probe-set
    size r. It grows linearly in r; the per-address heads cost r^2.
S5  Filter composition on sparse Sidon inputs: saturation of cheap residue
    filters, count-level versus identity-level AND, and the candidate-list
    profile of identity-tracking bucket refinement.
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
    if not cond:
        FAILS.append(msg)


# --------------------------------------------------------------------------
# exact helpers
# --------------------------------------------------------------------------
def dexp(fr):
    """exp of a Fraction, as a Decimal with 200 significant digits."""
    return (Decimal(fr.numerator) / Decimal(fr.denominator)).exp()


def floor_exp_scaled(t, bits):
    """floor(exp(t) * 2^bits) for a rational t, plus a tie flag.  exp(0) = 1 is
    exact; for rational t != 0, exp(t) is transcendental (Lindemann), so the
    200-digit Decimal value can only mislead the floor if it lies within
    1e-150 of an integer; that case is flagged."""
    if t == 0:
        return 1 << bits, False
    v = dexp(t) * (Decimal(2) ** bits)
    f = v.to_integral_value(rounding=ROUND_FLOOR)
    frac = v - f
    return int(f), (frac < Decimal("1e-150") or frac > 1 - Decimal("1e-150"))


def solve_frac(A, b):
    """Exact Gaussian elimination over the rationals."""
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
    """True iff G - tau*I is positive definite (exact LDL^T in rationals)."""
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


def is_pd_float(G, tau):
    n = len(G)
    A = [[float(G[i][j]) - (tau if i == j else 0.0) for j in range(n)] for i in range(n)]
    for c in range(n):
        if A[c][c] <= 0:
            return False
        for i in range(c + 1, n):
            f = A[i][c] / A[c][c]
            for j in range(c, n):
                A[i][j] -= f * A[c][j]
    return True


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    f = 3
    while f * f <= n:
        if n % f == 0:
            return False
        f += 2
    return True


def primes_near(target, k, avoid=()):
    out, d = [], 0
    while len(out) < k:
        for c in (target + d, target - d):
            if c > 2 and is_prime(c) and c not in out and c not in avoid:
                out.append(c)
                if len(out) == k:
                    break
        d += 1
    return out


def brute(X, M):
    S = set(X)
    return [any(((-a - y) % M) in S for y in S) for a in X]


def is_sidon(X, M):
    seen = set()
    xs = sorted(set(X))
    for i, y in enumerate(xs):
        for z in xs[i:]:
            s = (y + z) % M
            if s in seen:
                return False
            seen.add(s)
    return True


# --------------------------------------------------------------------------
# +-1 codes stored as bit masks (bit t set  <=>  coordinate t is -1)
# --------------------------------------------------------------------------
class Code:
    def __init__(self, keys, m, rng):
        self.m = m
        self.bits = {x: rng.getrandbits(m) for x in keys}
        self._pm = {}

    def ip(self, x, y):
        return self.m - 2 * (self.bits[x] ^ self.bits[y]).bit_count()

    def pm(self, x):
        v = self._pm.get(x)
        if v is None:
            b = self.bits[x]
            v = [1 - 2 * ((b >> t) & 1) for t in range(self.m)]
            self._pm[x] = v
        return v


# --------------------------------------------------------------------------
# Public-support instance: universe U, candidate sets P_a, code, parameters
# --------------------------------------------------------------------------
class Instance:
    QBITS = 30  # grid bits of the stored query coefficients beta

    def __init__(self, N, usize, m, seed, kind="random"):
        t0 = time.time()
        rng = random.Random(seed)
        self.N, self.M = N, N ** 4
        self.kind = kind
        M = self.M
        if kind == "random":
            extras = set()
            if M % 3 == 0:
                extras.add(M // 3)  # 3a = 0 (mod M): witness j = k = i
            while len(extras) < 7:  # a + 2y = 0: witness j = k
                y = rng.randrange(1, M)
                extras.add(y)
                extras.add((-2 * y) % M)
            U = set(extras)
            while len(U) < usize:
                U.add(rng.randrange(M))
        else:  # greedy random Sidon universe mod M (every sum y+z, y<=z, distinct)
            U, sums, tries = set(), set(), 0
            while len(U) < usize and tries < 200000:
                tries += 1
                x = rng.randrange(M)
                if x in U:
                    continue
                new = [(x + u) % M for u in U] + [(2 * x) % M]
                if len(set(new)) == len(new) and not (set(new) & sums):
                    U.add(x)
                    sums.update(new)
            extras = set()
        self.U = sorted(U)
        self.Uset = U
        rep = Counter((y + z) % M for y in self.U for z in self.U)
        self.R_all = max(rep.values())
        self.L = {a: [y for y in self.U if (-a - y) % M in U] for a in self.U}
        if kind != "random":  # index-reuse witnesses that happen to exist in U
            for a in self.U:
                for y in self.L[a]:
                    z = (-a - y) % M
                    if len({a, y, z}) < 3:
                        extras.update((a, y, z))
        self.extras = sorted(extras)
        self.r_star = max(len(v) for v in self.L.values())
        self.P = {a: sorted(set(self.L[a]) | {a}) for a in self.U}
        self.idx = {a: {y: i for i, y in enumerate(self.P[a])} for a in self.U}
        self.rho = max(len(p) for p in self.P.values())
        self.code = Code(self.U, m, rng)
        self.m = m
        self._calibrate()
        self.build_time = time.time() - t0

    def _calibrate(self):
        code, N, M, m = self.code, self.N, self.M, self.m
        # Gram matrices and exact min-norm calibrated coefficients alpha:
        # q_a/lambda = K_P G_P^{-1} 1  gives score exactly 1 on every y in P_a.
        self.G, alpha = {}, {}
        for a in self.U:
            Pa = self.P[a]
            G = [[code.ip(y, z) for z in Pa] for y in Pa]
            self.G[a] = G
            alpha[a] = solve_frac(G, [1] * len(Pa))
        # normalized off-set ratio  rho_off = max_{a, x notin P_a} <w_a, k_x>
        rho_off = -1.0
        for a in self.U:
            Pa, al = self.P[a], [float(v) for v in alpha[a]]
            Ps = set(Pa)
            for x in self.U:
                if x in Ps:
                    continue
                v = sum(c * code.ip(y, x) for c, y in zip(al, Pa))
                if v > rho_off:
                    rho_off = v
        self.rho_off = rho_off
        # head-1 gap target Gamma1 and scale lambda (dyadic, rounded up)
        self.Gamma1 = math.log(32 * N * N)
        lam_f = (self.Gamma1 + 0.05) / (1.0 - rho_off)  # +0.05 absorbs float rho_off and beta rounding
        self.lam = Fraction(math.ceil(lam_f * 1024), 1024)
        den = 1 << self.QBITS
        self.qden = den
        self.beta_num = {}
        for a in self.U:
            self.beta_num[a] = [round(self.lam * al * den) for al in alpha[a]]
        # exact realized head-1 scores S(a,x)/qden (before the -lambda shift)
        self.Tin, self.Toff = {}, {}
        min_gap = None
        max_in_dev = Fraction(0)
        for a in self.U:
            Pa, nb = self.P[a], self.beta_num[a]
            Ps = set(Pa)
            tin = [Fraction(sum(n * code.ip(y, x) for n, y in zip(nb, Pa)), den) for x in Pa]
            toff = None
            for x in self.U:
                if x in Ps:
                    continue
                v = sum(n * code.ip(y, x) for n, y in zip(nb, Pa))
                if toff is None or v > toff:
                    toff = v
            toff = Fraction(toff, den) if toff is not None else None
            self.Tin[a] = [t - self.lam for t in tin]                      # shifted logits
            self.Toff[a] = (toff - self.lam) if toff is not None else None  # shifted
            for t in tin:
                max_in_dev = max(max_in_dev, abs(t - self.lam))
            if toff is not None:
                g = min(tin) - toff
                min_gap = g if min_gap is None else min(min_gap, g)
        self.min_gap1 = min_gap
        self.max_in_dev = max_in_dev
        # sigma_min: exact certificate G_P >= (m/2) I for all P_a
        self.sigma_ok = all(is_pd_exact(self.G[a], Fraction(m, 2)) for a in self.U)
        # copy head
        Us = self.U
        dpair = 0
        for i, x in enumerate(Us):
            for y in Us[i + 1:]:
                v = abs(code.ip(x, y))
                if v > dpair:
                    dpair = v
        self.dpair = dpair
        self.Gamma2 = math.log(8 * N * M)
        self.lam2 = Fraction(math.ceil(self.Gamma2 / (m - dpair) * 2 ** 16), 2 ** 16)
        self.gap2 = self.lam2 * (m - dpair)
        # largest stored query coordinate |sum_y beta_y k_y[t]| <= sum |beta|
        self.max_q = max(Fraction(sum(abs(n) for n in self.beta_num[a]), den) for a in self.U)


# --------------------------------------------------------------------------
# One row of the depth-1 model: two heads then act (the decoder)
# --------------------------------------------------------------------------
def head_weights_full(logits, cnt, g):
    """FullHead: E_x = q(exp t_x); Z = sum_j E_j; w_x = q(E_x / Z).
    Returns integer numerators W_x = w_x * 2^g and a tie flag."""
    E, tie = {}, False
    for x, t in logits.items():
        E[x], tf = floor_exp_scaled(t, g)
        tie |= tf
    ZG = sum(cnt[x] * E[x] for x in logits)
    W = {x: (E[x] << g) // ZG for x in logits}
    return W, tie


def head_real_exps(logits, H=320):
    """EH_x = floor(exp(t_x) 2^H): exp(t_x) 2^H lies in [EH_x, EH_x + 1).  The
    RealHead floor below is certified by an interval argument, not by these."""
    return {x: floor_exp_scaled(t, H)[0] for x, t in logits.items()}


def real_floor(groups, pmlists, t_coord, g, num, den, C, vmax):
    """Certified RealHead coordinate q(sum e_x v_x / sum e_x) * 2^g.
    groups: list of (exact logit, [(c_x, x)]) ; exact path when every group has
    the same mean value (then the average is that rational exactly, for any
    exponentials); otherwise Lindemann-Weierstrass rules out an exact grid hit,
    and the approximate floor is certified unless the error interval
    |r - num/den| <= 2*C*vmax/den contains a grid point.  Returns (value, tie)."""
    qv, rem = divmod(num << g, den)
    lim = 2 * C * vmax * (1 << g) + 1
    if lim < rem < den - lim:
        return qv, False
    # possible exact structure: all group means equal?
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


def row_output(inst, cnt, a, prim, g):
    code, m, M, N = inst.code, inst.m, inst.M, inst.N
    xs = list(cnt)
    G = 1 << g
    Pa, nb, den = inst.P[a], inst.beta_num[a], inst.qden
    # head 1 (multi-probe): logits  <q_a, k_x> - lambda  (lambda via the constant coordinate)
    t1 = {x: Fraction(sum(n * code.ip(y, x) for n, y in zip(nb, Pa)), den) - inst.lam for x in xs}
    # head 2 (copy): logits  lambda2 * (<k_a, k_x> - m)
    t2 = {x: inst.lam2 * (code.ip(a, x) - m) for x in xs}
    ties = 0
    if prim == "full":
        W1, tf1 = head_weights_full(t1, cnt, g)
        W2, tf2 = head_weights_full(t2, cnt, g)
        ties += tf1 + tf2
        # FullHead output coordinate t is sum_j q(w_j * (+-1)) = sum_x c_x w_x k_x[t] exactly,
        # so K_P^T o = sum_x c_x w_x <k_y, k_x>.
        bvec = [Fraction(sum(cnt[x] * W1[x] * code.ip(y, x) for x in xs), G) for y in Pa]
        ahat = Fraction(sum(cnt[x] * W2[x] * x for x in xs), G)
    else:
        E1 = head_real_exps(t1)
        E2 = head_real_exps(t2)
        C = sum(cnt.values())
        den1 = sum(cnt[x] * E1[x] for x in xs)
        coef = [(cnt[x] * E1[x], code.pm(x)) for x in xs]
        byl = {}
        for x in xs:
            byl.setdefault(t1[x], []).append(x)
        o = []
        lim = 2 * C * (1 << g) + 1
        for t in range(m):
            num = 0
            for ce, pm in coef:
                num += ce if pm[t] > 0 else -ce
            qv, rem = divmod(num << g, den1)
            if not (lim < rem < den1 - lim):
                groups = [(lv, [(cnt[x], code.pm(x)[t]) for x in mem]) for lv, mem in byl.items()]
                qv, tf = real_floor(groups, None, t, g, num, den1, C, 1)
                ties += tf
            o.append(qv)  # o_t * 2^g  (RealHead: one rounding of the exact average)
        bvec = []
        for y in Pa:
            pmy = code.pm(y)
            bvec.append(Fraction(sum(o[t] if pmy[t] > 0 else -o[t] for t in range(m)), G))
        den2 = sum(cnt[x] * E2[x] for x in xs)
        num2 = sum(cnt[x] * E2[x] * x for x in xs)
        byl2 = {}
        for x in xs:
            byl2.setdefault(t2[x], []).append(x)
        groups2 = [(lv, [(cnt[x], x) for x in mem]) for lv, mem in byl2.items()]
        a2, tf = real_floor(groups2, None, None, g, num2, den2, C, M)
        ties += tf
        ahat = Fraction(a2, G)
    # ---------------- act: decoder (only raw = (o, ahat) and public tables) ---------
    a_dec = math.floor(ahat + Fraction(1, 2))
    copy_err = abs(ahat - a)
    if a_dec != a:
        return None, {"copy_fail": True, "copy_err": copy_err, "ties": ties}
    uhat = solve_frac(inst.G[a], bvec)
    tin = inst.Tin[a]
    T_hi = max(tin)
    zmax = N * dexp(T_hi)
    if inst.Toff[a] is not None:
        zmax += N * dexp(inst.Toff[a])
    theta = [Fraction(dexp(ty) / zmax) / 2 for ty in tin]
    present = [u >= th for u, th in zip(uhat, theta)]
    # decode quality vs truth: present candidates need uhat/theta >= 1, absent < 1
    wrong = 0
    pmin, amax = None, Fraction(0)
    for y, u, th, pr in zip(Pa, uhat, theta, present):
        truth = y in cnt
        if pr != truth:
            wrong += 1
        if truth:
            pmin = u / th if pmin is None else min(pmin, u / th)
        else:
            amax = max(amax, abs(u) / th)
    S = (-a) % M
    ix = inst.idx[a]
    yes = any(present[ix[y]] and present[ix[(S - y) % M]] for y in inst.L[a])
    return yes, {"copy_fail": False, "copy_err": copy_err, "ties": ties,
                 "pmin": pmin, "amax": amax, "wrong_presence": wrong,
                 "ncand_present": sum(1 for y in Pa if y in cnt)}


def run_input(inst, X, prim, g):
    cnt = Counter(X)
    outs, diag = {}, []
    for a in cnt:
        outs[a], d = row_output(inst, cnt, a, prim, g)
        diag.append(d)
    return [outs[x] for x in X], diag


# --------------------------------------------------------------------------
# test-input families
# --------------------------------------------------------------------------
def triples_in(inst):
    """all (a, y, z) in U^3 with a + y + z = 0 (mod M), as sorted tuples."""
    M, Us = inst.M, inst.Uset
    out = set()
    for a in inst.U:
        for y in inst.L[a]:
            z = (-a - y) % M
            if z in Us:
                out.add(tuple(sorted((a, y, z))))
    return sorted(out)


def make_inputs(inst, rng, per=12):
    N, M, U = inst.N, inst.M, inst.U
    tri = triples_in(inst)
    fams = []
    # T1 random multisets (with replacement)
    for _ in range(per):
        fams.append(("random-multiset", [rng.choice(U) for _ in range(N)]))
    # T2 heavy duplicates with a planted triple
    for _ in range(per if tri else 0):
        t = rng.choice(tri)
        d = rng.randint(1, 3)
        vals = list(t) + [rng.choice(U) for _ in range(d)]
        X = [rng.choice(vals) for _ in range(N - len(vals))] + vals
        rng.shuffle(X)
        fams.append(("dup+planted", X))
    # T3 sparse Sidon base + 1 or 2 planted isolated hits
    for k in range(per):
        while True:
            base = rng.sample(U, N)
            if is_sidon(base, M):
                break
        X = base[:]
        hits = (1 + (k % 2)) if tri else 0
        pos = rng.sample(range(N), 3 * hits)
        for h in range(hits):
            t = rng.choice([t for t in tri if len(set(t)) == 3] or tri)
            for j in range(3):
                X[pos[3 * h + j]] = t[j]
        fams.append(("sidon+%d-hit" % hits, X))
    tri3 = [t for t in tri if len(set(t)) == 3]
    # T4 adversarial: row a* with the largest candidate set, half of every pair present
    astar = max(U, key=lambda a: len(inst.L[a]))
    S = (-astar) % M
    pairs = sorted({tuple(sorted((y, (S - y) % M))) for y in inst.L[astar]})
    for k in range(per):
        half = [p[rng.randrange(2)] for p in pairs]
        X = [astar] + half[: N - 2]
        if k % 2 == 1 and pairs:
            X[-1] = pairs[0][0]
            X.append(pairs[0][1])  # completes one witness pair -> a* is YES
        while len(X) < N:
            X.append(rng.choice(U))
        X = X[:N]
        fams.append(("adversarial-a*" + ("-yes" if k % 2 else "-no"), X))
    # T5 index-reuse witnesses from the planted extras (3a = 0, a + 2y = 0)
    ex = inst.extras
    for _ in range(max(4, per // 2) if ex else 0):
        X = [rng.choice(ex) for _ in range(3)] + [rng.choice(U) for _ in range(N - 3)]
        rng.shuffle(X)
        fams.append(("reuse-extras", X))
    return fams


def suite3(inst, prims_g, per, seed):
    rng = random.Random(seed)
    inputs = make_inputs(inst, rng, per)
    for prim, g in prims_g:
        t0 = time.time()
        ok = tot = yes = rows = 0
        ties = copyfail = wrongp = 0
        pmin, amax, maxcopy, maxcand = None, Fraction(0), Fraction(0), 0
        byfam = Counter()
        for fam, X in inputs:
            truth = brute(X, inst.M)
            got, diag = run_input(inst, X, prim, g)
            tot += 1
            rows += len(X)
            yes += sum(truth)
            if got == truth:
                ok += 1
                byfam[fam] += 1
            for d in diag:
                ties += d["ties"]
                if d["copy_fail"]:
                    copyfail += 1
                    continue
                wrongp += d["wrong_presence"]
                maxcopy = max(maxcopy, d["copy_err"])
                maxcand = max(maxcand, d["ncand_present"])
                pmin = d["pmin"] if pmin is None else min(pmin, d["pmin"])
                amax = max(amax, d["amax"])
        fams = Counter(f for f, _ in inputs)
        print("  [%s, g=%d] inputs %d/%d exact (%d rows, %d YES rows); families: %s" % (
            prim, g, ok, tot, rows, yes,
            ", ".join("%s %d/%d" % (f, byfam[f], fams[f]) for f in sorted(fams))))
        print("      presence errors %d, copy failures %d, rounding-tie flags %d, max |ahat-a| = %.3g; "
              "decode: min uhat/theta over present = %.3f (>=1 needed), max |uhat|/theta over absent = %.2e "
              "(<1 needed); max present candidates/row = %d; %.1fs" % (
                  wrongp, copyfail, ties, float(maxcopy), float(pmin), float(amax), maxcand, time.time() - t0))
        check(ok == tot and wrongp == 0 and copyfail == 0 and ties == 0,
              "S3 %s g=%d: all %d inputs exact vs brute force, presence decoded exactly" % (prim, g, tot))


def report_instance(inst, gs):
    N, M, m = inst.N, inst.M, inst.m
    print("  N=%d M=N^4=%d |U|=%d  R_U(all s)=%d  r*=max_a|L(a)|=%d  rho=max|P_a|=%d  "
          "(mean rep |U|^2/M=%.2f)" % (N, M, len(inst.U), inst.R_all, inst.r_star, inst.rho,
                                       len(inst.U) ** 2 / M))
    print("  code length m=%d; off-set ratio rho_off=%.3f (<1 needed; theorem uses 1/2); "
          "lambda=%.3f; Gamma1=ln(32N^2)=%.3f" % (m, inst.rho_off, float(inst.lam), inst.Gamma1))
    print("  realized min(in-set) - max(off-set) score gap = %.4f (exact);  max |in-set score - lambda| = %.2e" % (
        float(inst.min_gap1), float(inst.max_in_dev)))
    print("  copy head: max_{x!=y}|<k_x,k_y>| = %d (m/2=%d); lambda2=%.5f; gap2=%.3f >= Gamma2=ln(8NM)=%.3f" % (
        inst.dpair, m // 2, float(inst.lam2), float(inst.gap2), inst.Gamma2))
    check(inst.rho_off < 1 and inst.min_gap1 >= Fraction(inst.Gamma1),
          "S2 head-1 selection gap >= Gamma1 on all %d x %d pairs (a, x)" % (len(inst.U), len(inst.U)))
    check(inst.sigma_ok, "S2 exact LDL^T: G_P - (m/2) I is positive definite for all %d sets P_a" % len(inst.U))
    check(inst.gap2 >= Fraction(inst.Gamma2), "S2 copy-head gap lambda2*(m - max|<k_x,k_y>|) >= ln(8NM)")
    # precision accounting: shifted logits have max ~0; values bounded by M; weights in [0,1].
    min_logit = min(min(min(inst.Tin[a]), inst.Toff[a] if inst.Toff[a] is not None else 0) for a in inst.U)
    min_logit = min(float(min_logit), float(-inst.lam2 * 2 * m))
    maxabs = max(M, float(inst.max_q), N, abs(min_logit))
    for g in gs:
        p = math.ceil(math.log2(maxabs)) + g + 1
        width = 2 * m + 2
        print("  precision g=%d: p = ceil(log2 max|value|)=%d + g + sign = %d bits;  "
              "W = m_tot*p*H*D = %d*%d*2*1 = %d" % (g, math.ceil(math.log2(maxabs)), p, width, p, width * p * 2))


# --------------------------------------------------------------------------
# S1: random-universe statistics
# --------------------------------------------------------------------------
def rep_counts(U, M, b=16):
    """ordered representation counts r(s) = #{(y,z) in U^2 : y+z = s mod M}
    by one big-integer squaring (Kronecker substitution, 2^b > |U|)."""
    from array import array
    nbytes = b // 8
    buf = bytearray(M * nbytes)
    for y in U:
        buf[y * nbytes] = 1
    P = int.from_bytes(buf, "little")
    sq = (P * P).to_bytes(2 * M * nbytes, "little")
    arr = array("H")
    arr.frombytes(sq)
    if sys.byteorder != "little":
        arr.byteswap()
    return [arr[s] + arr[s + M] for s in range(M)]


def suite1_concentration():
    print("  concentration of R_U as |U|^2/M grows (exact, Kronecker squaring):")
    rng = random.Random(12)
    for N in (16, 32):
        M = N ** 4
        for size in ((512, 1024, 2048, 4096) if N == 16 else (2435, 6000, 12000)):
            U = set()
            while len(U) < size:
                U.add(rng.randrange(M))
            r = rep_counts(U, M)
            R = max(r)
            mu = size * size / M
            print("    N=%d |U|=%5d  mean |U|^2/M=%7.2f  R_U=%4d  R_U/mean=%.2f  R_U-mean=%.1f  (ln M=%.1f)" % (
                N, size, mu, R, R / mu, R - mu, math.log(M)))


def suite1():
    print("\nS1  random universes U of size N^(2.25 - delta/2): R_U, triples, Sidon subsets")
    rng = random.Random(11)
    for N, delta in ((16, 0.0), (16, 0.25), (32, 0.0), (32, 0.25)):
        M = N ** 4
        size = round(N ** (2.25 - delta / 2))
        U = set()
        while len(U) < size:
            U.add(rng.randrange(M))
        Ul = sorted(U)
        rep = Counter((y + z) % M for y in Ul for z in Ul)
        R = max(rep.values())
        mu = size * size / M
        trip = sum(rep[(-a) % M] for a in Ul)  # ordered (a,y,z) with a+y+z=0
        # random N-subsets of U: Sidon fraction and YES rows
        sid = 0
        yesrows = 0
        T = 60
        for _ in range(T):
            X = rng.sample(Ul, N)
            sid += is_sidon(X, M)
            yesrows += sum(brute(X, M))
        print("  N=%2d delta=%.2f |U|=%5d  R_U=%3d  |U|^2/M=%6.2f  N^(0.5-delta)=%5.2f  "
              "ordered triples in U=%7d (|U|^3/M=%9.1f)  random N-subsets: Sidon %d/%d, YES rows/subset %.2f" % (
                  N, delta, size, R, mu, N ** (0.5 - delta), trip, size ** 3 / M, sid, T, yesrows / T))
        check(R <= 3 * mu + 4 * math.log(M), "S1 N=%d delta=%.2f: R_U <= 3|U|^2/M + 4 ln M" % (N, delta))
    suite1_concentration()


# --------------------------------------------------------------------------
# S4: code length vs probe-set size (calibrated query)
# --------------------------------------------------------------------------
def scaling_trial(r, m, nV, F, seed):
    rng = random.Random(seed)
    bits = [rng.getrandbits(m) for _ in range(nV)]

    def ip(x, y):
        return m - 2 * (bits[x] ^ bits[y]).bit_count()

    worst, sig = -1.0, True
    for _ in range(F):
        P = rng.sample(range(nV), r)
        G = [[ip(y, z) for z in P] for y in P]
        if not is_pd_float(G, m / 2):
            sig = False
            break
        al = solve_float(G, [1.0] * r)
        Ps = set(P)
        for x in range(nV):
            if x in Ps:
                continue
            v = 0.0
            for c, y in zip(al, P):
                v += c * ip(y, x)
            if v > worst:
                worst = v
    return worst, sig


def suite4():
    print("\nS4  calibrated multi-probe head: smallest m with off-set ratio <= 1/2 and G_P >= (m/2)I")
    nV, F = 300, 100
    grid = [32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096]
    ratios = []
    for r in (2, 4, 8, 16, 32):
        best = None
        for m in grid:
            if m < 2 * r:
                continue
            w, s = scaling_trial(r, m, nV, F, seed=1000 + r)
            if s and w <= 0.5:
                best = (m, w)
                break
        m_ = best[0]
        lnF = math.log(nV * F)
        ratios.append(m_ / (r * lnF))
        print("  r=%2d: m*=%5d (worst off-set ratio %.3f) ; m*/(r ln(|V||F|)) = %.2f ; "
              "single-address heads would cost m*H >= 2r*r = %d" % (r, m_, best[1], m_ / (r * lnF), 2 * r * r))
    check(max(ratios) <= 3 * min(ratios) and ratios[-1] <= ratios[0] * 1.5,
          "S4 m*(r) grows linearly in r (ratio m*/(r ln) stays within a constant band)")


# --------------------------------------------------------------------------
# S5: filter composition on sparse Sidon inputs
# --------------------------------------------------------------------------
def suite5():
    print("\nS5  filter composition on sparse-Sidon inputs")
    rng = random.Random(5)
    N = 64
    M = N ** 4
    while True:
        X = rng.sample(range(M), N)
        if is_sidon(X, M):
            break
    # plant 2 isolated hits: a = -(y+z)
    for k in range(2):
        y, z = X[2 * k], X[2 * k + 1]
        X[40 + k] = (-y - z) % M
    truth = brute(X, M)
    no_rows = [i for i in range(N) if not truth[i]]
    print("  N=%d M=2^24, X Sidon base + 2 planted hits: %d YES rows, %d NO rows" % (N, sum(truth), len(no_rows)))
    pairs = [(X[i], X[j]) for i in range(N) for j in range(i, N)]

    def tg(a, K):
        return {((w * M - a) % K) for w in (0, 1, 2)}

    for mf in (2, 4, 8):
        Ks = primes_near(mf * N, 4)
        passes = []
        cands = []
        for K in Ks:
            cntK = Counter((y + z) % K for y, z in pairs)
            passes.append([any(cntK[t] for t in tg(X[i], K)) for i in range(N)])
            cands.append([sum(cntK[t] for t in tg(X[i], K)) for i in range(N)])
        single = sum(passes[0][i] for i in no_rows) / len(no_rows)
        andc = sum(all(p[i] for p in passes) for i in no_rows) / len(no_rows)
        meanc = sum(cands[0][i] for i in no_rows) / len(no_rows)
        pred = 3 * len(pairs) / Ks[0]
        # identity-level AND: same pair (and same wrap w) passes every filter
        ident_fp = 0
        for i in no_rows:
            a = X[i]
            hit = False
            for y, z in pairs:
                for w in (0, 1, 2):
                    if all((y + z - (w * M - a)) % K == 0 for K in Ks):
                        hit = True
                        break
                if hit:
                    break
            ident_fp += hit
        prodK = math.prod(Ks)
        print("  filters K~%d*N=%s: single-filter NO pass rate %.3f, count-level AND of 4 = %.3f; "
              "candidate pairs/NO target %.1f (pred 3*pairs/K=%.1f) vs width budget m=%d; "
              "identity-level AND false passes %d (prod K=%.2e > 3M)" % (
                  mf, Ks, single, andc, meanc, pred, mf, ident_fp, prodK))
        check(andc >= 0.9, "S5 cheap filters (K=%dN) saturate: count-level AND still passes >=90%% of NO rows" % mf)
        check(ident_fp == 0, "S5 identity-level AND of the K=%dN filters = CRT joint filter: 0 false passes" % mf)
    # identity-tracking refinement profile
    N2 = 256
    M2 = 2 ** 32
    X2 = rng.sample(range(M2), N2)
    prof = []
    for k in range(0, 33):
        K = 1 << k
        sh = 32 - k
        B = {x >> sh for x in X2}
        sizes = []
        for a in X2:
            s = (-a) % M2
            h = s >> sh
            c = 0
            for u in B:
                if ((h - u) % K) in B:
                    c += 1
                if ((h - 1 - u) % K) in B:
                    c += 1
            sizes.append(c)
        sizes.sort()
        prof.append((k, sizes[len(sizes) // 2]))
    peak = max(prof, key=lambda t: t[1])
    show = [p for p in prof if p[0] in (0, 2, 4, 6, 7, 8, 9, 10, 12, 16, 20, 24, 32)]
    print("  refinement profile, N=%d M=2^32: median |C_K(s)| at K=2^k: %s" % (
        N2, " ".join("k%d:%d" % p for p in show)))
    print("  peak median candidate list = %d at K=2^%d  (= %.2f N)" % (peak[1], peak[0], peak[1] / N2))
    check(peak[1] >= 0.5 * N2, "S5 identity-tracking refinement passes a resolution with >= N/2 candidates per target")


# --------------------------------------------------------------------------
def main():
    T0 = time.time()
    print("verify_b2.py  (python %s)" % sys.version.split()[0])
    suite1()

    print("\nS2/S3  depth-1 public-support solver (code-addressed multi-probe head + copy head)")
    configs = [
        # (N, |U|, m, seed, per-family count, universe kind)
        (12, 240, 1024, 7, 10, "random"),
        (16, 512, 1536, 8, 6, "random"),
        (16, 120, 256, 9, 6, "sidon"),
    ]
    for N, usize, m, seed, per, kind in configs:
        inst = Instance(N, usize, m, seed, kind)
        print(" universe kind: %s" % kind)
        M = N ** 4
        gfine = 48
        gcoarse = math.ceil(math.log2(8 * N * M))
        print(" instance built in %.1fs" % inst.build_time)
        report_instance(inst, (gcoarse, gfine))
        suite3(inst, (("full", gfine), ("real", gfine), ("full", gcoarse), ("real", gcoarse)), per, seed + 100)

    suite4()
    suite5()
    print("\nTotal time %.1fs" % (time.time() - T0))
    if FAILS:
        print("FAILURES: %d" % len(FAILS))
        for f in FAILS:
            print("   - " + f)
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
