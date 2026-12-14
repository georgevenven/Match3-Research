#!/usr/bin/env python3
"""
Sprint AB/B5 checks (pure stdlib, exact big-integer ticks).

Theorem B5.1: one PosFree block under PosFree.fixed (= FullHead.head) with
two heads, width O(N), stored alphabet O(M^2+N^2) and internal scale
log2 S = O(M log N) computes all-target Boolean reuse Match3 mod M (N>=3).
The mechanism is a second-order expansion of the softmax normaliser:
pair counts appear at fixed base-G "windows" of B*pi, and the per-sender
floors of FullHead read the sign pattern of those window coefficients.

Every head coordinate is simulated literally:
    E_j = floor(S exp(s_j)),  Z = sum_j E_j,  A_j = floor(S E_j / Z),
    term_j = floor(A_j B / S),  output ticks Y = sum_j term_j,
with S = 2^sigma, sigma a multiple of 192 (S = R^192, R = 2^(sigma/192)).
exp is evaluated by fixed-point Taylor series with 128 guard bits and every
floor is certified to be at least 2^-100 tick away from an integer cut.

Checks:
  [P] exact prediction  Y - C == Phi  for every coordinate (closed form),
  [T] decoded bit == brute-force Match3 for every receiver,
  [G] margin |eta| * N * Q < 1 (distance of fractional parts from cuts),
  [A] stored head-output alphabet per coordinate (values of Y - C),
  ablations showing each ingredient is needed, and the scale table.
"""
import itertools
import math
import random
import sys
import time
from fractions import Fraction

GUARD = 128


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def next_prime(n):
    q = n + 1
    while not is_prime(q):
        q += 1
    return q


def truth(hist, M):
    """Reuse Match3 bit for each present symbol t: exists y,z in U, t+y+z=0 mod M."""
    U = set(hist)
    return {t: int(any(((-t - y) % M) in U for y in U)) for t in U}


class Construction:
    def __init__(self, N, M, guard_bits=40):
        assert N >= 3 and M >= 2
        self.N, self.M = N, M
        self.Q = Q = next_prime(N)              # Bertrand: N < Q < 2N
        self.A = A = 6 * N * N                  # bound on every window coefficient
        Gmin = 64 * A * N * Q
        self.G = G = Q * (-(-Gmin // Q))       # Q | G, G >= 64 A N Q
        self.L0 = L0 = 9 * M + 4                # head P offset (> 7M+2)
        self.L2 = L2 = 5 * M + 3                # head B offset (> 5M+2)
        need = G ** (2 * L0) * 80 * N ** 4 * Q
        tau = need.bit_length() + guard_bits
        sigma = 2 * tau
        sigma = ((sigma + 191) // 192) * 192
        self.sigma = sigma
        self.tau = sigma // 2
        self.S = 1 << sigma
        self.T = 1 << self.tau
        P = sigma + GUARD
        self.P = P
        one = 1 << P
        # e^{-1} to P bits
        tot, term, k = 0, one, 0
        while term:
            tot += term if k % 2 == 0 else -term
            k += 1
            term //= k
        self.einv = tot
        self.cache = {}
        # windows: (head, kind, w, D)
        self.windows = []
        for w in (1, 2):
            self.windows.append(('P', 'pair', w, 2 * L0 - 2 * w * M))
            self.windows.append(('P', 'fix', w, L0 - w * M))
            self.windows.append(('B', 'dbl', w, L2 - w * M))
        # value ticks for every coordinate
        self.coords = []
        for wi, (h, kind, w, D) in enumerate(self.windows):
            GD = G ** D
            for j in range(1, Q):
                C = 2 * N ** 3 * j * GD // Q
                assert (2 * N ** 3 * j * GD) % Q == 0
                B = C + 1
                assert B <= self.S
                self.coords.append((wi, j, C, B))
        self.stored_bounds()

    def stored_bounds(self):
        # all stored magnitudes <= 1: features, values, logits in [-1,0]
        G, M, T = self.G, self.M, self.T
        assert self.L0 - 2 * M - (M - 1) > 0      # a_t = G^(t+2M-L0) < 1
        assert self.L2 - M - 2 * (M - 1) > 0      # a''_t = G^(2t+M-L2) < 1

    # rounded features (numerators over T) ------------------------------
    def featP(self, t, y):
        G, M, T = self.G, self.M, self.T
        a = T // G ** (self.L0 - 2 * M - t)
        b = T // G ** (2 * M - 2 * y)
        return a * b                                # numerator over S

    def featB(self, t, y):
        G, M, T = self.G, self.M, self.T
        a = T // G ** (self.L2 - M - 2 * t)
        b = T // G ** (M - y)
        return a * b

    def E(self, head, t, y):
        key = (head, t, y)
        if key in self.cache:
            return self.cache[key]
        u_num = self.featP(t, y) if head == 'P' else self.featB(t, y)
        P = self.P
        uP = u_num << GUARD                         # u as P-bit fixed point
        one = 1 << P
        tot, term, k = one, one, 0
        while True:
            k += 1
            term = (term * uP >> P) // k
            if term == 0:
                break
            tot += term
        val = (self.einv * tot) >> P               # exp(u-1) * 2^P
        Eticks = val >> GUARD
        assert 0 < Eticks <= self.S          # stored exp value in (0,1]
        rem = val & ((1 << GUARD) - 1)
        if not ((1 << 28) < rem < (1 << GUARD) - (1 << 28)):
            raise RuntimeError("exp floor too close to a tick boundary")
        self.cache[key] = Eticks
        return Eticks

    # literal FullHead evaluation --------------------------------------
    def head_outputs(self, hist, t):
        """Return {coord index: Y ticks} and per-sender A for receiver t."""
        S, sig = self.S, self.sigma
        cnt = {}
        for v in hist:
            cnt[v] = cnt.get(v, 0) + 1
        res = {}
        A = {}
        for head in ('P', 'B'):
            Es = {y: self.E(head, t, y) for y in cnt}
            Z = sum(cnt[y] * Es[y] for y in cnt)
            A[head] = {y: (Es[y] << sig) // Z for y in cnt}
        res0 = {}
        for ci, (wi, j, C, B) in enumerate(self.coords):
            head = self.windows[wi][0]
            Y = Y0 = 0
            for y, c in cnt.items():
                Y += c * ((A[head][y] * B) >> sig)
                Y0 += c * ((A[head][y] * C) >> sig)
            res[ci] = Y
            res0[ci] = Y0
        self.last_nobaseline = res0
        return res, A, cnt

    # closed-form window coefficients -----------------------------------
    def coeffs(self, cnt, t, kind, w):
        N, M = self.N, self.M
        c = lambda z: cnt.get(z, 0) if 0 <= z < M else 0
        a = {}
        if kind == 'pair':
            Pw = sum(cnt[z] * c(w * M - t - z) for z in cnt)
            Fw = sum(cnt[z] for z in cnt if 2 * z + t == w * M)
            for y in cnt:
                a[y] = (N * N * (2 * y + t == w * M) - 2 * N * c(w * M - t - y)
                        + 2 * Pw - N * Fw)
        elif kind == 'fix':
            Fw = sum(cnt[z] for z in cnt if 2 * z + t == w * M)
            for y in cnt:
                a[y] = 2 * N * N * (t + 2 * y == w * M) - 2 * N * Fw
        else:  # dbl
            s = w * M - 2 * t
            for y in cnt:
                a[y] = 2 * N * N * (y == s) - 2 * N * c(s)
        return a

    def phi(self, a, cnt, j):
        N, Q = self.N, self.Q
        return sum(cnt[y] * ((a[y] * j * N + Q) // (N * Q)) for y in cnt)

    def decode(self, Ys, t, use_windows=None, use_js=None):
        """Decoded bit: 3t=0 locally, or some window sum != 0."""
        if (3 * t) % self.M == 0:
            return 1
        sums = {}
        for ci, (wi, j, C, B) in enumerate(self.coords):
            if use_windows is not None and wi not in use_windows:
                continue
            if use_js is not None and j not in use_js:
                continue
            sums[wi] = sums.get(wi, 0) + (Ys[ci] - C)
        return int(any(v != 0 for v in sums.values()))


class Stats:
    def __init__(self):
        self.inst = 0
        self.recv = 0
        self.wrong = 0
        self.pred_fail = 0
        self.max_eta = None
        self.alpha = {}
        self.yes = 0
        self.ablate = {}

    def ab(self, name, miss):
        k = self.ablate.setdefault(name, [0, 0])
        k[0] += miss
        k[1] += 1


def run_instance(con, hist, st, check_margin=True, ablations=True):
    N, M, Q, S = con.N, con.M, con.Q, con.S
    tr = truth(hist, M)
    st.inst += 1
    for t in sorted(set(hist)):
        Ys, A, cnt = con.head_outputs(hist, t)
        st.recv += 1
        st.yes += tr[t]
        # [P] exact prediction for every coordinate
        for ci, (wi, j, C, B) in enumerate(con.coords):
            head, kind, w, D = con.windows[wi]
            a = con.coeffs(cnt, t, kind, w)
            ph = con.phi(a, cnt, j)
            d = Ys[ci] - C
            if d != ph:
                st.pred_fail += 1
            st.alpha.setdefault(ci, set()).add(d)
            if check_margin:
                for y in cnt:
                    num_obs = (A[head][y] * B) % S          # frac(X)*S
                    num_pred = (a[y] * j * N + Q) % (N * Q)  # frac*NQ
                    diff = num_obs * N * Q - num_pred * S    # eta*NQ*S
                    m = N * Q * S
                    diff = (diff + m // 2) % m - m // 2
                    eta = Fraction(abs(diff), S)             # |eta|*N*Q
                    if st.max_eta is None or eta > st.max_eta:
                        st.max_eta = eta
        out = con.decode(Ys, t)
        if out != tr[t]:
            st.wrong += 1
            print("  WRONG", hist, "t=", t, "out", out, "truth", tr[t])
        if ablations and (3 * t) % M != 0:
            # +1 baseline removed (B = C): zero coefficients sit on a cut
            out0 = con.decode(con.last_nobaseline, t)
            st.ab("no +1 baseline (B=C)", int(out0 != tr[t]))
        if ablations and tr[t] == 1 and (3 * t) % M != 0:
            # windows indices: 0 pair1,1 fix1,2 dbl1,3 pair2,4 fix2,5 dbl2
            st.ab("no head B (dbl windows)", int(con.decode(Ys, t, {0, 1, 3, 4}) == 0))
            st.ab("no fixed-point windows", int(con.decode(Ys, t, {0, 2, 3, 5}) == 0))
            st.ab("pair windows only", int(con.decode(Ys, t, {0, 3}) == 0))
            st.ab("decoder uses j=1 only", int(con.decode(Ys, t, None, {1}) == 0))


def report(st, label, dt):
    asz = max(len(v) for v in st.alpha.values()) if st.alpha else 0
    eta = "n/a" if st.max_eta is None else f"{float(st.max_eta):.3e}"
    print(f"  {label}: instances={st.inst} receivers={st.recv} yes={st.yes} "
          f"wrong={st.wrong} prediction_failures={st.pred_fail} "
          f"max|eta|NQ={eta} max_output_alphabet={asz} "
          f"time={dt:.1f}s")
    for k, (miss, tot) in st.ablate.items():
        what = ("wrong bits among non-local receivers" if k.startswith("no +1")
                else "missed nontrivial YES receivers")
        print(f"    ablation [{k}]: {miss}/{tot} {what}")


def multisets(M, N):
    return itertools.combinations_with_replacement(range(M), N)


def adversarial(N, M, rng):
    """Hand-built hard configurations for every (t, w)."""
    out = []
    for t in range(M):
        for w in (1, 2):
            # Case A: fixed point y* with c* = N/2 (reuse witness t+y*+y*)
            if (w * M - t) % 2 == 0:
                ys = (w * M - t) // 2
                if 0 <= ys < M and ys != t and N % 2 == 0:
                    out.append([t] * (N // 2) + [ys] * (N // 2))
            # Case B: U={t,s}, s = wM-2t, equal multiplicities
            s = w * M - 2 * t
            if 0 <= s < M and s != t and N % 2 == 0:
                out.append([t] * (N // 2) + [s] * (N // 2))
            # symmetric distinct pairs with equal multiplicities, t unpaired
            pairs = [(y, w * M - t - y) for y in range(M)
                     if 0 <= w * M - t - y < M and y < w * M - t - y
                     and t not in (y, w * M - t - y)]
            rng.shuffle(pairs)
            k = (N - 1) // 2
            if k >= 1 and len(pairs) >= k:
                h = [t] * (N - 2 * k)
                for (y, z) in pairs[:k]:
                    h += [y, z]
                out.append(h)
            # near misses: t+y+z = wM +- 1
            for d in (-1, 1):
                y = rng.randrange(M)
                z = w * M - t - y + d
                if 0 <= z < M:
                    h = [t, y, z] + [rng.randrange(M) for _ in range(N - 3)]
                    out.append(h)
    # all-equal histograms and heavy duplicates
    for t in range(M):
        out.append([t] * N)
        out.append([t] * (N - 1) + [rng.randrange(M)])
    return out


def suite_exhaustive(N, M, rng):
    con = Construction(N, M)
    st = Stats()
    t0 = time.time()
    for h in multisets(M, N):
        run_instance(con, list(h), st, check_margin=(N * M <= 40))
    for h in adversarial(N, M, rng):
        run_instance(con, h, st, check_margin=False)
    report(st, f"exhaustive N={N} M={M} sigma={con.sigma} bits", time.time() - t0)
    return st


def planted_sidon(N, M, rng, plant=True):
    """Random Sidon-like set (all pair sums distinct mod M) with <=1 planted triple."""
    while True:
        X = set()
        tries = 0
        while len(X) < N and tries < 10000:
            tries += 1
            v = rng.randrange(M)
            if v in X:
                continue
            ok = True
            sums = {(a + b) % M for a in X for b in X}
            for a in X | {v}:
                if (a + v) % M in sums:
                    ok = False
                    break
            if ok:
                X.add(v)
        X = list(X)
        if len(X) < N:
            continue
        if plant:
            a, b = X[0], X[1]
            X[2] = (-a - b) % M
        return X


def suite_quartic(N, rng, nrand, nplant):
    M = N ** 4
    con = Construction(N, M)
    st = Stats()
    t0 = time.time()
    for _ in range(nplant):
        run_instance(con, planted_sidon(N, M, rng, True), st, check_margin=True)
    for _ in range(nrand):
        run_instance(con, planted_sidon(N, M, rng, False), st, check_margin=True)
    for _ in range(nrand):
        run_instance(con, [rng.randrange(M) for _ in range(N)], st, check_margin=True)
    adv = adversarial(N, M, rng)
    rng.shuffle(adv)
    for h in adv[:nrand]:
        run_instance(con, h, st, check_margin=False)
    report(st, f"M=N^4 N={N} M={M} sigma={con.sigma} bits", time.time() - t0)
    return st


def alphabet(con):
    """Distinct stored reals of the trace (TraceWords.Fits bookkeeping)."""
    M, N, Q = con.M, con.N, con.Q
    feats = set()
    for t in range(M):
        feats.add(('aP', con.T // con.G ** (con.L0 - 2 * M - t)))
        feats.add(('aB', con.T // con.G ** (con.L2 - M - 2 * t)))
        feats.add(('bP', con.T // con.G ** (2 * M - 2 * t)))
        feats.add(('bB', con.T // con.G ** (M - t)))
    logits = {con.featP(t, y) for t in range(M) for y in range(M)}
    logits |= {con.featB(t, y) for t in range(M) for y in range(M)}
    values = {B for (_, _, _, B) in con.coords}
    outputs_bound = len(con.coords) * (N + 1)
    return len(feats) + 2, len(logits), len(values), outputs_bound


def scale_table():
    print("Scale table (no simulation): sigma = log2 S of Theorem B5.1 at M=N^4")
    for N in (3, 4, 5, 6, 8, 10, 16):
        M = N ** 4
        Q = next_prime(N)
        A = 6 * N * N
        G = Q * (-(-(64 * A * N * Q) // Q))
        L0 = 9 * M + 4
        sig = 2 * ((G.bit_length()) * 2 * L0 + 80)
        width = 6 * (Q - 1)
        print(f"  N={N:3d} M={M:7d} Q={Q:3d} log2G={G.bit_length():3d} "
              f"sigma~{sig:12d} bits  (= {sig / (N ** 4 * math.log2(N)):.0f} N^4 log2N)"
              f"  value coords={width}")


def main():
    rng = random.Random(20261214)
    quick = "--quick" in sys.argv
    print("== B5.1 exhaustive literal FullHead simulation ==")
    cases = [(3, 7), (3, 8), (3, 9), (3, 12), (4, 8), (4, 10), (4, 13), (5, 9), (6, 7)]
    if not quick:
        cases += [(4, 16), (5, 11)]
    tot_wrong = tot_pred = 0
    for (N, M) in cases:
        st = suite_exhaustive(N, M, rng)
        tot_wrong += st.wrong
        tot_pred += st.pred_fail
    print("== B5.1 at the quartic modulus M = N^4 (random, planted Sidon, adversarial) ==")
    st = suite_quartic(3, rng, 30 if quick else 120, 30 if quick else 120)
    tot_wrong += st.wrong
    tot_pred += st.pred_fail
    if not quick:
        st = suite_quartic(4, rng, 8, 8)
        tot_wrong += st.wrong
        tot_pred += st.pred_fail
    for (N, M) in [(3, 81), (4, 16)]:
        con = Construction(N, M)
        f, l, v, o = alphabet(con)
        print(f"  stored alphabet N={N} M={M}: features<={f} logits={l} (<=2M^2={2*M*M})"
              f" value entries={v} head outputs<={o}; total<={f+l+v+o+2}")
    scale_table()
    print(f"TOTAL wrong={tot_wrong} prediction_failures={tot_pred}")
    print("ALL PASS" if tot_wrong == 0 and tot_pred == 0 else "FAILURES")


if __name__ == "__main__":
    main()
