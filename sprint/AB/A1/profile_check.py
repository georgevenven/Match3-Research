#!/usr/bin/env python3
"""Checks of Lemma B (two-party blindness) and Lemma C (target-profile
compression) in REPORT.md.

Usage:  python3 -B sprint/AB/A1/profile_check.py        (about two minutes)

Lemma C setting (one first-layer head coordinate at a receiver whose own
symbol is fixed): rows are a fixed part (Alice, pad, the receiver itself),
n Bob slots whose symbol depends on Y_j, and one target row whose symbol is
t in C.  With logits s and values v depending only on the key symbol,
    mean(Y,t) = (A1 + B1(Y) + C1(t)) / (A2 + B2(Y) + C2(t)),
and the coordinate is a monotone quantizer of the mean with thresholds
Theta.  Lemma C: the profile Y -> (quant(mean(Y,t)))_{t in C} takes at most
2L^2+1 values, L = |C||Theta|  (one coordinate; a product over coordinates).
Random and hill-climbed instances are checked against this bound; a flag
profile (Y_sigma(t))_t would need 2^|C| values.

Comparisons are exact: mean >= a/b  iff  sum_s e^s c_s >= 0 with integer
c_s = b*(value sum at logit s) - a*(count at logit s); this is 0 iff every
c_s = 0 (e is transcendental), otherwise its sign is read at 80 digits and
must exceed 1e-40 in magnitude (asserted).
"""
import itertools
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80
SMAX = 3
EXP = [Decimal(s).exp() for s in range(SMAX + 1)]


def sign_poly(coef):
    if all(c == 0 for c in coef):
        return 0
    val = sum(EXP[s] * c for s, c in enumerate(coef))
    assert abs(val) > Decimal("1e-40")
    return 1 if val > 0 else -1


class Layer:
    """One head coordinate at a fixed receiver."""

    def __init__(self, n, C, thetas, rng):
        self.n, self.C, self.thetas = n, C, sorted(thetas)
        self.fixed = [(rng.randint(0, SMAX), rng.randint(-3, 3)) for _ in range(rng.randint(1, 4))]
        self.bob = [[(rng.randint(0, SMAX), rng.randint(-3, 3)) for _ in range(2)] for _ in range(n)]
        self.tgt = {t: (rng.randint(0, SMAX), rng.randint(-3, 3)) for t in C}

    def mutate(self, rng):
        L = Layer.__new__(Layer)
        L.n, L.C, L.thetas = self.n, self.C, list(self.thetas)
        L.fixed = list(self.fixed)
        L.bob = [list(b) for b in self.bob]
        L.tgt = dict(self.tgt)
        k = rng.randrange(4)
        if k == 0:
            j, b = rng.randrange(L.n), rng.randrange(2)
            L.bob[j][b] = (rng.randint(0, SMAX), rng.randint(-3, 3))
        elif k == 1:
            t = rng.choice(L.C)
            L.tgt[t] = (rng.randint(0, SMAX), rng.randint(-3, 3))
        elif k == 2:
            i = rng.randrange(len(L.fixed))
            L.fixed[i] = (rng.randint(0, SMAX), rng.randint(-3, 3))
        else:
            i = rng.randrange(len(L.thetas))
            L.thetas[i] = Fraction(rng.randint(-12, 12), rng.randint(1, 4))
            L.thetas.sort()
        return L

    def profiles(self):
        def levels(rows):
            A = [0] * (SMAX + 1)
            B = [0] * (SMAX + 1)
            for s, v in rows:
                A[s] += v
                B[s] += 1
            return A, B

        fa, fb = levels(self.fixed)
        seen = set()
        for Y in itertools.product([0, 1], repeat=self.n):
            ba, bb = levels([self.bob[j][Y[j]] for j in range(self.n)])
            prof = []
            for t in self.C:
                s, v = self.tgt[t]
                A = [fa[k] + ba[k] + (v if k == s else 0) for k in range(SMAX + 1)]
                B = [fb[k] + bb[k] + (1 if k == s else 0) for k in range(SMAX + 1)]
                q = 0
                for th in self.thetas:
                    coef = [th.denominator * A[k] - th.numerator * B[k] for k in range(SMAX + 1)]
                    if sign_poly(coef) >= 0:   # mean >= theta
                        q += 1
                prof.append(q)
            seen.add(tuple(prof))
        return len(seen)


def lemma_C(n, nC, nth, restarts, steps, seed):
    rng = random.Random(seed)
    C = list(range(nC))
    L = nC * nth
    bound = 2 * L * L + 1
    best = 0
    for _ in range(restarts):
        thetas = [Fraction(rng.randint(-12, 12), rng.randint(1, 4)) for _ in range(nth)]
        cur = Layer(n, C, thetas, rng)
        val = cur.profiles()
        for _ in range(steps):
            nxt = cur.mutate(rng)
            nv = nxt.profiles()
            if nv >= val:
                cur, val = nxt, nv
        best = max(best, val)
        if val > bound:
            print("VIOLATION", n, nC, nth, val, bound)
            return False
    flag = 2 ** min(nC, n)
    print(f"Lemma C  n={n:2d} |C|={nC:2d} |Theta|={nth}: max profiles found {best:4d}"
          f" <= bound 2L^2+1 = {bound};  flags would need {flag}")
    return best <= bound


def lemma_B(n):
    """Explicit factorizations of phi_i(X,Y,t) = X_i Y_{t-i} in the 3 splits."""
    ok = True
    worst = {"(X,t)|Y": (0, 0), "(X,Y)|t": (0, 0), "X|(Y,t)": (0, 0)}
    ts = range(2 * n - 1)
    cube = list(itertools.product([0, 1], repeat=n))
    for i in range(n):
        def phi(X, Y, t):
            j = t - i
            return X[i] * Y[j] if 0 <= j < n else 0

        # (X,t)|Y : u_{X,t}(j) = X_i [t-i=j],  v_Y(j) = Y_j
        U = {(X, t): {j: X[i] for j in [t - i] if 0 <= j < n and X[i]} for X in cube for t in ts}
        V = {Y: {j: Y[j] for j in range(n) if Y[j]} for Y in cube}
        a = max(len(u) for u in U.values())
        b = max(len(v) for v in V.values())
        ok &= all(sum(U[(X, t)].get(j, 0) * V[Y].get(j, 0) for j in range(n)) == phi(X, Y, t)
                  for X in cube for Y in cube for t in ts)
        worst["(X,t)|Y"] = tuple(map(max, worst["(X,t)|Y"], (a, b)))
        # (X,Y)|t : u_{X,Y}(j) = X_i Y_j,  v_t(j) = [t = i+j]
        U = {(X, Y): {j: 1 for j in range(n) if X[i] and Y[j]} for X in cube for Y in cube}
        V = {t: {j: 1 for j in [t - i] if 0 <= j < n} for t in ts}
        a = max(len(u) for u in U.values())
        b = max(len(v) for v in V.values())
        ok &= all(sum(U[(X, Y)].get(j, 0) * V[t].get(j, 0) for j in range(n)) == phi(X, Y, t)
                  for X in cube for Y in cube for t in ts)
        worst["(X,Y)|t"] = tuple(map(max, worst["(X,Y)|t"], (a, b)))
        # X|(Y,t) : rank one
        ok &= all(X[i] * (Y[t - i] if 0 <= t - i < n else 0) == phi(X, Y, t)
                  for X in cube for Y in cube for t in ts)
        worst["X|(Y,t)"] = tuple(map(max, worst["X|(Y,t)"], (1, 1)))
    # the flag pseudo-network solves every target: OR_i phi_i = DISJ_t
    ok &= all(int(any(X[i] and Y[t - i] for i in range(n) if 0 <= t - i < n))
              == int(sum((X[i] * Y[t - i] if 0 <= t - i < n else 0) for i in range(n)) > 0)
              for X in cube for Y in cube for t in ts)
    print(f"Lemma B  n={n}: factorizations exact = {ok}; worst (a,b) per split = {worst};"
          f" one comparison budget is n+2 = {n + 2}")
    return ok


if __name__ == "__main__":
    ok = True
    for n in (3, 4, 5):
        ok &= lemma_B(n)
    ok &= lemma_C(12, 12, 1, restarts=3, steps=15, seed=1)
    ok &= lemma_C(10, 10, 2, restarts=3, steps=15, seed=2)
    ok &= lemma_C(10, 5, 3, restarts=3, steps=15, seed=3)
    print("ALL OK" if ok else "FAILURES")
    sys.exit(0 if ok else 1)
