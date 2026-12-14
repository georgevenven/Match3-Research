"""Deterministic audit of the public-prime trials in SumsetTheorem.

Uses ordinary integer counters for the DigitParallel subcalls. Every logical
carry is exercised for selected seeds, skipping padded jobs ignored by the
decoder. Exhaustion of the primary pool uses the equivalent direct residue
test on distinct differences. This is not a simulation of Fourier arithmetic.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt
from random import Random


@lru_cache(maxsize=16)
def primes(n):
    a = bytearray(b"\x01")*(n+1)
    a[0:2] = b"\x00\x00"
    for p in range(2, isqrt(n)+1):
        if a[p]:
            a[p*p::p] = bytes(1+(n-p*p)//p)
    return tuple(i for i, b in enumerate(a) if b)


def ref(xs, strict):
    n = len(xs)
    return [Counter(x+y+z for j, y in enumerate(xs) for k, z in enumerate(xs)
                    if not strict or len({i, j, k}) == 3)
            for i, x in enumerate(xs)]


def counted(xs, m, strict):
    hist = Counter(xs)
    ans = []
    for x in xs:
        a = sum(c*hist[(-x-y) % m] for y, c in hist.items())
        if strict:
            a -= 2*hist[(-2*x) % m] + sum(c for y, c in hist.items() if (x+2*y) % m == 0)
            a += 2*(3*x % m == 0)
        ans.append(a)
    return ans


def probe(xs, t, v, C, strict, stats):
    assert 0 < 90*v <= C
    y = [0]*len(xs)
    for c in range(3):
        z = tuple((3*(x % v) + C - (t % v + c*v)) % C for x in xs)
        ys = counted(z, C, strict)
        stats["carry_jobs"] += 1
        stats[f"carry_{c}_nonzero"] += int(any(ys))
        y = [u+w for u, w in zip(y, ys)]
    return y


def trial(xs, m, strict, d, B, L, p, ground, stats, qset=None):
    n = len(xs)
    C = n*92160*B*L**4
    sets = []
    for w in range(3):
        t = w*m
        replies = []
        qs = primes(32*L*L) if qset is None else qset
        for q in (1, *qs):
            v = d*p*q
            y = probe(xs, t, v, C, strict, stats)
            direct = [sum(c for s, c in g.items() if (s-t) % v == 0) for g in ground]
            assert y == direct
            replies.append(y)
        report = []
        for i, g in enumerate(ground):
            b = replies[0][i]
            ok = all(a[i] == b for a in replies[1:])
            if qset is None:
                assert ok == (b == g[t])
            report.append(b if ok else None)
            stats["certified" if ok else "abstained"] += 1
        sets.append(report)
    return sets


def examine(xs, m, d, A, B, rng, stats, use_jobs):
    n = len(xs)
    L = max(2, n.bit_length(), (3*m).bit_length(), (max(A, B)-1).bit_length())
    assert A*d <= B*n and min(A, B, d) > 0 and all(0 <= x < m for x in xs)
    ps = primes(32*A*L*L)
    qs = primes(32*L*L)
    assert len(ps) >= 2*A*L and len(qs) > L
    ss = {x+y for x in xs for y in xs}
    eligible = [[{s for s in ss if i+s != w*m and (i+s-w*m) % d == 0}
                 for i in xs] for w in range(3)]
    promised = max(map(len, sum(eligible, []))) <= A
    stats["within" if promised else "over"] += 1
    answers = []
    for strict in [False, True]:
        g = ref(xs, strict)
        expected = [sum(a[w*m] for w in range(3)) for a in g]
        assert counted(xs, m, strict) == expected
        fail = [[set() for _ in xs] for _ in range(3)]
        for w, i in product(range(3), range(n)):
            residuals = {abs(s-w*m)//d for s in g[i] if s != w*m and (s-w*m) % d == 0}
            assert len(residuals) <= len(eligible[w][i])
            for v in residuals:
                # Enumerate all possible dividing primes in the primary pool.
                # Direct membership in this set equals failure of exact certification.
                f = {p for p in ps if v % p == 0}
                assert len(f) <= L
                fail[w][i] |= f
            if promised:
                assert len(fail[w][i]) <= A*L <= len(ps)//2
            stats["wrap_rows"] += 1
        if len(ps) <= 300:
            for r in [1, 2]:
                failures = set()
                for f in sum(fail, []):
                    failures.update(product(f, repeat=r))
                if promised:
                    assert (2**r)*len(failures) <= 3*n*len(ps)**r
                stats["lists"] += len(ps)**r
        if use_jobs:
            # Exercise small colliding primes and independent public choices.
            chosen = [2, 3, rng.choice(ps), rng.choice(ps)]
            reports = []
            for p in chosen:
                z = trial(xs, m, strict, d, B, L, p, g, stats)
                for w, i in product(range(3), range(n)):
                    assert (z[w][i] is None) == (p in fail[w][i])
                reports.append(z)
            result = []
            for i, e in enumerate(expected):
                partials = [next((z[w][i] for z in reports if z[w][i] is not None), None)
                            for w in range(3)]
                result.append(None if None in partials else sum(partials))
                assert result[-1] is None or result[-1] == e
                stats["rows"] += 1
                stats["resolved"] += int(result[-1] is not None)
            answers.append(result)
    stats["instances"] += 1
    return answers


def main():
    rng = Random(20261213)
    s = Counter()
    for n, m in [(2, 2), (2, 5), (3, 4), (3, 7), (4, 3)]:
        for i, xs in enumerate(product(range(m), repeat=n)):
            examine(xs, m, 1, 2*n, 2, rng, s, i < 2)
    # A genuine structured family with |X+X|<=2N, and an unpromised one.
    for n in [5, 8, 11]:
        for m in [n**3, n**4, n**3+11]:
            step = max(1, m//(5*n))
            xs = [m//3-step*(n//2)+step*i for i in range(n)]
            rng.shuffle(xs)
            examine(xs, m, 1, 2*n, 2, rng, s, True)
            xs = [rng.randrange(m) for _ in range(n)]
            xs[1] = xs[0]
            xs[3] = (-xs[0]-xs[2]) % m
            examine(xs, m, 1, n, 1, rng, s, True)
    # Small preliminary classes even though the total sumset has more than N entries.
    for xs, m, d, A in [([2, 12, 49, 61, 19, 7], 63, 6, 5),
                         ([0, 1, 3, 5, 6], 125, 3, 5),
                         ([0, 0, 8, 8, 16, 16, 16], 24, 3, 2)]:
        examine(xs, m, d, A, (A*d+len(xs)-1)//len(xs), rng, s, True)
    assert s["over"] and s["within"] and s["abstained"]
    assert all(s[f"carry_{c}_nonzero"] for c in range(3))
    print("Integer tagged probes, both index policies and all three wrap targets")
    print("PASS", dict(sorted(s.items())))
    # Force each of two trials to miss a different wrap for the SAME target.
    # Second negative control checks that undersupplying q can give false answers.
    xs = [0, 3, 9, 15]
    m, L = 18, 6
    a = trial(xs, m, False, 1, 2, L, 2, ref(xs, False), Counter(), qset=(3,))
    assert a[0][0] > ref(xs, False)[0][0]
    b = trial(xs, m, False, 1, 2, L, 2, ref(xs, False), Counter())
    assert b[0][0] is None
    # For two selected primes the first wrap has an error only at p=5 and
    # the second only at p=7. The third wrap is also covered.
    for ys in product(range(1, 11), repeat=3):
        xs = [0, *ys]
        g = ref(xs, False)
        fails = [set(w for w in range(3) if any(s != w*m and (s-w*m) % p == 0
                                                 for s in g[0])) for p in (5, 7)]
        if 0 in fails[0] and 1 in fails[1] and not (fails[0] & fails[1]):
            z = [trial(xs, m, False, 1, 2, L, p, g, Counter()) for p in [5, 7]]
            for w in range(3):
                assert next(a[w][0] for a in z if a[w][0] is not None) == g[0][w*m]
            print("PASS mixed wrap certificates", xs, [sorted(f) for f in fails])
            break
    else:
        raise AssertionError("no mixed example")
    print("PASS insufficient secondary pool caused a false certificate, full pool abstained")


if __name__ == "__main__":
    main()
