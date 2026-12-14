"""Exact tests of checkerboard.md. Python standard library, deterministic.
The bounds are asymptotic. The tests exercise their component identities,
including zero leaves, adaptive paths, and simultaneous conditioning.
"""
from math import comb, factorial, prod
from itertools import combinations, product
from random import Random
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter

R = Random(8704126)
counts = Counter()


def subsets(x):
    y = x
    while True:
        yield y
        if y == 0:
            return
        y = (y-1) & x


def choose(x, k):
    return [y for y in subsets(x) if y.bit_count() == k]


def parity(x, j):
    return (-1)**((j & ~x).bit_count())


def protocols(n):
    all_strings = tuple(range(2**n))

    def split(a, b, r):
        if r == 0 or (len(a) == len(b) == 1):
            return [(a, b)]
        alice = len(b) == 1 or (len(a) > 1 and R.randrange(2))
        s = a if alice else b
        q = set(R.sample(s, R.randrange(1, len(s))))
        sa = tuple(i for i in s if i in q)
        sb = tuple(i for i in s if i not in q)
        if alice:
            return split(sa, b, r-1)+split(sb, b, r-1)
        return split(a, sa, r-1)+split(a, sb, r-1)

    for d in [1, 2, 3, 4, 5]:
        yield split(all_strings, all_strings, d)
    # A "forbidden" hit on the first bit unlocks full disclosure of
    # all other bits. Replacing the orientation mass naively gives zero.
    zero = tuple(i for i in all_strings if not (i & 1))
    one = tuple(i+1 for i in zero)
    yield [(zero, all_strings), (one, zero)]+[((i,), (j,)) for i in one for j in one]


@lru_cache(None)
def data(s, free, J):
    # The number of permitted completions and their parity average.
    xs = tuple(x for x in s if x & ~free == 0)
    return (F(len(xs), 2**free.bit_count()),
            F(sum(parity(x, J) for x in xs), len(xs)) if xs else F(0))


@lru_cache(None)
def dom(s, free, J):
    a, u = data(s, free, J)
    d = 2*sum(data(s, free ^ bit, J ^ bit)[0] for bit in choose(J, 1)) <= a
    if d and a:
        assert u >= F(1, 2)
    return int(d)


def deletion(s, free, J):
    a, u = data(s, free, J)
    table = []
    for T in subsets(J):
        l = (J ^ T).bit_count()
        ff = (free ^ J) | T
        table.append(2**l*factorial(l)*data(s, ff, T)[0]*dom(s, ff, T))
    assert a <= sum(table)
    if not dom(s, free, J):
        assert a <= sum(table[1:])
    counts['deletion inequalities'] += 1
    return a, u, dom(s, free, J)


def leaf_laws(n, rectangles):
    # Direct computation. Entries below are quadruple the probabilities.
    U = [2, 1, 1, 0]
    V = [3, 0, 0, 1]
    laws = []
    for j in range(n+1):
        sets = choose(2**n-1, j)
        row = []
        for A, B in rectangles:
            numerator = sum(prod((V if (J >> i) & 1 else U)[2*((x>>i) & 1)+((y>>i) & 1)]
                                 for i in range(n))
                            for J in sets for x in A for y in B)
            row.append(F(numerator, 4**n * len(sets)))
        assert sum(row) == 1
        laws.append(row)
    return laws


def orientation(n, rectangles):
    # Compute the two orders of the averaging defining (4), one by
    # starting with both parties free on J, the other with both free on T.
    allbits = (1 << n)-1
    laws = leaf_laws(n, rectangles)
    S = [F(2)]
    for r in range(1, n+1):
        mass = F(0)
        moment = [F(0)]*len(rectangles)
        left = [F(0)]*r
        right = [F(0)]*r
        for J in choose(allbits, r):
            for O in subsets(allbits ^ J):
                fa = J | O
                fb = allbits ^ O
                den = comb(n, r)*2**(n-r)
                net = pos = neg = w = 0
                for lidx, (A, B) in enumerate(rectangles):
                    a, u, da = deletion(A, fa, J)
                    b, v, db = deletion(B, fb, J)
                    net += a*b*u*v
                    pos += a*b*(u*u+v*v)
                    neg += a*b*abs(u*v)
                    w += a*b*(u*u*(1-db)+v*v*(1-da))
                    moment[lidx] += a*b*u*v/den
                    if a and b and da and db:
                        counts['positive parity leaves requiring cancellation'] += 1
                    for T in subsets(J):
                        if T != J:
                            ft = (fb ^ J) | T
                            t = T.bit_count()
                            left[t] += (a*u*u*data(B, ft, T)[0]*dom(B, ft, T)
                                        / (den*comb(r, t)))
                assert net == 0 and 2*neg <= pos <= 25*w
                mass += pos / den
                counts['conditional cancellation identities'] += 1
        assert 0 <= mass <= 2
        S.append(mass)
        for t in range(r):
            l = r-t
            for T in choose(allbits, t):
                for O in subsets(allbits ^ T):
                    fb = allbits ^ O
                    fa = O | T
                    den = comb(n, t)*2**(n-t)*comb(n-t, l)
                    for A, B in rectangles:
                        a = data(A, fa, T)[0]
                        b, v = data(B, fb, T)
                        spectrum = sum(data(A, fa, T | L)[1]**2 for L in choose(O, l))
                        # Independent Parseval check on the slice.
                        if a:
                            assert a*spectrum <= 1
                        right[t] += F(2**l, den)*a*b*spectrum*dom(B, fb, T)
            assert left[t] == right[t]
            counts['orientation exchanges'] += 1
        diff = [sum((-1)**(r-j)*comb(r, j)*laws[j][t] for j in range(r+1))
                for t in range(len(rectangles))]
        assert diff == moment and 2*sum(map(abs, diff)) <= mass
        counts['transcript finite differences'] += 1
    assert S[0] == 2
    data.cache_clear()
    dom.cache_clear()


def spectral():
    # Weighted eigenvalue calculation and attenuation by random J.
    for m in range(1, 26):
        for j in range(m+1):
            for s in range(m+1):
                actual = sum(F(comb(s, i)*comb(m-s, j-i), comb(m, j))*F(-1, 3)**(s-i)
                             for i in range(1+min(j, s)))
                interpolated = sum(comb(s, i)*F(-1, 3)**(s-i)*F(4, 3)**i*
                                   F(comb(j, i), comb(m, i)) for i in range(s+1))
                assert actual == interpolated
                assert abs(actual) <= (F(1, 3)+F(2*j, 3*m))**s
                counts['slice eigenvalues'] += 1


def adaptive():
    # Use larger disclosure fractions than in the proof on these small
    # inputs. The hit probability is exactly E[length]/n for one plant.
    for n in range(2, 7):
        for trial in range(3):
            table = [R.randrange(n) for _ in range(17)]
            def disclose(x):
                path = []
                used = set()
                key = trial
                while len(path) < n//2:
                    i = table[key]
                    while i in used:
                        i = (i+1) % n
                    used.add(i)
                    path.append((i, x[i]))
                    key = (key*3+2*x[i]+i) % len(table)
                    if key % 5 == 0:
                        break
                return tuple(path)
            buckets = Counter()
            hit = length = 0
            for x in product((0, 1, 2), repeat=n):
                weight = 2**x.count(0)
                path = disclose(x)
                buckets[path] += weight
                length += weight*len(path)
                for i in range(n):
                    y = x[:i]+(3,)+x[i+1:]
                    touched = i in dict(path)
                    assert (path != disclose(y)) == touched
                    if touched:
                        hit += weight
                    counts['adaptive one-plant couplings'] += 1
            assert length == hit
            for path, weight in buckets.items():
                assert weight == 4**(n-len(path))*2**sum(x == 0 for _, x in path)
                counts['untouched product laws'] += 1


def thinning():
    # The proof uses much smaller theta than necessary. Here we check
    # the deterministic edge estimate once its two conditions hold.
    for n in range(3, 11):
        for trial in range(32):
            beta = F(R.choice((1, 2)), 3)
            theta = F(1, R.choice((64, 128, 512)))
            tuples = [(R.randrange(8), R.randrange(8),
                       R.choice((-1, 1)), R.choice((-1, 1))) for _ in range(n)]
            fixed = R.choice((-1, 1))
            base = R.randrange(1, 8)
            if trial == 0:
                tuples = [(0, 0, 1, -1)]*n
            fixed_mass = base * theta.denominator
            tot = fixed_mass + sum(w[0] for w in tuples)
            if any(w[0] > theta*tot or w[1] > theta*(tot-w[0]+w[1]) for w in tuples):
                continue
            kept = [i for i in range(n) if R.randrange(3) < 3*beta]
            assert fixed_mass+sum(tuples[i][0] for i in kept) >= beta*tot/4
            vals = {}
            for x in range(2**n):
                if any((x>>i)&1 for i in kept):
                    continue
                num, z = fixed_mass*fixed, fixed_mass
                for i, w in enumerate(tuples):
                    b = (x>>i)&1
                    num += w[b]*w[2+b]
                    z += w[b]
                assert 4*z >= beta*tot
                vals[x] = F(num, z)
                for bit in choose(x, 1):
                    assert abs(vals[x]-vals[x^bit]) <= 16*theta/beta
                    counts['retained-mass edge bounds'] += 1
    # Counterexample to extrapolating from the center and neighbors alone.
    # Every moving switch turns off one blocker. Only the all-off corner
    # can change the quantized mean.
    for k in (12, 32, 64):
        vals = [F(1, j+1) for j in range(k+1)]
        assert vals[0] == 1 and max(vals[1:]) == F(1, 2)
        assert all(v < F(3, 4) for v in vals[k-2:])
        assert F(1, k) < F(1, 8)
        counts['concentration after jointly deleting light blockers'] += 1


def one_plant_gap():
    # Worst negative score has magnitude C exactly on the high-density tail.
    for n in range(1, 321):
        base = [F(comb(n, z), 2**n) for z in range(n+1)]
        density = [F(3*z, 2*n) for z in range(n+1)]
        assert sum(x*y for x, y in zip(base, density)) == F(3, 4)
        tail = sum(x for x, y in zip(base, density) if y > 1)
        for c in (1, n, n*n):
            worst = F(1, 4) + sum(x*(1-y)*(c if y > 1 else 1)
                                  for x, y in zip(base, density))
            assert worst >= F(1, 2) - (c-1)*tail/2
            if n >= 64 and c <= n:
                assert worst >= F(2, 5)
            counts['single-plant gap extrema'] += 1
    # Positive margin need not produce a positive expectation with one plant.
    assert F(1, 4) - F(3, 4)*100 < 0


if __name__ == '__main__':
    one_plant_gap()
    for n in range(1, 6):
        for rectangles in protocols(n):
            orientation(n, rectangles)
    spectral()
    adaptive()
    thinning()
    for k in sorted(counts):
        print(k, counts[k])
    print('PASS')
