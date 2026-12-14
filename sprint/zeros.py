"""Exact finite checks for zeros.md. No external libraries.

The tests use formal polynomials at rational exponents and two independent
ways to clear the denominator. Lindemann-Weierstrass is used in the proof,
not inferred from floating point evaluations.
"""
from collections import Counter
from itertools import product, permutations, combinations
from fractions import Fraction as F
from math import prod
from random import Random

rng = Random(1427619)
stats = Counter()


def energy(a):
    d = Counter()
    for s, v in a:
        d[s] += v
    res = sum(c*c for c in d.values())
    assert res == sum(x*y for s, x in a for t, y in a if s == t)
    assert bool(res) == any(d.values())
    return res


def cross(a, b):
    return [(x+y, v-w) for x, v in a for y, w in b]


def same(a, b):
    # Evaluate at a sufficiently large integer base. The signed coefficients
    # of the difference polynomial are smaller than the base. Integer
    # exponents are measured in sixths. Offsets cancel in a normalized mean.
    height = max(abs(v) for _, v in a+b)
    q = 2*len(a)*len(b)*height+5

    def get(z):
        lowest = min(s for s, v in z)
        weights = [q**(s-lowest) for s, v in z]
        return F(sum(w*v for w, (_, v) in zip(weights, z)), sum(weights))
    return get(a) == get(b)


def formal():
    choices = list(product(range(-1, 2), range(-1, 2)))
    words = [w for k in (1, 2) for w in product(choices, repeat=k)]
    for a, b in product(words, repeat=2):
        assert (energy(cross(a, b)) == 0) == same(a, b)
        stats['short ordered ratio pairs'] += 1
    for i in range(650):
        a = [(rng.randrange(-12, 15), rng.randrange(-80, 81))
             for _ in range(rng.randrange(1, 8))]
        # Common additive shifts, arbitrary replication, opposite signs,
        # exact ties, and a possible one-unit perturbation.
        shift = rng.randrange(-11, 10)
        b = [(s+shift, v+w) for s, v in a for w in (1, -1)]
        rng.shuffle(b)
        if i % 2:
            b[0] = (b[0][0], b[0][1]+1)
        assert same(a, b) == (i % 2 == 0)
        assert (energy(cross(a, b)) == 0) == (i % 2 == 0)
        stats['shifted and perturbed means'] += 1
    assert energy([(10**100, 3), (10**100, -3), (-10**100, 1)]) == 1
    assert energy([(10**100, 3), (10**100, -3)]) == 0
    # Numerically treating exp(-10**100) as zero gives the wrong comparison.
    assert energy([(0, 1), (-10000, -1), (0, -1)]) == 1
    for v in [F(t, 7) for t in range(-64, 65)]:
        assert ((v//1 == 0 and -v//1 == 0) == (v == 0))
        stats['paired floor signs'] += 1


def support():
    # The signed witness uses scaled rows. P=D^-2 W has P^2=(3/4)I
    # and is self-adjoint for marginal mu. This avoids square roots.
    p = ((F(1, 2), F(1, 2)), (F(1), -F(1, 2)))
    mu = (F(2, 3), F(1, 3))
    for i, j in product(range(2), repeat=2):
        assert mu[i]*p[i][j] == mu[j]*p[j][i]
        assert sum(p[i][k]*p[k][j] for k in range(2)) == F(3, 4)*(i == j)
    for n in range(1, 8):
        l = list(product((0, 1), repeat=n))
        direct = F(0)
        dual = F(0)
        for x, y in product(l, repeat=2):
            hits = sum(a*b for a, b in zip(x, y))
            signed = prod(mu[a]*p[a][b] for a, b in zip(x, y))
            assert signed == F(1, 3)**n * F(-1, 2)**hits
            # Exact construction with one observed mean for each positive
            # count, and two arbitrary queries selected by the receiver.
            qstate = sum(x) % 2
            value = 2*hits + qstate
            factor = prod((value-(2*j+qstate))**2 for j in range(1, n+1))
            assert (factor == 0) == bool(hits)
            if hits == 0:
                direct += factor*F(1, 3)**n
            dual += signed*factor
            stats['weighted disjointness entries'] += 1
            # The opposite polarity works directly with n products.
            assert bool(sum(a*b for a, b in zip(x, y))) == bool(hits)
        assert dual == direct and direct >= 1
    # One missed positive pattern can flip the sign of the witness.
    n = 12
    assert F(1) + F(-1, 2)*F(3, 3**n)*3**n < 0
    # If only rounded YES values were counted, this promise would falsely
    # be classified as r=1 despite n distinct positive raw values.
    for n in (2, 13, 201):
        means = [-F(k, n+1) for k in range(1, n+1)]
        assert len(set(means)) == n and len({x//1 for x in means}) == 1
        assert F(-1, 2) != F(-1, 3) and -1//2 == -1//3
    stats['polarity, error and rounding controls'] = 3


def comparison_minors():
    # Entries are sparse polynomials in t=exp(1/6). Check vanishing
    # vs independent row elimination over the rationals at enough points.
    def rank(mat):
        a = [[F(x) for x in row] for row in mat]
        m = 0
        for j in range(len(a[0])):
            pivot = next((i for i in range(m, len(a)) if a[i][j]), None)
            if pivot is None:
                continue
            a[m], a[pivot] = a[pivot], a[m]
            for i in range(m+1, len(a)):
                f = a[i][j]/a[m][j]
                a[i] = [x-f*y for x, y in zip(a[i], a[m])]
            m += 1
        return m

    def poly_rank(mat):
        if not mat:
            return 0
        # All entries have degree at most 2; minors of order k have
        # degree at most 2*k. A nonzero one cannot vanish at every sample.
        return max(rank([[sum(x**s*v for s, v in e) for e in row]
                         for row in mat]) for x in range(1, 2*len(mat)+2))

    def determinant_energy(mat, columns):
        terms = Counter()
        for perm in permutations(columns):
            inv = sum(i > j for k, i in enumerate(perm) for j in perm[k+1:])
            for factors in product(*(row[j] for row, j in zip(mat, perm))):
                terms[sum(s for s, v in factors)] += (-1)**inv*prod(v for s, v in factors)
        return energy(terms.items())

    def sample(d):
        return [tuple((rng.randrange(3), rng.randrange(-3, 4)) for _ in range(2))
                for _ in range(d)]

    for d in range(1, 6):
        for k in range(d+1):
            reps = []
            for i in range(3*k+5):
                if len(reps) < k:
                    y = sample(d)
                    if poly_rank(reps+[y]) > len(reps):
                        reps.append(y)
            assert len(reps) == k
            for i in range(6):
                row = sample(d)
                if i == 1:
                    row = [((0, 0),)]*d
                if k and i == 2:
                    row = reps[0]
                if k >= 2 and i == 3:
                    row = [e+f for e, f in zip(reps[0], reps[-1])]
                aug = reps+[row]
                cert = sum(determinant_energy(aug, c)
                           for c in combinations(range(d), k+1))
                assert (cert == 0) == (poly_rank(aug) == k)
                stats['subspace membership via coefficient energies'] += 1


if __name__ == '__main__':
    formal()
    comparison_minors()
    support()
    for k in sorted(stats):
        print(k, stats[k])
    print('PASS')
