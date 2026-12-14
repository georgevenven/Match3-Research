"""Small exact checks for shared.md and shared-values.md. No dependencies."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random


def patterns():
    # The two Boolean tests for equality are moved in opposite directions.
    # Identical points stay together and all former ties are now strict.
    points = list(product(range(-3, 4), repeat=2)) + [(0, 0)] * 5
    cases = 0
    for a, b, c in product(range(-2, 3), repeat=3):
        slacks = [a*x + b*y + c for x, y in points]
        shift = min([abs(x) for x in slacks if x] + [1]) * Q(1, 3)
        for sign in (-1, 1):
            moved = [sign*s + shift + Q(2*x + 3*y, 1000)
                     for s, (x, y) in zip(slacks, points)]
            assert all(moved)
            assert [s > 0 for s in moved] == [sign*s >= 0 for s in slacks]
        cases += 1
    # An empty sample of unequal values is allowed. Uniform senders are
    # averaged jointly with the original reference draws, including repeats.
    n, draws = 5, 3
    for v in product(range(2), repeat=n):
        misses = 0
        for sample in product(range(n), repeat=draws):
            z0 = max(sample)
            z1 = max((z for z in sample if v[z] != v[z0]), default=-1)
            for y in range(n):
                misses += (y > z0 or (v[y] != v[z0] and y > z1))
        # Failures are covered by strict fresh maxima for the two value classes.
        # In each of the two classes a fresh winner has probability <=1/(R+1).
        assert misses * (draws+1) <= 2*n**(draws+1)
    print("PASS strict finite patterns, ties and sampled references", cases)


def select():
    rng = Random(21)
    checked = 0
    for length in range(2, 9):
        for _ in range(24):
            left, right = [[rng.randrange(1, 150) for _ in range(length)]
                           for _ in range(2)]
            p, q = [[Q(v, sum(row)) for v in row] for row in (left, right)]
            # Model two directions, reference averages and private averages.
            bad = [[sum(rng.randrange(8) for _ in range(4)) for _ in q]
                   for _ in p]
            if checked % 9 == 0:
                bad = [[0 for _ in q] for _ in p]
            mean = sum(x*y*bad[i][j] for i, x in enumerate(p) for j, y in enumerate(q))
            assert any(bad[i][j] <= 2*mean
                       for i, x in enumerate(p) if x*8*length >= 1
                       for j, y in enumerate(q) if y*8*length >= 1)
            checked += 1
    # Selecting only the diagonal would change an expected cost 1/k into 1.
    k = 101
    assert sum(Q(i == j, k*k) for i in range(k) for j in range(k)) == Q(1, k)
    print("PASS joint selection with zero and nonzero costs", checked)


def det(columns):
    a = [list(map(Q, column)) for column in columns]  # determinant of transpose
    result = Q(1)
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return Q(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            result *= -1
        pivot = a[j][j]
        result *= pivot
        for row in a[j+1:]:
            c = row[j] / pivot
            for k in range(j, len(a)):
                row[k] -= c*a[j][k]
    return result


def moments():
    # Every receiver chooses its own shift. The basis is fixed once.
    e = [(-4, -1), (2, -2), (0, 1), (3, 4), (1, 0), (-1, 2), (0, 0), (2, 3)]
    a = [[x**i * y**j for i in range(3) for j in range(3-i)] for x, y in e]
    b = comb(2+2, 2)
    basis = list(max(combinations(range(len(a)), b), key=lambda s: abs(det([a[i] for i in s]))))
    cols = [a[i] for i in basis]
    d = det(cols)
    assert d
    counts = [1, 3, 5, 2, 1, 4, 6, 7]
    coeff = [Q(0)]*b
    for c, row in zip(counts, a):
        for i in range(b):
            t = det(cols[:i] + [row] + cols[i+1:]) / d
            assert abs(t) <= 1
            coeff[i] += c*t
    for (x0, y0), (u, v), theta in product(e, e, (-12, 0, 17)):
        vals = [(u*(x-x0)+v*(y-y0))*(2*x-y-theta) for x, y in e]
        exact = sum(c*f for c, f in zip(counts, vals))
        assert exact == sum(t*vals[i] for t, i in zip(coeff, basis))
    print("PASS one maximum-volume basis for signed shifted corrections", len(e)**2*3)


def split_polynomial():
    # The separate arguments may be huge. Only their sum has small spread.
    from math import factorial

    def poly(x, n):
        return sum(Q(x**j, factorial(j)) for j in range(n+1))

    cases = 0
    for n in range(15):
        for a, s in product([0, 2, -9, 10**90, -(2**200)], range(-3, 4)):
            b = s - a
            assert poly(s, n) == sum(Q(a**j, factorial(j))*poly(b, n-j)
                                     for j in range(n+1))
            cases += 1
    print("PASS homogeneous Taylor split with cancelling arguments", cases)


def grouping():
    # Prove the transformed max matrix is exactly triangular on every
    # test chain, even with adjacent intervals sharing endpoints.
    for p in range(1, 13):
        tol = 3
        s = [0]
        for i in range(2*p):
            s.append(s[-1]+4*p*tol+1+i)
        rows = [s[2*i]+1 for i in range(p)]
        a = [[Q(max(t, s[2*j+2])-max(t, s[2*j+1]), s[2*j+2]-s[2*j+1])
              for j in range(p)] for t in rows]
        assert a == [[int(i <= j) for j in range(p)] for i in range(p)]
        assert det(a) == 1
        for i in range(p):
            a[i] = [v-(a[i+1][j] if i+1 < p else 0) for j, v in enumerate(a[i])]
        assert a == [[int(i == j) for j in range(p)] for i in range(p)]
    count = 0
    s = [-25, -12, -1, 0, 3, 8, 10, 12, 13, 20, 33, 80]
    for mask in range(1 << len(s)):
        thresholds = [v for i, v in enumerate(s) if (mask >> i) & 1]
        width = 11
        color = [0]*len(s)
        for i in reversed(range(len(s))):
            color[i] = max([0] + [1+color[j] for a in range(i, len(s))
                                   for j in range(a+1, len(s)) if s[j]-s[a] > width
                                   and any(s[a] < t < s[j] for t in thresholds)])
        for c in set(color):
            vals = [v for v, k in zip(s, color) if c == k]
            for t in thresholds:
                assert max(vals) <= t or min(vals) >= t or max(vals)-min(vals) <= width
        count += 1
    print("PASS triangular rank witness and common logarithm groups", count)


if __name__ == "__main__":
    patterns()
    select()
    moments()
    split_polynomial()
    grouping()
