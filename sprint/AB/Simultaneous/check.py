"""Exact examples for simultaneous threshold rank and decoder claims."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def subsets(xs):
    xs = tuple(xs)
    return [s for k in range(len(xs)+1) for s in combinations(xs, k)]


def rank(a):
    a = [list(map(F, row)) for row in a]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[r], a[i] = a[i], a[r]
        for row in a[r+1:]:
            c = row[j]/a[r][j]
            if c:
                for k in range(j, len(row)):
                    row[k] -= c*a[r][k]
        r += 1
    return r


def bounds():
    rng = Random(82)
    count = 0
    for n in range(4, 9):
        u = range(n)
        ss = subsets(u)
        anchors = [s for s in ss if 3 <= len(s) <= n]
        # The first diagonal may be negative. Its singletons are detected
        # by the pure terms and all other matched pairs have large weights.
        d = [-1]+[rng.randint(80, 125) for _ in u[1:]]
        a = [[d[i] if i == j else F(rng.randint(-2, 2), 128)
              for j in u] for i in u]
        for s, t in product(ss, repeat=2):
            value = -5 + 4*((0 in s)+(0 in t)) + sum(a[i][j] for i in s for j in t)
            assert (value > 0) == bool(set(s).intersection(t))
            if value <= 0:
                allowed = set(u)-set(s)-set(t)
                for b in anchors:
                    if allowed.issuperset(b):
                        assert -sum(d[i] for i in b) < (len(b)-2)*value <= 0
                        count += 1
        # All k-subsets have the required inclusion/omission weights.
        for k in range(3, n):
            family = list(combinations(u, k))
            assert n*sum(sum(d[i] for i in b) for b in family) == k*len(family)*sum(d)
            assert n*sum(sum(d[i] for i in u if i not in b) for b in family) == (
                n-k)*len(family)*sum(d)
    assert 120**2 * 114 < 13**2 * (114-15)**2
    assert 120**2 * 113 >= 13**2 * (113-15)**2
    print("PASS signed anchor inequalities with a negative matching entry", count)


def paired_witnesses():
    # Two disjoint pairs of slots plus one unused coordinate. Both
    # other rows can produce multiple witnesses in the same comparison.
    rng = Random(191)
    outer, n, m = 2, 5, 2
    loc = [(i, k) for i in range(outer) for k in range(m)]
    z = (0, 1)
    anchor = 0
    row = z[0]*m+anchor
    col = z[1]*m+anchor
    ix = [i*n+2*k for i, k in loc]
    a = [[rng.randrange(-3, 4) for _ in range(outer*n)] for _ in range(outer*n)]
    for k in range(n):
        a[z[0]*n+k][z[1]*n+k] += 4096
    c = [[a[i][j]+a[i+1][j+1]-a[i+1][j]-a[i][j+1] for j in ix] for i in ix]

    def select(x, s):
        return [ix[i]+int(v == s) for i, v in enumerate(x) if v]

    def score(x, y):
        # Pure terms depend nonlinearly on each support.
        return -1024+len(x)**3-3*len(y)**2 + sum(a[i][j] for i in x for j in y)

    def hits(x, y, r, s):
        return sum(r*n+k in x and s*n+k in y for k in range(n))

    def bilinear(x, y):
        return sum(c[i][j]*v*w for i, v in enumerate(x) for j, w in enumerate(y))

    count = multiple = 0
    for x, y in product(product((-1, 0, 1), repeat=len(loc)), repeat=2):
        if x[row] != 1 or y[col] != 1 or x[row+1]*y[col+1]:
            continue
        alt = 0
        for s, t in product((-1, 1), repeat=2):
            left, right = select(x, s), select(y, t)
            assert hits(left, right, *z) == (s == t)
            multiple += hits(left, right, 1, 0) >= 2
            val = score(left, right)
            assert (val > 0) == (s == t)
            alt += s*t*val
        assert alt == bilinear(x, y) > 0
        background_x, background_y = list(x), list(y)
        background_x[row] = background_y[col] = 0
        assert abs(bilinear(background_x, background_y)) < c[row][col]
        count += 1
    assert count == 405 and multiple > 0
    assert 64*70 < (70-3)**2 and 64*69 >= (69-3)**2
    # Even t can pass the exact floor test a little earlier.
    assert 4**2*68 < (68//2-1)**2 and 4**2*69 >= (69//2-1)**2
    print("PASS paired witness tests", count, "other targets with multiple hits", multiple)


def signed_tests():
    rng = Random(17)
    rows, cols = 4, 5
    for _ in range(32):
        a = [[rng.randrange(-6, 7) for _ in range(cols)] for _ in range(rows)]
        v = [[rng.randrange(-7, 8) for _ in range(cols)] for _ in range(rows)]
        bound = max(sum(abs(sum(x*y for x, y in zip(row, s))) for row in a)
                    for s in product((-1, 1), repeat=cols))
        inner = sum(x*y for r, w in zip(a, v) for x, y in zip(r, w))
        assert inner**4 <= (2*bound)**4 * sum(x**4 for row in v for x in row)
    print("PASS dimension-free fourth-power estimate", 32)


def tiles():
    for m in (2, 4, 8, 16, 32, 64):
        h = [[1 if (i & j).bit_count() % 2 == 0 else -1 for j in range(m)]
             for i in range(m)]
        assert all(sum(x*y for x, y in zip(a, b)) == m*(i == j)
                   for i, a in enumerate(h) for j, b in enumerate(h))
        # Every tile has a one-dimensional kernel.
        if m <= 8:
            v = sum(h, [])
            a = [[m*m*(i == j) - x*y for j, y in enumerate(v)] for i, x in enumerate(v)]
            assert rank(a) == m*m-1
            assert all(sum(x*y for x, y in zip(row, v)) == 0 for row in a)
        if m in (8, 16):
            # Optimize over binary x exactly for every binary y. The n
            # inner indices are independent copies of this same form.
            worst = 0
            for bits in product((0, 1), repeat=m):
                col = list(bits)
                d = 1
                while d < m:
                    for i in range(0, m, d*2):
                        for j in range(i, i+d):
                            col[j], col[j+d] = col[j]+col[j+d], col[j]-col[j+d]
                    d *= 2
                worst = max(worst, sum(max(a, 0) for a in col), -sum(min(a, 0) for a in col))
            assert worst**2 <= m**3
            for n in range(1, m):
                if 4*n*n < m:
                    assert 2*n*worst < m*m
    print("PASS six sign matrix orders, exact rank defects and binary score bounds")


def quotients():
    rng = Random(23)
    for length in range(1, 8):
        for _ in range(32):
            # Both increments can be signed. Each denominator stays positive.
            pairs = []
            for _ in range(4):
                p = [rng.randrange(-4, 5) for _ in range(length)]
                d = [rng.randrange(-3, 4) for _ in range(length)]
                p0 = rng.randrange(-2, 3)
                d0 = 1+sum(max(0, -x) for x in d)
                pairs.append((p, d, p0, d0))
            answers = {tuple(F(p0+sum(p[i] for i in s), d0+sum(d[i] for i in s))
                             for p, d, p0, d0 in pairs)
                       for s in subsets(range(length))}
            active = {i for i in range(length)
                      if any(p[i]*d0 != p0*d[i] for p, d, p0, d0 in pairs)}
            assert len(active) < len(answers)
            assert len(active) <= sum(len({v[j] for v in answers})-1 for j in range(4))
    # With h toggles identical in all coordinates, the joint count is h+1.
    # Independent binary coordinates exhibit the other branch of the minimum.
    for h in range(1, 9):
        for f in (lambda s: (len(s),)*h, lambda s: tuple(int(i in s) for i in range(h))):
            answers = {f(s) for s in subsets(range(h))}
            assert min(len(answers)-1, sum(len({v[j] for v in answers})-1
                                           for j in range(h))) == h
    print("PASS signed increments and both sharp cases of the joint quotient count")


def bands():
    n = 6
    choices = subsets(range(n))
    for x, y in product(choices, repeat=2):
        hits = set(x) & set(y)
        score = 3*((0 in x)+(0 in y)) + sum(500*(-3)**i for i in hits if i)
        assert (abs(score) > 5) == bool(hits)
        b = 10**15
        score2 = (b+2)*len(hits) + b*((0 in x) and (1 in y))
        assert (score2 == 0 or score2 == b) == (not hits)
    print("PASS one zero diagonal under a band and a large two-band outlier", len(choices)**2)


if __name__ == "__main__":
    bounds()
    paired_witnesses()
    signed_tests()
    tiles()
    quotients()
    bands()
