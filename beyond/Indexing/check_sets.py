"""Exact finite checks for the distinct-label proofs (standard library).

The sizes are deliberately small. These are regressions for the construction
and the counting identities, not tests of an asymptotic rate.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random


def labels():
    # Three bins with no nonconstant 3-term progression. In each, every
    # matched edge belongs to exactly one slot, including discarded mates.
    n = 256
    bases = (0, 151, 453)
    targets = [2*b+95 for b in bases]
    edges = [[(b+j, b+95-j) for j in range(96)] for b in bases]
    all_edges = [pair for group in edges for pair in group]
    for a, b in product(range(len(all_edges)), repeat=2):
        x, y = all_edges[a][0], all_edges[b][1]
        assert (x+y in targets) == (a == b)
    assert all(x+r not in targets for pair in all_edges for x in pair for r in range(600, 616))
    # First 3 edges per bin for one bit on each side, 4 for a public group,
    # 2 for complementary low alternatives, all remaining edges for padding.
    spare = [e for group in edges for e in group[9:]]
    rng = Random(871)
    count = 0
    for mod in (n**2, n**4):
        length = mod//100
        assert length >= 616
        for bits in product(range(2), repeat=6):
            for sel in combinations(range(4), 2):
                left, right = [600], [601]
                for i, group in enumerate(edges):
                    left.append(group[0 if bits[i] else 1][0])
                    right.append(group[0 if bits[i+3] else 2][1])
                    # Sample half of separate groups in alternate directions.
                    acc = right if i % 2 else left
                    acc.extend(group[3+j][i % 2] for j in sel)
                    left.append(602+i if rng.randrange(2) else group[7][0])
                    right.append(605+i if rng.randrange(2) else group[8][1])
                fill = iter(spare)
                left.extend(next(fill)[0] for _ in range(n//2-len(left)))
                right.extend(next(fill)[1] for _ in range(n//2-len(right)))
                a = [4*length+x for x in left]
                b = [12*length+y for y in right]
                assert len(set(a+b)) == len(a+b) == n
                for i, offset in enumerate(targets):
                    z = 16*length+offset
                    expected = bits[i] * bits[i+3]
                    sb = set(b)
                    assert sum((z-x) % mod in sb for x in a) == expected
                    for row in (a+b, a+b[:-1]+[(-z) % mod]):
                        pool = set(row)
                        assert len(pool) == n
                        assert all((z-x) % mod != x for x in row)
                        assert sum((z-x) % mod in pool for x in row) == 2*expected
                    count += 1
    print(f"Fresh labels and three target sums, {count} exact tests at two moduli")


def switching():
    # A necessary exception. The ratio stays exactly at cut 7 even when
    # the denominator increments are distinct and very small.
    d = [Q(1, 10**(90+i)) for i in range(8)]
    for mask in product(range(2), repeat=len(d)):
        z = 1+sum(a*b for a, b in zip(mask, d))
        assert 7+sum(7*a*b for a, b in zip(mask, d)) == 7*z
    # Distinct assignments of superincreasing terms stay separated.
    mu = Q(1, 10**108)
    weights = [mu*4**j for j in range(10)]
    sums = sorted(sum(a*b for a, b in zip(mask, weights))
                  for mask in product(range(2), repeat=len(weights)))
    assert min(b-a for a, b in zip(sums, sums[1:])) >= mu/2

    # In the common-count case use the shared term E(Y), which need
    # not be constant on any slice of the cube. Use a subunit offset z.
    bits = tuple(product(range(2), repeat=5))
    r = [sum((i+1)*v for i, v in enumerate(x)) for x in bits]
    levels = [sum(y) for y in bits]
    z = Q(1, 3)
    eta = Q(1, 10**36)
    e = [sum((-1)**i*v for i, v in enumerate(y))+30+eta for y in bits]
    cuts = []
    for j, l in enumerate(levels):
        row = []
        for a in r:
            k = round((a+e[j])/(z+l))
            row.append(k if abs(a+e[j]-k*(z+l)) <= eta else None)
        cuts.append(row)
    # A single orientation can hit the same cut as another. Only
    # distinct cuts can be subtracted to constrain the shared count.
    size = len(bits)
    hits = [sum(k is not None for k in row) for row in cuts]
    cap = max(max(Counter(v for v in row if v is not None).values(), default=0)
              for row in cuts)
    assert cap <= comb(5, 2)
    same = diff = max_levels = 0
    for i, j in product(range(size), repeat=2):
        support = set()
        for t, row in enumerate(cuts):
            a, b = row[i], row[j]
            if a is None or b is None:
                continue
            if a == b:
                same += 1
            else:
                diff += 1
                l = levels[t]
                support.add(l)
                assert abs(r[i]-r[j]-(a-b)*(z+l)) <= 2*eta
                assert (3*(r[i]-r[j])) % (1+3*l) == 0
        max_levels = max(max_levels, len(support))
    assert sum(hits)**2 <= size*sum(h*h for h in hits)
    assert sum(h*h for h in hits) == same+diff
    assert 0 < same <= cap*sum(hits)
    assert 0 < diff <= size**2 * max_levels * comb(5, 2)
    print(f"Shared-count resampling, {sum(hits)} hits, {same} equal and {diff} unequal cut pairs")


def dot(a, x):
    return sum(i*j for i, j in zip(a, x, strict=True))


def determinant(cols):
    if not cols:
        return 1
    return sum((-1)**i * col[0] * determinant([v[1:] for v in cols[:i]+cols[i+1:]])
               for i, col in enumerate(cols))


def basis(points):
    pivots = max(combinations(points, len(points[0])), key=lambda c: abs(determinant(c)))
    vol = determinant(pivots)
    assert vol

    def coefficients(x):
        c = [Q(determinant(pivots[:j]+(x,)+pivots[j+1:]), vol) for j in range(len(x))]
        assert max(map(abs, c)) <= 1
        assert all(dot(c, row) == v for row, v in zip(zip(*pivots), x))
        return c
    return pivots, list(map(coefficients, points))


def bundles():
    # Rank three with exact zeros and sharply unequal columns. Check
    # successive reservations against every future private address.
    points = [(a, b, c) for a in (0, 4, 10**9) for b in (0, 1, 9)
              for c in (0, 2, 11)]
    rows = [(0, 0, 0), (0, 0, 1), (1, 0, 0), (0, 7, 8), (3, 11, 5)]
    for _ in range(4):
        bundle, _ = basis(points)
        for row in rows:
            assert 3*max(dot(row, p) for p in bundle) >= max(dot(row, x) for x in points)
        points = [p for p in points if p not in bundle]
    # A simultaneous basis for weight and cut diameters with near
    # cancellation. The selected symbols are all removed after each peel.
    labels = [(1, i, i*i) for i in range(-7, 8)]
    peels = []
    for _ in range(3):
        pivots, coeffs = basis(labels)
        assert all(sum(c) == 1 for c in coeffs)
        peels.append(pivots)
        labels = [p for p in labels if p not in pivots]
    for k in range(-4, 5):
        def f(p):
            _, i, i2 = p
            w = 8+i
            v = 2 + Q(1, w) + Q(i2, w*10**90)
            return w*(v-k)
        def diameter(group):
            values = list(map(f, group))
            return max(values)-min(values)
        assert all(4*len(p)*diameter(p) >= diameter(labels) for p in peels)
    # Conditioning on an unordered pair of locations. Each split pair
    # has one fair orientation at the same used address.
    for n in range(2, 10):
        g = n//2
        splits = Counter()
        for sample in combinations(range(n), g):
            inside = set(sample) & {0, 1}
            if len(inside) == 1:
                splits[tuple(sorted(set(sample)-inside)), min(inside)] += 1
        assert 2*sum(splits.values()) >= comb(n, g)
        assert all(splits[s, a] == splits[s, 1-a] for s, a in splits)
    print("Four positional bundles, three disjoint label bases, all half-samples through size 9")


def sign(x):
    return (x > 0) - (x < 0)


def project(tests, point):
    """Eliminate coordinates. Record only extremal affine bounds and ties."""
    box = []
    for axis in range(len(point)):
        for s in (-1, 1):
            box.append((tuple(Q(s*(i == axis)) for i in range(len(point))), Q(1)))
    constraints = box.copy()
    for a, b in tests:
        direction = sign(dot(a, point)-b)
        for s in (-1, 1):
            if s*direction <= 0:
                constraints.append((tuple(s*v for v in a), s*b))
    code = []
    while point:
        y, t = point[:-1], point[-1]
        lower, upper, carry = [], [], []
        for a, b in constraints:
            if a[-1]:
                form = tuple(-v/a[-1] for v in a[:-1])+(b/a[-1],)
                (upper if a[-1] > 0 else lower).append(form)
            else:
                carry.append((a[:-1], b))
        low = max(lower, key=lambda f: dot(f, y+(1,)))
        high = min(upper, key=lambda f: dot(f, y+(1,)))
        code.append([(f, sign(t-dot(f, y+(1,)))) for f in (low, high)])

        def add(u, v):
            carry.append((tuple(i-j for i, j in zip(u[:-1], v[:-1])), v[-1]-u[-1]))
        for f in lower:
            if f != low:
                add(f, low)
        for f in upper:
            if f != high:
                add(high, f)
        add(low, high)
        assert all(dot(a, y) <= b for a, b in carry)
        point, constraints = y, carry
    return code


def point_location():
    rng = Random(78)
    points = list(product(map(Q, (-1, 0, 1)), repeat=3))
    family = [(a, b) for a in points for b in map(Q, (-1, 0, 1))]
    grid = list(product([Q(i, 2) for i in range(-2, 3)], repeat=3))
    witnesses = faces = other = 0
    for j in range(160):
        x = rng.choice(grid)
        tests = rng.sample(family, 1+j % 6)
        if j % 2:
            tests.append(((Q(1), Q(-1), Q(1)), x[0]-x[1]+x[2]))
        code = project(tests, x)
        for y in grid:
            if all(sign(y[axis]-dot(f, y[:axis]+(1,))) == rel
                   for axis, bounds in enumerate(reversed(code)) for f, rel in bounds):
                witnesses += 1
                other += int(x != y)
                faces += int(any(dot(a, y) == b for a, b in tests))
                assert all(sign(dot(a, y)-b) == sign(dot(a, x)-b) for a, b in tests)
    assert other >= 30 and witnesses == 160+other and faces >= 80
    print(f"Vertical decomposition, {witnesses} region memberships including {faces} boundary cases")



def orbits():
    # Check the exact density threshold and collision argument including a
    # fixed point occupied by the designated target itself.
    count = collisions = layouts = 0
    for m in range(2, 13):
        for z in range(m):
            orbit = [min(y, (z-y) % m) for y in range(m)]
            entries = sorted(set(orbit))
            d = len(entries)
            fixed = sum(2*y % m == z for y in range(m))
            assert 2*d == m+fixed and fixed <= 2
            allowed = [x for x in range(m) if x != (-z) % m]
            for n in range(m):
                k = d-n
                for labels in combinations(allowed, n):
                    occ = Counter(orbit[x] for x in labels)
                    yes = any((x+y) % m == z for x, y in combinations(labels, 2))
                    assert yes == (len(occ) < n)
                    if k < 0:
                        assert yes
                    elif yes:
                        empty = [r for r in entries if not occ[r]]
                        assert len(empty) > k
                        if m <= 8:
                            bits = (3*comb(d, k)-1).bit_length()
                            modulus = 1 << bits
                            assert 3*comb(d, k) <= modulus
                            for missing in combinations(entries, k):
                                a = {r: occ[r]-int(r not in missing) for r in entries}
                                unit = next(r for r in empty if r not in missing)
                                assert a[unit] == -1
                                rest = sum(a[r]*(r+3) for r in entries if r != unit)
                                assert sum((rest+a[unit]*u) % modulus == 0
                                           for u in range(modulus)) == 1
                                collisions += 1
                    else:
                        assert d-len(occ) == k
                    count += 1

    # Test actual private alternatives, switches, and orbit padding close
    # to 2N. Unused labels still reserve their orbits before sampling.
    for size in (64, 127, 191):
        for m in (2*size+9, 2*size+10, 2*size+31):
            for z in (0, 1, 6, m-1):
                target = -z % m
                edges = [(x, (z-x) % m) for x in range(m)
                         if x < (z-x) % m and target not in (x, (z-x) % m)]
                bit_edges = edges[:6]
                switch = [pair[0] for pair in edges[6:8]]
                banned = {target, *switch, *(v for pair in bit_edges for v in pair)}
                banned |= {(z-v) % m for v in banned}
                padding = [x for x in range(m) if x not in banned and x <= (z-x) % m]
                assert len(padding) >= size-6
                for a, b, s in product(range(4), range(4), range(2)):
                    x = [bit_edges[3*i+int(not (a >> i & 1))][0] for i in range(2)]
                    y = [bit_edges[3*i+2*int(not (b >> i & 1))][1] for i in range(2)]
                    rows = padding[:size-6]+[switch[s]]+x+y+[target]
                    assert len(rows) == len(set(rows)) == size
                    assert sum((u+v-z) % m == 0 for u, v in combinations(rows[:-1], 2)) == (a & b).bit_count()
                    layouts += 1
    # Affine floor separating successive reciprocal denominators.
    for bound in (8, 61, 143, 16384):
        codes = [2*(bound+1)**2 // q for q in range(1, bound+1)]
        assert len(set(codes)) == bound
    print(f"Orbits, {count} distinct prompts, {collisions} unit coefficients, {layouts} padded layouts")


if __name__ == "__main__":
    labels()
    orbits()
    switching()
    bundles()
    point_location()
