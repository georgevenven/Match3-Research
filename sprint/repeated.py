"""Exact finite tests for repeated.md. Only the Python standard library is needed.
These check algebra, conditioning and execution. They are not asymptotic proofs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

rng = Random(475557)
count = Counter()


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def excessive(z, refs):
    """Test |z.u| > 2 max |d.u| for some u using facet normals of the planar hull."""
    points = set(refs) | {(-x, -y) for x, y in refs}
    if len(points) <= 1:
        return z != (0, 0)
    # Collinear points need an additional parallel test.
    directions = set(points)
    for (x, y), (u, v) in combinations(points, 2):
        directions.add((y-v, u-x))
    return any(abs(dot(z, u)) > 2*max(abs(dot(d, u)) for d in refs)
               for u in directions)


def volume():
    pool = [(0, 0), (0, 1), (1, 2), (2, 4), (-1, -2), (1, -10), (-12, 3)]
    for size in range(2, 6):
        for seq in combinations(range(len(pool)+size-1), size):
            a = [pool[x-i] for i, x in enumerate(seq)]
            large = {i for i, z in enumerate(a) if excessive(z, a[:i]+a[i+1:])}
            assert len(large) <= 2
            pairs = list(combinations(range(size), 2))
            vol = max(abs(det(a[i], a[j])) for i, j in pairs)
            if vol == 0:
                lengths = [dot(d, d) for d in a]
                for i, length in enumerate(lengths):
                    if length == max(lengths):
                        assert large <= {i}
            else:
                for i, j in pairs:
                    if abs(det(a[i], a[j])) == vol:
                        assert large <= {i, j}
            count['volume cases'] += 1

    # Test the exchangeability ratio with all possible locations as the fresh point.
    for values in product((0, 1, -3, 7), repeat=5):
        total = 0
        for i, x in enumerate(values):
            others = values[:i]+values[i+1:]
            energy = dot(others, others)
            if abs(x) <= 2*max(map(abs, others)) and energy:
                total += F(x*x, energy)
        assert total <= 5
        count['exchangeable energy tuples'] += 1


def law():
    for M in (4, 5, 10, 16):
        # The two active symbols are independent before conditioning on t.
        joint = Counter((a, (-t-a) % M) for a, t in product(range(M), repeat=2))
        assert len(joint) == M**2 and set(joint.values()) == {1}
        assert len({(a, (-a) % M) for a in range(M)}) == M
        for t in range(M):
            for a in range(M):
                assert len({((-t-a) % M, v) for v in range(M)}) == M
            # Conditioning on a private A^1=q makes its mate B^1 nonuniform.
            # Even after conditioning on t, all other Bob pairs stay uniform.
            pairs = Counter((b0, (-t-a1) % M) for b0, a1 in product(range(M), repeat=2))
            assert len(pairs) == M**2 and set(pairs.values()) == {1}
            count['conditional pair laws'] += 1
    for u in ((-5, 0, 2, 2), (7, -11, 0, 21), (0, 0, 0, 0), (1, 1, 1, 1)):
        # Exact mean, variance and tail of a sum of randomly oriented light slots.
        errors = [dot(u, s) for s in product((-1, 1), repeat=len(u))]
        assert sum(errors) == 0 and sum(e*e for e in errors) == len(errors)*dot(u, u)
        if dot(u, u):
            assert all(e*e <= len(u)*dot(u, u) for e in errors)
        count['orientation laws'] += 1


def dither():
    for L in range(1, 8):
        signs = list(product((-1, 1), repeat=L))
        for _ in range(42):
            d = [rng.choice((0, 1, -2, 31, 10**20)) for _ in range(L)]
            E = dot(d, d)
            if not E:
                continue
            projs = [dot(d, s) for s in signs]
            assert sum(z*z for z in projs) == E*len(signs)
            assert sum(z**4 for z in projs) <= 3*E**2*len(signs)
            good = [z for z in projs if 4*z*z >= E]
            assert 16*len(good) >= 3*len(signs)
            count['sign moment checks'] += 1
            for step in good[:5]:
                for B in (0, 1, 8, 73):
                    for radius in (0, abs(step), 4*abs(step)+3):
                        start = -step*(B//2)
                        close = sum(abs(start+j*step) <= radius for j in range(B+1))
                        assert (close-1)*abs(step) <= 2*radius
                        assert (close-1)**2*E <= 16*radius**2
                        count['integer anti-concentration tests'] += 1


def compare(a, b):
    return (a > b) - (a < b)


def rank_tests():
    for n in range(1, 10):
        a = [rng.randrange(-2**n, 2**n) for _ in range(2**n)]
        b = [rng.randrange(-2**n, 2**n) for _ in range(2**n)]
        ranks = {x: i for i, x in enumerate(sorted(set(a+b)))}
        for i in range(min(128, 2**n)):
            for x, y in ((a[i], b[i]), (a[i], a[i])):
                l, r = ranks[x], ranks[y]
                # Use exact prefix comparisons to isolate the ranking logic.
                lo, hi = 0, n+2
                while hi-lo > 1:
                    z = (lo+hi)//2
                    if (l >> (n+1-z)) == (r >> (n+1-z)):
                        lo = z
                    else:
                        hi = z
                got = 0 if hi == n+2 else compare(l >> (n+1-hi), r >> (n+1-hi))
                assert got == compare(x, y)
                count['private rank comparisons'] += 1
    for k in range(1, 9):
        for x in range(1, 2**k):
            assert sum((s & x).bit_count() % 2 for s in range(2**k)) == 2**(k-1)
            count['exact random parity laws'] += 1


def execute(trial):
    """Every public transcript branch and every (x,y) in one tiny communication game."""
    n, L = 2, 7
    b = (1, 7, 41, 1800)[trial % 4]
    N = 2*n+1+L*b
    M = N**4
    t = rng.randrange(M)
    U = [rng.randrange(M) for _ in range(L)]
    if trial % 7 == 0:
        U[-1] = U[0]
        U[-2] = 0
        U[-3] = t
        count['repeated formal names'] += 1
    A = [(rng.randrange(M), rng.randrange(M)) for _ in range(n)]
    Z = A+[(rng.randrange(M), (-t-a1) % M) for _, a1 in A]
    # Small J makes nonconstant dither common even on these tiny test instances.
    J = 3
    B = b//(2*J)
    s = [[rng.choice((-1, 1)) for _ in range(L)] for _ in range(J)]
    coeff = [rng.randrange(B+1) for _ in range(J)]
    m = [J*B+dot(col, coeff) for col in zip(*s)]
    assert min(m) >= 0 and max(m) <= b
    public = Counter([t])
    public[0] += L*b-sum(m)
    for u, copies in zip(U,m):
        public[u] += copies
    assert public.total()+2*n == N
    candidates = [(t, None), (0, None)]+[(u, None) for u in U]+[
        (z, i) for i, pair in enumerate(Z) for z in pair]
    levels = [(-4, True), (0, False), (0, True), (3, False), (7, False)]
    r = 2
    # A nonseparable table of arbitrary integer weights and values.
    def f(q, y, c):
        a = (q+3)*(y+7)+c
        w = [1, 1, 2, 7, 29, 10**15][a % 6] if c else 1
        v = ((q ^ (y+3*c)) % 19)-9 if trial % 5 else 0
        return (w*v, w)
    marks = []
    revealed = set()
    for k, (q, own) in enumerate(candidates):
        large = set()
        if own is not None:
            large.add(own)
        for c in range(r):
            origin = f(q, 0, c)
            def D(y):
                z = f(q, y, c)
                return (z[0]-origin[0], z[1]-origin[1])
            refs = list(map(D, U))
            for i, pair in enumerate(Z):
                if any(excessive(D(z), refs) for z in pair):
                    large.add(i)
        if k == 0 or len(large) >= 2:
            revealed |= large
        marks.append(large)
    for k, (q, own) in enumerate(candidates):
        assert len(marks[k] - revealed) <= 1
        if own is not None and own not in revealed:
            assert marks[k] - revealed == {own}
    assert marks[0] <= revealed
    for bits in product((0, 1), repeat=2*n):
        true = [pair[bit] for pair, bit in zip(Z, bits)]
        X = public + Counter(true)
        actual = any((-t-z) % M in X for z in X)
        assert actual == any(bits[i] and bits[i+n] for i in range(n))
        final, simulated = [], [[], []]
        for k, (q, own) in enumerate(candidates):
            rep = ([1, L*b-sum(m)]+m)[k] if own is None else int(q == true[own])
            unknown = list(marks[k]-revealed)
            owner = int((unknown[0] if unknown else own or 0) >= n)
            if own is not None and own not in revealed:
                assert owner == int(own >= n)
            pred = [[], []]
            exact = []
            for c in range(r):
                numerator, denominator = (sum(f(q, z, c)[a]*w for z, w in X.items())
                                          for a in (0, 1))
                exact.append(sum(numerator > h*denominator or (inc and numerator == h*denominator)
                                 for h, inc in levels))
                ans = [0, 0]
                for h, inc in levels:
                    def g(z):
                        a, d = f(q, z, c)
                        return a-h*d
                    def val(z):
                        return g(z)-g(0)
                    base = N*g(0)+val(t)+dot(m, list(map(val, U)))
                    light = set(range(2*n))-marks[k]
                    R = sum((val(Z[i][0])-val(Z[i][1]))**2 for i in light)
                    # Send only a comparison in the repair branch. The two partial
                    # private sums are listed here for exact verification.
                    private = [sum(val(true[i]) for i in light if int(i>=n) == side) for side in (0, 1)]
                    for guess in range(1+bool(unknown)):
                        zsum = base+sum(val(Z[i][guess if i in unknown else bits[i]]) for i in marks[k])
                        twice = 2*zsum+sum(val(a)+val(b) for i, (a, b) in enumerate(Z) if i in light)
                        target = zsum+sum(private)
                        assert (2*target-twice)**2 <= len(light)*R
                        if R == 0:
                            sign = compare(twice, 0)
                            count['zero radius tests'] += 1
                            count['exact ties'] += target == 0
                        elif twice**2 <= 4*20**2*(2*N).bit_length()*R:
                            sign = compare(zsum+private[0], -private[1])
                            count['repaired tests'] += 1
                        else:
                            sign = compare(twice, 0)
                            count['predicted tests'] += 1
                        assert sign == compare(target, 0)
                        ans[guess] += sign > 0 or (inc and sign == 0)
                for guess in range(2):
                    pred[guess].append(ans[guess])
            if not rep:
                continue
            selected = pred[bits[unknown[0]] if unknown else 0]
            assert selected == exact
            final.append((q, tuple(exact), rep))
            simulated[owner].append((q, tuple(selected), rep))
            if k == 0:
                target_state = tuple(selected)
        assert sum(w for _, _, w in final) == N
        # Arbitrary last layer at the public target. Compare direct and split
        # integer sums, both before and after internal floors.
        def head(rows, scale=None, den=1):
            top, mass = 0, 0
            for q, y, copies in rows:
                wt = 1+((q+9*target_state[0]+y[1]**3) % 17)
                value = 2*y[0]-3*y[1]+(q % 5)
                top += copies*value*(wt if scale is None else wt*scale//den)
                mass += copies*wt
            return top, mass
        top, mass = head(final)
        totals = [head(rows) for rows in simulated]
        assert (top, mass) == tuple(map(sum, zip(*totals)))
        tick = N**4
        assert head(final, tick, mass)[0] == sum(head(rows, tick, mass)[0] for rows in simulated)
        count['two-layer executions'] += 1


if __name__ == '__main__':
    volume()
    law()
    dither()
    rank_tests()
    for trial in range(24):
        execute(trial)
    assert all(n > 0 for n in count.values())
    for key in sorted(count):
        print(key, count[key])
    print("PASS")
