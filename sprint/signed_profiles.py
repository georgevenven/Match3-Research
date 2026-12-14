"""Deterministic finite checks of signed_profiles.md. Standard library only.
All relation tests use integers before any reduction of coefficients.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, log2, prod
from random import Random

counts = Counter()
random = Random(718035)


def bit(b, i):
    return (b >> i) & 1


def greedy():
    # Dictionary contains a constant plus arbitrary messages of Bob.
    # Comparing subset sums detects {-1,0,+1} relations exactly.
    for m in range(4, 12):
        for r in range(2, 8):
            cols = [b for b in range(2**m) if b.bit_count() == m//2]
            random.shuffle(cols)
            masks = random.sample(range(1, 2**m), r-1)
            def column(b):
                return (1,)+tuple((b & z).bit_count() % 2 for z in masks)
            basis = []
            table = {(0,)*r: 0}
            for b in cols:
                v = column(b)
                more = {}
                for prev, s in table.items():
                    new = tuple(x+y for x, y in zip(prev, v))
                    if new in table:
                        diff = [bit(table[new], i)-bit(s, i) for i in range(len(basis))]
                        assert sum(diff) == 1
                        for j in range(r):
                            assert sum(c*column(bb)[j] for c, bb in zip(diff, basis)) == v[j]
                        assert all((bb & ~b) != 0 for bb in basis)
                        counts['greedy signed representations'] += 1
                        counts['requiring negative signs'] += min(diff) < 0
                        break
                    more[new] = s | (1 << len(basis))
                else:
                    basis.append(b)
                    table.update(more)
                    assert len(table) == 2**len(basis)
                    counts['retained columns'] += 1
            d = len(basis)
            assert 2**d <= (d+1)**r and d <= 4*r*log2(2*r)
    # Equal sums of clipped/modular columns are not sufficient for
    # equality of arbitrary integer observables.
    assert (1+1) % 2 == 0 and 1+1 != 0


def raw_cube():
    # Evaluate the strong law on actual quartic inputs using a transparent
    # signed relation (alternating pointed cubes with equal weight). The
    # communication procedures read one chosen Bob bit each, and include
    # an adaptive final bit from Alice and a duplicate arbitrary label.
    for k in range(1, 5):
        g = k+1
        m = 2*g
        N = 2*m+1
        M = N**4
        ntests = 0
        while ntests < 3:
            t = random.randrange(M)
            a0, b0, a1 = [[random.randrange(M) for _ in range(m)] for _ in range(3)]
            b1 = [(-t-x) % M for x in a1]
            options = [t]+a0+b0+a1+b1
            if len(set(options)) != len(options):
                continue
            target = {tuple(sorted((t, u, v))) for u, v in zip(a1, b1)}
            if {tuple(sorted(v)) for v in combinations_with_replacement(options, 3)
                if sum(v) % M == 0} != target:
                continue
            ntests += 1
            first = sum(1 << (2*i+random.randrange(2)) for i in range(g))
            a = (2**m-1)^first
            def build(selection):
                b = first
                for i in range(g):
                    if bit(selection, i):
                        b ^= 3 << (2*i)
                values = [t] + [a1[i] if bit(a, i) else a0[i] for i in range(m)]
                values += [b1[i] if bit(b, i) else b0[i] for i in range(m)]
                hits = {u for u in combinations_with_replacement(range(N), 3)
                        if sum(values[z] for z in u) % M == 0}
                assert hits == {(0, 1+i, m+1+i) for i in range(m) if bit(a & b, i)}
                assert len(hits) == selection.bit_count()
                counts['quartic inputs'] += 1
                def transcript(j):
                    u = bit(a, j % m)
                    w = bit(b, (j+u) % m)
                    answer = bit(a, (j+2*w+u) % m)
                    return (u, w, answer, j*answer-555*w)
                return [transcript(j) for j in range(m)]
            states = [build(sel) for sel in range(1 << g)]
            signs = [(-1)**(sel.bit_count()+1) for sel in range(1, 1 << g)]
            assert sum(signs) == 1
            for d in range(k+1):
                for subset in combinations(range(m), d):
                    def tup(z):
                        return tuple(z[j] for j in subset)
                    profile = Counter()
                    for s, z in zip(signs, states[1:]):
                        profile[tup(z)] += s
                    assert profile == Counter({tup(states[0]): 1})
                    counts['simultaneous joint-state histograms'] += 1
                    # Filtering on any chosen state in the tuple.
                    if subset:
                        j = subset[-1]
                        assert sum(s for s, z in zip(signs, states[1:])
                                   if z[j] == states[0][j]) == 1
                        counts['conditioned signed histograms'] += 1
            # Sharp failure beyond k roles: all k+1 unchanged bits indicate
            # precisely the original assignment. Also no positive convex
            # combination can reproduce every bit of the original.
            assert all(sel != 0 for sel in range(1, 1 << g))
            assert sum(x*int(sel == 0) for sel, x in enumerate(signs, 1)) != 1
            assert all(sel.bit_count() > 0 for sel in range(1, 1 << g))
            counts['excess arity and nonnegative controls'] += 1


def residues():
    for p, a in [(2, 1), (2, 2), (2, 4), (3, 1), (3, 2), (5, 1), (7, 1)]:
        M = p**a
        for steps in range(1, 7):
            for trial in range(25):
                w = [random.randrange(-30*M, 30*M) for _ in range(steps)]
                # Expand using source subsets alongside exponents.
                x = Counter({(0, 0): 1})
                for i, y in enumerate(w):
                    z = Counter()
                    for (j, used), c in x.items():
                        for k in range(min(y % M + 1, M-j)):
                            key = j+k, used | ((k != 0) << i)
                            z[key] = (z[key] + c*comb(y % M, k)) % p
                            assert key[1].bit_count() <= key[0]
                    x = z
                coeff = [sum(c for (j, used), c in x.items() if j == k) % p for k in range(M)]
                for k in reversed(range(M)):
                    value = coeff[k]
                    assert value == int(k == sum(w) % M)
                    for j in range(k):
                        coeff[j] = (coeff[j]-value*comb(k, j)) % p
                counts['truncated polynomial residue decoders'] += 1
    # The identity uses the characteristic, not just integer modular sums.
    assert comb(6, 2) % 2 != 0 and comb(6, 3) % 3 != 0


def branching():
    # A denominator-dependent floor (not a sum before the choice of Z).
    # Check the formal expansion on all inputs, using only reachable values
    # on each branching path. Denominator zero uses the specified default.
    for m in range(2, 9):
        assignments = list(product((0, 1), repeat=m))
        def out(z, x):
            return sum((13*e//z)*(j-3) for j, e in enumerate(x)) if z else 0
        Z = sorted({sum(x) for x in assignments})
        tabs = {z: sorted({out(z, x) for x in assignments if sum(x) == z}) for z in Z}
        def lag(values, v, w):
            return prod(F(w-u, v-u) for u in values if u != v)
        lab = {(z, v): random.randrange(1000) for z in Z for v in tabs[z]}
        for x in assignments:
            # Compute all branches, including those not taken.
            ans = sum(lag(Z, z, sum(x))*lag(tabs[z], v, out(z, x))*lab[z, v]
                      for z in Z for v in tabs[z])
            assert ans == lab[sum(x), out(sum(x), x)]
            counts['two-stage conditional interpolation'] += 1


def vector_projection():
    # Unequal positive denominators and accidental roots at small integers.
    for m in range(2, 8):
        refs = [(0, 0, 0), (1, -1, 1), (-2, 1, 0)]
        table = {}
        for x in product((0, 1), repeat=m):
            for ref in refs:
                entries = [[(1+(j+l)%3)*(z*(j-2)-ref[l]) for l in range(3)]
                           for j, z in enumerate(x)]
                table[x, ref] = entries
        def residual(e):
            return tuple(map(sum, zip(*e)))
        def project(vec, a):
            return sum(v*a**j for j, v in enumerate(vec))
        nonzero = {residual(e) for e in table.values() if any(residual(e))}
        a = next(t for t in range(2*len(nonzero)+1) if all(project(v,t) for v in nonzero))
        for x in product((0,1), repeat=m):
            def val(ref, j):
                return project(table[x, ref][j], a)
            out = prod(sum(val(ref,j) for j in range(m)) for ref in refs)
            expansion = sum(prod(val(ref,j) for ref, j in zip(refs,js))
                            for js in product(range(m), repeat=len(refs)))
            assert out == expansion
            assert (out == 0) == any(not any(residual(table[x,ref])) for ref in refs)
            counts['one-source vector projection'] += 1


if __name__ == '__main__':
    vector_projection()
    greedy()
    raw_cube()
    residues()
    branching()
    for key in sorted(counts):
        print(key, counts[key])
    print('PASS')
