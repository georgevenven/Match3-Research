"""Finite checks for stability.md. Standard library only.
Tests of the coding argument, the first-layer fiber, and paths with overrides.
No experiment here proves a bound on asymptotic depth.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

R = Random(191718)
counts = Counter()


def tests_for_switching():
    # Include labels that are codes of the function's output rather than
    # the output itself. Use genuinely nonuniform distributions.
    for n in range(2, 6):
        for trial in range(4):
            w = min(1+trial % 3, n)
            lists = []
            for j in range(n):
                # Each list has one guaranteed bit of information. The
                # remaining output and the chosen clause can vary arbitrarily.
                rules = []
                for _ in range(R.randrange(1, 4)):
                    ids = R.sample([i for i in range(n) if i != j], w-1)
                    rules.append(tuple((i, R.randrange(2)) for i in ids+[j]))
                rules.extend([((j, 0),), ((j, 1),)])
                lists.append(rules)
            probs = [R.randrange(1, 6) for _ in range(n)]
            full = list(product(range(2), repeat=n))

            def out(x, j):
                return next(k for k, term in enumerate(lists[j])
                            if all(x[i] == b for i, b in term))

            table = {x: (sum((x[i] << i) for i in range(n)) % (2+trial))
                     for x in full}
            den = sum(probs)
            num = min(sum(probs[j] for j in range(n) if out(x, j) != out(y, j))
                      for x, y in combinations(full, 2) if table[x] != table[y])
            assert 0 < num <= den
            p = F(num, 128*w*den)

            @lru_cache(None)
            def opt(rho):
                if len({v for x, v in table.items()
                        if all(r == -1 or r == z for r, z in zip(rho, x))}) == 1:
                    return 0
                return 1+min(max(opt(rho[:i]+(b,)+rho[i+1:]) for b in (0, 1))
                             for i in range(n) if rho[i] == -1)

            def decode(code):
                x, msg = code
                x = list(x)
                restore = []
                for j, pos, bits in msg:
                    c = lists[j][out(x, j)]
                    for u, bit in zip(pos, bits):
                        i, b = c[u]
                        assert x[i] == b and i not in restore
                        x[i] = bit
                        restore.append(i)
                for i in restore:
                    x[i] = -1
                return tuple(x)

            tails = [F(0)] * (n+1)
            for restriction in product((-1, 0, 1), repeat=n):
                s = opt(restriction)
                if s == 0:
                    continue
                nr = restriction.count(-1)
                pr = p**nr * ((1-p)/2)**(n-nr)
                for d in range(1, s+1):
                    tails[d] += pr

                def visit(rho, enc, path, mass, raw):
                    if rho.count(-1) <= nr-s:
                        assert decode((enc, path)) == restriction
                        assert mass <= raw * F(den, num)**len(path)
                        counts["weighted prefixes recovered"] += 1
                        if len({j for j, pos, bits in path}) > 1:
                            counts["switches between lists"] += 1
                        return mass
                    if opt(rho) == 0:
                        return F(0)
                    eligible = []
                    for j, rules in enumerate(lists):
                        c = next(t for t in rules if all(rho[i] in (-1, b) for i, b in t))
                        pos = tuple(u for u, (i, b) in enumerate(c) if rho[i] == -1)
                        if pos:
                            eligible.append((j, c, pos))
                    total = sum(probs[j] for j, _, _ in eligible)
                    assert num <= total <= den
                    value = F(0)
                    for j, c, pos in eligible:
                        h = list(enc)
                        for u in pos:
                            i, b = c[u]
                            assert h[i] == -1
                            h[i] = b
                        for bits in product(range(2), repeat=len(pos)):
                            t = list(rho)
                            for u, bit in zip(pos, bits):
                                t[c[u][0]] = bit
                            value += visit(tuple(t), h, path+[(j, pos, bits)],
                                           mass*F(probs[j], total), raw*F(probs[j], den))
                    return value

                assert visit(restriction, restriction, [], F(1), F(1)) >= 1
                counts["minimum depths below random trees"] += 1
            for s in range(1, n+1):
                assert tails[s] <= F(2, 8**s)
                counts["exact depth tails"] += 1


def first_layer_fibers():
    # Each row has its own input-dependent priorities and signed values.
    # For practical test sizes take k far below the proof's safety constant
    # and check the stricter 2/k bound before using any threshold.
    for n in range(3, 9):
        for k in range(1, min(4, n)):
            for trial in range(7):
                heads = R.randrange(1, 4)
                raw = [[[[R.choice([0, 1, 2, 6, 6, 12]) for _ in (0, 1)]
                         for j in range(n)] for i in (0, 1)] for h in range(heads)]
                vals = [[R.randrange(-10, 11) for _ in (0, 1)] for j in range(n)]
                fibers = {}
                for x in range(2**n):
                    own = x & 1
                    mu = []
                    lists = []
                    for h in range(heads):
                        weights = [raw[h][own][j][(x >> j) & 1] for j in range(n)]
                        z = sum(weights)
                        mu.append(F(sum(a*vals[j][(x >> j) & 1]
                                        for j, a in enumerate(weights)), 10*z) if z else F(0))
                        order = sorted((j for j in range(n) if weights[j]),
                                       key=lambda j: (-weights[j], j))[:k]
                        lists.append(tuple((j, (x >> j) & 1) for j in order))
                    fibers.setdefault((own, tuple(lists)), {})[x] = mu
                for group in fibers.values():
                    directions = [i for i in range(n)
                                  if len({(x >> i) & 1 for x in group}) == 2]
                    assert 2**len(directions) == len(group)
                    for x, mu in group.items():
                        for i in directions:
                            diff = max(abs(a-b) for a, b in zip(mu, group[x ^ (1 << i)]))
                            assert diff <= F(2, k)
                            counts["light coordinate changes"] += 1
                    counts["independent loser fibers"] += 1

    # In later layers states need not vary independently. Equal top 16 records
    # with 48 perfectly correlated losers can hide a stable change.
    weights = [2]*16 + [1]*48
    def correlated(bit):
        return F((1 if bit else -1)*48, sum(weights))
    assert correlated(1)-correlated(0) > 1
    assert all(w < weights[15] for w in weights[16:])
    counts["nonproduct fiber counterexample"] += 1


def path_checks():
    # Moving groups contain multiple unequal masses. Test all paths obtained
    # by forcing <=3 bits of a shared random permutation, including changes
    # in a receiver dependency and a different forced switch at each level.
    # A smaller empirical safety threshold makes the checks nontrivial.
    for n, r in [(15, 2), (26, 2), (32, 3)]:
        v = [R.randrange(1, 5) for _ in range(n)]
        w = [R.randrange(1, 5) for _ in range(n)]
        order = R.sample(range(n), n)
        base = n//2
        for size in range(r+1):
            for forced in combinations(range(n), size):
                for bits in product((0, 1), repeat=size):
                    fixed = dict(zip(forced, bits))
                    other = [i for i in order if i not in fixed]
                    a = base+sum((w if b else v)[i] for i, b in fixed.items())
                    p = a+sum(v[i] for i in other)
                    q = a+sum(w[i] for i in other)
                    first = [i for i in order[:n//2] if i not in fixed]
                    second = [i for i in order[n//2:] if i not in fixed]
                    assert 4*(a+sum(v[i] for i in second)) >= p
                    assert 4*(a+sum(w[i] for i in first)) >= q
                    z = p
                    for subset, ref in [(first, p), (second, q)]:
                        for i in subset:
                            nxt = z-v[i]+w[i]
                            assert 4*min(z, nxt) >= ref
                            assert max(v[i]*nxt, w[i]*z)*ref <= 4*max(v[i], w[i])*z*nxt
                            counts["common-path changes"] += 1
                            z = nxt
                    assert z == q
                    counts["overridden paths"] += 1
    for d in range(1, 24):
        for j in range(1, d+1):
            for a in range(1, j+1):
                assert j-a+2 <= 2+2*(j-a) <= 2*d
                if a < j:
                    for c in range(1, a+1):
                        assert j-a+1 + 2+2*(a-c) <= 2+2*(j-c)
                        counts["nested balls"] += 1
    # A fixed path switching all declining groups before the growing ones can
    # erase the denominator completely, despite light groups at both ends.
    assert sum([1]*100 + [0]*100) == sum([0]*100 + [1]*100) == 100
    assert sum([0]*200) == 0
    counts["bad ordering counterexample"] += 1


if __name__ == "__main__":
    tests_for_switching()
    first_layer_fibers()
    path_checks()
    print("Separated states, restriction and path checks")
    for name, num in sorted(counts.items()):
        print(name, num)
    assert counts['switches between lists'] > 0
    print("PASS")

