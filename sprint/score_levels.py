"""Exact arithmetic checks of the two-basis protocol in score_levels.md.
No external dependencies. Lifted coefficients are local, never sent.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def lift(x, levels):
    out = [1]
    for degree in range(1, levels):
        for ix in combinations_with_replacement(range(len(x)), degree):
            v = 1
            for i in ix:
                v *= x[i]
            out.append(v)
    assert len(out) == comb(len(x)+levels-1, levels-1)
    return out


class Basis:
    """Row reduction tracking all coefficients against *original* rows."""
    def __init__(self):
        self.chosen = []
        self.echelon = []

    def add(self, row, tag):
        a = list(map(F, row))
        coeff = [F(0)] * len(self.chosen)
        for i, v, expand in self.echelon:
            w = a[i]
            if not w:
                continue
            a = [x-w*y for x, y in zip(a, v, strict=True)]
            for j, c in enumerate(expand):
                coeff[j] += w*c
        if any(a):
            j = next(i for i,x in enumerate(a) if x)
            z = a[j]
            self.chosen.append(tag)
            self.echelon.append((j, [x/z for x in a], [-x/z for x in coeff]+[1/z]))
            return [F(0)]*len(coeff)+[F(1)]
        return coeff


def bob_support(keys, levels):
    b = Basis()
    for k in keys:
        b.add(lift(k, levels), k)
    return b.chosen


def alice_select(basis, queries):
    b = Basis()
    replay = []
    for q in queries:
        code = [dot(q, k) for k in basis]
        table = {}
        for s in sorted(set(code)):
            table[s] = b.add([int(t == s) for t in code], (q, code.index(s)))
        replay.append(table)
    return b.chosen, replay


def bob_summarize(keys, vals, basis, requests):
    replies = []
    for q, i in requests:
        s = dot(q, basis[i])
        data = Counter()
        for k, v in zip(keys, vals, strict=True):
            if dot(q, k) != s:
                continue
            data["count"] += 1
            for col, value in enumerate(v):
                z = value // 1
                data[col, "whole"] += z
                data[col, "frac", value-z] += 1
                data[col, "real", value] += 1
        replies.append(data)
    return replies


def combine(coeff, replies):
    d = Counter()
    for c, r in zip(coeff, replies):
        for y, x in r.items():
            d[y] += c*x
    assert all(x.denominator == 1 for x in d.values())
    return Counter({k: int(x) for k, x in d.items() if x})


def floor_grid(t, scale):
    return F((t*scale)//1, scale)


def exp_tick(s, scale):
    with localcontext() as ctx:
        ctx.prec = 130
        return floor_grid(F((Decimal(s.numerator)/s.denominator).exp()), scale)


def test(keys, vals, queries, levels, stats):
    assert keys and len(keys) == len(vals)
    basis = bob_support(keys, levels)
    requests, rules = alice_select(basis, queries)
    assert len(requests) <= len(basis) <= min(len(keys), comb(len(keys[0])+levels-1, levels-1))
    replies = bob_summarize(keys, vals, basis, requests)
    stats["remote_keys"] += len(keys)
    stats["sent_keys"] += len(basis)
    stats["selectors"] += len(requests)
    stats["heads"] += 1
    all_levels = set()
    for q, row in zip(queries, rules, strict=True):
        d = {s: combine(c, replies) for s, c in row.items()}
        logits = [dot(q, k) for k in keys]
        assert set(logits) == set(d) and len(d) <= levels
        stats["rows"] += 1
        stats["level_sets"] += len(d)
        stats["signed"] += sum(any(z < 0 for z in c) for c in row.values())
        stats["rational"] += sum(any(z.denominator > 1 for z in c) for c in row.values())
        all_levels.update(d)
        for s, table in d.items():
            subset = [v for t, v in zip(logits, vals) if t == s]
            assert len(subset) == table["count"]
            for col, column in enumerate(zip(*subset)):
                hist = Counter(column)
                assert {k[2]: z for k,z in table.items() if isinstance(k, tuple)
                        and k[:2] == (col, "real")} == hist
                assert table[col, "whole"] + sum(k[2]*z for k,z in table.items()
                       if isinstance(k, tuple) and k[:2] == (col, "frac")) == sum(column)
                stats["histograms"] += 1
        for scale in [16, 1 << 29]:
            weights = {s: exp_tick(s, scale) for s in d}
            Z = sum(weights[s]*v["count"] for s,v in d.items())
            assert Z == sum(weights[s] for s in logits)
            prob = {s: floor_grid(w/Z, scale) if Z else F(0) for s,w in weights.items()}
            for col, column in enumerate(zip(*vals)):
                direct = sum(floor_grid(prob[s]*v, scale) for s,v in zip(logits, column))
                from_frac = sum(prob[s]*v[col, "whole"] + sum(z*floor_grid(prob[s]*k[2], scale)
                                  for k,z in v.items() if isinstance(k, tuple) and k[:2] == (col, "frac"))
                                for s,v in d.items())
                assert direct == from_frac
                stats["floor_coordinates"] += 1
    stats["levels_across_rows_max"] = max(stats["levels_across_rows_max"], len(all_levels))


def main():
    rng = Random(1490067)
    stats = Counter()
    def values(n):
        return [tuple(F(rng.randrange(-47, 59), 8) for _ in range(3)) for _ in range(n)]
    for dim in range(1, 6):
        keys = list(product([0, 1], repeat=dim)) * 3
        rng.shuffle(keys)
        queries = [tuple((i == j)*z for j in range(dim)) for i in range(dim)
                   for z in [-27, -3, 0, 2, 9, 13]]
        test(keys, values(len(keys)), queries, 2, stats)
        queries = [q for q in product([-1, 0, 1], repeat=dim) if sum(map(abs, q)) <= 2]
        test(keys, values(len(keys)), queries, 3, stats)
    for _ in range(120):
        d = rng.randint(1, 4)
        levels = rng.randint(1, 4)
        n = rng.randint(3, 20)
        keys = [tuple(rng.randint(-2, 2) for _ in range(d)) for _ in range(n)]
        candidates = [tuple(F(rng.randint(-5, 5), 2) for _ in range(d)) for _ in range(12)]
        queries = [q for q in candidates if len({dot(q,k) for k in keys}) <= levels] or [(0,)*d]
        test(keys, values(n), queries, levels, stats)
    # On the simplex, pair indicators plus the constant have determinant 2.
    keys = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    qs = [(1,1,0,0), (1,0,1,0), (1,0,0,1)] + keys
    test(keys, values(len(keys)), qs, 2, stats)
    # Vary the order on the even-parity vertices of the three-cube.
    for _ in range(18):
        keys = list(product([0,1], repeat=3))
        q = list(product([0,1], repeat=3))
        q = [t for t in q if sum(t) in (1,2)]
        keys = [k for k in keys if sum(k)%2 == 0]
        rng.shuffle(q)
        rng.shuffle(keys)
        qs = [t for t in q if len({dot(k,t) for k in keys}) <= 2]
        test(keys, values(len(keys)), qs, 2, stats)
    assert stats["signed"] and stats["rational"]
    # Equality logits have three dot coordinates but many distinct raw scores.
    for n in range(5, 30):
        b = Basis()
        for i in range(n):
            scores = [dot((-32*i*i, 64*i, -32), (1,j,j*j)) for j in range(n)]
            assert min(scores) <= -128 and len(set(scores)) > 2
            b.add([int(s == 0) for s in scores], i)
        assert len(b.chosen) == n > 4
    # Understating levels can hide a key's score from the entire basis.
    k = [(0,), (1,), (2,)]
    assert len(bob_support(k, 2)) == 2
    # Integer sums alone fail after probability and product floors.
    v, u = [F(1,2), F(1,2)], [F(1), F(0)]
    assert sum(v) == sum(u)
    assert sum(floor_grid(F(1,2)*x,2) for x in v) != sum(floor_grid(F(1,2)*x,2) for x in u)
    print("exact two-basis communication checks")
    for k in sorted(stats):
        print(k, stats[k])
    print("controls: raw vs rounded rank on 25 sizes, missing level, product floor")
    print("PASS")


if __name__ == "__main__":
    main()
