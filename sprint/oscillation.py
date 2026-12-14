"""Exact checks for oscillation.md, using only the Python standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

stats = Counter()


def mul_linear(p, c):
    out = [F(0)] * (len(p) + 1)
    for j, v in enumerate(p):
        out[j] -= c * v
        out[j + 1] += v
    return out


def level_value(keys, coeff, j, z):
    # t = log(z). The sign of the normalized real sum is exact at rational z.
    return sum(coeff[l] * prod(keys[l] - v for v in keys[:j])
               * F(z) ** (keys[l] - keys[j]) for l in range(j, len(keys)))


def zeros():
    # [Q,2Q] for Q=log(4), with midpoint log(8). Derivative factors
    # use integer exponents divided by their total range.
    for d in range(1, 7):
        for roots in combinations((4, 5, 6, F(13, 2), 8, 10, 12, 15, 16), d):
            p = [F(1)]
            for c in roots:
                p = mul_linear(p, c)
            keys = list(range(d, -1, -1))
            a = list(reversed(p))
            for z in roots:
                assert level_value(keys, a, 0, z) == 0
            for j in range(d):
                val = level_value(keys, a, j, 8) / d**j
                assert abs(val) <= sum(map(abs, a)) / 2**(d-j)
                stats["interpolation inequalities"] += 1
            # Run length with a zero exactly between every pair of nonzeros.
            inner = [F(3), *roots, F(17)]
            grid = sorted([*roots, *((a+b)/2 for a,b in zip(inner,inner[1:]))])
            signs = [(x>0)-(x<0) for x in (level_value(keys,a,0,z) for z in grid)]
            assert sum(i!=j for i,j in zip(signs,signs[1:])) == 2*d
            stats["sharp ternary run bounds"] += 1


def triangular():
    # Recover one count per level. Include possible cancellation within
    # a level and a filler that changes with the other counts.
    for h in range(2, 7):
        for keys in (list(range(h,0,-1)), [j*j for j in range(h,0,-1)]):
            for filler_at in range(h):
                # All levels have a selected count except in the second mode.
                for filler_alone in (False, True):
                    sel = [i for i in range(h) if not filler_alone or i!=filler_at]
                    for powers in (False, True):
                        weights = [F((-1)**i, 3**i if powers else 1) for i in range(h)]
                        fixed = [(i%2)+1 for i in range(h)]
                        n = 5*h
                        cells = Counter()
                        full = Counter()
                        for selected in product((1,2),repeat=len(sel)):
                            m = dict(zip(sel,selected))
                            filler = n - sum(selected) - sum(fixed)
                            assert filler > 0
                            a = [w*(m.get(i,0)-fixed[i]) for i,w in enumerate(weights)]
                            a[filler_at] += weights[filler_at]*filler
                            code = []
                            for j in reversed(sel):
                                pivot = weights[j]*prod(keys[j]-x for x in keys[:j])
                                # Floor in steps of half a pivot, arbitrary centers.
                                u = level_value(keys,a,j,2)
                                code.append((2*u)//abs(pivot))
                            cells[tuple(code)] += 1
                            full[(tuple(code),filler)] += 1
                            stats["triangular count vectors"] += 1
                        assert max(cells.values()) <= h+1
                        assert max(full.values()) == 1
                        stats["nontrivial filler collisions"] += int(max(cells.values())>1)
    assert stats["nontrivial filler collisions"]


def tags():
    for n in range(1,9):
        N = 8*n
        K, M = 4*N*N, N**4
        for x in product((0,1),repeat=n):
            a = [((1 if bit else 7)*K+j)%M for j, bit in enumerate(x)]
            b = [3*K+n*j+n-1-j for j in range(n)]
            t = [(-4*K-n*j-n+1)%M for j in range(n)]
            vals = a+b+t+[16*K%M]
            assert len(set(vals)) == 3*n+1 and N - 2*(3*n)>0
            for i,v in enumerate(t):
                pairs = [(u,w) for u in vals for w in vals if (v+u+w)%M==0]
                expected = [(a[i],b[i]),(b[i],a[i])] if x[i] else []
                assert pairs == expected
                stats["tagged target bits"] += 1


if __name__ == "__main__":
    zeros()
    triangular()
    tags()
    for name in sorted(stats):
        print(name,stats[name])
    print("PASS")
