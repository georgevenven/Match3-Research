"""Finite-image lemma. Small rational tests with no external dependencies."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, prod


def rank(mat):
    """Exact rational elimination with a dictionary of pivot rows."""
    pivots = {}
    for row in mat:
        row = [F(x) for x in row]
        for i, x in enumerate(row):
            if not x:
                continue
            if i not in pivots:
                pivots[i] = [v / x for v in row]
                break
            for j in range(i, len(row)):
                row[j] -= x * pivots[i][j]
    return len(pivots)


def subsets(s):
    return [z for k in range(len(s)+1) for z in combinations(s, k)]


def permanent(a, i, j):
    return sum(prod(a[x][y] for x, y in zip(i, p)) for p in permutations(j))


def blocks(a):
    n = len(a)
    assert rank(a) == n
    cube = subsets(range(n))
    # Apply inclusion-exclusion to every Taylor coefficient up to maximum degree.
    subs = {x: subsets(x) for x in cube}
    raw = {(i, j): sum(a[h][l] for h in i for l in j) for i, j in product(cube, repeat=2)}
    for i, j in product(cube, repeat=2):
        k = max(len(i), len(j))
        for s in range(k + 1):
            coeff = sum((-1)**(len(i)+len(j)-len(x)-len(y)) * raw[x, y]**s
                        for x in subs[i] for y in subs[j])
            if s < k:
                assert coeff == 0
            elif len(i) == len(j):
                assert coeff == factorial(s) * permanent(a, i, j)

    ranks, dims = [], []
    for k in range(n+1):
        ix = [s for s in cube if len(s) == k]
        ranks.append(rank([[permanent(a, i, j) for j in ix] for i in ix]))
        # Quotient by (L_i)^2 after reducing z_j^2 to zero.
        relations = []
        for s in combinations(range(n), k-2) if k >= 2 else ():
            for row in a:
                relations.append([2 * prod(row[i] for i in j if i not in s)
                                  if set(s) <= set(j) else 0 for j in ix])
        dims.append(len(ix) - rank(relations))
    assert all(x >= y for x, y in zip(ranks, dims))
    assert sum(dims) >= F(1294, 1000)**n
    return ranks, dims


def few_values():
    for h in range(1, 4):
        n = 2*h
        signs = list(product((-1, 1), repeat=n))
        def block(x, y, i):
            return x[i]*(y[i]+y[i+1]) + x[i+1]*(y[i]-y[i+1])
        levels = {sum(block(x, y, i) for i in range(0, n, 2))
                  for x, y in product(signs, repeat=2)}
        assert len(levels) == h+1
        # Centering the bits adds only one-party terms. The mixed rank is 2h.
        a = [[(1-2*(i%2)*(j%2)) * (i//2 == j//2) for j in range(n)]
             for i in range(n)]
        assert rank(a) == 2*(len(levels)-1)


def complete(a, paired):
    """Maximal matching-free pivot and correction from Section 2.

    Rows and columns with the same index < paired are matched. Inputs
    need not come from thresholds for the residual support claim.
    """
    rows, cols = range(len(a)), range(len(a[0]))
    inner = set(range(paired))
    choices = ((x, y) for k in reversed(range(min(len(rows), len(cols)) + 1))
               for x in combinations(rows, k) for y in combinations(cols, k)
               if not (set(x) & set(y) & inner)
               and rank([[a[i][j] for j in y] for i in x]) == k)
    x, y = next(choices)
    k = len(x)
    # Simultaneously solve W P = A[:,J] using exact column operations.
    w = [[F(row[j]) for j in y] for row in a]
    for h, i in enumerate(x):
        pivot = next(j for j in range(h, k) if w[i][j])
        for row in w:
            row[h], row[pivot] = row[pivot], row[h]
        t = w[i][h]
        for row in w:
            row[h] /= t
        for j in range(k):
            if j != h:
                t = w[i][j]
                for row in w:
                    row[j] -= t * row[h]
    factor = [[F(b) for b in a[i]] for i in x]

    def residual(i, j):
        return a[i][j] - sum(w[i][s]*factor[s][j] for s in range(k))

    dropped = inner.intersection(y)
    good = set(rows).difference(x, dropped)
    zeros = set()
    for h, i in enumerate(x):
        if i in inner:
            donor = next((r for r in good if w[r][h]), None)
            if donor is None:
                zeros.add(i)
            else:
                factor[h][i] += residual(donor, i)/w[donor][h]
    assert all(not residual(i, j) for i in rows for j in cols
               if i not in dropped and j not in zeros
               and not (i == j and i in inner))
    matched = inner.difference(dropped, zeros)
    assert rank([w[i] for i in matched]) <= k-len(zeros)
    return k, len(zeros), len(inner.intersection(x)) - len(zeros)


def test_completion():
    from random import Random
    rng = Random(307)
    checks = forced = charged = 0
    for h, b, t in [(4, 4, 4), (6, 6, 6), (5, 6, 3), (7, 5, 4)]:
        for trial in range(60):
            # Mix singular, dense, nonsymmetric and sparse sources.
            d = trial % 5
            u = [[rng.randrange(-1, 2) for _ in range(d)] for _ in range(h)]
            v = [[rng.randrange(-1, 2) for _ in range(d)] for _ in range(b)]
            a = [[sum(x*y for x, y in zip(s, r)) + 8*(i == j < t)
                  for j, r in enumerate(v)] for i, s in enumerate(u)]
            if trial % 3 == 0:
                a[rng.randrange(h)][rng.randrange(b)] += 1
            k, z, corrected = complete(a, t)
            assert k <= d + (trial % 3 == 0)
            checks += 1
            forced += corrected
            charged += z
    assert forced and charged
    print(f"Pivot tests  {checks} matrices, {forced} columns recovered, {charged} set aside")


if __name__ == "__main__":
    u, c0 = F(3, 4), F(1294, 1000)
    assert ((1+u**5)*(1-u**10))**9 > c0**4*(1+u**9)**5
    assert F(13, 12)**14 < 13
    assert F(14, 13)**14 * 13 < c0**14
    print("Rational comparisons for the bound r <= 14(K-1) passed")
    few_values()
    test_completion()
    print("Hadamard pairs attain r = 2(K-1) at K = 2, 3, 4")
    for a in ([[1, 1], [1, -1]], [[1, 2, 4], [2, -1, 5], [7, 0, 3]],
              [[(-1)**((i & j).bit_count()) for j in range(4)] for i in range(4)],
              [[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]],
              [[(i+1)**j for j in range(5)] for i in range(5)]):
        r, q = blocks(a)
        print("Permanent ranks", r, "quotient dimensions", q)
    print("All inclusion-exclusion and dimension checks passed")
