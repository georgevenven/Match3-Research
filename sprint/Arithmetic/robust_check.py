"""Exact finite checks for the simultaneous-error arguments. Standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

stats = Counter()


def two(a):
    return F(2)**a


def det(A):
    a = [[F(v) for v in row] for row in A]
    d = F(1)
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return F(0)
        if j != i:
            d = -d
            a[i], a[j] = a[j], a[i]
        x = a[i][i]
        d *= x
        for j in range(i+1, len(a)):
            c = a[j][i]/x
            for s in range(i, len(a)):
                a[j][s] -= c*a[i][s]
    return d


def independent(rows):
    piv = {}
    answer = []
    for row in rows:
        v = list(map(F, row))
        for i, f in sorted(piv.items()):
            if v[i]:
                v = [x-v[i]*y for x, y in zip(v, f)]
        j = next((j for j, x in enumerate(v) if x), None)
        if j is not None:
            answer.append(row)
            piv[j] = [x/v[j] for x in v]
    return answer


def words_and_border(m, k, l):
    W = [w for w in product(range(m), repeat=k) if all(w.count(x) == k//m for x in range(m))]
    rows = set()
    for S in combinations(range(k), l):
        orbits = defaultdict(list)
        for i, w in enumerate(W):
            orbits[tuple(w[j] for j in range(k) if j not in S)].append(i)
        for block in orbits.values():
            rows.add(tuple(int(i in block) for i in range(len(W))))
    B = independent(sorted(rows))
    num = 0
    for w in W:
        size = []
        for i, x in enumerate(w):
            size.append(1+max((size[j] for j in range(i) if w[j] <= x), default=0))
        if max(size) >= l:
            continue
        groups = [[i for i in range(k) if size[i] == a] for a in sorted(set(size))]
        alt = {}
        for perm in product(*(permutations(g) for g in groups)):
            w2 = list(w)
            sign = 1
            for g, p in zip(groups, perm):
                assert all(w[i] > w[j] for i, j in zip(g, g[1:]))
                for i, j in zip(g, p):
                    w2[i] = w[j]
                sign *= (-1)**sum(i > j for i, j in combinations(p, 2))
            alt[tuple(w2)] = sign
        assert max(alt) == w and alt[w] == 1
        assert all(sum(a*alt.get(z, 0) for a, z in zip(row, W)) == 0 for row in rows)
        num += 1
    assert num + len(B) <= len(W)
    stats["leading alternating words"] += num
    stats["orbit tests"] += len(rows)
    return W, B


def block_matrix(H, B):
    return ([list(row)+[v[i] for v in B] for i, row in enumerate(H)] +
            [list(v)+[0]*len(B) for v in B])


def borders(rng):
    for size in range(2, 9):
        for t in range(1, size):
            B = independent([tuple(rng.randrange(2) for _ in range(size)) for _ in range(t)])
            if not B:
                continue
            t = len(B)
            for nu in (-3, 0, 4):
                U = [[F(rng.randint(-10, 10), 7) for _ in range(size)] for _ in B]
                V = [[F(rng.randint(-10, 10), 11) for _ in range(size)] for _ in B]
                S = [[two(nu)*rng.randint(-10, 10) for _ in range(size)] for _ in range(size)]
                H = [[S[i][j]+sum(B[a][i]*U[a][j]+V[a][i]*B[a][j] for a in range(t))
                      for j in range(size)] for i in range(size)]
                z, zz = det(block_matrix(S, B)), det(block_matrix(H, B))
                assert z == zz and (z/two(nu*(size-t))).denominator == 1
                stats["nonsingular borders"] += bool(z)
                stats["border determinants"] += 1


def digits(x, b):
    assert abs(x) < 1 and (x*2**b).denominator == 1
    t = int(abs(x)*2**b)
    out = [(j, two(-j)*(1 if x > 0 else -1)) for j in range(1, b+1) if t & (1 << (b-j))]
    assert sum(z for j, z in out) == x
    return out


def trunc(values, b, q, cap):
    # Each entry is (T, Z, G, off). Charge only selected binary digits.
    terms = {(0, 0): F(1)}
    for T, Z, G, off in values:
        nxt = defaultdict(F)
        for (cost, r), x in terms.items():
            nxt[cost, r] += x*G
            nxt[cost, r+1] += x*Z
            if off:
                for j, z in digits(T, b):
                    if cost+q+j <= cap:
                        nxt[cost+q+j, r] -= x*z
        terms = {k: v for k, v in nxt.items() if v}
    return terms


def powers():
    for args in ((2, 4, 3), (2, 6, 5), (2, 8, 7), (3, 6, 5)):
        words_and_border(*args)
    k = 4
    l = 4
    W, B = words_and_border(2, k, l)
    assert B == [(1,)*len(W)]
    y = [1, 1, 1, -1, -1, -1]
    # A slice in the first leg. Its off-diagonal entries are small dyadics.
    for b, q in ((3, 1), (4, 17)):
        tbl = {}
        for i, j, h in product(range(2), repeat=3):
            Z = F((i+1)*(1+j+h), 2**b)
            G = F(2**q * (1+j) if i == j == h else 0)
            tbl[i, j, h] = Z+G, Z, G, not (i == j == h)
        for cap in (0, q+1, q+b, 2*(q+b), k*(q+b)):
            nu = q*k - cap - (q+b)*(l-1)
            H = [[F(0) for _ in W] for _ in W]
            J = [[F(0) for _ in W] for _ in W]
            for a, c, h in product(range(len(W)), repeat=3):
                values = [tbl[pos] for pos in zip(W[a], W[c], W[h])]
                terms = trunc(values, b, q, cap)
                full = sum(terms.values())
                safe = sum(v for (z, r), v in terms.items() if r < l)
                assert (safe/two(nu)).denominator == 1
                if cap == k*(q+b):
                    assert full == (prod(x[0] for x in values) if a == c == h else 0)
                H[a][h] += y[c]*full
                J[a][h] += y[c]*safe
                stats["graded tensor entries"] += 1
            for h in range(len(W)):
                assert len({H[a][h]-J[a][h] for a in range(len(W))}) == 1
            d = det(block_matrix(H, B))
            assert d == det(block_matrix(J, B))
            assert (d/two(nu*(len(W)-len(B)))).denominator == 1
            stats["graded bordered tests"] += 1
            stats["nonzero graded determinants"] += bool(d)
    for k in range(1, 32):
        for h in range(1, k+1):
            for u in range(k+1):
                z = sum((-1)**j * comb(h, j) for j in range(min(h, u)+1))
                assert z == (0 if h <= u else (-1)**u * comb(h-1, u))
                stats["truncated binomial sums"] += 1


def cantor(m):
    return [sum(z*3**j for j, z in enumerate(w)) for w in product(range(2), repeat=m)]


def upper():
    for m in range(1, 5):
        labels = cantor(m)
        H = max(labels)+1
        pairs = [(x, x+t, x+2*t) for x in range(min(5, H)) for t in labels]
        for r in [1, len(pairs)//2, len(pairs)]:
            used = pairs[:r]
            X = {(x, y): i for i, (x, y, z) in enumerate(used)}
            Y = {(x, z): i for i, (x, y, z) in enumerate(used)}
            Z = {(y, z): i for i, (x, y, z) in enumerate(used)}
            assert len(X) == len(Y) == len(Z) == r
            found = [(i, j, Z[y, z]) for (x, y), i in X.items()
                     for (u, z), j in Y.items() if x == u and (y, z) in Z]
            assert sorted(found) == [(i, i, i) for i in range(r)]
            stats["induced triangle labels"] += r
        d = len(labels)
        for t in (1, 3, 6):
            for ap in (False, True):
                loss = F(0)
                b = 2*H*t if ap else t*(d*d-1)
                for i, j, k in product(range(d), repeat=3):
                    e = t*(labels[i]+labels[j]-2*labels[k]) if ap else t*(i+d*j-(d+1)*k)
                    z = two(e)
                    g = -z if e > 0 else 0
                    v = -z if e < 0 else 0
                    assert z+g+v == int(i == j == k)
                    assert (z*two(b)).denominator == (F(g)/two(t)).denominator == 1
                    loss += v*v
                    stats["rank-one grid entries"] += 1
                assert loss/d <= F(d if ap else 1, 4**t-1)


def graph(rng):
    for d in range(1, 9):
        for _ in range(40):
            b, q = rng.randrange(4), rng.randrange(1, 6)
            U = set(range(d))
            edges, bad, lost, Q = set(), 0, set(), 0
            for i, j, k in product(U, repeat=3):
                diag = int(i == j == k)
                noise = rng.choice([0]*16+[-2, -1, 1, 2])
                if diag and rng.randrange(5) == 0:
                    noise = 2**b
                G = rng.randint(-3, 3)
                A = 2**b * diag - 2**(b+q)*G - noise
                Q += noise*noise
                if diag and A % 2**(b+q) == 0:
                    lost.add(i)
                if not diag and A % 2**(b+q):
                    bad += 1
                    edges.add(tuple(sorted((i, j if i != j else k))))
            S = U-lost
            v = len(S)
            assert 4**b * (d-v) + bad <= Q
            size = 0
            while S:
                hood = {i: {i} | {j for j in S if tuple(sorted((i, j))) in edges} for i in S}
                S -= min(hood.values(), key=len)
                size += 1
            assert v*v <= size*(v+2*bad)
            if 2*Q <= 4**b*d:
                assert d <= 4*4**b*size
            stats["integer-energy graphs"] += 1


if __name__ == "__main__":
    rng = Random(46243)
    graph(rng)
    borders(rng)
    powers()
    upper()
    for key in sorted(stats):
        print("PASS", key, stats[key])
