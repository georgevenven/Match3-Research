"""Finite exact checks of the exterior-power argument, using only the standard library.

We test the inverse identity over Q on mixed systems with known projective
roots, compute the *symbolic* support of every minor at s=2, and test the
unpaired score reduction. None of these checks asserts a genericity result.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb
from random import Random


def sign(seq):
    return (-1)**sum(y < x for i, x in enumerate(seq) for y in seq[i+1:])


def determinant(rows):
    n = len(rows)
    return sum(sign(p) * mult(rows[i][j] for i, j in enumerate(p))
               for p in permutations(range(n)))


def mult(terms):
    a = 1
    for t in terms:
        a *= t
    return a


def inverse(mat):
    n = len(mat)
    a = [[F(x) for x in r]+[F(i == j) for j in range(n)]
         for i, r in enumerate(mat)]
    for j in range(n):
        k = next(i for i in range(j, n) if a[i][j])
        a[k], a[j] = a[j], a[k]
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
    return [r[n:] for r in a]


def bases(s):
    return [list(product(range(s), combinations(range(2*s-1), k)))
            for k in (s-1, s)]


def cell(dst, src):
    i, T = dst
    j, I = src
    if not set(I) <= set(T):
        return None
    k, = set(T) - set(I)
    return (i, j, k), sign((k,)+I)


def polynomial(roots):
    a = [1]
    for t in roots:
        a = [x-t*y for x, y in zip([0]+a, a+[0])]
    return a


def wedge(vectors, I):
    return determinant([[v[i] for i in I] for v in vectors])


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def check_inverse(s):
    # The last coordinate is distinguished. Mix the other coordinates so
    # both exterior vectors have many nonzero Pluecker coordinates.
    p, h = s-1, 2*s-2
    U, V = tuple(range(h)), tuple(range(h+1))
    rows = range(s)
    left, right = [2*t+1 for t in U], [3*t+2 for t in U]
    mix = [[(r+1)**k for k in U] for r in U]
    assert determinant(mix)
    # Nonseparable weights including a large disparity.
    W = [[(10**21 if i == j == 0 else 1)+(i+1)*(j+3) for j in rows] for i in rows]
    g = {}
    for i, j in product(rows, repeat=2):
        for r in U:
            g[i, j, r] = F(sum(mix[r][k]*left[k]**i*right[k]**j for k in U), W[i][j])
        g[i, j, h] = F(5**i * 7**j + 103**(s*i+j), 11)
    src, dst = bases(s)

    def entry(d, b):
        pair = cell(d, b)
        if not pair:
            return F(0)
        (i, j, k), eps = pair
        return eps*W[i][j]*g[i, j, k]

    K = [[entry(d, b) for b in src] for d in dst]
    Ki = inverse(K)
    terms = []
    for A in combinations(U, p):
        x = polynomial(left[k] for k in A)
        y = polynomial(right[k] for k in U if k not in A)
        z = [[W[i][j]*x[i]*y[j] for j in rows] for i in rows]
        R = [[sum(z[i][j]*g[i, j, k] for j in rows) for k in U] for i in rows]
        C = [[sum(z[i][j]*g[i, j, k] for i in rows) for k in U] for j in rows]
        assert all(sum(v[k] for v in R) == 0 for k in U)
        Qz = sum(z[i][j]*g[i, j, h] for i, j in product(rows, repeat=2))
        diag = (-1)**p * Qz * determinant(C[:p]+R[:p])
        assert diag

        def phi(i, T):
            I = tuple(r for r in V if r not in T)
            if h in I:
                return 0
            # Moving e from last to first passes 2p basis vectors.
            return x[i]*sign(I+T)*wedge(C[:p], I)

        u = [y[j]*wedge(R[:p], I) if h not in I else 0 for j, I in src]
        b = [phi(i, T) for i, T in dst]
        image = [dot(r, u) for r in K]
        assert all(v == 0 for v, (_, T) in zip(image, dst) if h not in T)
        terms.append((u, b, image, diag))
    assert len(terms) == comb(h, p)
    for i, (_, b, _, diag) in enumerate(terms):
        for j, (_, _, image, _) in enumerate(terms):
            assert dot(b, image) == (diag if i == j else 0)
    compared = 0
    for a, (_, I) in enumerate(src):
        for b, (_, T) in enumerate(dst):
            if h not in I and h in T:
                assert Ki[a][b] == sum(F(u[a]*f[b], d) for u, f, _, d in terms)
                compared += 1
    print(f"s={s}. Verified {len(terms)} projective roots and {compared} inverse entries exactly.")


def symbolic():
    src, dst = bases(2)
    support = {}
    cancellations = 0
    for k in range(7):
        data = []
        for A, B in product(combinations(dst, k), combinations(src, k)):
            terms = Counter()
            for perm in permutations(range(k)):
                t = [cell(A[i], B[j]) for i, j in enumerate(perm)]
                if all(t):
                    terms[tuple(sorted(a for a, _ in t))] += sign(perm)*mult(b for _, b in t)
            cancellations += sum(not c for c in terms.values())
            proj = set()
            for monomial, coeff in terms.items():
                if coeff:
                    proj.add(tuple(sum((i, j) == (x, y) for i, j, _ in monomial)
                                   for x, y in product(range(2), repeat=2)))
            data.append(proj)
        support[k] = data
    maximal, = support[6]
    assert maximal == {(2, 1, 1, 2), (1, 2, 2, 1)}
    for data in support.values():
        for proj in data:
            for powers in proj:
                assert any(all(a <= b for a, b in zip(powers, m)) for m in maximal)
    count = sum(map(len, support.values()))
    assert count == comb(12, 6)
    print(f"s=2. Verified {count} symbolic minors including the empty minor.")
    print(f"Cancelled monomials discarded before projection = {cancellations}.")


def unpaired():
    rng = Random(1118)
    # One cell with n designated pairs and one unmatched coordinate per side.
    n = 5
    bits = list(product((0, 1), repeat=n+1))
    total = 0
    for _ in range(4):
        A = [[rng.randrange(-3, 4)+(rng.randrange(500, 2000) if i == j < n else 0)
              for j in range(n+1)] for i in range(n+1)]
        left = {x: rng.randrange(-20, 21) for x in bits}
        right = {y: rng.randrange(-20, 21) for y in bits}
        for x, y in product(bits, repeat=2):
            v = sum(x[i]*dot(r, y) for i, r in enumerate(A)) + left[x]+right[y]-250
            assert (v > 0) == (dot(x[:n], y[:n]) > 0)
            total += 1
        d, a, b = min((A[i][i]+A[j][j]-A[i][j]-A[j][i], i, j)
                      for i, j in combinations(range(n), 2))
        assert d > 0
        keep = [i for i in range(n+1) if i not in (a, b)]
        assert sum(4*A[i][i] < d for i in keep if i < n) <= 3
        assert sum(A[i][j]**2 for i, j in product(keep, repeat=2)
                   if i != j or i == n) < 4*d*d
    print(f"Unpaired reduction checked on {total} Boolean score evaluations.")


if __name__ == "__main__":
    for size in (2, 3):
        check_inverse(size)
    symbolic()
    unpaired()
