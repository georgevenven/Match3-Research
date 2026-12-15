"""Exact checks for switched signed BMM scores. The right input is column-major."""
from fractions import Fraction as F
from itertools import product


def bits(x, n):
    return [(x >> i) & 1 for i in range(n)]


def differences(x):
    b = bits(x, 6)
    return [b[i] - b[i + 1] for i in (0, 2, 4)]


def diag(x, y):
    z = x & y
    return 2 * (z & 3).bit_count() + 8 * (z >> 2).bit_count()


def sharpness():
    indices = range(64)
    delta = list(map(differences, indices))

    def raw(x, y):
        a, b = delta[x], delta[y]
        return diag(x, y) + a[0]*b[2] + a[1]*(b[0]+b[2]) + a[2]*b[1]

    f, g = [0] * 64, [0] * 64
    for _ in range(4):
        for x, y in product(indices, repeat=2):
            s = raw(x, y)
            if x & y:
                g[y] = min(g[y], f[x] + s)
            else:
                f[x] = min(f[x], g[y] - s)

    def weak(x, y):
        return raw(x, y) + f[x] - g[y]

    for x, y in product(indices, repeat=2):
        label = 1 if x & y else -1
        assert weak(x, y) * label >= 0
        assert (diag(x, y) - 1) * label >= 1
    print("Sharpness certificate  4096 weak inequalities and 4096 strict inequalities")

    for u in (F(0), F(1, 2), F(1000, 1001), 1 - F(1, 10**30), F(1)):
        def score(x, y):
            return (u * weak(x, y) + (1-u) * (diag(x, y)-1)) / 4

        def switch(i, j):
            l, r = 1 << (2*i), 1 << (2*j)
            return score(l, r) - score(2*l, r) - score(l, 2*r) + score(2*l, 2*r)

        mat = [[switch(i, j) for j in range(3)] for i in range(3)]
        assert mat == [[1, 0, u], [u, 4, u], [0, u, 4]]
        for i in range(3):
            mat[i][i] = 0
        assert sum(max(map(abs, row)) for row in mat) == 3*u
        assert sum(max(map(abs, col)) for col in zip(*mat)) == 3*u
        assert sum(x*x for row in mat for x in row) == 4*u*u
    print("Switched endpoints and interior  row and column maxima 3u, squared mass 4u^2")


def two_by_two():
    u = [(1, 0), (1, -1), (1, 1)]
    v = [(1, -1), (1, 0), (0, 1)]
    w = [(2, 1, 1), (-2, 1, 1), (2, -3, 1), (2, -1, 3)]

    def form(row, x):
        return sum(c * (2*x[2*i+1]-1) for i, c in enumerate(row))

    yes, no = [], []
    for i, j in product(range(16), repeat=2):
        x, y = bits(i, 4), bits(j, 4)
        terms = [form(a, x) * form(b, y) for a, b in zip(u, v)]
        for r, s in product(range(2), repeat=2):
            score = sum(c*z for c, z in zip(w[2*r+s], terms))
            score += 8*(x[2*r+1] + y[2*s+1]) + 9*(x[2*r] + y[2*s])-16
            expected = any(x[2*r+k] * y[2*s+k] for k in range(2))
            (yes if expected else no).append(score)
    assert (len(yes) + len(no), min(yes), max(no)) == (1024, 2, -1)
    print("Two by two  1024 tests of three products, min YES 2, max NO -1")


if __name__ == "__main__":
    sharpness()
    two_by_two()
