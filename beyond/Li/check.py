"""Exact, finite checks for the product argument. No numerical linear algebra."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, isqrt, prod


def levels(b):
    r = isqrt((b - 1) // 16)
    nodes = [0] + [1 + 16 * i * i for i in range(r + 1)]
    assert 0 <= min(nodes) < max(nodes) <= b
    w = {t: F(1, prod(t - u for u in nodes if u != t)) for t in nodes}
    z = sum(map(abs, w.values())) * (1 if w[0] > 0 else -1)
    a = {t: u / z for t, u in w.items()}
    assert a[0] >= F(7, 17)
    assert sum(map(abs, a.values())) == 1
    assert abs(a[1] / a[0]) == prod(1 + F(1, 16 * j * j) for j in range(1, r + 1))
    for i in range(1, r + 1):
        t = 1 + 16 * i * i
        assert abs(a[t] / a[1]) == F(2 * factorial(r)**2,
                                      t * factorial(r - i) * factorial(r + i))
    for h in range(r + 1):
        assert sum(u * t**h for t, u in a.items()) == 0
    return r + 1, a


def check_lift():
    rows = list(combinations(range(4), 2))
    cols = list(range(4))
    signed = [[1 - 2 * (v in u) for v in cols] for u in rows]
    assert all(sum(row) == 0 for row in signed)
    assert all(sum(col) == 0 for col in zip(*signed))
    for a, b in product(cols, repeat=2):
        assert sum(row[a] * row[b] for row in signed) == 8 * (a == b) - 2
    for m in (1, 2, 3):
        hist = [0] * (1 << m)
        for choices in product(product(range(6), cols), repeat=m):
            hist[sum((v in rows[u]) << i for i, (u, v) in enumerate(choices))] += 1
        assert hist == [12**m] * (1 << m)


def check_tensor():
    for b in (1, 2, 3):
        j, a = levels(b)
        for q in (1, 2, 3):
            m = b * q + 1
            psi = []
            for x in range(1 << m):
                if x >> (b * q):
                    psi.append(F(0))
                    continue
                h = [((x >> (i*b)) & ((1 << b) - 1)).bit_count() for i in range(q)]
                psi.append(prod(a.get(t, F(0)) / comb(b, t) for t in h))
            assert sum(map(abs, psi)) == 1
            assert psi[0] >= F(1, 4**q)
            # Unnormalized Walsh transform, including a padded bit.
            for k in range(m):
                for i in range(1 << m):
                    if i & (1 << k):
                        continue
                    y = i | (1 << k)
                    psi[i], psi[y] = psi[i] + psi[y], psi[i] - psi[y]
            assert min(i.bit_count() for i, v in enumerate(psi) if v) == q*j


def check_parameters():
    for m in range(1, 2001):
        for q in (1, max(1, m//3), isqrt(m), m):
            b = m // q
            j = isqrt((b-1)//16) + 1
            assert q*b <= m <= 2*q*b and 16*j*j >= b
            assert isqrt((q*q*b-1)//16) + 1 <= q*j
            assert 2**(q-1) * 2 * 4**q <= 2**(6*q)
            assert 2**(q-1) * 4**q == 2**(q-1 + 2*q)
    # Finite middle-layer exclusion. For L >= 3 use e < 1/3 and p <= L.
    assert comb(16, 8) > 2*4*comb(4+8, 8)
    assert 3**8 > 2**12
    for L in range(3, 5001):
        s = L**2
        k = (4*s + 2) // 3
        assert 4*s + 1 <= 2**(2*L)
        assert 4*s - 3*L - 1 > s + k


if __name__ == "__main__":
    for b in list(range(1, 200)) + [257, 625, 1025, 1601]:
        levels(b)
    print("PASS shifted-square weights, origin mass, vanishing moments")
    check_lift()
    print("PASS block Gram matrix and all fibers through 3 blocks")
    check_tensor()
    print("PASS exact padded Walsh products through 10 bits")
    check_parameters()
    print("PASS degree comparison, rescaling, finite middle-layer bounds")
