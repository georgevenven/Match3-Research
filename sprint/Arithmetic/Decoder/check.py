"""Finite, independent checks for the scalar and affine decoder arguments."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, floor


def shells():
    for n in range(1, 7):
        observed = Counter(sum(t not in (0, 7) for t in w) for w in product(range(8), repeat=n))
        assert observed == {j: 2**n * comb(n, j) * 3**j for j in range(n + 1)}
    for n in range(1, 81):
        for t in range(1, n + 1):
            assert min(comb(n, j) * 3**j for j in range(t, n+1)) >= comb(n, t)
    # In the power-of-two case a degree n-1 polynomial can spend all its
    # error on the first positive shell. Its nth finite difference vanishes.
    for n in (4, 8, 16, 32, 64):
        y = [F(1), F(1, n)] + [F(0)] * (n - 1)
        assert sum(comb(n, j)*3**j*y[j]**2 for j in range(1, n+1)) == F(3, n) < 1
        for _ in range(n-1):
            y = [b-a for a, b in zip(y, y[1:])]
        assert y[0] == y[1] != 0
    print("PASS shell counts, binomial bound and degree n-1 example")


def residue():
    for v in range(1, 6):
        N = 2**(64*v)+1
        n, pad = divmod(N-1, 3)
        scale = 2**(192*65*v)
        c, rem = divmod(scale+1, N)
        assert rem == 0 and pad <= 2 and N <= 2**(65*v)
        for s in (0, 1, 2, 3, n//2, n-1, n):
            a = 1+(2*scale*s)//N
            assert a == int(s == 0)+2*c*s
            for q in (1, 2, 3, 7):
                assert pow(a, q, 2**q) == int(s == 0)
            assert 2*s*(scale//N) == (2*s*scale)//N-(max(2*s-1, 0))
    print("PASS exact post-sum residue on five legal scales")


def tick(N, high, beta, internal):
    """Return the marker's output in grid ticks for a low weight beta."""
    D = 2**(192*(N-1).bit_length())
    if internal:
        low = floor(D*beta)
        prob = D*D // (high*D + (N-high)*low)
        return 3*prob // D
    return floor(3 / (high+(N-high)*beta))


def probe():
    for N in [*range(10, 90), 127, 128, 129, 100003, 2**63-1]:
        for internal, weight in product((False, True), (F(3, 2*N), F(2, N))):
            for h in {1, 2, 3, N//2, N-1, N}:
                assert tick(N, h, weight, internal) == int(h == 1)
    print("PASS both roundings at the two extremes of the calibrated interval")


def cycle(n, pad):
    N = 3*n+1+pad
    K, M = 40*n, N**4
    probe_bits = {h: {tick(N, h, weight, internal)
                      for internal in (False, True) for weight in (F(3, 2*N), F(2, N))}
                  for h in range(1, N+1)}
    for w in product((0, 1), repeat=3*n):
        keys = [j if bit else 3*(j//3)+(j+2)%3 for j, bit in enumerate(w)]
        xs = [K+i if bit else 3*K-i for i, bit in zip(keys, w)]
        xs += [M-4*K] + [13*K+i for i in range(pad)]
        locate = {x: i for i, x in enumerate(xs)}
        assert len(locate) == N and min(xs) > 0 and max(xs) < M
        freq = Counter(keys)
        mixed = [freq[j] == 2 for j in keys] + [False]*(1+pad)
        disagreements = sum(len(set(w[j:j+3])) == 2 for j in range(0, 3*n, 3))
        assert sum(mixed) == 2*disagreements
        for i, x in enumerate(xs):
            partners = [(j, locate[(-x-y) % M]) for j, y in enumerate(xs) if (-x-y) % M in locate]
            assert all(len({i, j, k}) == 3 for j, k in partners)
            h = 1 + sum(mixed) * (mixed[i] or i == 3*n)
            assert probe_bits[h] == {1 - int(bool(partners))}
            if i == 3*n:
                assert probe_bits[h] == {int(disagreements == 0)}
    return 8**n


if __name__ == "__main__":
    shells()
    residue()
    probe()
    instances = sum(cycle(n, pad) for n in (3, 4) for pad in range(3))
    print("PASS every row of", instances, "cyclic inputs with all pad counts")
