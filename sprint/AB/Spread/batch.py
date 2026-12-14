"""Rational checks for the integrated Chebyshev gate and the degree budget."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb


def integral(m):
    assert m % 2 == 1
    prev, cur = [1], [0, 1]
    for j in range(2, m + 1):
        nxt = [0] + [2 * a for a in cur]
        for i, a in enumerate(prev):
            nxt[i] -= a
        prev, cur = cur, nxt
    assert not any(cur[::2])
    # T_m(t)/t is a polynomial in t^2.
    q = cur[1::2]
    sq = [0] * (2 * len(q) - 1)
    for i, a in enumerate(q):
        for j, b in enumerate(q):
            sq[i + j] += a * b
    coeff = [F(a, 2 * i + 1) for i, a in enumerate(sq)]
    norm = sum(coeff)
    assert 2 * norm >= F(m, 4)

    def gate(x):
        val = F(0)
        for a in reversed(coeff):
            val = val * x * x + a
        return (1 + val * x / norm) / 2
    return gate


def check_gates():
    count = 0
    for denom in (1, 2, 3, 5, 8):
        tau = F(1, denom)
        gate = integral(64 * denom + 1)
        last = F(0)
        for i in range(-16, 17):
            x = F(i, 16)
            v = gate(x)
            assert v + gate(-x) == 1
            assert last <= v <= 1
            if abs(x) >= tau:
                assert abs(v - int(x > 0)) <= F(1, 16)
            last = v
            count += 1
        assert gate(-tau) <= F(1, 16)
    print("PASS exact integrated gates", count, "points plus endpoints")


@lru_cache(None)
def majority(p, s):
    return sum(comb(2*s + 1, i) * p**i * (1-p)**(2*s + 1-i)
               for i in range(s + 1, 2*s + 2))


@lru_cache(None)
def diff(p, s):
    hi = majority(p, s)
    if not s:
        return 1-hi, hi
    d = hi - majority(p, s - 1)
    assert 2*abs(d) <= 2
    if min(p, 1-p) <= F(1, 16):
        assert abs(d) <= F(1, 4**s)
    return -d, d


@lru_cache(None)
def batch(probs, budget):
    # Store the two bits of the first test as consecutive blocks.
    if not probs:
        return (F(1),)
    size = 1 << len(probs)
    half = size // 2
    total = [F(0)] * size
    for s in range(budget + 1):
        tail = batch(probs[1:], budget-s)
        for bit, val in enumerate(diff(probs[0], s)):
            for i, y in enumerate(tail):
                total[bit * half + i] += val * y
    assert sum(total) == 1
    assert sum(abs(x) for x in total) <= 2**(2*len(probs) + budget)
    return tuple(total)


def distance(v, j):
    return sum(abs(x - int(i == j)) for i, x in enumerate(v))


def check_batches():
    seen = negative = 0
    for h in range(1, 5):
        for bits in product((0, 1), repeat=h):
            j = sum(x << (h-1-i) for i, x in enumerate(bits))
            good = tuple(F(1 + 14*x, 16) for x in bits)
            for k in range(10):
                out = batch(good, k)
                negative += min(out) < 0
                assert distance(out, j) <= F(3**h, 2**k)
                seen += 1
    assert negative
    print("PASS batch tails", seen, "including", negative, "signed approximations")


def check_paths():
    h1, h2 = 2, 2
    k2 = 2*h2 + 9
    k1 = 2*h1 + 2*h2 + k2 + 9
    paths = 0
    args = (F(1, 16), F(15, 16))
    for p in product(args, repeat=h1):
        first = batch(p, k1)
        mu = int(p[0] > F(1, 2))*2 + int(p[1] > F(1, 2))
        for q in product(args, repeat=h2):
            nu = int(q[0] > F(1, 2))*2 + int(q[1] > F(1, 2))
            for wrong in product((F(0), F(1, 3), F(1, 2), F(4, 5), F(1)), repeat=h2):
                second = [batch(q if i == mu else wrong, k2) for i in range(4)]
                joint = [x*y for x, row in zip(first, second) for y in row]
                # Covers every Boolean decoder, including arbitrary negations.
                assert distance(joint, 4*mu + nu) <= F(1, 256)
                paths += 1
    print("PASS two rounds with arbitrary out-of-path scores", paths)


if __name__ == "__main__":
    check_gates()
    check_batches()
    check_paths()
