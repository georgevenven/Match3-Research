from itertools import product
from math import isqrt
from random import Random


def block(x):
    n = len(x)
    b = isqrt(n - 1) + 1
    answer = 0
    for start in range(0, n, b):
        counts = [0] * b
        for z in x:
            i = (z % n) - start
            if 0 <= i < b:
                counts[i] += 1
        for z in x:
            i = ((-x[-1] - z) % n) - start
            if 0 <= i < b:
                answer = (answer + counts[i]) % n
    return answer


def check(x):
    n = len(x)
    truth = sum((a + b + x[-1]) % n == 0 for a in x for b in x) % n
    assert block(x) == truth


total = 0
for n in range(1, 7):
    for x in product(range(1, n + 1), repeat=n):
        check(x)
        total += 1

g = Random(1001)
for _ in range(1000):
    n = g.randrange(7, 140)
    check([g.randrange(1, 1000 * n) for _ in range(n)])

print(total, "exhaustive and 1000 randomized cases passed")
