"""Finite checks of the small-target block schedule. Python standard library."""
from bisect import bisect_right
from collections import Counter
from itertools import combinations_with_replacement, product
from random import Random

stats = Counter()


def feasible(t, x, y, count, strict):
    return not strict or all(count[z] >= c for z, c in Counter((t, x, y)).items())


def predecessor(seq, y, B):
    a = 1
    while B ** a < len(seq):
        a += 1
    p = 0
    for k in range(a, 0, -1):
        stride = B ** (k - 1)
        keys = [(p * B + i) * stride for i in range(B)]
        slots = [seq[r] + 1 if r < len(seq) else 0 for r in keys]
        nxt = [i for i, v in enumerate(slots) if v and v - 1 <= y]
        if not nxt:
            p = -1
            break
        p = p * B + max(nxt)
    assert p == bisect_right(seq, y) - 1
    stats["searches"] += 1
    return p


def oracle(rows, M, T, U, V, strict):
    count = Counter(rows)
    got = set()
    for t, x in product(T, U):
        y = (-t-x) % M
        if y in V and feasible(t, x, y, count, strict):
            got.add((t, x, y))
    return got


def scheduled(rows, M, T, U, V, strict, B, b=None, force=False):
    count = Counter(rows)
    d = len(count)
    b = b or 16 * B
    assert len(T) <= B and T | U | V <= set(rows)
    seq = [sorted(U), sorted(V)]
    if d <= b and not force:
        stats["small broadcasts"] += 1
        return {(t, x, y) for t, x, y in product(T, U, V)
                if (t+x+y) % M == 0 and feasible(t, x, y, count, strict)}
    parts = [[s[i:i+b] for i in range(0, len(s), b)] for s in seq]
    tasks = [(t, h, side, j) for t in sorted(T) for h in range(3)
             for side in range(2) for j in range(len(parts[side]))]
    if not force:
        assert len(tasks) <= d
        stats["feasible tasks"] += len(tasks)
    if any(len(s) % b for s in seq):
        stats["short tails"] += 1
    got = set()
    marked = set()
    for t, h, side, j in tasks:
        block = parts[side][j]
        endpoint = block[-1] if side else block[0]
        w = h*M - t
        r = predecessor(seq[1-side], w-endpoint, B)
        if r < 0:
            continue
        other = parts[1-side][r//b]
        left, right = (other, block) if side else (block, other)
        rhs = set(right)
        for x in left:
            y = w - x
            if y in rhs and feasible(t, x, y, count, strict):
                got.add((t, x, y))
                marked.update((t, x, y))
    assert marked == {x for triple in got for x in triple}
    return got


def test(rows, M, T, U, V, strict, B, b=None, force=False):
    gold = oracle(rows, M, T, U, V, strict)
    result = scheduled(rows, M, T, U, V, strict, B, b, force)
    assert gold == result
    support = {v for e in gold for v in e}
    got = {v for e in result for v in e}
    assert [x in support for x in rows] == [x in got for x in rows]
    stats["schedules"] += 1
    stats["hits"] += len(gold)


def main():
    for n in range(1, 7):
        M = n**4
        vals = sorted({0, 1 % M, 2 % M, (M-1) % M, (M-2) % M, M//2})
        for rows in combinations_with_replacement(vals, n):
            S = set(rows)
            for t in sorted(S):
                for strict in (False, True):
                    test(rows, M, {t}, S, S, strict, 2)
                    # Exercise the coverage lemma below the worker threshold.
                    for b in (1, 2, 3):
                        test(rows, M, {t}, S, S, strict, 2, b=b, force=True)
    rng = Random(2147)
    for n in (83, 132, 255, 400, 719, 1025):
        M = n**4
        B = next(i for i in range(2, n) if i**3 >= n)
        for repeat in range(16):
            d = n - rng.randrange(n//9)
            rows = rng.sample(range(1, M//4), d)
            rows[0:4] = [0, M-1, 1, M//2]
            for i in range(4, 4+B):
                rows[-i] = (-rows[i]-rows[i+B]) % M
            rows += rng.choices(rows, k=n-d)
            T = {0, 1, *rows[4:4+B-2]}
            rng.shuffle(rows)
            S = set(rows)
            U = set(rng.sample(sorted(S), len(S)*4//5))
            V = set(rng.sample(sorted(S), len(S)*3//5))
            for strict in (False, True):
                test(rows, M, T, S, S, strict, B)
                test(rows, M, T, U, V, strict, B)
                test(rows, M, set(), U, V, strict, B)
                test(rows, M, T, set(), V, strict, B)
    for k in sorted(stats):
        print("PASS", k, stats[k])


if __name__ == "__main__":
    main()
