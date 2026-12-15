"""Test the two hash algorithms in upper.md on finite instances.

We use exact integer histograms as the query interface. The other scripts
separately test numerical attention and list decoding.
"""
from collections import Counter, defaultdict
from itertools import product
from math import log2
from random import Random

from check_nested import oracle, P


def draw(rng, count):
    a, b = rng.randrange(P), rng.randrange(P)

    def label(y, factor=1):
        return count*((a*y+factor*b) % P)//P

    return label


def partners(u, s, f, size):
    return {(f(s, 2)-u-carry) % size for carry in (0, 1)}


def flags(xs):
    out = []
    for i, x in enumerate(xs):
        # Four times the signed distance from the requested center.
        winner = min(xs[:i], key=lambda y: abs(4*(y-x)+1), default=None)
        out.append(x != winner)
    assert sum(out) == len(set(xs))
    return out


def fixed(xs, m, rng, stats):
    t, n = xs[-1], len(xs)
    B = max(2, int(log2(n)/log2(log2(n))))
    J, K = (n+B-1)//B, B*B
    bucket, tag = draw(rng, J), draw(rng, K)
    freq = Counter(xs)
    freq[t] -= 1
    loads = Counter()
    hist, raw = defaultdict(Counter), defaultdict(list)
    for y, keep in zip(xs, flags(xs)):
        if keep:
            i, j = bucket(y), tag(y)
            loads[i] += 1
            hist[i][j] += 1
            raw[i, j].append(y)
    heavy = {i for i in loads if loads[i] > 3*B}
    stats['heavy buckets'] += len(heavy)
    checks = []
    for i in range(J):
        if i in heavy:
            for j in hist[i]:
                checks.extend(raw[i, j])
            continue
        for s in ((-t) % m, (-t) % m + m):
            for ii in partners(i, s, bucket, J) - heavy:
                assert max(loads[i], loads[ii]) <= 3*B
                for j in hist[i]:
                    for jj in partners(j, s, tag, K):
                        if hist[ii][jj]:
                            checks.extend(raw[i, j])
    stats['candidate tests'] += len(checks)
    return any(freq[y] and freq[(-t-y) % m] > (y == (-t-y) % m) for y in checks)


def adaptive(xs, m, rng, stats):
    t = xs[-1]
    counts = Counter(xs)
    counts[t] -= 1
    sides = (Counter(), Counter())
    for y, count in counts.items():
        z = (-t-y) % m
        if y == z:
            if count >= 2:
                return True
        elif count > 0:
            sides[int(y > z)][min(y, z)] += count
    # Maintain a transcript of occupied bin intersections. Each new label
    # can be evaluated from this record without seeing the other labels.
    transcript = []
    for _ in range(20):
        kept = [Counter({y: c for y, c in table.items()
                         if all(h(y) in both for h, both in transcript)})
                for table in sides]
        u = sum(sum(table.values()) for table in kept)
        if u == 0:
            return False
        h = draw(rng, 4*u)
        hist = (Counter(), Counter())
        for side in (0, 1):
            for y, c in kept[side].items():
                hist[side][h(y)] += c
        both = hist[0].keys() & hist[1].keys()
        transcript.append((h, both))
        stats['adaptive rounds'] += 1
        assert all(h(y) in both for y in sides[0].keys() & sides[1].keys())
    # As in the proof, exhaustion of the budget returns YES.
    return True


def main():
    rng = Random(159265)
    stats = Counter()
    # Check both carries, both ordinary sums, and off-target collision counts.
    p = 97
    for R, y, z, s in product((2, 3, 7, 19), range(6), range(6), range(11)):
        hits = 0
        for a in range(p):
            b = (31*a+7) % p
            i, j = (R*((a*v+b) % p)//p for v in (y, z))
            d = R*((a*s+2*b) % p)//p
            hits += (d-i-j) % R in (0, 1)
        assert hits == p if y+z == s else R*hits <= 4*p+2*R
        stats['carry and collision sweeps'] += 1

    for n in (16, 19, 32, 71, 128):
        for m in (n*n, n**4):
            for j in range(72):
                xs = [rng.randrange(m) for _ in range(n)]
                if j % 4 == 1:
                    xs[-1] = (-xs[1]-xs[4]) % m
                if j % 4 == 2:
                    xs = [1]*(n-1) + [m-2]
                if j % 4 == 3:
                    # Only the last occurrence of t can pair with label 2.
                    xs = [2]*(n-1) + [m-1]
                truth = oracle(xs, m)
                for alg in (fixed, adaptive):
                    assert alg(xs, m, rng, stats) == truth
                    stats['decisions'] += 1
    assert stats['heavy buckets'] > 0
    for name in sorted(stats):
        print(f"{name.capitalize()} checked = {stats[name]}")
    print("Fixed-width and public-controller hash checks passed.")


if __name__ == "__main__":
    main()
