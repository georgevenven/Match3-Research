"""Exact small checks of the two protocols in buckets.md. Python stdlib only."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random


def all_sums(weights, d):
    """One sum per distinct histogram of mass d."""
    return {sum(t) for t in combinations_with_replacement(weights, d)}


def make_code(k):
    size = 3 * (k + 1)
    d = 2 * k + 1
    choices = 1 << (10 * (k + 1))
    modulus = 1 << (12 * (k + 1))
    count = comb(size + d - 1, d)
    assert count**2 < choices and d * choices < modulus
    rng = Random(17 + k)
    for _ in range(20):
        weights = [rng.randrange(choices) for _ in range(size)]
        if len(all_sums(weights, d)) == count:
            candidates = all_sums(weights, k)
            assert len(candidates) == comb(size + k - 1, k)
            return weights, modulus, candidates
    raise AssertionError("seed failed to give a separating table")


def orbit_checks():
    tested = 0
    for m in range(2, 10):
        for z in range(m):
            ids = [min(y, (z - y) % m) for y in range(m)]
            d = len(set(ids))
            assert 2 * d == m + sum(2 * y % m == z for y in range(m))
            for n in range(m + 1):
                for a in combinations(range(m), n):
                    match = any((i + j) % m == z for i, j in combinations(a, 2))
                    used = {ids[i] for i in a}
                    assert match == (len(used) < n)
                    assert d - len(used) >= d - n + int(match)
                    assert d >= n or match
                    tested += 1
    print(f"Orbit reductions, including fixed points and forced answers: {tested}")


def full_tapes():
    # Up to relabeling, the number of doubles determines the occupancy vector.
    cases = tapes = 0
    for k, top in [(0, 6), (1, 5), (2, 4)]:
        weights, modulus, candidates = make_code(k)
        size = len(weights)
        worst = [Fraction(0), Fraction(0)]
        for d in range(k, top + 1):
            n = d - k
            for doubles in range(n // 2 + 1):
                ids = list(range(n - doubles)) + list(range(doubles))
                empty = range(n - doubles, n - doubles + k + 1)
                witnesses = {}
                bad = [0, 0]
                for g in product(range(size), repeat=d):
                    cap = [0] * size
                    used = [0] * size
                    for b in g:
                        cap[b] += 1
                    # Split eligible positions into alternating Alice and Bob slots.
                    alice = [0] * size
                    for i in ids[::2]:
                        alice[g[i]] += 1
                    bob = [0] * size
                    for i in ids[1::2]:
                        bob[g[i]] += 1
                    for i in ids:
                        used[g[i]] += 1
                    fits = all(alice[b] <= cap[b] - bob[b] for b in range(size))
                    assert all(used[b] == alice[b] + bob[b] for b in range(size))
                    sent = sum(weights[g[i]] for i in ids[::2]) % modulus
                    gap = (sum(weights[b] for b in g) - sent
                           - sum(weights[g[i]] for i in ids[1::2])) % modulus
                    passes = gap in candidates
                    if doubles:
                        bad[0] += fits
                        bad[1] += passes
                        if passes:
                            # Every completion returning "no" must hit a common
                            # bucket among the first k+1 empty orbits.
                            out = tuple(g[i] for i in range(d) if i not in empty)
                            touched = {g[i] for i in empty}
                            witnesses.setdefault(out, touched.copy()).intersection_update(touched)
                            assert witnesses[out]
                    else:
                        assert fits and passes
                    if fits:
                        assert passes
                    tapes += 1
                total = size**d
                for i in range(2):
                    assert 3 * bad[i] <= total
                    worst[i] = max(worst[i], Fraction(bad[i], total))
                cases += 1
        # One doubled orbit and k+1 missing ones achieve the conditional bound.
        assert worst == [1 - Fraction(size - 1, size)**(k + 1)] * 2
        print(f"k={k}, worst false-negative rates, comparisons and bits: {worst[0]}, {worst[1]}")
    print(f"Exhaustive occupancy profiles: {cases}, public assignments: {tapes}")


def threshold_checks():
    tests = 0
    for n in range(1, 25):
        for c in (1, 2, 13):
            for load in range(n + 1):
                for capacity in range(2 * n + 2):
                    mean = Fraction(1, n + c + load)
                    threshold = Fraction(2, 2 * (n + c + capacity) + 1)
                    assert mean != threshold
                    assert (mean < threshold) == (load > capacity)
                    tests += 1
    print(f"Exact reciprocal thresholds, including empty buckets and ties in counts: {tests}")


def raw_reduction():
    # For each bit the two one-symbols share an orbit. Each zero has its own.
    tested = 0
    for r in range(1, 5):
        n = 3 * r
        m = 2 * (n + r + 1)
        for z in (0, 1, m - 1):
            orbits = sorted({tuple(sorted({y, (z - y) % m})) for y in range(m)})
            free = [o for o in orbits if -z % m not in o]
            both = [o for o in free if len(o) == 2][:r]
            single = [o[0] for o in free if o not in both]
            assert len(both) == r and len(single) >= n
            for u in product(range(2), repeat=2 * r):
                a, b = u[:r], u[r:]
                left = [both[j][0] if a[j] else single[j] for j in range(r)]
                right = [both[j][1] if b[j] else single[r+j] for j in range(r)]
                data = left + single[2*r:n] + right
                assert len(set(data + [-z % m])) == n + 1
                hits = sum((x + y) % m == z for x, y in combinations(data, 2))
                assert hits == sum(x * y for x, y in zip(a, b))
                tested += 1
    print(f"All-distinct disjointness reductions with a reserved target: {tested}")


if __name__ == "__main__":
    orbit_checks()
    full_tapes()
    threshold_checks()
    raw_reduction()
    print("PASS")
