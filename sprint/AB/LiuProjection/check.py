"""Small exact checks for the projection argument, without third-party packages."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random


def three_pass(values, M, strict, cutoff):
    # A certificate is allowed only for distinct ordered source pairs at one
    # ordinary integer target. The test provides a literal list for comparison.
    counts = Counter(values)
    result = {}
    for t in counts:
        ok = False
        for s in (0, M, 2*M):
            w = s-t
            if not 0 <= w <= 2*M-2:
                continue
            hits = [(u, w-u) for u in counts if w-u in counts]
            viable = any(not strict or Counter((t, u, v)) <= counts for u, v in hits)
            assert len(hits) - sum(Counter((t, u, v)) <= counts for u, v in hits) <= 3
            if len(hits) >= cutoff or viable:
                ok = True
        result[t] = ok
    return tuple(result[x] for x in values)


def solve_direct(values, M, strict):
    return tuple(any((x+y+z) % M == 0 and (not strict or i != j and j != k and k != i)
                     for j, y in enumerate(values) for k, z in enumerate(values))
                 for i, x in enumerate(values))


def test_all_outputs():
    total = 0
    for M in range(2, 10):
        for n in range(1, 6):
            for vals in combinations_with_replacement(range(M), n):
                for strict in (False, True):
                    assert three_pass(vals, M, strict, 4) == solve_direct(vals, M, strict)
                    total += 1
    # Four is necessary even with quartic modulus and unique symbols.
    M = 4**4
    a = (2, M-4, M//2-1, 1)
    assert three_pass(a, M, True, 3)[0]
    assert not solve_direct(a, M, True)[0]
    assert three_pass(a, M, True, 4) == solve_direct(a, M, True)
    print("PASS", total, "all-output instances and a strict three-candidate false certificate")


def test_tags():
    # P=17, base 4, D=2. No carries for either source.
    P, B, D = 17, 4, 2
    n = 7
    H = 5*B**3
    M = (3*n)**4
    def digits(u):
        return sum(x*B**i for i, x in enumerate(u))
    sources = list(product(range(D), repeat=3))
    targets = list(product(range(2*D-1), repeat=3))
    rows = [(kind, a, offset+sign*digits(a))
            for kind, domain, offset, sign in
            [(0, sources, H, 1), (1, sources, 3*H, 1), (2, targets, M-4*H, -1)]
            for a in domain]
    assert len({v for _, _, v in rows}) == len(rows)
    total = 0
    for triple in combinations_with_replacement(rows, 3):
        freq = tuple(kind for kind, _, _ in triple)
        a, b, c = [label for _, label, _ in triple]
        ok = freq == (0, 1, 2) and all(x+y == z for x, y, z in zip(a, b, c))
        assert (sum(v for _, _, v in triple) % M == 0) == ok
        total += 1
    print("PASS", total, "tag triples including repeated rows")

    projected = 0
    for row in product(range(P), repeat=3):
        if row == (0, 0, 0):
            continue
        def linear(v):
            return sum(x*y for x, y in zip(row, v)) % P
        f = Counter(linear(a) for a in sources)
        g = Counter((x+y) % P for x in f.elements() for y in f.elements())
        exact = Counter(linear(tuple(x+y for x,y in zip(a, b)))
                        for a in sources for b in sources)
        assert exact == g
        assert max(f.values())*D <= len(sources)
        assert max(g.values())*D <= len(sources)**2
        for j in (2, 3, 5, 100):
            rare = sum(k for k in g.values() if k*j*P < g.total())
            assert j*rare <= g.total()
        projected += 1
    print("PASS", projected, "surjective digit maps and convolution atom bounds")


def single_records(seq):
    counts = Counter(seq)
    return {z for z, count in counts.items() if count == 1}


def test_hits():
    # Check the singleton deletion identity for all arrays over a three-element group.
    P = 3
    total = 0
    for a, b in product(product(range(P), repeat=3), repeat=2):
        A, B = single_records(a), single_records(b)
        assert len(a)-len(A) <= 2*(len(a)-len(set(a)))
        for c in range(P):
            allowed = {(c-x) % P for x in A}
            hits = [y for y in b if y in allowed]
            valid = {(x, y) for x in A for y in B if (x+y) % P == c}
            assert len(single_records(hits)) == len(valid)
            total += 1
    print("PASS", total, "conditional singleton-hit identities")


def test_local():
    # Test the hypergraph pruning, completion and heavy-label steps. This is an
    # exact finite check of identities, not a fit of the hidden asymptotic constants.
    rng = Random(20261214)
    trials = 0
    for P in (5, 11, 17, 31):
        for _ in range(150):
            n = rng.randint(3, P)
            m = rng.randint(1, n)
            A = rng.sample(range(P), m)
            B = rng.sample(range(P), m)
            C = rng.sample(range(P), n)
            r = Counter((x+y) % P for x in A for y in B)
            top = sorted(C, key=lambda t: (-r[t], t))[:m]
            H = sum(r[z] for z in top)
            assert sum(r.values()) == m*m
            heavy = [z for z in C if r[z]*m > 2*H]
            assert len(heavy) < m
            assert sum(r[z] for z in heavy) <= H
            scaled_light = sum(min(r[z]*m, 2*H) for z in C)
            assert sum(r[z] for z in C)*m <= H*m+scaled_light
            edges = [((0,x),(1,y),(2,z)) for x in A for y in B for z in top
                     if (x+y) % P == z]
            assert len(edges) == H
            if H:
                while True:
                    deg = Counter(v for edge in edges for v in edge)
                    low = {v for v in deg if deg[v]*6*m < H}
                    if not low:
                        break
                    edges = [e for e in edges if not low.intersection(e)]
                assert edges and 2*len(edges) >= H
                for v in deg:
                    pairs = [set(edge)-{v} for edge in edges if v in edge]
                    assert len(set.union(*pairs)) == 2*len(pairs)
                    assert 6*m*len(pairs) >= H
            trials += 1
    print("PASS", trials, "local batches, disjoint completions and free target access")


def rates():
    q = Fraction("0.33985514")
    assert q > Fraction(1,3)
    assert 2-q < Fraction("1.83399743") < Fraction("1.8340")
    assert Fraction("3.4") < (1+q)*32/12 < Fraction("3.9")
    for P in [1009, 10007, 100003, (1 << 127)-1]:
        assert P > 8
        # Verify some finite parameters without floating-point power calculations.
        B = P//4
        D = B//2
        n = P**9
        r, d = 12, 32
        volume = P**r
        assert n**13 <= volume**10 <= n**14
        # At q=1/3 the fixed factor 8^32 still matters for small primes.
        assert B**(10*d) <= n**39
        if P < (1 << 120):
            assert D**(10*d) < n**34
        else:
            assert D**(10*d) >= n**34
            assert volume**20 <= D**(r*20)*n
    print("PASS exact rate arithmetic for the equal-list row and the constant-rank family")


if __name__ == "__main__":
    test_all_outputs()
    test_tags()
    test_hits()
    test_local()
    rates()
