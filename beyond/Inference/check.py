"""Finite checks of the arithmetic in the one-pass communication proof.

Only standard Python is needed. The proof of the comparison lower bound and
the large-alphabet selection argument are independent of these tests.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, log2
from random import Random


def test_prompts():
    rng = Random(814)
    checks = 0
    for N, power in ((2400, 1), (50, 2), (9, 4), (40, 4)):
        M = N**power
        L = M // 100
        n = min(5, (N-2)//3, (L-4)//3)
        # Use a diagonal of the offset-sum table, withholding references.
        assert n > 0
        t = L-1
        refs = [4*L + r for r in (0, 1, 0)]
        match = [(4*L+i, 12*L+t-i) for i in range(2, 3*n+3)]
        target = (-16*L-t) % M
        for a, b in product(range(2**n), repeat=2):
            initial = [z for z in refs for _ in range(rng.randint(1, max(1, N//12)))]
            x = [match[i if a >> i & 1 else i+n][0] for i in range(n)]
            y = [match[i if b >> i & 1 else i+2*n][1] for i in range(n)]
            prefix = initial+x+y
            padding = N-1-len(prefix)
            assert padding >= 0
            prefix += [match[-1][1]]*padding
            for use_last in (False, True):
                freq = Counter(prefix+([target] if use_last else []))
                total = sum(c*freq[(-target-v) % M] for v, c in freq.items())
                assert total == 2*(a & b).bit_count() < N
                assert all((2*v+target) % M for v in freq)
                checks += 1
    print("Tag reductions with ordered counts, including and excluding the target", checks)


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([row[:j]+row[j+1:] for row in a[1:]])
               for j, x in enumerate(a[0]))


def geometry(hits):
    if len(hits) < 3:
        return
    rows = [(1, k, j, k*j) for k, j in hits]
    assert len({r[1] for r in rows}) == len({r[2] for r in rows}) == len(hits)
    for t in combinations(rows, 3):
        assert det([r[:3] for r in t]) != 0
    # Row relation (-f,-e,d,c) dotted with (1,k,j,kj).
    nf, ne, d, c = [(-1)**i*det([r[:i]+r[i+1:] for r in rows[:3]])
                    for i in range(4)]
    disc = -c*nf+d*ne
    assert c and disc
    for r in rows:
        _, k, j, _ = r
        assert det(rows[:3]+[r]) == 0
        assert (c*k+d)*(c*j+ne) == disc
        assert disc % (c*k+d) == 0
    assert len({c*k+d for k, j in hits}) == len(hits)


def test_inverse():
    # Test both exact and tiny inexact perturbations of k(j+1) = 720.
    for noise in (0, Q(1, 10**25), -Q(1, 10**25)):
        hits = [(k, j) for k, j in product(range(1, 101), range(101))
                if abs(720+noise-k*(j+1)) <= Q(k, 10**20)]
        geometry(hits)
        assert len(hits) == 18
    print("Three inverse curves with 18 hits each, all collinearity and divisor checks passed")


def test_ties():
    # All cuts and both reference counts, grouped by the chosen direction.
    # The unobserved prefix contributes a fixed signed numerator A-Z*k.
    B, U, eps = 19, 24, Q(1, 10**30)
    cases = [(0, 20, 1, 120, 6), (3, 3, 1, 3, 1), (1, 9, 1, 215, 23),
             (4, 15, Q(1, 10**50), 4, 1),
             (2, 10, 1, 7*10**50, 10**50),
             (15, 1, Q(1, 2), 5+eps, 3)]
    tests = zeros = repairs = 0
    for v0, v1, w, A, Z in cases:
        lines = {}
        for c0, c1 in product(range(1, B+1), repeat=2):
            D = Z+c0+w*c1
            S = A+c0*v0+w*c1*v1
            accepted = 0
            for k in range(U+1):
                u, v = v0-k, w*(v1-k)
                scale = max(abs(u), abs(v))
                num = S-k*D
                # A certified approximation at a worst-case interval endpoint.
                radius = eps*scale
                approx = num-radius
                if approx-radius >= 0:
                    ok = True
                elif approx+radius < 0:
                    ok = False
                else:
                    assert abs(num) <= 2*radius and scale
                    inc = int(abs(u+v) > abs(u))
                    slope = u+inc*v
                    assert 2*abs(slope) >= scale
                    j = c0
                    intercept = A-Z*k+(c1-inc*c0)*v
                    assert abs(j+Q(intercept, slope)) <= 4*eps
                    lines.setdefault((inc, c1-inc*c0), []).append((k, j))
                    # One exact comparison including equality. Public
                    # contributions are charged only once.
                    ok = c0*u+c1*v >= -(A-Z*k)
                    repairs += 1
                zeros += int(not scale and not num)
                assert ok == (num >= 0)
                if ok:
                    accepted = k
                tests += 1
            assert accepted == S//D
        for h in lines.values():
            geometry(h)
    assert zeros and repairs
    print("Grid tests", tests, "including zero-radius ties", zeros, "and repairs", repairs)


def test_geometric_bounds():
    # Bounds are uniform over the permitted head allocations.
    for a, logn in product((1, 2, 5, 10, 50), (64, 128, 512, 2048)):
        g = log2(256*(a+4))
        m = int(logn/(2*g))
        degree_bound = 32*(a+4)*logn
        assert 10*m < 0.5*logn
        assert comb(degree_bound+m, m)**3 < 2**(2*logn)
    print("Binomial and matching-size comparisons passed")


if __name__ == "__main__":
    test_prompts()
    test_inverse()
    test_ties()
    test_geometric_bounds()
