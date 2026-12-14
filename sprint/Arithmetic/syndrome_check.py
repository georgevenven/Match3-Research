"""Finite checks of the collision, determinant and block arguments."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import log2, log, prod


def det(H, rows, cols):
    out = 0
    for p in permutations(cols):
        inv = sum(v > w for j, v in enumerate(p) for w in p[j+1:])
        out += (-1)**inv * prod(H[i][j] for i, j in zip(rows, p))
    return out


def witness(H):
    for s in range(len(H), 0, -1):
        for I in combinations(range(len(H)), s):
            for J in combinations(range(len(H)), s):
                val = det(H, I, J)
                if val:
                    return s, val
    return 0, 1


def collision(y, q, u, j):
    # One slice on the first leg with exponents 0, +/- q
    # and a second on the middle leg with singleton u.
    P = 1 << (2*q)
    v = sum(a*z for a, z in zip(u, y))
    assert v % P == 0 and u[2] == 1
    y0 = y[:2] + (y[2]-v,)
    assert sum(a*z for a, z in zip(u, y0)) == 0
    assert max(map(abs, y)) <= (1 << (j+1))-1
    z = 1 << q
    X = [[y0[0], F(y0[1], z), 0],
         [z*y0[0], y0[1], 0],
         [0, 0, 0]]
    s0, _ = witness(X)
    assert s0 <= 1
    H = [[y[0], F(y[1], z), 0], [0, y[1], 0], [0, 0, y[2]]]
    for a, b in product(range(3), repeat=2):
        assert (H[a][b]-X[a][b]) % z == 0
    s, minor = witness(H)
    if s == 0:
        return False
    assert (minor / F(2)**(q*s-2*q)).denominator == 1
    norm = sum(x*x for row in H for x in row)
    assert minor**2 <= F(norm, s)**s
    gain = sum(x*x for x in y) - F(y[1], z)**2
    assert gain <= 8*((1 << (j+1))-1)**2
    return gain > 0 and s > 1


def run_planes(q):
    k = max(1, q//2)
    d, b = 3, q
    z = 1 << q
    u = (z, -2*z, 1)
    vectors = list(product(range(1 << k), repeat=d))
    n = len(vectors)
    P = 1 << (b+q)
    gain_cuts = 0
    leakage = total_bias = 0
    bits = 0.0
    for j in range(k):
        bins = defaultdict(list)
        scale = (1 << (j+1))-1
        for v in vectors:
            syndrome = sum(a*x for a, x in zip(u, v)) % P
            bins[syndrome, tuple(x >> (j+1) for x in v)].append(v)
        var = F((scale+1)**2-1, 12)
        mean_energy = [0]*d
        second = [0]*d
        for group in bins.values():
            size = len(group)
            parts = defaultdict(int)
            for vec in group:
                parts[tuple((x >> j) & 1 for x in vec)] += 1
            bits += size * d/n - sum(h*log2(size/h)/n for h in parts.values())
            for i in range(d):
                ones = sum((v[i] >> j) & 1 for v in group)
                leakage += F((2*ones-size)**2, 4*n*size)
                s = sum(2*(v[i] & scale)-scale for v in group)
                mean_energy[i] += F(s*s, 4*n*size)
                sm = sum(v[i] for v in group)
                sq = sum(v[i]**2 for v in group)
                # Conditional mean of (V_i - V'_i)^2, from independent draws.
                second[i] += F(2*(sq*size-sm*sm), size*n)
            if size >= 2:
                y = tuple(x-xp for x, xp in zip(group[-1], group[0]))
                gain_cuts += collision(y, q, u, j)
        assert all(second[i] == 2*(var-mean_energy[i]) for i in range(d))
        total_bias += sum(mean_energy)/scale**2
        gain = sum(second)-second[1]/z**2
        assert gain/scale**2 >= (d-F(1, z**2))/6 - 2*sum(mean_energy)/scale**2
    assert 2*float(leakage)/log(2) <= bits + 1e-9 <= b+q+1e-8
    assert total_bias <= F(5, 3)*leakage
    return n, gain_cuts


def block_check(d, b, q, rho, rho_min):
    t = q
    while (1 << t)*rho_min < 2:
        t += 1
    m = 1+b//t
    n0 = (1-rho**2)*d/(1-rho_min**2/2)
    keep = -(-n0.numerator//n0.denominator)
    assert 1 <= keep <= d
    err = F(d-keep)
    count = 0
    for start in range(0, keep, m):
        count += 1
        n = min(m, keep-start)
        for i, j in product(range(n), repeat=2):
            z = F(2)**(t*(i-j))
            assert (z*(1 << b)).denominator == 1
            if z > 1:
                assert z % (1 << q) == 0
            if z < 1:
                err += z*z
    assert err <= d*rho**2
    assert 24*count*(b+q) >= q*d*(1-rho**2)


def main():
    n, hits = map(sum, zip(*(run_planes(q) for q in (1, 2, 3, 4, 6, 8, 10))))
    assert hits > 0
    print("PASS bit planes, conditional variances, entropy and determinant bounds", n, "vectors")
    print("PASS positive-gain collisions with matrix rank above residual slice count", hits)
    samples = 0
    for d, b, q, rho in product((1, 3, 6, 15, 32), (0, 1, 5, 11, 60, 100),
                               (1, 2, 3, 7), (F(1, 8), F(2, 3), F(99, 100))):
        block_check(d, b, q, rho, F(1, 8))
        samples += 1
    print("PASS matching slice blocks at fixed minimum tolerance", samples)


if __name__ == "__main__":
    main()
