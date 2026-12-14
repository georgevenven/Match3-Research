"""Rowwise support certificates at all binary truncations.

Full prime-field data; no Fourier rounding is simulated here. Each pair table
uses binomially weighted cyclic products at unmodified low addresses. A
deterministic finite-field decoder recovers candidate counts from those tables.
Only the independent audit path is given the true witnesses.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from random import Random
from check_moment_sums import (next_prime_gt, cyclic_conv_mod, oracle_bruteforce_n3,
                               decode_candidates_bm_rational, berlekamp_massey_mod)


def signals(x, p, cap, h):
    n, T = len(x), 2*cap
    f = [[0]*n for _ in range(T)]
    g = [[0]*n for _ in range(T)]
    for u in x:
        for t in range(T):
            f[t][u % n] += pow(u >> h, t, p)
            g[t][2*u % n] += pow((2*u) >> h, t, p)
    pairs = []
    for t in range(T):
        d = [0]*n
        for a in range(t//2+1):
            c = comb(t, a)*(1 if 2*a == t else 2)
            v = cyclic_conv_mod(f[a], f[t-a], p)
            for r in range(n):
                d[r] += c*v[r]
        pairs.append([v % p for v in d])
    return pairs, f, g


def read(table, a, p):
    return [row[-a % len(row)] % p for row in table]


def extract(moments, a, M, p):
    z = (-a) % M
    out = decode_candidates_bm_rational(moments, p, [z, z+M])
    assert out.recurrence_ok and not out.repeated_root
    return sum(out.counts.values())


def test(x, M, s, stats):
    n, cap = len(x), 6*s+1
    H = max(2, (max(n, M, cap)-1).bit_length())
    p = next_prime_gt(1 << (2*H))
    assert M % n == 0 and p > max(2*M, n*n)
    ordered, strict = oracle_bruteforce_n3(x, M)
    truth = [[(y,z) for y in x for z in x if not (v+y+z) % n] for v in x]
    accepted = [True]*n
    supports = [len({y+z for y,z in e}) for e in truth]
    last = [set() for _ in x]
    levels = [signals(x,p,cap,h) for h in range(H+1)]
    for h in range(H, -1, -1):
        pairs, f, g = levels[h]
        for j, v in enumerate(x):
            actual = Counter((y >> h)+(z >> h) for y,z in truth[j])
            assert len(actual) <= 2*supports[j]
            if h == H:
                assert set(actual).issubset({0})
            else:
                assert set(actual) <= {2*w+c for w in last[j] for c in range(3)}
            last[j] = set(actual)
            m = read(pairs, v, p)
            assert all(w == sum(c*pow(a,t,p) for a,c in actual.items()) % p for t,w in enumerate(m))
            stats['levels'] += 1
            if not accepted[j]:
                continue
            # This check uses no actual support information.
            k = berlekamp_massey_mod(m,p)[0]
            accepted[j] = k <= (s if h == 0 else 2*s)
            # The prior checks guarantee k is exact even at first overflow.
            assert len(actual) <= cap and k == len(actual)
            stats['reliable_ranks'] += 1
            if not accepted[j] and h:
                stats['early_rejections'] += 1
    n_ok = 0
    for i, v in enumerate(x):
        assert accepted[i] == (supports[i] <= s)
        if not accepted[i]:
            continue
        n_ok += 1
        a = extract(read(pairs, v, p), v, M, p)
        b = extract(read(f, 2*v, p), 2*v, M, p)
        c = extract(read(g, v, p), v, M, p)
        assert a == ordered[i]
        assert a-2*b-c+2*(3*v % M == 0) == strict[i]
        stats['strict_positive'] += int(strict[i] > 0)
    stats['cases'] += 1
    stats['certified'] += n_ok
    stats['abstained'] += n-n_ok
    stats['mixed'] += int(0 < n_ok < n)
    stats['support_exceeds_capacity'] += sum(k > cap for k in supports)
    return accepted


def main():
    rng = Random(12937)
    stats = Counter()
    for n,M in [(2,4),(3,6),(4,8)]:
        for a in combinations_with_replacement(range(M), n):
            x = list(a)
            rng.shuffle(x)
            for s in (0,1):
                test(x,M,s,stats)
    print("Exhaustive multiset grids, both policies", dict(sorted(stats.items())))
    for n in (5,9,12,21):
        for M in (n**3,n**4):
            for s in (1,2):
                for x in ([0]*n, [n*i*i+i for i in range(n)],
                          [n*rng.randrange(M//n) for _ in range(n)],
                          [rng.randrange(M) for _ in range(n)]):
                    test(x,M,s,stats)
                if n % 3 == 0:
                    t = (M-n*(n+1))//3
                    test([t+(n+1)*i for i in range(n)],M,s,stats)
    x = [0,1,2]
    m = 27
    y = test(x,m,1,stats)
    assert y == [False, True, False]
    # A one-atom explanation at z=2 with mass three agrees with the first
    # two moments of {0:1,3:2}. It does not see the actual self match.
    p = 101
    low = read(signals(x,p,1,0)[0],0,p)
    assert low == [3,6] and extract(low,0,m,p) == 0
    assert oracle_bruteforce_n3(x,m)[0][0] == 1
    assert stats['early_rejections'] > 0 and stats['support_exceeds_capacity'] > 0
    print("PASS alias without certificate, exact mixed decision with certificate", x, y)
    print("PASS", dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
