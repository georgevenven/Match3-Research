"""Finite checks of normalization.md. Only the Python standard library.
Use exact arithmetic for the cutoff, gates, conditioning and signed-polynomial
tests, and high precision for full amplified examples with large multiplicities.
"""
from itertools import product, permutations
from collections import Counter
from math import comb, ceil, isqrt, log, prod
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from random import Random

getcontext().prec = 100
getcontext().Emin = -10**8
getcontext().Emax = 10**8
rng = Random(386519534)
counts = Counter()


def poly(h, x):
    if x == 0:
        return 1
    a, b = 1, 1 - 2*x
    for _ in range(h-1):
        a, b = b, 2*(1 - 2*x)*b - a
    return (1-b)/(2*h*h*x)


def majority(v, f):
    """Binomial upper tail with a relative stopping rule only in Decimal."""
    if f == 0 or f == 1:
        return f
    if f*2 > 1:
        return 1 - majority(v, 1-f)
    k = (v+1)//2
    term = comb(v, k)*f**k*(1-f)**(v-k)
    total = term
    while k < v:
        term *= (v-k)*f
        term /= (k+1)*(1-f)
        k += 1
        total += term
        if isinstance(f, D) and term*v < total*D('1e-92'):
            break
    return total


def gate(a, n):
    return prod(F(j-n, j) for j in range(1, a+1))


def exact():
    for h in (8, 9, 12, 16, 32, 61):
        for x in [F(i, 128) for i in range(129)] + [F(1, 128*h*h), F(16, h*h)]:
            f = poly(h, x)
            assert 0 <= f <= 1
            if x <= F(1, 128*h*h):
                assert 16*f >= 15
            if x >= F(16, h*h):
                assert 16*f <= 1
            counts['exact cutoff evaluations'] += 1
    for v in (1, 3, 9, 27):
        for i in range(65):
            f = F(i, 64)
            p = majority(v, f)
            assert p == sum(comb(v, j)*f**j*(1-f)**(v-j) for j in range(1+v//2, v+1))
            if f*16 <= 1:
                assert 2**v*p <= 1
            if f*16 >= 15:
                assert 2**v*(1-p) <= 1
            counts['exact cutoff amplification'] += 1
    for a in range(1, 5):
        for cs in product(range(7), repeat=4):
            k = next((i for i, n in enumerate(cs) if n), None)
            if k is None or cs[k] > a:
                continue
            gates = [gate(a, n) for n in cs]
            inds = [prod(gates[:l])*(1-gates[l]) for l in range(len(cs))]
            assert inds == [int(i == k) for i in range(len(cs))]
            for c, val in zip(cs, gates):
                assert val == sum((-1)**j*comb(c, j) for j in range(a+1))
            counts['exact tier gates with unchecked lower occupancies'] += 1
    # Polynomial identity for signed draws, including the empty source list.
    for v in product(range(5), repeat=3):
        N = len(v)
        x = [F(min(4, w), 4) for w in v]
        for scale in (1, 2, 3):
            for r in range(1, 7):
                z = sum(x)
                for j in range(N):
                    direct = x[j]*sum((1-z/scale)**k for k in range(r))/scale
                    assert (z == 0 and direct == 0) or direct == x[j]*(1-(1-z/scale)**r)/z
                    counts['geometric polynomial coordinates'] += 1
    # A zero, or a tie with the anchor, cannot be tested by a strict boundary.
    assert gate(2, 8) == 21
    assert gate(2, 1)*gate(2, 8) == 0


def tiers(weighted, s, b, eps=D('1e-5')):
    """Each pair is the number of rows and their weight. Report total mass per run."""
    weighted = [(n, w) for n, w in weighted if n]
    N = sum(n for n, w in weighted)
    Z = sum(n*w for n, w in weighted)
    W = max(w for n, w in weighted)
    assert (Z <= s*W or Z >= b*W) and b >= 8192*s and b <= N
    # Public cover can and does have initial empty levels.
    L = (W-1).bit_length()+1+rng.randrange(3)
    us = [1 << j for j in reversed(range(L))]
    assert us[0] >= W
    a = 2*s
    r = ceil(2*s*log(4/float(eps)))
    den = 16*(L+1)**2*(2*N)**(a*L+r)*int(1/eps)
    v = den.bit_length() | 1
    h = isqrt((64*N-1)//b)+1
    assert (h-1)**2*b < 64*N <= h*h*b

    def cut(t):
        f = poly(h, t/N)
        if f < 0 and abs(f) < D('1e-86'):
            f = D(0)
        assert 0 <= f <= 1
        p = majority(v, f)
        if t <= s:
            assert 1-p <= 1/D(den)
        if 4*t >= b:
            assert p <= 1/D(den)
        return p

    A = []
    Dens = [D(0)]*len(weighted)
    prefix = 1
    for u in us:
        n_l = sum(n for n, w in weighted if u < 2*w <= 2*u)
        g = int(gate(a, n_l))
        ind = (1-g)*prefix
        prefix *= g
        c = [D(n*min(u, w))/u for n, w in weighted]
        t = sum(c)
        p = cut(t)
        top = cut(t/2) if A else D(1)
        Dens = [d+(top-p)*x/t for d, x in zip(Dens, c)]
        A.append((ind, p, t, c))
    truth = [D(n*w)/Z for n, w in weighted]
    old = Dens.copy()
    unsafe = Dens.copy()
    for ind, p, t, c in A:
        S = [(1-(1-t/s)**r)*x/t for x in c]
        for i in range(len(Dens)):
            Dens[i] += ind*p*(S[i]-old[i])
            unsafe[i] += ind*(S[i]-old[i])
    assert sum(abs(x) for x in old) <= L + D('1e-75')
    residual = sum(abs(x-y) for x, y in zip(truth, Dens))
    assert residual < eps
    if Z <= s*W:
        counts['concentrated cases'] += 1
    else:
        counts['broad cases'] += 1
        assert sum(abs(x-y) for x, y in zip(truth, old)) <= D('1e-60')
        if sum(abs(x-y) for x, y in zip(truth, unsafe)) > 1:
            counts['wrong without suppression'] += 1
    return residual


def full():
    errors = []
    for s in (1, 2, 3):
        b = 8192*s
        for n in (b, b+1, b*3, b*7+5):
            for w in (1, 2, 3, 5, 8, 19):
                for m in (1, s, b, n):
                    errors.append(tiers([(m, w), (n-m, 0)], s, b))
            if n >= 3*b:
                errors.append(tiers([(n//4, 4), (n//2, 2), (n-n//4-n//2, 1)], s, b))
                errors.append(tiers([(1, 3), (n-1, 1)], s, b))
            if s > 1:
                # Many tiny nonzero weights below an isolated leading tier.
                errors.append(tiers([(1, 2**(n.bit_length()+1)), (n-1, 2)], s, b))
    assert counts['wrong without suppression'] > 100
    print('maximum L1 residual in amplified examples', format(max(errors), '.5E'), 'limit 1e-5')


def tagged():
    for N in range(6, 26):
        M = N**4
        R = M//100
        n = (N-1)//2
        # Boundary symbols, one public pad on even N, multiple planted pairs.
        for j in range(n+1):
            xs = [0, R-1]+rng.sample(range(1, R-1), n-2)
            ys = xs[:j] + rng.sample([u for u in range(R) if u not in xs], n-j)
            rows = [(-16*R) % M]+[4*R+x for x in xs]+[12*R-y for y in ys]+[25*R]*(N-1-2*n)
            assert len(set(rows)) == N and 0 <= min(rows) <= max(rows) < M
            triples = [(a, c) for a in range(N) for c in range(a, N) if (rows[0]+rows[a]+rows[c]) % M == 0]
            assert len(triples) == j and all(1 <= a <= n < c for a, c in triples)
            counts['distinct tagged inputs'] += 1
    # Verification flags commute with taking signed differences of the laws.
    for n, m in ((2, 3), (3, 4)):
        choices = list(product(range(m), repeat=n))
        for l in range(n+1):
            pos = list(permutations(range(n), l))
            for x in choices:
                for y in choices:
                    flag = len(set(x)) == n and len(set(y)) == n
                    f = sum((i+1)*u for i, u in enumerate(x+y)) - m
                    ps = []
                    for i in range(l+1):
                        P = list(permutations(range(n), i))
                        count = sum(all(x[u] == y[vv] for u, vv in zip(a, c)) for a in P for c in P)
                        ps.append(F(count*m**i, len(P)**2))
                    coeffs = [(-1)**(l-i)*comb(l, i) for i in range(l+1)]
                    lhs = sum(c*p for c, p in zip(coeffs, ps))*f*flag
                    rhs = 0
                    if flag:
                        for a in pos:
                            for Y in pos:
                                rhs += f*prod(m*(x[i] == y[j])-1 for i, j in zip(a, Y))
                    assert lhs == F(rhs, len(pos)**2)
                    counts['injectivity flags in signed differences'] += 1


def composition():
    # Three possible labels. State zero also receives any strict-majority tie.
    def amplify(mu, r):
        v = 2*r - 1
        out = [sum(comb(v, k)*x**k*(sum(mu)-x)**(v-k) for k in range(r, v+1))
               for x in mu]
        out[0] += sum(mu)**v - sum(out)
        return out

    def norm(v):
        return sum(map(abs, v))

    def sub(x, y):
        return [a-b for a, b in zip(x, y)]

    def direct(mu, r):
        out = [F(0)]*len(mu)
        for t in product(range(len(mu)), repeat=2*r-1):
            z = next((i for i in range(len(mu)) if t.count(i) >= r), 0)
            out[z] += prod(mu[i] for i in t)
        return out

    rows = []
    for y in range(3):
        unit = [F(int(i == y)) for i in range(3)]
        for perturb in product((-1, 0, 1), repeat=3):
            mu = [x+F(d, 4*10**6) for x, d in zip(unit, perturb)]
            mu[0] += 1-sum(mu)
            assert sum(mu) == 1 and norm(sub(mu, unit)) <= F(2, 10**6)
            diffs = []
            old = [F(0)]*3
            for r in range(1, 7):
                cur = amplify(mu, r)
                if r <= 3:
                    assert cur == direct(mu, r)
                assert sum(cur) == 1
                assert norm(sub(cur, unit)) <= F(1, 1000**r)
                diffs.append(sub(cur, old))
                old = cur
                counts['signed majority checks'] += 1
            assert sum(4**j*norm(x) for j, x in enumerate(diffs)) <= 2
            rows.append((y, diffs))

    # Compare a single joint accuracy budget with explicit truncation of
    # products of the one-row series. Include repeated arguments and arbitrary
    # bounded decoders, including nonsymmetric ones.
    for v in range(1, 5):
        for trial in range(6):
            selected = [rng.choice(rows) for _ in range(v)]
            if v > 1 and trial % 2:
                selected[-1] = selected[0]
            answer = tuple(x[0] for x in selected)
            labels = {z: rng.choice([-1, 1]) for z in product(range(3), repeat=v)}
            partial = [F(0)]*6
            for z, label in labels.items():
                coeff = [F(1)]+[F(0)]*5
                for (_, series), val in zip(selected, z):
                    coeff = [sum(coeff[d-k]*series[k][val] for k in range(d+1))
                             for d in range(6)]
                for d in range(6):
                    partial[d] += label*coeff[d]
            for T in range(6):
                err = abs(sum(partial[:T+1])-labels[answer])
                assert err <= F(2**v, 4**T)
                if T < 3:
                    enumerated = F(0)
                    for js in product(range(T+1), repeat=v):
                        if sum(js) <= T:
                            enumerated += sum(lab*prod(row[1][j][u] for row, j, u in
                                                       zip(selected, js, z))
                                              for z, lab in labels.items())
                    assert enumerated == sum(partial[:T+1])
                counts['joint-budget decoders'] += 1
    # New weighted estimate. Truncate once the sum of the difference
    # orders exceeds the number of arguments, and pay for an exterior
    # expansion as large as (2*N)**(10*v).
    for n in (2, 7, 32, 1009):
        wt = (2*n)**32
        e = F(1, (2*n)**40)
        for v in range(1, 6):
            def test_sign(t):
                return -1 if (t*t+3*t+5) % 7 < 3 else 1
            terms = {(0, 0): F(1)}
            answer = 0
            for i in range(v):
                y = (n+i*i+v) % 3
                unit = [F(int(j == y)) for j in range(3)]
                mu = [unit[0]+e/8, unit[1]-e/2, unit[2]+3*e/8]
                series = [amplify(mu, r) for r in range(1, v+2)]
                for r, f in enumerate(series, 1):
                    assert norm(sub(f, unit)) <= F(1, (2*n)**(36*r))
                ds = [sub(x, old) for x, old in zip(series, [[0]*3]+series)]
                assert sum(wt**j*norm(x) for j, x in enumerate(ds)) <= 2
                new = Counter()
                for (order, arg), coeff in terms.items():
                    for j in range(v-order+1):
                        for label in range(3):
                            key = (order+j, (arg+(i+1)*label) % 7)
                            new[key] += coeff*ds[j][label]
                terms = new
                answer += (i+1)*y
            score = sum(c*test_sign(x) for (_, x), c in terms.items())
            err = abs(score-test_sign(answer))
            assert err <= F(2**v, wt**v)
            assert err*(2*n)**(10*v) <= F(1, (2*n)**(20*v))
            assert 10*v+2*v+8*v <= 10*3*v
            counts['strengthened truncation at v'] += 1

    # Exponentially many simultaneous features can defeat small samples:
    # a feature indexed by a superset of the draws has empirical mean +1.
    for n in (4, 8, 16, 32):
        s = n // 4
        for seed in range(12):
            sample = [(i*i+seed*17*i+seed) % n for i in range(s)]
            witness = set(sample)
            witness.update(sorted(set(range(n))-witness)[:s-len(witness)])
            assert len(witness) == s and set(sample) <= witness
            assert 1 - F(2*s-n, n) == F(3, 2)
            counts['wide-value sample failures'] += 1
    # Omitting the mass repair makes r-fold amplification inconsistent.
    for r in (2, 3, 6, 9):
        mu = [F(0), 1+F(1, 10**6), F(0)]
        assert norm(sub(amplify(mu, r), (0, 1, 0))) > F(1, 1000**r)
        counts['missing-mass controls'] += 1
    # No valid score needs to be near the lower end of the cover. Only the
    # maximum does. Exercise zero-weight/default heads and tier boundaries.
    for ws in product((0, 1, 2, 3, 4, 7, 8), repeat=4):
        if 0 < max(ws) <= 2:
            continue
        ns = [sum(u < 2*w <= 2*u for w in ws) for u in (8, 4)]
        a = 8
        flags = (1-gate(a, ns[0]), gate(a, ns[0])*(1-gate(a, ns[1])),
                 prod(gate(a, count) for count in ns))
        assert flags == (int(max(ws) > 4), int(2 < max(ws) <= 4), int(max(ws) == 0))
        if max(ws):
            u = 8 if flags[0] else 4
            clipped = [F(min(w, u), u) for w in ws]
            assert [x/sum(clipped) for x in clipped] == [F(w, sum(ws)) for w in ws]
        counts['partial-range and default heads'] += 1


if __name__ == '__main__':
    exact()
    tagged()
    full()
    composition()
    for key in sorted(counts):
        print(key, counts[key])
    print('PASS')
