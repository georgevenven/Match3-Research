"""Exact tests for projected counts, codes, grouped DFTs and integer recovery."""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, isqrt
from random import Random

P = (1 << 61) - 1
stats = Counter()


def ceil_log(n):
    return (n-1).bit_length()


@lru_cache(None)
def primes(n):
    result = []
    p = 2
    while len(result) < n:
        if all(p % q for q in result if q <= isqrt(p)):
            result.append(p)
        p += 1
    return result


def rnd(z, d):
    return (z + d//2)//d


def multiply(x, y, scale):
    a, b = x
    c, d = y
    return rnd(a*c - b*d, scale), rnd(a*d + b*c, scale)


@lru_cache(None)
def roots(J, scale, inv):
    # Round the roots once. All subsequent operations use integers.
    if J == 1:
        return [(scale, 0)]
    with localcontext() as ctx:
        ctx.prec = 3 * len(str(scale)) + 40
        x, y = Decimal(-1), Decimal(0)
        n = 2
        while n < J:
            x, y = ((1+x)/2).sqrt(), ((1-x)/2).sqrt()
            n *= 2
        if not inv:
            y = -y
        r, s = Decimal(1), Decimal(0)
        table = []
        for _ in range(J):
            table.append((int((r*scale).to_integral_value()), int((s*scale).to_integral_value())))
            r, s = r*x-s*y, r*y+s*x
        return table


def reverse(i, size):
    return int(format(i, "0%db" % (size.bit_length()-1))[::-1], 2)


def grouped(rows, scale, u, inv=False):
    D = len(rows)
    S = D.bit_length()-1
    assert 1 << S == D
    rows = [rows[reverse(i, D)] for i in range(D)]
    for begin in range(0, S, u):
        end = min(S, begin+u)
        mask = (1 << end) - (1 << begin)
        buckets = defaultdict(dict)
        for v, row in enumerate(rows):
            key = v & ~mask
            slot = (v & mask) >> begin
            buckets[key][slot] = row
        for key, data in buckets.items():
            assert len(data) == 1 << (end-begin) <= 1 << u
            local = {key + (j << begin): x for j, x in data.items()}
            for bit in range(begin, end):
                gap = 1 << bit
                root = roots(2*gap, scale, inv)
                for j in list(local):
                    if j & gap:
                        continue
                    w = root[j % gap]
                    left, right = [], []
                    for x, y in zip(local[j], local[j+gap]):
                        z = multiply(y, w, scale)
                        left.append((x[0]+z[0], x[1]+z[1]))
                        right.append((x[0]-z[0], x[1]-z[1]))
                    local[j], local[j+gap] = left, right
            for j, val in local.items():
                rows[j] = val
            stats["butterfly groups"] += 1
    return rows


def transform(rows, scale, u, inv=False):
    D, B = len(rows), len(rows[0])
    root = roots(D*B, scale, inv)
    if not inv:
        rows = grouped(rows, scale, u)
    out = []
    for ell, row in enumerate(rows):
        if inv:
            row = [z[0] for z in grouped([[x] for x in row], scale, u, inv=True)]
        tw = [multiply(x, root[ell*b], scale) for b, x in enumerate(row)]
        if not inv:
            tw = [z[0] for z in grouped([[x] for x in tw], scale, u)]
        out.append(tw)
    return grouped(out, scale, u, inv=True) if inv else out


def cyclic(x, y, d, u):
    Q = len(x)
    D = 1 << ceil_log(d)
    B = 1
    while D*B < 2*Q:
        B *= 2
    J = D*B
    H = max(1, max(map(abs, x)), max(map(abs, y)))
    scale = 1 << ceil_log((1 << 14)*J**5*H**2)
    assert all((v % d, v // d) == ((v-d, 1) if v >= d else (v, 0)) for v in range(D))

    def split(t):
        vec = [(z*scale, 0) for z in t] + [(0, 0)]*(J-len(t))
        return [vec[v:v+B] for v in range(0, J, B)]

    X, Y = (transform(split(t), scale, u) for t in (x, y))
    Z = [[multiply(a, b, scale) for a, b in zip(s, t)] for s, t in zip(X, Y)]
    z = sum(transform(Z, scale, u, True), [])
    fast = [rnd(v, scale*J) for v, w in z]
    direct = [0]*J
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            direct[i+j] += a*b
    assert fast == direct
    assert all(4*(abs(v-t*scale*J)+abs(w)) < scale for (v, w), t in zip(z, direct))
    stats["exact FFTs"] += 1
    return [fast[i]+fast[i+Q] for i in range(Q)]


def convolution(x, y):
    z = [0]*len(x)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[(i+j) % len(x)] += a*b
    return z


def polynomial(power):
    coeff = [1]
    for k in range(1, len(power)+1):
        term = sum(power[i-1]*coeff[k-i] for i in range(1, k+1))
        coeff.append((-term * pow(k, -1, P)) % P)
    return coeff


def roots_on_support(cf, choices):
    out = set()
    for z in choices:
        h = 0
        for v in cf:
            h = (h*z+v) % P
        if h == 0:
            out.add(z)
    return out


def moments(C, M, Q, bound, exercise_fft=False):
    N = sum(C.values())
    B = (N+1)*M
    assert B**2 < P
    ids = {x: (N+1)*x + m for x, m in C.items()}
    codes = {B*a+b: (x, y) for x, a in ids.items() for y, b in ids.items()}
    assert len(codes) == len(C)**2
    arrays = []
    for j in range(bound+1):
        bins = [0]*Q
        for x, a in ids.items():
            bins[x % Q] = (bins[x % Q]+pow(a, j, P)) % P
        arrays.append(bins)
    power = []
    for k in range(bound+1):
        result = [0]*Q
        for j in range(k+1):
            x, y = arrays[j], arrays[k-j]
            conv = convolution(x, y)
            if exercise_fft:
                assert cyclic(x, y, len(C), 2) == conv
            coeff = comb(k, j)*pow(B, j, P) % P
            result = [(v+coeff*a) % P for v, a in zip(result, conv)]
        power.append(result)
    for a in range(Q):
        gold = {z for z, pair in codes.items() if sum(pair) % Q == a}
        g = power[0][a]
        assert g == len(gold)
        if g > bound:
            stats["intentional skips"] += 1
            continue
        cf = polynomial([power[k][a] for k in range(1, g+1)])
        found = roots_on_support(cf, codes)
        assert found == gold and len(found) == len(cf)-1
        for z in found:
            x, y = codes[z]
            assert tuple(divmod(v, N+1) for v in divmod(z, B)) == ((x, C[x]), (y, C[y]))
        stats["exact root sets"] += 1
        if len({x % Q for x in ids}) < len(ids) and g:
            stats["recovered nonempty sets with collisions"] += 1


def correction(C, t, w):
    candidates = {(t, w-t), (w-t, t)}
    if w % 2 == 0:
        candidates.add((w//2, w//2))
    return sum(1 for a, b in candidates if a in C and b in C and
               any(C[x] < n for x, n in Counter((t, a, b)).items()))


@lru_cache(None)
def check_primes(A, c, menu):
    r = 4*c*A
    start = max(A*A, max(menu))
    chosen = [p for p in primes(start+r) if p > start][:r]
    assert len(chosen) == r and set(chosen).isdisjoint(menu)
    return tuple(chosen)


def instance(rows):
    C = Counter(rows)
    N = len(rows)
    M = N**4
    u = 1
    while u**3 < ceil_log(2*N)**2:
        u += 1
    A = 1 << u
    c = (ceil_log(2*M)+u-1)//u
    menu = [p for p in primes(A+2*c*A) if p > A][:2*c*A]
    assert len(menu) == 2*c*A
    r = 4*c*A
    # A check prime is only tested for divisibility of a nonzero
    # quotient. On small instances most checks are identical by size.
    check = check_primes(A, c, tuple(menu))
    sums = Counter(a+b for a, b in product(C, repeat=2))
    requests = [(t, h*M-t) for t in C for h in range(3) if 0 <= h*M-t <= 2*M-2]
    true = {w: sums[w] for t, w in requests}
    invalid = {w: sum(any(C[x] < n for x, n in Counter((a, b, t)).items())
                      for a, b in product(C, repeat=2) if a+b == w) for t, w in requests}

    @lru_cache(8)
    def bins(q):
        hits = defaultdict(list)
        for z, mult in sums.items():
            hits[z % q].append((z, mult))
        return hits

    def read(w, q):
        return sum(n for _, n in bins(q).get(w % q, ()))

    @lru_cache(32768)
    def overlap(delta):
        if delta < check[0]:
            return 0
        return sum(delta % p == 0 for p in check if p <= delta)

    @lru_cache(None)
    def assess(w, q):
        g = read(w, q)
        acc = 0
        for z, mult in bins(q).get(w % q, ()):
            if z == w:
                continue
            delta = abs((z-w)//q)
            keep = overlap(delta)
            assert keep <= c
            acc += mult*(r-keep)
        if q == 1 and N <= 16:
            assert acc == sum(g-read(w, q*p) for p in check)
        low, high = (acc+r-1)//r, acc//(r-c)
        f = g-true[w]
        assert low <= f <= high <= 2*f
        assert (high-low)*4*A <= high
        for e in (0, invalid[w]):
            lo, hi = max(0, g-high-e), min(len(C), g-low-e)
            assert lo <= true[w]-e <= hi and (hi-lo)*4*A <= high
            if lo == 0 and hi > 0:
                assert g <= high+3
        stats["intervals"] += 2
        return high

    for t, w in requests:
        assert correction(C, t, w) == invalid[w] <= 3
        for q in (1, 2, 3, 4, 6, 9, 13, max(1, M-1)):
            assess(w, q)
    steps = 0
    while 2**(3*u*steps) < len(C)**4:
        steps += 1
    for h in range(3):
        active = [w for t, w in requests if t+w == h*M]
        passes = 0
        while active:
            passes += 1
            assert passes <= (2*ceil_log(2*N)+u-1)//u + 1
            q = 1
            last = sum(assess(w, q) for w in active)
            for _ in range(steps+2):
                now, q = min((sum(assess(w, q*p) for w in active), q*p) for p in menu)
                assert A*now <= last
                stats["positive minima"] += now > 0
                last = now
                stats["greedy steps"] += 1
            left = [w for w in active if (A*assess(w, q))**3 > len(C)**2]
            assert A*len(left) <= 2*len(active)
            active = left
    stats["instances"] += 1


def main():
    rng = Random(20261214)
    # Lucas-Lehmer certificate of the prime used for codes.
    z = 4
    for _ in range(59):
        z = (z*z-2) % P
    assert z == 0
    for q in (1, 2, 3, 5, 7, 13, 21, 32, 41):
        for d in (1, 2, 3, 5, 9, 17, 33):
            for u in (1, 2, 4):
                x, y = [[rng.randrange(-10**17, 10**17) for _ in range(q)] for _ in range(2)]
                assert cyclic(x, y, d, u) == convolution(x, y)
    for n in range(1, 6):
        M = n**4
        elems = sorted({0, 1 % M, (M-1) % M, M//2})
        for rows in combinations_with_replacement(elems, n):
            instance(rows)
    # The random dense case checks contraction even when every
    # candidate keeps false pairs in the first round of both wraps.
    dense = Random(105)
    baseline = stats["positive minima"]
    instance(dense.sample(range(52**4), 52))
    assert stats["positive minima"] >= baseline + 2
    instance(list(range(30))+[0]*2)
    instance([91*i for i in range(38)])
    for n in (3, 5, 8, 11, 16):
        for _ in range(3):
            rows = [rng.randrange(n**4) for _ in range(n-2)] + [0, 0]
            instance(rows)
            for q in (1, 2, 5, 8, 11):
                moments(Counter(rows), n**4, q, min(n, 8))
    for q in (1, 3, 7, 11):
        moments(Counter((0, 0, 3, 6, 6, 9)), 6**4, q, 16, exercise_fft=True)
    for k in sorted(stats):
        print("PASS", k, stats[k])


if __name__ == "__main__":
    main()
