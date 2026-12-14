"""Integer-only regression tests for the physical rejection network and BMM tags."""
from collections import defaultdict
from functools import lru_cache
from itertools import product


def oracle(xs, strict):
    mod = len(xs)**4
    assert all(0 < v < mod for v in xs) and len(xs) == len(set(xs))
    index = {v: i for i, v in enumerate(xs)}
    ans = []
    for i, x in enumerate(xs):
        ans.append(any(k is not None and (not strict or (i != j and k != i and k != j))
                       for j, y in enumerate(xs) for k in [index.get((-x-y) % mod)]))
    return ans


@lru_cache(None)
def scale(n):
    L = (n-1).bit_length()
    g = 192*L
    S = 1 << g
    # q = exp(-g). Since e > 5/2 we have q < 1/(n*S+1).
    assert 5**g > (n*S+1)*2**g
    return S


def ticks(dist, bits, fixed):
    """Scores are -192 L times a nonnegative integer. Values are binary."""
    n = len(bits)
    S = scale(n)
    terms = defaultdict(int)
    for d, b in zip(dist, bits, strict=True):
        terms[d] += int(b)
    c = dist.count(0)
    assert c and min(dist) == 0
    if fixed:
        # Every nonmaximal mass floors to zero. Each retained probability
        # floors separately, and multiplying by a bit preserves its ticks.
        return terms[0]*(S//c)
    # For the exact mean, the sign of S*numerator - t*denominator
    # is the sign of its first nonzero coefficient as a polynomial in q.
    # Coefficients are integers bounded by n*S. The entire remaining tail
    # is less than 1 in units of the first coefficient, even at exact ties.
    counts = {d: dist.count(d) for d in sorted(terms)}

    def reaches(t):
        for d, mult in counts.items():
            coeff = S*terms[d] - t*mult
            if coeff:
                return coeff > 0
        return True

    tick = S*terms[0]//c
    if not reaches(tick):
        tick -= 1
    assert 0 <= tick <= S and reaches(tick) and (tick == S or not reaches(tick+1))
    return tick


def evaluate(keys, roles, fixed):
    n = len(keys)
    S = scale(n)
    def test(d, v):
        return 2*n*ticks(d, v, fixed) >= S

    flags = []
    values = [[r == c for r in roles] for c in range(3)]
    for key in keys:
        dist = [(key-j)**2 for j in keys]
        a, b, target = [test(dist, v) for v in values]
        flags.append((a and b, target))
    mixed = [m for m, _ in flags]
    last = {}
    for m, target in set(flags):
        distances = [int(not target and m != v) for v in mixed]
        last[m,target] = test(distances, mixed)
    return [last[t] for t in flags]


def check_cycle():
    checked = 0
    for n in (3, 4):
        K = 40*n
        for extra in range(3):
            N = 3*n + 1 + extra
            for x,y,z in product(range(1 << n), repeat=3):
                keys, roles, xs = [], [], []
                for i in range(n):
                    for party, arg in enumerate((x,y,z)):
                        bit = (arg >> i) & 1
                        u = 3*i + (party if bit else (party-1) % 3)
                        keys.append(u)
                        roles.append(0 if bit else 1)
                        xs.append(K+u if bit else 3*K-u)
                keys.extend([3*n]+[3*n+1]*extra)
                roles.extend([2]+[3]*extra)
                xs.extend([N**4-4*K]+[13*K+r for r in range(extra)])
                expected = oracle(xs, False)
                assert expected == oracle(xs, True)
                assert expected[3*n] == (not x == y == z)
                assert evaluate(keys, roles, True) == expected
                assert evaluate(keys, roles, False) == expected
                checked += 1
    print(f"PASS {checked} cyclic inputs with N=10..15, all rows, both grids and both index conventions")


def check_bmm():
    t = 2
    N = 3*t*t
    M = N**4
    K = 4*t**3
    positions = list(product(range(t),repeat=2))
    for masks in product(range(2**(t*t)), repeat=2):
        x,y = [lambda a,b,v=v: bool(v & (1 << (a*t+b))) for v in masks]
        left = [(1 if x(a,i) else 7)*K + 2*t*a + i for a,i in positions]
        right = [(3 if y(j,b) else 10)*K + 2*t*t*b - j for j,b in positions]
        target = [M-4*K-2*t*r-2*t*t*s for r,s in positions]
        expected = [x(a,i) and any(y(i,b) for b in range(t)) for a,i in positions]
        expected += [y(j,b) and any(x(a,j) for a in range(t)) for j,b in positions]
        expected += [any(x(a,i) and y(i,b) for i in range(t)) for a,b in positions]
        assert oracle(left+right+target, False) == oracle(left+right+target, True) == expected
    print("PASS 256 unpadded 2 x 2 Boolean product inputs, all 12 outputs")


if __name__ == "__main__":
    check_bmm()
    check_cycle()
