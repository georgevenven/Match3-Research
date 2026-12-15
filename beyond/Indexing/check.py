"""Finite regression checks for the query bound and the positional extension.

Run with Python 3.11+ and no dependencies. Rotations, comparisons and pivots
use integers or fractions. The logarithm checks use high-precision Decimal.
These checks exercise examples. The uniform bounds are proved in the notes.
"""

from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random


def sum_packing():
    # A small base-3 digit sphere, including the factor of three for carries.
    Q, P, L = 1536, 131071, 54000
    D = [3 * sum(3**j for j in c) for c in combinations(range(5), 2)]
    assert max(D) < Q // 4
    assert all(j == k == i or (j+k-2*i) % Q not in {0, 1, Q-1}
               for i, j, k in product(D, repeat=3))
    alpha, beta, gamma = 31717, 9788, 11991

    def rotate(x, shift):
        return ((alpha*x+shift) % P)*Q // P

    rx, ry = [3, 17], [13, 710]
    refs = [rotate(x, beta) for x in rx] + [rotate(y, gamma) for y in ry]
    forbidden = {rotate(x+y, beta+gamma) for x in rx for y in ry}
    bins = []
    left, right = defaultdict(list), defaultdict(list)
    for a in range(L):
        if a not in rx and a % 7:
            left[rotate(a, beta)].append(a)
        if a not in ry and a % 5:
            right[rotate(a, gamma)].append(a)
    for i in D:
        if forbidden & {2*i, 2*i+1}:
            continue
        if any((r+j-2*k) % Q in {0, 1, Q-1}
               for r in refs for j, k in product(bins+[i], repeat=2)):
            continue
        bins.append(i)
    q, blocks = 2, []
    for i in bins:
        sums = defaultdict(list)
        for x, y in product(left[i], right[i]):
            assert rotate(x+y, beta+gamma) in {2*i, 2*i+1}
            sums[x+y].append((x, y))
        v = max(sums, key=lambda z: len(sums[z]))
        if len(sums[v]) >= 3*q:
            blocks.append((v, sums[v][:3*q]))
    assert len(blocks) >= 6
    for v, chosen in blocks:
        X = rx + [x for _, pairs in blocks for x, y in pairs]
        Y = ry + [y for _, pairs in blocks for x, y in pairs]
        assert len(X) == len(set(X)) and len(Y) == len(set(Y))
        assert {(x, y) for x, y in product(X, Y) if x+y == v} == set(chosen)
    rng = Random(21)
    total = 0
    for _ in range(192):
        a, b = [4*L+x for x in rx], [12*L+y for y in ry]
        expected = set()
        for v, pairs in blocks:
            for j in range(q):
                x, y = rng.randrange(2), rng.randrange(2)
                a.append(4*L+pairs[j if x else q+j][0])
                b.append(12*L+pairs[j if y else 2*q+j][1])
                if x and y:
                    expected.add(16*L+v)
        # Repeat occupied values on both lists. Also check one-list reuse.
        a += rng.choices(a, k=9) + [37*L]*3
        b += rng.choices(b, k=7) + [37*L]*3
        for v, _ in blocks:
            z = 16*L+v
            assert (z in expected) == any(z-x in b for x in a)
            S = set(a+b)
            assert (z in expected) == any(z-x in S for x in S)
            total += 1
    print(f"Packing: {len(blocks)} disjoint targets, {total} paired queries")


def causal_counts():
    n, L = 3, 20
    M, offset = 100*L+13, L-1
    z = 16*L+offset
    target = M-z
    # First n pairs for ones, two separate blocks for zeros, final Bob padding.
    pairs = [(4*L+j, 12*L+offset-j) for j in range(3*n+1)]
    count = 0
    for bits in product([0, 1], repeat=2*n):
        left = [pairs[j if bits[j] else n+j][0] for j in range(n)]
        right = [pairs[j if bits[j+n] else 2*n+j][1] for j in range(n)]
        size = sum(bits[j]*bits[n+j] for j in range(n))
        for flags in product([0, 1], repeat=4):
            public = [4*L+12+b for b in flags]
            prefix = public[:2]+left+public[2:]+right+[pairs[-1][1]]*3
            x = prefix+[target]
            strict = sum((a+b+target) % M == 0 for a, b in combinations(prefix, 2))
            ordered = sum((a+b+target) % M == 0 for a, b in product(x, repeat=2))
            assert strict == size and ordered == 2*size
            count += 1
    print(f"Causal tags: {count} inputs including target and diagonal pairs")


def interpolation():
    # The common functions are quadratic polynomials on the column labels.
    # Explicit Lagrange coefficients are the corresponding Cramer quotients.
    Y = list(range(-5, 6))
    P = max(combinations(Y, 3), key=lambda xs: prod(b-a for a, b in combinations(xs, 2)))
    coefficient = lambda y, p: prod(F(y-z, p-z) for z in P if z != p)
    assert max(abs(coefficient(y, p)) for y in Y for p in P) == 1
    psi = [F(1, 2**(j*j)) for j in range(len(Y))]
    coeff = [sum(w*coefficient(y, p) for w, y in zip(psi, Y)) for p in P]
    scale = 10**80
    tiny = F(1, 10**210)
    # Very small weight differences. Rounding the underlying weights to the
    # coefficient precision would make every one of them exactly one.
    weight = lambda y: 1-(y+5)*tiny
    v = lambda y: F(y+5)
    private = lambda fun: sum(w*fun(y) for w, y in zip(psi, Y))
    approx = lambda fun: sum(F(round(c*scale), scale)*fun(p) for c, p in zip(coeff, P))
    base = Y[0]
    tests = 0
    for k in range(12):
        h = lambda y: weight(y)*(v(y)-k)-(v(base)-k)
        g = lambda y: h(y)-(v(y)-v(base))
        assert private(h) == private(g)+private(lambda y: v(y)-v(base))
        for f in [g, h]:
            assert abs(approx(f)-private(f)) <= len(P)*max(abs(f(p)) for p in P)/scale
            tests += 1
        assert max(abs(g(y)) for y in Y) <= 110*tiny
    # At exactly uniform symbol weights the G reconstruction is exact,
    # including equality at the cut.
    assert approx(lambda y: F(0)) == 0
    print(f"Weighted interpolation: {tests} relative checks, weight gap 10^-210")


def log_family():
    # Check the numerator identity even with a zero node and tiny spacing.
    cases = 0
    for nodes in ([F(0), F(1), F(-1, 2)], [F(1, 3), F(1, 3)+F(1, 10**60), F(-1)],
                  [F(-1), F(0), F(1, 3), F(1)]):
        k = len(nodes)
        for i in range(k-1):
            lam = [F(int(j == i)-int(j == k-1), 2) for j in range(k)]
            coeff = [F(0)]*k
            for h, a in enumerate(nodes):
                term = [-lam[h]*a]
                for j, b in enumerate(nodes):
                    if h != j:
                        term = [x-b*y for x, y in zip(term+[0], [0]+term)]
                coeff = [x+y for x, y in zip(coeff, term)]
            assert coeff[-1] == 0
            a = nodes[i]
            value = sum(ck*a**(k-2-j) for j, ck in enumerate(coeff[:-1]))
            assert value == -lam[i]*prod(a-b for j, b in enumerate(nodes) if i != j)
            cases += 1
    with localcontext() as ctx:
        ctx.prec = 155
        one = Decimal(1)
        # Common-signed values. With f0=1, a tiny change in a log weight is
        # comparable to H itself even when exp(u) is close to 1/3.
        for j in (1, 2, 3, 10):
            for sign in (-1, 1):
                a = Decimal(j)
                shift = sign*Decimal("1e-54")
                u = -a.ln()+shift
                H = u.exp()*a-one
                assert abs(H-(u+a.ln())) <= H**2
                cases += 1
    print(f"Logarithm: {cases} numerator identities and cancellation checks")


def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in A[1:]])
               for j, x in enumerate(A[0]))


def lifted_split():
    # Choose w=N^(-8A), f0=1 and f_y=1+h. The raw value can be rescaled
    # together with f0 to honor any prescribed range. Ratios stay unchanged.
    with localcontext() as ctx:
        ctx.prec = 180
        z = Decimal("1e-12")  # N^(-A)
        w, xi, one = z**8, z**4, Decimal(1)
        for h in (z**3/2, xi*2, xi, xi/2, -xi/2, z**5, Decimal(0)):
            ymax = max(one, abs(one+h-w))
            if abs(h) >= xi*ymax:
                assert w <= xi*abs(h)
            else:
                log_err = abs((one+h).ln()-h)
                assert log_err <= 2*xi*abs(h)
            if h == z**3/2:
                assert h < z**3*ymax and abs((one+h).ln()-h) > xi*h
        assert 32*10**5*(10**4)**2 < (10**5)**4
    print("Lifted near: 7 boundary cases including the cancellation regression")


def integer_lines():
    # Q = 27720 - (k+1)(l+1) gives many distinct hits on one line.
    # Perturb each coefficient by a small rational amount.
    U = B = 600
    tiny = F(1, 10**21)
    lam = F(1, 10**11)
    assert 24*U*B*lam < 1
    Q = lambda k, l: 27720-(k+1)*(l+1)+tiny*(1-3*k+2*l)
    H = [(k, l) for k in range(U+1)
         for l in [27720//(k+1)-1] if 0 <= l <= B and abs(Q(k, l)) <= lam]
    assert len(H) > 12
    rows = [[1, k, l, k*l] for k, l in H]
    for triple in combinations(rows, 3):
        assert det([v[:3] for v in triple]) != 0
    for v in rows[3:]:
        assert det(rows[:3]+[v]) == 0
    c, d, e, f = [(-1)**j*det([r[:j]+r[j+1:] for r in rows[:3]])
                  for j in [3, 2, 1, 0]]
    e, f = -e, -f
    disc = c*f-d*e
    assert c and disc
    for k, l in H:
        assert (c*k+d)*(c*l-e) == disc
    # A nonzero but arbitrarily small multiplier difference can make c huge.
    b = F(1, 10**500)
    P = 1 + 1/b
    for x in range(1, 13):
        for k in range(8):
            lhs = x*(2-k)+(13-x)*(1-b)*(1-k)
            rhs = 13*(1-b)*(1-k)+x*b*(P-k)
            assert lhs == rhs
    # The exceptional k can hit for every l. A second swap, changing values
    # but keeping weights equal, disambiguates it except at a single count.
    F0 = lambda k, l, j: (3-k)*(l+1)+j-6
    assert all(F0(3, l, 6) == 0 for l in range(50))
    assert all(sum(F0(3, l, j) == 0 for j in range(50)) == 1 for l in range(50))
    print(f"Integer lines: {len(H)} near hits, discriminant {disc}, exceptional cut recovered")


def positions():
    # Realize many spaced increments, then take simultaneous differences
    # on disjoint supports by switching opposite pairs of choices.
    bases = [3**i for i in range(10)]
    separated = sorted(sum(u*v for u, v in zip(bits, bases))
                       for bits in product((0, 1), repeat=len(bases)))
    assert min(b-a for a, b in zip(separated, separated[1:])) >= 1
    step = F(1, 10**37)
    weights = [1+step*j for j in range(16)]
    increments = [v-u for u, v in zip(weights[::2], weights[1::2])]
    assert increments == [step]*8
    sums = Counter(sum(weights[2*i+b] for i, b in enumerate(bits))
                   for bits in product((0, 1), repeat=8))
    assert len(sums) == 9 and max(sums.values()) == comb(8, 4)
    # Very large c, very small b. All d_i are close, but not close on
    # the finer scale gamma/P. After fixing the bit count in each pair,
    # enumerate all orientations and check that hits form an antichain.
    m, U, gamma = 8, 9, F(1, 10**10)
    b = F(1, 10**85)
    c = 1+1/b
    eta = gamma/(1+c+U)
    eps = F(1, 10**150)
    D = 1
    inc = [D+gamma*j/(2*m) for j in range(2*m)]
    L = max(inc)
    assert min(inc[j+m]-inc[j] for j in range(m)) > eta*D
    X = {bits: sum(inc[j+m*t] for j, t in enumerate(bits))
         for bits in product((0, 1), repeat=m)}
    X0 = X[(0, 1)*(m//2)]
    # Choose a constant remainder so that the cut k=4 hits at X0.
    z = 25*L
    a = 4*z-b*(c-4)*X0
    hits = [(bits, k) for bits, x in X.items() for k in range(U+1)
            if abs(a-z*k+b*(c-k)*x) <= 8*eps*b*U]
    assert {k for bits, k in hits} == {4}
    assert len(hits) == comb(m, m//2)
    for (v, _), (w, _) in combinations(hits, 2):
        assert max(x-y for x, y in zip(v, w)) == max(y-x for x, y in zip(v, w)) == 1
    print(f"Positions: {len(separated)} spaced sums, {len(sums)} clusters, "
          f"{len(hits)} incomparable orientations")


if __name__ == "__main__":
    sum_packing()
    causal_counts()
    interpolation()
    log_family()
    lifted_split()
    integer_lines()
    positions()
