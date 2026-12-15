"""Checks for the all-prefix Count3 proof. Pure Python, no downloaded data.

The optional --bands run exercises the stated full-size causal FFT schedule.
The small run tests reduced block lengths to make many boundary cases cheap.
These are checks of the algebra and the compiled primitives, not training or
a wall-clock simulation of a complete network with all its unused heads.
"""
import argparse
import cmath
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, exp, gcd, isqrt, log, pi
from random import Random


def ceildiv(x, y):
    return -(-x // y)


def digits(x, u, d):
    z = []
    for _ in range(d):
        z.append(x % u)
        x //= u
    assert x == 0
    return z


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def threshold(a, w, z, t, u, sequential):
    """Number of satisfying equality cells for the threshold."""
    if t <= a:
        return 1
    hit = 0
    for l in reversed(range(max(w).bit_length())):
        base = ceildiv(t-a, 1 << l)
        if sequential:
            for j, v in enumerate(w):
                if not ((v >> l) & 1):
                    continue
                weights = [(c >> l) if i <= j else 2*(c >> (l+1))
                           for i, c in enumerate(w)]
                value = dot(weights, z)
                hit += sum(value == base+i and z[j] > i for i in range(u))
        else:
            new = dot([v >> l for v in w], z)
            step = dot([(v >> l) & 1 for v in w], z)
            # Only the class D=step can contribute.
            hit += sum(new == base+i for i in range(step))
    return hit


def threshold_tests():
    total = 0
    rng = Random(294513)
    for d, u in ((2, 3), (3, 2), (5, 7)):
        for _ in range(130):
            w = [rng.randrange(61) for _ in range(d)]
            a = rng.randrange(40)
            z = [rng.randrange(u) for _ in range(d)]
            h = dot(w, z) + a
            for t in [a-1, a, a+1, h-1, h, h+1, rng.randrange(450)]:
                for seq in [False, True]:
                    assert threshold(a, w, z, t, u, seq) == int(h >= t)
                    total += 1
    print("First-crossing threshold counts", total)


def ramp(x):
    return 1 - max(0, 1-max(0, x))


def recover(a, z, n, p):
    """Signed integer recovery, using only shifts, addition and ReLU gates."""
    rem, answer, w = a + p*z, 0, p
    while w:
        d = rem - F(2*w-1, 2)*z
        bit = ramp(4*n*d)
        assert bit in (0, 1)
        assert abs(d) >= F(1, 4*n)
        answer += w*bit
        # The bound 2 leaves headroom for upward perturbations near z=1.
        rem -= w * max(0, z-2*(1-bit))
        w //= 2
    return answer - p


def softmax_tests():
    count = 0
    for n in (1, 2, 3, 7, 13, 32, 127):
        p = 1 << (19*n).bit_length()
        for c in sorted(set((0, (n-1)//2, n-1))):
            for target in range(-19*c, 19*c+1, max(1, c//10)):
                for sign in (-1, 1):
                    # Mean under a score-zero reference, c tied senders and
                    # n-1-c very small weights. The noise is adverse in sign.
                    rho = F(n-1-c, 2**36)
                    z = 1/(1+c+rho)
                    a = (target + 19*sign*rho)*z
                    assert recover(a, z, n, p) == target
                    grid = 2**38
                    af = F(int(a*grid//1), grid)
                    zf = F(int(z*grid//1), grid)
                    assert recover(af, zf, n, p) == target
                    # Actual real exponentials at the same score gap.
                    zn = 1/(1+c+(n-1-c)*exp(-36*log(2)))
                    an = (target + 19*sign*(n-1-c)*exp(-36*log(2)))*zn
                    assert recover(an, zn, n, p) == target
                    # Allow upward rounding even when the reference has all the mass.
                    assert recover(a + F(1, grid), z + F(1, grid), n, p) == target
                    count += 4
    print("Integer recovery from exact rational, floored, upward-perturbed and real softmax means", count)


def cis(frac):
    return cmath.exp(2j*pi*(frac % 1))


def phase_weight(x, degree):
    total = term = 1
    for j in range(1, degree+1):
        term *= (-2j*pi*x)/j
        total += term
    return total


def real_exponential_reads():
    # Use decimal pairs for the binomial series followed by high
    # precision evaluation. Large alternating coefficients lose bits in FP64.
    from decimal import Decimal as D, localcontext
    with localcontext() as ctx:
        ctx.prec = 85
        tau = D("6.28318530717958647692528676655900576839433879875021164194988918461563")
        degree = 52
        coeff = [[D(0), D(0)] for _ in range(degree+1)]
        a, b = D(1), D(0)
        for h in range(degree+1):
            for l in range(h+1):
                s = (-1)**l * comb(h, l)
                coeff[l][0] += a*s
                coeff[l][1] += b*s
            # (-1)^(h+1) binom(2 pi i,h+1)
            a, b = (h*a+tau*b)/(h+1), (h*b-tau*a)/(h+1)
        residuals = [D(i)/256 for i in range(17)]
        vals = [D(((i*13)%19)-9) for i in range(17)]
        wanted = sum(float(v)*cis(-float(r)) for v, r in zip(vals, residuals))
        out = [D(0), D(0)]
        p1 = D(2)**175
        for l, pair in enumerate(coeff):
            weights = [(-l*r).exp()/p1 for r in residuals]
            # Include the normalizing first token and a rejected sender.
            junk = D(-145).exp()/p1
            value = (sum(w*v for w, v in zip(weights, vals))+53*junk)/(1+sum(weights)+junk)
            for j in range(2):
                out[j] += pair[j]*value*p1
        assert abs(complex(*out)-wanted) < 1e-11
    print("Binary-digit phase check  53 real exponential sums")


def fft(a, inverse=False):
    """One conceptual causal band per assignment to a new vector."""
    n = len(a)
    assert n > 1 and n & (n-1) == 0
    bits = n.bit_length()-1
    a = [a[int(format(i, '0'+str(bits)+'b')[::-1], 2)] for i in range(n)]
    for s in range(bits):
        h = 1 << s
        roots = [cis((1 if inverse else -1)*i/(2*h)) for i in range(h)]
        b = [0j]*n
        for start in range(0, n, 2*h):
            for j, root in enumerate(roots):
                x, y = a[start+j], a[start+j+h]*root
                b[start+j], b[start+j+h] = x+y, x-y
        a = b
    return [v/n for v in a] if inverse else a


def transform(counts, b, r, phases):
    n = 1 << (2*b-1).bit_length()
    g = [0j]*n
    for x, count in counts.items():
        g[x % b] += count*cis(((r*x) % (b*phases))/(b*phases))
    conv = fft([v*v for v in fft(g)], True)
    return [(conv[y]+conv[y+b])*cis(-(r*y)/(b*phases)) for y in range(b)]


def old_read(xs, a, m, b, n):
    phases = ceildiv(2*n, b)
    assert phases < m and gcd(m, b) == 1
    d, u = 3, 2
    while u**d < b:
        u += 1
    inv = pow(b, -1, m)
    offset = (-xs[m-1]*inv) % m
    w = [(-inv*pow(u, j, m)) % m for j in range(d)]
    active = []
    for y in range(b):
        z = digits(y, u, d)
        height = offset + dot(w, z)
        # At most one quotient can survive the difference of threshold sums.
        q = height // m
        in_band = (threshold(offset, w, z, q*m, u, True)
                   - threshold(offset, w, z, q*m+phases, u, True))
        k = height % m
        assert k == (-inv*(xs[m-1]+y)) % m
        assert in_band == (k < phases)
        if in_band:
            active.append((y, z, q, k))
    counts = Counter(xs[:a])
    exact_hist = Counter()
    for x, y in product(counts, repeat=2):
        exact_hist[x+y] += counts[x]*counts[y]
    result = 0j
    for r in range(phases):
        row = transform(counts, b, r, phases)
        qscale = u*u
        coeffs = [divmod(qscale*((v*r) % phases), phases) for v in w]
        for y, z, q, k in active:
            p = dot([v for v, _ in coeffs], z)
            residual = dot([e for _, e in coeffs], z)/(qscale*phases)
            constant = ((r*(offset-q*m)) % phases)/phases + p/qscale
            read = cis(-constant)*phase_weight(residual, 20*d)
            assert abs(read-cis(-((r*k) % phases)/phases)) < 1e-10
            result += row[y]*read
    result /= phases
    exact = sum(count for s, count in exact_hist.items() if (s+xs[m-1]) % m == 0)
    assert abs(result-exact) < 0.125, (m, b, result, exact)
    return round(result.real)


def check_tail(xs, m, a, n):
    d, u = 3, 2
    while u**d < n:
        u += 1
    w = [pow(u, j, m) for j in range(d)]
    hist = Counter()
    for i, x in enumerate(xs[:m]):
        v = dot(w, digits(x, u, d))
        assert v % m == x % m and 0 <= v//m <= d*u
        hist[v, i < a] += 1
    ans = 0
    for x in xs[a:m]:
        target = (-x-xs[m-1]) % m
        for q in range(d*u+1):
            val = target+q*m
            ans += 2*hist[val, True] + hist[val, False]
    return ans


def small():
    rng = Random(51001)
    total = old = second = 0
    for n, primes in [(64, (11, 13)), (98, (11, 13)), (144, (13, 17))]:
        # Reduced block length checks the identities without the full band cost.
        width = 1+max(ceildiv(2*n, b) for b in primes)//2
        for xs in [[rng.randrange(n) for _ in range(n)], [n-1]*n,
                   [0, 1, n-1, n-2]*(n//4)+[0]*(n%4)]:
            for m in range(1, n+1):
                a = max(0, ((m-1)//width-1)*width)
                ans = check_tail(xs, m, a, n)
                if a:
                    b = next(p for p in primes if m % p)
                    ans += old_read(xs, a, m, b, n)
                    old += 1
                    second += int(b == primes[1])
                truth = sum((x+y+xs[m-1]) % m == 0 for x in xs[:m] for y in xs[:m])
                assert ans == truth
                total += 1
    assert second > 0
    print("Small prefix checks", total, "with old block", old, "using second prime", second)


def bands():
    n, primes = 65536, (257, 263)
    length = 1 << (2*max(primes)-1).bit_length()
    width = (2*(length.bit_length()-1)+6)*length
    assert 2*width < n
    m = ceildiv(2*width+1, primes[0])*primes[0]
    b = primes[1]
    assert m % b and not m % primes[0] and m <= n
    a = ((m-1)//width-1)*width
    assert a == width
    # Many coincident keys, large values, nontrivial wrapped sums and overlaps.
    values = (0, 1, 2, m-1, n-1, n-2, 7, 2*m-n+2, m-8)
    xs = [values[(7*i+i//11) % len(values)] for i in range(n)]
    xs[m-1] = 1
    old = old_read(xs, a, m, b, n)
    tail = check_tail(xs, m, a, n)
    counts = Counter(xs[:m])
    truth = sum(counts[x]*counts[y] for x, y in product(counts, repeat=2)
                if (x+y+xs[m-1]) % m == 0)
    assert 0 < old < truth and old + tail == truth
    print("Full bands  N", n, "m", m, "W", width, "B", b, "R", ceildiv(2*n, b))
    print("Ordered count", truth, "residue", truth % m)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bands", action="store_true", help="also test a full-size FFT schedule")
    args = parser.parse_args()
    threshold_tests()
    softmax_tests()
    real_exponential_reads()
    small()
    if args.bands:
        bands()
