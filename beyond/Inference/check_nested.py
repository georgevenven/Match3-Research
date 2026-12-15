"""Checks for tight.md. Python 3.10+, no external dependencies.

Simulate the linked lists of generated records and exact membership queries.
Separately test the numerical polynomial-mask head with a rounded dot product
table, log weights, a floored anchor probability, and enumerative decoding.
These tests do not build every row of a transformer.
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from itertools import islice, product
from math import factorial
from random import Random

P = 2**61 - 1


def power_below(x):
    return 1 << (x.bit_length() - 1)


def splits(B, mass):
    q = 1
    while q < B and B << (q - 1) < B + mass:
        q *= 2
    return q


def oracle(xs, m):
    seen = set()
    for y in xs[:-1]:
        if (-xs[-1] - y) % m in seen:
            return True
        seen.add(y)
    return False


class Tape:
    """A saved packet has exactly one backwards pointer and one payload."""

    def __init__(self):
        self.rows = {0: None}
        self.reads = set()
        self.lookahead = None
        self.head = 0

    def push(self, top, payload):
        idx = len(self.rows)
        assert 0 <= top < idx
        self.rows[idx] = (top, payload)
        return idx

    def pop(self, top):
        assert top and top not in self.reads
        self.reads.add(top)
        return self.rows[top]

    def group(self, expected):
        """Read one packet at a time. Retain at most one delimiter."""
        if self.lookahead is None:
            self.head, marker = self.pop(self.head)
        else:
            marker, self.lookahead = self.lookahead, None
        assert marker == (expected, None)
        while self.head:
            self.head, (g, packet) = self.pop(self.head)
            if packet is None:
                self.lookahead = (g, None)
                break
            assert g == expected
            yield from packet


def packets(stream, capacity):
    while packet := list(islice(stream, capacity)):
        yield packet


def nested(xs, m, a, b, stats):
    N = len(xs)
    t = xs[-1]
    J = 1 << (N - 1).bit_length()
    B = power_below(N.bit_length() - 1)
    L = B.bit_length() - 1
    assert J % (B << L) == 0 and P > max(4*m, 4*J*N)
    codes = [(a*y+b) % P for y in xs]
    freq = Counter(xs)
    freq[t] -= 1
    answer = False
    tape = Tape()
    for target in ((-t) % m, (-t) % m + m):
        previous_f, previous_d = N, None
        for ell in range(L + 1):
            R = J << ell
            width = B << (2*ell)
            cap = max(1, B // (1+ell)**2)
            d = R * ((a*target + 2*b) % P) // P
            bins = [R*c//P for c in codes]
            mass = Counter(bins)
            clean = mass.copy()
            clean[bins[-1]] -= 1

            def partners(i):
                return ((d-i) % R, (d-i-1) % R)

            f = sum(v*sum(clean[j] for j in partners(i)) for i, v in clean.items())
            link, before = 0, len(tape.rows)
            total_mass = total_inputs = survivor_mass = 0
            def source_bins(g):
                if ell == 0:
                    yield from range(g*width, (g+1)*width)
                    return
                for child in (2*g+1, 2*g) if ell % 2 else (2*g, 2*g+1):
                    for parent in tape.group(child):
                        for i in (2*parent, 2*parent+1):
                            assert all(j//2 in ((previous_d-parent) % (R//2),
                                                (previous_d-parent-1) % (R//2))
                                       for j in partners(i))
                            yield i

            groups = range(R//width)
            used = 0
            for g in reversed(groups) if ell % 2 else groups:
                for packet in packets(source_bins(g), cap):
                    used += 1
                    total_inputs += len(packet)
                    assert len(packet) == len(set(packet)) <= cap
                    assert all(i//width == g for i in packet)
                    right = {j for i in packet for j in partners(i)}
                    other_groups = {j//width for j in right}
                    assert len(other_groups) <= 2
                    lists = [packet]
                    for g2 in other_groups:
                        offsets = sorted(j for j in right if j//width == g2)
                        lists.extend(offsets[q:q+cap] for q in range(0, len(offsets), cap))
                    assert len(lists) <= 5
                    for req in lists:
                        h = sum(mass[i] for i in req)
                        total_mass += h
                        q = splits(B, h)
                        stats['histogram queries'] += 1 + (len(req)*q+B-1)//B
                        assert q <= 4*(1+h/B)
                    keep = [i for i in packet if clean[i] and any(clean[j] for j in partners(i))]
                    survivor_mass += sum(clean[i] for i in keep)
                    if keep and ell < L:
                        link = tape.push(link, (g, keep))
                    elif keep:
                        for y in {y for y, j in zip(xs, bins) if j in keep}:
                            z = (-t-y) % m
                            answer |= (freq[y] > 0 and freq[z] > (y == z))
                if ell < L:
                    link = tape.push(link, (g, None))
            assert used*cap <= total_inputs + cap*len(groups)
            assert not tape.head and tape.lookahead is None
            assert len(tape.reads) == before-1
            assert survivor_mass <= f
            assert total_inputs <= (2*previous_f if ell else J)
            assert total_mass <= (3*previous_f + 3 if ell else 3*N)
            stats['saved packets and delimiters'] += len(tape.rows)-before
            tape.head, previous_f, previous_d = link, f, d
    assert len(tape.reads) == len(tape.rows)-1
    return answer


def compositions(n, k):
    if not k:
        yield ()
        return
    for t in range(n + 1):
        for rest in compositions(n-t, k-1):
            yield (t,) + rest


def test_masks():
    # The caller knows only the selected list and the total list mass
    # for coded queries. Recover each piece solely from its anchor mean.
    rng = Random(179)
    calls = lists = 0
    with localcontext() as ctx:
        ctx.prec = 240
        n, B = 256, 8
        A, Q, mesh, grid = D(n)**24, n**16, D(n)**-80, D(n)**-48

        def rounded(v):
            return (v / mesh).to_integral_value() * mesh

        for ell in range(4):
            width = B << (2*ell)
            cap = max(1, B // (1+ell)**2)
            table = [rng.randrange(Q) for _ in range(width)]
            for _ in range(40):
                group = rng.randrange(6)
                S = sorted(rng.sample(range(width), rng.randint(1, cap)))
                raw = [(group, rng.choice(S)) for _ in range(rng.randrange(13))]
                raw += [(rng.randrange(8), rng.randrange(width)) for _ in range(n - len(raw))]
                want = Counter(r for g, r in raw if g == group and r in S)

                def anchor(piece, coded):
                    nonlocal calls
                    calls += 1
                    poly = [D(1)]
                    for u in piece:
                        for _ in range(2):
                            poly = [v - D(u)*w/width
                                    for v, w in zip([D(0)]+poly, poly+[D(0)])]
                    coeff = list(map(rounded, (-A*v for v in poly)))
                    denom = D(1)
                    for (g, r), mult in Counter(raw).items():
                        score = -A*(g-group)**2
                        score += sum(z*rounded((D(r)/width)**j if j else D(1))
                                     for j, z in enumerate(coeff))
                        selected = g == group and r in piece
                        if selected:
                            assert abs(score) < grid
                        else:
                            assert score < -2000
                        if coded:
                            score += rounded((D(1)+D(table[r])/Q).ln()) if selected else D(0)
                        # All dropped weights combined are below 2 n exp(-1999).
                        if selected:
                            denom += mult*score.exp()
                    mean = (D(1)/denom // grid)*grid
                    return D(1)/mean-1

                lists += 1
                assert (D(factorial(len(S)))/(2*width)**len(S))**2 * A > 2000
                h = round(anchor(S, False))
                assert h == sum(want.values())
                q = splits(B, h)
                for start in range(0, len(S), B//q):
                    piece = S[start:start+B//q]
                    code = round(anchor(piece, True)*Q)
                    decoder = {}
                    for hist in compositions(h, len(piece)):
                        idx = sum(v*(Q+table[j]) for j, v in zip(piece, hist))
                        assert idx not in decoder
                        decoder[idx] = hist
                    assert decoder[code] == tuple(want[j] for j in piece)
    print(f"Polynomial selection and histogram decoding passed on {lists} lists, {calls} heads.")


def main():
    rng = Random(7903)
    stats = Counter()
    cases = yes = 0

    def check(xs, m, a, b):
        nonlocal cases, yes
        value = nested(xs, m, a, b, stats)
        assert value == oracle(xs, m)
        cases += 1
        yes += value

    for n in range(2, 7):
        for xs in product(range(3), repeat=n):
            for a, b in [(0, 0), (P-1, 1), (rng.randrange(P), rng.randrange(P))]:
                check(xs, 3, a, b)
    for n in (16, 31, 64, 129, 257, 512, 1024):
        for m in (n, n*n, n**4):
            for trial in range(14):
                xs = [rng.randrange(m) for _ in range(n)]
                if trial % 2:
                    xs[-1] = (-xs[0]-xs[1]) % m
                if trial == 2:
                    xs = [0] + [1]*(n-2) + [m-1]
                if trial == 4:
                    xs = [1]*(n-1) + [m-2]
                if trial == 6:
                    xs = [1]*(n-1) + [(m-1)//2]
                check(xs, m, 0 if trial == 3 else rng.randrange(P), rng.randrange(P))
    print(f"Nested refinement matched all {cases} decisions ({yes} positive).")
    for k, v in sorted(stats.items()):
        print(f"{k.capitalize()} checked = {v}")
    test_masks()


if __name__ == "__main__":
    main()
