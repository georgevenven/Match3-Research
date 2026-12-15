"""Bit-packed, three-scan rounds for Count3 on a read-only word array.

The RAM accounting concerns the fields below. The Python interpreter has its
own object overhead. Input, verification oracles and test fixtures are separate.
"""

from itertools import product
from random import Random


def ceil_pow2(n):
    return 1 << (n - 1).bit_length()


class Fields:
    """Fixed-width fields; a field never straddles a simulated word."""

    def __init__(self, length, width, word):
        assert width <= word and word % width == 0
        self.length, self.width, self.slots = length, width, word // width
        self.mask = (1 << width) - 1
        self.data = [0] * ((length + self.slots - 1) // self.slots)

    def __getitem__(self, i):
        assert 0 <= i < self.length
        k, j = divmod(i, self.slots)
        return (self.data[k] >> (self.width * j)) & self.mask

    def __setitem__(self, i, val):
        assert 0 <= i < self.length and 0 <= val <= self.mask
        k, j = divmod(i, self.slots)
        shift = self.width * j
        self.data[k] = (self.data[k] & ~(self.mask << shift)) | (val << shift)
        assert self.data[k].bit_length() <= self.width * self.slots


def lookup_tables(q, fields):
    """Unary counters are runs of ones followed by zero, low bit first."""
    inc = fields((1 << (2*q)) * q)
    get = fields((1 << (2*q)) * q)
    offset = fields((1 << q) * q)
    local = fields((1 << q) * q)
    for code in range(1 << (2*q)):
        j = 0
        for i in range(q):
            first = j
            while (code >> j) & 1:
                j += 1
            if j >= 2*q:
                break
            get[code*q+i] = j - first
            low = (1 << j) - 1
            add = (code & low) | (1 << j) | ((code >> j) << (j+1))
            if add < (1 << (2*q)):
                inc[code*q+i] = add
            j += 1
    for mask in range(1, 1 << q, 2):
        seg = -1
        for i in range(q):
            if (mask >> i) & 1:
                seg += 1
                base = i
            offset[mask*q+i] = seg
            local[mask*q+i] = i - base
    return inc, get, offset, local


def packed(x, budget, *, test_q=None):
    """Return the answer, full scans after setup, and allocated field bits.

    test_q overrides the analytic chunk size for short adversarial tests only.
    """
    n = len(x)
    assert n and (2*n-1).bit_length() <= budget <= n
    target = (-x[-1]) % n
    B = budget
    q0 = max(1, (B.bit_length() - 1) // 4)
    q = 1 << (q0.bit_length() - 1) if test_q is None else test_q
    assert 1 <= q <= B
    word = ceil_pow2(2*n.bit_length() + 10)
    d = ceil_pow2(max(2*q + 1, (8 * B + 32).bit_length()))
    tag = 1 << max(q, B.bit_length())
    groups = (B + q - 1) // q
    allocated = 0

    def fields(length):
        nonlocal allocated
        f = Fields(length, d, word)
        allocated += word * len(f.data)
        return f

    inc, get, offset, local = lookup_tables(q, fields)
    mass, start, seen, segbase, starts = (fields(groups) for _ in range(5))
    chunks = fields(2*groups)
    segments = fields(6*groups)
    tmp = fields(q)
    crossing = fields(q)
    answer = r = rounds = 0
    while r < n:
        rounds += 1
        stop = min(n, r+B)
        h = (stop-r+q-1)//q
        for j in range(h):
            mass[j] = seen[j] = 0
        # Scan 1. Preallocate a contiguous chunk range for every full group.
        for value in x:
            z = value % n
            if r <= z < stop:
                j = (z-r)//q
                mass[j] = min(mass[j]+1, B+1)
        used = ng = nchunks = 0
        while ng < h and used + mass[ng] <= B:
            start[ng] = nchunks
            nchunks += (mass[ng]+q-1)//q
            used += mass[ng]
            ng += 1
        edge = min(stop, r + ng*q)
        for j in range(nchunks):
            chunks[j] = 0
        for i in range(q):
            crossing[i] = 0
        # Scan 2. Append in arrival order and count the crossing group directly.
        for value in x:
            z = value % n
            if r <= z < edge:
                j, i = divmod(z-r, q)
                u = start[j] + seen[j]//q
                chunks[u] = inc[chunks[u]*q+i]
                seen[j] += 1
            elif edge <= z < min(stop, edge+q):
                i = z-edge
                crossing[i] = min(crossing[i]+1, B+1)
        skip = edge
        while skip < min(stop, edge+q) and used + crossing[skip-edge] <= B:
            used += crossing[skip-edge]
            skip += 1
        overflow = skip < stop
        assert not overflow or (skip < edge+q and used+crossing[skip-edge] > B)
        # Merge complete groups. Each bin's representation costs one plus its count.
        nseg = 0
        for j in range(ng):
            assert seen[j] == mass[j]
            for i in range(q):
                tmp[i] = 0
            for u in range(start[j], start[j]+(mass[j]+q-1)//q):
                for i in range(q):
                    tmp[i] += get[chunks[u]*q+i]
            segbase[j] = nseg
            mask = i = 0
            while i < q:
                mask |= 1 << i
                if tmp[i]+1 > q:
                    segments[nseg] = tag | tmp[i]
                    i += 1
                else:
                    code = length = 0
                    while i < q and length + tmp[i] + 1 <= q:
                        code |= ((1 << tmp[i])-1) << length
                        length += tmp[i]+1
                        i += 1
                    segments[nseg] = code
                nseg += 1
            starts[j] = mask
        # Scan 3. Every requested complement belongs to exactly one round.
        freq = requests = 0
        for value in x:
            z = value % n
            want = (target-z) % n
            if overflow:
                freq += int(z == skip)
                requests += int(want == skip)
            if r <= want < edge:
                j, i = divmod(want-r, q)
                addr = starts[j]*q+i
                code = segments[segbase[j]+offset[addr]]
                val = (code ^ tag) if code & tag else get[code*q+local[addr]]
                answer = (answer + val) % n
            elif edge <= want < skip:
                answer = (answer + crossing[want-edge]) % n
        answer = (answer + freq * requests) % n
        r = skip + int(overflow)
    assert rounds <= 2*((n+B-1)//B)
    return answer, 3*rounds, allocated


def truth(x):
    n = len(x)
    return sum((a+b+x[-1]) % n == 0 for a in x for b in x) % n


def test():
    exhaustive = cases = 0
    for n in range(1, 7):
        for x in product(range(n), repeat=n):
            expected = truth(x)
            for S in {(2*n-1).bit_length(), n}:
                assert packed(x, S)[0] == expected
                cases += 1
            exhaustive += 1
    print("PASS", exhaustive, "exhaustive arrays,", cases, "budget instances")
    rng = Random(1313)
    tested = 0
    for n in (9, 17, 45, 91, 137, 222):
        for s in {(2*n-1).bit_length(), n, max((2*n-1).bit_length(), n//2)}:
            for q in (1, 2, 4, 5):
                if q > s:
                    continue
                for a in ([0]*n, [n-1]*n, list(range(n)), [0]*(n//2)+[n-2]*(n-n//2),
                          [rng.randrange(-n, n) for _ in range(n)],
                          [rng.choice([0, 1, 2, 5, 9]) for _ in range(n)]):
                    assert packed(a, s, test_q=q)[0] == truth(a)
                    tested += 1
    print("PASS", tested, "multiple-bin, overflow and final-group tests")
    checks = 0
    for n in range(3, 13):
        k = (n-1)//2
        for a, b in product(range(1 << k), repeat=2):
            x = [i+1 if (a >> i) & 1 else 0 for i in range(k)]
            x += [n-i-1 if (b >> i) & 1 else 0 for i in range(k)]
            x += [0]*(n-2*k)
            assert (truth(x)-x.count(0)**2) % n == 2*(a & b).bit_count()
            checks += 1
    print("PASS", checks, "inner-product reductions including even moduli")


if __name__ == "__main__":
    test()
