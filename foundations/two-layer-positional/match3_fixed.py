"""Two rounds of real, bidirectional softmax for modular Match3.

This is an arithmetic reference, not a training recipe. Online numbers are
signed fixed point integers (one unit = 2**(-192*L)). The complex notation in
the note is implemented by pairs of real coordinates. No FFT or trigonometric
oracle is used at inference. Only public model constants use Decimal.

In each round the program executes heads in a loop to save RAM. There is
no data dependence between heads in the same round. A row readout sees
only its own head outputs. No helper tokens or intermediate position pairs.
"""
from __future__ import annotations
from decimal import Decimal, localcontext
from functools import lru_cache
from math import comb
from typing import NamedTuple, Sequence


def nearest(a: int, b: int) -> int:
    """Round a/b to the nearest integer, ties upward (b positive)."""
    return (2 * a + b) // (2 * b)


def pi_decimal() -> Decimal:
    """Machin's formula with guard digits supplied by the caller."""
    def atan_inv(q: int) -> Decimal:
        z = Decimal(1) / q
        s, j = z, 1
        while True:
            z /= -(q * q)
            j += 2
            t = s + z / j
            if t == s:
                return t
            s = t
    return 16 * atan_inv(5) - 4 * atan_inv(239)


@lru_cache(maxsize=20)
def parameters(L: int) -> tuple[tuple[int, int], ...]:
    """Precompute the complex coefficient pair for each head, then quantize."""
    K, S = 48 * L, 1 << (192 * L)
    with localcontext() as ctx:
        ctx.prec = (360 * L * 302) // 1000 + 48
        freq = 8 * pi_decimal() * L
        a, b = Decimal(1), Decimal(0)
        base = [(a, b)]
        for k in range(K):
            a, b = (k*a - freq*b) / (k+1), (k*b + freq*a) / (k+1)
            base.append((a, b))
        result = []
        for h in range(K + 1):
            re = im = Decimal(0)
            for k in range(h, K + 1):
                choose = comb(k, h)
                re += choose * base[k][0]
                im += choose * base[k][1]
            signed_scale = -S if h % 2 else S
            result.append((round(re * signed_scale), round(im * signed_scale)))
    assert all(max(abs(a), abs(b)) < (1 << (384 * L - 1)) for a, b in result)
    return tuple(result)


@lru_cache(maxsize=8)
def exponential_table(L: int, M: int) -> tuple[tuple[int, ...], ...]:
    """Tabulate exp of each possible quantized score for small test sizes.

    A dot product has form T*round(-h/(4LM)), 0 <= T <= LM. The fixed-point
    multiply recurrence contributes <= (2*T+1)/S absolute error. This cache
    is a simulator optimization. Any one exponential can be evaluated on
    demand, e.g. by repeated squaring in O(log(LM)) multiplications.
    """
    S = 1 << (192 * L)
    with localcontext() as ctx:
        ctx.prec = (192 * L * 302) // 1000 + 40
        table = []
        for h in range(48 * L + 1):
            slope = nearest(-h * S, 4 * L * M)
            factor = round((Decimal(slope) / S).exp() * S)
            vals = [S]
            for _ in range(L * M):
                vals.append(nearest(vals[-1] * factor, S))
            table.append(tuple(vals))
    return tuple(table)


class Result(NamedTuple):
    counts: tuple[int, ...]
    raw: tuple[tuple[int, int], ...]
    scale: int


class Model:
    def __init__(self, n: int, modulus: int):
        if n < 2 or not n < modulus:
            raise ValueError("Require 2 <= n < modulus.")
        self.n = n
        self.m = modulus
        self.L = max(2, (modulus-1).bit_length())
        self.S = 1 << (192 * self.L)
        self.params = parameters(self.L)
        self.exps = exponential_table(self.L, self.m)
        self.channels = (modulus+n-1) // n
        # Each group uses its complement as zero-score reference positions.
        self.groups = (range(n//2), range(n//2, n))
        self.round_guard = 1 << (384 * self.L - 1)

    def _copy(self, data: Sequence[tuple[int, ...]]) -> list[tuple[int, ...]]:
        """An identity head with score -192*L*Hamming(i,j), rounded weights."""
        with localcontext() as ctx:
            ctx.prec = 40 + (192 * self.L * 302) // 1000
            keep = [round(Decimal(-192 * self.L * d).exp() * self.S)
                    for d in range(self.L + 1)]
        assert keep[0] == self.S and not any(keep[1:])
        rows = []
        for i in range(self.n):
            vals = [keep[(i ^ j).bit_count()] for j in range(self.n)]
            rows.append(tuple(nearest(sum(w * t for w, t in zip(vals, col)), sum(vals))
                              for col in zip(*data)))
        return rows

    def _transform(self, query: int, keys: Sequence[int],
                   values: Sequence[tuple[int, int]]) -> tuple[int, int]:
        """One query row for one frequency channel. Return an unnormalized sum.

        The h-th score uses the bits of the query and the reduced doubles
        of each key. The three value coordinates are a reference flag and
        two components of a signed complex number, with disjoint output
        coordinates for different heads.
        """
        n, m, S = self.n, self.m, self.S
        bits = [t for t in range(self.L) if (query >> t) & 1]
        dot = [sum((key << t) % m for t in bits) for key in keys]
        re = im = 0
        for table, (c, d) in zip(self.exps, self.params):
            ur = ui = 0
            for group in self.groups:
                b = n - len(group)
                raw = [table[dot[j]] for j in group]
                Z = b * S + sum(raw)
                ref = b * nearest(S*S, Z)
                assert 4*ref >= S
                r = t = 0
                for j, e in zip(group, raw):
                    prob = nearest(e * S, Z)
                    u, v = values[j]
                    r += nearest(u * prob, S)
                    t += nearest(v * prob, S)
                # Only the local per-head outputs ref, r, t are used below.
                ur += nearest(b*r*S, ref)
                ui += nearest(b*t*S, ref)
            re += nearest(c*ur, S) - nearest(d*ui, S)
            im += nearest(c*ui, S) + nearest(d*ur, S)
            assert abs(re) < self.round_guard and abs(im) < self.round_guard
        return re, im

    def forward(self, xs: Sequence[int], distinct: bool = False) -> Result:
        n, m, S = self.n, self.m, self.S
        if len(xs) != n:
            raise ValueError("The length must match the model.")
        xs = tuple(x % m for x in xs)
        unit = [(S, 0)] * n
        # First attention: public position p hosts p, p+n, p+2n, ...
        # Extra heads for the optional distinct-index convention.
        kept = self._copy([(i, x) for i, x in enumerate(xs)])
        layer1 = []
        for p in range(n):
            row = []
            for c in range(self.channels):
                r = p + c*n
                if r >= m:
                    row.append(((0, 0), (0, 0)))
                    continue
                F = self._transform(r, xs, unit)
                F2 = self._transform(2*r % m, xs, unit) if distinct else (0, 0)
                row.append((F, F2))
            layer1.append(row)
        # Pointwise map between the two layers, square each complex result.
        rows = []
        for (p, x), data in zip(kept, layer1):
            row = []
            for c, ((a, b), (u, v)) in enumerate(data):
                r = p + c*n
                sq = (nearest(a*a, S) - nearest(b*b, S) - u,
                      2*nearest(a*b, S) - v)
                row.append((r % m, sq, (a, b)))
            rows.append(row)
        # Second attention: all channels apply in parallel with query x_i.
        # Invalid slots have zero values. No direct access to a remote sum.
        answers = []
        for _, x in self._copy(kept):
            re = im = 0
            for channel in zip(*rows):
                keys, squares, Fs = zip(*channel)
                a, b = self._transform(x, keys, squares)
                re += a
                im += b
                if distinct:
                    a, b = self._transform(2*x % m, keys, Fs)
                    re -= 2*a
                    im -= 2*b
            correction = 2*S if distinct and 3*x % m == 0 else 0
            answers.append((nearest(re, m) + correction, nearest(im, m)))
        return Result(tuple(nearest(a, S) for a, _ in answers), tuple(answers), S)


if __name__ == "__main__":
    sample = (2, 3, 5, 1, 9)
    model = Model(len(sample), 10)
    for strict in (False, True):
        out = model.forward(sample, distinct=strict)
        print("distinct =", strict, "counts =", out.counts,
              "Match3 =", tuple(int(n > 0) for n in out.counts))
