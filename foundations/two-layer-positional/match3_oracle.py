"""Exact O(N^3) oracle and adversarial test cases for 3-sum modulo M.

Zero-based residues: all inputs in ``cases()`` satisfy ``0 <= x < modulus``.
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence


def counts(xs: Sequence[int], modulus: int, distinct: bool = False) -> list[int]:
    """Return, for each index i, the count of ordered pairs (j, k) with
    ``(xs[i] + xs[j] + xs[k]) % modulus == 0``.

    When ``distinct`` is True, require i, j, k to be pairwise different;
    otherwise indices may be reused.
    """
    if modulus <= 0:
        raise ValueError("modulus must be positive")
    vals = tuple(xs)
    n = len(vals)
    out = [0] * n
    for i in range(n):
        xi = vals[i]
        total = 0
        for j in range(n):
            if distinct and j == i:
                continue
            xij = xi + vals[j]
            for k in range(n):
                if distinct and (k == i or k == j):
                    continue
                if (xij + vals[k]) % modulus == 0:
                    total += 1
        out[i] = total
    return out


_CASES: tuple[tuple[tuple[int, ...], int], ...] = (
    # N=2 edge cases (M=N+1 prime, M=3N composite 3-torsion + double wraparound)
    ((0, 1), 3),
    ((2, 4), 6),
    # N=3: all-zero duplicate extreme, single wraparound, reuse-only near-zero
    ((0, 0, 0), 4),
    ((1, 2, 2), 5),
    ((1, 2, 3), 9),
    # N=4: duplicate M-1 no-match, near-zero no-match, half-modulus + extremes
    ((4, 4, 4, 4), 5),
    ((1, 1, 2, 2), 7),
    ((0, 6, 6, 11), 12),
    # N=5: duplicate extremes + 1 wraparound, pure double-wraparound (sum = 2M)
    ((0, 0, 5, 5, 1), 6),
    ((7, 7, 8, 8, 9), 11),
    # N=6: 3-torsion subgroup (0, M, 2M), near-zero paired with near-M (prime)
    ((0, 3, 6, 3, 6, 0), 9),
    ((1, 2, 3, 14, 15, 16), 17),
    # N=7..13: tight composite M=N+1, larger near-zero no-match, mixed 3-torsion,
    # dense prime with extreme M-1, sparse asymmetric prime
    ((0, 1, 2, 3, 4, 5, 6), 8),
    ((1, 1, 1, 2, 2, 3, 3, 4), 13),
    ((0, 1, 5, 5, 10, 10, 14, 14, 14), 15),
    ((0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12), 13),
    ((1, 2, 4, 7, 11, 13, 16, 18, 21, 25, 27, 28, 28), 29),
    # N=17, M=3N=51: max size, duplicate extremes, near-zero, 3-torsion, wraparound
    ((0, 0, 1, 2, 16, 17, 17, 18, 25, 26, 33, 34, 34, 49, 50, 50, 50), 51),
)


def cases() -> Iterator[tuple[tuple[int, ...], int]]:
    """Yield 18 designed (tuple_of_xs, modulus) adversarial test cases."""
    yield from _CASES


def _self_test() -> None:
    hand_checked: tuple[tuple[tuple[int, ...], int, list[int], list[int]], ...] = (
        ((0, 1), 3, [1, 1], [0, 0]),
        ((2, 4), 6, [1, 1], [0, 0]),
        ((0, 0, 0), 4, [9, 9, 9], [2, 2, 2]),
        ((1, 2, 2), 5, [4, 4, 4], [2, 2, 2]),
        ((1, 2, 3), 9, [0, 0, 1], [0, 0, 0]),
        ((4, 4, 4, 4), 5, [0, 0, 0, 0], [0, 0, 0, 0]),
        ((1, 1, 2, 2), 7, [0, 0, 0, 0], [0, 0, 0, 0]),
        ((0, 6, 6, 11), 12, [5, 4, 4, 0], [2, 2, 2, 0]),
        ((0, 0, 5, 5, 1), 6, [8, 8, 4, 4, 8], [4, 4, 4, 4, 8]),
        ((7, 7, 8, 8, 9), 11, [8, 8, 4, 4, 0], [4, 4, 2, 2, 0]),
    )
    for xs, mod, exp_reuse, exp_distinct in hand_checked:
        got_reuse = counts(xs, mod, distinct=False)
        got_distinct = counts(xs, mod, distinct=True)
        assert got_reuse == exp_reuse, (xs, mod, False, got_reuse, exp_reuse)
        assert got_distinct == exp_distinct, (xs, mod, True, got_distinct, exp_distinct)

    all_cases = list(cases())
    assert len(all_cases) == 18
    for xs, mod in all_cases:
        n = len(xs)
        assert isinstance(xs, tuple) and 2 <= n <= 17
        assert n + 1 <= mod <= 3 * n
        assert all(0 <= x < mod for x in xs)

        reuse = counts(xs, mod, distinct=False)
        dist = counts(xs, mod, distinct=True)
        assert sum(dist) % 6 == 0
        for i, xi in enumerate(xs):
            assert dist[i] % 2 == 0 and 0 <= dist[i] <= reuse[i]
            # Exact inclusion-exclusion relation between reuse and distinct modes
            dup_i = sum(1 for k in range(n) if k != i and (2 * xi + xs[k]) % mod == 0)
            dup_jk = sum(1 for j in range(n) if j != i and (xi + 2 * xs[j]) % mod == 0)
            self_hit = 1 if (3 * xi) % mod == 0 else 0
            assert reuse[i] - dist[i] == 2 * dup_i + dup_jk + self_hit
            for j, xj in enumerate(xs):
                if xi == xj:
                    assert reuse[i] == reuse[j] and dist[i] == dist[j]


if __name__ == "__main__":
    _self_test()
    print(f"OK: verified 10 hand-calculated examples and {len(_CASES)} cases.")
