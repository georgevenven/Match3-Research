"""Pure-Python fixed-point integer simulation of the position-free, any-modulus
standard softmax sweep for 3-sum modulo M (index reuse allowed).

State per row i: (x_i, y_i, flag_i), initialized to (x_i, -1, 0) with 0 <= x_i < M.
Over N+1 parallel rounds, three standard stabilized-softmax heads run:
  1. Pivot head: logit -lam * c_j (c_j = x_j if x_j > y_j else M), value c_j,
     rounded to the next smallest unused residue (or sentinel M).
  2. Copy head: logit -lam * (x_i - x_j)^2, values (x_j, y_j, flag_j),
     rounded to preserve (x_i, y_i, flag_i) across tied duplicates.
  3. Membership head: z_i = (-x_i - y_i) % M, logit -lam * (z_i - x_j)^2,
     values (x_j, x_j^2). Tests m2 - 2*z_i*m1 + z_i^2 < 1/2 when 0 <= y_i < M
     and ORs the result with the copied flag.
"""

from __future__ import annotations

from collections.abc import Sequence
from decimal import Decimal, ROUND_HALF_EVEN, localcontext
import random


def round_div(num: int, den: int) -> int:
    """Nearest integer to num / den (round half to even), pure integer."""
    if den <= 0:
        raise ValueError("denominator must be positive")
    neg = num < 0
    a = -num if neg else num
    q, r = divmod(a, den)
    twice_r = r * 2
    if twice_r > den or (twice_r == den and (q & 1)):
        q += 1
    return -q if neg else q


def sweep_params(n: int, modulus: int) -> tuple[int, int, int]:
    """Return (L, lam, frac_bits) with L = (N*M + 2).bit_length(), lam = frac_bits = 32*L."""
    L = (n * modulus + 2).bit_length()
    return L, 32 * L, 32 * L


def make_exp_table(lam: int, frac_bits: int) -> tuple[int, int]:
    """Tabulate round(exp(-lam * k) * 2^frac_bits) for k = 0, 1 via Decimal.exp.

    For lam = frac_bits = 32*L (L >= 2), exp(-lam) * 2^frac_bits = (2/e)^(32*L)
    < 2^(-14*L) < 1/2, so k = 1 rounds to 0; by strict monotonicity of exp(-lam*k),
    every k >= 2 lies in (0, exp(-lam) * 2^frac_bits) and also rounds to 0.
    """
    scale = 1 << frac_bits
    with localcontext() as ctx:
        ctx.prec = frac_bits // 3 + 64
        ctx.rounding = ROUND_HALF_EVEN
        dec_scale = Decimal(scale)
        t0 = int((Decimal(0).exp() * dec_scale).to_integral_value())
        t1 = int((Decimal(-lam).exp() * dec_scale).to_integral_value())
    assert t0 == scale and t1 == 0, f"unexpected exp table {(t0, t1)}"
    return (t0, t1)


def softmax_weights(
    logits: Sequence[int],
    lam: int,
    scale: int,
    exp_table: tuple[int, int],
) -> list[int]:
    """Stabilized base-e softmax in fixed point (scale = 2^frac_bits).

    Subtracts max logit, looks up exp(-lam * k), and normalizes ties to fixed point.
    """
    s_max = max(logits)
    unnorm: list[int] = []
    for s in logits:
        k, rem = divmod(s_max - s, lam)
        assert rem == 0
        unnorm.append(exp_table[k] if k < len(exp_table) else 0)
    total = sum(unnorm)
    assert total > 0
    return [round_div(w * scale, total) for w in unnorm]


def sweep(
    xs: Sequence[int],
    modulus: int,
    *,
    verify_invariants: bool = False,
) -> list[int]:
    """Run N+1 parallel softmax rounds and return 0/1 3-sum (reuse) flags."""
    if modulus <= 0:
        raise ValueError("modulus must be positive")
    vals = tuple(xs)
    for x in vals:
        if not (0 <= x < modulus):
            raise ValueError(f"residue {x} out of range [0, {modulus})")
    n = len(vals)
    if n == 0:
        return []

    _, lam, frac_bits = sweep_params(n, modulus)
    scale = 1 << frac_bits
    half_scale = scale >> 1
    exp_table = make_exp_table(lam, frac_bits)

    rows: list[tuple[int, int, int]] = [(x, -1, 0) for x in vals]

    for _ in range(n + 1):
        # Head 1 (query-independent): next smallest unused residue, or sentinel M.
        cs = [x_j if x_j > y_j else modulus for x_j, y_j, _ in rows]
        w1 = softmax_weights([-lam * c for c in cs], lam, scale, exp_table)
        y_next = round_div(sum(w * c for w, c in zip(w1, cs)), scale)

        next_rows: list[tuple[int, int, int]] = []
        for x_i, y_i, flag_i in rows:
            # Head 2: copy (x_i, y_i, flag_i) via squared-distance attention on x.
            logits2 = [-lam * (x_i - x_j) ** 2 for x_j, _, _ in rows]
            w2 = softmax_weights(logits2, lam, scale, exp_table)
            x_copy = round_div(sum(w * r[0] for w, r in zip(w2, rows)), scale)
            y_copy = round_div(sum(w * r[1] for w, r in zip(w2, rows)), scale)
            flag_copy = round_div(sum(w * r[2] for w, r in zip(w2, rows)), scale)

            # Head 3: membership test for z_i = (-x_i - y_i) % M using moments (x, x^2).
            z_i = (-x_i - y_i) % modulus
            logits3 = [-lam * (z_i - x_j) ** 2 for x_j, _, _ in rows]
            w3 = softmax_weights(logits3, lam, scale, exp_table)
            m1_fp = sum(w * r[0] for w, r in zip(w3, rows))
            m2_fp = sum(w * (r[0] * r[0]) for w, r in zip(w3, rows))

            z_copy = (-x_copy - y_copy) % modulus
            diff_fp = m2_fp - 2 * z_copy * m1_fp + z_copy * z_copy * scale
            hit = 1 if (0 <= y_copy < modulus and diff_fp < half_scale) else 0

            if verify_invariants:
                assert (x_copy, y_copy, flag_copy) == (x_i, y_i, flag_i)
                d_min = min((z_i - r[0]) ** 2 for r in rows)
                assert abs(diff_fp - d_min * scale) * 2 <= n * modulus * modulus
                assert (diff_fp < half_scale) == (d_min == 0)

            next_rows.append((x_copy, y_next, flag_copy | hit))

        rows = next_rows

    if verify_invariants:
        assert all(y == modulus for _, y, _ in rows)

    return [flag for _, _, flag in rows]


def _oracle_flags(xs: Sequence[int], modulus: int) -> list[int]:
    try:
        from . import match3_oracle
    except ImportError:
        import sys
        from pathlib import Path

        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import match3_oracle
    return [int(c > 0) for c in match3_oracle.counts(xs, modulus, distinct=False)]


def run_tests() -> None:
    """Verify sweep() against match3_oracle on adversarial, edge, and large-M cases."""
    try:
        from . import match3_oracle
    except ImportError:
        import sys
        from pathlib import Path

        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import match3_oracle

    def check(xs: Sequence[int], modulus: int, label: str = "") -> None:
        got = sweep(xs, modulus, verify_invariants=True)
        exp = _oracle_flags(xs, modulus)
        assert got == exp, f"mismatch [{label}] xs={xs} M={modulus}: got={got} exp={exp}"

    # 1. All 18 oracle cases (and reversed permutations for position-freedom).
    oracle_cases = list(match3_oracle.cases())
    for idx, (xs, mod) in enumerate(oracle_cases):
        check(xs, mod, f"oracle#{idx}")
        check(tuple(reversed(xs)), mod, f"oracle#{idx}-rev")

    # 2. Modulo-M indexing, duplicates, wraparound, and equidistant ties (2..5-way).
    edge_cases: list[tuple[tuple[int, ...], int, str]] = [
        ((), 5, "empty"),
        ((0,), 1, "n1-m1"),
        ((0,), 7, "n1-zero"),
        ((1,), 3, "n1-3torsion"),
        ((1,), 4, "n1-nomatch"),
        ((0, 0, 0, 0), 1, "m1-dups"),
        ((0, 1, 0, 1, 1), 2, "m2-dups"),
        ((1, 1, 1, 1, 1), 3, "m3-all-same-hit"),
        ((1, 1, 1, 1, 1), 4, "m4-all-same-miss"),
        ((0, 1, 2, 2, 1, 0), 3, "m-lt-n"),
        ((1, 3, 5), 8, "tie-2way-miss"),
        ((1, 1, 3, 5), 8, "tie-3way-asym-miss"),
        ((1, 1, 1, 3, 5), 8, "tie-4way-asym-miss"),
        ((1, 1, 1, 1, 3, 5), 8, "tie-5way-asym-miss"),
        ((1, 1, 2, 3, 5), 8, "tie-resolved-hit"),
        ((0, 0, 2, 9, 9), 10, "wrap-tie-and-2M"),
        ((100, 100, 102, 1000003 - 201), 1000003, "largeM-3way-tie"),
    ]
    for xs, mod, label in edge_cases:
        check(xs, mod, label)

    # 3. Deterministic random tests: small/medium M, duplicates, and large M incl N^4.
    rng = random.Random(20261213)
    rand_count = 0

    # Small/medium moduli including M < N and forced duplicate pools.
    for trial in range(25):
        n = rng.randint(2, 12)
        mod = rng.choice([2, 3, max(2, n // 2), n, n + 1, 2 * n + 3, 5 * n])
        pool = [rng.randrange(mod) for _ in range(rng.randint(1, min(n, mod)))]
        xs = tuple(rng.choice(pool) for _ in range(n))
        check(xs, mod, f"rand-small#{trial}")
        rand_count += 1

    # Large moduli including M = N^4, N^4 +- 1, and 10^9 + 7 (pure random + planted).
    large_specs = [
        (4, 4**4),
        (6, 6**4),
        (8, 8**4 + 1),
        (10, 10**4),
        (12, 12**4 - 1),
        (15, 15**4),
        (18, 18**4),
        (10, 10**9 + 7),
        (12, 10**12 + 39),
    ]
    for idx, (n, mod) in enumerate(large_specs):
        # Pure random
        xs = tuple(rng.randrange(mod) for _ in range(n))
        check(xs, mod, f"large-rand#{idx}")
        rand_count += 1

        # Planted reuse hit + duplicate + near-miss equidistant tie (z-1, z-1, z+1)
        base = [rng.randrange(mod) for _ in range(n)]
        a, b = base[0], base[1]
        base[2] = (-a - b) % mod  # planted triple (may wrap once or twice)
        base[3] = a  # duplicate residue
        if n >= 7:
            z_miss = (-base[4] - base[5]) % mod
            if 1 <= z_miss <= mod - 2:
                base[6] = z_miss - 1
                if n >= 9:
                    base[7] = z_miss - 1
                    base[8] = z_miss + 1
        rng.shuffle(base)
        check(tuple(base), mod, f"large-planted#{idx}")
        rand_count += 1

    # Verify permutation invariance explicitly on a shuffled large-M instance.
    xs0 = tuple(rng.randrange(12**4) for _ in range(12))
    perm = list(range(12))
    rng.shuffle(perm)
    xs1 = tuple(xs0[i] for i in perm)
    f0 = sweep(xs0, 12**4, verify_invariants=True)
    f1 = sweep(xs1, 12**4, verify_invariants=True)
    assert f1 == [f0[i] for i in perm]

    print(
        f"OK: verified {len(oracle_cases)} oracle cases (+reversed), "
        f"{len(edge_cases)} edge cases, and {rand_count} deterministic random/large-M cases."
    )


if __name__ == "__main__":
    run_tests()
