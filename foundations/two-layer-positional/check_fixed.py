"""Reproducible verification harness for match3_fixed.py against match3_oracle.py."""

from __future__ import annotations

from decimal import Decimal, localcontext
import itertools
from pathlib import Path
import random
import sys
import time

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import match3_fixed
import match3_oracle

SEED = 20261213


def deterministic_random_cases(seed: int = SEED) -> list[tuple[tuple[int, ...], int]]:
    rng = random.Random(seed)
    specs = (
        (2, 4), (2, 5),
        (3, 5), (3, 7),
        (4, 5), (4, 9),
        (5, 6), (5, 11),
        (6, 7), (6, 13),
        (7, 8), (7, 15),
        (8, 9), (8, 12), (8, 17), (8, 24),
    )
    return [(tuple(rng.randrange(m) for _ in range(n)), m) for n, m in specs]


def format_ratio(num: int, den: int) -> str:
    with localcontext() as ctx:
        ctx.prec = max(60, len(str(den)) + 20)
        val = Decimal(num) / Decimal(den)
    return f"{val:.6e}"


def main() -> int:
    t0 = time.perf_counter()
    suites: list[tuple[str, list[tuple[tuple[int, ...], int]]]] = [
        ("oracle_cases", list(match3_oracle.cases())),
        ("exhaustive_n2_m3", [(xs, 3) for xs in itertools.product(range(3), repeat=2)]),
        ("exhaustive_n3_m4", [(xs, 4) for xs in itertools.product(range(4), repeat=3)]),
        (f"random_n_le_8_seed_{SEED}", deterministic_random_cases(SEED)),
    ]

    models: dict[tuple[int, int], match3_fixed.Model] = {}
    total_inputs = 0
    total_runs = 0
    total_entries = 0

    max_num = -1
    max_scale = 1
    max_meta: tuple[str, tuple[int, ...], int, bool, int, int] | None = None

    suite_lines: list[str] = []

    for suite_name, items in suites:
        ts = time.perf_counter()
        s_runs = 0
        s_entries = 0
        s_max_num = -1
        s_max_scale = 1
        s_max_L = 0

        for xs, modulus in items:
            key = (len(xs), modulus)
            model = models.get(key)
            if model is None:
                model = match3_fixed.Model(len(xs), modulus)
                models[key] = model

            for distinct in (False, True):
                exp = tuple(match3_oracle.counts(xs, modulus, distinct=distinct))
                res = model.forward(xs, distinct=distinct)
                if res.counts != exp:
                    raise AssertionError(
                        f"Count mismatch [{suite_name}] xs={xs} M={modulus} "
                        f"distinct={distinct}: got={res.counts} exp={exp}"
                    )
                if len(res.raw) != len(exp):
                    raise AssertionError(
                        f"Raw length mismatch [{suite_name}] xs={xs} M={modulus} "
                        f"distinct={distinct}: got={len(res.raw)} exp={len(exp)}"
                    )

                scale = res.scale
                for idx, ((ra, rb), target) in enumerate(zip(res.raw, exp)):
                    l1_num = abs(ra - target * scale) + abs(rb)
                    if not (2 * l1_num < scale):
                        raise AssertionError(
                            f"Raw residual L1 >= 1/2 [{suite_name}] xs={xs} M={modulus} "
                            f"distinct={distinct} i={idx}: l1_num={l1_num} scale={scale}"
                        )
                    if l1_num * s_max_scale > s_max_num * scale:
                        s_max_num, s_max_scale, s_max_L = l1_num, scale, model.L
                    if l1_num * max_scale > max_num * scale:
                        max_num, max_scale = l1_num, scale
                        max_meta = (suite_name, xs, modulus, distinct, idx, model.L)
                    s_entries += 1

                s_runs += 1

        dt = time.perf_counter() - ts
        total_inputs += len(items)
        total_runs += s_runs
        total_entries += s_entries
        suite_lines.append(
            f"- {suite_name}: {len(items)} inputs, {s_runs} runs, {s_entries} entries, "
            f"max_L1={format_ratio(s_max_num, s_max_scale)} "
            f"(bits={s_max_num.bit_length()}/{192 * s_max_L}, L={s_max_L}), {dt:.2f}s"
        )

    elapsed = time.perf_counter() - t0
    assert max_meta is not None
    m_suite, m_xs, m_mod, m_dist, m_idx, m_L = max_meta

    print("match3_fixed verification summary")
    print("================================")
    print("Status: PASS")
    print(f"Total inputs: {total_inputs}")
    print(f"Total convention runs (distinct=False,True): {total_runs}")
    print(f"Total output entries checked: {total_entries}")
    print("Checks per run: exact count equality; integer numerator test 2 * (|re - c*S| + |im|) < S")
    print("Suites:")
    for line in suite_lines:
        print(line)
    print("Largest raw residual L1:")
    print(f"  approx: {format_ratio(max_num, max_scale)}")
    print(f"  exact_num: {max_num}")
    print(f"  exact_scale: 2^{192 * m_L} (L={m_L})")
    print(f"  numerator_bits: {max_num.bit_length()} / {192 * m_L}")
    print(f"  integer_bound_check: 2*num < scale -> {2 * max_num < max_scale}")
    print(
        f"  location: suite={m_suite}, xs={m_xs}, M={m_mod}, "
        f"distinct={m_dist}, index={m_idx}"
    )
    print(f"Elapsed: {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
