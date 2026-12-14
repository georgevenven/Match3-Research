"""Independent certified-floor end-to-end check of the Lean Network formulas.

Mirrors the exact floor-rounding grid `Grid.q R t = floor(t * S) / S` with
`R = 2^L`, `S = 2^(192*L)`, `K = 48*L`, and `M = 2*N` across `Grid.lean`,
`PhaseBounds.lean`, `PhaseKernel.lean`, `FixedScores.lean`, `FullHead.lean`,
`FixedHeads.lean`, `FixedRow.lean`, `FixedMatch.lean`, and `Network.lean`.

Uses `python-flint==0.9.0` (Arb/Acb) for certified unique integer floors of all
non-integer constants (phase weights and `exp` evaluated directly at the
quantized dot score) and exact Python integer `//` (floor division) for all
grid arithmetic. Run with:

    python3 -B check_floor.py
"""

from __future__ import annotations

from decimal import Decimal, localcontext
import itertools
import math
from pathlib import Path
import sys
import time

try:
    from flint import acb, arb, ctx, fmpz
except ImportError as exc:  # pragma: no cover
    raise SystemExit(
        "python-flint==0.9.0 is required (run with: python3 -B check_floor.py)."
    ) from exc

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import match3_oracle


def certified_floor(x: arb, label: str) -> int:
    """Return the certified unique integer floor of finite Arb ball `x`."""
    if not isinstance(x, arb) or not x.is_finite():
        raise AssertionError(f"{label}: non-finite Arb ball {x}")
    n = x.floor().unique_fmpz()
    if n is None:
        raise ValueError(f"{label}: non-unique floor for ball {x}")
    if not (arb(n) <= x and x < arb(n + 1)):
        raise AssertionError(f"{label}: floor inequality failed for n={n}, x={x}")
    return int(n)


def format_ratio(num: int, den: int) -> str:
    with localcontext() as dctx:
        dctx.prec = max(60, len(str(den)) + 20)
        val = Decimal(num) / Decimal(den)
    return f"{val:.6e}"


def binary_phase_sum(L: int, M: int, a: int, b: int) -> int:
    """Exact `BinaryPhase.binaryPhaseSum L M a b`."""
    total = 0
    for t in range(L):
        if (a >> t) & 1:
            total += ((1 << t) * b) % M
    return total


class LeanFloorNetwork:
    """Exact integer-scaled mirror of `Network.compute` with certified floors."""

    def __init__(self, N: int, M: int) -> None:
        if N < 2 or M != 2 * N:
            raise ValueError(f"Expected N >= 2 and M = 2*N, got N={N}, M={M}")
        self.N = N
        self.M = M
        self.C = 2
        self.L = max(2, (M - 1).bit_length())  # ceil(log2 M) == FixedMatch.bits N
        self.K = 48 * self.L
        self.S = 1 << (192 * self.L)

        # Balanced.halves: left = Iio (N / 2), right = complement
        mid = N // 2
        self.left = tuple(range(mid))
        self.right = tuple(range(mid, N))
        self.left_set = frozenset(self.left)
        self.right_set = frozenset(self.right)
        assert len(self.left) >= 1 and len(self.right) >= 1
        assert N <= 3 * len(self.left) and N <= 3 * len(self.right)

        # Verify q(0) = 0, q(1) = 1, and Network.keep indicator floor(S*exp(-192*L)) = 0
        self._verify_exact_grid_identities()

        # Precompute certified floors of PhaseKernel.weight(L, h) * S
        self.weights, self.weight_prec = self._compute_certified_weights()

        # Exact integer slopes: floor(-h * S / (4 * L * M))
        den = 4 * self.L * self.M
        self.slopes = [(-h * self.S) // den for h in range(self.K + 1)]

        # Precompute exact binary_phase_sum(L, M, a, b) table for 0 <= a, b < M
        self._bps = [
            [binary_phase_sum(self.L, self.M, a, b) for b in range(self.M)]
            for a in range(self.M)
        ]

        # Memoized certified floors of S * exp(score_int / S) for visited scores
        self._exp_cache: dict[int, int] = {0: self.S}
        self.exp_certified_count = 0
        self.exp_max_prec = 0

    def _verify_exact_grid_identities(self) -> None:
        prev = ctx.prec
        try:
            ctx.prec = 400 * self.L + 128
            S_arb = arb(fmpz(self.S))
            assert S_arb.is_exact()
            # q(0) = 0 and q(1) = 1 exactly
            q0 = certified_floor(arb(fmpz(0)) * S_arb, f"L={self.L} q(0)")
            q1 = certified_floor(arb(fmpz(1)) * S_arb, f"L={self.L} q(1)")
            assert q0 == 0 and q1 == self.S
            # Grid.q_exp_indicator off-diagonal d=1: floor(S * exp(-192*L)) = 0
            keep_off = certified_floor(
                arb(fmpz(-192 * self.L)).exp() * S_arb,
                f"L={self.L} keep off-diagonal",
            )
            assert keep_off == 0
        finally:
            ctx.prec = prev

    def _compute_certified_weights(self) -> tuple[list[tuple[int, int]], int]:
        """Certified unique floors of `S * PhaseKernel.weight L h` via PhaseBounds."""
        prev = ctx.prec
        prec = 1200 * self.L + 256
        try:
            for _ in range(5):
                ctx.prec = prec
                S_arb = arb(fmpz(self.S))
                assert S_arb.is_exact(), f"S not exact at prec={prec}"

                w = acb(arb(fmpz(0)), arb(fmpz(8 * self.L)) * arb.pi())
                coeffs = [acb(fmpz(1))]
                for k in range(self.K):
                    coeffs.append(coeffs[-1] * (arb(fmpz(k)) + w) / arb(fmpz(k + 1)))

                out: list[tuple[int, int]] = []
                try:
                    for h in range(self.K + 1):
                        total = acb(fmpz(0))
                        for k in range(h, self.K + 1):
                            total += arb(fmpz(math.comb(k, h))) * coeffs[k]
                        mon = -total if (h & 1) else total
                        wr = certified_floor(mon.real * S_arb, f"L={self.L} w[{h}].re")
                        wi = certified_floor(mon.imag * S_arb, f"L={self.L} w[{h}].im")
                        out.append((wr, wi))
                    return out, prec
                except ValueError:
                    prec *= 2
            raise AssertionError(f"L={self.L}: failed to certify unique weight floors")
        finally:
            ctx.prec = prev

    def mass_int(self, score_int: int) -> int:
        """Certified `floor(S * exp(score_int / S))` for quantized score <= 0."""
        cached = self._exp_cache.get(score_int)
        if cached is not None:
            return cached
        assert score_int < 0, f"Expected nonpositive quantized score, got {score_int}"

        prev = ctx.prec
        prec = 400 * self.L + 128
        try:
            for _ in range(5):
                ctx.prec = prec
                num_arb = arb(fmpz(score_int))
                S_arb = arb(fmpz(self.S))
                assert num_arb.is_exact() and S_arb.is_exact()
                val = (num_arb / S_arb).exp() * S_arb
                try:
                    n = certified_floor(val, f"L={self.L} exp({score_int}/S)")
                    assert 0 <= n <= self.S
                    self._exp_cache[score_int] = n
                    self.exp_certified_count += 1
                    if prec > self.exp_max_prec:
                        self.exp_max_prec = prec
                    return n
                except ValueError:
                    prec *= 2
            raise AssertionError(f"L={self.L}: failed to certify exp floor for {score_int}")
        finally:
            ctx.prec = prev

    def head_int(self, p_int: list[int], v_int: list[int]) -> int:
        """Value-aggregation part of `FullHead.head` for precomputed softmax `p_int`."""
        S = self.S
        return sum((p * v) // S for p, v in zip(p_int, v_int))

    def pair_int(
        self,
        g_indices: tuple[int, ...],
        b_card: int,
        h: int,
        bps_vec: list[int],
        v_re: list[int],
        v_im: list[int],
    ) -> tuple[int, int]:
        """Exact mirror of `Network.pair` using `FullHead.head` and recovery floor."""
        S = self.S
        slope = self.slopes[h]
        exp_cache = self._exp_cache

        # Active half uses quantized dot score; complementary half has logit 0 -> e = S
        e_act = [
            exp_cache[score]
            if (score := slope * bps_vec[j]) in exp_cache
            else self.mass_int(score)
            for j in g_indices
        ]
        Z_int = sum(e_act) + b_card * S

        # Complementary zero-logit indicator head: v = 0 on g, 1 (encoded S) on r
        p_comp = (S * S) // Z_int
        z_int = b_card * p_comp
        assert z_int > 0

        # Active half heads for real and imaginary value coordinates
        y_re = 0
        y_im = 0
        for j, e_j in zip(g_indices, e_act):
            p_j = (e_j * S) // Z_int
            y_re += (p_j * v_re[j]) // S
            y_im += (p_j * v_im[j]) // S

        # Recovered grid value u = floor(b * y * S / z)
        u_re = (b_card * y_re * S) // z_int
        u_im = (b_card * y_im * S) // z_int
        return u_re, u_im

    def bank_int(
        self,
        a: int,
        b_vec: list[int],
        v_re: list[int],
        v_im: list[int],
    ) -> tuple[int, int]:
        """Exact mirror of `Network.bank` / `FixedRow.run`: truncate complex sum ONCE."""
        acc_re = 0
        acc_im = 0
        left = self.left
        right = self.right
        n_left = len(left)
        n_right = len(right)
        bps_row = self._bps[a]
        bps_vec = [bps_row[b] for b in b_vec]

        for h in range(self.K + 1):
            lr_re, lr_im = self.pair_int(left, n_right, h, bps_vec, v_re, v_im)
            rl_re, rl_im = self.pair_int(right, n_left, h, bps_vec, v_re, v_im)
            m_re = lr_re + rl_re
            m_im = lr_im + rl_im
            wr, wi = self.weights[h]
            acc_re += wr * m_re - wi * m_im
            acc_im += wr * m_im + wi * m_re

        return acc_re // self.S, acc_im // self.S

    def compute(self, x: tuple[int, ...]) -> list[tuple[int, int]]:
        """Exact mirror of `Network.compute (halves hn) L 2 x i` for all `i`."""
        assert len(x) == self.N
        assert all(0 <= xi < self.M for xi in x)
        x_list = list(x)
        S = self.S
        ones_re = [S] * self.N
        zeros_im = [0] * self.N

        # Stage 1 + pointwise square + truncate (`Network.middle`)
        mid_re: list[list[int]] = []
        mid_im: list[list[int]] = []
        for c in range(self.C):
            col_re: list[int] = []
            col_im: list[int] = []
            for p in range(self.N):
                r = p + c * self.N
                if r < self.M:
                    sr, si = self.bank_int(r, x_list, ones_re, zeros_im)
                    col_re.append((sr * sr - si * si) // S)
                    col_im.append((2 * sr * si) // S)
                else:
                    col_re.append(0)
                    col_im.append(0)
            mid_re.append(col_re)
            mid_im.append(col_im)

        # Stage 2 + sum channels + final floor division by M (`Network.compute`)
        b_cols = [[(p + c * self.N) % self.M for p in range(self.N)] for c in range(self.C)]
        out: list[tuple[int, int]] = []
        for i in range(self.N):
            a = x_list[i]
            sum_re = 0
            sum_im = 0
            for c in range(self.C):
                or_re, or_im = self.bank_int(a, b_cols[c], mid_re[c], mid_im[c])
                sum_re += or_re
                sum_im += or_im
            out.append((sum_re // self.M, sum_im // self.M))
        return out


_NETWORK_CACHE: dict[tuple[int, int], LeanFloorNetwork] = {}


def get_network(N: int, M: int) -> LeanFloorNetwork:
    """Return a cached `LeanFloorNetwork` for `(N, M)`, constructing it once."""
    key = (N, M)
    net = _NETWORK_CACHE.get(key)
    if net is None:
        net = LeanFloorNetwork(N, M)
        _NETWORK_CACHE[key] = net
    return net


def nearest_int_from_grid(val_int: int, S: int) -> int:
    """Round `val_int / S` to the nearest integer (valid when distance < 1/2)."""
    return (2 * val_int + S) // (2 * S)


def main() -> int:
    t0 = time.perf_counter()

    suites: list[tuple[str, int, int, list[tuple[int, ...]]]] = [
        (
            "exhaustive_N2_M4",
            2,
            4,
            list(itertools.product(range(4), repeat=2)),
        ),
        (
            "exhaustive_N3_M6",
            3,
            6,
            list(itertools.product(range(6), repeat=3)),
        ),
        (
            "multisets_N4_M8",
            4,
            8,
            list(itertools.combinations_with_replacement(range(8), 4)),
        ),
        (
            "target_N5_M10",
            5,
            10,
            [
                (2, 3, 5, 1, 9),
            ],
        ),
    ]

    total_cases = 0
    total_entries = 0
    global_max_num = -1
    global_max_scale = 1
    global_max_meta: tuple[str, tuple[int, ...], int, int, int] | None = None

    lines: list[str] = []
    lines.append("Lean floor-rounding certified end-to-end check (check_floor.py)")
    lines.append("===============================================================")

    suite_summaries: list[str] = []
    cert_summaries: list[str] = []
    seen_sizes: set[tuple[int, int]] = set()

    for suite_name, N, M, inputs in suites:
        ts = time.perf_counter()
        net = get_network(N, M)
        S = net.S
        s_entries = 0
        s_max_num = -1
        s_detail_examples: list[str] = []

        for xs in inputs:
            expected = match3_oracle.counts(xs, M, distinct=False)
            raw = net.compute(xs)
            recovered = [nearest_int_from_grid(re_i, S) for re_i, _ in raw]
            decisions = [2 * re_i > S for re_i, _ in raw]
            exp_decisions = [c > 0 for c in expected]

            if recovered != expected:
                raise AssertionError(
                    f"[{suite_name}] count mismatch for xs={xs} M={M}: "
                    f"got={recovered}, exp={expected}"
                )
            if decisions != exp_decisions:
                raise AssertionError(
                    f"[{suite_name}] decision mismatch for xs={xs} M={M}: "
                    f"got={decisions}, exp={exp_decisions}"
                )

            for idx, ((re_i, im_i), cnt) in enumerate(zip(raw, expected)):
                l1_num = abs(re_i - cnt * S) + abs(im_i)
                if not (2 * l1_num < S):
                    raise AssertionError(
                        f"[{suite_name}] residual >= 1/2 for xs={xs} M={M} i={idx}: "
                        f"l1_num={l1_num}, S={S}"
                    )
                if l1_num > s_max_num:
                    s_max_num = l1_num
                if l1_num * global_max_scale > global_max_num * S:
                    global_max_num = l1_num
                    global_max_scale = S
                    global_max_meta = (suite_name, xs, M, idx, net.L)
                s_entries += 1

            if len(inputs) == 1:
                s_detail_examples.append(f"    xs={list(xs)} -> counts={recovered} (decisions={decisions})")

        dt = time.perf_counter() - ts
        total_cases += len(inputs)
        total_entries += s_entries
        if (N, M) not in seen_sizes:
            seen_sizes.add((N, M))
            cert_summaries.append(
                f"- N={N}, M={M}, L={net.L}, K={net.K}, S=2^{192 * net.L}: "
                f"q(0)=0 & q(1)=1 exact; {net.K + 1} weights certified unique (prec={net.weight_prec}b); "
                f"{net.exp_certified_count} distinct nonzero exp scores certified unique (max_prec={net.exp_max_prec}b)"
            )
        suite_summaries.append(
            f"- {suite_name}: {len(inputs)} {'case' if len(inputs) == 1 else 'cases'}, {s_entries} entries, "
            f"max_L1={format_ratio(s_max_num, S)} (bits={s_max_num.bit_length()}/{192 * net.L}), {dt:.2f}s"
        )
        suite_summaries.extend(s_detail_examples)

    elapsed = time.perf_counter() - t0
    assert global_max_meta is not None
    m_suite, m_xs, m_M, m_idx, m_L = global_max_meta

    lines.append("Status: PASS")
    lines.append(f"Total cases: {total_cases}")
    lines.append(f"Total output entries checked: {total_entries}")
    lines.append("Convention: Lean Grid.q floor rounding, reuse=True (match3_oracle distinct=False)")
    lines.append("Checks: exact count match, Network.match3 threshold (re > 1/2 <=> count > 0), 2*(|re - c*S| + |im|) < S")
    lines.append("")
    lines.append("Certified constants & exponentials:")
    lines.extend(cert_summaries)
    lines.append("")
    lines.append("Suites:")
    lines.extend(suite_summaries)
    lines.append("")
    lines.append("Largest raw residual L1:")
    lines.append(f"  approx: {format_ratio(global_max_num, global_max_scale)}")
    lines.append(f"  numerator_bits: {global_max_num.bit_length()} / {192 * m_L} (L={m_L})")
    lines.append(f"  integer_bound_check: 2*num < S -> {2 * global_max_num < global_max_scale}")
    lines.append(f"  location: suite={m_suite}, xs={list(m_xs)}, M={m_M}, index={m_idx}")
    lines.append(f"Elapsed: {elapsed:.2f}s")

    report = "\n".join(lines) + "\n"
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
