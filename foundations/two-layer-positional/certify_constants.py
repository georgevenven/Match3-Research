"""Independent ball-arithmetic certification of match3_fixed.py constants.

Uses python-flint (Arb/Acb) finite ball arithmetic to rigorously certify:
1. Public complex head coefficients `parameters(L)` for L = 2..6 against the
   mathematical definition a_h = (-1)^h * sum_{k=h..48L} comb(k, h) * c(k),
   c(0) = 1, c(k+1) = c(k) * (k + 8*pi*L*i) / (k + 1), proving every real and
   imaginary component differs by at most 1 fixed grid tick (1/S, S = 2^(192L)).
2. Exponential tables `exponential_table(L, M)` for all (L, M) sizes covered by
   `check_fixed.py`:
   - exact slope rounding and nonpositivity,
   - base factor (column T=1) within 1 fixed grid tick of S * exp(slope / S),
   - exact fixed-point multiply recurrence and nonnegativity (0 <= val <= S) for
     all T in 0..L*M,
   - direct arb.exp certification of every table entry at precision 400*L + 128
     bits against both quantized score T*slope/S (bound <= 2*T + 1 ticks) and
     exact score -T*h/(4*L*M) (bound <= 3*T ticks).

All acceptance decisions use rigorous finite Arb ball inequalities and exact
integers only (never Python float). Uncertain or non-finite balls fail loudly.
"""

from __future__ import annotations

import argparse
import math
from pathlib import Path
import sys
from typing import Any

try:
    import flint
    from flint import acb, arb, ctx, fmpz
except ImportError as exc:  # pragma: no cover - optional dependency guard
    raise SystemExit(
        "python-flint is required for certify_constants.py "
        "(run with python3 -B certify_constants.py after installing python-flint==0.9.0)."
    ) from exc

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import check_fixed
import match3_fixed
import match3_oracle


def certify_abs_le(diff: arb, bound: arb, label: str) -> arb:
    """Certify that every value x in finite ball `diff` satisfies |x| <= bound.

    Reliably raises AssertionError on NaN, infinite midpoint/radius, or any
    uncertain overlap with +/-bound. Never uses Python float.
    """
    if not isinstance(diff, arb) or not isinstance(bound, arb):
        raise TypeError(f"{label}: expected arb inputs")
    if not diff.is_finite():
        raise AssertionError(f"{label}: non-finite difference ball {diff}")
    if not bound.is_finite():
        raise AssertionError(f"{label}: non-finite bound ball {bound}")
    if not (bound >= arb(0)):
        raise AssertionError(f"{label}: bound is not provably nonnegative: {bound}")
    # In Arb/python-flint, `<=` and `>=` return True iff the relation holds for
    # ALL points in the intervals (returning False on overlap/uncertainty/NaN).
    if not ((diff >= -bound) and (diff <= bound)):
        raise AssertionError(
            f"{label}: failed to prove |diff| <= {bound}; "
            f"diff={diff}, abs_upper={diff.abs_upper()}"
        )
    upper = diff.abs_upper()
    if not upper.is_finite() or not (upper <= bound):
        raise AssertionError(
            f"{label}: abs_upper not provably finite and <= {bound}; upper={upper}"
        )
    return upper


def _self_test_ball_guard() -> None:
    """Verify that certify_abs_le reliably fails on uncertainty and non-finite balls."""
    prev_prec = ctx.prec
    try:
        ctx.prec = 128
        one = arb(fmpz(1))
        zero = arb(fmpz(0))

        # Must accept provably enclosed finite balls.
        certify_abs_le(zero, zero, "self-test exact zero")
        certify_abs_le(arb(fmpz(1), fmpz(1)) / arb(fmpz(4)), one, "self-test interior")

        # Must reject NaN, infinities, infinite radius, overlap, and out-of-bounds.
        reject_cases = [
            ("nan", arb.nan(), one),
            ("pos_inf", arb.pos_inf(), one),
            ("neg_inf", arb.neg_inf(), one),
            ("inf_rad", arb(fmpz(0), arb.pos_inf()), one),
            ("overlap_upper", arb(fmpz(9), fmpz(2)) / arb(fmpz(10)), one),
            ("overlap_lower", arb(fmpz(-9), fmpz(2)) / arb(fmpz(10)), one),
            ("out_of_bounds_neg", arb(fmpz(-2)), one),
            ("uncertain_zero", arb(fmpz(0), one / arb(fmpz(1 << 100))), zero),
        ]
        for name, bad_diff, bound in reject_cases:
            try:
                certify_abs_le(bad_diff, bound, f"self-test {name}")
            except AssertionError:
                continue
            raise RuntimeError(f"Ball guard self-test failed to reject {name}")
    finally:
        ctx.prec = prev_prec


def collect_check_fixed_lm_pairs() -> list[tuple[int, int]]:
    """Collect all distinct (L, M) pairs exercised by check_fixed.py."""
    moduli: set[int] = {3, 4}  # exhaustive_n2_m3, exhaustive_n3_m4
    for _, modulus in match3_oracle.cases():
        moduli.add(modulus)
    for _, modulus in check_fixed.deterministic_random_cases(check_fixed.SEED):
        moduli.add(modulus)
    return sorted((max(2, (m - 1).bit_length()), m) for m in moduli)


def certify_parameters(L: int) -> dict[str, Any]:
    """Certify match3_fixed.parameters(L) within 1 fixed grid tick of exact a_h."""
    K = 48 * L
    S = 1 << (192 * L)
    round_guard = 1 << (384 * L - 1)
    prec = 1200 * L + 256

    prev_prec = ctx.prec
    try:
        ctx.prec = prec
        S_arb = arb(fmpz(S))
        if not S_arb.is_exact():
            raise AssertionError(f"L={L}: S_arb is not exact at prec={prec}")

        pi = arb.pi()
        w = acb(arb(fmpz(0)), arb(fmpz(8 * L)) * pi)
        if not w.is_finite():
            raise AssertionError(f"L={L}: non-finite w={w}")

        c = [acb(fmpz(1))]
        for k in range(K):
            nxt = c[-1] * (arb(fmpz(k)) + w) / arb(fmpz(k + 1))
            if not nxt.is_finite():
                raise AssertionError(f"L={L}: non-finite c[{k + 1}]")
            c.append(nxt)

        params = match3_fixed.parameters(L)
        if len(params) != K + 1:
            raise AssertionError(f"L={L}: expected {K + 1} params, got {len(params)}")

        one = arb(fmpz(1))
        max_err = arb(fmpz(0))
        max_rad = arb(fmpz(0))

        for h in range(K + 1):
            total = acb(fmpz(0))
            for k in range(h, K + 1):
                total += arb(fmpz(math.comb(k, h))) * c[k]
            a_h = -total if (h % 2 == 1) else total
            if not a_h.is_finite():
                raise AssertionError(f"L={L}, h={h}: non-finite a_h")

            p_re, p_im = params[h]
            if not (isinstance(p_re, int) and isinstance(p_im, int)):
                raise AssertionError(f"L={L}, h={h}: non-integer parameter pair")
            if not (max(abs(p_re), abs(p_im)) < round_guard):
                raise AssertionError(f"L={L}, h={h}: exceeds round_guard")

            p_re_arb = arb(fmpz(p_re))
            p_im_arb = arb(fmpz(p_im))
            if not (p_re_arb.is_exact() and p_im_arb.is_exact()):
                raise AssertionError(f"L={L}, h={h}: integer parameter not exact in arb")

            diff_re = p_re_arb - a_h.real * S_arb
            diff_im = p_im_arb - a_h.imag * S_arb

            up_re = certify_abs_le(diff_re, one, f"parameters(L={L}) h={h} re")
            up_im = certify_abs_le(diff_im, one, f"parameters(L={L}) h={h} im")

            max_err = max_err.max(up_re).max(up_im)
            max_rad = max_rad.max(diff_re.rad()).max(diff_im.rad())

        return {
            "L": L,
            "K": K,
            "heads": K + 1,
            "prec_bits": prec,
            "max_err_ticks": max_err.upper(),
            "max_rad_ticks": max_rad.upper(),
        }
    finally:
        ctx.prec = prev_prec


def certify_exponential_table(
    L: int, M: int, check_all_entries: bool = True
) -> dict[str, Any]:
    """Certify match3_fixed.exponential_table(L, M) base factors, recurrence, and entries."""
    K = 48 * L
    D = L * M
    S = 1 << (192 * L)
    prec = 400 * L + 128

    prev_prec = ctx.prec
    try:
        ctx.prec = prec
        S_arb = arb(fmpz(S))
        if not S_arb.is_exact():
            raise AssertionError(f"L={L}, M={M}: S_arb not exact at prec={prec}")

        table = match3_fixed.exponential_table(L, M)
        if len(table) != K + 1:
            raise AssertionError(f"L={L}, M={M}: expected {K + 1} rows, got {len(table)}")

        one = arb(fmpz(1))
        denom_arb = arb(fmpz(4 * L * M))
        max_factor_err = arb(fmpz(0))
        max_factor_rad = arb(fmpz(0))
        max_q_per_T = arb(fmpz(0))
        max_ex_per_T = arb(fmpz(0))
        max_entry_rad = arb(fmpz(0))
        entries_checked = 0

        for h, row in enumerate(table):
            if len(row) != D + 1:
                raise AssertionError(
                    f"L={L}, M={M}, h={h}: expected {D + 1} cols, got {len(row)}"
                )
            if row[0] != S:
                raise AssertionError(f"L={L}, M={M}, h={h}: row[0] != S")

            slope = match3_fixed.nearest(-h * S, 4 * L * M)
            if slope > 0:
                raise AssertionError(f"L={L}, M={M}, h={h}: slope > 0 ({slope})")
            # Exact integer proof that |slope/S - (-h/(4LM))| <= 1/(2S).
            if abs(4 * L * M * slope + h * S) > 2 * L * M:
                raise AssertionError(f"L={L}, M={M}, h={h}: slope rounding violation")

            factor = row[1]
            if not isinstance(factor, int) or not (0 <= factor <= S):
                raise AssertionError(f"L={L}, M={M}, h={h}: invalid base factor {factor}")
            factor_arb = arb(fmpz(factor))
            if not factor_arb.is_exact():
                raise AssertionError(f"L={L}, M={M}, h={h}: factor_arb not exact")

            exp_sHat = (arb(fmpz(slope)) / S_arb).exp() * S_arb
            diff_factor = factor_arb - exp_sHat
            up_factor = certify_abs_le(
                diff_factor, one, f"exp_table(L={L}, M={M}) h={h} T=1 factor"
            )
            max_factor_err = max_factor_err.max(up_factor)
            max_factor_rad = max_factor_rad.max(diff_factor.rad())

            for T, val in enumerate(row):
                if not isinstance(val, int) or not (0 <= val <= S):
                    raise AssertionError(
                        f"L={L}, M={M}, h={h}, T={T}: value out of [0, S]: {val}"
                    )
                if T > 0:
                    expected_rec = match3_fixed.nearest(row[T - 1] * factor, S)
                    if val != expected_rec:
                        raise AssertionError(
                            f"L={L}, M={M}, h={h}, T={T}: recurrence mismatch"
                        )
                    if val > row[T - 1]:
                        raise AssertionError(
                            f"L={L}, M={M}, h={h}, T={T}: non-monotone row entry"
                        )

                if check_all_entries:
                    val_arb = arb(fmpz(val))
                    if not val_arb.is_exact():
                        raise AssertionError(
                            f"L={L}, M={M}, h={h}, T={T}: val_arb not exact"
                        )

                    # Direct arb.exp against quantized score T * slope / S
                    exp_q = (arb(fmpz(T * slope)) / S_arb).exp() * S_arb
                    diff_q = val_arb - exp_q
                    bound_q = arb(fmpz(2 * T + 1))
                    up_q = certify_abs_le(
                        diff_q, bound_q, f"exp_table(L={L}, M={M}) h={h} T={T} quantized"
                    )

                    # Direct arb.exp against exact unquantized score -T * h / (4*L*M)
                    exp_ex = (arb(fmpz(-T * h)) / denom_arb).exp() * S_arb
                    diff_ex = val_arb - exp_ex
                    bound_ex = arb(fmpz(3 * T))
                    up_ex = certify_abs_le(
                        diff_ex, bound_ex, f"exp_table(L={L}, M={M}) h={h} T={T} exact"
                    )

                    if T > 0:
                        T_arb = arb(fmpz(T))
                        max_q_per_T = max_q_per_T.max(up_q / T_arb)
                        max_ex_per_T = max_ex_per_T.max(up_ex / T_arb)
                    max_entry_rad = max_entry_rad.max(diff_q.rad()).max(diff_ex.rad())
                    entries_checked += 1

        return {
            "L": L,
            "M": M,
            "rows": K + 1,
            "cols": D + 1,
            "entries": (K + 1) * (D + 1),
            "direct_entries_checked": entries_checked,
            "prec_bits": prec,
            "max_factor_err_ticks": max_factor_err.upper(),
            "max_factor_rad_ticks": max_factor_rad.upper(),
            "max_q_per_T_ticks": max_q_per_T.upper(),
            "max_ex_per_T_ticks": max_ex_per_T.upper(),
            "max_entry_rad_ticks": max_entry_rad.upper(),
        }
    finally:
        ctx.prec = prev_prec


def format_report(
    param_results: list[dict[str, Any]],
    exp_results: list[dict[str, Any]],
    check_all_entries: bool,
) -> str:
    """Format a deterministic human-readable certification summary."""
    total_heads = sum(r["heads"] for r in param_results)
    total_tables = len(exp_results)
    total_base_factors = sum(r["rows"] for r in exp_results)
    total_entries = sum(r["entries"] for r in exp_results)
    total_direct = sum(r["direct_entries_checked"] for r in exp_results)

    lines = [
        "match3_fixed constants ball-arithmetic certification",
        "====================================================",
        "Status: PASS",
        f"Backend: python-flint {flint.__version__} (Arb/Acb finite ball arithmetic)",
        "Acceptance rule: rigorous finite arb inequalities only (no float acceptance; fails on uncertainty/non-finite)",
        "Ball guard self-test: PASS (rejects NaN, inf, infinite radius, overlap, out-of-bounds)",
        "",
        "1. Public head coefficients parameters(L) for L = 2..6 (bound: <= 1 tick = 2^(-192*L)):",
        f"   Total head pairs certified: {total_heads} ({2 * total_heads} real/imag components)",
    ]
    for r in param_results:
        lines.append(
            f"   - L={r['L']}: heads={r['heads']:3d}, prec={r['prec_bits']}b, "
            f"max_|err|<={r['max_err_ticks'].str(6)} ticks, "
            f"max_rad<={r['max_rad_ticks'].str(4)} ticks"
        )

    lines.extend(
        [
            "",
            "2. Exponential tables exponential_table(L, M) for all check_fixed.py sizes:",
            f"   Tables certified: {total_tables} (base factors: {total_base_factors}, "
            f"recurrence/range entries: {total_entries}, direct arb.exp entries: {total_direct})",
            "   Checks: slope rounding & slope<=0; 0<=val<=S & monotone; exact nearest recurrence;",
            "           T=1 factor |factor - S*exp(slope/S)| <= 1 tick;",
            (
                "           all entries direct arb.exp at 400*L+128b: "
                "|val - S*exp(T*slope/S)| <= 2*T+1 ticks and |val - S*exp(-T*h/(4*L*M))| <= 3*T ticks."
                if check_all_entries
                else "           direct arb.exp per-entry check skipped by CLI flag."
            ),
        ]
    )
    for r in exp_results:
        if check_all_entries:
            lines.append(
                f"   - (L={r['L']}, M={r['M']:2d}): {r['rows']:3d}x{r['cols']:3d} ({r['entries']:5d} entries), "
                f"prec={r['prec_bits']}b, "
                f"T=1_err<={r['max_factor_err_ticks'].str(5)}, "
                f"max_q/T<={r['max_q_per_T_ticks'].str(5)}, "
                f"max_ex/T<={r['max_ex_per_T_ticks'].str(5)}, "
                f"rad<={r['max_entry_rad_ticks'].str(4)}"
            )
        else:
            lines.append(
                f"   - (L={r['L']}, M={r['M']:2d}): {r['rows']:3d}x{r['cols']:3d} ({r['entries']:5d} entries), "
                f"prec={r['prec_bits']}b, "
                f"T=1_err<={r['max_factor_err_ticks'].str(5)}, "
                f"rad<={r['max_factor_rad_ticks'].str(4)}"
            )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Certify match3_fixed.py public coefficients and exponential tables via python-flint."
    )
    parser.add_argument(
        "--skip-direct-entries",
        action="store_true",
        help="Skip direct arb.exp checks on T > 1 entries (still certifies T=1 factor and recurrence).",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Optional path to write the certification report.",
    )
    args = parser.parse_args(argv)

    _self_test_ball_guard()

    param_results = [certify_parameters(L) for L in range(2, 7)]

    lm_pairs = collect_check_fixed_lm_pairs()
    for L, M in lm_pairs:
        if not (2 <= L <= 6):
            raise AssertionError(f"Unexpected check_fixed size (L={L}, M={M}) outside L=2..6")

    check_all = not args.skip_direct_entries
    exp_results = [
        certify_exponential_table(L, M, check_all_entries=check_all)
        for L, M in lm_pairs
    ]

    report = format_report(param_results, exp_results, check_all_entries=check_all)
    if args.output is not None:
        args.output.write_text(report, encoding="utf-8")
    sys.stdout.write(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
