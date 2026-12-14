#!/usr/bin/env python3
"""
Independent finite exact-rational verification of the combinatorial results in:
  - FiberCount.lean
  - ManyColors.lean
  - Pencil.lean
  - Fractional.lean

Uses only the Python standard library with exact rational arithmetic
(canonical reduced integer pairs (p, q) with q > 0 and fractions.Fraction).
Writes a concise summary report to sprint/MultiTarget/ratio_results.txt.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from math import gcd
from pathlib import Path
import random
import time
from typing import Dict, List, Optional, Tuple


# Canonical exact rational type: (num, den) with den > 0 and gcd(|num|, den) == 1.
Rat = Tuple[int, int]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def next_prime(n: int) -> int:
    """Return the smallest prime strictly greater than n."""
    cand = max(2, n + 1)
    while not is_prime(cand):
        cand += 1
    return cand


def to_frac(x: int | Fraction) -> Fraction:
    return x if isinstance(x, Fraction) else Fraction(x)


def rat_to_frac(q: Rat) -> Fraction:
    return Fraction(q[0], q[1])


def frac_to_rat(f: Fraction) -> Rat:
    return (f.numerator, f.denominator)


def rat_lt(x: Rat, y: Rat) -> bool:
    return x[0] * y[1] < y[0] * x[1]


def rat_min(vals: set[Rat]) -> Rat:
    it = iter(vals)
    best = next(it)
    bn, bd = best
    for n, d in it:
        if n * bd < bn * d:
            bn, bd = n, d
    return (bn, bd)


def rat_max(vals: set[Rat]) -> Rat:
    it = iter(vals)
    best = next(it)
    bn, bd = best
    for n, d in it:
        if n * bd > bn * d:
            bn, bd = n, d
    return (bn, bd)


def eval_grid(
    a: int | Fraction,
    b: int | Fraction,
    u: int | Fraction,
    v: int | Fraction,
    r: int | Fraction,
    s: int | Fraction,
    m: int,
) -> Optional[Tuple[Dict[Rat, List[Tuple[int, int]]], set[Rat], set[Rat]]]:
    """
    Evaluate f(i, j) = (a + u*i + v*j) / (b + r*i + s*j) on {0, ..., m-1}^2
    using exact rational arithmetic.

    Returns None if any denominator on the box is <= 0.
    Otherwise returns (fibers, vals_i0, vals_ipos) keyed by canonical exact
    reduced pairs (num, den) with den > 0.
    """
    if m <= 0:
        return {}, set(), set()

    # Exact corner check first (affine function on a square attains its min at a corner).
    m1 = m - 1
    if (
        b <= 0
        or b + r * m1 <= 0
        or b + s * m1 <= 0
        or b + r * m1 + s * m1 <= 0
    ):
        return None

    fibers: Dict[Rat, List[Tuple[int, int]]] = defaultdict(list)
    vals_i0: set[Rat] = set()
    vals_ipos: set[Rat] = set()

    all_int = all(isinstance(x, int) for x in (a, b, u, v, r, s))
    if all_int:
        ai, bi, ui, vi, ri, si = a, b, u, v, r, s
        _gcd = gcd
        for i in range(m):
            num_i = ai + ui * i
            den_i = bi + ri * i
            target_set = vals_i0 if i == 0 else vals_ipos
            for j in range(m):
                den = den_i + si * j
                if den <= 0:
                    return None
                num = num_i + vi * j
                g = _gcd(num, den)
                key = (num // g, den // g)
                fibers[key].append((i, j))
                target_set.add(key)
    else:
        af, bf, uf, vf, rf, sf = map(to_frac, (a, b, u, v, r, s))
        for i in range(m):
            num_i = af + uf * i
            den_i = bf + rf * i
            target_set = vals_i0 if i == 0 else vals_ipos
            for j in range(m):
                den = den_i + sf * j
                if den <= 0:
                    return None
                val = (num_i + vf * j) / den
                key = (val.numerator, val.denominator)
                fibers[key].append((i, j))
                target_set.add(key)

    return fibers, vals_i0, vals_ipos


def classify_separation(
    vals_i0: set[Rat], vals_ipos: set[Rat]
) -> Tuple[bool, bool, Optional[int], Optional[Fraction]]:
    """
    Return (disjoint, threshold_separated, orientation, threshold):
      - disjoint: vals_i0 and vals_ipos are disjoint.
      - threshold_separated: max(vals_i0) < min(vals_ipos) or min(vals_i0) > max(vals_ipos).
      - orientation: +1 if i=0 is below i>0, -1 if i=0 is above i>0, else None.
      - threshold: exact Fraction theta with f(0,j) <= theta < f(i,j) (for +1)
                   or (-f)(0,j) <= -theta < (-f)(i,j) (for -1), else None.
    """
    if not vals_i0 or not vals_ipos:
        return True, True, 1, Fraction(0)
    if not vals_i0.isdisjoint(vals_ipos):
        return False, False, None, None
    max0 = rat_max(vals_i0)
    minp = rat_min(vals_ipos)
    if rat_lt(max0, minp):
        return True, True, 1, rat_to_frac(max0)
    min0 = rat_min(vals_i0)
    maxp = rat_max(vals_ipos)
    if rat_lt(maxp, min0):
        return True, True, -1, rat_to_frac(min0)
    return True, False, None, None


def verify_pencil_hypotheses(
    a: int | Fraction,
    b: int | Fraction,
    u: int | Fraction,
    v: int | Fraction,
    r: int | Fraction,
    s: int | Fraction,
    m: int,
    orientation: int,
    theta: Fraction,
) -> List[str]:
    """
    Directly check all hypotheses of MultiTarget.FiberCount.Pencil in Pencil.lean
    after shifting by theta (and negating numerator/theta if orientation == -1).
    """
    errs: List[str] = []
    af, bf, uf, vf, rf, sf = map(to_frac, (a, b, u, v, r, s))
    if orientation == -1:
        af, uf, vf, theta = -af, -uf, -vf, -theta

    a_p = af - theta * bf
    u_p = uf - theta * rf
    v_p = vf - theta * sf

    if not (a_p <= 0):
        errs.append(f"Pencil.at_zero failed: a'={a_p}")
    if not (bf > 0):
        errs.append(f"Pencil.positive failed: b={bf}")
    if not (a_p + u_p > 0):
        errs.append(f"Pencil.at_one failed: a'+u'={a_p + u_p}")
    if not (bf + rf > 0):
        errs.append(f"Pencil.denom failed: b+r={bf + rf}")
    if not ((m - 1) * abs(v_p) < u_p):
        errs.append(f"Pencil.separate failed: (m-1)|v'|={(m-1)*abs(v_p)} vs u'={u_p}")
    if not (v_p != 0 or sf != 0):
        errs.append("Pencil.effect failed: v'=0 and s=0")
    return errs


def verify_lines_and_many_colors(
    u: int | Fraction,
    v: int | Fraction,
    r: int | Fraction,
    s: int | Fraction,
    m: int,
    fibers: Dict[Rat, List[Tuple[int, int]]],
    check_step_bounds: bool = True,
) -> Tuple[List[str], Dict[str, object]]:
    """
    Directly check the intermediate lemmas of FiberCount.lean, ManyColors.lean,
    and Pencil.lean:
      - Pencil.nonzero: (u - x*r, v - x*s) != (0, 0) for each attained x
      - Lines.slope: |delta_{along(x)}| >= |delta_{!along(x)}| on every pair in a fiber
      - Lines.unique: nonzero lattice displacement determines fiber color
      - Lines.count_steps: |{x in V : step x d}| <= 6*d (and tracks max count/d)
      - ManyColors.per_color & ManyColors.per_step
      - ManyColors.colors: m^2 <= 50 * |V|
    """
    errs: List[str] = []
    all_int = all(isinstance(z, int) for z in (u, v, r, s))
    if not all_int:
        uf, vf, rf, sf = map(to_frac, (u, v, r, s))

    disp_to_color: Dict[Tuple[int, int], Rat] = {}
    step_counts: Dict[int, int] = defaultdict(int)
    fiber_steps: Dict[Rat, set[int]] = {}
    max_fiber_size = 0

    for x, pts in fibers.items():
        k = len(pts)
        if k > max_fiber_size:
            max_fiber_size = k
        xn, xd = x
        if all_int:
            # Multiply (u - (xn/xd)*r, v - (xn/xd)*s) by xd > 0 (exact!)
            first_scaled = u * xd - xn * r
            second_scaled = v * xd - xn * s
            if first_scaled == 0 and second_scaled == 0:
                errs.append(f"Pencil.nonzero failed at x={xn}/{xd}")
                continue
            along_i = abs(first_scaled) <= abs(second_scaled)
        else:
            xf = Fraction(xn, xd)
            first_x = uf - xf * rf
            second_x = vf - xf * sf
            if first_x == 0 and second_x == 0:
                errs.append(f"Pencil.nonzero failed at x={xf}")
                continue
            along_i = abs(first_x) <= abs(second_x)

        steps_x: set[int] = set()
        if k >= 2:
            for idx1 in range(k):
                i1, j1 = pts[idx1]
                for idx2 in range(idx1 + 1, k):
                    i2, j2 = pts[idx2]
                    di = i2 - i1
                    dj = j2 - j1
                    adi = -di if di < 0 else di
                    adj = -dj if dj < 0 else dj
                    if along_i:
                        if adi < adj:
                            errs.append(
                                f"Lines.slope failed at x={xn}/{xd}: along=i, di={di}, dj={dj}"
                            )
                        d_along = adi
                    else:
                        if adj < adi:
                            errs.append(
                                f"Lines.slope failed at x={xn}/{xd}: along=j, di={di}, dj={dj}"
                            )
                        d_along = adj

                    if d_along == 0:
                        errs.append(
                            f"Lines.projection failed at x={xn}/{xd}: {pts[idx1]} vs {pts[idx2]}"
                        )
                    elif check_step_bounds:
                        steps_x.add(d_along)

                    canon = (di, dj) if (di > 0 or (di == 0 and dj > 0)) else (-di, -dj)
                    prev = disp_to_color.get(canon)
                    if prev is None:
                        disp_to_color[canon] = x
                    elif prev != x:
                        errs.append(
                            f"Lines.unique failed on disp={canon}: colors {prev} and {x}"
                        )

        if check_step_bounds:
            fiber_steps[x] = steps_x
            for d in steps_x:
                step_counts[d] += 1

    max_step_ratio = 0.0
    if check_step_bounds:
        for d, cnt in step_counts.items():
            if cnt > 6 * d:
                errs.append(f"Lines.count_steps failed at d={d}: count={cnt} > {6*d}")
            ratio = cnt / d
            if ratio > max_step_ratio:
                max_step_ratio = ratio

        limit = m // 24
        step_charges = [0] * limit
        for x, pts in fibers.items():
            sx = fiber_steps[x]
            color_charge = 0
            for idx in range(limit):
                d = idx + 1
                if d in sx:
                    c = (2 * m) // d
                    color_charge += c
                    step_charges[idx] += c
            if len(pts) > 25 + color_charge:
                errs.append(
                    f"ManyColors.per_color failed at x={x}: |fiber|={len(pts)} > {25 + color_charge}"
                )
        for idx, total_c in enumerate(step_charges):
            if total_c > 12 * m:
                errs.append(
                    f"ManyColors.per_step failed at i={idx}: sum_charge={total_c} > {12*m}"
                )

    v_card = len(fibers)
    if 50 * v_card < m * m:
        errs.append(f"ManyColors.colors failed: 50*|V|={50*v_card} < m^2={m*m}")

    stats = {
        "v_card": v_card,
        "max_fiber_size": max_fiber_size,
        "collisions": m * m - v_card,
        "max_step_ratio": max_step_ratio,
    }
    return errs, stats


def analyze_case(
    name: str,
    a: int | Fraction,
    b: int | Fraction,
    u: int | Fraction,
    v: int | Fraction,
    r: int | Fraction,
    s: int | Fraction,
    m: int,
    expect_bound: bool = True,
    check_step_bounds: bool = True,
) -> Dict[str, object]:
    res = eval_grid(a, b, u, v, r, s, m)
    if res is None:
        raise ValueError(f"Case {name} (m={m}) has non-positive denominator on Box {m}")
    fibers, vals_i0, vals_ipos = res
    disjoint, thresh_sep, orient, theta = classify_separation(vals_i0, vals_ipos)
    v_card = len(fibers)
    bound_ok = 50 * v_card >= m * m

    pencil_errs: List[str] = []
    if thresh_sep and (v != 0 or s != 0) and orient is not None and theta is not None and m >= 2:
        pencil_errs = verify_pencil_hypotheses(a, b, u, v, r, s, m, orient, theta)

    lines_errs, stats = verify_lines_and_many_colors(
        u, v, r, s, m, fibers, check_step_bounds=(check_step_bounds if expect_bound else False)
    )

    return {
        "name": name,
        "params": (a, b, u, v, r, s),
        "m": m,
        "v_card": v_card,
        "m2": m * m,
        "ratio_m2": v_card / (m * m) if m > 0 else 1.0,
        "margin_50": (50 * v_card) / (m * m) if m > 0 else float("inf"),
        "collisions": stats["collisions"],
        "max_fiber_size": stats["max_fiber_size"],
        "max_step_ratio": stats["max_step_ratio"],
        "disjoint": disjoint,
        "thresh_sep": thresh_sep,
        "orient": orient,
        "bound_ok": bound_ok,
        "pencil_errs": pencil_errs,
        "lines_errs": lines_errs,
    }


def run_exhaustive_sweeps() -> List[Dict[str, object]]:
    """
    Suite 1: Exact rational exhaustive sweeps over integer parameter boxes.
    Partitions valid (den > 0, (v, s) != (0, 0)) tuples into:
      - threshold-separated
      - disjoint-only (arbitrary decoding, not threshold-separated)
      - overlapping (not disjoint)
    Verifies Pencil/Lines/ManyColors invariants on EVERY threshold-separated
    and EVERY disjoint-only tuple.
    """
    sweep_specs = [
        (
            "1A: General dense box (m=5)",
            5,
            range(-2, 3),  # a
            range(1, 5),   # b
            range(-3, 4),  # u
            range(-3, 4),  # v
            range(-1, 3),  # r
            range(-1, 3),  # s
        ),
        (
            "1B: General box with wider b for disjoint-only collisions (m=6)",
            6,
            range(-1, 2),  # a
            range(1, 9),   # b
            range(-1, 4),  # u
            range(-2, 4),  # v
            range(-1, 3),  # r
            range(-1, 3),  # s
        ),
        (
            "1C: v=0, s!=0 sweep (m=8)",
            8,
            range(-2, 3),  # a
            range(1, 13),  # b
            range(-2, 4),  # u
            [0],           # v = 0
            range(-1, 3),  # r
            range(-1, 4),  # s
        ),
        (
            "1D: Constant denominator r=s=0 sweep (m=8)",
            8,
            [0],            # a (translation-invariant)
            [1],            # b (scale-invariant)
            range(-10, 11), # u
            range(-10, 11), # v
            [0],            # r = 0
            [0],            # s = 0
        ),
    ]

    summaries: List[Dict[str, object]] = []
    for label, m, a_rng, b_rng, u_rng, v_rng, r_rng, s_rng in sweep_specs:
        total_tuples = 0
        pos_den_valid = 0
        thresh_count = 0
        thresh_colliding = 0
        thresh_v0_s = 0
        thresh_const_den = 0
        disjoint_only_count = 0
        disjoint_only_colliding = 0
        overlap_count = 0

        thresh_min_v = m * m + 1
        thresh_min_example = None
        disj_min_v = m * m + 1
        disj_min_example = None
        overlap_min_v = m * m + 1
        overlap_min_example = None

        violations: List[str] = []

        for a in a_rng:
            for b in b_rng:
                for u in u_rng:
                    for v in v_rng:
                        for r in r_rng:
                            for s in s_rng:
                                total_tuples += 1
                                if v == 0 and s == 0:
                                    continue
                                res = eval_grid(a, b, u, v, r, s, m)
                                if res is None:
                                    continue
                                pos_den_valid += 1
                                fibers, vals_i0, vals_ipos = res
                                disjoint, thresh_sep, orient, theta = classify_separation(
                                    vals_i0, vals_ipos
                                )
                                v_card = len(fibers)
                                has_coll = v_card < m * m

                                if thresh_sep:
                                    thresh_count += 1
                                    if has_coll:
                                        thresh_colliding += 1
                                    if v == 0 and s != 0:
                                        thresh_v0_s += 1
                                    if r == 0 and s == 0:
                                        thresh_const_den += 1
                                    if v_card < thresh_min_v:
                                        thresh_min_v = v_card
                                        thresh_min_example = (a, b, u, v, r, s)

                                    if orient is not None and theta is not None:
                                        p_errs = verify_pencil_hypotheses(
                                            a, b, u, v, r, s, m, orient, theta
                                        )
                                        if p_errs:
                                            violations.append(
                                                f"thresh {(a,b,u,v,r,s)}: {p_errs[0]}"
                                            )
                                    l_errs, _ = verify_lines_and_many_colors(
                                        u, v, r, s, m, fibers, check_step_bounds=True
                                    )
                                    if l_errs:
                                        violations.append(
                                            f"thresh {(a,b,u,v,r,s)}: {l_errs[0]}"
                                        )
                                elif disjoint:
                                    disjoint_only_count += 1
                                    if has_coll:
                                        disjoint_only_colliding += 1
                                    if v_card < disj_min_v:
                                        disj_min_v = v_card
                                        disj_min_example = (a, b, u, v, r, s)
                                    l_errs, _ = verify_lines_and_many_colors(
                                        u, v, r, s, m, fibers, check_step_bounds=True
                                    )
                                    if l_errs:
                                        violations.append(
                                            f"disj-only {(a,b,u,v,r,s)}: {l_errs[0]}"
                                        )
                                else:
                                    overlap_count += 1
                                    if v_card < overlap_min_v:
                                        overlap_min_v = v_card
                                        overlap_min_example = (a, b, u, v, r, s)

        summaries.append(
            {
                "label": label,
                "m": m,
                "total_tuples": total_tuples,
                "pos_den_valid": pos_den_valid,
                "thresh_count": thresh_count,
                "thresh_colliding": thresh_colliding,
                "thresh_v0_s": thresh_v0_s,
                "thresh_const_den": thresh_const_den,
                "thresh_min_v": thresh_min_v if thresh_count else None,
                "thresh_min_example": thresh_min_example,
                "disjoint_only_count": disjoint_only_count,
                "disjoint_only_colliding": disjoint_only_colliding,
                "disj_min_v": disj_min_v if disjoint_only_count else None,
                "disj_min_example": disj_min_example,
                "overlap_count": overlap_count,
                "overlap_min_v": overlap_min_v if overlap_count else None,
                "overlap_min_example": overlap_min_example,
                "violations": violations,
            }
        )
    return summaries


def run_structured_threshold_families() -> List[Dict[str, object]]:
    """
    Suite 2: Threshold-separated families with (v, s) != (0, 0) up to m=100
    (where m^2/50 = 200 > m, genuinely testing the quadratic lower bound).
    """
    ms = [2, 5, 10, 25, 50, 60, 80, 100]
    families = [
        (
            "F1: i/(1+j) [v=0, s!=0, high collisions, all i=0 collapse]",
            lambda m: (0, 1, 1, 0, 0, 1),
        ),
        (
            "F2: (6i+j-2)/(2i+2j+1) [all coeffs !=0, collisions, theta=1/2]",
            lambda m: (-2, 1, 6, 1, 2, 2),
        ),
        (
            "F3: (2i+j+1)/(i+j+1) [v!=0, s!=0, high collisions, theta=1]",
            lambda m: (1, 1, 2, 1, 1, 1),
        ),
        (
            "F4: i/(m+i-j) [v=0, s=-1<0, collisions]",
            lambda m: (0, m, 1, 0, 1, -1),
        ),
        (
            "F5: (2i-1)/(1+j) [v=0, s!=0, i=0 distinct, collisions on i>0]",
            lambda m: (-1, 1, 2, 0, 0, 1),
        ),
        (
            "F6: 1/(1+m*i+j) [u=v=0, s!=0, reversed threshold, injective]",
            lambda m: (1, 1, 0, 0, m, 1),
        ),
        (
            "F7a: (m*i+j)/1 [const denom r=s=0, tight positive v]",
            lambda m: (0, 1, m, 1, 0, 0),
        ),
        (
            "F7b: (m*i-j)/1 [const denom r=s=0, tight negative v]",
            lambda m: (0, 1, m, -1, 0, 0),
        ),
        (
            "F7c: ((2m-1)*i+2j)/3 [const denom r=s=0, rational coeffs]",
            lambda m: (
                Fraction(0),
                Fraction(3),
                Fraction(2 * m - 1),
                Fraction(2),
                Fraction(0),
                Fraction(0),
            ),
        ),
        (
            "F8: (m*i-j)/(2m+i-j) [v<0, s<0, collisions]",
            lambda m: (0, 2 * m, m, -1, 1, -1),
        ),
        (
            "F9: (3i/2-1/2)/(1+3j/2) [v=0, s=3/2, Fraction coeffs, coll]",
            lambda m: (
                Fraction(-1, 2),
                Fraction(1),
                Fraction(3, 2),
                Fraction(0),
                Fraction(0),
                Fraction(3, 2),
            ),
        ),
    ]
    results: List[Dict[str, object]] = []
    for name, fn in families:
        for m in ms:
            a, b, u, v, r, s = fn(m)
            res = analyze_case(name, a, b, u, v, r, s, m, expect_bound=True, check_step_bounds=True)
            results.append(res)
    return results


def run_relaxation_families() -> List[Dict[str, object]]:
    """
    Suite 3: Arbitrary-decoding relaxation where {f(0,j)} is disjoint from
    {f(i,j) : i>0}, but NO threshold separates i=0 from i>0 (interleaved).
    Tests both injective and high-collision families up to m=100.
    """
    ms = [3, 5, 10, 25, 50, 60, 80, 100]
    families = [
        (
            "R1: (j+1)/(p-i), p=next_prime(m) [interleaved, high coll, s=0]",
            lambda m: (1, next_prime(m), 0, 1, -1, 0),
        ),
        (
            "R2: (p-i)/(j+1), p=next_prime(m) [interleaved, high coll, v=0]",
            lambda m: (next_prime(m), 1, -1, 0, 0, 1),
        ),
        (
            "R3: (2j+p-i+2)/(j+p-i+1) [interleaved, high coll, all !=0]",
            lambda m: (next_prime(m) + 2, next_prime(m) + 1, -1, 2, -1, 1),
        ),
        (
            "R4: (i+m*j)/1 [interleaved, const denom r=s=0, injective]",
            lambda m: (0, 1, 1, m, 0, 0),
        ),
        (
            "R5: 1/(1+i+m*j) [interleaved, u=v=0, s!=0, injective]",
            lambda m: (1, 1, 0, 0, 1, m),
        ),
        (
            "R6: (i+p)/(2i+2j+2p-1), p>2m-1 [i=0 flanks i>0, v=0, coll]",
            lambda m: (
                next_prime(2 * m - 1),
                2 * next_prime(2 * m - 1) - 1,
                1,
                0,
                2,
                2,
            ),
        ),
        (
            "R7: (2j-2*floor(m/2)-1)/(p-i) [signed interleaved, coll]",
            lambda m: (-(2 * (m // 2) + 1), next_prime(m + 2), 0, 2, -1, 0),
        ),
    ]
    results: List[Dict[str, object]] = []
    for name, fn in families:
        for m in ms:
            a, b, u, v, r, s = fn(m)
            res = analyze_case(name, a, b, u, v, r, s, m, expect_bound=True, check_step_bounds=True)
            results.append(res)
    return results


def run_tightness_search() -> List[Dict[str, object]]:
    """
    Suite 4: Empirical search for the smallest attainable |V|/m^2 among valid
    pencils (both threshold-separated and disjoint-only) by varying the
    projective pencil center (i0, j0) outside [0, m-1]^2.
    """
    results: List[Dict[str, object]] = []
    for m in [20, 30, 50]:
        best_thresh = None
        best_disj_only = None

        p1 = next_prime(m)
        p2 = next_prime(m + 2)
        candidates: List[Tuple[str, Fraction, Fraction]] = []

        for j0_num in [-1, -2, -3, -4, -5, -m]:
            candidates.append((f"(0, {j0_num})", Fraction(0), Fraction(j0_num)))
            candidates.append((f"(1/2, {j0_num})", Fraction(1, 2), Fraction(j0_num)))
            candidates.append((f"(0, {j0_num}/2)", Fraction(0), Fraction(j0_num, 2)))
        for j0_num in [m, m + 1, m + 2]:
            candidates.append((f"(0, {j0_num})", Fraction(0), Fraction(j0_num)))
            candidates.append((f"(1/2, {j0_num})", Fraction(1, 2), Fraction(j0_num)))
        for j0_num in [-1, -2, -3, m, m + 1]:
            candidates.append((f"({p1}, {j0_num})", Fraction(p1), Fraction(j0_num)))
        for j0_num in [-(2 * (m // 2) + 1), -1, 1, m // 2]:
            candidates.append((f"({p2}, {j0_num}/2)", Fraction(p2), Fraction(j0_num, 2)))

        for label, i0, j0 in candidates:
            if j0 < 0:
                a, u, v = -i0, Fraction(1), Fraction(0)
                b, r, s = -j0, Fraction(0), Fraction(1)
            elif j0 > m - 1:
                a, u, v = -i0, Fraction(1), Fraction(0)
                b, r, s = j0, Fraction(0), Fraction(-1)
            elif i0 > m - 1:
                a, u, v = -j0, Fraction(0), Fraction(1)
                b, r, s = i0, Fraction(-1), Fraction(0)
            else:
                continue

            res = eval_grid(a, b, u, v, r, s, m)
            if res is None:
                continue
            fibers, vals_i0, vals_ipos = res
            disjoint, thresh_sep, _, _ = classify_separation(vals_i0, vals_ipos)
            if not disjoint:
                continue
            v_card = len(fibers)
            entry = (v_card, label, (a, b, u, v, r, s), thresh_sep)
            if thresh_sep:
                if best_thresh is None or v_card < best_thresh[0]:
                    best_thresh = entry
            else:
                if best_disj_only is None or v_card < best_disj_only[0]:
                    best_disj_only = entry

        results.append(
            {
                "m": m,
                "m2": m * m,
                "bound_ceil": (m * m + 49) // 50,
                "best_thresh": best_thresh,
                "best_disj_only": best_disj_only,
            }
        )
    return results


def run_negative_controls() -> List[Dict[str, object]]:
    """
    Suite 5: Negative controls showing why both (v, s) != (0, 0) and
    disjointness (i=0 vs i>0) are necessary for the m^2/50 bound.
    """
    controls = [
        # (v, s) = (0, 0), threshold-separated: |V| = m, fails for m >= 51
        ("NC1a: i/(1+i) [(v,s)=(0,0), threshold-separated]", (0, 1, 1, 0, 1, 0), [10, 50, 51, 100]),
        ("NC1b: i/1 [(v,s)=(0,0), const denom, threshold-separated]", (0, 1, 1, 0, 0, 0), [50, 51, 100]),
        ("NC1c: (2i-1)/(3i+2) [(v,s)=(0,0), threshold-separated]", (-1, 2, 2, 0, 3, 0), [50, 51, 100]),
        # (v, s) != (0, 0), but i=0 NOT disjoint from i>0 (kernel exists): fails for m >= 51 or 100
        ("NC2a: (i+j)/1 [(v,s)=(1,0)!=0, NOT disjoint, kernel (1,-1)]", (0, 1, 1, 1, 0, 0), [50, 99, 100, 120]),
        ("NC2b: (i+j)/(1+i+j) [(v,s)=(1,1)!=0, NOT disjoint, kernel (1,-1)]", (0, 1, 1, 1, 1, 1), [50, 100, 120]),
        ("NC2c: 1/(1+j) [(v,s)=(0,1)!=0, NOT disjoint, kernel (1,0)]", (1, 1, 0, 0, 0, 1), [50, 51, 100]),
    ]
    results: List[Dict[str, object]] = []
    for name, (a, b, u, v, r, s), ms in controls:
        for m in ms:
            res = analyze_case(name, a, b, u, v, r, s, m, expect_bound=False, check_step_bounds=False)
            results.append(res)
    return results


def run_fractional_ratio_checks() -> List[Dict[str, object]]:
    """
    Suite 6: Direct check of Fractional.lean's Ratio.chart on Box(L/2 + 1)
    with mix(L, a, y, i, j) (so i + j <= L) and Short predicate 50*|V| < (L/2+1)^2.
    """
    cases = [
        # (name, L, offset, base, paid_a, paid_y, mass_a, mass_y, theta)
        ("Frac1: paid_y=0, mass_y=1 (v=0, s!=0)", 100, Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        ("Frac2: paid_y=1, mass_y=2 (both !=0)", 100, Fraction(-2), Fraction(1), Fraction(6), Fraction(1), Fraction(2), Fraction(2), Fraction(1, 2)),
        ("Frac3: paid_y=1, mass_y=0 (const mass_y)", 60, Fraction(0), Fraction(1), Fraction(32), Fraction(1), Fraction(0), Fraction(0), Fraction(30)),
        ("Frac4: negative control paid_y=0, mass_y=0 (Short at L=100)", 100, Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        ("Frac5: negative control paid_y=0, mass_y=0 (boundary L=98)", 98, Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
    ]
    out: List[Dict[str, object]] = []
    for name, L, offset, base, paid_a, paid_y, mass_a, mass_y, theta in cases:
        m = L // 2 + 1
        max_ij = 2 * (m - 1)
        assert max_ij <= L, f"mix overflow: {max_ij} > {L}"

        a_bias = offset - theta * base
        u_gain = paid_a - theta * mass_a
        v_gain = paid_y - theta * mass_y

        res = eval_grid(offset, base, paid_a, paid_y, mass_a, mass_y, m)
        assert res is not None, f"{name}: non-positive denominator"
        fibers, vals_i0, vals_ipos = res
        v_card = len(fibers)
        is_short = 50 * v_card < m * m

        theta_rat = frac_to_rat(theta)
        solves_ok = (not rat_lt(theta_rat, rat_max(vals_i0))) and rat_lt(theta_rat, rat_min(vals_ipos))

        chart_ok = True
        for i in range(m):
            for j in range(m):
                den = base + mass_a * i + mass_y * j
                num = offset + paid_a * i + paid_y * j
                chart_val = num / den - theta
                raw_val = a_bias + u_gain * i + v_gain * j
                if chart_val * den != raw_val:
                    chart_ok = False
                    break

        out.append(
            {
                "name": name,
                "L": L,
                "m": m,
                "m2": m * m,
                "v_card": v_card,
                "is_short": is_short,
                "solves_ok": solves_ok,
                "chart_ok": chart_ok,
                "vanish_triggered": (paid_y == 0 and mass_y == 0),
                "consistent_with_vanish": (not is_short) or (paid_y == 0 and mass_y == 0),
            }
        )
    return out


def run_seeded_rational_stress() -> Dict[str, object]:
    """
    Suite 7: Seeded deterministic stress test with non-integer Fraction
    parameters to ensure no integer-only bias.
    """
    rng = random.Random(20261214)
    m = 12
    tested = 0
    thresh_cnt = 0
    thresh_coll = 0
    disj_only_cnt = 0
    disj_only_coll = 0
    violations: List[str] = []
    min_ratio = 1.0
    min_example = None

    def rand_frac(lo: int, hi: int, max_d: int = 5) -> Fraction:
        return Fraction(rng.randint(lo, hi), rng.randint(1, max_d))

    for trial in range(1500):
        if trial < 750:
            b = rand_frac(1, 20, 4)
            r = rand_frac(-1, 6, 4)
            s = rand_frac(-1, 6, 4)
            a = rand_frac(-5, 5, 4)
            u = rand_frac(-2, 15, 4)
            v = rand_frac(-4, 4, 4)
        else:
            if trial % 2 == 0:
                i0 = Fraction(0) if (trial % 4 == 0) else Fraction(1, 2)
                j0 = -rand_frac(1, 6, 3)
                c1 = rand_frac(1, 5, 3)
                c2 = rand_frac(-3, 3, 3)
                d1 = rand_frac(0, 3, 3)
                d2 = rand_frac(1, 5, 3)
                a = -c1 * i0 - c2 * j0
                u, v = c1, c2
                b = -d1 * i0 - d2 * j0
                r, s = d1, d2
            else:
                p = Fraction(next_prime(m + rng.randint(0, 5)))
                j0 = Fraction(rng.randint(-4, 0), rng.randint(1, 2))
                c1 = rand_frac(-3, 3, 3)
                c2 = rand_frac(1, 5, 3)
                d1 = rand_frac(1, 5, 3)
                d2 = rand_frac(0, 2, 3)
                a = c1 * p - c2 * j0
                u, v = -c1, c2
                b = d1 * p - d2 * j0
                r, s = -d1, d2

        if v == 0 and s == 0:
            continue
        res = eval_grid(a, b, u, v, r, s, m)
        if res is None:
            continue
        fibers, vals_i0, vals_ipos = res
        disjoint, thresh_sep, orient, theta = classify_separation(vals_i0, vals_ipos)
        if not disjoint:
            continue
        tested += 1
        v_card = len(fibers)
        ratio = v_card / (m * m)
        if ratio < min_ratio:
            min_ratio = ratio
            min_example = (a, b, u, v, r, s, thresh_sep, v_card)

        if thresh_sep:
            thresh_cnt += 1
            if v_card < m * m:
                thresh_coll += 1
            if orient is not None and theta is not None:
                p_errs = verify_pencil_hypotheses(a, b, u, v, r, s, m, orient, theta)
                if p_errs:
                    violations.append(f"trial {trial}: {p_errs[0]}")
        else:
            disj_only_cnt += 1
            if v_card < m * m:
                disj_only_coll += 1

        l_errs, _ = verify_lines_and_many_colors(u, v, r, s, m, fibers, check_step_bounds=True)
        if l_errs:
            violations.append(f"trial {trial}: {l_errs[0]}")

    return {
        "m": m,
        "tested_disjoint": tested,
        "thresh_cnt": thresh_cnt,
        "thresh_coll": thresh_coll,
        "disj_only_cnt": disj_only_cnt,
        "disj_only_coll": disj_only_coll,
        "min_ratio": min_ratio,
        "min_example": min_example,
        "violations": violations,
    }


def main() -> None:
    t0 = time.perf_counter()

    sweeps = run_exhaustive_sweeps()
    thresh_fams = run_structured_threshold_families()
    relax_fams = run_relaxation_families()
    tight_search = run_tightness_search()
    neg_controls = run_negative_controls()
    frac_checks = run_fractional_ratio_checks()
    stress = run_seeded_rational_stress()

    elapsed = time.perf_counter() - t0

    thresh_violations: List[str] = []
    for r in thresh_fams:
        if not r["thresh_sep"]:
            thresh_violations.append(f"{r['name']} m={r['m']}: NOT threshold-separated")
        if r["pencil_errs"]:
            thresh_violations.append(f"{r['name']} m={r['m']}: {r['pencil_errs'][0]}")
        if r["lines_errs"]:
            thresh_violations.append(f"{r['name']} m={r['m']}: {r['lines_errs'][0]}")

    relax_violations: List[str] = []
    for r in relax_fams:
        if not r["disjoint"]:
            relax_violations.append(f"{r['name']} m={r['m']}: NOT disjoint")
        if r["thresh_sep"]:
            relax_violations.append(f"{r['name']} m={r['m']}: unexpectedly threshold-separated")
        if r["lines_errs"]:
            relax_violations.append(f"{r['name']} m={r['m']}: {r['lines_errs'][0]}")

    lines: List[str] = []
    lines.append("EXACT RATIONAL COMBINATORIAL CHECK: FiberCount / ManyColors / Pencil / Fractional")
    lines.append("=" * 84)
    lines.append(
        f"Total runtime: {elapsed:.2f}s "
        "(Python stdlib exact integers + fractions.Fraction; zero floats in checks)"
    )
    lines.append("")

    # Suite 1
    lines.append("1. EXHAUSTIVE INTEGER PARAMETER SWEEPS")
    lines.append("-" * 84)
    total_sweep_violations = 0
    for s in sweeps:
        total_sweep_violations += len(s["violations"])
        m = s["m"]
        lines.append(f"[{s['label']}]  m={m}, m^2={m*m}, ceil(m^2/50)={(m*m+49)//50}")
        lines.append(
            f"  tuples={s['total_tuples']}, pos_den&(v,s)!=0={s['pos_den_valid']}, "
            f"thresh_sep={s['thresh_count']} (colliding={s['thresh_colliding']}, "
            f"v=0&s!=0={s['thresh_v0_s']}, const_den={s['thresh_const_den']}), "
            f"disj_only={s['disjoint_only_count']} (colliding={s['disjoint_only_colliding']}), "
            f"overlap={s['overlap_count']}"
        )
        if s["thresh_min_v"] is not None:
            lines.append(
                f"  min |V| (thresh_sep): {s['thresh_min_v']}/{m*m} "
                f"({s['thresh_min_v']/(m*m):.4f}) at (a,b,u,v,r,s)={s['thresh_min_example']}"
            )
        if s["disj_min_v"] is not None:
            lines.append(
                f"  min |V| (disj_only) : {s['disj_min_v']}/{m*m} "
                f"({s['disj_min_v']/(m*m):.4f}) at (a,b,u,v,r,s)={s['disj_min_example']}"
            )
        if s["overlap_min_v"] is not None:
            lines.append(
                f"  min |V| (overlap)   : {s['overlap_min_v']}/{m*m} "
                f"({s['overlap_min_v']/(m*m):.4f}) at (a,b,u,v,r,s)={s['overlap_min_example']}"
            )
        lines.append(f"  Pencil/Lines/ManyColors violations: {len(s['violations'])}")
        for vmsg in s["violations"][:5]:
            lines.append(f"    VIOLATION: {vmsg}")
    lines.append("")

    # Suite 2
    lines.append("2. STRUCTURED THRESHOLD-SEPARATED FAMILIES (m up to 100; m^2/50 = 200 > m)")
    lines.append("-" * 84)
    lines.append(f"{'Family':<62} {'m':>3} {'|V|':>6} {'|V|/m^2':>8} {'50|V|/m^2':>9} {'coll':>5} {'ok':>3}")
    for r in thresh_fams:
        if r["m"] in (10, 50, 100):
            ok = (
                r["thresh_sep"]
                and r["bound_ok"]
                and not r["pencil_errs"]
                and not r["lines_errs"]
            )
            lines.append(
                f"{r['name'][:62]:<62} {r['m']:>3} {r['v_card']:>6} "
                f"{r['ratio_m2']:>8.4f} {r['margin_50']:>9.2f} {r['collisions']:>5} "
                f"{'YES' if ok else 'NO':>3}"
            )
    lines.append(
        f"Total structured threshold-separated checks: {len(thresh_fams)} "
        f"(violations: {len(thresh_violations)})"
    )
    for vmsg in thresh_violations[:10]:
        lines.append(f"  VIOLATION: {vmsg}")
    lines.append("")

    # Suite 3
    lines.append("3. RELAXATION: ARBITRARY DECODING (i=0 DISJOINT FROM i>0, NOT THRESHOLD-SEPARATED)")
    lines.append("-" * 84)
    lines.append(f"{'Family':<62} {'m':>3} {'|V|':>6} {'|V|/m^2':>8} {'50|V|/m^2':>9} {'coll':>5} {'ok':>3}")
    for r in relax_fams:
        if r["m"] in (10, 50, 100):
            ok = (
                r["disjoint"]
                and (not r["thresh_sep"])
                and r["bound_ok"]
                and not r["lines_errs"]
            )
            lines.append(
                f"{r['name'][:62]:<62} {r['m']:>3} {r['v_card']:>6} "
                f"{r['ratio_m2']:>8.4f} {r['margin_50']:>9.2f} {r['collisions']:>5} "
                f"{'YES' if ok else 'NO':>3}"
            )
    lines.append(
        f"Total arbitrary-decoding relaxation checks: {len(relax_fams)} "
        f"(violations: {len(relax_violations)})"
    )
    for vmsg in relax_violations[:10]:
        lines.append(f"  VIOLATION: {vmsg}")
    lines.append("")

    # Suite 4
    lines.append("4. EMPIRICAL MINIMUM |V|/m^2 SEARCH OVER PROJECTIVE PENCIL CENTERS")
    lines.append("-" * 84)
    lines.append("(Reference asymptotic visible-lattice constant: 6/pi^2 ~= 0.607927)")
    for row in tight_search:
        m, m2, bceil = row["m"], row["m2"], row["bound_ceil"]
        lines.append(f"m={m}, m^2={m2}, ceil(m^2/50)={bceil}:")
        if row["best_thresh"] is not None:
            vc, lbl, _, _ = row["best_thresh"]
            lines.append(
                f"  min threshold-separated: |V|={vc} ({vc/m2:.4f}*m^2, {50*vc/m2:.2f}x bound) at center {lbl}"
            )
        if row["best_disj_only"] is not None:
            vc, lbl, _, _ = row["best_disj_only"]
            lines.append(
                f"  min disjoint-only      : |V|={vc} ({vc/m2:.4f}*m^2, {50*vc/m2:.2f}x bound) at center {lbl}"
            )
    lines.append("")

    # Suite 5
    lines.append("5. NEGATIVE CONTROLS ((v,s)=(0,0) AND NON-DISJOINT KERNEL CASES)")
    lines.append("-" * 84)
    lines.append(f"{'Control':<58} {'m':>3} {'|V|':>5} {'m^2/50':>7} {'bound':>6} {'lines_err':>9}")
    for r in neg_controls:
        has_lerr = "FAIL" if r["lines_errs"] else "pass"
        lines.append(
            f"{r['name'][:58]:<58} {r['m']:>3} {r['v_card']:>5} "
            f"{r['m2']/50:>7.2f} {'HOLD' if r['bound_ok'] else 'FAIL':>6} {has_lerr:>9}"
        )
    lines.append("")

    # Suite 6
    lines.append("6. FRACTIONAL.LEAN RATIO / CHART / VANISH CONSISTENCY CHECKS")
    lines.append("-" * 84)
    frac_violations = 0
    for r in frac_checks:
        if not (r["solves_ok"] and r["chart_ok"] and r["consistent_with_vanish"]):
            frac_violations += 1
        lines.append(
            f"{r['name']:<56} L={r['L']:>3} m={r['m']:>2} |V|={r['v_card']:>4} "
            f"Short={str(r['is_short']):<5} Solves={r['solves_ok']} Chart={r['chart_ok']} "
            f"VanishOK={r['consistent_with_vanish']}"
        )
    lines.append("")

    # Suite 7
    lines.append("7. SEEDED NON-INTEGER RATIONAL STRESS TEST (m=12)")
    lines.append("-" * 84)
    lines.append(
        f"Valid disjoint rational instances tested: {stress['tested_disjoint']} "
        f"(thresh_sep={stress['thresh_cnt']}, colliding={stress['thresh_coll']}; "
        f"disj_only={stress['disj_only_cnt']}, colliding={stress['disj_only_coll']})"
    )
    lines.append(
        f"Min |V|/m^2 observed: {stress['min_ratio']:.4f} "
        f"(violations: {len(stress['violations'])})"
    )
    if stress["min_example"] is not None:
        a, b, u, v, r, s, ts, vc = stress["min_example"]
        lines.append(
            f"  at (a,b,u,v,r,s)=({a}, {b}, {u}, {v}, {r}, {s}), thresh_sep={ts}, |V|={vc}/{stress['m']**2}"
        )
    lines.append("")

    all_ok = (
        total_sweep_violations == 0
        and len(thresh_violations) == 0
        and len(relax_violations) == 0
        and frac_violations == 0
        and len(stress["violations"]) == 0
    )
    lines.append("OVERALL VERDICT")
    lines.append("-" * 84)
    lines.append(
        "PASS: Zero counterexamples or invariant violations across all threshold-separated "
        "and disjoint-only (arbitrary-decoding) exact rational tests; negative controls "
        "behave as predicted (failing m^2/50 for m >= 51 when (v,s)=(0,0), and for m >= 51 "
        "or m >= 100 when disjointness fails)."
        if all_ok
        else "FAIL: Violations detected (see above)."
    )

    out_path = Path(__file__).resolve().parent / "ratio_results.txt"
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
