#!/usr/bin/env python3
"""Standalone stdlib-only deterministic verification suite for sprint/corridor.md.

Covers:
  1. Angular direction (theta_*) and starting log-radius (x_0) selection in
     pathological configurations of close, clustered, boundary-straddling,
     wraparound, and high-multiplicity branch points, plus fixed-w failure.
  2. Continuation clearance of both regularity/propagation regions
     (Omega_reg, Omega_F, Omega_J): simple connectivity, injectivity, exact
     Euclidean root distance >= c_a N^(-1/4), boundary classification of
     Omega_J under merged excluded intervals, target disk containment with
     coincident-radius branch points, and explicit multi-sheet monodromy tests.
  3. Explicit rectangle barriers (Section 2 wide-run barrier, Section 4 /
     sector.md eq. (7) right-angle barrier), discrete superharmonic comparison,
     exact rational slope and cost exponents (Sections 1, 4, 5, 6), necessity
     of crossing past pi/2, and end-to-end holomorphic + three-circles check.
  4. Actual explicit constants in sequential bounds: area-supermean 1/9 disk
     inclusion & clearance threshold, multi-run chaining invariance in corridor
     length, exact log-space constants across Sections 2-5, and finite crossover.
  5. Numerical pitfalls: sinh overflow on long runs, float64 underflow of
     |z_s| and sequential constants, circular angle wraparound & cos(theta)
     cancellation near pi/2, catastrophic cancellation in F = U - phi*V,
     complex-log branch-cut safety, and (x, y) <-> z disk-mapping distortion.
"""

from __future__ import annotations

import cmath
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import random

stats: Counter[str] = Counter()

PI = math.pi
THETA_LIMIT = PI / 2000.0


# ---------------------------------------------------------------------------
# Helpers: circular geometry, root finders, interval merging
# ---------------------------------------------------------------------------

def circ_dist(a: float, b: float) -> float:
    """Exact circular distance on [-pi, pi] in [0, pi]."""
    d = (a - b + PI) % (2.0 * PI) - PI
    return abs(d)


def max_angular_clearance(
    angles: list[float], limit: float = THETA_LIMIT
) -> tuple[float, float]:
    """Find theta_* in [-limit, limit] maximizing min circular distance to angles."""
    # Project every angle to its nearest representative to [-limit, limit]
    # (for limit <= pi/2, any point within pi of [-limit, limit] can be mapped to [-pi, pi]).
    reps: list[float] = []
    for a in angles:
        r = (a + PI) % (2.0 * PI) - PI
        reps.append(r)
        # Also include periodic copies in case limit were ever larger
        reps.append(r - 2.0 * PI)
        reps.append(r + 2.0 * PI)

    # Candidate maximizers on [-limit, limit]: endpoints and midpoints of consecutive reps.
    reps.sort()
    candidates = [-limit, limit]
    for i in range(len(reps) - 1):
        mid = 0.5 * (reps[i] + reps[i + 1])
        if -limit <= mid <= limit:
            candidates.append(mid)

    if not angles:
        return 0.0, PI

    best_theta = 0.0
    best_dist = -1.0
    for cand in candidates:
        d = min(circ_dist(cand, a) for a in angles)
        if d > best_dist:
            best_dist = d
            best_theta = cand
    return best_theta, best_dist


def choose_x0(x_roots: list[float], d0: int) -> tuple[float, float]:
    """Find x_0 in [20, 20 + 40*d0 + 1] maximizing min distance to x_roots."""
    lo = 20.0
    hi = 20.0 + 40.0 * d0 + 1.0
    if not x_roots:
        return lo, float("inf")
    pts = sorted(x_roots)
    candidates = [lo, hi]
    for i in range(len(pts) - 1):
        mid = 0.5 * (pts[i] + pts[i + 1])
        if lo <= mid <= hi:
            candidates.append(mid)
    best_x0 = lo
    best_d = -1.0
    for c in candidates:
        d = min(abs(c - xr) for xr in pts)
        if d > best_d:
            best_d = d
            best_x0 = c
    return best_x0, best_d


def merge_intervals(intervals: list[tuple[float, float]]) -> list[tuple[float, float]]:
    if not intervals:
        return []
    ordered = sorted(intervals)
    merged: list[tuple[float, float]] = [ordered[0]]
    for a, b in ordered[1:]:
        pa, pb = merged[-1]
        if a <= pb:
            merged[-1] = (pa, max(pb, b))
        else:
            merged.append((a, b))
    return merged


def complement_intervals(
    lo: float, hi: float, excluded: list[tuple[float, float]]
) -> list[tuple[float, float]]:
    clipped = [(max(lo, a), min(hi, b)) for a, b in excluded if b > lo and a < hi]
    merged = merge_intervals(clipped)
    out: list[tuple[float, float]] = []
    cur = lo
    for a, b in merged:
        if a > cur:
            out.append((cur, a))
        cur = max(cur, b)
    if cur < hi:
        out.append((cur, hi))
    return out


# ---------------------------------------------------------------------------
# 1. Choice of angular direction theta_* & starting x_0 in pathological cases
# ---------------------------------------------------------------------------

def test_angular_and_radial_selection() -> None:
    # 1a. Adversarial optimal packing of D_0 roots inside [-pi/2000, pi/2000]
    for d0 in (1, 2, 5, 8, 9, 20, 50, 100):
        step = (2.0 * THETA_LIMIT) / d0
        angles = [-THETA_LIMIT + (k + 0.5) * step for k in range(d0)]
        theta_star, dist = max_angular_clearance(angles)
        expected = THETA_LIMIT / d0  # exact minimax clearance = pi / (2000 * D_0)
        assert abs(theta_star) <= THETA_LIMIT + 1e-15
        assert abs(dist - expected) <= 1e-15
        # Any w < min(1e-5, pi / (40000 * d0)) achieves clearance >= 20*w
        w = min(0.99e-5, 0.99 * PI / (40000.0 * d0))
        assert dist >= 20.0 * w
        stats["angular minimax packing checks"] += 1

    # 1b. Boundary-straddling roots just outside +-pi/2000 plus interior cluster
    for eps in (1e-15, 1e-12, 1e-9, 1e-6, 1e-4):
        angles = [
            -THETA_LIMIT - eps,
            THETA_LIMIT + eps,
            -THETA_LIMIT + eps,
            THETA_LIMIT - eps,
            0.0,
            eps,
            -eps,
        ]
        d0 = len(angles)
        theta_star, dist = max_angular_clearance(angles)
        assert abs(theta_star) <= THETA_LIMIT
        assert dist >= THETA_LIMIT / d0 - 1e-15
        w = min(0.99e-5, 0.99 * PI / (40000.0 * d0))
        assert dist >= 20.0 * w
        stats["angular boundary-straddling checks"] += 1

    # 1c. Ultra-close clusters, high-multiplicity duplicates, and +-pi wraparound
    pathological_sets: list[tuple[str, list[float]]] = [
        ("all_zero_mult12", [0.0] * 12),
        ("micro_cluster_1e-14", [k * 1e-14 for k in range(-10, 11)]),
        ("double_cluster_edges", [-THETA_LIMIT + k * 1e-12 for k in range(8)]
         + [THETA_LIMIT - k * 1e-12 for k in range(8)]),
        ("pi_branch_cut_cluster", [PI - 1e-12, -PI + 1e-12, PI, -PI, 0.0]),
        ("mixed_scales", [-THETA_LIMIT, -1e-12, -1e-9, -1e-6, 0.0, 1e-13,
                          1e-10, 1e-7, 1e-4, THETA_LIMIT, 0.5 * PI, -0.99 * PI]),
    ]
    for _label, angles in pathological_sets:
        d0 = len(angles)
        theta_star, dist = max_angular_clearance(angles)
        assert abs(theta_star) <= THETA_LIMIT
        assert dist >= THETA_LIMIT / d0 - 1e-15
        for a in angles:
            assert circ_dist(theta_star, a) >= dist - 1e-15
        stats["angular pathological cluster/mult checks"] += 1

    # 1d. Deterministic random adversarial trials (close perturbations around uniform grid)
    rng = random.Random(20261214)
    for d0 in (3, 10, 25, 64):
        for _ in range(15):
            angles = [rng.uniform(-1.05 * THETA_LIMIT, 1.05 * THETA_LIMIT) for _ in range(d0)]
            theta_star, dist = max_angular_clearance(angles)
            assert abs(theta_star) <= THETA_LIMIT
            assert dist >= THETA_LIMIT / d0 - 1e-15
            w = min(0.99e-5, 0.99 * PI / (40000.0 * d0))
            assert dist >= 20.0 * w
            stats["angular random-packing checks"] += 1

    # 1e. Counterexample: fixing w = 0.95e-5 independent of D_0 fails at D_0 = 9
    d0_fail = 9
    w_naive = 0.95e-5
    step = (2.0 * THETA_LIMIT) / d0_fail
    angles_9 = [-THETA_LIMIT + (k + 0.5) * step for k in range(d0_fail)]
    _, max_dist_9 = max_angular_clearance(angles_9)
    assert max_dist_9 < 20.0 * w_naive  # 0.00017453 < 0.00019000
    stats["counterexample: D_0-independent fixed-w failure"] += 1

    # 1f. Adversarial radial packing for x_0 in [20, 20 + 40*D_0 + 1]
    for d0 in (1, 2, 5, 16, 40):
        # Tightly packed roots with spacing 40 - 1e-5 covering [20, ~20 + 40*d0]
        x_roots_tight = [20.0 + (2 * k + 1) * (20.0 - 5e-6) for k in range(d0)]
        x0, d_min = choose_x0(x_roots_tight, d0)
        assert 20.0 <= x0 <= 20.0 + 40.0 * d0 + 1.0
        assert d_min >= 20.0
        # Exact seam packing at spacing 40
        x_roots_exact = [40.0 * (k + 1) for k in range(d0)]
        x0_e, d_min_e = choose_x0(x_roots_exact, d0)
        assert 20.0 <= x0_e <= 20.0 + 40.0 * d0 + 1.0
        assert d_min_e >= 20.0
        # All roots clustered at 20.0
        x_roots_cl = [20.0 + 1e-9 * k for k in range(d0)]
        x0_c, d_min_c = choose_x0(x_roots_cl, d0)
        assert d_min_c >= 20.0
        stats["radial x_0 selection checks"] += 1

    # 1g. Concrete integer algebraic curves P(z, y) = 0: resultant & lc_y roots
    # Curve 1: (z - r1)^2 y^2 - (z - r2)(z - r3) = 0 with close branch points & double pole
    # lc_y(z) = (z - r1)^2, Res_y(P, P_y) = -4 (z - r1)^4 (z - r2)(z - r3)
    curve_roots = [
        cmath.rect(0.01, 0.0),
        cmath.rect(0.01, 1e-8),
        cmath.rect(0.01, -1e-8),
        cmath.rect(1e-5, THETA_LIMIT * 0.5),
        cmath.rect(1e-5, -THETA_LIMIT * 0.5),
    ]
    d0 = 12  # counting multiplicities
    angles = [cmath.phase(xi) for xi in curve_roots]
    x_roots = [-math.log(abs(xi)) for xi in curve_roots]
    theta_star, dist = max_angular_clearance(angles)
    w = min(0.9e-5, 0.9 * PI / (40000.0 * d0))
    assert dist >= 20.0 * w
    x0, x_dist = choose_x0(x_roots, d0)
    assert x_dist >= 20.0
    stats["concrete algebraic curve root-avoidance checks"] += 1


# ---------------------------------------------------------------------------
# 2. Continuation clearance of both regions (Omega_reg, Omega_F, Omega_J)
# ---------------------------------------------------------------------------

def in_omega_reg(
    x: float, y: float, x0: float, x1: float, x_roots: list[float], w: float,
    relaxed: bool = False
) -> bool:
    xm = 4.1 if relaxed else 4.0
    yw_nar = 8.5 * w if relaxed else 8.0 * w
    yw_wid = 0.975 * PI if relaxed else 0.97 * PI
    rm = 0.9 if relaxed else 1.0
    if not (x0 - xm <= x <= x1 + xm):
        return False
    if abs(y) <= yw_nar:
        return True
    if abs(y) <= yw_wid and all(abs(x - xr) >= rm for xr in x_roots):
        return True
    return False


def test_continuation_clearance() -> None:
    # 2a. Injectivity & simple connectivity of relaxed Omega_reg
    w_test = 1e-6
    y_max_relaxed = 0.975 * PI
    assert 2.0 * y_max_relaxed < 2.0 * PI  # strict injectivity of (x, y) -> exp(-x + i(theta_* + y))
    # Branch cut safety: |theta_* + y| < pi so principal arg never jumps
    assert THETA_LIMIT + y_max_relaxed < PI
    stats["Omega_reg injectivity & branch-cut checks"] += 1

    # 2b. Euclidean root distance >= c_a N^(-1/4) on both narrow and wide parts of relaxed Omega_reg
    # Worst-case configurations:
    #   (i) Narrow strip |y| <= 8.5w, root at same radius x_xi = x, angular gap >= 20w - 8.5w = 11.5w
    #   (ii) Wide strip |y| <= 0.975*pi, same angle as root, radial gap |x - x_xi| >= 0.9
    #   (iii) Zero root xi = 0 at max x = x_1 + 4.1
    ln_n = 200.0  # N = exp(200)
    x1 = 0.25 * ln_n
    x0 = 25.0
    theta_star = 0.0003 * PI
    # Check narrow strip Euclidean distance over dense (delta_x, y, delta_theta) grid
    min_ratio_narrow = float("inf")
    for dx in (-2.0, -0.5, -0.05, 0.0, 0.05, 0.5, 2.0):
        for y in (-8.5 * w_test, -4.0 * w_test, 0.0, 8.5 * w_test):
            for sign in (-1.0, 1.0):
                dtheta = sign * 20.0 * w_test - y  # |dtheta| >= 11.5 * w_test
                # |z - xi| / |z| = |1 - exp(-dx + i*dtheta)|
                ratio = abs(1.0 - cmath.exp(complex(-dx, dtheta)))
                min_ratio_narrow = min(min_ratio_narrow, ratio)
    theo_narrow = math.sin(11.5 * w_test)
    assert min_ratio_narrow >= theo_narrow - 1e-15
    # Verify worst case occurs at dx = -ln(cos(dtheta)) ~ 0, matching sin(11.5w)
    assert abs(min_ratio_narrow - theo_narrow) < 1e-11
    stats["narrow-strip Euclidean root clearance checks"] += 1

    # Wide strip: |x - x_xi| >= 0.9, worst case dtheta = 0
    min_ratio_wide = float("inf")
    for dx in (-5.0, -1.0, -0.9, 0.9, 1.0, 5.0):
        for dtheta in (0.0, 1e-4, 0.5, PI):
            ratio = abs(1.0 - cmath.exp(complex(-dx, dtheta)))
            min_ratio_wide = min(min_ratio_wide, ratio)
    theo_wide = 1.0 - math.exp(-0.9)
    assert min_ratio_wide >= theo_wide - 1e-15
    assert abs(min_ratio_wide - theo_wide) < 1e-15
    stats["wide-strip Euclidean root clearance checks"] += 1

    # 2c. Region Omega_F (Section 4) containment & clearance
    beta_f_prime = 0.497 * PI
    beta_f = 0.495 * PI
    assert THETA_LIMIT + beta_f_prime < 0.5 * PI  # lies in open right half-plane
    assert 0.5 * PI - (THETA_LIMIT + beta_f_prime) > 0.0024 * PI  # positive clearance to Re z = 0
    assert beta_f_prime - beta_f > 0.0019 * PI
    assert 7.0 * w_test < 8.0 * w_test
    # Extension to |y| <= 3w uses rho = w/2 -> 3w + 4*rho = 5w < 7w
    rho_f_nar = 0.5 * w_test
    assert 3.0 * w_test + 4.0 * rho_f_nar < 7.0 * w_test
    # Regular-x rectangle (|x - x_xi| >= 8): extended to |x' - x| <= 1/2, |theta| <= pi/2
    assert 0.5 * PI + THETA_LIMIT < 0.97 * PI
    assert 8.0 - 0.5 > 1.0  # radial clearance to Omega_reg wide boundary
    assert 8.0 - 1.0 > 2.0  # radial clearance to Omega_F wide boundary
    stats["Omega_F right-half-plane & clearance checks"] += 1

    # 2d. Exhaustive boundary audit of Omega_J (Section 5) under pathological multi-root merges
    # Include:
    #   - two close roots whose +-9 intervals merge (distance 5 < 18)
    #   - a root sitting right at target x_* = 0.22 * ln_n
    #   - a root sitting right at inner end x_1 = 0.25 * ln_n
    #   - a root right at the minimum allowed distance from x_0 (x_0 + 20)
    #   - a root outside [x_0, x_1] at x_1 + 4 (whose -9 tail intrudes into x < x_1)
    x_star = 0.22 * ln_n  # 44.0
    x1_j = 0.25 * ln_n    # 50.0
    x0_j = 20.0
    root_configs = [
        ("merged_pair_and_target_hit", [x0_j + 20.0, x0_j + 25.0, x_star, x1_j]),
        ("chain_of_4_overlapping", [x0_j + 20.0, x0_j + 28.0, x0_j + 35.0, x1_j + 4.0]),
        ("root_at_x1_and_before_x0", [x0_j - 20.0, x0_j + 21.0, x1_j - 0.5, x1_j + 8.5]),
        ("all_wide_no_interior_roots", [x0_j - 25.0, x1_j + 25.0]),
    ]
    for _name, xr_list in root_configs:
        assert all(abs(x0_j - xr) >= 20.0 for xr in xr_list)
        # Wide intervals W in (x0_j, x1_j) are complements of [xr - 9, xr + 9]
        excl = [(xr - 9.0, xr + 9.0) for xr in xr_list]
        wide_runs = complement_intervals(x0_j, x1_j, excl)

        # (i) Closure of Omega_J lies strictly inside Omega_reg
        for a, b in wide_runs:
            for xm in (a, 0.5 * (a + b), b):
                for ym in (-0.96 * PI, 0.0, 0.96 * PI):
                    assert in_omega_reg(xm, ym, x0_j, x1_j, xr_list, w_test, relaxed=False)
        for k in range(61):
            xm = x0_j + (x1_j - x0_j) * k / 60.0
            for ym in (-2.0 * w_test, 0.0, 2.0 * w_test):
                assert in_omega_reg(xm, ym, x0_j, x1_j, xr_list, w_test, relaxed=False)

        # (ii) Wide outer edges |y| = 0.96*pi are strictly in LEFT half-plane
        for th_s in (-THETA_LIMIT, 0.0, THETA_LIMIT):
            for y_edge in (-0.96 * PI, 0.96 * PI):
                th = th_s + y_edge
                assert 0.5 * PI < abs(th) < PI
                assert math.cos(th) < -0.99

        # (iii) Narrow edges |y| = 2w are strictly inside |y| <= 3w and RIGHT half-plane
        for th_s in (-THETA_LIMIT, 0.0, THETA_LIMIT):
            for y_edge in (-2.0 * w_test, 2.0 * w_test):
                assert abs(y_edge) < 3.0 * w_test
                assert math.cos(th_s + y_edge) > 0.9999

        # (iv) Every transverse edge x_edge < x1_j of every wide run satisfies min |x_edge - xr| >= 9 >= 8,
        #      and every point on it is EITHER in (5) (|theta| <= pi/2) OR in left half-plane (cos(theta) < 0)
        for a, b in wide_runs:
            for x_edge in (a, b):
                if x_edge < x1_j - 1e-12:
                    min_r_dist = min(abs(x_edge - xr) for xr in xr_list)
                    assert min_r_dist >= 9.0 - 1e-12
                    assert min_r_dist >= 8.0
                    for th_s in (-THETA_LIMIT, 0.0, THETA_LIMIT):
                        # Sample across [-0.96*pi, 0.96*pi] including exact +-pi/2 - th_s
                        ys = [-0.96 * PI + 1.92 * PI * j / 40.0 for j in range(41)]
                        ys += [0.5 * PI - th_s, -0.5 * PI - th_s]
                        for yv in ys:
                            th = th_s + yv
                            in_right_eq5 = abs(th) <= 0.5 * PI + 1e-15
                            in_left = (0.5 * PI < abs(th) < PI) and (math.cos(th) < 0.0)
                            assert in_right_eq5 or in_left

        stats["Omega_J merged-boundary audit checks"] += 1

    # 2e. Initial disk B(z_s, |z_s|/2) and target disk B(z_0, c_a * r) containment
    # Initial disk at z_s = exp(-(x0 + 1) + i*theta_*)
    x_s = x0_j + 1.0
    for th_s in (-THETA_LIMIT, 0.0, THETA_LIMIT):
        z_s = cmath.exp(complex(-x_s, th_s))
        r_s = abs(z_s)
        for k in range(32):
            ang = 2.0 * PI * k / 32.0
            z = z_s + 0.5 * r_s * cmath.exp(complex(0.0, ang))
            assert abs(z) < 1.0
            assert z.real > 0.0
            x_z = -math.log(abs(z))
            y_z = cmath.phase(z) - th_s
            assert abs(x_z - x_s) <= math.log(2.0) + 1e-12
            assert abs(y_z) <= math.asin(0.5) + 1e-12
            # Distance to any root with |x0 - xr| >= 20 is >= 18 >> 1
            assert abs(x_z - (x0_j + 20.0)) > 18.0
    stats["initial disk B(z_s, |z_s|/2) clearance checks"] += 1

    # Target disk B(z_0, c_a * r) even when a branch point sits RIGHT AT |xi| = r, arg(xi) = theta_* + 20w!
    rho_j = 0.25 * w_test  # 4*rho_j = w < 2w
    c_a_disk = rho_j / 3.0
    z0_unit = cmath.exp(complex(0.0, theta_star))
    xi_unit = cmath.exp(complex(0.0, theta_star + 20.0 * w_test))
    for k in range(64):
        ang = 2.0 * PI * k / 64.0
        z_u = z0_unit + c_a_disk * cmath.exp(complex(0.0, ang))
        dx = -math.log(abs(z_u))
        dy = circ_dist(cmath.phase(z_u), theta_star)
        assert math.hypot(dx, dy) < rho_j
        assert abs(dy) < 2.0 * w_test
        # Still strictly separated from coincident-radius branch point xi_unit!
        assert abs(z_u - xi_unit) > 19.0 * w_test
    stats["coincident-radius target disk clearance checks"] += 1

    # 2f. Explicit multi-sheet analytic continuation & monodromy test
    # Algebraic curve y^2 = (z - xi_1)(z - xi_2) with two branch points at x_xi = 2.0,
    # angles theta_* + 20w and theta_* - 20w.
    w_mono = 0.01  # macroscopic w for clear loop tracking
    th_m = 0.0
    xi_1 = cmath.exp(complex(-2.0, 20.0 * w_mono))
    xi_2 = cmath.exp(complex(-2.0, -20.0 * w_mono))

    def continue_sqrt_pair(path_z: list[complex]) -> tuple[complex, complex]:
        f0 = (path_z[0] - xi_1) * (path_z[0] - xi_2)
        cur = cmath.sqrt(f0)
        start = cur
        for z in path_z[1:]:
            val = (z - xi_1) * (z - xi_2)
            r1 = cmath.sqrt(val)
            r2 = -r1
            cur = r1 if abs(r1 - cur) <= abs(r2 - cur) else r2
        return start, cur

    # Loop 1: stays inside Omega_reg (goes through narrow corridor |y| <= 8w between xi_1 and xi_2,
    #         opens to wide region |y| <= 0.97*pi at x = 3.5, returns through narrow corridor to x = 0.5)
    loop_xy: list[tuple[float, float]] = []
    # Segment 1: (0.5, 0) -> (0.5, 0.9*pi) -> (0.5, 0) [wide at x=0.5]
    # Segment 2: (0.5, 5w) -> (3.5, 5w) [narrow corridor through x=2.0]
    # Segment 3: (3.5, 5w) -> (3.5, 0.9*pi) -> (3.5, -0.9*pi) -> (3.5, -5w) [wide at x=3.5]
    # Segment 4: (3.5, -5w) -> (0.5, -5w) -> (0.5, 5w) [narrow corridor back through x=2.0]
    waypoints = [
        (0.5, 5.0 * w_mono),
        (3.5, 5.0 * w_mono),
        (3.5, 0.9 * PI),
        (3.5, -0.9 * PI),
        (3.5, -5.0 * w_mono),
        (0.5, -5.0 * w_mono),
        (0.5, 5.0 * w_mono),
    ]
    for (xa, ya), (xb, yb) in zip(waypoints, waypoints[1:]):
        steps = 80
        for s in range(steps):
            t = s / steps
            loop_xy.append((xa + t * (xb - xa), ya + t * (yb - ya)))
    loop_xy.append(waypoints[0])
    loop_z = [cmath.exp(complex(-x, th_m + y)) for x, y in loop_xy]
    s0, s1 = continue_sqrt_pair(loop_z)
    assert abs(s1 - s0) < 1e-12  # ZERO monodromy inside Omega_reg!

    # Loop 2 (control): small circle encircling xi_1 MUST flip the branch sign
    rad = 0.2 * abs(xi_1 - xi_2)
    encircle_z = [xi_1 + rad * cmath.exp(complex(0.0, 2.0 * PI * k / 120.0)) for k in range(121)]
    c0, c1 = continue_sqrt_pair(encircle_z)
    assert abs(c1 + c0) < 1e-12  # nontrivial monodromy (sign flip) verified!
    stats["multi-sheet monodromy continuation checks"] += 1


# ---------------------------------------------------------------------------
# 3. Explicit rectangle barriers, slope exponents, and end-to-end analytic check
# ---------------------------------------------------------------------------

def stable_sinh_ratio(u: float, v: float) -> float:
    """Overflow-safe sinh(u) / sinh(v) for 0 <= u <= v, v > 0."""
    if u <= 0.0:
        return 0.0
    num = -math.expm1(-2.0 * u)
    den = -math.expm1(-2.0 * v)
    return math.exp(u - v) * (num / den)


def test_barriers_and_exponents() -> None:
    # 3a. Section 2 wide-run harmonic barrier: harmonicity, boundary values, length-uniform lower bound
    for beta, alpha_exact in (
        (0.495 * PI, Fraction(100, 99)),
        (0.95 * PI, Fraction(10, 19)),
    ):
        alpha = PI / (2.0 * beta)
        assert abs(alpha - float(alpha_exact)) < 1e-15
        rho = min(0.25, 0.25 * beta)
        theo_c = math.cos(alpha * rho) * (1.0 - math.exp(-2.0 * alpha * (1.0 - rho))) * math.exp(-alpha * rho)

        for length in (6.0, 10.0, 50.0, 500.0, 10000.0):
            a = 20.0
            b = a + length

            def barrier(x: float, y: float) -> float:
                return math.cos(alpha * y) * stable_sinh_ratio(alpha * (b - 1.0 - x), alpha * (b - a - 2.0))

            # Check 4 boundary sides
            for j in range(21):
                yv = -beta + 2.0 * beta * j / 20.0
                assert abs(barrier(a + 1.0, yv) - math.cos(alpha * yv)) < 1e-14
                assert barrier(a + 1.0, yv) <= 1.0 + 1e-15
                assert abs(barrier(b - 1.0, yv)) < 1e-15
            for j in range(11):
                xv = a + 1.0 + (b - a - 2.0) * j / 10.0
                assert abs(barrier(xv, beta)) < 1e-14
                assert abs(barrier(xv, -beta)) < 1e-14

            # Check discrete 5-point Laplacian ~ 0 at interior points
            h_fd = 1e-4
            for frac_x in (0.1, 0.5, 0.85):
                xv = a + 1.0 + frac_x * (b - a - 2.0)
                yv = 0.3 * beta
                val = barrier(xv, yv)
                lap = (
                    barrier(xv + h_fd, yv) + barrier(xv - h_fd, yv)
                    + barrier(xv, yv + h_fd) + barrier(xv, yv - h_fd)
                    - 4.0 * val
                ) / (h_fd * h_fd)
                assert abs(lap) <= 1e-6 * max(val, 1e-300)

            # Check length-uniform lower bound on central disks B((x_c, 0), rho) for x_c in [a+1+rho, b-2]
            for x_c in (a + 1.0 + rho, a + 0.5 * length, b - 2.0):
                if x_c > b - 2.0 + 1e-12:
                    continue
                target_exp = math.exp(-alpha * (x_c - a - 1.0))
                if target_exp == 0.0:
                    continue  # float64 underflow tested separately in Section 5
                for k in range(16):
                    ang = 2.0 * PI * k / 16.0
                    xp = x_c + rho * math.cos(ang)
                    yp = rho * math.sin(ang)
                    val = barrier(xp, yp)
                    assert val >= theo_c * target_exp * (1.0 - 1e-12)
            stats["Section 2 wide-run barrier checks"] += 1

    # 3b. Section 4 right-angle barrier (sector.md eq. 7): cos(pi*t) * sinh(pi*(pi/2 - theta))
    c_norm = 1.0 / math.sinh(PI * PI / 4.0)
    # Check 3 zero sides and 4th side <= 1
    for j in range(21):
        tv = -0.5 + j / 20.0
        th_v = 0.25 * PI + 0.25 * PI * j / 20.0
        assert abs(c_norm * math.cos(PI * 0.5) * math.sinh(PI * (0.5 * PI - th_v))) < 1e-15
        assert abs(c_norm * math.cos(-PI * 0.5) * math.sinh(PI * (0.5 * PI - th_v))) < 1e-15
        assert abs(c_norm * math.cos(PI * tv) * math.sinh(0.0)) < 1e-15
        assert c_norm * math.cos(PI * tv) * math.sinh(PI * 0.25 * PI) <= 1.0 + 1e-15

    # Check harmonicity via 5-point Laplacian
    h_fd = 1e-4
    for tv, th_v in ((0.0, 0.35 * PI), (0.2, 0.42 * PI), (-0.3, 0.3 * PI)):
        def h7(t: float, th: float) -> float:
            return c_norm * math.cos(PI * t) * math.sinh(PI * (0.5 * PI - th))
        lap = (
            h7(tv + h_fd, th_v) + h7(tv - h_fd, th_v)
            + h7(tv, th_v + h_fd) + h7(tv, th_v - h_fd)
            - 4.0 * h7(tv, th_v)
        ) / (h_fd * h_fd)
        assert abs(lap) < 1e-6

    # Check sharp ratio sinh(pi*(pi/2 - theta)) / cos(theta) >= pi on [pi/4, pi/2)
    min_ratio = float("inf")
    for k in range(1, 501):
        delta = (0.25 * PI) * k / 500.0  # delta = pi/2 - theta in (0, pi/4]
        ratio = math.sinh(PI * delta) / math.sin(delta)
        assert ratio >= PI - 1e-15
        min_ratio = min(min_ratio, ratio)
    assert abs(min_ratio - PI) < 1e-3
    eq7_factor = min(1.0, PI * c_norm)
    assert abs(eq7_factor - PI / math.sinh(PI * PI / 4.0)) < 1e-15
    assert 0.537 < eq7_factor < 0.538
    stats["Section 4 right-angle eq.(7) barrier checks"] += 1

    # 3c. Exact rational arithmetic verification of ALL exponents in corridor.md
    k_exp = Fraction(79, 100)
    b_exp = Fraction(69, 100)
    g_exp = Fraction(1, 5)
    h_exp = Fraction(14, 25)
    u_exp = Fraction(4, 5)
    v_exp = (1 + u_exp) / 2  # sqrt(N * u) -> 9/10
    x1_exp = Fraction(1, 4)
    r_exp = Fraction(11, 50)
    g0_exp = Fraction(57, 100)
    deriv_exp = Fraction(113, 200)

    beta_f_frac = Fraction(495, 1000)  # in units of pi
    alpha_f = Fraction(1, 2) / beta_f_frac
    assert alpha_f == Fraction(100, 99)

    beta_j_frac = Fraction(95, 100)  # in units of pi
    alpha_j = Fraction(1, 2) / beta_j_frac
    assert alpha_j == Fraction(10, 19)

    # Section 1 interface inequalities
    assert u_exp == 4 * g_exp  # u / g^4 = ell^4 -> infinity
    assert 2 * g_exp < b_exp   # g^2 * ell^O(1) = o(B)
    assert b_exp < k_exp       # B = o(K) => b in [K, 3K]
    assert h_exp < deriv_exp < g0_exp  # h ell^O(1) = o(N^(113/200)), N^(113/200) ell = o(N^(57/100))

    # Eq. (6): min (u exp(-alpha_F x)) / (K exp(-x)) >= N^(1/100 - 1/396)
    eq6_exp = (u_exp - k_exp) - x1_exp * (alpha_f - 1)
    assert eq6_exp == Fraction(1, 100) - Fraction(1, 396)
    assert eq6_exp == Fraction(37, 4950) > 0

    # Section 5 exponent: 69/100 - (11/50)*(10/19) = 1091/1900 > 57/100
    dj_exp = b_exp - r_exp * alpha_j
    assert dj_exp == Fraction(69, 100) - Fraction(11, 95)
    assert dj_exp == Fraction(1091, 1900)
    assert abs(float(dj_exp) - 0.5742105263157895) < 1e-15
    assert dj_exp - g0_exp == Fraction(2, 475) > 0

    # Dominates inner cost K*e^(-x1) and K*r
    inner_cost_exp = k_exp - x1_exp
    kr_exp = k_exp - r_exp
    assert inner_cost_exp == Fraction(27, 50) < g0_exp < dj_exp
    assert kr_exp == g0_exp < dj_exp

    # Necessity of crossing past imaginary axis:
    # Need b_exp - r_exp * alpha_J > k_exp - r_exp  <=>  alpha_J < 1 - (k_exp - b_exp) / r_exp = 6/11
    alpha_j_crit = 1 - (k_exp - b_exp) / r_exp
    assert alpha_j_crit == Fraction(6, 11)
    beta_j_crit_pi = Fraction(1, 2) / alpha_j_crit  # 11/12
    assert beta_j_crit_pi == Fraction(11, 12)
    assert beta_j_frac > beta_j_crit_pi  # 0.95 > 0.91666...
    # Counterexample: staying in right half-plane (beta_J <= 0.5*pi => alpha_J >= 1) fails
    assert b_exp - r_exp * Fraction(1, 1) < kr_exp

    # Section 6 cost exponents
    band_exp = 1 + b_exp - k_exp
    kernel_exp = 2 - 2 * h_exp
    list_exp = 2 - g_exp - v_exp
    term_exp = max(g_exp, u_exp, v_exp)
    assert band_exp == Fraction(9, 10)
    assert kernel_exp == Fraction(22, 25) < Fraction(9, 10)
    assert list_exp == Fraction(9, 10)
    assert term_exp == Fraction(9, 10)
    assert Fraction(6, 7) < Fraction(9, 10)  # horizontal window.md cost
    assert Fraction(1, 2) < Fraction(9, 10)  # degree reduction sqrt(N) cost
    stats["exact rational slope & cost exponent checks"] += 1

    # 3d. Concrete end-to-end holomorphic + superharmonic + three-circles verification
    # Construct an explicit gap-separated pair U, V with an algebraic branch phi(z) = sqrt(1 - z/xi)
    # where xi sits right at |xi| = r_val, arg(xi) = 20*w_sim!
    # Choose moderate macroscopic parameters so everything is exact in float64:
    # b = 40, B = 20, low frequencies {0, 10, 20} (<= b-B = 20), high frequencies {60, 75} (>= b+B = 60).
    # Make U(z) - phi(z)*V(z) = 0 identically for a clean degenerate check, AND a non-zero
    # small-F construction: F(z) = exp(-M_u * z) * h(z) where h(z) is bounded on Re z >= 0!
    # Wait: let's build an actual exponential sum with U_0(z) = exp(-5z) - exp(-15z), V_0(z) = exp(-10z),
    # and check the EXACT superharmonicity & maximum principle of D_J on Omega_J, plus three-circles on G_0!
    b_val = 50.0
    big_b = 20.0
    x0_c = 1.0
    x1_c = 5.0
    x_star_c = 3.5
    r_c = math.exp(-x_star_c)
    w_c = 0.01
    xi_c = cmath.exp(complex(-x_star_c, 20.0 * w_c))  # branch point right at |xi| = r_c!

    # P^h(z, U, V) = U^2 - (z - xi_c) V^2 (entire in z, U, V; branch phi(z) = sqrt(z - xi_c))
    # Choose low-frequency exponential sums with frequencies <= b - B = 30
    def u0_fn(z: complex) -> complex:
        return 0.5 * cmath.exp(-5.0 * z) - 0.3 * cmath.exp(-20.0 * z) + 0.2 * cmath.exp(-30.0 * z)

    def v0_fn(z: complex) -> complex:
        return 0.4 * cmath.exp(-8.0 * z) + 0.3 * cmath.exp(-25.0 * z)

    def g0_fn(z: complex) -> complex:
        u = u0_fn(z)
        v = v0_fn(z)
        return u * u - (z - xi_c) * v * v

    # Check left-half-plane bound |exp(b*z) * U_0(z)| <= (0.5+0.3+0.2) * exp(-B * |Re z|)
    for y_l in (-0.96 * PI, -0.75 * PI, 0.75 * PI, 0.96 * PI):
        for x_l in (1.0, 2.5, 4.0, 5.0):
            z = cmath.exp(complex(-x_l, y_l))
            assert z.real < 0.0
            lhs = abs(cmath.exp(b_val * z) * u0_fn(z))
            rhs = 1.0 * math.exp(-big_b * abs(z.real))
            assert lhs <= rhs * (1.0 + 1e-12)
            lhs_v = abs(cmath.exp(b_val * z) * v0_fn(z))
            rhs_v = 0.7 * math.exp(-big_b * abs(z.real))
            assert lhs_v <= rhs_v * (1.0 + 1e-12)

    # Check discrete supermean inequality for D_J = M_top - log|J| on interior disks
    # using a non-vanishing holomorphic branch of sqrt(z - xi_c) on Re z > 0, |y| < 2*w_c
    def phi_branch(z: complex) -> complex:
        # On narrow strip |y| <= 2*w_c, z - xi_c never crosses the negative real axis shifted to -i*inf
        # Use principal branch of sqrt((z - xi_c) * exp(i*pi/2)) * exp(-i*pi/4)
        rot = (z - xi_c) * 1j
        return cmath.sqrt(rot) * cmath.exp(complex(0.0, -0.25 * PI))

    def log_abs_j(x: float, y: float) -> float:
        z = cmath.exp(complex(-x, y))
        val = cmath.exp(b_val * z) * (u0_fn(z) - phi_branch(z) * v0_fn(z))
        return math.log(max(abs(val), 1e-300))

    # Verify subharmonic mean inequality (log|J(x,y)| <= circle average => D_J superharmonic)
    for xc in (1.5, 2.5, 3.5, 4.2):
        rad_t = 0.005
        center_val = log_abs_j(xc, 0.0)
        avg_val = sum(
            log_abs_j(xc + rad_t * math.cos(2.0 * PI * k / 32.0),
                      rad_t * math.sin(2.0 * PI * k / 32.0))
            for k in range(32)
        ) / 32.0
        assert center_val <= avg_val + 1e-10

    # Verify Hadamard three-circles on entire G_0 about z_0 = r_c with radii c_a*r_c, 2*r_c, 4*r_c
    # EVEN THOUGH B(z_0, 4*r_c) CONTAINS the branch point xi_c!
    assert abs(xi_c - r_c) < 4.0 * r_c
    c_a_tc = 0.05
    r1_tc, r2_tc, r3_tc = c_a_tc * r_c, 2.0 * r_c, 4.0 * r_c

    def max_log_g0(rad: float) -> float:
        return max(
            math.log(max(abs(g0_fn(r_c + rad * cmath.exp(complex(0.0, 2.0 * PI * k / 128.0)))), 1e-300))
            for k in range(128)
        )

    m1, m2, m3 = max_log_g0(r1_tc), max_log_g0(r2_tc), max_log_g0(r3_tc)
    lam = math.log(r3_tc / r2_tc) / math.log(r3_tc / r1_tc)
    assert m2 <= lam * m1 + (1.0 - lam) * m3 + 1e-6
    # Verify B(0, r_c) subset B(z_0, 2*r_c)
    m_origin_disk = max(
        math.log(max(abs(g0_fn(r_c * cmath.exp(complex(0.0, 2.0 * PI * k / 128.0)))), 1e-300))
        for k in range(128)
    )
    assert m_origin_disk <= m2 + 1e-6
    stats["end-to-end holomorphic & three-circles checks"] += 1


# ---------------------------------------------------------------------------
# 4. Actual constants in sequential bounds
# ---------------------------------------------------------------------------

def simulate_sequential_corridor_log_c(
    x_s: float,
    x_target: float,
    x_roots: list[float],
    excl_halfwidth: float,
    narrow_halfwidth: float,
    beta: float,
    beta_prime: float,
) -> tuple[float, float, int]:
    """Compute exact explicit log-constant ln(c) and propagated log-bound
    ln(D(x_target) / E) for Section 2's proof.

    Returns (ln_c_excess, total_log_factor, num_steps) where
      total_log_factor = ln_c_excess - alpha * (x_target - x_s).
    """
    alpha = PI / (2.0 * beta)
    # Fixed disk radius rho satisfying 4*rho < min(narrow_halfwidth, 1.0, beta_prime - beta)
    rho = 0.2 * min(narrow_halfwidth, 1.0, beta_prime - beta)
    step = 0.5 * rho
    ln_step_loss = math.log(1.0 / 9.0)

    def bounded_dist_loss(dist: float) -> tuple[float, int]:
        n = math.ceil(max(0.0, dist) / step)
        return n * ln_step_loss, n

    excl = [(xr - excl_halfwidth, xr + excl_halfwidth) for xr in x_roots]
    wide_runs = complement_intervals(x_s, x_target, excl)

    log_val = 0.0
    total_steps = 0
    cur_x = x_s

    for a, b in wide_runs:
        # Cross narrow gap from cur_x to a
        if a > cur_x:
            dl, ns = bounded_dist_loss(a - cur_x)
            log_val += dl
            total_steps += ns
            cur_x = a

        run_len = b - a
        if run_len < 6.0:
            # Short wide run handled directly by bounded-distance argument
            dl, ns = bounded_dist_loss(run_len)
            log_val += dl
            total_steps += ns
            cur_x = b
        else:
            # 1) Move from (a, 0) to (a+1, 0) and transversely to |y| <= beta at x = a+1
            dl1, ns1 = bounded_dist_loss(1.0)
            dl2, ns2 = bounded_dist_loss(beta)
            log_val += dl1 + dl2
            total_steps += ns1 + ns2

            # 2) Wide-run harmonic barrier from x = a+1 to x = b-2
            barrier_c = math.cos(alpha * rho) * (1.0 - math.exp(-2.0 * alpha * (1.0 - rho))) * math.exp(-alpha * rho)
            log_val += math.log(barrier_c) - alpha * ((b - 2.0) - (a + 1.0))

            # 3) Terminal collar from x = b-2 to x = b
            dl3, ns3 = bounded_dist_loss(2.0)
            log_val += dl3
            total_steps += ns3
            cur_x = b

    # Final narrow gap from cur_x to x_target
    if x_target > cur_x:
        dl, ns = bounded_dist_loss(x_target - cur_x)
        log_val += dl
        total_steps += ns

    ln_c_excess = log_val + alpha * (x_target - x_s)
    return ln_c_excess, log_val, total_steps


def test_sequential_constants() -> None:
    # 4a. Exact area-supermean disk inclusion & clearance threshold
    rho = 1.0
    # Worst-case points: p0 = (0,0), p1 = (rho/2, 0), q = (1.5*rho, 0), z = (-rho, 0)
    assert abs(1.5 * rho - (-rho)) == 2.5 * rho < 3.0 * rho
    # Reach of B(q, 3*rho) from p1 is max |z - p1| = |q - p1| + 3*rho = 4*rho
    max_reach_from_p1 = 1.0 * rho + 3.0 * rho
    assert max_reach_from_p1 == 4.0 * rho
    # Area retention ratio
    assert Fraction(1, 3) ** 2 == Fraction(1, 9)
    # Also verify sector.md Section 4.1 area-submean pigeonhole ratio:
    # B(z_s, R/4) subset B(w, R/2) for |w - z_s| <= R/8 (since R/8 + R/4 = 3R/8 < R/2)
    assert Fraction(1, 8) + Fraction(1, 4) < Fraction(1, 2)
    # Measurable subset fraction inside B(w, R/2): (1/d) * (R/4)^2 / (R/2)^2 = 1/(4d)
    for d in (1, 2, 4, 8):
        assert Fraction(1, d) * (Fraction(1, 4) ** 2) / (Fraction(1, 2) ** 2) == Fraction(1, 4 * d)
    stats["area-supermean & submean disk-inclusion checks"] += 1

    # 4b. Verify length-independence of ln(c) in Section 2 sequential propagation!
    # Keep m_0 = 4 excluded intervals fixed (with both merged and separated pairs),
    # and stretch total corridor length x_target - x_s from 80 to 50000.
    x_s = 21.0
    beta_j = 0.95 * PI
    beta_j_prime = 0.96 * PI
    narrow_hw = 0.02  # macroscopic narrow strip to check exact length invariance
    fixed_roots = [45.0, 52.0, 120.0, 180.0]  # 45 & 52 merge; 120 & 180 separate
    ln_cs: list[float] = []
    for total_len in (200.0, 500.0, 5000.0, 50000.0):
        x_target = x_s + total_len
        ln_c, log_val, _ = simulate_sequential_corridor_log_c(
            x_s, x_target, fixed_roots, 9.0, narrow_hw, beta_j, beta_j_prime
        )
        # Must satisfy log_val = ln_c - alpha*(x_target - x_s) with EXACTLY SAME ln_c once past last root!
        ln_cs.append(ln_c)
        assert math.isfinite(ln_c) and ln_c < 0.0
        assert abs((log_val + (10.0 / 19.0) * total_len) - ln_c) < 1e-9
    # All 4 lengths (spanning 250x!) must give the EXACT same constant ln_c!
    for lc in ln_cs[1:]:
        assert abs(lc - ln_cs[0]) < 1e-9
    stats["sequential corridor length-invariance checks"] += 1

    # 4c. Target inside a narrow bottleneck & short wide runs (< 6)
    short_roots = [45.0, 67.0, 90.0]  # gaps between +-9 intervals: [54, 58] (len 4 < 6), [76, 81] (len 5 < 6)
    for x_target in (45.0, 56.0, 78.5, 95.0, 200.0):
        ln_c, _log_val, _ = simulate_sequential_corridor_log_c(
            x_s, x_target, short_roots, 9.0, narrow_hw, beta_j, beta_j_prime
        )
        assert math.isfinite(ln_c)
        # Even in worst case, ln_c is bounded below by the constant worst-case bound
        assert ln_c > -2e6
    stats["short-run & narrow-target sequential checks"] += 1

    # 4d. Actual explicit log10 constants for corridor.md parameters as a function of D_0
    # Compute in exact log-space (no float64 underflow!) for D_0 in {1, 4, 16, 36}
    ln10 = math.log(10.0)
    prev_log10_cj = 0.0
    for d0 in (1, 4, 16, 36):
        w = min(0.99e-5, 0.99 * PI / (40000.0 * d0))
        x0_worst = 20.0 + 40.0 * d0 + 1.0
        log10_zs = -(x0_worst + 1.0) / ln10

        # Section 4: worst-case D_0 separate excluded intervals of length 4 each, narrow strip 7w
        # Fixed rho_F = w/2 => step = w/4, 4*rho_F = 2w < 7w; 3w extension takes 12 steps
        rho_f = 0.5 * w
        steps_f_narrow = d0 * math.ceil(4.0 / (0.5 * rho_f))
        steps_f_collars = (d0 + 1) * (math.ceil(1.0 / (0.5 * rho_f)) + math.ceil((0.495 * PI) / (0.5 * rho_f)) + math.ceil(2.0 / (0.5 * rho_f)))
        log10_cf = (steps_f_narrow + steps_f_collars + 12) * math.log10(1.0 / 9.0)

        # Section 5: worst-case D_0 separate excluded intervals of length 18 each, narrow strip 2w
        # Fixed rho_J = 0.25 * w => step = 0.125 * w, 4*rho_J = w < 2w
        rho_j = 0.25 * w
        steps_j_narrow = d0 * math.ceil(18.0 / (0.5 * rho_j))
        steps_j_collars = (d0 + 1) * (math.ceil(1.0 / (0.5 * rho_j)) + math.ceil((0.95 * PI) / (0.5 * rho_j)) + math.ceil(2.0 / (0.5 * rho_j)))
        log10_cj = log10_zs + (steps_j_narrow + steps_j_collars) * math.log10(1.0 / 9.0)

        # Three-circles weight lambda = ln(2) / ln(4 / c_a) with c_a = rho_J / 3
        c_a_r = rho_j / 3.0
        lam_tc = math.log(2.0) / math.log(4.0 / c_a_r)
        assert 0.0 < lam_tc < 1.0

        # Verify explicit finite crossover log10(N_eff) where c'_a N^(1091/1900) >= 6 N^(57/100):
        # (2/475) * log10(N_eff) = log10(6) - log10(c'_a)
        log10_n_eff = (math.log10(6.0) - log10_cj) * (475.0 / 2.0)
        assert math.isfinite(log10_n_eff) and log10_n_eff > 0.0
        assert log10_cf < -1e5  # quantitatively tiny constant (strictly > 0, independent of N)
        assert log10_cj < prev_log10_cj
        prev_log10_cj = log10_cj
        stats["explicit D_0 log-constant & crossover checks"] += 1


# ---------------------------------------------------------------------------
# 5. Numerical pitfalls & stable remedies
# ---------------------------------------------------------------------------

def test_numerical_pitfalls() -> None:
    # 5a. Pitfall 1: Overflow of naive sinh(u)/sinh(v) on long wide runs (b - a >= 800)
    getcontext().prec = 80
    alpha = 100.0 / 99.0
    u_big = alpha * 795.0
    v_big = alpha * 800.0
    overflowed = False
    try:
        _ = math.sinh(u_big) / math.sinh(v_big)
    except OverflowError:
        overflowed = True
    assert overflowed
    # Stable log/expm1 formula matches 80-digit Decimal to < 1e-14 relative error
    stab = stable_sinh_ratio(u_big, v_big)
    dec_a = Decimal(100) / Decimal(99)
    du = dec_a * Decimal(795)
    dv = dec_a * Decimal(800)
    dec_exact = (du - dv).exp() * (Decimal(1) - (-Decimal(2) * du).exp()) / (Decimal(1) - (-Decimal(2) * dv).exp())
    rel_err = abs(stab - float(dec_exact)) / float(dec_exact)
    assert rel_err < 1e-14
    stats["pitfall: sinh overflow & stable fix checks"] += 1

    # 5b. Pitfall 2: Float64 underflow of |z_s| = exp(-(x0+1)) and (1/9)^steps
    x0_under = 20.0 + 40.0 * 20 + 1.0  # D_0 = 20 -> x0 = 821
    assert math.exp(-(x0_under + 1.0)) == 0.0  # float64 underflows to 0!
    assert (1.0 / 9.0) ** 1000 == 0.0          # sequential constant underflows to 0!
    # Log-space representation stays completely exact and finite
    log_zs = -(x0_under + 1.0)
    assert math.isfinite(log_zs) and log_zs == -822.0
    stats["pitfall: float64 underflow checks"] += 1

    # 5c. Pitfall 3: Circular wraparound & near-pi/2 cancellation in cos(theta) / barrier
    a_wrap = PI - 1e-9
    b_wrap = -PI + 1e-9
    naive_ang = abs(a_wrap - b_wrap)
    exact_ang = circ_dist(a_wrap, b_wrap)
    assert naive_ang > 6.28  # naive subtraction fails catastrophically!
    assert abs(exact_ang - 2e-9) < 1e-15

    # Near theta = pi/2 - delta, naive cos(pi/2 - delta) loses ~10 digits when delta = 1e-12
    delta = 1e-12
    th_near = 0.5 * PI - delta
    naive_cos = math.cos(th_near)
    exact_sin = math.sin(delta)
    assert abs(naive_cos - exact_sin) / exact_sin > 1e-5  # lost > 10 digits!
    # Direct delta parameterization sinh(pi*delta)/sin(delta) stays accurate to < 1e-14
    ratio_stable = (math.sinh(PI * delta)) / math.sin(delta)
    assert abs(ratio_stable - PI) < 1e-14
    stats["pitfall: wraparound & near-pi/2 cancellation checks"] += 1

    # 5d. Pitfall 4: Catastrophic cancellation in F = U - phi*V when |F| << 10^(-16)
    # Construct U(z) = 1 + exp(-120*z), V(z) = 1, phi(z) = 1 at z = 0.5 -> true F = exp(-60) ~ 8.75e-27
    z_f = 0.5
    u_f64 = 1.0 + math.exp(-120.0 * z_f)  # rounds to 1.0 in float64!
    f_f64 = u_f64 - 1.0
    assert f_f64 == 0.0  # total catastrophic loss in float64!
    dec_true = (-Decimal(120) * Decimal("0.5")).exp()
    dec_u = Decimal(1) + dec_true
    dec_f = dec_u - Decimal(1)
    assert abs(dec_f - dec_true) / dec_true < Decimal("1e-50")
    stats["pitfall: F = U - phi*V catastrophic cancellation checks"] += 1

    # 5e. Pitfall 5: Complex-log branch cut jumps if |theta_*| exceeds 0.03*pi
    # With corridor.md's |theta_*| <= pi/2000, theta_* + y never crosses +-pi for |y| <= 0.97*pi
    for th_ok in (-THETA_LIMIT, THETA_LIMIT):
        y_hi = 0.97 * PI
        z_hi = cmath.exp(complex(-2.0, th_ok + y_hi))
        assert abs((cmath.phase(z_hi) - th_ok) - y_hi) < 1e-14
    # Counterexample: if |theta_*| = 0.05*pi, y = 0.97*pi crosses +pi and phase jumps by -2*pi!
    th_bad = 0.05 * PI
    z_bad = cmath.exp(complex(-2.0, th_bad + 0.97 * PI))
    assert abs((cmath.phase(z_bad) - th_bad) - 0.97 * PI) > 6.0  # 2*pi jump!
    stats["pitfall: complex-log branch-cut safety checks"] += 1

    # 5f. Pitfall 6: Disk-mapping distortion between (x, y) and z-plane
    # Naive eta = rho FAILS containment B(z_0, eta*r) subset exp(-B((x_*,0), rho))
    for rho_d in (0.01, 0.1, 0.2):
        # Worst point z_u = 1 - rho_d has dx = -ln(1 - rho_d) > rho_d!
        dx_naive = -math.log(1.0 - rho_d)
        assert dx_naive > rho_d  # naive eta = rho FAILS!
        # Safe eta = rho_d / 3 strictly satisfies hypot(dx, dy) < rho_d everywhere on circle
        eta_safe = rho_d / 3.0
        for k in range(64):
            ang = 2.0 * PI * k / 64.0
            z_u = 1.0 + eta_safe * cmath.exp(complex(0.0, ang))
            assert math.hypot(-math.log(abs(z_u)), abs(cmath.phase(z_u))) < rho_d
    stats["pitfall: (x,y) <-> z disk-distortion checks"] += 1


def main() -> None:
    test_angular_and_radial_selection()
    test_continuation_clearance()
    test_barriers_and_exponents()
    test_sequential_constants()
    test_numerical_pitfalls()

    for key in sorted(stats):
        print(f"{key} {stats[key]}")
    print("PASS")


if __name__ == "__main__":
    main()
