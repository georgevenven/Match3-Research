#!/usr/bin/env python3
"""Standalone stdlib-only finite verification suite for sprint/window.md.

Covers:
  1. Section 1 & 3: Common denominator clearing & polynomial integer heights.
  2. Section 2: Blaschke strip identity/decay, Schwarz interpolation bound,
     moment-shift differential operator, Gaussian Bromwich contour multiplier,
     tail bound, and finite moment-window recovery.
  3. Section 3: Positive-exponent differential annihilation, Rolle zero chain,
     contradiction on large positive gaps, and post-deletion shift into [K, 3K].
  4. Section 3 (eq. 6): Cyclotomic residue vanishing, exact rational RREF of
     the prime-residue incidence matrix A, Gram/Frobenius kernel bound, and
     sparse determining-coordinate reconstruction.
  5. Section 3 (eq. 5) & Transition Band Attacks: Deterministic rational band
     cutoff averaging, transition-band cancellation attack without band reveal,
     and narrow-band Gaussian tail leakage attack.
  6. Section 4: Exact finite completion enumeration, Cauchy-Schwarz list-size
     bound (s' <= 2p/v), F_2 equality fingerprinting, mismatched-suffix exact
     block recovery, and terminal exact-prefix + Taylor + point-location repair.
  7. Section 5: Multi-stage interval overlap <= 2 (tight at 2), block-size
     accounting, and asymptotic parameter balancing at N^(6/7).
  8. Adversarial counterexamples of invalid shortcuts.
"""

from __future__ import annotations

from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

stats: Counter[str] = Counter()


# ---------------------------------------------------------------------------
# Exact arithmetic & linear algebra helpers (stdlib-only)
# ---------------------------------------------------------------------------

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


def primes_up_to(limit: int) -> list[int]:
    return [p for p in range(2, limit + 1) if is_prime(p)]


def lcm_list(vals: list[int]) -> int:
    res = 1
    for v in vals:
        res = math.lcm(res, v)
    return res


def poly_mul_int(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_divmod_monic_int(num: list[int], den: list[int]) -> tuple[list[int], list[int]]:
    """Exact division in Z[X] by a monic polynomial den (den[-1] == 1)."""
    assert den and den[-1] == 1
    rem = list(num)
    deg_d = len(den) - 1
    if len(rem) < len(den):
        return [0], rem
    quot = [0] * (len(rem) - deg_d)
    for i in range(len(rem) - 1, deg_d - 1, -1):
        c = rem[i]
        if c:
            quot[i - deg_d] = c
            for j in range(deg_d + 1):
                rem[i - deg_d + j] -= c * den[j]
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    while len(quot) > 1 and quot[-1] == 0:
        quot.pop()
    return quot, rem


def rref_fraction(rows: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
    """Exact RREF over Q; returns (rref_matrix, pivot_columns)."""
    if not rows:
        return [], []
    m = len(rows)
    n = len(rows[0])
    mat = [list(r) for r in rows]
    pivots: list[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1, 1) / mat[r][c]
        mat[r] = [v * inv for v in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [mat[i][j] - fac * mat[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return mat, pivots


def nullspace_basis_fraction(
    rows: list[list[Fraction]], ncols: int
) -> tuple[list[list[Fraction]], list[int]]:
    """Return (basis_vectors, free_cols). free_cols are determining coords."""
    rref, pivots = rref_fraction(rows)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for f in free_cols:
        vec = [Fraction(0)] * ncols
        vec[f] = Fraction(1)
        for row_idx, pcol in enumerate(pivots):
            vec[pcol] = -rref[row_idx][f]
        basis.append(vec)
    return basis, free_cols


def poly_eval_f(coeffs: list[float], x: float) -> float:
    acc = 0.0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_deriv_f(coeffs: list[float]) -> list[float]:
    if len(coeffs) <= 1:
        return [0.0]
    return [coeffs[i] * i for i in range(1, len(coeffs))]


def poly_apply_diff_shift(coeffs: list[float], alpha: float) -> list[float]:
    """Apply (d/dt - alpha) to polynomial coeffs[0] + coeffs[1]*t + ..."""
    dp = poly_deriv_f(coeffs)
    n = max(len(coeffs), len(dp))
    out = [0.0] * n
    for i in range(len(dp)):
        out[i] += dp[i]
    for i in range(len(coeffs)):
        out[i] -= alpha * coeffs[i]
    return out


def lagrange_poly_fraction(xs: list[Fraction], ys: list[Fraction]) -> list[Fraction]:
    """Exact Lagrange interpolating polynomial over Q."""
    u = len(xs)
    res = [Fraction(0)] * u
    for k in range(u):
        num = [Fraction(1)]
        den = Fraction(1)
        for r in range(u):
            if r == k:
                continue
            # Multiply num by (t - xs[r])
            nxt = [Fraction(0)] * (len(num) + 1)
            for idx, c in enumerate(num):
                nxt[idx] -= c * xs[r]
                nxt[idx + 1] += c
            num = nxt
            den *= (xs[k] - xs[r])
        scale = ys[k] / den
        for idx, c in enumerate(num):
            res[idx] += c * scale
    return res


def sign_int(x: Decimal | Fraction | int) -> int:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


# ---------------------------------------------------------------------------
# Test 1: Section 1 common denominator clearing & integer height bounds
# ---------------------------------------------------------------------------

def test_section1_common_denominator() -> None:
    """Verify two-party common denominator clearing preserves polynomial height."""
    # Fixed arithmetic bound: a_i, a_i*v_i share common denominator D <= N^a;
    # shared rational cut theta = p_theta / q_theta with q_theta <= N^a.
    N = 40
    D_common = 360
    cuts = [Fraction(0, 1), Fraction(7, 15), Fraction(-11, 24), Fraction(19, 35)]
    rng = random.Random(101)
    for theta in cuts:
        # Build Alice and Bob active terms at shared keys
        alice_terms: dict[int, Fraction] = {}
        bob_terms: dict[int, Fraction] = {}
        for row in range(N):
            key = rng.randint(0, 18)
            a_num = rng.randint(1, 30)
            av_num = rng.randint(-50, 50)
            term = Fraction(av_num, D_common) - theta * Fraction(a_num, D_common)
            if row < N // 2:
                alice_terms[key] = alice_terms.get(key, Fraction(0)) + term
            else:
                bob_terms[key] = bob_terms.get(key, Fraction(0)) + term
        lcm_a = lcm_list([v.denominator for v in alice_terms.values()])
        lcm_b = lcm_list([v.denominator for v in bob_terms.values()])
        # Both LCMs must divide D_common * theta.denominator
        master = D_common * theta.denominator
        assert master % lcm_a == 0
        assert master % lcm_b == 0
        prod_denom = lcm_a * lcm_b
        assert prod_denom <= master * master
        # Multiply through: all partial coefficients and sums become integers
        keys = sorted(set(alice_terms) | set(bob_terms))
        for k in keys:
            ca = alice_terms.get(k, Fraction(0)) * prod_denom
            cb = bob_terms.get(k, Fraction(0)) * prod_denom
            assert ca.denominator == 1 and cb.denominator == 1
            assert (ca + cb).denominator == 1
        stats["common-denominator clearing checks"] += 1


# ---------------------------------------------------------------------------
# Test 2: Section 2 Gaussian multiplier, Blaschke strip, and moment window
# ---------------------------------------------------------------------------

def bromwich_gaussian_multiplier(x: float, A0: float, gamma: float) -> float:
    """Direct vertical-line quadrature of (1/(2*pi*i)) int_{gamma-i*inf}^{gamma+i*inf} exp(x*z + A0*z^2) dz/z."""
    y_max = math.sqrt(45.0 / A0)
    dy = min(gamma / 12.0, 0.15 / max(1.0, abs(x) + 2.0 * A0 * gamma), 0.02)
    n_steps = max(400, int(math.ceil(y_max / dy)))
    dy = y_max / n_steps
    base = x * gamma + A0 * gamma * gamma
    omega = x + 2.0 * A0 * gamma
    # Even in y; use composite trapezoidal rule on [0, y_max] with 1/2 weight at y=0
    acc = 0.5 * math.exp(base) * (1.0 / gamma)
    for k in range(1, n_steps + 1):
        y = k * dy
        w = 0.5 if k == n_steps else 1.0
        amp = math.exp(base - A0 * y * y)
        th = omega * y
        val = amp * (gamma * math.cos(th) + y * math.sin(th)) / (gamma * gamma + y * y)
        acc += w * val
    return acc * dy / math.pi


def bromwich_moment_integral(
    terms: list[tuple[int, int, float]],  # (d_i, j_i, mu_i)
    l_pow: int,
    b: float,
    A0: float,
    gamma: float,
) -> float:
    """Direct vertical-line quadrature of I_l = (1/(2*pi*i)) int e^{b*z + A0*z^2} G_l(z) dz/z."""
    y_max = math.sqrt(45.0 / A0)
    max_shift = max(abs(b - mu) for _, _, mu in terms)
    dy = min(gamma / 10.0, 0.12 / max(1.0, max_shift + 2.0 * A0 * gamma), 0.015)
    n_steps = max(500, int(math.ceil(y_max / dy)))
    dy = y_max / n_steps
    # Integrand for z = gamma + i*y is conjugate-symmetric in y because d_i, j_i, mu_i, b, A0 are real
    coeff_mu = [(d * (j ** l_pow), mu) for d, j, mu in terms]

    def real_integrand(y: float) -> float:
        # e^{b*z + A0*z^2} / z * G_l(z) = sum_i c_i e^{(b-mu_i)*z + A0*z^2} / z
        # Compute G_l(gamma + i*y) directly without expanding the multiplier!
        gr = 0.0
        gi = 0.0
        for c, mu in coeff_mu:
            decay = math.exp(-mu * gamma)
            ang = -mu * y
            gr += c * decay * math.cos(ang)
            gi += c * decay * math.sin(ang)
        # Multiply by e^{b*z + A0*z^2}
        exp_r = math.exp(b * gamma + A0 * (gamma * gamma - y * y))
        ang_w = (b + 2.0 * A0 * gamma) * y
        wr = exp_r * math.cos(ang_w)
        wi = exp_r * math.sin(ang_w)
        # Product W * G_l
        pr = wr * gr - wi * gi
        pi_ = wr * gi + wi * gr
        # Divide by z = gamma + i*y and take real part
        denom = gamma * gamma + y * y
        return (pr * gamma + pi_ * y) / denom

    acc = 0.5 * real_integrand(0.0)
    for k in range(1, n_steps + 1):
        w = 0.5 if k == n_steps else 1.0
        acc += w * real_integrand(k * dy)
    return acc * dy / math.pi


def test_section2_blaschke_and_gaussian_window() -> None:
    """Verify Section 2: Blaschke identity/decay, operator shift, Gaussian multiplier, moment window."""
    # 2a. Exact Blaschke identity |b_j(z)|^2 = 1 - 4*t_j*Re(z)/|z+t_j|^2 & strip decay c = 1/13
    for gamma in [Fraction(1, 2), Fraction(1, 5), Fraction(1, 20)]:
        for rx in [gamma / 2, gamma, 2 * gamma]:
            for iy in [Fraction(-2), Fraction(-1), Fraction(0), Fraction(5, 4), Fraction(2)]:
                for tj in [Fraction(1), Fraction(3, 2), Fraction(2)]:
                    num_sq = (rx - tj) ** 2 + iy ** 2
                    den_sq = (rx + tj) ** 2 + iy ** 2
                    lhs = num_sq / den_sq
                    rhs = Fraction(1) - (4 * tj * rx) / den_sq
                    assert lhs == rhs
                    # Strip decay: |b_j(z)| <= exp(-gamma / 13)
                    assert float(lhs) <= math.exp(-2.0 * float(gamma) / 13.0) + 1e-15
                    stats["Blaschke identity & strip checks"] += 1

    # 2b. Cauchy disk containment: z = gamma + i*y (|y| <= 1), |w - z| <= gamma/2, 0 < gamma <= 1/2
    for gamma_f in [0.01, 0.1, 0.25, 0.5]:
        for y in [-1.0, -0.5, 0.0, 0.5, 1.0]:
            for k in range(16):
                ang = 2.0 * math.pi * k / 16.0
                rw = gamma_f + 0.5 * gamma_f * math.cos(ang)
                iw = y + 0.5 * gamma_f * math.sin(ang)
                assert 0.5 * gamma_f - 1e-12 <= rw <= 2.0 * gamma_f + 1e-12
                assert abs(iw) <= 2.0 + 1e-12
    stats["Cauchy disk containment checks"] += 1

    # 2c. Exact half-plane Blaschke interpolant & Schwarz lemma bound on G(z) = (1 - e^{-z/32})^8 + e^{-48z}
    Q = Fraction(1, 32)
    h_deg = 8
    terms = [(((-1) ** k) * math.comb(h_deg, k), k, float(Q * k)) for k in range(h_deg + 1)]
    terms.append((1, 48 * 32, 48.0))  # far term above b + B

    def eval_G(z: complex) -> complex:
        s = 0j
        for d, _, mu in terms:
            s += d * complex(math.exp(-mu * z.real) * math.cos(-mu * z.imag),
                             math.exp(-mu * z.real) * math.sin(-mu * z.imag))
        return s

    u_nodes = [1.0 + k / 7.0 for k in range(8)]
    g_vals = [eval_G(complex(t, 0.0)) for t in u_nodes]
    max_g_nodes = max(abs(v) for v in g_vals)
    assert max_g_nodes < 1e-9

    def eval_I(z: complex) -> complex:
        total = 0j
        for k, tk in enumerate(u_nodes):
            prod = 1.0 + 0j
            for j, tj in enumerate(u_nodes):
                if j == k:
                    continue
                bj_z = (z - tj) / (z + tj)
                bj_tk = (tk - tj) / (tk + tj)
                prod *= bj_z / bj_tk
            total += g_vals[k] * prod
        return total

    # Sup bound on Re z >= 0 for G is sum |d_i| = 2^8 + 1 = 257
    norm_G = sum(abs(d) for d, _, _ in terms)
    # Estimate ||I||_inf via exact Lagrange-Blaschke sum of norms
    norm_I = 0.0
    for k, tk in enumerate(u_nodes):
        denom = 1.0
        for j, tj in enumerate(u_nodes):
            if j != k:
                denom *= abs((tk - tj) / (tk + tj))
        norm_I += abs(g_vals[k]) / denom
    # Check Schwarz lemma inequality |G(z) - I(z)| <= (||G||_inf + ||I||_inf) * prod |b_j(z)|
    for z in [complex(0.1, 0.0), complex(0.2, 0.8), complex(0.5, -1.5), complex(1.5, 0.3)]:
        prod_b = 1.0
        for tj in u_nodes:
            prod_b *= abs((z - tj) / (z + tj))
        diff = abs(eval_G(z) - eval_I(z))
        assert diff <= (norm_G + norm_I) * prod_b + 1e-12
        stats["Schwarz lemma interpolation checks"] += 1

    # 2d. Moment-shift operator (j_ref - Q^{-1} d/dz)^l e^{-mu_i z} = j_i^l e^{-mu_i z}
    for j_ref in [-5, 0, 7]:
        for Q_op in [Fraction(1, 8), Fraction(1, 1), Fraction(4, 1)]:
            for j_i in [-3, 0, 4, 11]:
                mu = Q_op * (j_i - j_ref)
                for l in range(6):
                    # Binomial expansion: sum_{r=0}^l C(l,r) j_ref^{l-r} (-Q^{-1})^r (-mu)^r
                    val = sum(
                        Fraction(math.comb(l, r))
                        * (Fraction(j_ref) ** (l - r))
                        * ((-Fraction(1) / Q_op) ** r)
                        * ((-mu) ** r)
                        for r in range(l + 1)
                    )
                    assert val == Fraction(j_i ** l)
    stats["moment-shift operator checks"] += 1

    # 2e. Bromwich Gaussian multiplier identity M(x; A0, gamma) == Phi(x / sqrt(2*A0)) & tail bound
    for A0 in [1.5, 2.5, 4.0]:
        for gamma in [0.15, 0.35]:
            for x in [-10.0, -4.0, -1.0, 0.0, 1.0, 4.0, 10.0]:
                quad_val = bromwich_gaussian_multiplier(x, A0, gamma)
                exact_cdf = 0.5 * (1.0 + math.erf(x / (2.0 * math.sqrt(A0))))
                assert abs(quad_val - exact_cdf) < 1e-10
                if abs(x) >= 4.0:
                    step = 1.0 if x > 0.0 else 0.0
                    tail_bound = 0.5 * math.exp(-(x * x) / (4.0 * A0))
                    assert abs(exact_cdf - step) <= tail_bound + 1e-15
                stats["Gaussian multiplier identity checks"] += 1

    # 2f. Central-segment exponent inequality b*gamma + A0*gamma^2 <= A0/3 for b in [K, 3K], gamma=A0/(100K)<=1/2
    for K_val in [50.0, 500.0, 5000.0]:
        for gamma_val in [0.01, 0.1, 0.5]:
            A0_val = 100.0 * K_val * gamma_val
            for b_val in [K_val, 2.0 * K_val, 3.0 * K_val]:
                assert b_val * gamma_val + A0_val * gamma_val * gamma_val <= A0_val / 3.0 + 1e-12
                # Off segment |y| >= 1: b*gamma + A0*(gamma^2 - y^2) <= -(2/3)*A0*y^2
                for y_val in [1.0, 1.5, 3.0]:
                    assert (
                        b_val * gamma_val + A0_val * (gamma_val * gamma_val - y_val * y_val)
                        <= -(2.0 / 3.0) * A0_val * y_val * y_val + 1e-12
                    )
    stats["contour exponent bound checks"] += 1

    # 2g. Full contour moment window on (1 - e^{-z/16})^5 + e^{-40z} with b=20, B=16, A0=2.0
    # Here B^2 / (4 A0) = 32 (and (40-20)^2/(4 A0) = 50 >> 5*ln(640) ~ 32.3), so tail error << 1e-7.
    Q_win = Fraction(1, 16)
    h_win = 5
    terms_win = [(((-1) ** k) * math.comb(h_win, k), k, float(Q_win * k)) for k in range(h_win + 1)]
    terms_win.append((1, 40 * 16, 40.0))  # far term above b + B
    b_win = 20.0
    B_win = 16.0
    A0_win = 2.0
    gamma_win = 0.4
    # Verify band [b - B, b + B] = [4, 36] is completely empty
    assert all(abs(mu - b_win) > B_win for _, _, mu in terms_win)
    for l in range(h_win + 1):
        I_l = bromwich_moment_integral(terms_win, l, b_win, A0_win, gamma_win)
        exact_trunc = sum(d * (j ** l) for d, j, mu in terms_win if mu < b_win)
        if l < h_win:
            assert exact_trunc == 0
            assert abs(I_l) < 1e-6
        else:
            # For l == 5, exact moment of (1 - X)^5 is (-1)^5 * 5! = -120
            assert exact_trunc == ((-1) ** h_win) * math.factorial(h_win)
            assert abs(I_l - exact_trunc) < 1e-4
        stats["full contour moment-window checks"] += 1


# ---------------------------------------------------------------------------
# Test 3: Section 3 positive-exponent annihilation & Rolle zero chain
# ---------------------------------------------------------------------------

def find_roots_bracketed(fn, a: float, b: float, n_grid: int = 800) -> list[float]:
    """Deterministically bracket and bisect roots of fn in [a, b]."""
    roots: list[float] = []
    xs = [a + (b - a) * i / n_grid for i in range(n_grid + 1)]
    fs = [fn(x) for x in xs]
    for i in range(n_grid):
        x0, x1 = xs[i], xs[i + 1]
        f0, f1 = fs[i], fs[i + 1]
        if f0 == 0.0:
            if not roots or abs(x0 - roots[-1]) > 1e-9:
                roots.append(x0)
        elif f0 * f1 < 0.0:
            lo, hi, flo = x0, x1, f0
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                fm = fn(mid)
                if fm == 0.0:
                    lo = hi = mid
                    break
                if flo * fm < 0.0:
                    hi = mid
                else:
                    lo = mid
                    flo = fm
            r = 0.5 * (lo + hi)
            if not roots or abs(r - roots[-1]) > 1e-9:
                roots.append(r)
    if fs[-1] == 0.0 and (not roots or abs(b - roots[-1]) > 1e-9):
        roots.append(b)
    return roots


def test_section3_positive_annihilation() -> None:
    """Verify Section 3: Rolle zero chain, annihilator operator, contradiction for H - lam_i > B."""
    # 3a. Exact Rolle chain on S(t) - E(t) with u = 6 distinct zeros in [1, 2]
    # Suffix exponents e^{(H - lam_k)*t}: 3 positive exponents alpha = [3.0, 1.5, 0.5] and 3 nonpositive [0.0, -1.0, -2.5]
    exps_pos = [3.0, 1.5, 0.5]
    exps_nonpos = [0.0, -1.0, -2.5]
    coeffs_pos = [0.25, -0.4, 0.7]
    coeffs_nonpos = [1.0, -2.0, 1.5]
    all_terms = list(zip(coeffs_pos, exps_pos)) + list(zip(coeffs_nonpos, exps_nonpos))

    def eval_exp_sum(terms_ce: list[tuple[float, float]], t: float) -> float:
        return sum(c * math.exp(a * t) for c, a in terms_ce)

    nodes_q = [Fraction(1) + Fraction(k, 5) for k in range(6)]
    nodes_f = [float(x) for x in nodes_q]
    # Interpolate S(t) at the 6 nodes by exact degree-5 polynomial E(t)
    ys_q = [Fraction(eval_exp_sum(all_terms, t)).limit_denominator(10**12) for t in nodes_f]
    E_poly_q = lagrange_poly_fraction(nodes_q, ys_q)
    E_poly = [float(c) for c in E_poly_q]

    # Verify E agrees with S at all 6 nodes
    for t in nodes_f:
        assert abs(eval_exp_sum(all_terms, t) - poly_eval_f(E_poly, t)) < 1e-10

    # Annihilate positive exponents j != 0 (i.e., alpha = 1.5 and 0.5) one by one via Rolle
    cur_terms = list(all_terms)
    cur_poly = list(E_poly)
    expected_min_zeros = len(nodes_f)
    for alpha in exps_pos[1:]:
        # Apply (d/dt - alpha) to exponential sum and polynomial
        cur_terms = [(c * (a - alpha), a) for c, a in cur_terms if abs(a - alpha) > 1e-12]
        cur_poly = poly_apply_diff_shift(cur_poly, alpha)
        expected_min_zeros -= 1
        roots = find_roots_bracketed(
            lambda t, ct=cur_terms, cp=cur_poly: eval_exp_sum(ct, t) - poly_eval_f(cp, t),
            1.0,
            2.0,
            n_grid=600,
        )
        assert len(roots) >= expected_min_zeros
        stats["Rolle chain step checks"] += 1

    # Confirm all other positive terms (1.5 and 0.5) were completely annihilated
    surviving_pos = [a for _, a in cur_terms if a > 0.0]
    assert surviving_pos == [exps_pos[0]]
    # Confirm explicit point t* in (1, 2) where D_i S(t*) == D_i E(t*)
    t_star = roots[0]
    assert 1.0 < t_star < 2.0
    assert abs(eval_exp_sum(cur_terms, t_star) - poly_eval_f(cur_poly, t_star)) < 1e-10
    stats["positive annihilator identity checks"] += 1

    # 3b. Contradiction when d_i != 0 with H - lam_i > B
    # Set H = 20.0, B = 12.0, lam_i = 6.0 (so alpha_i = 14.0 > B), other pos alpha = [4.0, 2.0, 0.5]
    # Nonpositive terms: lam_k in [20, 22, 25, 30] with |d_k| <= 10.
    alpha_i = 14.0
    other_pos = [4.0, 2.0, 0.5]
    nonpos_exps = [0.0, -2.0, -5.0, -10.0]
    d_nonpos_max = 10
    # Lower bound on |D_i(d_i e^{alpha_i t*})| for |d_i| >= 1, t* in [1, 2]:
    prod_gap = 1.0
    for a in other_pos:
        prod_gap *= abs(alpha_i - a)
    lower_i = 1.0 * prod_gap * math.exp(alpha_i * 1.0)
    # Upper bound on |D_i S_{<=0}(t*)| on [1, 2]:
    upper_nonpos = 0.0
    for beta in nonpos_exps:
        fac = 1.0
        for a in other_pos:
            fac *= abs(beta - a)
        upper_nonpos += d_nonpos_max * fac * math.exp(beta * 1.0)
    # Upper bound on |D_i E(t*)| for any u = 8 separated nodes with |S(t_r)| <= 2 * e^{-L}, L = 60
    u_sep = [Fraction(1) + Fraction(k, 7) for k in range(8)]
    L_val = 60.0
    eps_node = 2.0 * math.exp(-L_val)
    # Worst-case Lagrange coefficient l1 norm bound
    E_l1_bound = 0.0
    for k in range(8):
        # Compute basis polynomial prod_{r != k} (t - t_r) / (t_k - t_r)
        basis_y = [Fraction(1 if r == k else 0) for r in range(8)]
        poly_k = lagrange_poly_fraction(u_sep, basis_y)
        # Apply D_i = prod_{a in other_pos} (d/dt - a) to poly_k
        dp_k = [float(c) for c in poly_k]
        for a in other_pos:
            dp_k = poly_apply_diff_shift(dp_k, a)
        # Sup on [1, 2] bounded by sum |c_m| * 2^m
        sup_dp_k = sum(abs(c) * (2.0 ** m) for m, c in enumerate(dp_k))
        E_l1_bound += eps_node * sup_dp_k
    assert E_l1_bound < 1e-6
    assert lower_i > upper_nonpos + E_l1_bound * 1000.0
    assert lower_i > 1e8 and upper_nonpos < 2e4
    stats["positive-gap contradiction checks"] += 1

    # 3c. Post-deletion shift G(t) = e^{-(H - lam_ref)t} S(t) puts b = b' - lam_ref in [K, 3K]
    H_val = Fraction(100)
    K_val = Fraction(40)
    B_val = Fraction(12)
    # Suffix frequencies >= H - B = 88
    for lam_ref in [Fraction(88), Fraction(93), Fraction(100)]:
        assert H_val - B_val <= lam_ref <= H_val
        for bp in [H_val + K_val, H_val + Fraction(3, 2) * K_val, H_val + 2 * K_val]:
            b_shifted = bp - lam_ref
            assert K_val <= b_shifted <= 2 * K_val + B_val <= 3 * K_val
            # Check decay factor e^{-(H - lam_ref)*t} <= 1 for t in [1, 2]
            for t in [1.0, 1.5, 2.0]:
                assert math.exp(-float(H_val - lam_ref) * t) <= 1.0
            stats["post-deletion shift checks"] += 1


# ---------------------------------------------------------------------------
# Test 4: Section 3 (eq. 6) cyclotomic vanishing & sparse residue projection
# ---------------------------------------------------------------------------

def build_residue_matrix(indices: list[int], primes: list[int]) -> list[list[Fraction]]:
    rows: list[list[Fraction]] = []
    for p in primes:
        for r in range(p):
            row = [Fraction(1 if (j % p) == r else 0) for j in indices]
            rows.append(row)
    return rows


def test_section3_sparse_projection() -> None:
    """Verify cyclotomic residue vanishing, exact Gram/Frobenius bound, and determining coords."""
    # 4a. Construct exact sparse integer polynomials with (X-1)^h | P(X) and verify cyclotomic residue sums == 0
    constructions = [
        # (exponents a_1..a_h for prod (X^{a_k} - 1))
        [1, 2, 3, 5, 7],          # h = 5, ||P||_1 <= 32
        [1, 3, 4, 6, 8, 9],       # h = 6, ||P||_1 <= 64
        [2, 5, 11, 13, 17, 19, 23],  # h = 7, sparse gaps
    ]
    for steps in constructions:
        h = len(steps)
        poly = [1]
        for a in steps:
            factor = [-1] + [0] * (a - 1) + [1]
            poly = poly_mul_int(poly, factor)
        # Verify exact integer moments 0..h-1 vanish
        nz = [(j, c) for j, c in enumerate(poly) if c != 0]
        for l in range(h):
            assert sum(c * (j ** l) for j, c in nz) == 0
        # Verify exact division by (X - 1)^h in Z[X]
        xm1_h = [1]
        for _ in range(h):
            xm1_h = poly_mul_int(xm1_h, [-1, 1])
        _, rem = poly_divmod_monic_int(poly, xm1_h)
        assert rem == [0]
        l1_norm = sum(abs(c) for _, c in nz)
        # For every prime p with p^h > ||P||_1^{p-1}, verify Phi_p | P and all residue sums == 0
        checked_primes = 0
        for p in primes_up_to(19):
            if p ** h > l1_norm ** (p - 1):
                phi_p = [1] * p
                _, rem_p = poly_divmod_monic_int(poly, phi_p)
                assert rem_p == [0]
                for r in range(p):
                    assert sum(c for j, c in nz if j % p == r) == 0
                checked_primes += 1
        assert checked_primes >= 1
        stats["cyclotomic residue-vanishing checks"] += checked_primes

    # 4b. Exact residue incidence matrix A, Gram matrix A^T A, Frobenius kernel bound, determining coords
    test_index_sets = [
        ("dense-block", list(range(0, 18)), primes_up_to(17)),
        ("sparse-gaps", [0, 3, 7, 15, 22, 31, 45, 58, 73, 91, 112, 137, 164, 199, 241, 307], primes_up_to(17)),
        ("clustered-ap", [10 * k for k in range(10)] + [10 * k + 1 for k in range(10)], primes_up_to(19)),
        ("primorial-adversarial", [0, 6, 12, 30, 36, 42, 60, 66, 72, 210, 216, 240, 270, 300], primes_up_to(19)),
    ]
    for _label, indices, primes in test_index_sets:
        s_b = len(indices)
        t = len(primes)
        A = build_residue_matrix(indices, primes)
        # Compute exact Gram matrix G = A^T A
        G = [[0] * s_b for _ in range(s_b)]
        for i in range(s_b):
            G[i][i] = t
            for j in range(i + 1, s_b):
                diff = abs(indices[i] - indices[j])
                shared = sum(1 for p in primes if diff % p == 0)
                G[i][j] = shared
                G[j][i] = shared
                # Check off-diagonal entry against direct column dot product
                dot = sum(int(row[i] * row[j]) for row in A)
                assert dot == shared
                assert shared <= math.floor(math.log2(max(2, diff))) + 1
        # Compute exact kernel basis and determining coordinates
        basis, free_cols = nullspace_basis_fraction(A, s_b)
        dim_ker = len(basis)
        # Exact Frobenius inequality: (dim ker A) * t^2 <= ||A^T A - tI||_F^2 <= s_b(s_b-1)(log2 max)^2
        frob_sq = sum(G[i][j] ** 2 for i in range(s_b) for j in range(s_b) if i != j)
        assert dim_ker * (t * t) <= frob_sq
        max_span = max(indices) - min(indices)
        log2_span = math.log2(max(2, max_span))
        assert frob_sq <= s_b * (s_b - 1) * (log2_span ** 2) + 1e-9
        # Verify A * v == 0 for every basis vector, and determining coordinates reconstruct any kernel vector
        for v in basis:
            for row in A:
                assert sum(row[j] * v[j] for j in range(s_b)) == 0
        # Test random linear combinations of basis vectors: knowing values on free_cols recovers entire vector!
        rng = random.Random(202 + s_b)
        for _ in range(10):
            weights = [Fraction(rng.randint(-5, 5)) for _ in range(dim_ker)]
            d_vec = [
                sum(weights[r] * basis[r][j] for r in range(dim_ker))
                for j in range(s_b)
            ]
            # Reconstruct solely from d_vec restricted to free_cols
            obs = [d_vec[c] for c in free_cols]
            recon = [
                sum(obs[r] * basis[r][j] for r in range(dim_ker))
                for j in range(s_b)
            ]
            assert recon == d_vec
            # If obs == 0, entire d_vec == 0
        if dim_ker == 0:
            # Trivial kernel: zero determining coordinates needed
            assert free_cols == []
        stats["residue-matrix & Gram bound checks"] += 1

    # 4c. Explicit non-trivial kernel case where dim ker A > 0 and determining coords uniquely pin d_block
    # Choose indices {0, 6, 12, 18, 24, 30, 36, 42} with primes {2, 3}: all indices == 0 mod 2 and 0 mod 3!
    # Wait: even better, use primes {2, 3, 5} on multiples of 6 to get nontrivial kernel of controlled dimension!
    idx_ker = [0, 6, 12, 18, 24, 30, 36, 42, 48, 54]
    p_ker = [2, 3, 5]
    A_ker = build_residue_matrix(idx_ker, p_ker)
    basis_ker, free_ker = nullspace_basis_fraction(A_ker, len(idx_ker))
    assert len(basis_ker) == 5  # 10 indices, 5 residues mod 5 (mod 2 and mod 3 are redundant on multiples of 6)
    # Two-party test: Alice and Bob exchange partial coefficients on free_ker -> difference vanishes on whole block!
    d_nonzero = [sum(Fraction(k + 1) * basis_ker[k][j] for k in range(len(basis_ker))) for j in range(len(idx_ker))]
    assert any(x != 0 for x in d_nonzero)
    assert any(d_nonzero[c] != 0 for c in free_ker)
    stats["nontrivial kernel pinning checks"] += 1


# ---------------------------------------------------------------------------
# Test 5: Transition band averaging (eq. 5) & transition-band attacks
# ---------------------------------------------------------------------------

def choose_rational_band_cutoff(
    suffix_freqs: list[Fraction], H: Fraction, K: Fraction, B: Fraction
) -> tuple[Fraction, int, Fraction]:
    """Deterministically choose rational b' in [H+K, H+2K] off boundary events satisfying (5)."""
    lo = H + K
    hi = H + 2 * K
    # Breakpoints are lam +/- B clipped to [lo, hi]
    events = {lo, hi}
    for lam in suffix_freqs:
        for pt in (lam - B, lam + B):
            if lo < pt < hi:
                events.add(pt)
    pts = sorted(events)
    best_b = Fraction(lo + hi, 2)
    best_cnt = len(suffix_freqs) + 1
    integral_sum = Fraction(0)
    for i in range(len(pts) - 1):
        a, c = pts[i], pts[i + 1]
        mid = Fraction(a + c, 2)
        cnt = sum(1 for lam in suffix_freqs if abs(lam - mid) <= B)
        integral_sum += Fraction(cnt) * (c - a)
        if cnt < best_cnt:
            best_cnt = cnt
            best_b = mid
    exact_avg = integral_sum / K
    return best_b, best_cnt, exact_avg


def test_transition_band_and_attacks() -> None:
    """Verify deterministic eq. (5) cutoff selection and transition-band attacks."""
    # 5a. Deterministic rational band cutoff selection satisfying eq. (5) across varied layouts
    H = Fraction(100)
    K = Fraction(60)
    B = Fraction(7)
    layouts = [
        [H + Fraction(k) for k in range(0, 200, 3)],
        [H + K + Fraction(k, 4) for k in range(0, 80)] + [H + 2 * K - Fraction(1, 3)],
        [H + K - B + Fraction(k, 2) for k in range(20)] + [H + 2 * K + B - Fraction(k, 2) for k in range(20)],
        [H + K + Fraction(30) + Fraction(k, 10) for k in range(-15, 16)],
        [H + K + Fraction(k * k, 5) for k in range(1, 25)],
    ]
    for freqs in layouts:
        bp, cnt, exact_avg = choose_rational_band_cutoff(freqs, H, K, B)
        assert H + K < bp < H + 2 * K
        # Off all boundary events
        assert all(abs(lam - bp) != B for lam in freqs)
        window_count = sum(1 for lam in freqs if H + K - B <= lam <= H + 2 * K + B)
        rhs = Fraction(2 * B, K) * window_count
        assert exact_avg <= rhs
        assert Fraction(cnt) <= exact_avg <= rhs
        stats["deterministic band-cutoff (eq. 5) checks"] += 1

    # 5b. Transition-band attack WITHOUT revealing the band:
    # A nonzero term at mu = b has Gaussian multiplier M(0) = 1/2!
    # So d_below = +1 at mu = 0 (j = 0) and d_band = -2 at mu = b (j = 100) give:
    #   true truncated moment sum_{mu < b} d_i = +1 != 0,
    #   yet contour integral I_0 = 1 * Phi(b/sqrt(2A0)) - 2 * (1/2) = 1 - 1 = 0!
    b_atk = 20.0
    A0_atk = 2.0
    gamma_atk = 0.2
    attack_terms = [(1, 0, 0.0), (-2, 100, b_atk)]
    I0_attack = bromwich_moment_integral(attack_terms, 0, b_atk, A0_atk, gamma_atk)
    true_moment_0 = sum(d for d, _, mu in attack_terms if mu < b_atk)
    assert true_moment_0 == 1
    assert abs(I0_attack) < 1e-10  # Transition-band term cancels the true integer moment to 0!
    # Defeating the attack: reveal the band -> forces d_band = 0 -> I_0 recovers exact 1!
    defended_terms = [(1, 0, 0.0)]
    I0_defended = bromwich_moment_integral(defended_terms, 0, b_atk, A0_atk, gamma_atk)
    assert abs(I0_defended - 1.0) < 1e-10
    stats["transition-band cancellation attack checks"] += 1

    # 5c. Off-center transition-band fractional leakage (mu = b - 1.0, within B):
    # Produces non-integer I_0 = Phi(1/sqrt(2A0)) strictly in (0.5, 1)
    asym_terms = [(1, 1, b_atk - 1.0)]
    I0_asym = bromwich_moment_integral(asym_terms, 0, b_atk, A0_atk, gamma_atk)
    assert 0.6 < I0_asym < 0.75  # far from both 0 and 1!
    stats["transition-band fractional-leakage checks"] += 1

    # 5d. Narrow-band attack: if B' is too small (B' = sqrt(A0)), a large integer coefficient
    # just outside [b - B', b + B'] leaks tail mass > 1 and flips the integer rounding!
    B_narrow = math.sqrt(A0_atk)  # B'^2 / (4 A0) = 1/4 -> tail ~ 0.24
    # Place d = 10 at mu = b + B_narrow + 0.01 (outside narrow band, above b so true moment is 0)
    narrow_terms = [(10, 50, b_atk + B_narrow + 0.01)]
    I0_narrow = bromwich_moment_integral(narrow_terms, 0, b_atk, A0_atk, gamma_atk)
    assert sum(d for d, _, mu in narrow_terms if mu < b_atk) == 0
    assert I0_narrow > 2.0  # > 1, completely breaks integer rounding!
    # With proper wide band B_wide = 12 (B^2/(4A0) = 18): leakage is < 10^-6 even for d = 100
    wide_terms = [(100, 50, b_atk + 12.01)]
    I0_wide = bromwich_moment_integral(wide_terms, 0, b_atk, A0_atk, gamma_atk)
    assert abs(I0_wide) < 1e-6
    stats["narrow-band tail-leakage attack checks"] += 1


# ---------------------------------------------------------------------------
# Test 6: Section 4 exact public list selection, fingerprinting & terminal repair
# ---------------------------------------------------------------------------

def encode_int_vector_bits(vec: list[int], width: int) -> list[int]:
    """Fixed-length two's-complement / offset binary encoding of an integer vector."""
    offset = 1 << (width - 1)
    bits: list[int] = []
    for x in vec:
        u = x + offset
        assert 0 <= u < (1 << width)
        for b in range(width):
            bits.append((u >> b) & 1)
    return bits


def f2_fingerprint(bits: list[int], masks: list[list[int]]) -> tuple[int, ...]:
    return tuple(sum(b & m for b, m in zip(bits, mask)) & 1 for mask in masks)


def test_section4_list_selection_fingerprinting_and_repair() -> None:
    """Verify exact finite enumeration, Cauchy-Schwarz bound, F_2 fingerprints, and terminal repair."""
    # 6a. Exact multi-candidate finite enumeration consistent with prefix, band & kernel announcements
    # Suffix: block lam = [0.0, 1.0, 2.0] (H = 2.0), band lam = 6.0 (fixed to 0), tail lam = 12.0.
    # Place 8 rational nodes near ln(3) and 8 rational nodes near ln(5) in [1, 2]: p = 16, u = 2, v = 8 (v^2 == 2pu).
    # Fixing determining coordinate c_0 = 1 yields BOTH b^(1) = (1, -4, 3) (root ln 3) and b^(2) = (1, -6, 5) (root ln 5)!
    H_s = 2.0
    lam_block = [0.0, 1.0, 2.0]
    lam_tail = [12.0]
    p_nodes_q = (
        [Fraction(10986 + k, 10000) for k in range(8)]
        + [Fraction(16094 + k, 10000) for k in range(8)]
    )
    p_nodes = [float(x) for x in p_nodes_q]
    p_cnt = len(p_nodes)
    u_thr = 2
    v_thr = 8  # v^2 = 64 >= 2*p*u = 64
    assert v_thr * v_thr >= 2 * p_cnt * u_thr
    exp_block = [[math.exp((H_s - lam) * t) for lam in lam_block] for t in p_nodes]
    exp_tail = [[math.exp((H_s - lam) * t) for lam in lam_tail] for t in p_nodes]
    tau = 0.02

    # Enumerate integer completions satisfying c_0 = 1 and announced block residue sum c_0 + c_1 + c_2 = 0
    # (so each candidate has a unique positive root ln(c_2), ensuring < u common near nodes across distinct blocks).
    kept_by_block: dict[tuple[int, int, int], list[tuple[tuple[int], set[int]]]] = {}
    for c2 in range(1, 8):
        c1 = -1 - c2
        bvec = (1, c1, c2)
        for c_tail in range(-1, 2):
            near: set[int] = set()
            for idx in range(p_cnt):
                val = (
                    bvec[0] * exp_block[idx][0]
                    + bvec[1] * exp_block[idx][1]
                    + bvec[2] * exp_block[idx][2]
                    + c_tail * exp_tail[idx][0]
                )
                if abs(val) <= tau:
                    near.add(idx)
            if len(near) >= v_thr:
                kept_by_block.setdefault(bvec, []).append(((c_tail,), near))

    public_list = sorted(kept_by_block.keys())
    s_prime = len(public_list)
    assert public_list == [(1, -6, 5), (1, -4, 3)]
    assert 2 <= s_prime <= (2 * p_cnt) // v_thr
    # Verify pairwise near-node intersection < u for every distinct pair of listed blocks
    for b_idx1 in range(s_prime):
        for b_idx2 in range(b_idx1 + 1, s_prime):
            S1 = kept_by_block[public_list[b_idx1]][0][1]
            S2 = kept_by_block[public_list[b_idx2]][0][1]
            assert len(S1 & S2) < u_thr
    stats["exact public-list enumeration checks"] += s_prime

    # 6b. Multi-candidate F_2 equality fingerprinting: exact selection + mismatched-suffix recovery + non-match detection
    width = 6
    bit_len = 3 * width
    rng = random.Random(404)
    n_probes = 24

    def run_public_list_fingerprint(cA: list[int], cB: list[int]) -> list[tuple[int, int, int]]:
        hits = []
        for cand in public_list:
            masks = [[rng.randint(0, 1) for _ in range(bit_len)] for _ in range(n_probes)]
            fp_A = f2_fingerprint(encode_int_vector_bits(cA, width), masks)
            target_for_A = [cand[i] - cB[i] for i in range(len(cand))]
            fp_B = f2_fingerprint(encode_int_vector_bits(target_for_A, width), masks)
            if fp_A == fp_B:
                hits.append(cand)
        return hits

    # Case 1: true block is (1, -6, 5) -> uniquely selected from multi-candidate list
    assert run_public_list_fingerprint([6, -10, 9], [-5, 4, -4]) == [(1, -6, 5)]

    # Case 2: mismatched-suffix recovery!
    # True block is b_star = (1, -4, 3) (which IS in public_list via c_tail = 0),
    # while true tail is c_tail_true = 10000 -> |F(t)| > 0.25 > tau at ALL 16 nodes (ZERO near nodes < v_thr)!
    # Still, equality fingerprint tests the block vector and recovers exact (1, -4, 3)!
    b_star = (1, -4, 3)
    c_tail_true = 10000
    true_near_count = sum(
        1
        for idx in range(p_cnt)
        if abs(
            b_star[0] * exp_block[idx][0]
            + b_star[1] * exp_block[idx][1]
            + b_star[2] * exp_block[idx][2]
            + c_tail_true * exp_tail[idx][0]
        ) <= tau
    )
    assert true_near_count == 0 < v_thr
    assert run_public_list_fingerprint([5, -7, 11], [-4, 3, -8]) == [b_star]

    # Case 3: true block is (1, -5, 4) (root at ln 4 ~ 1.386, outside both node clusters -> 0 near nodes)
    # -> NOT in public_list -> fingerprint returns no match -> triggers terminal repair!
    assert (1, -5, 4) not in public_list
    assert run_public_list_fingerprint([3, -2, 7], [-2, -3, -3]) == []
    stats["mismatched-suffix exact recovery checks"] += 3

    # 6c. Exact F_2 fingerprint false-positive distribution check (exhaustive over all 2^4 masks on 4-bit diff)
    x_bits = [1, 0, 1, 1]
    y_bits = [0, 1, 1, 0]
    assert x_bits != y_bits
    all_masks = list(itertools.product([0, 1], repeat=4))
    fp_matches_1 = sum(
        1 for m in all_masks if f2_fingerprint(x_bits, [list(m)]) == f2_fingerprint(y_bits, [list(m)])
    )
    assert fp_matches_1 == len(all_masks) // 2  # Exactly 1/2 per independent bit!
    # Equal vectors match with probability 1
    assert all(
        f2_fingerprint(x_bits, [list(m)]) == f2_fingerprint(x_bits, [list(m)]) for m in all_masks
    )
    stats["F2 fingerprint exact distribution checks"] += 1

    # 6d. Cauchy-Schwarz bound verification across valid parameter triples (v^2 >= 2*p*u)
    for p_cs, u_cs in [(16, 2), (32, 3), (64, 4), (100, 5)]:
        v_cs = math.isqrt(2 * p_cs * u_cs)
        if v_cs * v_cs < 2 * p_cs * u_cs:
            v_cs += 1
        assert v_cs * v_cs >= 2 * p_cs * u_cs
        # Max integer s' solving (s'*v)^2 / p <= s'*v + s'*(s'-1)*(u - 1)
        s_max = 1
        while True:
            nxt = s_max + 1
            if (nxt * v_cs) ** 2 <= p_cs * (nxt * v_cs + nxt * (nxt - 1) * (u_cs - 1)):
                s_max = nxt
            else:
                break
        assert s_max <= (2 * p_cs) // v_cs
        stats["Cauchy-Schwarz list-bound checks"] += 1

    # 6e. Terminal step: HUGE exact public prefix + (h-1) positive additive stats + Taylor nonpositive suffix
    #     + shifted affine forms (+/- e^{-L}/2) + exact ternary repair on < v ambiguous nodes!
    getcontext().prec = 140
    # Construct instance with prefix frequency lam_pref = 0, anchor H = 40 -> e^{H*t} up to e^{80} (~5.5e34)!
    # Positive suffix frequencies: lam = 38.5, 39.25 (2 positive additive stats).
    # Nonpositive suffix frequencies: lam = 40.0, 40.5, 42.0, 48.0, 95.0 (95.0 dropped by cutoff!).
    H_dec = Decimal("40")
    lam_pref_list = [Decimal("0"), Decimal("5")]
    c_pref_list = [1, -3]  # Publicly known exact integers!
    # Choose Alice + Bob partial vectors for positive & nonpositive suffix
    lam_pos_list = [Decimal("38.5"), Decimal("39.25")]
    cA_pos = [4, -6]
    cB_pos = [-2, 9]
    lam_nonpos_list = [Decimal("40"), Decimal("40.5"), Decimal("42"), Decimal("48"), Decimal("95")]
    cA_nonpos = [7, -5, 3, -2, 4]
    cB_nonpos = [-4, 8, -1, 5, -3]
    L_term = Decimal("20")
    eps_L = (-L_term).exp()  # e^{-20} ~ 2.06e-9

    # Include an EXACT ZERO node by adding a synthetic tie test AND 24 regular rational nodes
    term_nodes = [Decimal(1) + Decimal(k) / Decimal(23) for k in range(24)]
    # Taylor approximation of nonpositive part: drop delta > 30 (drops lam = 95 where delta = 55, e^{-55} << e^{-20}/16),
    # expand remaining delta <= 8 to degree d' = 80 (since (2*8)^81 / 81! < 1e-22 << e^{-20}/16).
    drop_cutoff = Decimal("30")
    d_prime = 80
    fact_cache = [Decimal(1)]
    for k in range(1, d_prime + 1):
        fact_cache.append(fact_cache[-1] * Decimal(k))

    # Additive Taylor coefficients split between Alice and Bob
    tay_A = [Decimal(0)] * (d_prime + 1)
    tay_B = [Decimal(0)] * (d_prime + 1)
    for lam, cA, cB in zip(lam_nonpos_list, cA_nonpos, cB_nonpos):
        delta = lam - H_dec
        if delta > drop_cutoff:
            continue
        pow_neg = Decimal(1)
        for k in range(d_prime + 1):
            w = pow_neg / fact_cache[k]
            tay_A[k] += Decimal(cA) * w
            tay_B[k] += Decimal(cB) * w
            pow_neg *= -delta

    # Verify approximation error |R_-(t) - R_tilde_-(t)| <= e^{-L} / 8 on all nodes
    max_taylor_err = Decimal(0)
    ambiguous = 0
    for t in term_nodes:
        # Exact prefix (public offset, NEVER approximated!)
        P_exact = sum(Decimal(c) * ((H_dec - lam) * t).exp() for c, lam in zip(c_pref_list, lam_pref_list))
        # Exact positive suffix (additive statistics)
        R_pos_exact = sum(
            Decimal(cA + cB) * ((H_dec - lam) * t).exp()
            for cA, cB, lam in zip(cA_pos, cB_pos, lam_pos_list)
        )
        # Exact nonpositive suffix
        R_neg_exact = sum(
            Decimal(cA + cB) * (-(lam - H_dec) * t).exp()
            for cA, cB, lam in zip(cA_nonpos, cB_nonpos, lam_nonpos_list)
        )
        # Approximate nonpositive suffix from additive Taylor stats
        R_neg_approx = Decimal(0)
        t_pow = Decimal(1)
        for k in range(d_prime + 1):
            R_neg_approx += (tay_A[k] + tay_B[k]) * t_pow
            t_pow *= t
        err = abs(R_neg_exact - R_neg_approx)
        if err > max_taylor_err:
            max_taylor_err = err
        assert err <= eps_L / Decimal(8)

        S_true = P_exact + R_pos_exact + R_neg_exact
        S_approx = P_exact + R_pos_exact + R_neg_approx
        # Three affine form signs: S_approx, S_approx - e^{-L}/2, S_approx + e^{-L}/2
        if S_approx - eps_L / Decimal(2) > 0:
            pred_sign = 1
            assert sign_int(S_true) == 1
        elif S_approx + eps_L / Decimal(2) < 0:
            pred_sign = -1
            assert sign_int(S_true) == -1
        else:
            # Ambiguous node -> must be a true near node (|S_true| <= e^{-L})
            assert abs(S_true) <= eps_L
            ambiguous += 1
            pred_sign = sign_int(S_true)  # Exact ternary comparison
        assert pred_sign == sign_int(S_true)
    assert max_taylor_err <= eps_L / Decimal(8)
    stats["terminal exact-prefix & Taylor repair checks"] += len(term_nodes)

    # 6f. Exact tie (S_true == 0) and near-zero non-tie handling in shifted affine test
    # Build S_true = 1*e^{0} - 1*e^{0} + tiny dropped term (and exact 0 when no dropped term)
    # Case 1: exact zero S_true = 0, S_approx = 0 -> flagged ambiguous -> exact ternary returns 0
    S_zero_true = Decimal(0)
    S_zero_approx = Decimal(0)
    assert not (S_zero_approx - eps_L / Decimal(2) > 0)
    assert not (S_zero_approx + eps_L / Decimal(2) < 0)
    assert sign_int(S_zero_true) == 0
    # Case 2: S_true = +e^{-L}/4 (inside ambiguity band), S_approx = +5*e^{-L}/16 -> flagged ambiguous -> exact returns +1
    S_near_true = eps_L / Decimal(4)
    S_near_approx = Decimal(5) * eps_L / Decimal(16)
    assert abs(S_near_true - S_near_approx) <= eps_L / Decimal(8)
    assert not (S_near_approx - eps_L / Decimal(2) > 0)
    assert abs(S_near_true) <= eps_L
    assert sign_int(S_near_true) == 1
    stats["exact tie & near-tie ambiguity checks"] += 2

    # 6g. End-to-end 2-stage block recovery + terminal exact-prefix & Taylor repair simulation!
    # Full vector has 9 frequencies across 2 recovered blocks + terminal suffix:
    #   Block 0 (indices 0,1,2): lam = [0, 1, 2], true sum c = [0, 0, 0] (cancelled prefix! Alice/Bob nonzero)
    #   Block 1 (indices 3,4,5): lam = [10, 11, 12], true sum c = [1, -4, 3] (near zero at ln 3 cluster)
    #   Terminal suffix (indices 6,7,8): lam = [30, 31, 35], true sum c = [2, -5, 3] (no list match -> terminal repair)
    lams_e2e = [Decimal(x) for x in [0, 1, 2, 10, 11, 12, 30, 31, 35]]
    cA_e2e = [4, -9, 5, 7, -10, 8, 5, -3, 1]
    cB_e2e = [-4, 9, -5, -6, 6, -5, -3, -2, 2]
    c_true_e2e = [a + b for a, b in zip(cA_e2e, cB_e2e)]
    assert c_true_e2e == [0, 0, 0, 1, -4, 3, 2, -5, 3]
    known_prefix: list[int] = []
    # Stage 0: block [0,1,2] has all-zero sum -> matches (0,0,0) in public list via F_2 fingerprint
    cand0 = [(0, 0, 0), (1, -4, 3)]
    rec0 = None
    for cand in cand0:
        masks = [[rng.randint(0, 1) for _ in range(bit_len)] for _ in range(n_probes)]
        if f2_fingerprint(encode_int_vector_bits(cA_e2e[0:3], width), masks) == f2_fingerprint(
            encode_int_vector_bits([cand[i] - cB_e2e[i] for i in range(3)], width), masks
        ):
            rec0 = list(cand)
            break
    assert rec0 == [0, 0, 0]
    known_prefix.extend(rec0)
    # Stage 1: block [3,4,5] recovered using exact known_prefix (0,0,0) -> matches (1,-4,3) via F_2 fingerprint
    rec1 = None
    for cand in public_list:
        masks = [[rng.randint(0, 1) for _ in range(bit_len)] for _ in range(n_probes)]
        if f2_fingerprint(encode_int_vector_bits(cA_e2e[3:6], width), masks) == f2_fingerprint(
            encode_int_vector_bits([cand[i] - cB_e2e[3 + i] for i in range(3)], width), masks
        ):
            rec1 = list(cand)
            break
    assert rec1 == [1, -4, 3]
    known_prefix.extend(rec1)
    # Stage 2 (terminal): anchor H = 31 (2nd term of suffix [30, 31, 35]); positive term lam = 30;
    # nonpositive terms lam = [31, 35]; evaluate exact known_prefix + positive stat + Taylor nonpositive
    H_e2e = Decimal("31")
    eps_e2e = Decimal("-20").exp()
    d_e2e = 55
    f_e2e = [Decimal(1)]
    for k in range(1, d_e2e + 1):
        f_e2e.append(f_e2e[-1] * Decimal(k))
    tA_e2e = [Decimal(0)] * (d_e2e + 1)
    tB_e2e = [Decimal(0)] * (d_e2e + 1)
    for idx_s in (7, 8):
        delta = lams_e2e[idx_s] - H_e2e
        pw = Decimal(1)
        for k in range(d_e2e + 1):
            w = pw / f_e2e[k]
            tA_e2e[k] += Decimal(cA_e2e[idx_s]) * w
            tB_e2e[k] += Decimal(cB_e2e[idx_s]) * w
            pw *= -delta
    for t_q in p_nodes_q:
        t_d = Decimal(t_q.numerator) / Decimal(t_q.denominator)
        # Exact ground truth F(t) sign
        F_exact = sum(Decimal(c_true_e2e[i]) * (-lams_e2e[i] * t_d).exp() for i in range(9))
        # Protocol value: exact public prefix + positive additive stat + Taylor nonpositive
        P_pub = sum(Decimal(known_prefix[i]) * ((H_e2e - lams_e2e[i]) * t_d).exp() for i in range(6))
        R_pos = Decimal(cA_e2e[6] + cB_e2e[6]) * ((H_e2e - lams_e2e[6]) * t_d).exp()
        R_neg_tay = Decimal(0)
        tp = Decimal(1)
        for k in range(d_e2e + 1):
            R_neg_tay += (tA_e2e[k] + tB_e2e[k]) * tp
            tp *= t_d
        S_apx = P_pub + R_pos + R_neg_tay
        S_true_e2e = (H_e2e * t_d).exp() * F_exact
        assert abs(S_apx - S_true_e2e) <= eps_e2e / Decimal(8)
        if S_apx - eps_e2e / Decimal(2) > 0:
            got = 1
        elif S_apx + eps_e2e / Decimal(2) < 0:
            got = -1
        else:
            assert abs(S_true_e2e) <= eps_e2e
            got = sign_int(S_true_e2e)
        assert got == sign_int(F_exact)
    stats["end-to-end multi-stage protocol checks"] += len(p_nodes_q)


# ---------------------------------------------------------------------------
# Test 7: Section 5 interval accumulation, overlap <= 2, & N^(6/7) accounting
# ---------------------------------------------------------------------------

def test_section5_interval_accumulation_and_accounting() -> None:
    """Verify multi-stage interval overlap <= 2 (tight at 2), block counts, and N^(6/7) balance."""
    # 7a. Simulate multi-stage block recovery across diverse frequency profiles
    h_blk = 6
    K_blk = Fraction(30)
    B_blk = Fraction(8)
    profiles = [
        ("uniform", [Fraction(k * 2) for k in range(120)]),
        ("tight-packed", [Fraction(k, 2) for k in range(200)]),
        ("adversarial-min-step", [Fraction(k) for k in range(250)]),
        ("clustered-bursts", [Fraction(50 * g + j) for g in range(8) for j in range(15)]),
        ("geometric-like", [Fraction(int(1.06 ** k) + k) for k in range(90)]),
    ]
    for _name, freqs in profiles:
        s_total = len(freqs)
        idx = 0
        intervals: list[tuple[Fraction, Fraction]] = []
        anchors: list[Fraction] = []
        block_sizes: list[int] = []
        total_band_exchanged = 0
        while s_total - idx >= h_blk:
            suffix = freqs[idx:]
            H = suffix[h_blk - 1]
            bp, band_cnt, _ = choose_rational_band_cutoff(suffix, H, K_blk, B_blk)
            J_lo = H + K_blk - B_blk
            J_hi = H + 2 * K_blk + B_blk
            intervals.append((J_lo, J_hi))
            anchors.append(H)
            total_band_exchanged += band_cnt
            # Block runs from start of suffix through bp + B_blk
            nxt_idx = idx
            while nxt_idx < s_total and freqs[nxt_idx] <= bp + B_blk:
                nxt_idx += 1
            s_b = nxt_idx - idx
            assert s_b >= h_blk
            block_sizes.append(s_b)
            idx = nxt_idx

        # Verify anchor advance and disjointness of every other interval (J_r cap J_{r+2} == empty)
        for r in range(len(anchors) - 1):
            assert anchors[r + 1] > anchors[r] + K_blk + B_blk
        for r in range(len(intervals) - 2):
            # Left endpoint of J_{r+2} strictly exceeds right endpoint of J_r by > K_blk!
            assert intervals[r + 2][0] - intervals[r][1] > K_blk

        # Verify pointwise overlap <= 2 at every endpoint and midpoint
        probe_pts = sorted({p for lo, hi in intervals for p in (lo, hi)})
        test_pts = list(probe_pts) + [Fraction(probe_pts[i] + probe_pts[i + 1], 2) for i in range(len(probe_pts) - 1)]
        for pt in test_pts:
            mult = sum(1 for lo, hi in intervals if lo <= pt <= hi)
            assert mult <= 2

        # Verify accounting bounds: blocks <= floor(s/h), sum s_b <= s, sum s_b^2 <= s^2, band <= (4B/K)*s
        assert len(block_sizes) <= s_total // h_blk
        assert sum(block_sizes) <= s_total
        assert sum(sb * sb for sb in block_sizes) <= s_total * s_total
        assert Fraction(total_band_exchanged) <= Fraction(4 * B_blk, K_blk) * s_total
        stats["multi-stage interval-overlap checks"] += 1

    # 7b. Sharp witness achieving EXACT overlap == 2 (showing 2 is tight)
    # Stage 0: H_0 = 0, b'_0 = K, J_0 = [K - B, 2K + B] = [22, 68].
    # Stage 1: H_1 = b'_0 + B + 1 = K + B + 1 = 39, J_1 = [61, 107].
    # Overlap J_0 cap J_1 = [61, 68] is non-empty (overlap == 2), while H_2 > 39 + 38 = 77 -> J_2 starts > 99 > 68!
    H0 = Fraction(0)
    H1 = K_blk + B_blk + Fraction(1)
    H2 = H1 + K_blk + B_blk + Fraction(1)
    J0 = (H0 + K_blk - B_blk, H0 + 2 * K_blk + B_blk)
    J1 = (H1 + K_blk - B_blk, H1 + 2 * K_blk + B_blk)
    J2 = (H2 + K_blk - B_blk, H2 + 2 * K_blk + B_blk)
    assert J0[0] <= Fraction(65) <= J0[1] and J1[0] <= Fraction(65) <= J1[1]  # overlap == 2 at 65
    assert J2[0] > J0[1] + K_blk  # J_0 and J_2 separated by > K
    stats["tight overlap-2 witness checks"] += 1

    # 7c. Asymptotic parameter scaling & balancing at N^(6/7) (Section 1 & 5)
    # B = h*ell^4 < K holds once N^(1/7) > ell^4 (i.e. N >= 10^75).
    for exp10 in [75, 90, 110, 130]:
        logN = exp10 * math.log(10.0)
        ell = math.log(2.0) + logN
        log_h = (4.0 / 7.0) * logN
        log_K = (5.0 / 7.0) * logN
        log_B = log_h + 4.0 * math.log(ell)
        log_u = log_K + 2.0 * math.log(ell)
        log_L = log_K + 5.0 * math.log(ell)
        log_A0 = log_h + 3.0 * math.log(ell)
        log_gamma = log_A0 - math.log(100.0) - log_K
        log_v = math.log(4.0) + 0.5 * (math.log(2.0) + logN + log_u)
        # Dominance checks from Sections 1-5 (in log domain for exact arbitrary-scale accuracy)
        assert log_B < log_K
        assert log_gamma <= math.log(0.5)
        # u * gamma >= A0 * ell^2 / 100
        assert (log_u + log_gamma) >= log_A0 + 2.0 * math.log(ell) - math.log(100.0) - 1e-12
        # B^2 / (4 A0) == h * ell^5 / 4
        assert abs((2.0 * log_B - math.log(4.0) - log_A0) - (log_h + 5.0 * math.log(ell) - math.log(4.0))) < 1e-12
        # L/2 > u*gamma > A0 > h*ell
        assert (log_L - math.log(2.0)) > (log_u + log_gamma) > log_A0 > (log_h + math.log(ell))
        # v^2 >= 2 * (2N) * u
        assert 2.0 * log_v >= math.log(4.0) + logN + log_u - 1e-12
        # All three bottleneck terms Nh/K, N^2/h^2, v scale as N^(6/7) up to polylog(N)
        log_n67 = (6.0 / 7.0) * logN
        for log_term in [logN + log_h - log_K, 2.0 * logN - 2.0 * log_h, log_v]:
            diff = log_term - log_n67
            assert -1e-9 <= diff <= math.log(10.0 * ell)
        # Non-bottleneck list-test cost N^2 / (h*v) << N^(6/7)
        assert (2.0 * logN - log_h - log_v) < log_n67
        stats["asymptotic N^(6/7) balance checks"] += 1


# ---------------------------------------------------------------------------
# Test 8: Adversarial examples of invalid shortcuts
# ---------------------------------------------------------------------------

def test_adversarial_invalid_shortcuts() -> None:
    """Explicit counterexamples proving why each guard in sprint/window.md is necessary."""
    # 8a. Invalid shortcut: omitting positive-exponent deletion breaks half-plane boundedness!
    # G(z) = e^{2z} - 3*e^{z} + 2 vanishes at z = 0 and z = ln(2) in [0, 1], or shifted:
    # G_bad(z) = e^{2(z - 1.5)} - 2*e^{z - 1.5} + 1 = (e^{z - 1.5} - 1)^2 vanishes at t = 1.5,
    # and on [1, 2] stays O(1), yet on Re z > 0 grows as e^{2 Re z} -> infinity!
    # Even sharper: for alpha = 4.0, S_bad(z) = e^{4z} - e^{4*1.5} has |S_bad(1.5)| = 0,
    # yet at Re z = 10, |S_bad(10)| = e^{40} - e^6 > 10^{17}, blowing up ||G||_inf on Re z > 0!
    assert abs(math.exp(4.0 * 1.5) - math.exp(6.0)) == 0.0
    assert abs(math.exp(4.0 * 10.0) - math.exp(6.0)) > 1e17
    stats["shortcut-counterexample: unannihilated positive exp"] += 1

    # 8b. Invalid shortcut: interval [0, 1] instead of [1, 2] breaks Rolle lower bound e^{(H-lam_i)t*}!
    # With t* = 1e-4 in (0, 1) and B = 20, e^{B * t*} = e^{0.002} ~ 1.002 << e^B ~ 4.85e8!
    B_ex = 20.0
    assert math.exp(B_ex * 1e-4) < 1.01
    assert math.exp(B_ex * 1.0) > 4.8e8
    stats["shortcut-counterexample: [0,1] interval failure"] += 1

    # 8c. Invalid shortcut: individual denominators <= N without common denominator -> exponential LCM!
    N_lcm = 60
    lcm_60 = lcm_list(list(range(1, N_lcm + 1)))
    assert lcm_60 > N_lcm ** 10  # > 60^10 even though every individual denominator <= 60!
    stats["shortcut-counterexample: missing common denominator"] += 1

    # 8d. Invalid shortcut: dropping p^h > ||P||_1^{p-1} breaks cyclotomic residue vanishing!
    # P(X) = (X - 1)^2 = 1 - 2X + X^2 has (X-1)^2 | P (moments l=0,1 both vanish!),
    # ||P||_1 = 4, and for p = 3: p^h = 9 <= 16 = ||P||_1^{p-1}.
    # Its mod-3 residue sums are (1, -2, 1) != (0, 0, 0)!
    # Also for p = 2, h = 3, P(X) = (X - 1)^3: p^h = 8 == ||P||_1^{p-1} (strict > fails!),
    # and mod-2 residue sums are (4, -4) != (0, 0)!
    P2 = [1, -2, 1]
    assert sum(P2) == 0 and sum(j * c for j, c in enumerate(P2)) == 0
    assert 3 ** 2 <= sum(abs(c) for c in P2) ** (3 - 1)
    res_mod3 = [sum(c for j, c in enumerate(P2) if j % 3 == r) for r in range(3)]
    assert res_mod3 == [1, -2, 1] and any(x != 0 for x in res_mod3)

    P3 = [-1, 3, -3, 1]
    assert all(sum((j ** l) * c for j, c in enumerate(P3)) == 0 for l in range(3))
    assert 2 ** 3 == sum(abs(c) for c in P3) ** (2 - 1)  # equality, not strict >
    res_mod2 = [sum(c for j, c in enumerate(P3) if j % 2 == r) for r in range(2)]
    assert res_mod2 == [-4, 4] and any(x != 0 for x in res_mod2)
    stats["shortcut-counterexample: cyclotomic threshold failure"] += 1

    # 8e. Invalid shortcut: skipping kernel determining-coordinate exchange!
    # Take two distinct block vectors c^(1), c^(2) on indices [0, 6, 12, 18, 24, 30] whose difference
    # d = (X^6 - 1)^2 * (X^{12} - 1)? Wait: d on [0, 6, 12, 18, 24, 30] from (X^6 - 1)^3 has
    # coeffs [1, -3, 3, -1] at [0, 6, 12, 18], so d in ker A for primes {2, 3} AND vanishes at order 3
    # (small at ALL nodes for tiny Q!), so c^(1) and c^(2) share ALL p near nodes unless a determining
    # coordinate of ker A is exchanged!
    idx_skip = [0, 6, 12, 18]
    d_skip = [1, -3, 3, -1]
    A_skip = build_residue_matrix(idx_skip, [2, 3])
    for row in A_skip:
        assert sum(row[j] * Fraction(d_skip[j]) for j in range(4)) == 0
    Q_tiny = 1.0 / 1024.0
    # At all 16 nodes in [1, 2], |sum d_j e^{-Q_tiny * j * t}| = (1 - e^{-6*Q_tiny*t})^3 < 2e-6!
    vals_skip = [abs(sum(d_skip[k] * math.exp(-Q_tiny * idx_skip[k] * (1.0 + r / 15.0)) for k in range(4))) for r in range(16)]
    assert max(vals_skip) < 2e-6  # Two distinct blocks agree within 2e-6 at ALL 16 nodes!
    # Exchanging determining coordinates of ker A immediately distinguishes them:
    _, free_skip = nullspace_basis_fraction(A_skip, 4)
    assert any(d_skip[c] != 0 for c in free_skip)
    stats["shortcut-counterexample: skipping kernel coordinates"] += 1

    # 8f. Invalid shortcut: using unshifted |F(t)| <= e^{-L} instead of |e^{Ht} F(t)| <= e^{-L}!
    # If H = 50 and F(t) = e^{-50t} (true sign ALWAYS +1, scaled sum e^{Ht} F(t) == 1 has ZERO near nodes),
    # unshifted |F(t)| = e^{-50t} <= e^{-50} << e^{-20} flags ALL p nodes!
    H_un = 50.0
    L_un = 20.0
    for r in range(16):
        t = 1.0 + r / 15.0
        F_t = math.exp(-H_un * t)
        assert abs(F_t) < math.exp(-L_un)                   # Unshifted flags EVERY node!
        assert abs(math.exp(H_un * t) * F_t - 1.0) < 1e-12  # Shifted is ~1 (flags ZERO nodes!)
    stats["shortcut-counterexample: unshifted tolerance failure"] += 1

    # 8g. Invalid shortcut: approximating huge public prefix P(t) in IEEE-754 float64!
    # Let P(t) = 10^{20} * e^{0} (exact public prefix), positive suffix = -10^{20} + 1 (at H = 0, exact total = +1).
    # Wait: make it exponential! P(t) = e^{60*t}, positive suffix cancels it to +1 at t = 1:
    # Even simpler with exact integers: P = 10^{20}, R_pos = -10^{20}, R_neg = +1 -> exact sum = +1,
    # whereas float64(1e20) + float64(1.0) - float64(1e20) == 0.0 (wrong sign: 0 != +1)!
    assert (1e20 + 1.0) - 1e20 == 0.0  # Float approximation destroys the exact sign!
    assert (Decimal("1e20") + Decimal("1")) - Decimal("1e20") == Decimal("1")
    stats["shortcut-counterexample: prefix approximation loss"] += 1

    # 8h. Invalid shortcut: v^2 < p*u breaks the s' <= 2p/v Cauchy-Schwarz list bound!
    # Construct the exact finite projective plane PG(2, 3): p = 13 points, s' = 13 lines,
    # each line of size v = 4, every two distinct lines intersect in exactly 1 < u = 2 point!
    # Here v^2 = 16 < 26 = p*u, and s' = 13 > 2p/v = 6.5 (violates 2p/v by 2x!).
    pts_pg = []
    for a, b, c in itertools.product(range(3), repeat=3):
        if (a, b, c) == (0, 0, 0):
            continue
        # Canonicalize projective representative (first nonzero entry == 1)
        first = next(x for x in (a, b, c) if x != 0)
        inv = 1 if first == 1 else 2  # in F_3
        rep = ((a * inv) % 3, (b * inv) % 3, (c * inv) % 3)
        if rep not in pts_pg:
            pts_pg.append(rep)
    assert len(pts_pg) == 13
    lines_pg = [
        frozenset(
            idx
            for idx, (x, y, z) in enumerate(pts_pg)
            if (la * x + lb * y + lc * z) % 3 == 0
        )
        for (la, lb, lc) in pts_pg
    ]
    assert len(set(lines_pg)) == 13
    assert all(len(L_set) == 4 for L_set in lines_pg)
    for i in range(13):
        for j in range(i + 1, 13):
            assert len(lines_pg[i] & lines_pg[j]) == 1  # < u = 2
    assert 4 * 4 < 13 * 2  # v^2 < p*u
    assert 13 > (2 * 13) / 4.0  # exceeds 2p/v!
    # Yet Cauchy-Schwarz identity holds with EXACT equality: (13*4)^2 / 13 == 13*4 + 13*12*1 == 208!
    assert (13 * 4) ** 2 // 13 == 13 * 4 + 13 * 12 * 1
    stats["shortcut-counterexample: PG(2,3) v^2 < pu failure"] += 1

    # 8i. Principal limitation (line 135): receiver-dependent cuts theta_r change c(theta_r)!
    # With 2 keys j = 0, 1 (A = (1, 1), B = (0, 1)), f(t) = e^{-t} / (1 + e^{-t}) is strictly decreasing in (0, 1/2).
    # For ANY fixed cut theta, F_theta(t) = -theta + (1 - theta)*e^{-t} has at most 1 root on [1, 2].
    # Yet if each query node t_r picks its OWN cut theta_r = f(t_r), EVERY node is an exact zero (p zeros > 1!),
    # because the signed coefficient vector c(theta_r) changes with every receiver!
    nodes_rc = [1.0 + k / 15.0 for k in range(16)]
    # Fixed cut has at most 1 sign change
    fixed_theta = 0.2
    fixed_vals = [-fixed_theta + (1.0 - fixed_theta) * math.exp(-t) for t in nodes_rc]
    sign_changes = sum(1 for i in range(len(fixed_vals) - 1) if fixed_vals[i] * fixed_vals[i + 1] <= 0.0)
    assert sign_changes <= 1
    # Receiver-dependent cut theta_r = e^{-t_r}/(1 + e^{-t_r}) zeroes EVERY single node simultaneously
    per_node_zeros = sum(
        1
        for t in nodes_rc
        if abs(-(math.exp(-t) / (1.0 + math.exp(-t))) + (1.0 - math.exp(-t) / (1.0 + math.exp(-t))) * math.exp(-t)) < 1e-15
    )
    assert per_node_zeros == len(nodes_rc)
    stats["shortcut-counterexample: receiver-dependent cuts"] += 1


def main() -> None:
    test_section1_common_denominator()
    test_section2_blaschke_and_gaussian_window()
    test_section3_positive_annihilation()
    test_section3_sparse_projection()
    test_transition_band_and_attacks()
    test_section4_list_selection_fingerprinting_and_repair()
    test_section5_interval_accumulation_and_accounting()
    test_adversarial_invalid_shortcuts()
    for name in sorted(stats):
        print(f"{name} {stats[name]}")
    print("PASS")


if __name__ == "__main__":
    main()
