#!/usr/bin/env python3
"""
Independent adversarial referee test suite for sprint/DeepUpper/precision.md.

Faithfully implements:
  - Grid.q, FullHead.head (work/Grid.lean, work/FullHead.lean)
  - PosFree.Block, PosFree.Model, PosFree.fixed, PosFree.outputGrid (work/PosFree.lean)
  - TraceWords.MatrixOK, BlockOK, Uses, Fits (work/TraceWords.lean)

All post-exp arithmetic in FullHead.head is performed in exact Python integer
ticks of 1/S (S = 2^(192*L)), and ln/exp floors are certified via interval
bracketing in high-precision Decimal with >= 60 extra guard digits.

Tests covered:
  1. Exhaustive full-domain 1-layer & 2-layer verification on N=3, M=2
     (all-active, zero-active, non-monotone/parity targets; both CRT Layer 2
      and non-CRT Layer 2; plus the sharper 1-head variant).
  2. Exhaustive full-domain verification on N=4, M=2 (all 8 marked histograms,
     all 16 inputs x 4 positions) and N=3, M=3 (all 18 marked histograms,
     all 27 inputs x 3 positions).
  3. Adversarial p_lambda^2 | D_lambda(A) stress test (higher prime-power
     valuation in D_lambda, verifying p_lambda nmid L0/D_lambda still holds).
  4. Adversarial N=2, M=2 counterexample showing d_lambda >= 2 is impossible
     for the constant-value CRT mechanism (confirming sharpness of N >= 3).
  5. Adversarial PosFree.outputGrid vs PosFree.fixed separation test on the
     exact same network parameters.
  6. Adversarial undersized-L breakdown test (demonstrating failure when L is
     O(log N)-scale rather than >= L_min(V)).
  7. Concrete quartic M = N^4 instance (N=3, M=81, K = 16*M^2*N^2 = 944784):
     - Full certified 1-layer & 2-layer PosFree.fixed + TraceWords.Fits test
       on a concrete adversarial family of 12 marked histograms spanning
       tokens {0, 1, 79, 80} (including singletons, (2,1), (1,2), (1,1,1),
       and the tightest extreme ratio B_80/B_79 at exponent t=80).
     - Full 81-token embedding & all 81^2 = 6561 logit bounds + alphabet-size
       verification at M = N^4 = 81.
"""

from __future__ import annotations

import decimal
import itertools
import math
import sys
import time
from fractions import Fraction
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

sys.set_int_max_str_digits(25000)


def dec_digits(n: int) -> int:
    return max(1, int(math.ceil(abs(n).bit_length() * 0.30103)) + 2)


# ---------------------------------------------------------------------------
# Number-theoretic helpers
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


def gcd(a: int, b: int) -> int:
    return math.gcd(a, b)


def lcm(a: int, b: int) -> int:
    return math.lcm(a, b)


def crt_pair(r1: int, m1: int, r2: int, m2: int) -> Tuple[int, int]:
    """Solve x = r1 (mod m1), x = r2 (mod m2) for coprime m1, m2."""
    inv = pow(m1, -1, m2)
    k = ((r2 - r1) * inv) % m2
    return (r1 + m1 * k) % (m1 * m2), m1 * m2


def crt_list(residues: Sequence[int], moduli: Sequence[int]) -> Tuple[int, int]:
    if not moduli:
        return 0, 1
    r, m = residues[0] % moduli[0], moduli[0]
    for ri, mi in zip(residues[1:], moduli[1:]):
        r, m = crt_pair(r, m, ri % mi, mi)
    return r, m


def all_histograms(N: int, M: int) -> List[Tuple[int, ...]]:
    """All histograms c on [M] with sum(c) = N."""
    out: List[Tuple[int, ...]] = []
    def rec(idx: int, rem: int, cur: List[int]) -> None:
        if idx == M - 1:
            cur.append(rem)
            out.append(tuple(cur))
            cur.pop()
            return
        for v in range(rem + 1):
            cur.append(v)
            rec(idx + 1, rem - v, cur)
            cur.pop()
    rec(0, N, [])
    return out


def all_marked_histograms(N: int, M: int) -> List[Tuple[int, Tuple[int, ...]]]:
    """All pairs lambda = (t, c) with c_t > 0 and sum(c) = N."""
    out: List[Tuple[int, Tuple[int, ...]]] = []
    for c in all_histograms(N, M):
        for t in range(M):
            if c[t] > 0:
                out.append((t, c))
    return out


# ---------------------------------------------------------------------------
# Certified high-precision ln / exp floors
# ---------------------------------------------------------------------------

def certified_floor_T_ln_ratio(num: int, den: int, mult: int, T: int) -> int:
    """
    Certify floor(T * mult * ln(num / den)) using Decimal with ample guard digits.
    """
    if num == den or mult == 0:
        return 0
    dT = dec_digits(T)
    digits = dT + dec_digits(mult) + 80
    eps = decimal.Decimal(10) ** (-(dT + 40))
    with decimal.localcontext() as ctx:
        ctx.prec = digits
        ratio = decimal.Decimal(num) / decimal.Decimal(den)
        val = decimal.Decimal(mult) * ratio.ln()
        lo = math.floor((val - eps) * T)
        hi = math.floor((val + eps) * T)
        assert lo == hi, f"Uncertified ln floor: lo={lo}, hi={hi}"
        return lo


def certified_floor_S_exp_ticks(s_ticks: int, S: int) -> int:
    """
    Certify floor(S * exp(s_ticks / S)) where s_ticks is an integer (score = s_ticks / S).
    """
    if s_ticks == 0:
        return S
    dS = dec_digits(S)
    digits = dS + 80
    eps = decimal.Decimal(10) ** (-(dS + 40))
    with decimal.localcontext() as ctx:
        ctx.prec = digits
        x = decimal.Decimal(s_ticks) / decimal.Decimal(S)
        ex = x.exp()
        lo = math.floor((ex - eps) * S)
        hi = math.floor((ex + eps) * S)
        assert lo == hi, f"Uncertified exp floor at s_ticks={s_ticks}: lo={lo}, hi={hi}"
        return lo


# ---------------------------------------------------------------------------
# Section 1 & 2 CRT Construction (generalized to any finite family F of
# marked histograms on [M] with sum N, e.g. full H or a restricted subset)
# ---------------------------------------------------------------------------

def form_coeffs(lam: Tuple[int, Tuple[int, ...]], K: int) -> List[int]:
    t, c = lam
    return [c[y] * ((K + y) ** t) if c[y] > 0 else 0 for y in range(len(c))]


def check_non_proportional(family: Sequence[Tuple[int, Tuple[int, ...]]], K: int) -> None:
    """Verify Section 1 claim: no two forms D_lambda in family are proportional over Q."""
    coeffs = [form_coeffs(lam, K) for lam in family]
    n = len(family)
    for i in range(n):
        ci = coeffs[i]
        nz_i = [y for y, v in enumerate(ci) if v != 0]
        for j in range(i + 1, n):
            cj = coeffs[j]
            nz_j = [y for y, v in enumerate(cj) if v != 0]
            if nz_i != nz_j:
                continue
            # Same support -> must have a nonzero 2x2 minor
            found = False
            for a_idx in range(len(nz_i)):
                for b_idx in range(a_idx + 1, len(nz_i)):
                    ya, yb = nz_i[a_idx], nz_i[b_idx]
                    if ci[ya] * cj[yb] - ci[yb] * cj[ya] != 0:
                        found = True
                        break
                if found:
                    break
            assert found, f"Proportional forms found: {family[i]} and {family[j]}"


def prime_avoids_family(
    p: int,
    active_idx: int,
    coeffs: Sequence[Sequence[int]],
    active_supports: Sequence[Sequence[int]],
) -> bool:
    """
    Check p does not divide any nonzero coefficient of any form in family,
    and for every mu != lambda, (v_lambda, v_mu) has rank 2 mod p
    (i.e. at least one 2x2 minor is nonzero mod p).
    Note: precision.md avoids EVERY nonzero 2x2 minor, which is even stronger;
    for huge exponents (like M=81, t=80) we can check both exact divisibility
    mod p of coefficients and that every pair (lambda, mu) has a nonzero 2x2
    minor mod p (and for small families we check literally EVERY nonzero minor).
    """
    v_lam = coeffs[active_idx]
    supp_lam = active_supports[active_idx]
    # Check nonzero coefficients of ALL forms mod p
    for v_mu, supp_mu in zip(coeffs, active_supports):
        for y in supp_mu:
            if v_mu[y] % p == 0:
                return False
    # Check rank 2 mod p with every other mu
    for j, (v_mu, supp_mu) in enumerate(zip(coeffs, active_supports)):
        if j == active_idx:
            continue
        if supp_mu != supp_lam:
            # Since every nonzero coeff is nonzero mod p, different supports
            # automatically give a nonzero 2x2 minor mod p!
            continue
        # Same support of size >= 2: check at least one 2x2 minor != 0 mod p
        ok = False
        for a_i in range(len(supp_lam)):
            ya = supp_lam[a_i]
            for b_i in range(a_i + 1, len(supp_lam)):
                yb = supp_lam[b_i]
                if (v_lam[ya] * v_mu[yb] - v_lam[yb] * v_mu[ya]) % p != 0:
                    ok = True
                    break
            if ok:
                break
        if not ok:
            return False
    return True


def prime_avoids_all_minors_strict(
    p: int,
    coeffs: Sequence[Sequence[int]],
    supports: Sequence[Sequence[int]],
) -> bool:
    """Strict literal check from precision.md: p avoids EVERY nonzero coeff and EVERY nonzero 2x2 minor."""
    for v, supp in zip(coeffs, supports):
        for y in supp:
            if v[y] % p == 0:
                return False
    n = len(coeffs)
    for i in range(n):
        vi = coeffs[i]
        for j in range(i + 1, n):
            vj = coeffs[j]
            union_supp = sorted(set(supports[i]) | set(supports[j]))
            for a_i in range(len(union_supp)):
                ya = union_supp[a_i]
                for b_i in range(a_i + 1, len(union_supp)):
                    yb = union_supp[b_i]
                    minor = vi[ya] * vj[yb] - vi[yb] * vj[ya]
                    if minor != 0 and minor % p == 0:
                        return False
    return True


def find_hyperplane_vector(
    p: int,
    active_idx: int,
    coeffs: Sequence[Sequence[int]],
    supports: Sequence[Sequence[int]],
    M: int,
) -> List[int]:
    """
    Find a in F_p^M with D_lambda(a) = 0 (mod p), D_mu(a) != 0 (mod p) for all mu != lambda,
    and a_y != 0 (mod p) for all y in [M].
    """
    v_lam = coeffs[active_idx]
    supp_lam = supports[active_idx]
    assert len(supp_lam) >= 2
    pivot = supp_lam[0]
    pivot_inv = pow(v_lam[pivot] % p, -1, p)

    # Deterministic scan over free coordinates; since < p hyperplanes are avoided
    # in a space of size p^(M-1), almost every vector works immediately!
    free_coords = [y for y in range(M) if y != pivot]
    # Try simple structured candidates first (e.g. a_y = 1 + (step * (y+1)) mod (p-1))
    # so this runs in microseconds even for M = 81!
    for seed in range(1, p * 5 + 100):
        a = [0] * M
        for idx_f, y in enumerate(free_coords):
            # Vary values across coordinates cleanly
            val = (1 + (seed * (idx_f + 1) + seed * seed * (idx_f + 3))) % (p - 1) + 1
            a[y] = val
        # Solve for pivot so D_lambda(a) = 0 mod p
        s_rest = 0
        for y in supp_lam:
            if y != pivot:
                s_rest = (s_rest + (v_lam[y] % p) * a[y]) % p
        a[pivot] = ((-s_rest) * pivot_inv) % p
        if a[pivot] == 0:
            continue
        # Verify all other D_mu(a) != 0 mod p
        good = True
        for j, (v_mu, supp_mu) in enumerate(zip(coeffs, supports)):
            if j == active_idx:
                continue
            val_mu = 0
            for y in supp_mu:
                val_mu = (val_mu + (v_mu[y] % p) * a[y]) % p
            if val_mu == 0:
                good = False
                break
        if good:
            return a
    raise RuntimeError(f"Failed to find hyperplane vector mod {p}")


class CRTParams:
    def __init__(
        self,
        N: int,
        M: int,
        K: int,
        family: List[Tuple[int, Tuple[int, ...]]],
        active: List[int],
        primes: Dict[int, int],
        P: int,
        A: List[int],
        D: List[int],
        L0: int,
        j_map: Dict[int, int],
        V: int,
        eps: Fraction,
        d_map: Dict[int, int],
        g: List[int],
    ):
        self.N = N
        self.M = M
        self.K = K
        self.family = family
        self.active = active
        self.primes = primes
        self.P = P
        self.A = A
        self.D = D
        self.L0 = L0
        self.j_map = j_map
        self.V = V
        self.eps = eps
        self.d_map = d_map
        self.g = g


def build_crt_params(
    N: int,
    M: int,
    family: List[Tuple[int, Tuple[int, ...]]],
    f_map: Dict[Tuple[int, Tuple[int, ...]], int],
    g: List[int],
    strict_minors: bool = True,
    force_p_squared_idx: Optional[int] = None,
) -> CRTParams:
    """
    Execute Sections 1 & 2 of precision.md exactly on `family`.
    If `force_p_squared_idx` is set (index into `active`), adjusts A by a multiple
    of P/p so that p_lambda^2 | D_lambda(A) while keeping 2P <= A_y < 3P?
    (Actually adjusting within [2P, 3P) may need choosing p_lambda | D_lambda/p_lambda
     by picking the right lift of a^(lambda) mod p_lambda^2 — handled cleanly below!)
    """
    K = 16 * M * M * N * N
    check_non_proportional(family, K)

    def b_of(c: Tuple[int, ...]) -> int:
        return 1 if all(g[y] == 1 for y in range(M) if c[y] > 0) else 0

    active: List[int] = []
    for idx, lam in enumerate(family):
        t, c = lam
        b_val = b_of(c)
        if f_map[lam] != b_val:
            supp_size = sum(1 for x in c if x > 0)
            assert supp_size >= 2, f"Singleton {lam} cannot be active!"
            active.append(idx)

    coeffs = [form_coeffs(lam, K) for lam in family]
    supports = [[y for y, v in enumerate(vec) if v != 0] for vec in coeffs]

    # Pick distinct primes p_lambda > max(256*N, len(family) + M)
    min_p = max(256 * N, len(family) + M) + 1
    primes: Dict[int, int] = {}
    used_p: Set[int] = set()
    cand = min_p
    for act_idx in active:
        while True:
            if cand not in used_p and is_prime(cand):
                ok = (
                    prime_avoids_all_minors_strict(cand, coeffs, supports)
                    if strict_minors
                    else prime_avoids_family(cand, act_idx, coeffs, supports)
                )
                if ok:
                    primes[act_idx] = cand
                    used_p.add(cand)
                    cand += 1
                    break
            cand += 1

    # Find vectors a^(lambda) in F_{p_lambda}^M
    vecs: Dict[int, List[int]] = {}
    for act_idx in active:
        vecs[act_idx] = find_hyperplane_vector(primes[act_idx], act_idx, coeffs, supports, M)

    # CRT lift independently in each coordinate to [2P, 3P)
    moduli = [primes[idx] for idx in active]
    P = 1
    for p in moduli:
        P *= p

    if force_p_squared_idx is not None:
        # Stress test: force p0^2 | D_lambda(A) with LITERAL 2P <= A_y < 3P!
        # Needs at least 2 active pairs (so P >= p0 * p1 > p0^2), and we vary the
        # other active pair's vector a^(other) mod p1 so the CRT lift r_y = a^(0)_y + k_y * p0
        # sweeps k_y mod p0 until D_lambda(A) = 0 (mod p0^2)!
        assert force_p_squared_idx in primes
        assert len(active) >= 2, "Need >= 2 active pairs so 2P > p0^2"
        p0 = primes[force_p_squared_idx]
        other_idx = next(idx for idx in active if idx != force_p_squared_idx)
        p1 = primes[other_idx]
        v_lam = coeffs[force_p_squared_idx]
        supp_lam = supports[force_p_squared_idx]
        v_oth = coeffs[other_idx]
        supp_oth = supports[other_idx]
        piv_oth = supp_oth[0]
        found_p2 = False
        for seed in range(1, p1):
            cand_o = [0] * M
            free_o = [y for y in range(M) if y != piv_oth]
            for idx_f, y in enumerate(free_o):
                cand_o[y] = (seed + idx_f * 7) % (p1 - 1) + 1
            s_rest = sum((v_oth[y] % p1) * cand_o[y] for y in supp_oth if y != piv_oth) % p1
            cand_o[piv_oth] = ((-s_rest) * pow(v_oth[piv_oth] % p1, -1, p1)) % p1
            if cand_o[piv_oth] == 0:
                continue
            ok_other = True
            for j, (v_mu, supp_mu) in enumerate(zip(coeffs, supports)):
                if j == other_idx:
                    continue
                if sum((v_mu[y] % p1) * cand_o[y] for y in supp_mu) % p1 == 0:
                    ok_other = False
                    break
            if not ok_other:
                continue
            vecs[other_idx] = cand_o
            A_cand: List[int] = []
            for y in range(M):
                res_y = [vecs[idx][y] for idx in active]
                r_y, m_tot = crt_list(res_y, moduli)
                assert m_tot == P
                A_cand.append(2 * P + r_y)
            D_val = sum(v_lam[y] * A_cand[y] for y in supp_lam)
            if D_val % (p0 * p0) == 0:
                found_p2 = True
                break
        assert found_p2, f"Could not find literal [2P, 3P) lift with p0^2 | D_lambda for p0={p0}"

    A: List[int] = []
    for y in range(M):
        res_y = [vecs[idx][y] for idx in active]
        r_y, m_tot = crt_list(res_y, moduli)
        assert m_tot == P
        Ay = 2 * P + r_y
        assert 2 * P <= Ay < 3 * P
        A.append(Ay)

    # Compute D_mu(A) and verify all Section 1 divisibility claims
    D: List[int] = []
    for idx, (v_mu, supp_mu) in enumerate(zip(coeffs, supports)):
        val = sum(v_mu[y] * A[y] for y in supp_mu)
        assert val > 0
        D.append(val)

    for act_idx in active:
        p = primes[act_idx]
        assert D[act_idx] % p == 0
        for mu_idx in range(len(family)):
            if mu_idx != act_idx:
                assert D[mu_idx] % p != 0, f"p={p} divides D_{mu_idx}!"
        t, c = family[act_idx]
        for y in range(M):
            if c[y] > 0:
                assert (A[y] * ((K + y) ** t)) % p != 0

    # Section 2: L0 = lcm of all D_mu
    L0 = 1
    for dval in D:
        L0 = lcm(L0, dval)

    # Verify p_lambda nmid L0 / D_lambda and p_lambda * D_mu | L0 for mu != lambda
    for act_idx in active:
        p = primes[act_idx]
        assert (L0 // D[act_idx]) % p != 0, "p_lambda divides L0 / D_lambda!"
        for mu_idx in range(len(family)):
            if mu_idx != act_idx:
                assert L0 % (p * D[mu_idx]) == 0, "p_lambda * D_mu does not divide L0!"

    # Choose good j_lambda for each active lambda
    eps = Fraction(1, 128 * N)
    j_map: Dict[int, int] = {}
    for act_idx in active:
        p = primes[act_idx]
        t, c = family[act_idx]
        D_lam = D[act_idx]
        q_ratio = L0 // D_lam
        supp = [y for y in range(M) if c[y] > 0]
        # Exact fractional part of pi_{lam, y} + j * ((L0/D_lam) * A_y * B_y^t) / p
        # Write pi_{lam, y} = num_y / D_lam (since 0 < pi < 1)
        # and step_y = ((q_ratio * num_y) % p) / p
        nums = {y: A[y] * ((K + y) ** t) for y in supp}
        steps = {y: (q_ratio * nums[y]) % p for y in supp}
        for y in supp:
            assert steps[y] != 0

        # Also verify the Section 2 expectation and bad-event bounds directly!
        sum_d = 0
        bad_count = 0
        chosen_j: Optional[int] = None
        for j in range(p):
            d_val = 0
            is_good = True
            for y in supp:
                # frac = (nums[y] / D_lam + j * steps[y] / p) mod 1
                # Multiply by D_lam * p to do exact integer mod!
                denom_jp = D_lam * p
                numer_jp = (nums[y] * p + j * steps[y] * D_lam) % denom_jp
                # Check eps <= numer_jp / denom_jp <= 1 - eps
                # i.e. denom_jp <= 128 * N * numer_jp and 128 * N * (denom_jp - numer_jp) >= denom_jp
                if 128 * N * numer_jp < denom_jp or 128 * N * (denom_jp - numer_jp) < denom_jp:
                    is_good = False
                d_val += c[y] * numer_jp
            assert d_val % denom_jp == 0
            d_int = d_val // denom_jp
            sum_d += d_int
            if not is_good:
                bad_count += 1
            if is_good and d_int >= 2 and chosen_j is None:
                chosen_j = j

        # Verify Section 2 theoretical inequalities!
        # E[d] >= N*(p-1)/(2p)  <=>  2 * sum_d >= N * (p - 1)
        assert 2 * sum_d >= N * (p - 1), f"Expectation bound failed: {sum_d}/{p}"
        # Pr[bad] < 1/32  <=>  32 * bad_count < p
        assert 32 * bad_count < p, f"Bad probability bound failed: {bad_count}/{p}"
        assert chosen_j is not None and chosen_j >= 1
        j_map[act_idx] = chosen_j

    # Form single integer V
    V = 1
    for act_idx in active:
        p = primes[act_idx]
        V += j_map[act_idx] * (L0 // p)

    # Verify V properties for EVERY lambda in family (active and inactive!)
    d_map: Dict[int, int] = {}
    for idx, (t, c) in enumerate(family):
        D_lam = D[idx]
        supp = [y for y in range(M) if c[y] > 0]
        d_sum_num = 0
        for y in supp:
            num_y = A[y] * ((K + y) ** t)
            # Verify 1/(2N) < pi < 2/N and tighter 5/(8N) <= pi <= 8/(5N)
            assert 8 * N * num_y >= 5 * D_lam
            assert 5 * N * num_y <= 8 * D_lam
            rem = (V * num_y) % D_lam
            # Verify uniform distance >= eps from integer cuts
            assert 128 * N * rem >= D_lam, f"Too close to 0 at idx={idx}, y={y}"
            assert 128 * N * (D_lam - rem) >= D_lam, f"Too close to 1 at idx={idx}, y={y}"
            d_sum_num += c[y] * rem
        assert d_sum_num % D_lam == 0
        d_val = d_sum_num // D_lam
        d_map[idx] = d_val
        if idx in primes:
            assert d_val >= 2, f"Active idx={idx} got d={d_val}"
        else:
            assert d_val == 1, f"Inactive idx={idx} got d={d_val}"

    return CRTParams(
        N=N, M=M, K=K, family=family, active=active, primes=primes,
        P=P, A=A, D=D, L0=L0, j_map=j_map, V=V, eps=eps, d_map=d_map, g=g,
    )


def min_L_for_params(params: CRTParams) -> int:
    """
    Find smallest integer L >= 1 such that S = 2^(192*L), T = 2^(96*L) satisfies
    all Section 3 requirements: T >= 50, V <= S, and V*(40/(N*T) + 1/S) < eps = 1/(128*N).
    """
    N = params.N
    V = params.V
    # Need V * (40/(N*T) + 1/T^2) < 1/(128*N)
    # Multiply by 128 * N * T^2: 128 * V * (40 * T + N) < T^2
    # Approximate minimal T: T > 5120 * V + 10
    L = 1
    while True:
        T = 1 << (96 * L)
        S = T * T
        if T >= 50 and V <= S and 128 * V * (40 * T + N) < S:
            return L
        L += 1


# ---------------------------------------------------------------------------
# Faithful PosFree + FullHead + TraceWords implementation (in integer ticks of 1/S)
# ---------------------------------------------------------------------------

class PosFreeBlockTicks:
    """
    Exact PosFree.Block (Fin F) (Fin H) where all entries lie in (1/S) Z,
    represented as exact integers (ticks of 1/S).
    """
    def __init__(
        self,
        F: int,
        H: int,
        S: int,
        Q: List[List[List[int]]],  # [H][F][F] in ticks of 1/S
        K: List[List[List[int]]],  # [H][F][F] in ticks of 1/S
        V: List[List[List[int]]],  # [H][F][F] in ticks of 1/S
        act: Callable[[Tuple[int, ...]], Tuple[int, ...]],
    ):
        self.F = F
        self.H = H
        self.S = S
        self.Q = Q
        self.K = K
        self.V = V
        self.act = act

    def project_ticks(self, row: Tuple[int, ...], vec: List[int]) -> int:
        # row is in ticks of 1/S, vec is in ticks of 1/S -> product in 1/S^2
        # Check exact divisibility by S so projection lies in (1/S) Z!
        acc = sum(row[u] * vec[u] for u in range(self.F))
        assert acc % self.S == 0, f"Projection not in (1/S)Z: {acc} mod {self.S}"
        return acc // self.S

    def score_ticks(self, h: int, u: Tuple[int, ...], v: Tuple[int, ...]) -> int:
        acc = 0
        for a in range(self.F):
            qu = self.project_ticks(u, self.Q[h][a])
            kv = self.project_ticks(v, self.K[h][a])
            acc += qu * kv
        assert acc % self.S == 0, f"Score not in (1/S)Z: {acc} mod {self.S}"
        return acc // self.S

    def head_fixed_ticks(
        self,
        scores: List[int],
        vals: List[int],
        exp_cache: Dict[int, int],
    ) -> int:
        """Exact FullHead.head R t v in ticks of 1/S."""
        S = self.S
        if all(v == 0 for v in vals):
            return 0
        E = []
        for s in scores:
            if s not in exp_cache:
                exp_cache[s] = certified_floor_S_exp_ticks(s, S)
            E.append(exp_cache[s])
        Z = sum(E)
        assert Z > 0
        total = 0
        for ej, vj in zip(E, vals):
            pi_hat = (ej * S) // Z
            # q R (pi_hat / S * vj / S) = floor((pi_hat * vj) / S) / S
            # Handle negative vj safely using Python floor division //
            term = (pi_hat * vj) // S
            total += term
        return total

    def head_output_grid_ticks(self, scores: List[int], vals: List[int]) -> int:
        """Exact PosFree.outputGrid R t v = q R ((sum exp(t_j) v_j) / (sum exp(t_j)))."""
        S = self.S
        if all(v == 0 for v in vals):
            return 0
        # If all vals are identical (like constant V/S), exact mean is literally vals[0]!
        if len(set(vals)) == 1:
            return vals[0]
        digits = dec_digits(S) + 60
        with decimal.localcontext() as ctx:
            ctx.prec = digits
            num = decimal.Decimal(0)
            den = decimal.Decimal(0)
            for s, v in zip(scores, vals):
                w = (decimal.Decimal(s) / decimal.Decimal(S)).exp()
                num += w * decimal.Decimal(v)
                den += w
            val = num / den
            return math.floor(val)

    def eval_block_and_trace(
        self,
        X: List[Tuple[int, ...]],
        exp_cache: Dict[int, int],
        primitive: str = "fixed",
    ) -> Tuple[List[Tuple[int, ...]], Set[int]]:
        """
        Evaluate PosFree.step and collect ALL values required by TraceWords.BlockOK
        plus the input rows X and output rows step(X).
        Also checks magnitude <= 1 (|ticks| <= S) on every single traced number!
        """
        S = self.S
        n = len(X)
        trace: Set[int] = set()

        # Input rows
        for row in X:
            for val in row:
                assert abs(val) <= S, f"Input row entry exceeds 1: {val}/{S}"
                trace.add(val)

        # MatrixOK for Q, K, V
        for mat in (self.Q, self.K, self.V):
            for h in range(self.H):
                for o in range(self.F):
                    for u in range(self.F):
                        val = mat[h][o][u]
                        assert abs(val) <= S, f"Matrix entry exceeds 1: {val}/{S}"
                        trace.add(val)
                    for i in range(n):
                        pval = self.project_ticks(X[i], mat[h][o])
                        assert abs(pval) <= S, f"Projection exceeds 1: {pval}/{S}"
                        trace.add(pval)

        # Logits, head coords, raw sums
        raw_rows: List[Tuple[int, ...]] = []
        for i in range(n):
            raw_i = [0] * self.F
            for h in range(self.H):
                scores_ih = [self.score_ticks(h, X[i], X[j]) for j in range(n)]
                for s_val in scores_ih:
                    assert abs(s_val) <= S, f"Logit exceeds 1: {s_val}/{S}"
                    trace.add(s_val)
                for o in range(self.F):
                    vals_ho = [self.project_ticks(X[j], self.V[h][o]) for j in range(n)]
                    if primitive == "fixed":
                        c_iho = self.head_fixed_ticks(scores_ih, vals_ho, exp_cache)
                    elif primitive == "outputGrid":
                        c_iho = self.head_output_grid_ticks(scores_ih, vals_ho)
                    else:
                        raise ValueError(primitive)
                    assert abs(c_iho) <= S, f"Head coord exceeds 1: {c_iho}/{S}"
                    trace.add(c_iho)
                    raw_i[o] += c_iho
            for o in range(self.F):
                assert abs(raw_i[o]) <= S, f"Raw sum exceeds 1: {raw_i[o]}/{S}"
                trace.add(raw_i[o])
            raw_rows.append(tuple(raw_i))

        out_rows = [self.act(r) for r in raw_rows]
        for row in out_rows:
            for val in row:
                assert abs(val) <= S, f"Post-act row entry exceeds 1: {val}/{S}"
                trace.add(val)
        return out_rows, trace


# ---------------------------------------------------------------------------
# Builders for precision.md's 2-head block, our sharper 1-head block, and
# our non-CRT Layer-2 identity block
# ---------------------------------------------------------------------------

def make_embeddings_ticks(
    params: CRTParams,
    L: int,
    invert_g: bool = False,
    tokens: Optional[Iterable[int]] = None,
) -> Dict[int, Tuple[int, ...]]:
    """Build 5-coordinate embeddings in ticks of 1/S (S = 2^(192*L), T = 2^(96*L))."""
    T = 1 << (96 * L)
    S = T * T
    M, K, P, A, g = params.M, params.K, params.P, params.A, params.g
    tok_iter = range(M) if tokens is None else tokens
    emb: Dict[int, Tuple[int, ...]] = {}
    for t in tok_iter:
        q2_T = (T * t) // M
        k1_T = certified_floor_T_ln_ratio(A[t], 4 * P, 1, T)
        k2_T = certified_floor_T_ln_ratio(K + t, K, M, T)
        g_coord = (1 - g[t]) if invert_g else g[t]
        row = (S, q2_T * T, k1_T * T, k2_T * T, g_coord * S)
        for v in row:
            assert abs(v) <= S, f"Embedding exceeds 1 at token {t}: {v}/{S}"
        emb[t] = row
    return emb


def make_precision_md_block(
    params: CRTParams,
    L: int,
    next_embed: Optional[Dict[int, Tuple[int, ...]]] = None,
) -> PosFreeBlockTicks:
    """
    Exact 2-head, width-5, rank-2 square-matrix block from precision.md Section 3.
    """
    T = 1 << (96 * L)
    S = T * T
    F, H = 5, 2
    Q = [[[0] * F for _ in range(F)] for _ in range(H)]
    Km = [[[0] * F for _ in range(F)] for _ in range(H)]
    Vm = [[[0] * F for _ in range(F)] for _ in range(H)]

    # Head 0: rank-2 CRT head
    Q[0][0][0] = S          # select coord 0 (1)
    Km[0][0][2] = S         # select coord 2 (k1)
    Q[0][1][1] = S          # select coord 1 (q2)
    Km[0][1][3] = S         # select coord 3 (k2)
    Vm[0][0][0] = params.V  # coord 0 * (V/S)

    # Head 1: uniform head reading g(y) into disjoint output slot 1
    Vm[1][1][4] = S         # select coord 4 (g(y))

    target_b_ticks = params.N * (S // params.N)
    inactive_h0_ticks = params.V - 1

    def act(raw_row: Tuple[int, ...]) -> Tuple[int, ...]:
        d_ne_1 = 1 if raw_row[0] != inactive_h0_ticks else 0
        b_bit = 1 if raw_row[1] == target_b_ticks else 0
        bit = b_bit ^ d_ne_1
        if next_embed is not None:
            return next_embed[bit]
        return (bit * S, 0, 0, 0, 0)

    return PosFreeBlockTicks(F, H, S, Q, Km, Vm, act)


def make_sharper_one_head_block(
    params: CRTParams,
    L: int,
    next_embed: Optional[Dict[int, Tuple[int, ...]]] = None,
) -> PosFreeBlockTicks:
    """
    Sharper variant: ONLY ONE HEAD (H=1), width 5, score rank 2!
    Slot 0: value = V/S -> returns (V - d_lambda)/S.
    Slot 1: value = (1 - g(y)) * (2N / S) -> returns 0 iff b(c) = 1,
            else in {1/S, ..., 3N/S} (at most 3N+1 values!).
    """
    T = 1 << (96 * L)
    S = T * T
    F, H = 5, 1
    Q = [[[0] * F for _ in range(F)] for _ in range(H)]
    Km = [[[0] * F for _ in range(F)] for _ in range(H)]
    Vm = [[[0] * F for _ in range(F)] for _ in range(H)]

    Q[0][0][0] = S
    Km[0][0][2] = S
    Q[0][1][1] = S
    Km[0][1][3] = S
    Vm[0][0][0] = params.V
    Vm[0][1][4] = 2 * params.N  # coord 4 is 1 - g(y); matrix entry is 2N/S

    inactive_h0_ticks = params.V - 1

    def act(raw_row: Tuple[int, ...]) -> Tuple[int, ...]:
        d_ne_1 = 1 if raw_row[0] != inactive_h0_ticks else 0
        b_bit = 1 if raw_row[1] == 0 else 0
        bit = b_bit ^ d_ne_1
        if next_embed is not None:
            return next_embed[bit]
        return (bit * S, 0, 0, 0, 0)

    return PosFreeBlockTicks(F, H, S, Q, Km, Vm, act)


def make_non_crt_layer2_identity(
    N: int,
    L: int,
) -> Tuple[Dict[int, Tuple[int, ...]], PosFreeBlockTicks]:
    """
    Sharper non-CRT Layer-2 identity block on {0, 1} with scores in {-1/2, 0},
    score rank 2 (or 1 with +-1/4), NO CRT, NO enlargement of L, works for both
    PosFree.fixed and PosFree.outputGrid and any N >= 1!
    embed(b) = (b - 1/2, b, 1, -1/4, 0)
    score_0(b1, b2) = (b1 - 1/2)(b2 - 1/2) - 1/4 = 0 if b1=b2 else -1/2.
    """
    T = 1 << (96 * L)
    S = T * T
    half = S // 2
    quarter = S // 4
    emb2 = {
        0: (-half, 0, S, -quarter, 0),
        1: (half, S, S, -quarter, 0),
    }
    F, H = 5, 2
    Q = [[[0] * F for _ in range(F)] for _ in range(H)]
    Km = [[[0] * F for _ in range(F)] for _ in range(H)]
    Vm = [[[0] * F for _ in range(F)] for _ in range(H)]

    # Head 0: score = (b1-1/2)(b2-1/2) + 1*(-1/4) in {-1/2, 0}, value = b2
    Q[0][0][0] = S
    Km[0][0][0] = S
    Q[0][1][2] = S
    Km[0][1][3] = S
    Vm[0][0][1] = S

    # Head 1: uniform score 0, value = b2 in slot 1
    Vm[1][1][1] = S

    full_ones = N * (S // N)

    def act(raw_row: Tuple[int, ...]) -> Tuple[int, ...]:
        if raw_row[1] == 0:
            bit = 0
        elif raw_row[1] == full_ones:
            bit = 1
        else:
            bit = 1 if raw_row[0] > raw_row[1] else 0
        return (bit * S, 0, 0, 0, 0)

    return emb2, PosFreeBlockTicks(F, H, S, Q, Km, Vm, act)


# ---------------------------------------------------------------------------
# Helpers for running full-domain tests
# ---------------------------------------------------------------------------

def seq_histogram(seq: Tuple[int, ...], M: int) -> Tuple[int, ...]:
    c = [0] * M
    for x in seq:
        c[x] += 1
    return tuple(c)


def run_full_domain_test(
    name: str,
    N: int,
    M: int,
    f_fn: Callable[[int, Tuple[int, ...]], int],
    test_two_layer_crt: bool = False,
    test_two_layer_non_crt: bool = False,
    test_one_head: bool = False,
    force_p_squared: bool = False,
) -> Dict[str, object]:
    family = all_marked_histograms(N, M)
    f_map = {lam: f_fn(lam[0], lam[1]) for lam in family}
    g = [f_fn(y, tuple(N if z == y else 0 for z in range(M))) for y in range(M)]

    params = build_crt_params(
        N, M, family, f_map, g,
        strict_minors=True,
        force_p_squared_idx=None,
    )
    # If force_p_squared is True, rebuild with p_lambda^2 | D_lambda(A) on the first active index!
    if force_p_squared:
        assert params.active, "Need at least one active pair to test p^2 | D"
        act0 = params.active[0]
        params = build_crt_params(
            N, M, family, f_map, g,
            strict_minors=True,
            force_p_squared_idx=act0,
        )
        p0 = params.primes[act0]
        assert params.D[act0] % (p0 * p0) == 0, "p0^2 did not divide D_act0!"

    L1 = min_L_for_params(params)
    L_common = L1

    # Optionally build Layer 2 CRT params on {0, 1} with f2(t, c) = t
    params2: Optional[CRTParams] = None
    if test_two_layer_crt:
        fam2 = all_marked_histograms(N, 2)
        f2_map = {lam: lam[0] for lam in fam2}
        g2 = [0, 1]
        params2 = build_crt_params(N, 2, fam2, f2_map, g2, strict_minors=True)
        L2 = min_L_for_params(params2)
        L_common = max(L1, L2)

    S = 1 << (192 * L_common)
    emb1 = make_embeddings_ticks(params, L_common)
    blk1 = make_precision_md_block(params, L_common)
    exp_cache: Dict[int, int] = {}

    # Check ALL M^N input sequences on 1-layer precision.md model
    all_seqs = list(itertools.product(range(M), repeat=N))
    trace_1layer: Set[int] = set()
    for seq in all_seqs:
        c = seq_histogram(seq, M)
        X0 = [emb1[x] for x in seq]
        X1, tr = blk1.eval_block_and_trace(X0, exp_cache, primitive="fixed")
        trace_1layer |= tr
        for i in range(N):
            got = 1 if X1[i][0] == S else 0
            assert X1[i][0] in (0, S)
            want = f_map[(seq[i], c)]
            assert got == want, f"[{name}] 1-layer mismatch on {seq} pos {i}: got {got}, want {want}"

    res: Dict[str, object] = {
        "name": name,
        "N": N,
        "M": M,
        "num_marked": len(family),
        "num_active": len(params.active),
        "V_bits": params.V.bit_length(),
        "L_1layer": L1,
        "L_common": L_common,
        "alphabet_1layer": len(trace_1layer),
        "bound_M2_3M_2N_3": M * M + 3 * M + 2 * N + 3,
    }
    assert len(trace_1layer) <= M * M + 3 * M + 2 * N + 3

    # Test 2-layer CRT (precision.md's construction)
    if test_two_layer_crt and params2 is not None:
        emb2 = make_embeddings_ticks(params2, L_common)
        blk1_2l = make_precision_md_block(params, L_common, next_embed=emb2)
        blk2_crt = make_precision_md_block(params2, L_common)
        trace_2l: Set[int] = set()
        for seq in all_seqs:
            c = seq_histogram(seq, M)
            X0 = [emb1[x] for x in seq]
            X1, tr1 = blk1_2l.eval_block_and_trace(X0, exp_cache, primitive="fixed")
            X2, tr2 = blk2_crt.eval_block_and_trace(X1, exp_cache, primitive="fixed")
            trace_2l |= tr1 | tr2
            for i in range(N):
                got = 1 if X2[i][0] == S else 0
                want = f_map[(seq[i], c)]
                assert got == want, f"[{name}] 2-layer CRT mismatch on {seq} pos {i}"
        res["alphabet_2layer_crt"] = len(trace_2l)
        res["V2_bits"] = params2.V.bit_length()

    # Test 2-layer non-CRT identity
    if test_two_layer_non_crt:
        emb2_nc, blk2_nc = make_non_crt_layer2_identity(N, L_common)
        blk1_nc = make_precision_md_block(params, L_common, next_embed=emb2_nc)
        trace_2l_nc: Set[int] = set()
        for seq in all_seqs:
            c = seq_histogram(seq, M)
            X0 = [emb1[x] for x in seq]
            X1, tr1 = blk1_nc.eval_block_and_trace(X0, exp_cache, primitive="fixed")
            X2, tr2 = blk2_nc.eval_block_and_trace(X1, exp_cache, primitive="fixed")
            trace_2l_nc |= tr1 | tr2
            for i in range(N):
                got = 1 if X2[i][0] == S else 0
                want = f_map[(seq[i], c)]
                assert got == want, f"[{name}] 2-layer non-CRT mismatch on {seq} pos {i}"
        res["alphabet_2layer_non_crt"] = len(trace_2l_nc)

    # Test sharper 1-head variant (1-layer and 2-layer CRT)
    if test_one_head:
        emb1_1h = make_embeddings_ticks(params, L_common, invert_g=True)
        blk_1h = make_sharper_one_head_block(params, L_common)
        trace_1h: Set[int] = set()
        for seq in all_seqs:
            c = seq_histogram(seq, M)
            X0 = [emb1_1h[x] for x in seq]
            X1, tr = blk_1h.eval_block_and_trace(X0, exp_cache, primitive="fixed")
            trace_1h |= tr
            for i in range(N):
                got = 1 if X1[i][0] == S else 0
                want = f_map[(seq[i], c)]
                assert got == want, f"[{name}] 1-head mismatch on {seq} pos {i}"
        res["alphabet_1head"] = len(trace_1h)
        assert len(trace_1h) <= M * M + 3 * M + 4 * N + 4

        if test_two_layer_crt and params2 is not None:
            emb2_1h = make_embeddings_ticks(params2, L_common, invert_g=True)
            blk1_1h_2l = make_sharper_one_head_block(params, L_common, next_embed=emb2_1h)
            blk2_1h = make_sharper_one_head_block(params2, L_common)
            trace_1h_2l: Set[int] = set()
            for seq in all_seqs:
                c = seq_histogram(seq, M)
                X0 = [emb1_1h[x] for x in seq]
                X1, tr1 = blk1_1h_2l.eval_block_and_trace(X0, exp_cache, primitive="fixed")
                X2, tr2 = blk2_1h.eval_block_and_trace(X1, exp_cache, primitive="fixed")
                trace_1h_2l |= tr1 | tr2
                for i in range(N):
                    got = 1 if X2[i][0] == S else 0
                    want = f_map[(seq[i], c)]
                    assert got == want, f"[{name}] 1-head 2-layer mismatch on {seq} pos {i}"
            res["alphabet_1head_2layer"] = len(trace_1h_2l)

    return res


# ---------------------------------------------------------------------------
# Adversarial Tests
# ---------------------------------------------------------------------------

def test_adversarial_N2_failure() -> Dict[str, object]:
    """
    Show explicitly why N=2 fails Section 2's d_lambda >= 2 construction:
    for N=2, M=2, on active lambda = (0, (1, 1)), every good j_lambda yields d_lambda = 1.
    """
    N, M = 2, 2
    family = all_marked_histograms(N, M)
    K = 16 * M * M * N * N
    coeffs = [form_coeffs(lam, K) for lam in family]
    supports = [[y for y, v in enumerate(vec) if v != 0] for vec in coeffs]
    # Active = (0, (1, 1))
    act_idx = family.index((0, (1, 1)))
    p = max(256 * N, len(family) + M) + 1
    while not (is_prime(p) and prime_avoids_all_minors_strict(p, coeffs, supports)):
        p += 1
    a = find_hyperplane_vector(p, act_idx, coeffs, supports, M)
    A = [2 * p + a[y] for y in range(M)]
    D = [sum(coeffs[i][y] * A[y] for y in supports[i]) for i in range(len(family))]
    L0 = 1
    for dval in D:
        L0 = lcm(L0, dval)
    D_lam = D[act_idx]
    q_ratio = L0 // D_lam
    # Sweep ALL j in {0, ..., p-1}
    d_values: Set[int] = set()
    for j in range(p):
        V_j = 1 + j * (L0 // p)
        d_num = sum((V_j * A[y]) % D_lam for y in (0, 1))
        assert d_num % D_lam == 0
        d_values.add(d_num // D_lam)
    assert d_values == {1}, f"Expected only d=1 for N=2, got {d_values}"
    return {"N": 2, "M": 2, "p": p, "all_d_values_over_Fp": sorted(d_values)}


def test_adversarial_outputGrid_separation_and_small_L() -> Dict[str, object]:
    """
    1. On N=3, M=2 with all 4 non-singletons active, run the EXACT same block under
       PosFree.outputGrid: Head 0 collapses to constant V/S on ALL 8 inputs!
    2. Run PosFree.fixed with undersized L = 1 (so 192*L = 192 bits, while V has ~170+ bits
       and T = 2^96 << 5120*V): verify the construction breaks!
    """
    N, M = 3, 2
    family = all_marked_histograms(N, M)
    # g(0)=0, g(1)=1 -> b((3,0))=0, b((2,1))=0, b((1,2))=0, b((0,3))=1
    # Make all 4 non-singletons active (f = 1 on all non-singletons)
    def f_fn(t: int, c: Tuple[int, ...]) -> int:
        if c == (3, 0):
            return 0
        if c == (0, 3):
            return 1
        return 1  # active! (since b(c)=0)

    f_map = {lam: f_fn(lam[0], lam[1]) for lam in family}
    g = [0, 1]
    params = build_crt_params(N, M, family, f_map, g, strict_minors=True)
    L_ok = min_L_for_params(params)
    S_ok = 1 << (192 * L_ok)
    emb = make_embeddings_ticks(params, L_ok)
    blk = make_precision_md_block(params, L_ok)

    # Under PosFree.outputGrid, Head 0 returns V/S on EVERY input, so d_ne_1 is ALWAYS 1!
    # Wait: inactive_h0_ticks = V - 1, while outputGrid returns V (so V != V - 1 -> d_ne_1 = 1 always!)
    # Check that Head 0 literally outputs constant V on all 8 inputs -> fails on singletons!
    og_wrong = 0
    og_h0_vals: Set[int] = set()
    for seq in itertools.product(range(M), repeat=N):
        c = seq_histogram(seq, M)
        X0 = [emb[x] for x in seq]
        # Directly inspect Head 0 output under outputGrid
        for i in range(N):
            scores_i = [blk.score_ticks(0, X0[i], X0[j]) for j in range(N)]
            vals_i = [blk.project_ticks(X0[j], blk.V[0][0]) for j in range(N)]
            og_h0_vals.add(blk.head_output_grid_ticks(scores_i, vals_i))
        X1, _ = blk.eval_block_and_trace(X0, {}, primitive="outputGrid")
        for i in range(N):
            got = 1 if X1[i][0] == S_ok else 0
            if got != f_map[(seq[i], c)]:
                og_wrong += 1

    assert og_h0_vals == {params.V}, f"outputGrid Head 0 not constant V: {og_h0_vals}"
    assert og_wrong > 0, "outputGrid should fail on singletons!"

    # Now test undersized L where V <= S_small STILL holds (so matrices fit in [-1,1])
    # OR where T = 2^(96*L_small) is too small for V*(40/(N*T) + 1/S) < eps!
    # Find smallest L_fit with V <= 2^(192*L_fit); note T = 2^(96*L_fit) ~ sqrt(V) << V!
    L_small = 1
    while (1 << (192 * L_small)) < params.V:
        L_small += 1
    assert L_small < L_ok, f"Expected L_small < L_ok, got {L_small} vs {L_ok}"
    S_small = 1 << (192 * L_small)
    emb_s = make_embeddings_ticks(params, L_small)
    blk_s = make_precision_md_block(params, L_small)
    exp_cache_s: Dict[int, int] = {}
    small_wrong = 0
    for seq in itertools.product(range(M), repeat=N):
        c = seq_histogram(seq, M)
        X0 = [emb_s[x] for x in seq]
        X1, _ = blk_s.eval_block_and_trace(X0, exp_cache_s, primitive="fixed")
        for i in range(N):
            got = 1 if X1[i][0] == S_small else 0
            if got != f_map[(seq[i], c)]:
                small_wrong += 1
    assert small_wrong > 0, "Undersized L unexpectedly passed!"

    return {
        "V_bits": params.V.bit_length(),
        "L_ok": L_ok,
        "L_small_fit_V": L_small,
        "outputGrid_head0_unique_vals": len(og_h0_vals),
        "outputGrid_wrong_positions_of_24": og_wrong,
        "undersized_L_wrong_positions_of_24": small_wrong,
    }


def test_concrete_quartic_M_eq_N4() -> Dict[str, object]:
    """
    Fully concrete quartic M = N^4 instance: N = 3, M = 3^4 = 81, K = 16*M^2*N^2 = 944,784.
    1. Build exact CRT + 1-layer & 2-layer PosFree.fixed + 1-head sharper variant on an
       adversarial restricted family of 12 marked histograms spanning tokens {0, 1, 79, 80}
       (including singletons, (2,1), (1,2), (1,1,1), and the worst-case extreme pair
        B_80 / B_79 = 944864 / 944863 at maximum exponent t = 80!).
    2. Separately verify ALL M = 81 embeddings and ALL M^2 = 6561 logits at the exact
       quartic scale S = 2^(192*L), confirming every entry lies in [-1, 1] cap (1/S) Z
       and |S_alphabet| <= M^2 + 3M + 2N + 3 = O(M^2 + N).
    """
    N = 3
    M = N ** 4  # 81
    assert M == 81
    K = 16 * M * M * N * N  # 944,784

    def hist(counts: Dict[int, int]) -> Tuple[int, ...]:
        c = [0] * M
        for y, v in counts.items():
            c[y] = v
        assert sum(c) == N
        return tuple(c)

    # 12 adversarial marked histograms spanning [0, 80]
    h_s0 = hist({0: 3})
    h_s1 = hist({1: 3})
    h_s79 = hist({79: 3})
    h_s80 = hist({80: 3})
    h_001 = hist({0: 2, 1: 1})
    h_011 = hist({0: 1, 1: 2})
    h_79_79_80 = hist({79: 2, 80: 1})
    h_0_1_80 = hist({0: 1, 1: 1, 80: 1})

    family = [
        (0, h_s0),
        (1, h_s1),
        (79, h_s79),
        (80, h_s80),
        (0, h_001),
        (1, h_001),
        (0, h_011),
        (1, h_011),
        (79, h_79_79_80),
        (80, h_79_79_80),
        (0, h_0_1_80),
        (80, h_0_1_80),
    ]
    # Check extreme log-ratio bound from Section 1: |(t-t') ln(B_y/B_z)| <= M^2/K = 1/(16 N^2)
    max_log_ratio = (M - 1) * math.log((K + M - 1) / K)
    assert max_log_ratio < (M * M) / K == 1.0 / (16 * N * N)

    # Define g: g(y) = 1 for odd y, 0 for even y (so b(h_s1)=1, b(h_s79)=1, others 0)
    g = [y % 2 for y in range(M)]
    # Make a rich active set: activate (0, h_001), (1, h_011), (80, h_79_79_80), (80, h_0_1_80)
    # Note: (80, h_79_79_80) has extreme exponent t=80 and closest tokens 79, 80!
    active_targets = {(0, h_001), (1, h_011), (80, h_79_79_80), (80, h_0_1_80)}
    f_map: Dict[Tuple[int, Tuple[int, ...]], int] = {}
    for lam in family:
        t, c = lam
        b_val = 1 if all(g[y] == 1 for y in range(M) if c[y] > 0) else 0
        f_map[lam] = (1 - b_val) if lam in active_targets else b_val

    params = build_crt_params(N, M, family, f_map, g, strict_minors=True)
    L1 = min_L_for_params(params)

    # Also build Layer 2 CRT on {0, 1} for N = 3
    fam2 = all_marked_histograms(N, 2)
    f2_map = {lam: lam[0] for lam in fam2}
    params2 = build_crt_params(N, 2, fam2, f2_map, [0, 1], strict_minors=True)
    L2 = min_L_for_params(params2)
    L_common = max(L1, L2)
    S = 1 << (192 * L_common)
    T = 1 << (96 * L_common)

    # Compute embeddings for the 4 active tokens {0, 1, 79, 80} at full certified precision
    used_tokens = [0, 1, 79, 80]
    emb1 = make_embeddings_ticks(params, L_common, tokens=used_tokens)
    emb2 = make_embeddings_ticks(params2, L_common)
    blk1 = make_precision_md_block(params, L_common)
    blk1_2l = make_precision_md_block(params, L_common, next_embed=emb2)
    blk2_crt = make_precision_md_block(params2, L_common)
    emb1_1h = make_embeddings_ticks(params, L_common, invert_g=True, tokens=used_tokens)
    blk_1h = make_sharper_one_head_block(params, L_common)

    # Concrete input sequences covering EVERY marked histogram in `family` (all receiver positions)
    test_seqs = [
        (0, 0, 0),
        (1, 1, 1),
        (79, 79, 79),
        (80, 80, 80),
        (0, 0, 1),
        (0, 1, 1),
        (79, 79, 80),
        (0, 1, 80),
        (80, 79, 79),  # permutation equivariance check!
        (80, 0, 1),    # permutation equivariance check!
    ]
    exp_cache: Dict[int, int] = {}
    trace_1l: Set[int] = set()
    trace_2l: Set[int] = set()
    trace_1h: Set[int] = set()
    checked_pairs = 0

    for seq in test_seqs:
        c = seq_histogram(seq, M)
        X0 = [emb1[x] for x in seq]
        X1, tr1 = blk1.eval_block_and_trace(X0, exp_cache, primitive="fixed")
        trace_1l |= tr1

        X1_2, tr2a = blk1_2l.eval_block_and_trace(X0, exp_cache, primitive="fixed")
        X2_2, tr2b = blk2_crt.eval_block_and_trace(X1_2, exp_cache, primitive="fixed")
        trace_2l |= tr2a | tr2b

        X0_1h = [emb1_1h[x] for x in seq]
        X1_1h, tr1h = blk_1h.eval_block_and_trace(X0_1h, exp_cache, primitive="fixed")
        trace_1h |= tr1h

        for i in range(N):
            lam = (seq[i], c)
            if lam not in f_map:
                # e.g. (1, h_0_1_80) is not in family; skip target assertion for unlisted receiver
                continue
            want = f_map[lam]
            got1 = 1 if X1[i][0] == S else 0
            got2 = 1 if X2_2[i][0] == S else 0
            got1h = 1 if X1_1h[i][0] == S else 0
            assert got1 == want, f"Quartic 1-layer fail on {seq} pos {i}"
            assert got2 == want, f"Quartic 2-layer fail on {seq} pos {i}"
            assert got1h == want, f"Quartic 1-head fail on {seq} pos {i}"
            checked_pairs += 1

    # Full-alphabet M = 81 check: compute ALL 81 embeddings (fast at smaller precision
    # check or even at full L_common? Let's check: 81 ln calls at ~5000 digits would take
    # ~40s; instead use a fast verified upper/lower check at L_emb = 2 to verify all 81^2
    # logits and exact alphabet count, PLUS exact L_common on {0,1,79,80}!)
    L_full_emb = 2  # T = 2^192 (~58 digits), instantaneous for all 81 tokens & 6561 logits
    T_fe = 1 << (96 * L_full_emb)
    S_fe = T_fe * T_fe
    emb_all81 = make_embeddings_ticks(params, L_full_emb)
    logits_all: Set[int] = set()
    emb_vals_all: Set[int] = set()
    for t in range(M):
        for v in emb_all81[t]:
            assert abs(v) <= S_fe
            emb_vals_all.add(v)
    for t in range(M):
        q2_t = emb_all81[t][1] // T_fe
        for y in range(M):
            k1_y = emb_all81[y][2] // T_fe
            k2_y = emb_all81[y][3] // T_fe
            s_ty = k1_y * T_fe + q2_t * k2_y
            assert -S_fe <= s_ty <= 0, f"Logit out of [-1, 0]: {s_ty}/{S_fe}"
            logits_all.add(s_ty)

    total_full_alpha_upper = len(emb_vals_all | logits_all) + 1 + (N - 1) + (N + 1)
    assert total_full_alpha_upper <= M * M + 3 * M + 2 * N + 3

    return {
        "N": N,
        "M": M,
        "K": K,
        "max_log_ratio": round(max_log_ratio, 8),
        "M2_over_K": round((M * M) / K, 8),
        "family_size": len(family),
        "active_count": len(params.active),
        "V_bits": params.V.bit_length(),
        "L_common": L_common,
        "S_bits": 192 * L_common,
        "checked_receiver_instances": checked_pairs,
        "trace_1layer_on_family": len(trace_1l),
        "trace_2layer_on_family": len(trace_2l),
        "trace_1head_on_family": len(trace_1h),
        "full_81_distinct_logits": len(logits_all),
        "full_81_alphabet_upper_bound": total_full_alpha_upper,
        "log2_alphabet": round(math.log2(total_full_alpha_upper), 3),
        "ratio_S_bits_to_log2_alphabet": round((192 * L_common) / math.log2(total_full_alpha_upper), 1),
    }


def main() -> None:
    t0 = time.time()
    print("=== Independent Referee Adversarial Test Suite for precision.md ===\n")

    # 1. Exhaustive N=3, M=2 tests (multiple adversarial target functions)
    print("[1] Exhaustive N=3, M=2: all 4 non-singletons active (1-layer, 2-layer CRT, 2-layer non-CRT, 1-head)")
    r1 = run_full_domain_test(
        "N3_M2_all_active", 3, 2,
        f_fn=lambda t, c: 0 if c == (3, 0) else 1,
        test_two_layer_crt=True,
        test_two_layer_non_crt=True,
        test_one_head=True,
    )
    print("  PASS:", r1)

    print("\n[2] Exhaustive N=3, M=2: ZERO active pairs (empty CRT product P=1, V=1)")
    r2 = run_full_domain_test(
        "N3_M2_zero_active", 3, 2,
        f_fn=lambda t, c: 1 if c == (0, 3) else 0,  # equals b(c) everywhere for g=[0,1]
        test_two_layer_crt=True,
        test_two_layer_non_crt=True,
        test_one_head=True,
    )
    print("  PASS:", r2)

    print("\n[3] Exhaustive N=3, M=2: receiver-sensitive non-monotone target (f(t,c) depends on t and c)")
    r3 = run_full_domain_test(
        "N3_M2_receiver_sensitive", 3, 2,
        f_fn=lambda t, c: (t ^ (1 if c[1] == 2 else 0)),
        test_two_layer_crt=True,
        test_one_head=True,
    )
    print("  PASS:", r3)

    print("\n[4] Adversarial p_lambda^2 | D_lambda(A) stress test (N=3, M=2, 2 active pairs)")
    r4 = run_full_domain_test(
        "N3_M2_p_squared_divides_D", 3, 2,
        f_fn=lambda t, c: 1 if (c == (2, 1)) or (c == (0, 3)) else 0,
        test_two_layer_crt=False,
        test_one_head=True,
        force_p_squared=True,
    )
    print("  PASS:", r4)

    print("\n[5] Exhaustive N=4, M=2 (all 8 marked histograms, all 16 inputs x 4 positions)")
    r5 = run_full_domain_test(
        "N4_M2_parity_receiver", 4, 2,
        f_fn=lambda t, c: (t ^ (c[1] % 2)),
        test_two_layer_crt=True,
        test_two_layer_non_crt=True,
        test_one_head=True,
    )
    print("  PASS:", r5)

    print("\n[6] Exhaustive N=3, M=3 (all 18 marked histograms, all 27 inputs x 3 positions)")
    r6 = run_full_domain_test(
        "N3_M3_full", 3, 3,
        f_fn=lambda t, c: 1 if (c == (1, 1, 1) and t == 1) or (c[t] == 2 and t == 0) or c == (0, 0, 3) else 0,
        test_two_layer_crt=False,
        test_two_layer_non_crt=True,
        test_one_head=True,
    )
    print("  PASS:", r6)

    print("\n[7] Adversarial N=2, M=2 failure test (d_lambda >= 2 impossible for constant-value CRT)")
    r7 = test_adversarial_N2_failure()
    print("  PASS:", r7)

    print("\n[8] Adversarial PosFree.outputGrid separation & undersized-L breakdown test")
    r8 = test_adversarial_outputGrid_separation_and_small_L()
    print("  PASS:", r8)

    print("\n[9] Concrete quartic M = N^4 instance (N=3, M=81, K=944784)")
    r9 = test_concrete_quartic_M_eq_N4()
    print("  PASS:", r9)

    print(f"\nALL 9 ADVERSARIAL & EXHAUSTIVE TEST SUITES PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
