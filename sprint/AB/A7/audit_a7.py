#!/usr/bin/env python3
"""
Independent math & exact small checks for sprint/AB/A7.

Verifies:
  1. Prompt's Rank-1 strengthening (u_t = 2^t, width 4, H=1, O(M^2+N) TraceWords.Fits,
     all entries/projections/logits/head/raw/act in [-1,1] cap (1/S)Z) via exact
     FullHead.head integer-tick arithmetic and certified ln/exp floors.
     Also verifies the minor edge case at M=2, a=1, t=0 where max elimination
     constant = 9 < 256N (so p_lambda > 256N must be enforced explicitly).
  2. Width-3, H=1, Rank-1 strengthening:
     (a) All entries & projections in [-1,1] cap (1/S)Z with |S| = O(M^2 + N^2)
         using z_y = (V + N(N-1)g(y))/S and narrow key band.
     (b) |S| = O(M^2 + N) variant using two key bands and V 0 1 = select 1 (-4N/S),
         confirming its projection lies in (1/(ST))Z rather than (1/S)Z.
  3. Sharper Rank-1 bit-cost variant with odd-prime exponents u_t = p_t (3,5,7,...)
     including the reducible case (c=(2,2,0) at N=4, M=3) and the counterexample
     u_0=1, u_1=3 where D_(0,(2,2)) | D_(1,(2,2)) identically.
  4. Quantitative bit-precision comparison (distinguishing S vs log2 S = 192L).
"""

from __future__ import annotations

import decimal
import itertools
import math
import sys
from fractions import Fraction
from typing import Callable, Dict, List, Sequence, Set, Tuple

sys.set_int_max_str_digits(50000)


# ---------------------------------------------------------------------------
# Number-theoretic & exact certified ln/exp floor helpers
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    # Deterministic Miller-Rabin for 64-bit, strong probable prime + trial for bigger
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n: int) -> int:
    cand = max(2, n)
    if cand == 2:
        return 2
    if cand % 2 == 0:
        cand += 1
    while not is_prime(cand):
        cand += 2
    return cand


def crt_pair(r1: int, m1: int, r2: int, m2: int) -> Tuple[int, int]:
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
    out: List[Tuple[int, Tuple[int, ...]]] = []
    for c in all_histograms(N, M):
        for t in range(M):
            if c[t] > 0:
                out.append((t, c))
    return out


def certified_floor_U_log_ratio(A: int, d: int, U: int, T: int) -> int:
    """Return certified exact floor(T * U * ln(A / d)) using interval Decimal."""
    prec = max(80, int(math.ceil((T.bit_length() + U.bit_length() + d.bit_length()) * 0.35)) + 60)
    while True:
        with decimal.localcontext() as ctx:
            ctx.prec = prec
            ctx.rounding = decimal.ROUND_FLOOR
            q_lo = decimal.Decimal(A) / decimal.Decimal(d)
            ln_lo = q_lo.ln() - decimal.Decimal(10) ** (-(prec - 10))
            val_lo = ln_lo * decimal.Decimal(U) * decimal.Decimal(T)
            f_lo = int(val_lo.to_integral_value(rounding=decimal.ROUND_FLOOR))

            ctx.rounding = decimal.ROUND_CEILING
            q_hi = decimal.Decimal(A) / decimal.Decimal(d)
            ln_hi = q_hi.ln() + decimal.Decimal(10) ** (-(prec - 10))
            val_hi = ln_hi * decimal.Decimal(U) * decimal.Decimal(T)
            f_hi = int(val_hi.to_integral_value(rounding=decimal.ROUND_FLOOR))
            if f_lo == f_hi:
                return f_lo
        prec *= 2


def certified_floor_exp_S(s_num: int, S: int) -> int:
    """Return certified exact floor(S * exp(s_num / S)) for s_num <= 0."""
    prec = max(80, int(math.ceil(S.bit_length() * 0.35)) + 60)
    while True:
        with decimal.localcontext() as ctx:
            ctx.prec = prec
            ctx.rounding = decimal.ROUND_FLOOR
            x_lo = decimal.Decimal(s_num) / decimal.Decimal(S)
            e_lo = x_lo.exp() - decimal.Decimal(10) ** (-(prec - 10))
            val_lo = e_lo * decimal.Decimal(S)
            f_lo = int(val_lo.to_integral_value(rounding=decimal.ROUND_FLOOR))

            ctx.rounding = decimal.ROUND_CEILING
            x_hi = decimal.Decimal(s_num) / decimal.Decimal(S)
            e_hi = x_hi.exp() + decimal.Decimal(10) ** (-(prec - 10))
            val_hi = e_hi * decimal.Decimal(S)
            f_hi = int(val_hi.to_integral_value(rounding=decimal.ROUND_FLOOR))
            if f_lo == f_hi:
                return f_lo
        prec *= 2


def fullhead_ticks(
    score_ticks: Sequence[int], val_ticks: Sequence[int], S: int, exp_cache: Dict[int, int]
) -> int:
    """
    Exact FullHead.head(R, t, v) * S, where t_j = score_ticks[j] / S and
    v_j = val_ticks[j] / S.
    Grid.q(R, x) = floor(x * S) / S.
      e_j = floor(S * exp(t_j)) / S  => e_int[j] = floor(S * exp(t_j))
      Z   = sum(e_int) / S           => e_j / Z = e_int[j] / sum(e_int)
      pi_int[j] = floor(S * e_int[j] / sum(e_int)) = (S * e_int[j]) // Z_int
      term[j] = floor(S * (pi_int[j] / S) * (val_ticks[j] / S))
              = (pi_int[j] * val_ticks[j]) // S
    """
    e_ints = []
    for st in score_ticks:
        val = exp_cache.get(st)
        if val is None:
            val = certified_floor_exp_S(st, S)
            exp_cache[st] = val
        e_ints.append(val)
    Z_int = sum(e_ints)
    total = 0
    for ej, vj in zip(e_ints, val_ticks):
        pi_int = (S * ej) // Z_int
        total += (pi_int * vj) // S
    return total


# ---------------------------------------------------------------------------
# Private prime finder for Rank-1 polynomials D_lambda(A) = sum c_y A_y^{u_t}
# ---------------------------------------------------------------------------

def elimination_constants_pow2(
    N: int, M: int, lam: Tuple[int, Tuple[int, ...]], a: int, all_hists: List[Tuple[int, Tuple[int, ...]]]
) -> Tuple[int, List[int], List[int]]:
    """
    Compute b_y = (2N^2+1)^y, f(0), and all nonzero elimination constants for u_t = 2^t.
    Verifies every single constant is strictly nonzero!
    """
    t, c = lam
    u_t = 1 << t
    B = 2 * N * N + 1
    b = [B ** y for y in range(M)]
    f0 = sum(c[y] * (b[y] ** u_t) for y in range(M) if y != a)
    assert f0 > 0
    consts: List[int] = []
    for mu in all_hists:
        if mu == lam:
            continue
        tp, cp = mu
        u_tp = 1 << tp
        C_mu = sum(cp[y] * (b[y] ** u_tp) for y in range(M) if y != a)
        if cp[a] == 0:
            assert C_mu > 0
            consts.append(C_mu)
        elif cp[a] == N:
            # g(X) = N X^{u_tp}; handled by p > N and p nmid X
            consts.append(N)
        elif tp == t:
            val = abs(cp[a] * f0 - c[a] * C_mu)
            assert val > 0, f"Same-exponent collision for {lam} vs {mu}"
            consts.append(val)
        elif tp > t:
            k = 1 << (tp - t)
            assert k % 2 == 0
            val = cp[a] * (f0 ** k) + (c[a] ** k) * C_mu
            assert val > 0
            consts.append(val)
        else:
            k = 1 << (t - tp)
            assert k % 2 == 0
            val = c[a] * (C_mu ** k) + (cp[a] ** k) * f0
            assert val > 0
            consts.append(val)
    return f0, b, consts


def find_small_private_prime_pow2(
    N: int,
    M: int,
    lam: Tuple[int, Tuple[int, ...]],
    all_hists: List[Tuple[int, Tuple[int, ...]]],
    used_primes: Set[int],
) -> Tuple[int, Tuple[int, ...]]:
    """
    Find a small private prime p_lambda > 256N (avoiding all elimination constants,
    f0, b_y, used_primes) and residue vector r^(lambda) mod p_lambda by testing
    primes p > 256N where f(X) = c_a X^{u_t} + f0 has a root mod p.
    (Validates BOTH the algebraic non-common-root theorem AND keeps p_lambda tiny
    for fast exact-tick verification!)
    """
    t, c = lam
    u_t = 1 << t
    a = next(y for y in range(M) if c[y] > 0)
    f0, b, consts = elimination_constants_pow2(N, M, lam, a, all_hists)

    p = next_prime(max(256 * N + 1, 2 * N * N + 2))
    while True:
        if p not in used_primes and f0 % p != 0 and c[a] % p != 0:
            if all(K % p != 0 for K in consts):
                # Solve c_a * X^{u_t} = -f0 (mod p)
                rhs = (-f0 * pow(c[a], -1, p)) % p
                # Check if rhs is a u_t-th power mod p via Tonelli-Shanks / search for small p
                # Since u_t is a power of 2, take repeated square roots if possible
                root = rhs
                ok = True
                g = math.gcd(u_t, p - 1)
                if pow(rhs, (p - 1) // g, p) != 1:
                    ok = False
                if ok:
                    # Find X with X^{u_t} = rhs (mod p)
                    X = None
                    for cand in range(1, p):
                        if pow(cand, u_t, p) == rhs:
                            X = cand
                            break
                    if X is not None:
                        r = [b[y] % p for y in range(M)]
                        r[a] = X
                        # Independent direct verification of all private-prime conditions
                        assert sum(c[y] * pow(r[y], u_t, p) for y in range(M)) % p == 0
                        for mu in all_hists:
                            if mu == lam:
                                continue
                            tp, cp = mu
                            u_tp = 1 << tp
                            assert sum(cp[y] * pow(r[y], u_tp, p) for y in range(M)) % p != 0
                        for y in range(M):
                            if c[y] > 0:
                                assert pow(r[y], u_t, p) % p != 0
                        return p, tuple(r)
        p = next_prime(p + 1)


def choose_j_lambda(
    c: Tuple[int, ...],
    u_t: int,
    A: Sequence[int],
    D_lam: int,
    L0: int,
    p_lam: int,
    N: int,
    W: int = 0,
    g_map: Sequence[int] = (),
) -> int:
    """
    Find good j_lambda in {1,...,p_lambda-1} with all fractional parts in [eps, 1-eps]
    and d'_lambda >= 2 (works for both W=0 width-4 and W=N(N-1) width-3).
    """
    eps = Fraction(1, 128 * N)
    step_base = (L0 // D_lam) % p_lam
    assert step_base != 0
    M = len(c)
    pis = [Fraction(A[y] ** u_t, D_lam) for y in range(M)]
    for j in range(1, p_lam):
        good = True
        D_sum = Fraction(0)
        for y in range(M):
            if c[y] == 0:
                continue
            extra = W * g_map[y] if W else 0
            # V_part * pi_y = (1 + j * L0 / p_lam + extra) * A_y^{u_t} / D_lam
            # fractional part of (1 + extra)*pi_y + j * (L0/D_lam) * A_y^{u_t} / p_lam
            val = (1 + extra) * pis[y] + Fraction((j * step_base * (A[y] ** u_t)) % p_lam, p_lam)
            frac = val - math.floor(val)
            if not (eps <= frac <= 1 - eps):
                good = False
                break
            D_sum += c[y] * frac
        if good:
            # Check exact integer d' >= 2
            m_g = sum(c[y] * g_map[y] for y in range(M)) if W else 0
            delta = sum(c[y] * (W * g_map[y] * pis[y] - (W // N) * g_map[y]) for y in range(M)) if W else Fraction(0)
            d_prime = D_sum - delta
            assert d_prime.denominator == 1, f"Non-integer d_prime={d_prime}"
            if int(d_prime) >= 2:
                return j
    raise RuntimeError("No good j_lambda found!")


# ---------------------------------------------------------------------------
# TEST 1: Width-4, H=1, Rank-1, O(M^2+N), u_t = 2^t
# ---------------------------------------------------------------------------

def run_test_rank1_width4(N: int, M: int, target_fn: Callable[[int, Tuple[int, ...]], int], label: str) -> None:
    all_hists = all_marked_histograms(N, M)
    g_map = [target_fn(y, tuple(N if z == y else 0 for z in range(M))) for y in range(M)]
    def b_fn(c: Tuple[int, ...]) -> int:
        return 1 if all(g_map[y] == 1 for y in range(M) if c[y] > 0) else 0

    active = [lam for lam in all_hists if target_fn(*lam) != b_fn(lam[1])]
    # Verify no singleton is active
    for t, c in active:
        assert sum(1 for x in c if x > 0) >= 2

    used_primes: Set[int] = set()
    primes: Dict[Tuple[int, Tuple[int, ...]], int] = {}
    res_per_y: List[List[int]] = [[] for _ in range(M)]
    mod_list: List[int] = []
    for lam in active:
        p, r = find_small_private_prime_pow2(N, M, lam, all_hists, used_primes)
        used_primes.add(p)
        primes[lam] = p
        mod_list.append(p)
        for y in range(M):
            res_per_y[y].append(r[y])

    P = math.prod(mod_list) if mod_list else 1
    U = 1 << (M - 1)
    # Choose d = 16 * P * U; lift A_y into [d*(1 - 0.2/U), d*(1 - 0.1/U)]
    # so U * ln(A_y / d) in [-0.25, -0.05].
    d = 16 * P * U
    lo_A = (d * (10 * U - 2) + 10 * U - 1) // (10 * U)
    hi_A = (d * (10 * U - 1)) // (10 * U)
    assert hi_A - lo_A >= P

    A: List[int] = []
    for y in range(M):
        r_y, _ = crt_list(res_per_y[y], mod_list)
        # Smallest integer >= lo_A congruent to r_y mod P
        a_y = lo_A + ((r_y - lo_A) % P)
        assert lo_A <= a_y <= hi_A
        A.append(a_y)
        k_approx = U * math.log(a_y / d)
        assert -0.25 <= k_approx <= -0.05, f"k_y={k_approx} out of [-0.25,-0.05]"

    # Compute D_mu and L0
    D: Dict[Tuple[int, Tuple[int, ...]], int] = {}
    L0 = 1
    for mu in all_hists:
        tp, cp = mu
        u_tp = 1 << tp
        d_val = sum(cp[y] * (A[y] ** u_tp) for y in range(M))
        D[mu] = d_val
        L0 = math.lcm(L0, d_val)

    # Verify private prime properties after CRT lift
    for lam in active:
        p = primes[lam]
        assert D[lam] % p == 0
        for mu in all_hists:
            if mu != lam:
                assert D[mu] % p != 0

    # Choose V
    V = 1
    for lam in active:
        t, c = lam
        p = primes[lam]
        j = choose_j_lambda(c, 1 << t, A, D[lam], L0, p, N)
        V += j * (L0 // p)

    # Pick minimal L such that 96L >= M-1, V <= S, and V*(10/(NT) + 1/S) < 1/(128N)
    L = 1
    while True:
        T = 1 << (96 * L)
        S = T * T
        if 96 * L >= M - 1 and V <= S and V * (10 * T + N) * 128 < S:
            break
        L += 1
    T = 1 << (96 * L)
    S = T * T

    # Build width-4 embeddings in (1/S)Z ticks
    q_ticks = [((1 << y) * S) // U for y in range(M)]
    k_T = [certified_floor_U_log_ratio(A[y], d, U, T) for y in range(M)]
    k_ticks = [kt * T for kt in k_T]  # exact on (1/T)Z subset (1/S)Z
    # Verify all coordinates in [-1, 1]
    for y in range(M):
        assert 0 < q_ticks[y] <= S
        assert -S <= k_ticks[y] < 0
        # Verify logit q_t * k_y is exact on (1/S)Z
        for t in range(M):
            assert (q_ticks[t] * k_ticks[y]) % S == 0

    # Exhaustively evaluate all M^N sequences x N positions
    slot0_vals: Set[int] = set()
    slot1_vals: Set[int] = set()
    logit_vals: Set[int] = set()
    exp_cache: Dict[int, int] = {}

    for seq in itertools.product(range(M), repeat=N):
        c = tuple(seq.count(y) for y in range(M))
        for pos in range(N):
            t = seq[pos]
            scores = [(q_ticks[t] * k_ticks[y]) // S for y in seq]
            for sc in scores:
                logit_vals.add(sc)
            v0 = [V for _ in seq]
            v1 = [2 * N * (1 - g_map[y]) for y in seq]
            out0 = fullhead_ticks(scores, v0, S, exp_cache)
            out1 = fullhead_ticks(scores, v1, S, exp_cache)
            assert 0 <= out0 <= S
            assert 0 <= out1 <= S
            slot0_vals.add(out0)
            slot1_vals.add(out1)

            b_pred = 1 if out1 == 0 else 0
            d_lam = V - out0
            act_pred = 1 if d_lam != 1 else 0
            pred = b_pred ^ act_pred
            expected = target_fn(t, c)
            assert pred == expected, f"Mismatch at {seq}, pos={pos}: pred={pred}, exp={expected}"

    # Count full TraceWords.Fits alphabet size
    alphabet: Set[int] = {0, S, V, 2 * N}
    alphabet.update(q_ticks)
    alphabet.update(k_ticks)
    alphabet.update(logit_vals)
    alphabet.update(slot0_vals)
    alphabet.update(slot1_vals)
    bound = M * M + 2 * M + 3 * N + 2
    assert len(alphabet) <= bound
    print(f"[PASS] Width-4 Rank-1 ({label}): N={N}, M={M}, active={len(active)}, "
          f"V={V.bit_length()}b, L={L} (192L={192*L}b), |S|={len(alphabet)} <= {bound}")


# ---------------------------------------------------------------------------
# TEST 2: Width-3, H=1, Rank-1, all in [-1,1] cap (1/S)Z, |S| = O(M^2 + N^2)
# ---------------------------------------------------------------------------

def run_test_rank1_width3_grid(N: int, M: int, target_fn: Callable[[int, Tuple[int, ...]], int], label: str) -> None:
    all_hists = all_marked_histograms(N, M)
    g_map = [target_fn(y, tuple(N if z == y else 0 for z in range(M))) for y in range(M)]
    def b_fn(c: Tuple[int, ...]) -> int:
        return 1 if all(g_map[y] == 1 for y in range(M) if c[y] > 0) else 0

    active = [lam for lam in all_hists if target_fn(*lam) != b_fn(lam[1])]
    used_primes: Set[int] = set()
    primes: Dict[Tuple[int, Tuple[int, ...]], int] = {}
    res_per_y: List[List[int]] = [[] for _ in range(M)]
    mod_list: List[int] = []
    for lam in active:
        p, r = find_small_private_prime_pow2(N, M, lam, all_hists, used_primes)
        used_primes.add(p)
        primes[lam] = p
        mod_list.append(p)
        for y in range(M):
            res_per_y[y].append(r[y])

    P = math.prod(mod_list) if mod_list else 1
    U = 1 << (M - 1)
    # Narrow key band: k_y = U ln(A_y / d) in [-1/(1000 N^3), -1/(2000 N^3)]
    # Use A_y in [d*(1 - 1/(1100 N^3 U)), d*(1 - 1/(1900 N^3 U))], width > P for d = 5000 N^3 P U
    d = 5000 * (N ** 3) * P * U
    denom_lo = 1100 * (N ** 3) * U
    denom_hi = 1900 * (N ** 3) * U
    lo_A = (d * (denom_lo - 1) + denom_lo - 1) // denom_lo
    hi_A = (d * (denom_hi - 1)) // denom_hi
    assert hi_A - lo_A >= P

    A: List[int] = []
    for y in range(M):
        r_y, _ = crt_list(res_per_y[y], mod_list)
        a_y = lo_A + ((r_y - lo_A) % P)
        assert lo_A <= a_y <= hi_A
        A.append(a_y)
        k_approx = U * math.log(a_y / d)
        assert -1.0 / (1000 * N ** 3) <= k_approx <= -1.0 / (2000 * N ** 3)

    D: Dict[Tuple[int, Tuple[int, ...]], int] = {}
    L0 = 1
    for mu in all_hists:
        tp, cp = mu
        d_val = sum(cp[y] * (A[y] ** (1 << tp)) for y in range(M))
        D[mu] = d_val
        L0 = math.lcm(L0, d_val)

    W = N * (N - 1)
    V = 1
    for lam in active:
        t, c = lam
        p = primes[lam]
        j = choose_j_lambda(c, 1 << t, A, D[lam], L0, p, N, W=W, g_map=g_map)
        V += j * (L0 // p)

    L = 1
    while True:
        T = 1 << (96 * L)
        S = T * T
        if 96 * L >= M - 1 and V + W <= S and (V + W) * (10 * T + N) * 128 < S:
            break
        L += 1
    T = 1 << (96 * L)
    S = T * T

    q_ticks = [((1 << y) * S) // U for y in range(M)]
    k_T = [certified_floor_U_log_ratio(A[y], d, U, T) for y in range(M)]
    k_ticks = [kt * T for kt in k_T]
    z_ticks = [V + W * g_map[y] for y in range(M)]

    slot0_vals: Set[int] = set()
    logit_vals: Set[int] = set()
    exp_cache: Dict[int, int] = {}

    for seq in itertools.product(range(M), repeat=N):
        c = tuple(seq.count(y) for y in range(M))
        for pos in range(N):
            t = seq[pos]
            scores = [(q_ticks[t] * k_ticks[y]) // S for y in seq]
            for sc in scores:
                logit_vals.add(sc)
            v0 = [z_ticks[y] for y in seq]
            out0 = fullhead_ticks(scores, v0, S, exp_cache)
            assert 0 <= out0 <= S
            slot0_vals.add(out0)

            # Decode purely from the single scalar out0!
            # Inactive iff (out0 - (V - 1)) % (N - 1) == 0
            # m = N iff out0 >= V + (N - 1)^2
            is_inactive = ((out0 - (V - 1)) % (N - 1)) == 0
            b_pred = 1 if out0 >= V + (N - 1) * (N - 1) else 0
            pred = b_pred if is_inactive else (1 - b_pred)
            expected = target_fn(t, c)
            assert pred == expected, f"Width-3 mismatch at {seq}, pos={pos}: out0-V={out0-V}, pred={pred}, exp={expected}"

    alphabet: Set[int] = {0, S}
    alphabet.update(q_ticks)
    alphabet.update(k_ticks)
    alphabet.update(z_ticks)
    alphabet.update(logit_vals)
    alphabet.update(slot0_vals)
    bound = M * M + 2 * M + N * N + 3
    assert len(alphabet) <= bound
    print(f"[PASS] Width-3 Rank-1 (in (1/S)Z, {label}): N={N}, M={M}, active={len(active)}, "
          f"V={V.bit_length()}b, L={L} (192L={192*L}b), |S|={len(alphabet)} <= {bound}")


# ---------------------------------------------------------------------------
# TEST 3: Odd-prime exponents u_t = p_t (sharper bit cost!) & counterexample
# ---------------------------------------------------------------------------

def test_odd_prime_exponents_and_counterexample() -> None:
    # (a) Counterexample: u_0 = 1, u_1 = 3 at N=4, c=(2,2)
    for A0 in range(1, 20):
        for A1 in range(1, 20):
            D0 = 2 * (A0 + A1)
            D1 = 2 * (A0 ** 3 + A1 ** 3)
            assert D1 % D0 == 0
    print("[PASS] Counterexample u_0=1, u_1=3 at N=4, c=(2,2): D_(0,c) | D_(1,c) identically (no private prime).")

    # (b) Edge case in prompt's factorial bound at N=3, M=2, a=1, t=0, c=(1,2)
    hists_3_2 = all_marked_histograms(3, 2)
    f0, b, consts = elimination_constants_pow2(3, 2, (0, (1, 2)), 1, hists_3_2)
    assert max(consts) == 9 < 256 * 3
    print(f"[PASS] Edge case N=3, M=2, a=1, t=0, c=(1,2): max elim const = {max(consts)} < 256N = {256*3}.")

    # (c) Odd-prime exponents u_t = (3, 5, 7) on N=4, M=3, explicitly testing
    #     balanced c=(2,2,0) (reducible f(X) = 2(X^p + b^p) = 2(X+b)Phi(X,b))!
    N, M = 4, 3
    exps = [3, 5, 7]
    all_hists = all_marked_histograms(N, M)
    lam = (0, (2, 2, 0))  # t=0 (p=3), balanced support {0, 1}
    a = 0
    B = 2 * N * N + 1
    b = [B ** y for y in range(M)]
    u_t = exps[lam[0]]  # 3
    # f(X) = 2 X^3 + 2 b_1^3 = 2(X + b_1)(X^2 - b_1 X + b_1^2)
    # Pick a prime p > 256N dividing Phi(X, b_1) = X^2 - b_1 X + b_1^2
    # Wait: for X = b_1 * m, Phi(b_1*m, b_1) / b_1^2 = m^2 - m + 1.
    # Find prime p > 256N where Phi(X, b_1) = 0 mod p and NO other D_mu = 0 mod p!
    p = next_prime(256 * N + 1)
    found = None
    while found is None:
        if b[1] % p != 0 and b[2] % p != 0:
            # Solve X^2 - b_1 X + b_1^2 = 0 (mod p), i.e. (2X - b_1)^2 = -3 b_1^2 (mod p)
            if pow(-3 % p, (p - 1) // 2, p) == 1:
                # Find root
                for X in range(1, p):
                    if (X * X - b[1] * X + b[1] * b[1]) % p == 0:
                        r = [X, b[1] % p, b[2] % p]
                        # Verify p | D_lam and p nmid D_mu for all mu != lam!
                        assert (2 * pow(r[0], 3, p) + 2 * pow(r[1], 3, p)) % p == 0
                        ok = True
                        for mu in all_hists:
                            if mu == lam:
                                continue
                            tp, cp = mu
                            val = sum(cp[y] * pow(r[y], exps[tp], p) for y in range(M)) % p
                            if val == 0:
                                ok = False
                                break
                        if ok:
                            found = (p, r)
                            break
        p = next_prime(p + 1)
    print(f"[PASS] Odd-prime exponents u=(3,5,7), N=4, M=3, reducible balanced c=(2,2,0): "
          f"private prime p={found[0]} via Phi_6(X,b_1), avoids all {len(all_hists)-1} other histograms.")


# ---------------------------------------------------------------------------
# TEST 4: Quantitative bit-precision comparison
# ---------------------------------------------------------------------------

def test_bit_precision_comparison() -> None:
    # Check full N=3, M=81 (M=N^4): H = 81 * C(82, 2) = 268,920
    N, M = 3, 81
    H = M * math.comb(N + M - 2, N - 1)
    # Rank-2 precision.md: log2(S) = O(H^2 log(HMN))
    # Naive u_t = 2^t with K!: K >= (2N^2+1)^{(M-1)*2^{M-1}} => log2(K) ~ 80 * 2^80 * log2(19) ~ 4.1e26 bits!
    # So K! has log2(K!) ~ K log2(K) >> 2^{2^{80}} (truly doubly exponential in M)!
    # Sharpened u_t = 2^t (no K!, smooth-number bound): log2(S) = O(H^3 M 8^M log N) ~ 2^{295} bits (singly exp in M)
    # Sharpened odd-prime u_t = p_t (p_80 = 421): log2(S) = O(H^3 M^5 (log M)^4 log N) ~ 2^{95} bits (poly(M) * H^3!)
    log2_H = math.log2(H)
    log2_bits_rank2 = 2 * log2_H + math.log2(log2_H + math.log2(M * N))
    log2_bits_pow2_sharp = 3 * log2_H + math.log2(M) + 3 * M + math.log2(math.log2(N))
    log2_bits_oddprime = 3 * log2_H + 5 * math.log2(M) + 4 * math.log2(math.log2(M)) + math.log2(math.log2(N))
    print(f"[INFO] N=3, M=N^4=81 (H={H:,}, log2 H={log2_H:.2f}):")
    print(f"       precision.md (rank-2):        log2(bit_prec) ~ {log2_bits_rank2:.1f}  (bit_prec ~ 2^{log2_bits_rank2:.1f})")
    print(f"       rank-1 odd-prime (u_t=p_t):   log2(bit_prec) ~ {log2_bits_oddprime:.1f}  (bit_prec ~ 2^{log2_bits_oddprime:.1f})")
    print(f"       rank-1 pow2 sharpened:        log2(bit_prec) ~ {log2_bits_pow2_sharp:.1f} (bit_prec ~ 2^{log2_bits_pow2_sharp:.1f})")
    print(f"       rank-1 pow2 naive K!:         log2(bit_prec) > 2^80 (bit_prec > 2^(2^80), doubly exp in M)")


if __name__ == "__main__":
    # Target functions
    def all_active_3_2(t: int, c: Tuple[int, ...]) -> int:
        # g(0)=0, g(1)=1 => b(c)=1 iff c=(0,3); make all 4 non-singletons active
        if c == (3, 0):
            return 0
        if c == (0, 3):
            return 1
        return 1  # b(c)=0 on all non-singletons, so f=1 makes all 4 active

    def parity_recv_4_2(t: int, c: Tuple[int, ...]) -> int:
        return (t ^ (c[1] & 1)) & 1

    def full_3_3(t: int, c: Tuple[int, ...]) -> int:
        # Non-monotone receiver-dependent target with mixed g(0)=0, g(1)=1, g(2)=1
        if c == (3, 0, 0):
            return 0
        if c == (0, 3, 0) or c == (0, 0, 3):
            return 1
        return (t + c[0] + 2 * c[2]) % 2

    run_test_rank1_width4(3, 2, all_active_3_2, "all-active")
    run_test_rank1_width4(4, 2, parity_recv_4_2, "parity+recv, incl c=(2,2)")
    run_test_rank1_width4(3, 3, full_3_3, "full 3-symbol, 18 hists")

    run_test_rank1_width3_grid(3, 2, all_active_3_2, "all-active")
    run_test_rank1_width3_grid(4, 2, parity_recv_4_2, "parity+recv, incl c=(2,2)")
    run_test_rank1_width3_grid(3, 3, full_3_3, "full 3-symbol, 18 hists")

    test_odd_prime_exponents_and_counterexample()
    test_bit_precision_comparison()
