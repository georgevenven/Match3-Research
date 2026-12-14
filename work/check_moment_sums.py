#!/usr/bin/env python3
"""Independent stdlib verification of the exact finite-field moment algorithm
for 3SUM modulo M (with N | M, especially M = N^3 and M = N^4).

Stage checked:
  EXACT ALGEBRAIC / FINITE-FIELD MOMENT STAGE ONLY
  (BinomialLift + low-address-weighted cyclic convolution mod p + single
  histograms mod p + finite-field linear-recurrence / rational-interpolation
  and Hankel / Cantor-Zassenhaus / Vandermonde sparse moment recovery +
  diagonal inclusion-exclusion correction, plus the BentExample quadratic
  sparsity lower bound).

Stage NOT checked here:
  Finite-grid fixed-point attention / transformer realization
  (WeightedMargins, WeightedEngine, MomentNetwork, certified exponentials
  and floor quantization).

Standard library only (no NumPy). Deterministic. Writes a concise report to
work/moment_sums_results.txt and prints it to stdout.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
import itertools
import math
from pathlib import Path
import random
import time


SEED = 20261213
WORK_DIR = Path(__file__).resolve().parent
RESULTS_PATH = WORK_DIR / "moment_sums_results.txt"


# ---------------------------------------------------------------------------
# Number theory utilities (deterministic Miller-Rabin for 64-bit integers)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    # Deterministic Miller-Rabin for all n < 3.317e24 using the first 12 primes
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small_primes:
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


def next_prime_gt(bound: int) -> int:
    cand = max(2, bound + 1)
    if cand > 2 and (cand & 1) == 0:
        cand += 1
    while not is_prime(cand):
        cand += 2 if cand > 2 else 1
    return cand


def choose_prime(n: int, m: int) -> int:
    """Choose prime p > max(N^2, 3M)."""
    return next_prime_gt(max(n * n, 3 * m))


def ceil_cuberoot(n: int) -> int:
    """Exact integer ceil(n^(1/3)) for n >= 1."""
    assert n >= 1
    r = int(round(n ** (1.0 / 3.0)))
    while r * r * r < n:
        r += 1
    while (r - 1) >= 0 and (r - 1) ** 3 >= n:
        r -= 1
    return r


# ---------------------------------------------------------------------------
# Independent brute-force oracles & sparsity measurement (no GF(p) / conv)
# ---------------------------------------------------------------------------

def oracle_bruteforce_n3(xs: list[int], modulus: int) -> tuple[list[int], list[int]]:
    """Literal O(N^3) triple-enumeration oracle for ordered/reuse and strict."""
    n = len(xs)
    ordered = [0] * n
    strict = [0] * n
    for i in range(n):
        xi = xs[i]
        co = 0
        cs = 0
        for j in range(n):
            xij = xi + xs[j]
            for k in range(n):
                if (xij + xs[k]) % modulus == 0:
                    co += 1
                    if i != j and i != k and j != k:
                        cs += 1
        ordered[i] = co
        strict[i] = cs
    return ordered, strict


def oracle_bruteforce_n2(xs: list[int], modulus: int) -> tuple[list[int], list[int]]:
    """Independent O(N^2) oracle for ordered/reuse and strict without using
    the inclusion-exclusion formula."""
    n = len(xs)
    freq = Counter(xs)
    pair_mod_freq: Counter[int] = Counter()
    for j in range(n):
        xj = xs[j]
        for k in range(n):
            pair_mod_freq[(xj + xs[k]) % modulus] += 1

    ordered = [pair_mod_freq[(-xi) % modulus] for xi in xs]
    strict = [0] * n
    for i in range(n):
        xi = xs[i]
        total = 0
        for j in range(n):
            if j == i:
                continue
            xj = xs[j]
            need = (-xi - xj) % modulus
            c = freq.get(need, 0)
            if c:
                if xi == need:
                    c -= 1
                if xj == need:
                    c -= 1
                total += c
        strict[i] = total
    return ordered, strict


def compute_sparsity_S(xs: list[int], n: int) -> tuple[int, list[int]]:
    """Exact S = max_i |{x_j + x_k : (x_i + x_j + x_k) % N == 0}| and per-row counts.

    Used ONLY to determine the sparsity parameter S and for test-side audits;
    never passed into either finite-field decoder.
    """
    fiber_sums: list[set[int]] = [set() for _ in range(n)]
    for j in range(n):
        xj = xs[j]
        for k in range(n):
            s = xj + xs[k]
            fiber_sums[s % n].add(s)
    per_row = [len(fiber_sums[(-xi) % n]) for xi in xs]
    return (max(per_row) if per_row else 0), per_row


def distinct_high_digits(xs: list[int], n: int) -> int:
    return len({x // n for x in xs})


# ---------------------------------------------------------------------------
# Exact finite-field moment computation (low-address cyclic convolution)
# ---------------------------------------------------------------------------

def binomial_table_mod(size: int, p: int) -> list[list[int]]:
    """Pascal triangle C(t, a) mod p for 0 <= a <= t < size."""
    binom = [[0] * (t + 1) for t in range(size)]
    for t in range(size):
        binom[t][0] = 1 % p
        binom[t][t] = 1 % p
        for a in range(1, t):
            binom[t][a] = (binom[t - 1][a - 1] + binom[t - 1][a]) % p
    return binom


def cyclic_conv_mod(vec_a: list[int], vec_b: list[int], p: int) -> list[int]:
    """Exact cyclic convolution of length N modulo p."""
    n = len(vec_a)
    out = [0] * n
    # Skip zero entries in vec_a (exact algebra, speeds up sparse low-digit arrays)
    nz_b = [(s, vb) for s, vb in enumerate(vec_b) if vb]
    if not nz_b:
        return out
    for r, va in enumerate(vec_a):
        if not va:
            continue
        for s, vb in nz_b:
            u = r + s
            if u >= n:
                u -= n
            out[u] = (out[u] + va * vb) % p
    return out


def compute_moment_tables(
    xs: list[int],
    n: int,
    s_param: int,
    p: int,
) -> tuple[list[list[int]], list[list[int]], list[list[int]]]:
    """Compute exact GF(p) moment tables for t = 0 .. 2*s_param - 1.

    Returns (P, F, G) where each table has shape [2*s_param][N]:
      - F[b][r] = sum_{j: x_j % N == r} x_j^b mod p
      - P[t][u] = sum_{a=0}^t C(t, a) * conv(F[a], F[t-a])[u] mod p
      - G[t][r] = sum_{j: (2*x_j) % N == r} (2*x_j)^t mod p

    Row-i moment vectors are then:
      - pair pairs (x_i + x_j + x_k == 0 mod N): P[t][(-x_i) % N]
      - single-1   (2*x_i + x_j == 0 mod N):     F[t][(-2*x_i) % N]
      - single-2   (x_i + 2*x_j == 0 mod N):     G[t][(-x_i) % N]
    """
    num_moments = 2 * s_param
    if num_moments == 0:
        return [], [], []

    # 1. Build F[b][r] and G[t][r] using exact modular powers (0^0 = 1 mod p)
    F = [[0] * n for _ in range(num_moments)]
    G = [[0] * n for _ in range(num_moments)]
    low_x = [x % n for x in xs]
    low_2x = [(2 * x) % n for x in xs]
    x_mod_p = [x % p for x in xs]
    two_x_mod_p = [(2 * x) % p for x in xs]

    pw_x = [1 % p] * n
    pw_2x = [1 % p] * n
    for t in range(num_moments):
        ft = F[t]
        gt = G[t]
        for j in range(n):
            r1 = low_x[j]
            ft[r1] = (ft[r1] + pw_x[j]) % p
            r2 = low_2x[j]
            gt[r2] = (gt[r2] + pw_2x[j]) % p
            pw_x[j] = (pw_x[j] * x_mod_p[j]) % p
            pw_2x[j] = (pw_2x[j] * two_x_mod_p[j]) % p

    # 2. Precompute unique unordered convolutions conv(F[a], F[b]) for a <= b, a + b < 2S
    conv_cache: dict[tuple[int, int], list[int]] = {}
    for a in range(num_moments):
        for b in range(a, num_moments - a):
            conv_cache[(a, b)] = cyclic_conv_mod(F[a], F[b], p)

    # 3. Combine via binomial lift: P[t][u] = sum_{a=0}^t C(t, a) conv(F[a], F[t-a])[u] mod p
    binom = binomial_table_mod(num_moments, p)
    P = [[0] * n for _ in range(num_moments)]
    for t in range(num_moments):
        pt = P[t]
        bt = binom[t]
        for a in range(t + 1):
            b = t - a
            ca = bt[a]
            if not ca:
                continue
            conv_ab = conv_cache[(a, b) if a <= b else (b, a)]
            for u in range(n):
                if conv_ab[u]:
                    pt[u] = (pt[u] + ca * conv_ab[u]) % p

    return P, F, G


# ---------------------------------------------------------------------------
# Decoder 1: Berlekamp-Massey + Recurrence Rational Interpolation (O(S^2))
# Zero access to xs, N, M, or true pairs.
# ---------------------------------------------------------------------------

def poly_eval_mod(coeffs: list[int], z: int, p: int) -> int:
    """Evaluate sum_j coeffs[j] * z^j mod p via Horner's rule."""
    acc = 0
    z %= p
    for c in reversed(coeffs):
        acc = (acc * z + c) % p
    return acc


def berlekamp_massey_mod(seq: list[int], p: int) -> tuple[int, list[int]]:
    """Minimal LFSR (L, C) over GF(p) for seq[0..2S-1].

    C = [1, c_1, ..., c_L] satisfies sum_{j=0}^L C[j] * seq[n - j] == 0 (mod p)
    for all L <= n < len(seq). Handles zero support points (a_r = 0) cleanly.
    """
    C = [1]
    B = [1]
    L = 0
    m_shift = 1
    b = 1
    for n, sn in enumerate(seq):
        d = sn % p
        limit = min(L, len(C) - 1)
        for j in range(1, limit + 1):
            d = (d + C[j] * seq[n - j]) % p
        if d == 0:
            m_shift += 1
        else:
            T = C[:]
            coef = (d * pow(b, p - 2, p)) % p
            needed = len(B) + m_shift
            if len(C) < needed:
                C.extend([0] * (needed - len(C)))
            for j, bj in enumerate(B):
                C[j + m_shift] = (C[j + m_shift] - coef * bj) % p
            if 2 * L <= n:
                L = n + 1 - L
                B = T
                b = d
                m_shift = 1
            else:
                m_shift += 1
    if len(C) < L + 1:
        C.extend([0] * (L + 1 - len(C)))
    else:
        assert all(v == 0 for v in C[L + 1 :])
        C = C[: L + 1]
    return L, C


@dataclass
class RationalDecodeResult:
    counts: dict[int, int]
    degree: int
    recurrence_ok: bool
    repeated_root: bool


def decode_candidates_bm_rational(
    moments: list[int],
    p: int,
    candidates: list[int],
) -> RationalDecodeResult:
    """Evaluate sparse histogram multiplicities ONLY at candidate points using
    Berlekamp-Massey linear recurrence and rational-function residue formula:

        sum_{t>=0} m_t / z^{t+1} = Q(z) / P(z) = sum_r w_r / (z - a_r)
        P(z) = z^L * C(1/z),  q_d = sum_{j=d+1}^L p_j * m_{j - d - 1} mod p,
        w(z_0) = 0 if P(z_0) != 0 else Q(z_0) / P'(z_0) mod p.
    """
    if not moments:
        return RationalDecodeResult(
            counts={z: 0 for z in candidates},
            degree=0,
            recurrence_ok=True,
            repeated_root=False,
        )

    L, C = berlekamp_massey_mod(moments, p)
    s_param = len(moments) // 2

    if L == 0:
        rec_ok = all((m % p) == 0 for m in moments)
        return RationalDecodeResult(
            counts={z: 0 for z in candidates},
            degree=0,
            recurrence_ok=rec_ok,
            repeated_root=False,
        )

    # Characteristic polynomial P(z) = sum_{j=0}^L P_coeffs[j] z^j, monic (P_coeffs[L] = 1)
    P_coeffs = [C[L - j] % p for j in range(L + 1)]
    # Verify recurrence on all available moments and degree bound L <= s_param
    rec_ok = L <= s_param
    if rec_ok:
        for n in range(L, len(moments)):
            acc = 0
            for j in range(L + 1):
                acc = (acc + P_coeffs[j] * moments[n - L + j]) % p
            if acc != 0:
                rec_ok = False
                break

    # Numerator Q(z) of degree <= L - 1
    Q_coeffs = [0] * L
    for d in range(L):
        acc = 0
        for j in range(d + 1, L + 1):
            acc = (acc + P_coeffs[j] * moments[j - d - 1]) % p
        Q_coeffs[d] = acc

    # Formal derivative P'(z)
    dP_coeffs = [(j * P_coeffs[j]) % p for j in range(1, L + 1)]

    counts: dict[int, int] = {}
    repeated_root = False
    for z0 in candidates:
        z = z0 % p
        if poly_eval_mod(P_coeffs, z, p) != 0:
            counts[z0] = 0
        else:
            dp_val = poly_eval_mod(dP_coeffs, z, p)
            if dp_val == 0:
                repeated_root = True
                counts[z0] = -1
            else:
                q_val = poly_eval_mod(Q_coeffs, z, p)
                counts[z0] = (q_val * pow(dp_val, p - 2, p)) % p

    return RationalDecodeResult(
        counts=counts,
        degree=L,
        recurrence_ok=rec_ok,
        repeated_root=repeated_root,
    )


# ---------------------------------------------------------------------------
# Decoder 2: Hankel + Cantor-Zassenhaus + Vandermonde (Full Support & Counts)
# Zero access to xs, N, M, candidates, or true pairs.
# ---------------------------------------------------------------------------

def gf_rank(mat: list[list[int]], p: int) -> int:
    """Exact matrix rank over GF(p)."""
    rows = [row[:] for row in mat]
    nrows = len(rows)
    if nrows == 0:
        return 0
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if rows[i][c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c] % p, p - 2, p)
        row_r = rows[r]
        for j in range(c, ncols):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(r + 1, nrows):
            factor = rows[i][c] % p
            if factor:
                row_i = rows[i]
                for j in range(c, ncols):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % p
        r += 1
        if r == nrows:
            break
    return r


def gf_solve(mat: list[list[int]], rhs: list[int], p: int) -> list[int] | None:
    """Solve square linear system mat * x = rhs over GF(p). Returns None if singular."""
    k = len(mat)
    if k == 0:
        return []
    aug = [mat[i][:] + [rhs[i] % p] for i in range(k)]
    for col in range(k):
        piv = -1
        for i in range(col, k):
            if aug[i][col] % p != 0:
                piv = i
                break
        if piv == -1:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col] % p, p - 2, p)
        row_c = aug[col]
        for j in range(col, k + 1):
            row_c[j] = (row_c[j] * inv) % p
        for i in range(k):
            if i == col:
                continue
            factor = aug[i][col] % p
            if factor:
                row_i = aug[i]
                for j in range(col, k + 1):
                    row_i[j] = (row_i[j] - factor * row_c[j]) % p
    return [aug[i][k] % p for i in range(k)]


def poly_trim(a: list[int], p: int) -> list[int]:
    out = [x % p for x in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_monic(a: list[int], p: int) -> list[int]:
    a = poly_trim(a, p)
    if not a:
        return []
    inv = pow(a[-1], p - 2, p)
    return [(x * inv) % p for x in a]


def poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if not ai:
            continue
        for j, bj in enumerate(b):
            if bj:
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_divmod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    assert b, "Polynomial division by zero"
    db = len(b) - 1
    if len(a) - 1 < db:
        return [], a
    rem = a[:]
    inv_lb = pow(b[-1], p - 2, p)
    q = [0] * (len(a) - db)
    for shift in range(len(a) - 1 - db, -1, -1):
        coef = (rem[shift + db] * inv_lb) % p
        q[shift] = coef
        if coef:
            for j in range(db + 1):
                rem[shift + j] = (rem[shift + j] - coef * b[j]) % p
    return poly_trim(q, p), poly_trim(rem, p)


def poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    return poly_monic(a, p)


def poly_pow_mod(base: list[int], exp: int, mod_poly: list[int], p: int) -> list[int]:
    res = [1]
    cur = poly_divmod(base, mod_poly, p)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_divmod(poly_mul(res, cur, p), mod_poly, p)[1]
        cur = poly_divmod(poly_mul(cur, cur, p), mod_poly, p)[1]
        e >>= 1
    return res


def factor_distinct_linear_roots(
    poly: list[int],
    p: int,
    rng: random.Random,
) -> tuple[bool, list[int]]:
    """Return (splits_into_distinct_GFp_roots, sorted_roots) via Cantor-Zassenhaus."""
    f = poly_monic(poly, p)
    deg = len(f) - 1
    if deg <= 0:
        return True, []
    if p == 2:
        roots = [r for r in (0, 1) if poly_eval_mod(f, r, 2) == 0]
        return (len(roots) == deg), roots

    # z^p - z mod f has every element of GF(p) as a simple root
    zp = poly_pow_mod([0, 1], p, f, p)
    zp_minus_z = poly_sub(zp, [0, 1], p)
    g = poly_gcd(f, zp_minus_z, p)
    if len(g) - 1 != deg:
        return False, []

    roots: list[int] = []
    stack = [g]
    half = (p - 1) // 2
    while stack:
        cur = poly_monic(stack.pop(), p)
        d = len(cur) - 1
        if d == 0:
            continue
        if d == 1:
            roots.append((-cur[0]) % p)
            continue
        if cur[0] == 0:
            roots.append(0)
            stack.append(cur[1:])
            continue
        # Equal-degree splitting
        for _ in range(64):
            a = rng.randrange(p)
            h = poly_sub(poly_pow_mod([a, 1], half, cur, p), [1], p)
            fac = poly_gcd(cur, h, p)
            df = len(fac) - 1
            if 0 < df < d:
                q, _ = poly_divmod(cur, fac, p)
                stack.append(fac)
                stack.append(q)
                break
        else:
            return False, []

    roots.sort()
    return (len(roots) == deg and len(set(roots)) == deg), roots


@dataclass
class FullDecodeResult:
    ok: bool
    support: dict[int, int]
    rank: int
    reason: str = ""


def decode_full_hankel_vandermonde(
    moments: list[int],
    p: int,
    rng: random.Random,
) -> FullDecodeResult:
    """Reconstruct complete sparse support and multiplicities over GF(p) from
    moments[0..2S-1] alone using Hankel rank + linear recurrence +
    Cantor-Zassenhaus root-finding + Vandermonde linear solve."""
    s_param = len(moments) // 2
    if s_param == 0:
        return FullDecodeResult(ok=True, support={}, rank=0)

    hankel = [
        [moments[u + v] % p for v in range(s_param)]
        for u in range(s_param)
    ]
    k = gf_rank(hankel, p)
    if k == 0:
        if all((m % p) == 0 for m in moments):
            return FullDecodeResult(ok=True, support={}, rank=0)
        return FullDecodeResult(ok=False, support={}, rank=0, reason="rank0_nonzero_moment")

    hk = [[moments[u + v] % p for v in range(k)] for u in range(k)]
    rhs = [(-moments[k + u]) % p for u in range(k)]
    coeffs = gf_solve(hk, rhs, p)
    if coeffs is None:
        return FullDecodeResult(ok=False, support={}, rank=k, reason="singular_Hk")

    P_coeffs = coeffs + [1]
    splits, roots = factor_distinct_linear_roots(P_coeffs, p, rng)
    if not splits:
        return FullDecodeResult(ok=False, support={}, rank=k, reason="not_split_distinct")

    # Solve k x k Vandermonde system sum_r w_r * a_r^t = m_t (mod p)
    vand = [[pow(a, t, p) for a in roots] for t in range(k)]
    weights = gf_solve(vand, moments[:k], p)
    if weights is None:
        return FullDecodeResult(ok=False, support={}, rank=k, reason="singular_vandermonde")

    # Verify ALL 2*s_param moments are reproduced
    for t, mt in enumerate(moments):
        acc = 0
        for a, w in zip(roots, weights):
            acc = (acc + w * pow(a, t, p)) % p
        if acc != mt % p:
            return FullDecodeResult(ok=False, support={}, rank=k, reason="moment_mismatch")

    support = {a: w for a, w in zip(roots, weights) if w != 0}
    return FullDecodeResult(ok=True, support=support, rank=k)


# ---------------------------------------------------------------------------
# End-to-end exact finite-field moment 3SUM algorithm (per-row decode + diag)
# ---------------------------------------------------------------------------

@dataclass
class RunOutput:
    ordered: list[int]
    strict: list[int]
    diag_ji: list[int]
    diag_jk: list[int]
    diag_self: list[int]
    p: int
    s_param: int
    bm_ok: bool
    bm_repeated_root: bool
    full_checked: bool
    full_ok: bool
    full_disagreements: int
    full_support_mismatches: int


def run_moment_3sum(
    xs: list[int],
    m: int,
    s_param: int,
    p: int,
    *,
    cross_check_full: bool = False,
    verify_full_support_against_fibers: bool = False,
    rng: random.Random | None = None,
    skip_diag: str | None = None,
) -> RunOutput:
    """Run the exact finite-field moment algorithm for 3SUM mod M.

    At each row i, decodes candidate target multiplicities from the three moment
    vectors (pairs, single-1, single-2) using the BM + rational-interpolation
    decoder (and optionally cross-checks against the full Hankel + CZ +
    Vandermonde decoder), then applies diagonal inclusion-exclusion correction.
    """
    n = len(xs)
    assert m % n == 0, f"M={m} must be divisible by N={n}"
    P, F, G = compute_moment_tables(xs, n, s_param, p)
    num_moments = 2 * s_param

    ordered = [0] * n
    strict = [0] * n
    diag_ji = [0] * n
    diag_jk = [0] * n
    diag_self = [0] * n
    bm_ok = True
    bm_repeated_root = False
    full_ok = True
    full_disagreements = 0
    full_support_mismatches = 0

    # External audit-only fiber histograms (NEVER passed into any decoder)
    true_pair_fibers: list[Counter[int]] | None = None
    true_s1_fibers: list[Counter[int]] | None = None
    true_s2_fibers: list[Counter[int]] | None = None
    if verify_full_support_against_fibers:
        true_pair_fibers = [Counter() for _ in range(n)]
        true_s1_fibers = [Counter() for _ in range(n)]
        true_s2_fibers = [Counter() for _ in range(n)]
        for j in range(n):
            xj = xs[j]
            true_s1_fibers[xj % n][xj] += 1
            true_s2_fibers[(2 * xj) % n][2 * xj] += 1
            for k in range(n):
                s = xj + xs[k]
                true_pair_fibers[s % n][s] += 1

    if rng is None:
        rng = random.Random(SEED)

    for i in range(n):
        xi = xs[i]
        u_pair = (-xi) % n
        u_s1 = (-2 * xi) % n
        u_s2 = (-xi) % n

        m_pair = [P[t][u_pair] for t in range(num_moments)]
        m_s1 = [F[t][u_s1] for t in range(num_moments)]
        m_s2 = [G[t][u_s2] for t in range(num_moments)]

        # Target candidate sets (depend ONLY on x_i and M)
        pair_targets = [0, m] if xi == 0 else [m - xi, 2 * m - xi]
        s1_targets = [(-2 * xi) % m]
        s2_targets = [0, m] if xi == 0 else [m - xi, 2 * m - xi]

        # Decode each of the 3 histograms at row i (zero access to true pairs)
        res_pair = decode_candidates_bm_rational(m_pair, p, pair_targets)
        res_s1 = decode_candidates_bm_rational(m_s1, p, s1_targets)
        res_s2 = decode_candidates_bm_rational(m_s2, p, s2_targets)

        if not (res_pair.recurrence_ok and res_s1.recurrence_ok and res_s2.recurrence_ok):
            bm_ok = False
        if res_pair.repeated_root or res_s1.repeated_root or res_s2.repeated_root:
            bm_repeated_root = True

        c_ord = sum(res_pair.counts[z] for z in pair_targets)
        c_ji = sum(res_s1.counts[z] for z in s1_targets)
        c_jk = sum(res_s2.counts[z] for z in s2_targets)
        c_self = 1 if (3 * xi) % m == 0 else 0

        if cross_check_full:
            f_pair = decode_full_hankel_vandermonde(m_pair, p, rng)
            f_s1 = decode_full_hankel_vandermonde(m_s1, p, rng)
            f_s2 = decode_full_hankel_vandermonde(m_s2, p, rng)
            if not (f_pair.ok and f_s1.ok and f_s2.ok):
                full_ok = False
            else:
                for z in pair_targets:
                    if f_pair.support.get(z % p, 0) != res_pair.counts[z]:
                        full_disagreements += 1
                for z in s1_targets:
                    if f_s1.support.get(z % p, 0) != res_s1.counts[z]:
                        full_disagreements += 1
                for z in s2_targets:
                    if f_s2.support.get(z % p, 0) != res_s2.counts[z]:
                        full_disagreements += 1
                if verify_full_support_against_fibers:
                    assert true_pair_fibers is not None
                    assert true_s1_fibers is not None
                    assert true_s2_fibers is not None
                    if f_pair.support != dict(true_pair_fibers[u_pair]):
                        full_support_mismatches += 1
                    if f_s1.support != dict(true_s1_fibers[u_s1]):
                        full_support_mismatches += 1
                    if f_s2.support != dict(true_s2_fibers[u_s2]):
                        full_support_mismatches += 1

        if skip_diag is None:
            c_str = c_ord - 2 * c_ji - c_jk + 2 * c_self
        elif skip_diag == "all":
            c_str = c_ord
        elif skip_diag == "diag_ji":
            c_str = c_ord - c_jk + 2 * c_self
        elif skip_diag == "diag_jk":
            c_str = c_ord - 2 * c_ji + 2 * c_self
        elif skip_diag == "diag_self":
            c_str = c_ord - 2 * c_ji - c_jk
        else:
            raise ValueError(f"Unknown skip_diag={skip_diag}")

        ordered[i] = c_ord
        strict[i] = c_str
        diag_ji[i] = c_ji
        diag_jk[i] = c_jk
        diag_self[i] = c_self

    return RunOutput(
        ordered=ordered,
        strict=strict,
        diag_ji=diag_ji,
        diag_jk=diag_jk,
        diag_self=diag_self,
        p=p,
        s_param=s_param,
        bm_ok=bm_ok,
        bm_repeated_root=bm_repeated_root,
        full_checked=cross_check_full,
        full_ok=full_ok,
        full_disagreements=full_disagreements,
        full_support_mismatches=full_support_mismatches,
    )


# ---------------------------------------------------------------------------
# Tracking & verification harness
# ---------------------------------------------------------------------------

@dataclass
class GlobalStats:
    instances: int = 0
    rows: int = 0
    positive_ordered_rows: int = 0
    positive_strict_rows: int = 0
    zero_strict_rows: int = 0
    ordered_mismatches: int = 0
    strict_mismatches: int = 0
    bool_fp: int = 0
    bool_fn: int = 0
    full_decoded_instances: int = 0
    full_decoded_rows: int = 0
    full_disagreements: int = 0
    full_support_mismatches: int = 0
    n3_oracle_cross_checks: int = 0
    max_M: int = 0
    max_p: int = 0
    max_S: int = 0
    wrap_sectors_hit: Counter[int] = field(default_factory=Counter)


def verify_valid_instance(
    name: str,
    xs: list[int],
    m: int,
    stats: GlobalStats,
    rng: random.Random,
    *,
    cross_check_full: bool = True,
    verify_full_support: bool = True,
    verify_binomial_identity: bool = False,
) -> tuple[int, RunOutput]:
    """Run exact finite-field moment algorithm on a valid instance and assert
    exact agreement with independent brute-force oracles."""
    n = len(xs)
    assert m % n == 0, f"{name}: M={m} not divisible by N={n}"
    assert all(0 <= x < m for x in xs), f"{name}: entry out of [0, {m})"

    s_val, _ = compute_sparsity_S(xs, n)
    p = choose_prime(n, m)
    assert p > max(n * n, 3 * m) and is_prime(p)

    # Optional direct check of the BinomialLift + cyclic convolution identity
    if verify_binomial_identity and s_val > 0:
        P, F, G = compute_moment_tables(xs, n, s_val, p)
        for u in range(n):
            for t in range(2 * s_val):
                direct_p = 0
                for j in range(n):
                    for k in range(n):
                        if (xs[j] + xs[k]) % n == u:
                            direct_p = (direct_p + pow(xs[j] + xs[k], t, p)) % p
                assert P[t][u] == direct_p, f"{name}: P[{t}][{u}] mismatch"
                direct_f = sum(pow(x, t, p) for x in xs if x % n == u) % p
                assert F[t][u] == direct_f, f"{name}: F[{t}][{u}] mismatch"
                direct_g = sum(pow(2 * x, t, p) for x in xs if (2 * x) % n == u) % p
                assert G[t][u] == direct_g, f"{name}: G[{t}][{u}] mismatch"

    out = run_moment_3sum(
        xs,
        m,
        s_val,
        p,
        cross_check_full=cross_check_full,
        verify_full_support_against_fibers=verify_full_support,
        rng=rng,
    )

    if n <= 32:
        ord_n3, str_n3 = oracle_bruteforce_n3(xs, m)
        ord_n2, str_n2 = oracle_bruteforce_n2(xs, m)
        assert ord_n3 == ord_n2 and str_n3 == str_n2, f"{name}: oracle mismatch"
        exp_ord, exp_str = ord_n3, str_n3
        stats.n3_oracle_cross_checks += 1
    else:
        exp_ord, exp_str = oracle_bruteforce_n2(xs, m)

    assert out.bm_ok and not out.bm_repeated_root, (
        f"{name}: BM decoder flagged error (bm_ok={out.bm_ok}, rep={out.bm_repeated_root})"
    )
    if cross_check_full:
        assert out.full_ok, f"{name}: Hankel/CZ/Vandermonde decoder failed"
        assert out.full_disagreements == 0, (
            f"{name}: {out.full_disagreements} disagreements between BM-rational and Hankel-Vandermonde"
        )
        assert out.full_support_mismatches == 0, (
            f"{name}: {out.full_support_mismatches} full support mismatches"
        )
        stats.full_decoded_instances += 1
        stats.full_decoded_rows += n
        stats.full_disagreements += out.full_disagreements
        stats.full_support_mismatches += out.full_support_mismatches

    for i in range(n):
        if out.ordered[i] != exp_ord[i]:
            stats.ordered_mismatches += 1
        if out.strict[i] != exp_str[i]:
            stats.strict_mismatches += 1
        if (out.strict[i] > 0) and (exp_str[i] == 0):
            stats.bool_fp += 1
        if (out.strict[i] == 0) and (exp_str[i] > 0):
            stats.bool_fn += 1
        if exp_ord[i] > 0:
            stats.positive_ordered_rows += 1
        if exp_str[i] > 0:
            stats.positive_strict_rows += 1
        else:
            stats.zero_strict_rows += 1

    assert out.ordered == exp_ord, (
        f"{name}: ordered mismatch got={out.ordered[:8]} exp={exp_ord[:8]}"
    )
    assert out.strict == exp_str, (
        f"{name}: strict mismatch got={out.strict[:8]} exp={exp_str[:8]}"
    )

    # Track wrap sector coverage c = (x_i + x_j + x_k) // M in {0, 1, 2} for small/medium N
    if n <= 32:
        for i in range(n):
            xi = xs[i]
            for j in range(n):
                if j == i:
                    continue
                xij = xi + xs[j]
                for k in range(n):
                    if k == i or k == j:
                        continue
                    s3 = xij + xs[k]
                    if s3 % m == 0:
                        stats.wrap_sectors_hit[s3 // m] += 1

    stats.instances += 1
    stats.rows += n
    stats.max_M = max(stats.max_M, m)
    stats.max_p = max(stats.max_p, p)
    stats.max_S = max(stats.max_S, s_val)
    return s_val, out


# ---------------------------------------------------------------------------
# Family constructors
# ---------------------------------------------------------------------------

def shifted_affine_cubic(n: int) -> tuple[list[int], int]:
    """x_i = (N^3 - (N+1)N)/3 + (N+1)i for N divisible by 3, M = N^3."""
    assert n >= 3 and n % 3 == 0
    m = n ** 3
    base = (m - (n + 1) * n) // 3
    return [base + (n + 1) * i for i in range(n)], m


def shifted_affine_quartic(n: int) -> tuple[list[int], int]:
    """Quartic analog: x_i = (N^4 - (N+1)N)/3 + (N+1)i for N divisible by 3, M = N^4."""
    assert n >= 3 and n % 3 == 0
    m = n ** 4
    base = (m - (n + 1) * n) // 3
    return [base + (n + 1) * i for i in range(n)], m


def bent_quadratic(n: int) -> list[int]:
    """Adversarial quadratic family: x_i = N * i^2 + i (0 <= x_i < N^3)."""
    return [n * i * i + i for i in range(n)]


# ---------------------------------------------------------------------------
# Test suites
# ---------------------------------------------------------------------------

def run_suite_1_exhaustive_tiny(stats: GlobalStats, rng: random.Random) -> str:
    count = 0
    zero_s_count = 0
    grids = [
        # (N, M, exhaustive_tuples_or_multisets)
        (1, 1, "tuples"),
        (1, 2, "tuples"),
        (1, 3, "tuples"),
        (2, 2, "tuples"),
        (2, 4, "tuples"),
        (2, 8, "tuples"),     # M = N^3
        (2, 16, "multisets"), # M = N^4
        (3, 3, "tuples"),
        (3, 6, "tuples"),
        (3, 9, "tuples"),
        (3, 27, "multisets"), # M = N^3 (all 3654 multisets? No, C(29,3)=3654)
        (4, 4, "tuples"),
        (4, 8, "multisets"),
        (5, 5, "multisets"),
    ]
    for n, m, mode in grids:
        if mode == "tuples":
            it = itertools.product(range(m), repeat=n)
        else:
            it = itertools.combinations_with_replacement(range(m), n)
        for idx, tup in enumerate(it):
            xs = list(tup)
            # Full Hankel+CZ+Vandermonde check on all smaller grids + deterministic sample on (3,27)
            do_full = not (n == 3 and m == 27) or (idx % 10 == 0)
            do_binom = idx < 5
            s_val, _ = verify_valid_instance(
                f"tiny_N{n}_M{m}_{idx}",
                xs,
                m,
                stats,
                rng,
                cross_check_full=do_full,
                verify_full_support=do_full,
                verify_binomial_identity=do_binom,
            )
            if s_val == 0:
                zero_s_count += 1
            count += 1
    return (
        f"1. Exhaustive tiny (14 (N,M) grids incl. N=1..5, N=2 M=8,16, N=3 M=27): "
        f"{count} instances (S=0 cases={zero_s_count}) -> PASS"
    )


def run_suite_2_repetitions(stats: GlobalStats, rng: random.Random) -> str:
    cases: list[tuple[str, list[int], int]] = []
    # All-zeros (a_r = 0 sole support point) across cubic & quartic
    for n in (3, 6, 12, 24):
        cases.append((f"all_zero_cubic_N{n}", [0] * n, n ** 3))
        cases.append((f"all_zero_quartic_N{n}", [0] * n, n ** 4))
    # All M/3 (3x_i == 0 mod M, high multiplicity c_ord = N^2 up to 3600)
    for n in (6, 15, 30, 60):
        m3 = n ** 3
        cases.append((f"all_third_cubic_N{n}", [m3 // 3] * n, m3))
        m4 = n ** 4
        cases.append((f"all_third_quartic_N{n}", [m4 // 3] * n, m4))
    # Two-value duplicates (a, M - 2a) hitting diag-2, diag-3, and strict
    for n in (8, 16, 32):
        for exp in (3, 4):
            m = n ** exp
            a = n + 1
            b = (m - 2 * a) % m
            xs = [a] * (n // 2) + [b] * (n - n // 2)
            cases.append((f"two_val_dup_N{n}_exp{exp}", xs, m))
    # Same low digits, several high digits (forced low collisions)
    for n in (12, 24):
        m = n ** 3
        xs = [((i % 4) * (m // 4) + (i % 3)) % m for i in range(n)]
        cases.append((f"low_collisions_N{n}", xs, m))
        # Boundary M-1 duplicates + wrap-2 hits
        xs2 = [m - 1] * (n // 3) + [2] * (n // 3) + [0] * (n - 2 * (n // 3))
        cases.append((f"boundary_dup_N{n}", xs2, m))

    max_ord = 0
    for name, xs, m in cases:
        _, out = verify_valid_instance(
            name,
            xs,
            m,
            stats,
            rng,
            cross_check_full=True,
            verify_full_support=True,
            verify_binomial_identity=(len(xs) <= 16),
        )
        max_ord = max(max_ord, max(out.ordered))
    return (
        f"2. Repetitions & high multiplicity (all-zero, M/3, low collisions): "
        f"{len(cases)} instances (max c_ord={max_ord}) -> PASS"
    )


def run_suite_3_distinct_lows(stats: GlobalStats, rng: random.Random) -> str:
    cases: list[tuple[str, list[int], int]] = []
    for n in (6, 9, 12, 16, 24, 32):
        for exp in (3, 4):
            m = n ** exp
            # Constant high digit = 0 (strictly x_i = i)
            cases.append((f"dist_low_zero_hi_N{n}_e{exp}", list(range(n)), m))
            # Two high digits chosen to hit wrap 1 and wrap 2
            q = m // n
            h0 = q // 3
            h1 = (2 * q) // 3
            xs_2h = [((h0 if (i % 2 == 0) else h1) * n + i) % m for i in range(n)]
            cases.append((f"dist_low_two_hi_N{n}_e{exp}", xs_2h, m))
            # Permuted low digits with 3 distinct high digits and planted strict hit
            perm = list(range(n))
            rng.shuffle(perm)
            h_choices = [0, q // 3, q - 1]
            xs_3h = [(h_choices[i % 3] * n + perm[i]) % m for i in range(n)]
            # Plant a strict 3SUM hit while preserving distinct lows!
            # Adjust high digit of index 2 so x[0] + x[1] + x[2] == 0 mod M if possible
            need_low = (-(xs_3h[0] + xs_3h[1])) % n
            idx_target = next(idx for idx in range(n) if xs_3h[idx] % n == need_low)
            if idx_target not in (0, 1):
                xs_3h[idx_target] = (-(xs_3h[0] + xs_3h[1])) % m
            cases.append((f"dist_low_planted_N{n}_e{exp}", xs_3h, m))

    for name, xs, m in cases:
        n = len(xs)
        assert len({x % n for x in xs}) == n, f"{name}: lows not distinct"
        verify_valid_instance(
            name,
            xs,
            m,
            stats,
            rng,
            cross_check_full=True,
            verify_full_support=True,
            verify_binomial_identity=(n <= 12),
        )
    return f"3. Distinct lows (N=6..32, cubic & quartic): {len(cases)} instances -> PASS"


def run_suite_4_shifted_affine(stats: GlobalStats, rng: random.Random) -> str:
    cubic_ns = [3, 6, 9, 12, 15, 18, 24, 30, 48, 60]
    quartic_ns = [3, 6, 9, 12, 18, 24, 36]
    max_s_seen = 0
    total = 0

    for n in cubic_ns:
        xs, m = shifted_affine_cubic(n)
        assert distinct_high_digits(xs, n) == n
        s_val, out = verify_valid_instance(
            f"shifted_affine_cubic_N{n}",
            xs,
            m,
            stats,
            rng,
            cross_check_full=True,
            verify_full_support=True,
            verify_binomial_identity=(n <= 15),
        )
        assert s_val <= 2, f"Shifted affine cubic N={n}: expected S<=2, got S={s_val}"
        assert sum(out.strict) > 0, f"Shifted affine cubic N={n}: expected strict solutions"
        max_s_seen = max(max_s_seen, s_val)
        total += 1

    for n in quartic_ns:
        xs, m = shifted_affine_quartic(n)
        assert distinct_high_digits(xs, n) == n
        s_val, out = verify_valid_instance(
            f"shifted_affine_quartic_N{n}",
            xs,
            m,
            stats,
            rng,
            cross_check_full=True,
            verify_full_support=True,
            verify_binomial_identity=(n <= 12),
        )
        assert s_val <= 2, f"Shifted affine quartic N={n}: expected S<=2, got S={s_val}"
        assert sum(out.strict) > 0
        max_s_seen = max(max_s_seen, s_val)
        total += 1

    return (
        f"4. Shifted affine x_i=(M-(N+1)N)/3+(N+1)i (3|N, N distinct highs, S<={max_s_seen}): "
        f"{total} instances (cubic N=3..60, quartic N=3..36) -> PASS"
    )


def run_suite_5_sparse_perturbations(stats: GlobalStats, rng: random.Random) -> str:
    cases: list[tuple[str, list[int], int]] = []
    for n in (9, 12, 18, 24, 36):
        # 1, 2, and 3 perturbations on cubic shifted affine
        base_c, m_c = shifted_affine_cubic(n)
        # High-digit only perturbation (preserves low residues)
        xs1 = base_c[:]
        xs1[1] = (xs1[1] + 5 * n) % m_c
        cases.append((f"perturb_1hi_cubic_N{n}", xs1, m_c))

        # Arbitrary 2-entry perturbation (changes low residues & plants strict hit)
        xs2 = base_c[:]
        xs2[0] = (xs2[0] + 7 * n + 2) % m_c
        xs2[n // 2] = (-(xs2[0] + xs2[2])) % m_c
        cases.append((f"perturb_2arb_cubic_N{n}", xs2, m_c))

        # 3-entry perturbation
        xs3 = base_c[:]
        for k, delta in ((0, 3 * n + 1), (n // 3, 11 * n + 2), (n - 1, -4 * n)):
            xs3[k] = (xs3[k] + delta) % m_c
        cases.append((f"perturb_3arb_cubic_N{n}", xs3, m_c))

        # Quartic 2-entry perturbation
        base_q, m_q = shifted_affine_quartic(n)
        xsq = base_q[:]
        xsq[2] = (xsq[2] + (n * n + 3) * n + 1) % m_q
        xsq[n - 2] = (-(xsq[1] + xsq[2])) % m_q
        cases.append((f"perturb_2arb_quartic_N{n}", xsq, m_q))

    max_s = 0
    for name, xs, m in cases:
        s_val, _ = verify_valid_instance(
            name,
            xs,
            m,
            stats,
            rng,
            cross_check_full=True,
            verify_full_support=True,
        )
        max_s = max(max_s, s_val)
    return (
        f"5. Sparse perturbations (1..3 entries on cubic & quartic affine): "
        f"{len(cases)} instances (max S={max_s}) -> PASS"
    )


def run_suite_6_global_high_digits_cuberoot_S(stats: GlobalStats, rng: random.Random) -> str:
    """Instances with all N global high digits distinct yet S <= ceil(N^(1/3)),
    every instance carrying genuine strict 3SUM solutions."""
    cases: list[tuple[str, list[int], int]] = []

    def affine_base_with_hits(n: int, m: int) -> tuple[int, int]:
        """Return (a0, step) with step = c*n + 1 (c in {1,2,3}) so 3*a0 + step*n == m."""
        for c in (1, 2, 3):
            step = c * n + 1
            rem = m - step * n
            if rem >= 0 and rem % 3 == 0:
                return rem // 3, step
        raise AssertionError(f"No valid affine slope for N={n}, M={m}")

    # Construction A: Parity-shifted affine progression (half of all entries shifted!)
    # For even N, x_i = a0 + step*i + N * D * (i % 2) has N distinct high digits,
    # strict 3SUM hits on even triples i+j+k = N, and S <= 4.
    for n in (30, 48, 64, 96):
        for exp in (3, 4):
            m = n ** exp
            a0, step = affine_base_with_hits(n, m)
            d_shift = (step // n) * n + n + 3  # shifted highs stay disjoint from unshifted highs
            xs = [a0 + step * i + (n * d_shift if (i & 1) else 0) for i in range(n)]
            assert all(0 <= x < m for x in xs)
            cases.append((f"global_hi_parity_N{n}_e{exp}", xs, m))

    # Construction B: Perturbed affine hitting exact S <= ceil(N^(1/3)) with all N highs distinct.
    for n, shift_specs in (
        (27, [(5, 1)]),
        (64, [(3, 1), (19, 2)]),
        (125, [(7, 1), (31, 2)]),
    ):
        for exp in (3, 4):
            m = n ** exp
            a0, step = affine_base_with_hits(n, m)
            span_hi = (step // n + 1) * n + 5
            xs = [a0 + step * i for i in range(n)]
            for idx, mult in shift_specs:
                xs[idx] += (mult * span_hi + idx) * n
            assert all(0 <= x < m for x in xs)
            cases.append((f"global_hi_cbrt_N{n}_e{exp}", xs, m))

    summary_tags = []
    for name, xs, m in cases:
        n = len(xs)
        bound = ceil_cuberoot(n)
        hi_cnt = distinct_high_digits(xs, n)
        assert hi_cnt == n, f"{name}: expected {n} distinct high digits, got {hi_cnt}"
        s_val, out = verify_valid_instance(
            name,
            xs,
            m,
            stats,
            rng,
            cross_check_full=(n <= 64),
            verify_full_support=(n <= 64),
        )
        assert s_val <= bound, f"{name}: S={s_val} > ceil(N^(1/3))={bound}"
        assert sum(out.strict) > 0, f"{name}: expected strict 3SUM hits"
        if name.endswith("_e3"):
            summary_tags.append(f"N={n}:S={s_val}<={bound}")

    return (
        f"6. Global high digits (all N distinct) with S<=ceil(N^(1/3)) up to N=125: "
        f"{len(cases)} instances ({', '.join(summary_tags[:4])}, {summary_tags[-1]}) -> PASS"
    )


def run_suite_7_permutation_invariance(stats: GlobalStats, rng: random.Random) -> str:
    bases: list[tuple[str, list[int], int]] = []
    xs_aff_c, m_aff_c = shifted_affine_cubic(18)
    bases.append(("aff_c18", xs_aff_c, m_aff_c))
    xs_aff_q, m_aff_q = shifted_affine_quartic(12)
    bases.append(("aff_q12", xs_aff_q, m_aff_q))
    xs_pert = xs_aff_c[:]
    xs_pert[2] = (xs_pert[2] + 5 * 18 + 1) % m_aff_c
    xs_pert[7] = (-(xs_pert[0] + xs_pert[2])) % m_aff_c
    bases.append(("pert_c18", xs_pert, m_aff_c))
    xs_dup = [0, 0, 0, 72, 72, 144, 144, 215, 1, 215, 1, 108]
    bases.append(("dup_c12", xs_dup, 12 ** 3))
    # Parity-shifted global-high instance
    n30 = 30
    m30 = n30 ** 3
    a30 = (m30 - (n30 + 1) * n30) // 3
    xs_par = [a30 + (n30 + 1) * i + (n30 * 33 if (i & 1) else 0) for i in range(n30)]
    bases.append(("global_hi_30", xs_par, m30))

    perm_trials = 0
    for bname, base_xs, m in bases:
        n = len(base_xs)
        base_s, base_out = verify_valid_instance(
            f"perm_base_{bname}", base_xs, m, stats, rng, cross_check_full=True
        )
        for trial in range(5):
            perm = list(range(n))
            rng.shuffle(perm)
            pxs = [base_xs[j] for j in perm]
            ps, pout = verify_valid_instance(
                f"perm_{bname}_t{trial}", pxs, m, stats, rng, cross_check_full=True
            )
            assert ps == base_s, f"Permutation changed S: {ps} vs {base_s}"
            assert pout.ordered == [base_out.ordered[j] for j in perm]
            assert pout.strict == [base_out.strict[j] for j in perm]
            perm_trials += 1

    return (
        f"7. Permutation invariance (5 families x 5 random perms): "
        f"{perm_trials} permuted runs (+{len(bases)} bases) -> PASS"
    )


def run_suite_8_cubic_quartic_wraps_and_diagonals(stats: GlobalStats, rng: random.Random) -> str:
    cases: list[tuple[str, list[int], int]] = []
    # Simultaneously hit wraps c=0 (0+0+0), c=1 (x+y+z=M), c=2 (x+y+z=2M),
    # plus all diagonal classes (2x_i+x_k=0, x_i+2x_j=0, 3x_i=0) across 3|M and 3!|M.
    for n in (5, 6, 7, 8, 9, 10, 12):
        for exp in (3, 4):
            m = n ** exp
            # Wrap-0, wrap-1, wrap-2, and diagonals mixed in one array
            xs = [0] * n
            xs[0] = 0
            xs[1] = 0
            xs[2] = 0 if n >= 3 else 0
            if n >= 5:
                # Wrap 1 strict triple: a + b + c = M
                a = n + 1
                b = 2 * n + 2
                c = m - a - b
                xs[0] = a
                xs[1] = b
                xs[2] = c
                # Wrap 2 strict triple: u + v + w = 2M
                u = m - n - 1
                v = m - 2 * n - 2
                w = 2 * m - u - v
                if w < m:
                    xs[3] = u
                    xs[4] = v
                    if n >= 6:
                        xs[5] = w
            # Diagonal-only elements for remaining slots
            for idx in range(6, n):
                if idx % 3 == 0 and m % 3 == 0:
                    xs[idx] = m // 3
                elif idx % 3 == 1:
                    xs[idx] = m - 2
                else:
                    xs[idx] = (m // 2) if (m % 2 == 0) else 0
            cases.append((f"wrap_diag_N{n}_e{exp}", xs, m))

            # Pure diagonal-only instance (ordered > 0, strict == 0)
            xs_diag = [0, 1, m - 2] + [n + 3] * (n - 3)
            # Ensure no strict hit by checking; even if accidental strict hit, still valid test
            cases.append((f"diag_stress_N{n}_e{exp}", xs_diag, m))

    # Also test wrap=0 strictly (3 distinct zeros)
    for n in (4, 6, 9):
        for exp in (3, 4):
            m = n ** exp
            xs = [0, 0, 0] + [m - 1] * (n - 3)
            cases.append((f"wrap0_strict_N{n}_e{exp}", xs, m))

    for name, xs, m in cases:
        verify_valid_instance(
            name,
            xs,
            m,
            stats,
            rng,
            cross_check_full=True,
            verify_full_support=True,
            verify_binomial_identity=(len(xs) <= 8),
        )
    return (
        f"8. Cubic (M=N^3) & quartic (M=N^4) wrap-0/1/2 + diagonal stress: "
        f"{len(cases)} instances -> PASS"
    )


def run_suite_9_adversarial_quadratic(stats: GlobalStats, rng: random.Random) -> str:
    """Adversarial BentExample family x_i = N*i^2 + i:
      1. Measure S across N=4..64 and prove S >= N // 2 (and S_row0 >= N // 2 + 1).
      2. Run the full exact moment algorithm at full S for N=4..20 (cubic & quartic)
         to show exact recovery still holds when 2S moments are supplied.
    """
    measured = []
    decoded = 0
    for n in (4, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64):
        xs = bent_quadratic(n)
        assert all(0 <= x < n ** 3 for x in xs)
        s_val, per_row = compute_sparsity_S(xs, n)
        assert s_val >= n // 2, f"Bent N={n}: expected S >= {n // 2}, got {s_val}"
        assert per_row[0] >= n // 2 + 1, (
            f"Bent N={n}: expected row-0 distinct sums >= {n // 2 + 1}, got {per_row[0]}"
        )
        measured.append((n, s_val, per_row[0]))

        if n <= 20:
            for exp in (3, 4):
                m = n ** exp
                # Full exact decode using true S (cross-check Hankel+CZ+Vandermonde up to N=16)
                verify_valid_instance(
                    f"bent_fullS_N{n}_e{exp}",
                    xs,
                    m,
                    stats,
                    rng,
                    cross_check_full=(n <= 16),
                    verify_full_support=(n <= 16),
                    verify_binomial_identity=(n <= 10 and exp == 3),
                )
                decoded += 1

    sample_str = ", ".join(f"N={n}:S={s}" for n, s, _ in measured if n in (8, 16, 32, 64))
    return (
        f"9. Adversarial x_i=N*i^2+i (BentExample): {len(measured)} sizes verified S>=N//2 "
        f"({sample_str}); {decoded} full-S decodes (N<=20, cubic & quartic) -> PASS"
    )


# ---------------------------------------------------------------------------
# Negative controls (excluded from valid stats; EVERY control MUST fail!)
# ---------------------------------------------------------------------------

def run_negative_controls(rng: random.Random) -> list[str]:
    report_lines: list[str] = []

    # --- NC-1: Undersupplied moments (T < S) on adversarial x_i = N*i^2 + i ---
    n_bent = 12
    m_bent = n_bent ** 3
    xs_bent = bent_quadratic(n_bent)
    s_bent, _ = compute_sparsity_S(xs_bent, n_bent)
    p_bent = choose_prime(n_bent, m_bent)
    exp_ord_b, exp_str_b = oracle_bruteforce_n3(xs_bent, m_bent)
    # Note: at i=0, x_0=0, pair (0,0) gives sum 0 (ordered hit=1, strict=0).
    assert s_bent >= 6
    nc1_failures = 0
    nc1_example = ""
    for t_under in (2, 3, 4, 5):
        out = run_moment_3sum(
            xs_bent, m_bent, t_under, p_bent, cross_check_full=True, rng=rng
        )
        mism_ord = sum(a != b for a, b in zip(out.ordered, exp_ord_b))
        mism_str = sum(a != b for a, b in zip(out.strict, exp_str_b))
        failed = (mism_ord > 0) or (mism_str > 0) or (not out.full_ok) or (not out.bm_ok)
        assert failed, f"NC-1 failed to trigger at T={t_under} < S={s_bent}"
        nc1_failures += 1
        if not nc1_example and (mism_ord > 0 or not out.full_ok):
            nc1_example = (
                f"T={t_under}<S={s_bent}: ord_mism={mism_ord}, str_mism={mism_str}, "
                f"bm_ok={out.bm_ok}, full_ok={out.full_ok}, row0_ord={out.ordered[0]} vs {exp_ord_b[0]}"
            )
    report_lines.append(
        f"  - Undersupplied moments on Bent N=12 (S={s_bent}, T=2..5): "
        f"FAILED as expected ({nc1_failures}/4 detected; e.g. {nc1_example})"
    )

    # --- NC-2: Undersupplied moments (T < S) on crafted strict-3SUM-bearing instance ---
    # Construct N=12, M=1728 where row 0 has S_0 = 5 distinct pair sums INCLUDING a true strict 3SUM hit!
    xs_craft = bent_quadratic(12)
    # Plant a strict 3SUM hit at row 0 (x_0 = 0): replace x_11 so x_1 + x_11 = M (= 1728)
    # Wait: x_1 = 12*1 + 1 = 13, so M - 13 = 1715; check 1715 % 12 = 11 == x_11 % 12!
    xs_craft[11] = (12 ** 3) - xs_craft[1]  # 1715: (0 + 13 + 1715) == 1728 == 0 mod M!
    s_craft, per_row_c = compute_sparsity_S(xs_craft, 12)
    p_craft = choose_prime(12, 12 ** 3)
    exp_ord_c, exp_str_c = oracle_bruteforce_n3(xs_craft, 12 ** 3)
    assert exp_str_c[0] > 0 and per_row_c[0] >= 6
    out_under = run_moment_3sum(
        xs_craft, 12 ** 3, 3, p_craft, cross_check_full=True, rng=rng
    )
    mism_ord_c = sum(a != b for a, b in zip(out_under.ordered, exp_ord_c))
    mism_str_c = sum(a != b for a, b in zip(out_under.strict, exp_str_c))
    fn_c = sum((a == 0 and b > 0) for a, b in zip(out_under.strict, exp_str_c))
    assert mism_ord_c > 0 and mism_str_c > 0 and fn_c > 0, (
        "NC-2 expected candidate count mismatch & false negative on planted strict hit"
    )
    report_lines.append(
        f"  - Undersupplied moments on planted strict-3SUM (N=12, S={s_craft}, T=3): "
        f"FAILED as expected (ord_mism={mism_ord_c}, str_mism={mism_str_c}, FN={fn_c}; "
        f"row0 strict={out_under.strict[0]} vs {exp_str_c[0]})"
    )

    # --- NC-3: Small p <= N^2 (count wraparound & exact cancellation mod p, even with p > 3M) ---
    # Case 3a: Exact cancellation mod p=31 (> 3M=30, < N^2=100)
    xs_cancel = [0, 5, 5, 5, 5, 5, 2, 2, 2, 8]
    n_c, m_c = 10, 10
    p_small_cnt = 31  # prime, > 3M=30, but < N^2=100
    assert is_prime(p_small_cnt) and p_small_cnt > 3 * m_c and p_small_cnt <= n_c * n_c
    s_can, _ = compute_sparsity_S(xs_cancel, n_c)
    exp_ord_can, exp_str_can = oracle_bruteforce_n3(xs_cancel, m_c)
    out_can = run_moment_3sum(xs_cancel, m_c, s_can, p_small_cnt, cross_check_full=True, rng=rng)
    # At row 0 (x_0=0), pairs with x_j+x_k=10 have multiplicity 5*5 + 2*3*1 = 31 == 0 mod 31!
    # Diagonal single-2 count c_jk=6 does not wrap, yielding impossible strict=-5 (<=0: FALSE NEGATIVE).
    assert out_can.ordered[0] == 1 and exp_ord_can[0] == 32
    assert out_can.strict[0] == -5 and exp_str_can[0] == 26
    report_lines.append(
        f"  - Small p<=N^2 exact count cancellation (N=10, M=10, p=31>3M): "
        f"FAILED as expected (row0 ordered={out_can.ordered[0]} vs {exp_ord_can[0]}, "
        f"strict={out_can.strict[0]} vs {exp_str_can[0]} -> FALSE NEGATIVE)"
    )

    # Case 3b: Count wraparound on all-zeros N=12, M=12, p=41 (> 3M=36, < N^2=144)
    xs_wrap = [0] * 12
    p_wrap = 41
    assert is_prime(p_wrap) and p_wrap > 3 * 12 and p_wrap <= 12 * 12
    exp_ord_w, exp_str_w = oracle_bruteforce_n3(xs_wrap, 12)
    out_wrap = run_moment_3sum(xs_wrap, 12, 1, p_wrap, cross_check_full=True, rng=rng)
    assert out_wrap.ordered[0] == 144 % 41 and out_wrap.ordered[0] != exp_ord_w[0]
    assert out_wrap.strict[0] != exp_str_w[0]
    report_lines.append(
        f"  - Small p<=N^2 count wraparound (N=12, M=12, p=41>3M): "
        f"FAILED as expected (row0 ordered={out_wrap.ordered[0]} vs {exp_ord_w[0]}, "
        f"strict={out_wrap.strict[0]} vs {exp_str_w[0]})"
    )

    # --- NC-4: Small p < 2M/N (value aliasing mod p inside a mod-N fiber, even with p > N^2) ---
    # N=6, M=216 (N^3), N^2=36, 3M=648. Choose prime p=41 (> N^2=36, < 2M/N=72).
    # x = [6, 84, 96, 1, 2, 3]: x_1 + x_2 = 180; 6 + 180 = 186 != 0 mod 216,
    # YET 180 == 426 = 2*216 - 6 (mod 41) and 180 == 426 == 0 (mod 6)!
    xs_alias = [6, 84, 96, 1, 2, 3]
    n_al, m_al = 6, 216
    p_alias = 41
    assert is_prime(p_alias) and p_alias > n_al * n_al and p_alias < 3 * m_al
    s_al, _ = compute_sparsity_S(xs_alias, n_al)
    exp_ord_al, exp_str_al = oracle_bruteforce_n3(xs_alias, m_al)
    assert exp_ord_al[0] == 0 and exp_str_al[0] == 0
    out_al = run_moment_3sum(xs_alias, m_al, s_al, p_alias, cross_check_full=True, rng=rng)
    assert out_al.ordered[0] == 2 and out_al.strict[0] == 2  # FALSE POSITIVE!
    report_lines.append(
        f"  - Small p<3M value aliasing (N=6, M=216, p=41>N^2): "
        f"FAILED as expected (row0 ordered={out_al.ordered[0]} vs 0, "
        f"strict={out_al.strict[0]} vs 0 -> FALSE POSITIVE)"
    )

    # Case 4b: p dividing N (p=3 for N=6, M=216)
    out_p3 = run_moment_3sum(xs_alias, m_al, s_al, 3, cross_check_full=False, rng=rng)
    mism_p3 = sum(a != b for a, b in zip(out_p3.ordered, exp_ord_al)) + sum(
        a != b for a, b in zip(out_p3.strict, exp_str_al)
    )
    assert mism_p3 > 0 or not out_p3.bm_ok
    report_lines.append(
        f"  - Small p dividing N (N=6, M=216, p=3): "
        f"FAILED as expected (total row mismatches={mism_p3}, bm_ok={out_p3.bm_ok})"
    )

    # --- NC-5: Skipping diagonal correction terms ---
    xs_diag = [0, 72, 72, 72, 1, 214]  # N=6, M=216: self-3 at 0 & 72, diag-2/3 at (1, 214), strict at 72
    m_d = 216
    s_d, _ = compute_sparsity_S(xs_diag, 6)
    p_d = choose_prime(6, m_d)
    _, exp_str_d = oracle_bruteforce_n3(xs_diag, m_d)
    for mode in ("all", "diag_ji", "diag_jk", "diag_self"):
        out_nd = run_moment_3sum(xs_diag, m_d, s_d, p_d, skip_diag=mode)
        mism = sum(a != b for a, b in zip(out_nd.strict, exp_str_d))
        assert mism > 0, f"NC-5 skip_diag={mode} unexpectedly matched strict oracle"
        report_lines.append(
            f"  - Skip diagonal correction ({mode:9s}, N=6, M=216): "
            f"FAILED as expected (strict_mism={mism}; got={out_nd.strict} vs exp={exp_str_d})"
        )

    return report_lines


# ---------------------------------------------------------------------------
# Main driver
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    stats = GlobalStats()

    suite_lines = [
        run_suite_1_exhaustive_tiny(stats, rng),
        run_suite_2_repetitions(stats, rng),
        run_suite_3_distinct_lows(stats, rng),
        run_suite_4_shifted_affine(stats, rng),
        run_suite_5_sparse_perturbations(stats, rng),
        run_suite_6_global_high_digits_cuberoot_S(stats, rng),
        run_suite_7_permutation_invariance(stats, rng),
        run_suite_8_cubic_quartic_wraps_and_diagonals(stats, rng),
        run_suite_9_adversarial_quadratic(stats, rng),
    ]
    control_lines = run_negative_controls(rng)

    elapsed = time.perf_counter() - t0
    assert stats.ordered_mismatches == 0
    assert stats.strict_mismatches == 0
    assert stats.bool_fp == 0 and stats.bool_fn == 0
    assert stats.full_disagreements == 0
    assert stats.full_support_mismatches == 0

    lines = [
        "=== Exact Finite-Field Moment Algorithm Verification (3SUM mod M, N | M) ===",
        f"Deterministic seed: {SEED} | Elapsed: {elapsed:.2f}s | Status: ALL VALID SUITES PASS, ALL CONTROLS DETECTED",
        "",
        "Stage Checked:",
        "  - CHECKED: Exact algebraic finite-field moment algorithm over Z/NZ and GF(p)",
        "    (prime p > max(N^2, 3M); low-address-weighted cyclic convolution via binomial",
        "    lift C(t,a)*conv(F_a,F_{t-a}) mod p; single histograms for 2x_i+x_j and x_i+2x_j;",
        "    independent Berlekamp-Massey + rational-interpolation candidate decoder AND",
        "    independent Hankel + Cantor-Zassenhaus + Vandermonde full support/counts decoder;",
        "    diagonal inclusion-exclusion correction; BentExample S >= N//2 barrier).",
        "  - NOT CHECKED HERE: Finite-grid fixed-point attention / transformer simulation",
        "    (WeightedMargins, WeightedEngine, MomentNetwork, certified exponentials/floors).",
        "",
        "Valid Algorithm Test Suites:",
        *[f"  {line}" for line in suite_lines],
        "",
        "Aggregate Correctness (Valid Suites Only):",
        f"  Total instances:              {stats.instances}",
        f"  Total rows checked:           {stats.rows} (strict_pos={stats.positive_strict_rows}, strict_zero={stats.zero_strict_rows}, ordered_pos={stats.positive_ordered_rows})",
        f"  O(N^3) oracle cross-checks:   {stats.n3_oracle_cross_checks} instances",
        f"  Full Hankel+CZ+Vand checks:   {stats.full_decoded_instances} instances ({stats.full_decoded_rows} rows, 0 decoder disagreements, 0 full-support mismatches)",
        f"  Ordered/reuse mismatches:     {stats.ordered_mismatches}",
        f"  Strict mismatches:            {stats.strict_mismatches}",
        f"  Boolean strict FP / FN:       {stats.bool_fp} / {stats.bool_fn}",
        f"  Max tested M / p / S:         M={stats.max_M} / p={stats.max_p} / S={stats.max_S}",
        f"  Strict wrap sectors hit (N<=32): c=0:{stats.wrap_sectors_hit[0]}, c=1:{stats.wrap_sectors_hit[1]}, c=2:{stats.wrap_sectors_hit[2]}",
        "",
        "Negative Controls (excluded from valid stats; all must fail):",
        *control_lines,
        "",
    ]
    report = "\n".join(lines)
    RESULTS_PATH.write_text(report, encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()
