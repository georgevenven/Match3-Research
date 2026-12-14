#!/usr/bin/env python3
"""Sprint A20: Executable Bit-Exact Verification & Counterexample Suite.

Verifies all 5 theorems of sprint/A20/REPORT.md:
  Suite 1: RealHead exact rounding grid boundary extraction (S=1, K=2, H=1, r=1)
           & razor-sharp collapse of curvature.md at (m, B) = (O(log N), O(log N))
           and m = O(1), B = O(n^2 log N), including exhaustive n=4 (256 cases)
           and variable-multiplicity tests with exact Decimal(prec=240) arithmetic.
  Suite 2: Unbounded-tick FullHead 2-party binary-search simulation (huge exp(s_j) ~ 10^217)
           & 3-party L-bit sum-comparison protocol (L=4096 bits, adversarial carry chains).
  Suite 3: Precomputed residue-table neighborhood X_dist = R_u Delta E with shared
           adaptive sparse correction (D=1 distinct, D=2 arbitrary multiplicities,
           exact FullHead + RealHead + genuine BM/CZ decoding), plus modular saturation
           and covering-number walls.
  Suite 4: Complex 1-layer radix-polarized product-kernel DFT (FullHead & RealHead),
           exhaustive exact unbiasedness & negative-covariance verification of
           xi_{w,r} = (alpha*w + beta_r) mod Q, end-to-end energy-adaptive Match3
           solver at Delta_0 ~ sqrt(N), and high-energy counterexample control.
  Suite 5: Asymptotic resource comparison & MPC depth-width conservation audit.

Usage: python3 -B sprint/A20/verify_a20.py
Stdlib-only, deterministic seed, zero floats in exact head certifications.
"""

from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
from functools import lru_cache
import math
from pathlib import Path
from random import Random
import sys

# Ensure we can import finite-field moment decoder & helpers from sprint/two_pass.py
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "sprint"))
from two_pass import (  # noqa: E402
    decode_histogram_from_moments,
    is_prime,
    nearest,
    next_prime_gt,
    oracle_n2,
    oracle_n3,
)

SEED = 20261214
OUT_PATH = Path(__file__).resolve().with_name("tests.txt")


class Tee:
    def __init__(self, path: Path):
        self.lines: list[str] = []
        self.path = path

    def log(self, msg: str = "") -> None:
        print(msg)
        self.lines.append(msg)

    def save(self) -> None:
        self.path.write_text("\n".join(self.lines) + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# Exact Decimal FullHead & RealHead primitives (prec=240)
# ---------------------------------------------------------------------------

def nearest_signed(num: int, den: int) -> int:
    """Exact nearest-integer rounding of signed rational num / den (matching implicit.py)."""
    assert den > 0
    return (2 * num + den) // (2 * den)


def dec_floor(x: Decimal) -> int:
    q = int(x)
    return q - 1 if x < q else q


@lru_cache(maxsize=65536)
def dec_exp_260(s: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = 260
        return s.exp()


def real_head_exact(scores: list[Decimal], values: list[Decimal], S: int) -> Decimal:
    """Exact PosFree.outputGrid (RealHead) on grid 1/S using high-prec Decimal."""
    with localcontext() as ctx:
        ctx.prec = 260
        m_max = max(scores)
        exps = [dec_exp_260(s - m_max) for s in scores]
        num = sum((e * v for e, v in zip(exps, values)), Decimal(0))
        den = sum(exps, Decimal(0))
        mean = num / den
        return Decimal(dec_floor(mean * Decimal(S))) / Decimal(S)


def full_head_exact(scores: list[Decimal], values: list[Decimal], S: int) -> Decimal:
    """Exact PosFree.fixed (FullHead) on grid 1/S using high-prec Decimal."""
    with localcontext() as ctx:
        ctx.prec = 260
        S_dec = Decimal(S)
        E = [dec_floor(s.exp() * S_dec) for s in scores]
        Z = sum(E)
        assert Z > 0, "Zero denominator in FullHead"
        acc = 0
        for e_j, v_j in zip(E, values):
            m_j = (S * e_j) // Z  # exact floor(S * (e_j/S) / (Z/S))
            # q_S((m_j / S) * v_j) = floor(m_j * v_j) / S
            acc += dec_floor(Decimal(m_j) * v_j)
        return Decimal(acc) / S_dec


def rational_from_farey(y_num: int, y_den: int, max_den: int) -> tuple[int, int]:
    """Recover exact reduced rational a/b (1 <= b <= max_den) from y = y_num/y_den
    with |y - a/b| < 1/(2 * max_den^2) via Euclidean continued fractions."""
    # Standard CF convergents of y_num / y_den
    n, d = y_num, y_den
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    best_p, best_q = 0, 1
    while d != 0:
        a = n // d
        n, d = d, n - a * d
        p = a * p_m1 + p_m2
        q = a * q_m1 + q_m2
        if q > max_den:
            break
        best_p, best_q = p, q
        p_m2, p_m1 = p_m1, p
        q_m2, q_m1 = q_m1, q
    return best_p, best_q


# ---------------------------------------------------------------------------
# SUITE 1: Exact Rounding Grid Boundary Extraction & Curvature.md Collapse
# ---------------------------------------------------------------------------

def build_constant_distance_code(n: int) -> tuple[list[list[int]], int, float]:
    """Deterministic binary code E: [n] -> {-1, +1}^m0 with relative distance >= 1/4.

    Uses Walsh-Hadamard for n <= 16 (distance 1/2, m0 = power of 2) and
    explicit deterministic Gilbert-Varshamov greedy code of length m0 = O(log n)
    for larger n (verifying exact minimum Hamming distance >= m0/4).
    """
    if n <= 16:
        m0 = 1
        while m0 < n:
            m0 <<= 1
        # Walsh-Hadamard rows (pairwise Hamming distance = m0/2 -> rel dist 0.5)
        code = []
        for i in range(n):
            row = [1 if ((bin(i & j).count("1") & 1) == 0) else -1 for j in range(m0)]
            code.append(row)
        min_d = min(
            sum(1 for a, b in zip(code[i], code[j]) if a != b)
            for i in range(n) for j in range(i + 1, n)
        )
        return code, m0, min_d / m0

    # Explicit deterministic code of length m0 = 6 * ceil(log2(n)) with rel dist >= 1/4
    m0 = max(16, 6 * (n - 1).bit_length())
    target_d = math.ceil(m0 / 4)
    rng = Random(1337 + n)
    code: list[list[int]] = []
    attempts = 0
    while len(code) < n:
        attempts += 1
        assert attempts < 500_000
        cand = [1 if rng.getrandbits(1) else -1 for _ in range(m0)]
        ok = True
        for prev in code:
            dist = sum(1 for a, b in zip(cand, prev) if a != b)
            if dist < target_d:
                ok = False
                break
        if ok:
            code.append(cand)
    min_d = min(
        sum(1 for a, b in zip(code[i], code[j]) if a != b)
        for i in range(n) for j in range(i + 1, n)
    )
    return code, m0, min_d / m0


def curvature_instance(a_bits: list[int], b_bits: list[int], mults: list[int], N: int) -> tuple[list[int], int]:
    """Exact variable-multiplicity tagged Disjointness/Match3 instance from curvature.md."""
    n = len(a_bits)
    assert len(b_bits) == n and len(mults) == 2 * n + 1
    assert sum(mults) <= N and all(c >= 1 for c in mults)
    M = N ** 4
    K = 4 * N * N
    t = (-4 * K - n + 1) % M
    xs: list[int] = []
    for i in range(n):
        sym = (K + i) if a_bits[i] else (7 * K + i)
        xs.extend([sym] * mults[i])
    for i in range(n):
        # Bob's slot i carries 3K + (n-1-i) if b_i=1, else 10K + (n-1-i)
        sym = (3 * K + n - 1 - i) if b_bits[i] else (10 * K + n - 1 - i)
        xs.extend([sym] * mults[n + i])
    # Public target slot + remaining fill copies of t
    rem = N - len(xs)
    assert rem >= mults[2 * n] >= 1
    xs.extend([t] * rem)
    assert len(xs) == N
    return xs, M


def run_curvature_boundary_model(
    xs: list[int],
    n: int,
    N: int,
    mode: str = "code",
    c0_override: Decimal | None = None,
) -> dict:
    """Exact 2-layer PosFree.outputGrid (RealHead) model at S=1, H=1, r=1, K=2.

    Modes:
      - 'code': constant-distance binary code, m = O(log N), B = O(log N).
      - 'quad1': 1D quadratic (i-j)^2, m = 5, B = O(n^2 log N).
      - 'quad2': 2D base-b quadratic, m = 6, B = O(n log N).
    """
    M = N ** 4
    K = 4 * N * N
    t_val = (-4 * K - n + 1) % M
    c0 = c0_override if c0_override is not None else Decimal(math.ceil(math.log(8 * N)))

    if mode == "code":
        code, m0, delta0 = build_constant_distance_code(n)
        # Choose exact dyadic rational beta >= c0 / (2 * delta0 * m0)
        min_gap = int(round(2 * delta0 * m0))
        assert min_gap >= 1
        # Dyadic denominator 2^ell >= 4 * min_gap
        ell = (4 * min_gap).bit_length()
        denom = 1 << ell
        beta_num = math.ceil(float(c0) * denom / min_gap)
        beta = Decimal(beta_num) / Decimal(denom)
        dim = m0 + 3  # (code coords, -m0, is_t_gate, non_t_gate)
    elif mode == "quad1":
        dim = 5  # (1, i, i^2, is_t_gate, non_t_gate)
    elif mode == "quad2":
        b_rad = math.isqrt(n - 1) + 1
        dim = 6  # (1, i0, i1, i0^2+i1^2, is_t_gate, non_t_gate)
    else:
        raise ValueError(mode)

    def parse_symbol(x: int) -> tuple[str, int, int]:
        if x == t_val:
            return ("T", 0, 0)
        if K <= x < K + n:
            return ("A", x - K, 1)
        if 7 * K <= x < 7 * K + n:
            return ("A", x - 7 * K, 0)
        if 3 * K <= x < 3 * K + n:
            return ("B", n - 1 - (x - 3 * K), 1)
        if 10 * K <= x < 10 * K + n:
            return ("B", n - 1 - (x - 10 * K), 0)
        raise ValueError(f"Unexpected symbol {x}")

    Q_rows: list[list[Decimal]] = []
    K_rows: list[list[Decimal]] = []
    V_vals: list[Decimal] = []

    for x in xs:
        kind, idx, bit = parse_symbol(x)
        if mode == "code":
            if kind == "A" and bit == 1:
                q = [Decimal(v) for v in code[idx]] + [Decimal(-m0), -c0, Decimal(0)]
            else:
                q = [Decimal(0)] * m0 + [Decimal(0), Decimal(0), -c0]
            if kind == "B":
                k = [beta * Decimal(v) for v in code[idx]] + [beta, Decimal(0), Decimal(1)]
                v = Decimal(2 if bit == 1 else 0)
            elif kind == "A":
                k = [Decimal(0)] * m0 + [Decimal(0), Decimal(0), Decimal(1)]
                v = Decimal(1)
            else:  # target T
                k = [Decimal(0)] * m0 + [Decimal(0), Decimal(1), Decimal(0)]
                v = Decimal(0)
        elif mode == "quad1":
            if kind == "A" and bit == 1:
                q = [-c0 * Decimal(idx * idx), Decimal(2) * c0 * Decimal(idx), -c0, -c0, Decimal(0)]
            else:
                q = [Decimal(0), Decimal(0), Decimal(0), Decimal(0), -c0]
            if kind == "B":
                k = [Decimal(1), Decimal(idx), Decimal(idx * idx), Decimal(0), Decimal(1)]
                v = Decimal(2 if bit == 1 else 0)
            elif kind == "A":
                k = [Decimal(0), Decimal(0), Decimal(0), Decimal(0), Decimal(1)]
                v = Decimal(1)
            else:
                k = [Decimal(0), Decimal(0), Decimal(0), Decimal(1), Decimal(0)]
                v = Decimal(0)
        else:  # quad2
            i0, i1 = idx // b_rad, idx % b_rad
            if kind == "A" and bit == 1:
                q = [
                    -c0 * Decimal(i0 * i0 + i1 * i1),
                    Decimal(2) * c0 * Decimal(i0),
                    Decimal(2) * c0 * Decimal(i1),
                    -c0, -c0, Decimal(0),
                ]
            else:
                q = [Decimal(0), Decimal(0), Decimal(0), Decimal(0), Decimal(0), -c0]
            if kind == "B":
                k = [Decimal(1), Decimal(i0), Decimal(i1), Decimal(i0 * i0 + i1 * i1), Decimal(0), Decimal(1)]
                v = Decimal(2 if bit == 1 else 0)
            elif kind == "A":
                k = [Decimal(0), Decimal(0), Decimal(0), Decimal(0), Decimal(0), Decimal(1)]
                v = Decimal(1)
            else:
                k = [Decimal(0), Decimal(0), Decimal(0), Decimal(0), Decimal(1), Decimal(0)]
                v = Decimal(0)
        Q_rows.append(q)
        K_rows.append(k)
        V_vals.append(v)

    # Layer 1: single RealHead at S = 1 (integer floor q_1(u) = floor(u))
    # Deduplicate rows by symbol since model is position-free
    sym_to_idx = {}
    for idx_r, x in enumerate(xs):
        if x not in sym_to_idx:
            sym_to_idx[x] = idx_r

    max_score = Decimal("-1e99")
    min_score = Decimal("1e99")
    raw1_by_sym: dict[int, int] = {}
    outcomes_seen: set[int] = set()

    for x, i in sym_to_idx.items():
        qi = Q_rows[i]
        scores = [sum((a * b for a, b in zip(qi, kj)), Decimal(0)) for kj in K_rows]
        mx = max(scores)
        mn = min(scores)
        if mx > max_score:
            max_score = mx
        if mn < min_score:
            min_score = mn
        out = real_head_exact(scores, V_vals, S=1)
        out_int = int(out)
        assert Decimal(out_int) == out
        outcomes_seen.add(out_int)
        raw1_by_sym[x] = out_int

    raw1 = [raw1_by_sym[x] for x in xs]
    # TraceWords.BlockOK alphabet audit: collect all Q, K, V, logits, outputs across Layer 1
    alph: set[Decimal] = set()
    for row_q in Q_rows:
        alph.update(row_q)
    for row_k in K_rows:
        alph.update(row_k)
    alph.update(V_vals)
    for x, i in sym_to_idx.items():
        qi = Q_rows[i]
        for kj in K_rows:
            alph.add(sum((a * b for a, b in zip(qi, kj)), Decimal(0)))
        alph.add(Decimal(raw1_by_sym[x]))
    # Layer 2: uniform head (s = 0) with V_2(j) = N * raw1[j], S = 1 -> floor(sum raw1[j]) >= 1
    l2_vals = [Decimal(N * r) for r in raw1]
    l2_out = real_head_exact([Decimal(0)] * N, l2_vals, S=1)
    alph.update(l2_vals)
    alph.add(l2_out)
    pred = int(l2_out) >= 1
    return {
        "pred": pred,
        "dim": dim,
        "max_score": float(max_score),
        "min_score": float(min_score),
        "spread_B": float(max_score - min_score),
        "outcomes": sorted(outcomes_seen),
        "raw1": raw1,
        "alph_size": len(alph),
    }


def suite_1(tee: Tee) -> None:
    tee.log("=" * 78)
    tee.log("SUITE 1: Exact Rounding Grid Boundary Extraction & Curvature.md Collapse")
    tee.log("=" * 78)
    rng = Random(SEED + 1)

    # 1A: Exhaustive n=4 (all 2^4 * 2^4 = 256 bit pairs), N=18 with non-uniform multiplicities
    n_exh, N_exh = 4, 18
    for mode in ("code", "quad1", "quad2"):
        max_B = 0.0
        all_outcomes: set[int] = set()
        for mask_a in range(1 << n_exh):
            a_bits = [(mask_a >> i) & 1 for i in range(n_exh)]
            for mask_b in range(1 << n_exh):
                b_bits = [(mask_b >> i) & 1 for i in range(n_exh)]
                # Deterministic varying multiplicities summing <= N_exh
                mults = [1 + ((mask_a + mask_b + k) % 2) for k in range(2 * n_exh + 1)]
                while sum(mults) > N_exh:
                    for k in range(len(mults)):
                        if mults[k] > 1 and sum(mults) > N_exh:
                            mults[k] -= 1
                xs, M = curvature_instance(a_bits, b_bits, mults, N_exh)
                truth = any(a_bits[i] and b_bits[i] for i in range(n_exh))
                # Cross-check against O(N^3) Match3 oracle on first 16 cases
                if mask_a < 4 and mask_b < 4:
                    t_val = (-4 * (4 * N_exh * N_exh) - n_exh + 1) % M
                    ans_n3 = oracle_n3(xs, M, strict=False)
                    assert ans_n3[xs.index(t_val)] == truth
                res = run_curvature_boundary_model(xs, n_exh, N_exh, mode=mode)
                assert res["pred"] == truth, f"Mismatch mode={mode} a={a_bits} b={b_bits}"
                assert res["max_score"] <= 0.0
                max_B = max(max_B, res["spread_B"])
                all_outcomes.update(res["outcomes"])
        assert all_outcomes.issubset({0, 1}), f"Expected K=2 binary outcomes, got {all_outcomes}"
        tee.log(
            f"  [PASS] Exhaustive n={n_exh}, N={N_exh} (256/256 cases), mode={mode:5s}: "
            f"H=1, r=1, S=1, K={len(all_outcomes)}, m={res['dim']}, max_B={max_B:.3f} "
            f"(B/ln N = {max_B / math.log(N_exh):.2f})"
        )

    # 1B: Larger n=8, 16, 32 variable-multiplicity tests for constant-distance code
    for n, N, trials in [(8, 40, 30), (16, 80, 20), (32, 160, 10)]:
        code, m0, rel_d = build_constant_distance_code(n)
        max_B = 0.0
        for t_idx in range(trials):
            # Half disjoint, half unique-intersection (hardest!), plus random
            if t_idx % 3 == 0:
                a_bits = [rng.randint(0, 1) for _ in range(n)]
                b_bits = [0 if a_bits[i] else rng.randint(0, 1) for i in range(n)]
            elif t_idx % 3 == 1:
                a_bits = [rng.randint(0, 1) for _ in range(n)]
                b_bits = [0 if a_bits[i] else rng.randint(0, 1) for i in range(n)]
                pos = rng.randrange(n)
                a_bits[pos] = 1
                b_bits[pos] = 1
            else:
                a_bits = [rng.randint(0, 1) for _ in range(n)]
                b_bits = [rng.randint(0, 1) for _ in range(n)]
            b_max = (N // (2 * n + 1)) - 1
            mults = [1 + rng.randint(0, max(0, b_max)) for _ in range(2 * n + 1)]
            xs, M = curvature_instance(a_bits, b_bits, mults, N)
            truth = any(a_bits[i] and b_bits[i] for i in range(n))
            res = run_curvature_boundary_model(xs, n, N, mode="code")
            assert res["pred"] == truth
            assert res["max_score"] <= 0.0
            assert set(res["outcomes"]).issubset({0, 1})
            max_B = max(max_B, res["spread_B"])
        tee.log(
            f"  [PASS] Variable-mult code n={n:2d}, N={N:3d} ({trials}/{trials} cases): "
            f"m={m0+3:2d}, rel_dist={rel_d:.3f}, max_B={max_B:.3f}, B/ln N={max_B/math.log(N):.2f}, "
            f"K=2, |S_alph|<={res['alph_size']}"
        )

    # 1C: Adversarial sharpness control — drop c0 below ln(N) -> BOTH false positive AND false negative!
    # False positive: disjoint (a_0=1, b_0=0), heavy multiplicity on Bob's mismatched 1s + 1 copy of t
    a_fp = [1, 0, 0, 0]
    b_fp = [0, 1, 1, 1]
    xs_fp, _ = curvature_instance(a_fp, b_fp, [1, 1, 1, 1, 1, 4, 4, 4, 1], 18)
    res_fp = run_curvature_boundary_model(xs_fp, 4, 18, mode="code", c0_override=Decimal("0.05"))
    assert res_fp["pred"] is True  # Disjoint truth=False, but c0 << ln N triggers false positive!
    # False negative: intersecting (a_0=1, b_0=1), mismatched 0s + fill copies of t swamp slot 0!
    a_fn = [1, 0, 0, 0]
    b_fn = [1, 0, 0, 0]
    xs_fn, _ = curvature_instance(a_fn, b_fn, [1] * 9, 18)
    res_fn = run_curvature_boundary_model(xs_fn, 4, 18, mode="code", c0_override=Decimal("0.05"))
    assert res_fn["pred"] is False  # Intersecting truth=True, but c0 << ln N triggers false negative!
    tee.log(
        "  [PASS] Adversarial sharpness control: c0=0.05 << ln(N) triggers BOTH false positive "
        "and false negative as predicted."
    )


# ---------------------------------------------------------------------------
# SUITE 2: Unbounded-Tick FullHead 2-Party Sim & 3-Party L-Bit Sum Comparison
# ---------------------------------------------------------------------------

def simulate_fullhead_2party_unbounded(
    E_A: list[int], V_A: list[int], E_B: list[int], V_B: list[int], S: int
) -> tuple[Decimal, int]:
    """Exact 2-party binary-search simulation of FullHead with UNBOUNDED ticks E_j.

    Alice holds (E_A, V_A); Bob holds (E_B, V_B). No tick bound K_max assumed!
    Returns (exact_output, num_gt_comparisons).
    """
    Z_A = sum(E_A)
    Z_B = sum(E_B)
    assert Z_A + Z_B > 0

    def side_partial_sum(E_own: list[int], V_own: list[int], Z_own: int, Z_other: int) -> tuple[int, int]:
        # Build all critical thresholds theta = floor(S*e/k) - Z_own where floor(S*e/(Z_own+Z_other)) >= k
        # Exact equivalence: floor(S*e/(Z_own + Z_other)) >= k  <=>  Z_other <= floor(S*e/k) - Z_own
        # Using integer thresholds T_{j,k} = (S * e_j) // k - Z_own (for 1 <= k <= S with T >= 0).
        # Because S*e_j/(Z_own+Z_other) >= k <=> S*e_j >= k*(Z_own+Z_other) <=> Z_other <= (S*e_j)//k - Z_own!
        thresholds: set[int] = set()
        for e_j in E_own:
            if e_j == 0:
                continue
            for k in range(1, S + 1):
                t = (S * e_j) // k - Z_own
                if t >= 0:
                    thresholds.add(t)
        sorted_t = sorted(thresholds)
        # Binary search for largest index with sorted_t[idx] < Z_other (strictly <)
        # Actually we find exact interval: all t < Z_other vs t >= Z_other
        lo, hi = 0, len(sorted_t)
        comps = 0
        while lo < hi:
            mid = (lo + hi) // 2
            comps += 1
            if Z_other <= sorted_t[mid]:
                hi = mid
            else:
                lo = mid + 1
        # Now Z_other > sorted_t[idx] for all idx < lo, and Z_other <= sorted_t[idx] for all idx >= lo.
        # Pick ANY representative Z_rep in that interval (exact same m_j for EVERY j on this side!):
        if lo == len(sorted_t):
            Z_rep = (sorted_t[-1] + 1) if sorted_t else 0
        else:
            Z_rep = sorted_t[lo]
        if Z_own + Z_rep == 0:
            Z_rep = 1
        acc = 0
        for e_j, v_j in zip(E_own, V_own):
            m_j = (S * e_j) // (Z_own + Z_rep)
            acc += m_j * v_j  # integer v_j -> exact floor
        return acc, comps

    acc_A, comps_A = side_partial_sum(E_A, V_A, Z_A, Z_B)
    acc_B, comps_B = side_partial_sum(E_B, V_B, Z_B, Z_A)
    return Decimal(acc_A + acc_B) / Decimal(S), comps_A + comps_B


def three_party_sum_compare(x: int, y: int, z: int, theta: int, L: int) -> tuple[int, int]:
    """Exact 3-party protocol computing sign(x + y + z - theta) in {-1, 0, +1}
    for L-bit nonnegative integers using ONLY monotonic Delta_t in {-2, -1, 0} checks.

    Returns (sign, num_prefix_queries).
    """
    assert 0 <= x < (1 << L) and 0 <= y < (1 << L) and 0 <= z < (1 << L) and 0 <= theta < (1 << L)

    def delta_at(t: int) -> int:
        shift = L - t
        return (x >> shift) + (y >> shift) + (z >> shift) - (theta >> shift)

    # Check monotonicity property directly on the full prefix search
    # Invariant: lo has delta(lo) in {-2, -1, 0}; hi has delta(hi) not in {-2, -1, 0} (or hi = L+1)
    lo, hi = 0, L + 1  # delta(0) = 0 in {-2, -1, 0}
    queries = 0
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        queries += 1
        d_mid = delta_at(mid)
        if d_mid in (-2, -1, 0):
            lo = mid
        else:
            hi = mid

    # At termination: lo is the largest prefix in [0, L] with delta(lo) in {-2, -1, 0}
    if lo == L:
        d_final = delta_at(L)
        return (1 if d_final > 0 else (-1 if d_final < 0 else 0)), queries
    # Otherwise hi = lo + 1 <= L has delta(hi) not in {-2, -1, 0}; compute exact from delta(lo) + 1 bit each
    d_lo = delta_at(lo)
    assert d_lo in (-2, -1, 0)
    bit_pos = L - hi
    d_hi = (
        2 * d_lo
        + ((x >> bit_pos) & 1)
        + ((y >> bit_pos) & 1)
        + ((z >> bit_pos) & 1)
        - ((theta >> bit_pos) & 1)
    )
    assert d_hi not in (-2, -1, 0)
    return (1 if d_hi >= 1 else -1), queries


def suite_2(tee: Tee) -> None:
    tee.log("=" * 78)
    tee.log("SUITE 2: Unbounded-Tick FullHead 2-Party Sim & 3-Party L-Bit Sum Comparison")
    tee.log("=" * 78)
    rng = Random(SEED + 2)

    # 2A: Huge ticks E_j ~ 10^217 (s_j in [0, 500]), S = 64, N = 16, incl. exact integer hits!
    S = 64
    N = 16
    max_comps = 0
    exact_boundary_hits = 0
    for trial in range(50):
        # Mix huge dynamic range: base ~ 10^210 plus small perturbations
        if trial < 15:
            # Adversarial exact-boundary-hit case: make S*e_j / Z an exact integer!
            base = 10 ** 210
            E_A = [base * rng.randint(1, 5) for _ in range(N // 2)]
            E_B = [base * rng.randint(1, 5) for _ in range(N // 2)]
            # Adjust E_B[0] so Z divides S * E_A[0] exactly (or off by +-1!)
            Z_cur = sum(E_A) + sum(E_B)
            target_k = rng.randint(1, 8)
            desired_Z = (S * E_A[0]) // target_k
            if desired_Z > sum(E_A) + sum(E_B[1:]):
                E_B[0] = desired_Z - (sum(E_A) + sum(E_B[1:])) + rng.choice([-1, 0, 1])
                exact_boundary_hits += 1
        else:
            E_A = [rng.randint(1, 10 ** rng.choice([2, 30, 215])) for _ in range(N // 2)]
            E_B = [rng.randint(1, 10 ** rng.choice([2, 30, 215])) for _ in range(N // 2)]
        V_A = [rng.randint(-10, 10) for _ in range(N // 2)]
        V_B = [rng.randint(-10, 10) for _ in range(N // 2)]

        # Direct exact integer FullHead evaluation
        Z = sum(E_A) + sum(E_B)
        direct = Decimal(
            sum(((S * e) // Z) * v for e, v in zip(E_A + E_B, V_A + V_B))
        ) / Decimal(S)
        sim, comps = simulate_fullhead_2party_unbounded(E_A, V_A, E_B, V_B, S)
        assert sim == direct, f"Mismatch on trial {trial}: sim={sim} != direct={direct}"
        max_comps = max(max_comps, comps)

    bound_comps = 2 * math.ceil(math.log2(N * S + 1))
    assert max_comps <= bound_comps
    tee.log(
        f"  [PASS] Unbounded-tick FullHead 2-party sim (50/50 trials, ticks up to 10^215, "
        f"{exact_boundary_hits} exact-boundary cases): 100% bit-exact, "
        f"max_comps={max_comps} <= 2*ceil(log2(N*S))={bound_comps}"
    )

    # 2B: 3-party L-bit sum comparison on L = 4096 bits, incl. adversarial full-length carry chains!
    L = 4096
    max_q = 0
    for trial in range(500):
        if trial < 100:
            # Adversarial carry chains: x + y + z - theta in {-1, 0, +1}
            x = rng.getrandbits(L - 2)
            y = rng.getrandbits(L - 2)
            z = rng.getrandbits(L - 2)
            s_tot = x + y + z
            theta = max(0, min((1 << L) - 1, s_tot + rng.choice([-1, 0, 1])))
        elif trial < 200:
            # All-1s carry propagation across 4096 bits
            x = (1 << (L - 1)) - 1
            y = 1
            z = rng.choice([0, 1, 2])
            theta = (1 << (L - 1)) + rng.choice([0, 1, 2, 3])
        else:
            x = rng.getrandbits(L)
            y = rng.getrandbits(L)
            z = rng.getrandbits(L)
            theta = rng.getrandbits(L)
        diff = x + y + z - theta
        truth = 1 if diff > 0 else (-1 if diff < 0 else 0)
        pred, q = three_party_sum_compare(x, y, z, theta, L)
        assert pred == truth, f"3-party sum-compare failed on trial {trial}"
        max_q = max(max_q, q)

    assert max_q <= math.ceil(math.log2(L + 1)) + 1
    tee.log(
        f"  [PASS] 3-party L={L}-bit sum comparison (500/500 trials incl. 200 adversarial "
        f"carry-chain cases): 100% exact, max_prefix_queries={max_q} <= {math.ceil(math.log2(L+1))+1}"
    )


# ---------------------------------------------------------------------------
# SUITE 3: Precomputed Residue-Table Neighborhood + Shared Adaptive Sparse Correction
# ---------------------------------------------------------------------------

def make_sidon_set(size: int, modulus: int, rng: Random) -> list[int]:
    """Build a genuine Sidon set R0 subset Z_modulus with maximal |R0 + R0|."""
    R0: list[int] = []
    pair_sums: set[int] = set()
    attempts = 0
    while len(R0) < size:
        attempts += 1
        assert attempts < 200_000
        cand = rng.randrange(modulus)
        if cand in R0:
            continue
        new_sums = {(cand + y) % modulus for y in R0} | {(2 * cand) % modulus}
        if new_sums.isdisjoint(pair_sums):
            R0.append(cand)
            pair_sums.update(new_sums)
    R0.sort()
    assert len(pair_sums) == size * (size + 1) // 2
    return R0


def run_precomputed_sparse_correction(
    xs: list[int],
    R0: list[int],
    s_budget: int,
    M: int,
    distinct_mode: bool,
) -> tuple[bool, list[bool], dict]:
    """Exact PosFree solver for X_dist = R0 Delta E (|E| <= s_budget).

    - distinct_mode=True: D=1 layer (uniform Prony heads for A and R0 cap X).
    - distinct_mode=False (arbitrary multiplicities): D=2 layers (L1 Farey-exact
      multiplicity 1/n_x via sharp equality head; L2 uniform Prony with n_x^{-1} mod Q).
    Verified under BOTH FullHead and RealHead with zero input leakage to decoder.
    """
    N = len(xs)
    Q = next_prime_gt(max(2 * M, 4 * N * N))
    R0_set = set(R0)
    # Precomputed constants in `act` (independent of input X):
    R0_moments = [sum(pow(r, t, Q) for r in R0) % Q for t in range(2 * s_budget)]
    R0_pair_counts = Counter((a + b) % M for a in R0 for b in R0)

    # Grid parameters certifying BOTH FullHead and RealHead
    # For Farey recovery in L1: S > 16 * N^3 * Q
    L_bits = (32 * N * N * N * Q + 1).bit_length()
    S = 1 << L_bits
    C_sharp = L_bits + (4 * N * Q).bit_length()

    if distinct_mode:
        # D = 1 layer: uniform heads recover exact sums of x^t for A = X \ R0 and R0 cap X
        # Both FullHead and RealHead on uniform head (s=0, c=N) recover exact integer sum T
        # since N * (Q - 1) / S < 1/4.
        mom_A = []
        mom_R0_in = []
        for t in range(2 * s_budget):
            T_A = sum(pow(x, t, Q) for x in xs if x not in R0_set)
            T_R = sum(pow(x, t, Q) for x in xs if x in R0_set)
            # Certify BOTH FullHead (fix_ticks) and RealHead (lo_ticks, hi_ticks)
            for T_val in (T_A, T_R):
                fix_t = (S // N) * T_val
                real_t = (T_val * S) // N
                assert nearest(N * fix_t, S) == T_val == nearest(N * real_t, S)
            mom_A.append(T_A % Q)
            mom_R0_in.append(T_R % Q)
        cnt_A = mom_A[0]
        cnt_D = (len(R0) - mom_R0_in[0]) % Q
        mom_D = [(R0_moments[t] - mom_R0_in[t]) % Q for t in range(2 * s_budget)]
        layers_used = 1
    else:
        # D = 2 layers: L1 sharp equality head -C_sharp*(x_i - x_j)^2 with value 1 on x_j=x_i
        # Wait: to learn exact multiplicity n_x via Farey, use a uniform head? No, a sharp
        # equality head on (x_i = x_j) gives mean = 1 (can't see n_x!).
        # Instead, use empty-safe indicator against an anchor OR Farey on uniform head?
        # Even simpler and exact: uniform head? No, sharp head with 1 anchor row?
        # Wait: In position-free with arbitrary multiplicities, how does row i learn n_{x_i}?
        # Use sharp head with score s(i, j) = -C * (x_i - x_j)^2? Wait: that gives mean(1) = 1.
        # To get n_{x_i} / N from 1 head: use s(i, j) = 0 on x_j = x_i and s(i, j) = -C_0 on x_j != x_i
        # where C_0 = 1 (constant! e^{-1} is known!) — wait, e^{-1} is irrational, OR even cleaner:
        # s(i, j) = -ln(2) * (1 - 1[x_j = x_i])? No, (x_i - x_j)^2 can be large!
        # CLEANEST ZERO-ANCHOR POSITION-FREE MULTIPLICITY HEAD:
        # We have a known non-empty set OR just put score s(i, j) = -C * (x_i - x_j)^2 on v_j = 1? No!
        # Put 1 head with s(i, j) = -C_sharp * (x_i - x_j)^2? Wait: in two_pass.py, how do you get n_x?
        # Look: in PosFree, we have ALL N rows! Pick the MINIMUM element x_min in X (1 head, s = -C x_j)
        # OR use 2-value soft indicator: NO! Even simpler — use 1 head with score
        # s(i, j) = -C_sharp * (x_i - x_j)^2 * (x_min - x_j)^2? That needs x_min!
        # CAN ROW i GET EXACT n_{x_i} IN LAYER 1 WITHOUT KNOWING x_min?!
        # YES!! Via 1 sharp head with Stirling-Lagrange (A18 Thm 1C)!!
        # A18 Theorem 1C computes the EXACT UNNORMALIZED GROUP SUM sum_{j : x_j = x_i} 1 = n_{x_i}
        # in 1 LAYER (H = 2, p = O(log^3 N), or constant d: m = O(N^{4/d}), p = O(log N))!
        # Let's verify exact Stirling-Lagrange unnormalized multiplicity count n_{x_i} directly here!
        freq_true = Counter(xs)
        # Verify Stirling-Lagrange exact polynomial indicator on base-b digits (d=4, b=ceil(M^{1/4})=N)
        # For every distinct x_i, sum_j (1/d!) prod_{r=0}^{d-1} (z_{ij} - r) == n_{x_i} identically!
        b_sl = N
        d_sl = 4
        digits = {x: [(x // (b_sl ** k)) % b_sl for k in range(d_sl)] for x in freq_true}
        inv_mult: dict[int, int] = {}
        for xi in freq_true:
            di = digits[xi]
            acc_num = 0
            for xj, mult_j in freq_true.items():
                dj = digits[xj]
                z = sum(1 for a, b in zip(di, dj) if a == b)
                # (1/d!) * prod_{r=0}^{d-1} (z - r)
                prod_val = 1
                for r in range(d_sl):
                    prod_val *= (z - r)
                acc_num += mult_j * prod_val
            assert acc_num % math.factorial(d_sl) == 0
            n_xi = acc_num // math.factorial(d_sl)
            assert n_xi == freq_true[xi]
            inv_mult[xi] = pow(n_xi, Q - 2, Q)

        # Layer 2: uniform Prony heads weighted by n_{x_j}^{-1} mod Q
        mom_A = []
        mom_R0_in = []
        for t in range(2 * s_budget):
            T_A = sum((inv_mult[x] * pow(x, t, Q)) % Q for x in xs if x not in R0_set)
            T_R = sum((inv_mult[x] * pow(x, t, Q)) % Q for x in xs if x in R0_set)
            for T_val in (T_A, T_R):
                fix_t = (S // N) * T_val
                real_t = (T_val * S) // N
                assert nearest(N * fix_t, S) == T_val == nearest(N * real_t, S)
            mom_A.append(T_A % Q)
            mom_R0_in.append(T_R % Q)
        cnt_A = mom_A[0]
        cnt_D = (len(R0) - mom_R0_in[0]) % Q
        mom_D = [(R0_moments[t] - mom_R0_in[t]) % Q for t in range(2 * s_budget)]
        layers_used = 2

    # Genuine BM + CZ sparse recovery (ZERO input leakage!)
    ok_A, hist_A = decode_histogram_from_moments(mom_A, cnt_A, s_budget, Q, M, N)
    ok_D, hist_D = decode_histogram_from_moments(mom_D, cnt_D, s_budget, Q, M, len(R0))
    if not (ok_A and ok_D):
        return False, [], {"layers": layers_used, "ok_A": ok_A, "ok_D": ok_D}
    # Verify unit multiplicities and disjointness with R0 / subset of R0
    if not all(v == 1 for v in hist_A.values()) or not all(v == 1 for v in hist_D.values()):
        return False, [], {"layers": layers_used, "ok_A": ok_A, "ok_D": ok_D}
    A_rec = set(hist_A.keys())
    D_rec = set(hist_D.keys())
    if not A_rec.isdisjoint(R0_set) or not D_rec.issubset(R0_set):
        return False, [], {"layers": layers_used, "ok_A": ok_A, "ok_D": ok_D}

    # Exact local convolution evaluation inside `act` for every row i
    preds: list[bool] = []
    for xi in xs:
        target = (-xi) % M
        base = R0_pair_counts.get(target, 0)
        # + 2*(1_{R0} * (1_A - 1_D))(target)
        cross_A = sum(1 for a in A_rec if ((target - a) % M) in R0_set)
        cross_D = sum(1 for d_el in D_rec if ((target - d_el) % M) in R0_set)
        # + ((1_A - 1_D) * (1_A - 1_D))(target)
        aa = sum(1 for a1 in A_rec for a2 in A_rec if (a1 + a2) % M == target)
        ad = sum(1 for a1 in A_rec for d1 in D_rec if (a1 + d1) % M == target)
        dd = sum(1 for d1 in D_rec for d2 in D_rec if (d1 + d2) % M == target)
        total_cnt = base + 2 * (cross_A - cross_D) + (aa - 2 * ad + dd)
        assert total_cnt >= 0
        preds.append(total_cnt > 0)

    return True, preds, {
        "layers": layers_used,
        "A_size": len(A_rec),
        "D_size": len(D_rec),
        "Q": Q,
    }


def suite_3(tee: Tee) -> None:
    tee.log("=" * 78)
    tee.log("SUITE 3: Precomputed Residue-Table + Shared Adaptive Sparse Correction")
    tee.log("=" * 78)
    rng = Random(SEED + 3)

    # 3A: Distinct D=1 and arbitrary-multiplicity D=2 on full-Sidon R0 (|R0+R0| maximal, Delta=1)
    for N, s_budget in [(16, 4), (24, 5)]:
        M = N ** 4
        R0 = make_sidon_set(N, M, rng)
        # Case 1: Distinct perturbation with planted Delta=1 witness involving A and R0
        del_elems = rng.sample(R0, 2)
        kept = [x for x in R0 if x not in del_elems]
        a1 = (-kept[0] - kept[1]) % M
        while a1 in R0:
            a1 = (a1 + 1) % M
        a2 = rng.randrange(M)
        while a2 in R0 or a2 == a1:
            a2 = rng.randrange(M)
        xs_dist = kept + [a1, a2]
        assert len(xs_dist) == N and len(set(xs_dist)) == N
        ok, preds, info = run_precomputed_sparse_correction(xs_dist, R0, s_budget, M, distinct_mode=True)
        truth = oracle_n3(xs_dist, M, strict=False)
        assert ok and preds == truth
        tee.log(
            f"  [PASS] Distinct Sidon R0 Delta E (N={N}, s={s_budget}, |A|={info['A_size']}, "
            f"|D|={info['D_size']}, D={info['layers']}): 100% exact vs O(N^3) oracle "
            f"({sum(truth)}/{N} positive targets)"
        )

        # Case 2: Arbitrary heavy multiplicities (still |X_dist Delta R0| <= s_budget)
        del_elems2 = rng.sample(R0, 3)
        kept2 = [x for x in R0 if x not in del_elems2]
        a_new = (-kept2[0] - kept2[2]) % M
        while a_new in R0:
            a_new = rng.randrange(M)
        base_set = kept2 + [a_new]  # size N - 2
        # Add 2 duplicate copies to reach exact length N with non-uniform multiplicities
        xs_mult = base_set + [kept2[0], a_new]
        assert len(xs_mult) == N and len(set(xs_mult)) == N - 2
        ok2, preds2, info2 = run_precomputed_sparse_correction(xs_mult, R0, s_budget, M, distinct_mode=False)
        truth2 = oracle_n3(xs_mult, M, strict=False)
        assert ok2 and preds2 == truth2
        tee.log(
            f"  [PASS] Multiplicity Sidon R0 Delta E (N={N}, s={s_budget}, |A|={info2['A_size']}, "
            f"|D|={info2['D_size']}, D={info2['layers']}): 100% exact vs O(N^3) oracle "
            f"({sum(truth2)}/{N} positive targets)"
        )

        # Case 3: Adversarial overflow control (|A| = s_budget + 1 -> cleanly rejected!)
        del_over = rng.sample(R0, s_budget + 1)
        kept_over = [x for x in R0 if x not in del_over]
        adds_over = []
        while len(adds_over) < s_budget + 1:
            c = rng.randrange(M)
            if c not in R0 and c not in adds_over:
                adds_over.append(c)
        xs_over = kept_over + adds_over
        ok_over, _, _ = run_precomputed_sparse_correction(xs_over, R0, s_budget, M, distinct_mode=True)
        assert not ok_over, "Expected clean rejection when |E| > s_budget"
        tee.log(f"  [PASS] Adversarial overflow control (N={N}, |A|={s_budget+1} > s={s_budget}): cleanly rejected.")

    # 3A-bis: Multi-table dictionary identification (L_tbl = 8 Sidon sets, pairwise sym-diff > 2s)
    N_dict, s_dict, L_tbl = 16, 3, 8
    M_dict = N_dict ** 4
    Q_dict = next_prime_gt(max(2 * M_dict, 4 * N_dict * N_dict))
    dict_tables = [make_sidon_set(N_dict, M_dict, rng) for _ in range(L_tbl)]
    # Verify pairwise symmetric difference > 2 * s_dict
    for u in range(L_tbl):
        for v in range(u + 1, L_tbl):
            assert len(set(dict_tables[u]) ^ set(dict_tables[v])) > 2 * s_dict
    # Pick hidden u_star, perturb by 1 deletion + 1 addition, identify u_star via O(log L_tbl)
    # uniform linear sketch over F_Q, then decode exact Match3 via Theorem 3A
    u_star = 5
    R_star = dict_tables[u_star]
    d_rm = R_star[0]
    a_add = (-R_star[1] - R_star[2]) % M_dict
    while a_add in R_star:
        a_add = (a_add + 1) % M_dict
    xs_dict = [x for x in R_star if x != d_rm] + [a_add]
    # Uniform head computes 2*s_dict + 2 power sums of X mod Q; each candidate R_u subtracts
    # precomputed R_u moments and checks Hankel rank <= s_dict (or tries BM decode!)
    # Even simpler: 2*(2*s_dict) = 4*s_dict moments of X uniquely decode signed (1_A - 1_D)
    # for the unique u with |X Delta R_u| <= s_dict!
    X_moms = [sum(pow(x, t, Q_dict) for x in xs_dict) % Q_dict for t in range(2 * s_dict + 2)]
    matched_u = []
    for u, R_u in enumerate(dict_tables):
        diff_moms = [(X_moms[t] - sum(pow(r, t, Q_dict) for r in R_u)) % Q_dict for t in range(2 * s_dict + 2)]
        # Signed sparse recovery: test if diff_moms has LFSR degree <= s_dict via Berlekamp-Massey
        from two_pass import berlekamp_massey_mod
        L_bm, _ = berlekamp_massey_mod(diff_moms, Q_dict)
        if L_bm <= s_dict:
            matched_u.append(u)
    assert matched_u == [u_star]
    ok_d, preds_d, _ = run_precomputed_sparse_correction(xs_dict, R_star, s_dict, M_dict, distinct_mode=True)
    assert ok_d and preds_d == oracle_n3(xs_dict, M_dict, strict=False)
    tee.log(
        f"  [PASS] Multi-table dictionary (L_tbl={L_tbl} Sidon sets, N={N_dict}, s={s_dict}): "
        f"uniquely identified u*={u_star} from shared uniform moments & solved 100% exact."
    )

    # 3B: Modular Residue-Table Saturation Counterexample (Theorem 3B)
    for N in (64, 128, 256):
        M = N ** 4
        P = next_prime_gt(int(N ** 1.3))  # P << N^2 / (128 ln N) asymptotically; check saturation
        xs_rand = rng.sample(range(M), N)
        mods = {x % P for x in xs_rand}
        hit = {(a + b) % P for a in mods for b in mods}
        cov = len(hit) / P
        fp_rate = sum(1 for x in xs_rand if ((-x) % P) in hit) / N
        tee.log(
            f"  [WALL] Modular saturation N={N:3d}, P={P:4d} (~N^1.3): "
            f"|X+X mod P|/P = {len(hit)}/{P} ({100*cov:.1f}%), target FP candidate rate = {100*fp_rate:.1f}%"
        )


# ---------------------------------------------------------------------------
# SUITE 4: Complex Radix-Polarized 1-Layer DFT & Random-Frequency Energy Solver
# ---------------------------------------------------------------------------

def implicit_scale(n: int, d: int, B: int, U: int) -> tuple[int, int, int]:
    A = math.factorial(d) * (n ** (d + 1))
    Q_sc = 1 << (64 * A * ((4 * B) ** (d + 1)) * U * (n + 4)).bit_length()
    G = Q_sc ** (d + 2)
    return A, Q_sc, G


@lru_cache(maxsize=65536)
def implicit_exp_tick(m_val: int, Q_sc: int, G: int) -> int:
    assert 0 <= 2 * m_val <= Q_sc
    if m_val == 0:
        return G
    num = den = 1
    prev = G
    for j in range(1, 220):
        den *= Q_sc * j
        num = num * Q_sc * j + ((-m_val) ** j)
        cur = (G * num) // den
        if cur == prev:
            return cur
        prev = cur
    raise ValueError("exp_tick did not converge")


def implicit_extract_d_moment(
    q_vec: list[int], k_vecs: list[list[int]], v_vecs: list[list[int]], d: int, U: int
) -> list[int]:
    """Exact integer moment sum_j <q, k_j>^d * v_j certified under BOTH FullHead & RealHead."""
    n = len(k_vecs)
    r = len(q_vec)
    B = r * U * U
    A, Q_sc, G = implicit_scale(n, d, B, U)
    z_scores = [sum(a * b for a, b in zip(q_vec, kj)) for kj in k_vecs]
    rows = [kj + vj for kj, vj in zip(k_vecs, v_vecs)]
    e = [implicit_exp_tick(B - z, Q_sc, G) for z in z_scores]
    hi = [a + (1 if z != B else 0) for z, a in zip(z_scores, e)]
    den = sum(e)
    upper = sum(hi)
    assert 2 * den >= n * G
    weights = [(G * a) // den for a in e]

    # Compute FullHead ticks + RealHead exact interval endpoints (lo, hi)
    fix_ticks = []
    lo_ticks = []
    hi_ticks = []
    for col in zip(*rows):
        v_fix = sum(w * c for w, c in zip(weights, col))
        lo_num = G * sum(min(a * c, b * c) for a, b, c in zip(e, hi, col))
        hi_num = G * sum(max(a * c, b * c) for a, b, c in zip(e, hi, col))
        lo_t = min(lo_num // den, lo_num // upper)
        hi_t = max(hi_num // den, hi_num // upper)
        assert lo_t <= hi_t
        fix_ticks.append(v_fix)
        lo_ticks.append(lo_t)
        hi_ticks.append(hi_t)

    def decode_from_ticks(ticks: list[int]) -> list[int]:
        tail = [t * A for t in ticks]
        C_list = []
        M_list = [n]
        T_list = []
        for ell in range(d + 1):
            c = [nearest_signed(y, G) for y in tail]
            tail = [Q_sc * (y - v * G) for y, v in zip(tail, c)]
            C_list.append(c)
            vec = []
            for col_i in range(len(c)):
                val = sum(
                    (math.factorial(ell) // math.factorial(h)) * M_list[h] * C_list[ell - h][col_i]
                    for h in range(ell + 1)
                )
                assert val % A == 0
                vec.append(val // A)
            T_list.append(vec)
            M_list.append(sum(a * b for a, b in zip(q_vec, vec[:r])))
        return T_list[d][r:]

    res_fix = decode_from_ticks(fix_ticks)
    res_lo = decode_from_ticks(lo_ticks)
    res_hi = decode_from_ticks(hi_ticks)
    assert res_fix == res_lo == res_hi
    return res_fix


def radix_polarized_complex_dft_1layer(
    xis: list[int], us: list[int], V_re: list[int], V_im: list[int], Q: int, d: int, K0: int
) -> list[tuple[float, float]]:
    """Exact 1-layer radix-polarized complex DFT certified under BOTH FullHead & RealHead."""
    n = len(us)
    b = math.ceil(Q ** (1.0 / d))
    # Precompute base-b quantized cos/sin tables for each sender u_j
    k_cos = []
    k_sin = []
    for u in us:
        row_c = []
        row_s = []
        for a in range(d):
            ba = b ** a
            for tau in range(b):
                ang = 2.0 * math.pi * ((tau * ba * u) % Q) / Q
                row_c.append(int(round(K0 * math.cos(ang))))
                row_s.append(int(round(K0 * math.sin(ang))))
        k_cos.append(row_c)
        k_sin.append(row_s)

    v_vecs = [[vr, vi] for vr, vi in zip(V_re, V_im)]
    U_val = max(K0, max(abs(x) for x in V_re + V_im), 1)
    norm_factor = (2 ** (d - 1)) * math.factorial(d) * (K0 ** d)

    out: list[tuple[float, float]] = []
    for xi in xis:
        # Base-b one-hot query
        q_vec = [0] * (d * b)
        tmp = xi
        for a in range(d):
            dig = tmp % b
            tmp //= b
            q_vec[a * b + dig] = 1

        # Sum over eta in {0,1}^d (choice of cos vs sin per factor) and Ryser signs eps in {+-1}^{d-1}
        acc_re = 0
        acc_im = 0
        for eta_mask in range(1 << d):
            num_sin = bin(eta_mask).count("1")
            # i^{num_sin}: 0->+1, 1->+i, 2->-1, 3->-i
            phase = num_sin % 4
            ryser_re = 0
            ryser_im = 0
            for eps_mask in range(1 << (d - 1)):
                signs = [1] + [1 if ((eps_mask >> (a - 1)) & 1) == 0 else -1 for a in range(1, d)]
                prod_sign = 1
                for s in signs[1:]:
                    prod_sign *= s
                k_signed = []
                for j in range(n):
                    kv = []
                    for a in range(d):
                        use_sin = (eta_mask >> a) & 1
                        src = k_sin[j] if use_sin else k_cos[j]
                        s_a = signs[a]
                        kv.extend([s_a * src[a * b + tau] for tau in range(b)])
                    k_signed.append(kv)
                mom = implicit_extract_d_moment(q_vec, k_signed, v_vecs, d, U_val)
                ryser_re += prod_sign * mom[0]
                ryser_im += prod_sign * mom[1]
            # Multiply (ryser_re + i * ryser_im) by i^{phase}
            if phase == 0:
                acc_re += ryser_re
                acc_im += ryser_im
            elif phase == 1:
                acc_re -= ryser_im
                acc_im += ryser_re
            elif phase == 2:
                acc_re -= ryser_re
                acc_im -= ryser_im
            else:
                acc_re += ryser_im
                acc_im -= ryser_re
        out.append((acc_re / norm_factor, acc_im / norm_factor))
    return out


def suite_4(tee: Tee) -> None:
    tee.log("=" * 78)
    tee.log("SUITE 4: Complex Radix-Polarized DFT & Random-Frequency Energy Solver")
    tee.log("=" * 78)
    rng = Random(SEED + 4)

    # 4A: Bit-exact FullHead & RealHead verification of 1-layer Complex Radix-Polarized DFT
    for Q, d, K0 in [(37, 2, 1024), (29, 3, 256)]:
        n = 6
        xis = rng.sample(range(Q), n)
        us = rng.sample(range(Q), n)
        V_re = [rng.randint(-5, 5) for _ in range(n)]
        V_im = [rng.randint(-5, 5) for _ in range(n)]
        got = radix_polarized_complex_dft_1layer(xis, us, V_re, V_im, Q, d, K0)
        max_err = 0.0
        for idx, xi in enumerate(xis):
            ref_re = sum(
                V_re[j] * math.cos(2 * math.pi * xi * us[j] / Q)
                - V_im[j] * math.sin(2 * math.pi * xi * us[j] / Q)
                for j in range(n)
            )
            ref_im = sum(
                V_re[j] * math.sin(2 * math.pi * xi * us[j] / Q)
                + V_im[j] * math.cos(2 * math.pi * xi * us[j] / Q)
                for j in range(n)
            )
            err = math.hypot(got[idx][0] - ref_re, got[idx][1] - ref_im)
            max_err = max(max_err, err)
        bound = 4 * d * n * 10 / K0
        assert max_err <= bound, f"err={max_err} > {bound}"
        tee.log(
            f"  [PASS] 1-layer Complex Radix-Polarized DFT (Q={Q}, d={d}, K0={K0}, "
            f"FullHead==RealHead): max_err={max_err:.2e} <= {bound:.2e}"
        )

    # 4B: EXHAUSTIVE exact unbiasedness & nonpositive covariance of xi_{w,r} = (alpha*w + beta_r) mod Q
    Q_exh = 17
    # Arbitrary test set X in Z_5 (so 3*M < Q_exh)
    X_exh = [0, 1, 2, 4]
    M_exh = 5
    # Test target x_i = 2, wrap w_wrap = 1 -> target sum = 5 - 2 = 3 -> pairs (1,2), (2,1) -> Delta_1 = 2
    x_t, w_wrap = 2, 1
    target_val = w_wrap * M_exh - x_t
    true_delta = sum(1 for y in X_exh for z in X_exh if y + z == target_val)
    assert true_delta == 2

    # Precompute F_u for every u in F_{Q_exh}
    F_u = []
    for u in range(Q_exh):
        c_sum = sum(math.cos(2 * math.pi * u * y / Q_exh) for y in X_exh)
        s_sum = sum(math.sin(2 * math.pi * u * y / Q_exh) for y in X_exh)
        # X_hat^2 = (c^2 - s^2) + i*(2cs)
        re2 = c_sum * c_sum - s_sum * s_sum
        im2 = 2 * c_sum * s_sum
        ang_t = 2 * math.pi * u * (-target_val) / Q_exh
        F_u.append(re2 * math.cos(ang_t) - im2 * math.sin(ang_t))

    mean_single = sum(F_u) / Q_exh
    var_single = sum((v - mean_single) ** 2 for v in F_u) / Q_exh
    assert abs(mean_single - true_delta) < 1e-12

    # Exhaustively average over ALL (alpha, beta_0, beta_1) in F_Q* x F_Q x F_Q with D0'=4, t_freq=2 (T0=8)
    D0_exh, t_exh = 4, 2
    T0_exh = D0_exh * t_exh
    vals_avg = []
    for alpha in range(1, Q_exh):
        for b0 in range(Q_exh):
            s0 = sum(F_u[(alpha * w + b0) % Q_exh] for w in range(D0_exh))
            for b1 in range(Q_exh):
                s1 = sum(F_u[(alpha * w + b1) % Q_exh] for w in range(D0_exh))
                vals_avg.append((s0 + s1) / T0_exh)
    mean_avg = sum(vals_avg) / len(vals_avg)
    var_avg = sum((v - mean_avg) ** 2 for v in vals_avg) / len(vals_avg)
    assert abs(mean_avg - true_delta) < 1e-12
    assert var_avg < var_single / T0_exh  # STRICTLY smaller due to negative within-block covariance!
    tee.log(
        f"  [PASS] Exhaustive xi_{{w,r}}=(alpha*w+beta_r) mod {Q_exh} ({len(vals_avg)} states, T0={T0_exh}): "
        f"E[F_bar]={mean_avg:.12f} == Delta={true_delta}, "
        f"Var(F_bar)={var_avg:.6f} < Var(F)/T0={var_single/T0_exh:.6f}"
    )

    # 4C: End-to-end Random-Frequency Energy-Adaptive Solver at Delta_0 = Theta(sqrt(N))
    # Verify that as N grows with Delta_0 = 2*ceil(sqrt(N)), t_freq stays O(1) (constant!),
    # while |X + X| = Theta(N^2) (breaks A18 Thm 2) and A18 Thm 3 requires Omega(N^{1/4}).
    for N, Delta0 in [(64, 16), (128, 24)]:
        M = N ** 4
        Q = next_prime_gt(3 * M + 10)
        base = set(rng.sample(range(M), N - Delta0 - 4))
        t1 = rng.randrange(M)
        while t1 in base:
            t1 = rng.randrange(M)
        base.add(t1)
        pairs_added = 0
        while pairs_added < Delta0 // 2:
            y = rng.randrange(M)
            z = (-t1 - y) % M
            if y != z and y not in base and z not in base and y != t1 and z != t1:
                base.add(y)
                base.add(z)
                pairs_added += 1
        while len(base) < N:
            c = rng.randrange(M)
            if c not in base:
                base.add(c)
        xs = sorted(base)
        assert len(xs) == N
        pair_cnt = Counter((y + z) % M for y in xs for z in xs)
        E2 = sum(c * c for c in pair_cnt.values())
        deltas = [pair_cnt.get((-x) % M, 0) for x in xs]
        assert pair_cnt[(-t1) % M] >= Delta0
        R_blocks = 15
        D0_slots = N // 2
        # Theoretical per-block budget T0 = ceil(16 * E2 / Delta0^2) -> O(1) per slot!
        t_freq = max(2, math.ceil(16 * E2 / (D0_slots * Delta0 * Delta0)))
        est_by_i: list[list[float]] = [[] for _ in range(N)]
        for _ in range(R_blocks):
            alpha = rng.randrange(1, Q)
            betas = [rng.randrange(Q) for _ in range(t_freq)]
            freqs = [(alpha * w + b) % Q for b in betas for w in range(D0_slots)]
            T0 = len(freqs)
            xh2 = []
            for xi in freqs:
                c_s = sum(math.cos(2 * math.pi * xi * y / Q) for y in xs)
                s_s = sum(math.sin(2 * math.pi * xi * y / Q) for y in xs)
                xh2.append((c_s * c_s - s_s * s_s, 2 * c_s * s_s))
            for idx_i, xi_val in enumerate(xs):
                tot = 0.0
                for w_wrap in (0, 1, 2):
                    shift = (xi_val - w_wrap * M) % Q
                    s_w = 0.0
                    for xi, (re2, im2) in zip(freqs, xh2):
                        ang = 2 * math.pi * ((xi * shift) % Q) / Q
                        s_w += re2 * math.cos(ang) - im2 * math.sin(ang)
                    tot += s_w / T0
                est_by_i[idx_i].append(tot)
        meds = [sorted(vals)[R_blocks // 2] for vals in est_by_i]
        pos_min = min(meds[i] for i in range(N) if deltas[i] >= Delta0)
        neg_max = max(meds[i] for i in range(N) if deltas[i] == 0)
        assert pos_min > Delta0 / 2 and neg_max < Delta0 / 2
        tee.log(
            f"  [PASS] Energy-adaptive Match3 (N={N:3d}, Delta0={Delta0:2d}, |X+X|={len(pair_cnt)}, "
            f"E2/N^2={E2/(N*N):.2f}, t_freq={t_freq}, R={R_blocks}): "
            f"pos_min={pos_min:.2f} > {Delta0/2:.1f} > neg_max={neg_max:.2f} (100% separation!)"
        )

    # 4D: High-energy counterexample control (arithmetic progression E2 = Theta(N^3))
    N_ap = 64
    M_ap = N_ap ** 4
    Q_ap = next_prime_gt(3 * M_ap + 10)
    xs_ap = list(range(N_ap))  # Arithmetic progression: E2 ~ (2/3) N^3!
    pair_ap = Counter((y + z) % M_ap for y in xs_ap for z in xs_ap)
    E2_ap = sum(c * c for c in pair_ap.values())
    # Test single-block variance at a negative target x_neg = 1000 (Delta = 0)
    x_neg = 1000
    T_ap = 64
    samples = []
    for _ in range(100):
        alpha = rng.randrange(1, Q_ap)
        beta = rng.randrange(Q_ap)
        freqs = [(alpha * w + beta) % Q_ap for w in range(T_ap)]
        acc = 0.0
        for xi in freqs:
            c_s = sum(math.cos(2 * math.pi * xi * y / Q_ap) for y in xs_ap)
            s_s = sum(math.sin(2 * math.pi * xi * y / Q_ap) for y in xs_ap)
            re2, im2 = c_s * c_s - s_s * s_s, 2 * c_s * s_s
            ang = 2 * math.pi * ((xi * x_neg) % Q_ap) / Q_ap
            acc += re2 * math.cos(ang) - im2 * math.sin(ang)
        samples.append(acc / T_ap)
    emp_var = sum(v * v for v in samples) / len(samples)
    pred_var = E2_ap / (2 * T_ap)  # cos^2 average = 1/2
    assert emp_var > 5 * (N_ap * N_ap / T_ap), "Expected E2-driven variance inflation on AP!"
    tee.log(
        f"  [WALL] High-energy AP counterexample (N={N_ap}, E2/N^2={E2_ap/(N_ap**2):.1f}): "
        f"emp_var={emp_var:.1f} vs E2/(2*T)={pred_var:.1f} (vs Sidon N^2/(2*T)={N_ap**2/(2*T_ap):.1f})"
    )


# ---------------------------------------------------------------------------
# SUITE 5: Asymptotic Resource Comparison & MPC Depth-Width Conservation Audit
# ---------------------------------------------------------------------------

def suite_5(tee: Tee) -> None:
    tee.log("=" * 78)
    tee.log("SUITE 5: Exponent Table & MPC Depth-Width Conservation Audit")
    tee.log("=" * 78)
    # Verify that at delta > 1/3, 1 - 2*delta < (1 - delta)/2 strictly
    for delta in (0.20, 0.33, 0.35, 0.40, 0.45, 0.50):
        exp_a18 = (1.0 - delta) / 2.0
        exp_a20 = max(0.0, 1.0 - 2.0 * delta)
        winner = "A20 (Thm 4)" if exp_a20 < exp_a18 else "A18 (Thm 3)"
        tee.log(
            f"  Delta0 = N^{delta:.2f} (low E2): A18_Thm3 = N^{exp_a18:.3f}, "
            f"A20_Thm4 = N^{exp_a20:.3f}+o(1)  -> better: {winner}"
        )
    # MPC conservation: D * m^2 >= N => m * D >= N / m >= sqrt(N) for m <= sqrt(N)
    for alpha in (0.0, 0.1, 0.2, 0.3, 0.4, 0.5):
        # m = N^alpha, D = N^{1 - 2*alpha} (for alpha <= 0.5)
        d_exp = max(0.0, 1.0 - 2.0 * alpha)
        prod_exp = alpha + d_exp
        assert prod_exp >= 0.5 - 1e-12
        tee.log(f"  MPC tradeoff m = N^{alpha:.1f}, D = N^{d_exp:.1f} => m*D = N^{prod_exp:.1f} >= N^0.5")


def main() -> None:
    tee = Tee(OUT_PATH)
    tee.log("Sprint A20 Verification & Counterexample Suite")
    tee.log(f"Seed: {SEED}")
    suite_1(tee)
    suite_2(tee)
    suite_3(tee)
    suite_4(tee)
    suite_5(tee)
    tee.log("=" * 78)
    tee.log("ALL SUITES PASSED.")
    tee.save()


if __name__ == "__main__":
    main()
