#!/usr/bin/env python3
"""Independent numerical verification and bug-finding for the 2-layer star-attention
algorithm on MultiTarget.Signed.seq tokens.

Standard-library-only script. Creates only sprint/MultiTarget/star_results.txt.

Checks:
1. Exact re-implementation of Signed.seq (from SignedInputs.lean & BatchTags.lean)
   with n = r^2 (r >= 2), L + 1 = n^2, d = 0, N = 3*n^2, M = N^4.
   Verifies Signed.legal (0 < seq u < M) and 48*n^3 < M.
2. Position-free decoding of every token purely from its integer value in Signed.seq.
3. Exact Match3 oracle on Signed.seq (both strict=False and strict=True):
   - Cross-checked against raw O(N^3) brute-force triple enumeration on r=2 and r=3.
   - Checked at all n^2 query tokens against Boolean matrix product (X_S * Y_S)[i][j].
   - Also checked at all 2*n^2 X/Y/filler rows (active X accepts iff row k of Y nonempty;
     active Y accepts iff col k of X nonempty; filler 20*n^3 never accepts; strict == nonstrict).
4. Proposed 2-layer algorithm (lambda = 16*bit_length(N), p = 8*bit_length(N)):
   - Fixed-grid quantization: floor(x * 2^p) / 2^p computed with high-precision Decimal.
   - Model A (LITERAL Layer 1: non-X/Y tokens have integer id = 0 -> score -lambda*(q-0)^2,
     explicit dim-3 dot product; Layer 2 sink-free head):
     Demonstrates confirmed structural BUG whenever an empty block has an active token
     at distance <= q (both d_min < q and d_min == q tie), with minimal counterexamples
     for r = 2, 3, 4, plus verification that it passes when every block is nonempty.
   - Model B (FIXED Layer 1: non-X/Y tokens use zero key vector K=(0,0,0) in dim 3 -> score 0;
     Layer 2 Variant 2B sink-free head: non-workers score 0 value 1, workers value 0,
     threshold < 1 - 1/(2N)):
     Explicit dim-3 and dim-(4+2r) dot-product verification on r = 2, 3, 4 across sparse,
     adversarial, repeated, and random instances (both exact and 2^-p quantized).
   - Model C (FIXED Layer 1 + Layer 2 Variant 2A designated single reference row):
     Verified on r = 2, 3, 4 when an external/positional unique reference row is supplied,
     while documenting why Signed.seq has no guaranteed unique non-worker token without positions.
   - Larger r = 5, 6, 8 (n = 25, 36, 64; N = 1875, 3888, 12288):
     Exact key-grouped Decimal simulation (first verified bit-for-bit identical to explicit
     N x N dot products on r = 2, 3, 4).
5. Reports all constants, observed margins vs theoretical bounds, and clear limitations.
"""

from __future__ import annotations

import decimal
import math
import random
import sys
import time
from collections import Counter
from decimal import Decimal
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

Edge = Tuple[int, int]
OptEdge = Optional[Edge]


# ---------------------------------------------------------------------------
# 1. Signed.seq & BatchTags encoding + position-free token decoding
# ---------------------------------------------------------------------------

def pack(n: int, a: int, b: int, c: int) -> int:
    return n * (n * a + b) + c


def low(n: int, x1: int, x2: int) -> int:
    return 2 * (n ** 3) + pack(n, x1, 0, x2)


def high(n: int, y1: int, y2: int) -> int:
    return 6 * (n ** 3) + pack(n, 0, y2, n - 1 - y1)


def want(n: int, z1: int, z2: int) -> int:
    return 8 * (n ** 3) + pack(n, z2, z1, n - 1)


def build_signed_seq(
    n: int, X_list: Sequence[OptEdge], Y_list: Sequence[OptEdge]
) -> Tuple[List[int], Dict[Edge, int], int, int]:
    """Build MultiTarget.Signed.seq for d = 0, L + 1 = n^2.

    Order of rows:
      [0 .. n^2 - 1]          : X_list slots
      [n^2 .. 2*n^2 - 1]      : Y_list slots
      [2*n^2 .. 3*n^2 - 1]    : query slots z = (j, i) for j in [n], i in [n]
    """
    n2 = n * n
    assert len(X_list) == n2 and len(Y_list) == n2
    N = 3 * n2
    M = N ** 4
    assert 48 * (n ** 3) < M, f"Modulus bound violated at n={n}"
    filler = 20 * (n ** 3)

    seq: List[int] = []
    for e in X_list:
        seq.append(filler if e is None else low(n, e[0], e[1]))
    for e in Y_list:
        seq.append(filler if e is None else high(n, e[0], e[1]))

    q_idx: Dict[Edge, int] = {}
    for j in range(n):
        for i in range(n):
            q_idx[(j, i)] = len(seq)
            seq.append(M - want(n, j, i))

    # Signed.legal: 0 < seq[u] < M for all u
    for u, val in enumerate(seq):
        if not (0 < val < M):
            raise AssertionError(f"Signed.legal failed at row {u}: val={val}, M={M}")

    return seq, q_idx, N, M


def decode_token(n: int, M: int, val: int) -> Tuple[str, Optional[Edge]]:
    """Position-free decoding purely from a token's integer value in Signed.seq."""
    n3 = n ** 3
    if 2 * n3 <= val < 3 * n3:
        p = val - 2 * n3
        x1 = p // (n * n)
        mid = (p // n) % n
        x2 = p % n
        assert mid == 0 and low(n, x1, x2) == val
        return ("X", (x1, x2))
    if 6 * n3 <= val < 7 * n3:
        p = val - 6 * n3
        top = p // (n * n)
        y2 = p // n
        y1 = (n - 1) - (p % n)
        assert top == 0 and high(n, y1, y2) == val
        return ("Y", (y1, y2))
    if val == 20 * n3:
        return ("F", None)
    if M - 9 * n3 < val <= M - 8 * n3:
        p = (M - val) - 8 * n3
        i = p // (n * n)
        j = (p // n) % n
        last = p % n
        assert last == n - 1 and M - want(n, j, i) == val
        return ("Q", (j, i))
    raise AssertionError(f"Unrecognized Signed.seq token value {val} for n={n}, M={M}")


# ---------------------------------------------------------------------------
# 2. Exact Match3 & Boolean product oracles
# ---------------------------------------------------------------------------

def boolean_product_from_lists(
    n: int, X_list: Sequence[OptEdge], Y_list: Sequence[OptEdge]
) -> Tuple[List[List[int]], set, set]:
    """Return Boolean product P[i][j] = exists k: (i,k) in S_X and (k,j) in S_Y."""
    SX = {e for e in X_list if e is not None}
    SY = {e for e in Y_list if e is not None}
    X_by_k: List[List[int]] = [[] for _ in range(n)]
    Y_by_k: List[List[int]] = [[] for _ in range(n)]
    for i, k in SX:
        X_by_k[k].append(i)
    for k, j in SY:
        Y_by_k[k].append(j)
    P = [[0] * n for _ in range(n)]
    for k in range(n):
        for i in X_by_k[k]:
            row = P[i]
            for j in Y_by_k[k]:
                row[j] = 1
    return P, SX, SY


def match3_fast_all_rows(seq: Sequence[int], M: int) -> Tuple[List[int], List[int]]:
    """Exact Match3 ordered-pair counts for EVERY row t in seq:
    returns (nonstrict_counts, strict_counts) in O(N * distinct_values) time.

    nonstrict: |{(u, v) : (seq[t] + seq[u] + seq[v]) % M == 0}|
    strict:    |{(u, v) : u != t, v != t, u != v, (seq[t] + seq[u] + seq[v]) % M == 0}|
    """
    freq = Counter(seq)
    uniq = list(freq.items())
    # Cache per unique value of seq[t]
    cache_ns: Dict[int, int] = {}
    cache_st: Dict[int, int] = {}
    for wt in freq:
        ns = 0
        st = 0
        for wu, cu in uniq:
            need = (-wt - wu) % M
            cv = freq.get(need, 0)
            if cv == 0:
                continue
            ns += cu * cv
            # Compute strict pairs among indices with values (wu, need) avoiding t and u == v:
            # Available counts after excluding the single index t:
            cu_eff = cu - (1 if wu == wt else 0)
            cv_eff = cv - (1 if need == wt else 0)
            if wu == need:
                st += cu_eff * (cu_eff - 1)
            else:
                st += cu_eff * cv_eff
        cache_ns[wt] = ns
        cache_st[wt] = st

    return [cache_ns[w] for w in seq], [cache_st[w] for w in seq]


def match3_bruteforce_all_rows(seq: Sequence[int], M: int) -> Tuple[List[int], List[int]]:
    """Raw O(N^3) brute-force Match3 oracle for cross-checking match3_fast_all_rows."""
    N = len(seq)
    ns_list = [0] * N
    st_list = [0] * N
    for t in range(N):
        wt = seq[t]
        ns = 0
        st = 0
        for u in range(N):
            wtu = wt + seq[u]
            for v in range(N):
                if (wtu + seq[v]) % M == 0:
                    ns += 1
                    if u != t and v != t and u != v:
                        st += 1
        ns_list[t] = ns
        st_list[t] = st
    return ns_list, st_list


def match3_selected_rows(
    seq: Sequence[int], M: int, row_indices: Sequence[int]
) -> Tuple[Dict[int, int], Dict[int, int]]:
    """Exact Match3 ordered-pair counts for a selected list of row indices."""
    freq = Counter(seq)
    uniq = list(freq.items())
    ns_map: Dict[int, int] = {}
    st_map: Dict[int, int] = {}
    cache: Dict[int, Tuple[int, int]] = {}
    for idx in row_indices:
        wt = seq[idx]
        hit = cache.get(wt)
        if hit is None:
            ns = 0
            st = 0
            for wu, cu in uniq:
                need = (-wt - wu) % M
                cv = freq.get(need, 0)
                if cv == 0:
                    continue
                ns += cu * cv
                cu_eff = cu - (1 if wu == wt else 0)
                cv_eff = cv - (1 if need == wt else 0)
                if wu == need:
                    st += cu_eff * (cu_eff - 1)
                else:
                    st += cu_eff * cv_eff
            hit = (ns, st)
            cache[wt] = hit
        ns_map[idx], st_map[idx] = hit
    return ns_map, st_map


def verify_match3_and_product(
    n: int,
    X_list: Sequence[OptEdge],
    Y_list: Sequence[OptEdge],
    seq: Sequence[int],
    q_idx: Dict[Edge, int],
    M: int,
    check_all_rows: bool = True,
    cross_check_bruteforce: bool = False,
    sample_match3_limit: Optional[int] = None,
) -> Tuple[List[List[int]], Dict[str, int]]:
    """Verify Match3 (strict and nonstrict) on query rows and optionally X/Y/filler rows.

    When sample_match3_limit is None, checks Match3 exhaustively on every query row
    (and every X/Y/filler row if check_all_rows is True).
    When sample_match3_limit is set (for large r >= 6), checks exact Match3 on a
    deterministic sample covering queries + active X + active Y + filler rows while
    computing the full exact Boolean product on all n^2 queries.
    """
    P, SX, SY = boolean_product_from_lists(n, X_list, Y_list)
    cntX = Counter(e for e in X_list if e is not None)
    cntY = Counter(e for e in Y_list if e is not None)
    y_rows_nonempty = {k for (k, _) in SY}
    x_cols_nonempty = {k for (_, k) in SX}

    stats = {
        "q_true": sum(P[i][j] for i in range(n) for j in range(n)),
        "q_false": n * n - sum(P[i][j] for i in range(n) for j in range(n)),
        "rows_checked": 0,
    }

    if sample_match3_limit is not None:
        N = len(seq)
        step = max(1, N // sample_match3_limit)
        chosen = list(range(0, N, step))
        # Ensure we include some query rows, X rows, Y rows
        for z in [(0, 0), (0, n - 1), (n - 1, 0), (n - 1, n - 1)]:
            if q_idx[z] not in chosen:
                chosen.append(q_idx[z])
        ns_map, st_map = match3_selected_rows(seq, M, chosen)
        for u in chosen:
            assert ns_map[u] == st_map[u], f"Reused index at sampled row {u}"
            kind, edge = decode_token(n, M, seq[u])
            if kind == "Q":
                assert edge is not None
                j, i = edge
                expected_ordered = 2 * sum(cntX[(i, k)] * cntY[(k, j)] for k in range(n))
                assert ns_map[u] == expected_ordered
                assert (ns_map[u] > 0) == (P[i][j] == 1)
            elif kind == "X":
                assert edge is not None
                assert (ns_map[u] > 0) == (edge[1] in y_rows_nonempty)
            elif kind == "Y":
                assert edge is not None
                assert (ns_map[u] > 0) == (edge[0] in x_cols_nonempty)
            elif kind == "F":
                assert ns_map[u] == 0
        stats["rows_checked"] = len(chosen)
        return P, stats

    ns_cnt, st_cnt = match3_fast_all_rows(seq, M)

    if cross_check_bruteforce:
        bf_ns, bf_st = match3_bruteforce_all_rows(seq, M)
        assert ns_cnt == bf_ns and st_cnt == bf_st, "Fast Match3 oracle disagrees with brute force!"

    for j in range(n):
        for i in range(n):
            t = q_idx[(j, i)]
            assert ns_cnt[t] == st_cnt[t], f"Reused index at query ({j},{i})"
            expected_ordered = 2 * sum(cntX[(i, k)] * cntY[(k, j)] for k in range(n))
            assert ns_cnt[t] == expected_ordered, (
                f"Query ({j},{i}) count mismatch: got {ns_cnt[t]}, expected {expected_ordered}"
            )
            assert (ns_cnt[t] > 0) == (P[i][j] == 1)

    if check_all_rows:
        for u, val in enumerate(seq):
            kind, edge = decode_token(n, M, val)
            assert ns_cnt[u] == st_cnt[u], f"Reused index at row {u} ({kind}, {edge})"
            if kind == "X":
                assert edge is not None
                i, k = edge
                assert (ns_cnt[u] > 0) == (k in y_rows_nonempty), f"X row {edge} Match3 mismatch"
            elif kind == "Y":
                assert edge is not None
                k, j = edge
                assert (ns_cnt[u] > 0) == (k in x_cols_nonempty), f"Y row {edge} Match3 mismatch"
            elif kind == "F":
                assert ns_cnt[u] == 0, f"Filler row {u} unexpectedly accepted!"
        stats["rows_checked"] = len(seq)
    else:
        stats["rows_checked"] = n * n

    return P, stats


# ---------------------------------------------------------------------------
# 3. High-precision Decimal arithmetic & fixed-grid quantization
# ---------------------------------------------------------------------------

class ExactSoftmaxContext:
    """High-precision Decimal context with cached exp(-lambda * d) and exact
    fixed-grid quantization floor(x * 2^p) / 2^p.
    """

    def __init__(self, r: int) -> None:
        self.r = r
        self.n = r * r
        self.N = 3 * self.n * self.n
        self.M = self.N ** 4
        self.b = self.N.bit_length()
        self.lam = 16 * self.b
        self.p = 8 * self.b
        self.two_p = 1 << self.p
        self.two_p_dec = Decimal(self.two_p)
        # Guard precision: resolve e^(-2.5*lambda) + 2^(-p) + extra margin
        self.prec = max(
            180,
            int(math.ceil(2.5 * self.lam / math.log(10)))
            + int(math.ceil(self.p * math.log10(2)))
            + 60,
        )
        self.ctx = decimal.Context(prec=self.prec)
        self._exp_cache: Dict[int, Decimal] = {0: Decimal(1)}
        self.thresh_l1 = Decimal(1) / self.ctx.multiply(Decimal(2), Decimal(self.N))
        # Exact rational thresholds for comparison without rounding:
        # L1: x > 1 / (2N)  <=>  2*N * x > 1
        # L2 sink-free: x < 1 - 1 / (2N)  <=>  2*N * x < 2*N - 1
        self.two_N = 2 * self.N

    def exp_neg_lam_d(self, d: int) -> Decimal:
        """Return exp(-lambda * d) as high-precision Decimal."""
        if d < 0:
            raise ValueError(f"Expected non-negative shift distance d >= 0, got {d}")
        val = self._exp_cache.get(d)
        if val is None:
            val = self.ctx.exp(Decimal(-self.lam * d))
            self._exp_cache[d] = val
        return val

    def quantize_ratio(
        self,
        num_int: int,
        num_eps: Decimal,
        den_int: int,
        den_eps: Decimal,
    ) -> Tuple[Decimal, int]:
        """Compute exact softmax ratio x = (num_int + num_eps) / (den_int + den_eps)
        and exact fixed-grid floor q_int = floor(x * 2^p) (so Q_p(x) = q_int / 2^p).

        Uses exact algebraic boundary verification whenever num_int/den_int * 2^p
        could be an exact integer (e.g. x = 1 - tiny or dyadic rational), avoiding
        any Decimal rounding across an integer boundary.
        """
        ctx = self.ctx
        num = ctx.add(Decimal(num_int), num_eps)
        den = ctx.add(Decimal(den_int), den_eps)
        x = ctx.divide(num, den)

        # Special exact check when den_int > 0 and num_int * 2^p is divisible by den_int:
        # Let base = (num_int * 2^p) // den_int.
        # x - num_int/den_int = (den_int * num_eps - num_int * den_eps) / (den_int * den).
        # If |delta| < 1 / 2^p, the floor is base if delta >= 0 else base - 1.
        if den_int > 0 and (num_int * self.two_p) % den_int == 0:
            base = (num_int * self.two_p) // den_int
            diff_num = ctx.subtract(
                ctx.multiply(Decimal(den_int), num_eps),
                ctx.multiply(Decimal(num_int), den_eps),
            )
            if diff_num == 0:
                return x, base
            delta_scaled = ctx.divide(
                ctx.multiply(diff_num, self.two_p_dec),
                ctx.multiply(Decimal(den_int), den),
            )
            # delta_scaled = x * 2^p - base
            if delta_scaled < 0:
                # floor(base + delta_scaled) = base - ceil(-delta_scaled)
                neg = -delta_scaled
                fl = int(neg.to_integral_value(rounding=decimal.ROUND_CEILING))
                return x, base - fl
            else:
                fl = int(delta_scaled.to_integral_value(rounding=decimal.ROUND_FLOOR))
                return x, base + fl

        scaled = ctx.multiply(x, self.two_p_dec)
        q_int = int(scaled.to_integral_value(rounding=decimal.ROUND_FLOOR))
        # Verify scaled is not dangerously close to an integer boundary
        frac = ctx.subtract(scaled, Decimal(q_int))
        if frac < Decimal("1e-30") or ctx.subtract(Decimal(1), frac) < Decimal("1e-30"):
            # Re-verify with exact cross-multiplication against q_int and q_int + 1
            # x * 2^p >= k  <=>  num * 2^p >= k * den
            lhs = ctx.multiply(num, self.two_p_dec)
            while lhs < ctx.multiply(Decimal(q_int), den):
                q_int -= 1
            while lhs >= ctx.multiply(Decimal(q_int + 1), den):
                q_int += 1
        return x, q_int

    def l1_present_exact(self, x: Decimal) -> bool:
        """Exact test x > 1 / (2N)."""
        return self.ctx.multiply(Decimal(self.two_N), x) > Decimal(1)

    def l1_present_quant(self, q_int: int) -> bool:
        """Exact test q_int / 2^p > 1 / (2N)  <=>  2*N * q_int > 2^p."""
        return self.two_N * q_int > self.two_p

    def l2_accept_exact(self, x: Decimal) -> bool:
        """Exact test x < 1 - 1 / (2N)  <=>  2*N * x < 2*N - 1."""
        return self.ctx.multiply(Decimal(self.two_N), x) < Decimal(self.two_N - 1)

    def l2_accept_quant(self, q_int: int) -> bool:
        """Exact test q_int / 2^p < 1 - 1 / (2N)  <=>  2*N * q_int < (2*N - 1) * 2^p."""
        return self.two_N * q_int < (self.two_N - 1) * self.two_p


# ---------------------------------------------------------------------------
# 4. Explicit N x N vector dot-product implementation (from raw Signed.seq)
# ---------------------------------------------------------------------------

def run_explicit_algorithm(
    ctx: ExactSoftmaxContext,
    seq: Sequence[int],
    layer1_mode: str = "fixed_zero_key",
    layer2_mode: str = "sink_free",
    use_quantized: bool = True,
) -> Dict[str, object]:
    """Run the 2-layer attention algorithm directly from raw Signed.seq tokens
    using explicit vector dot products (dim 3 in Layer 1, dim 4+2r in Layer 2).

    layer1_mode:
      - "literal_id0": non-X/Y tokens get id = 0 -> K = (1, 0, 0), score = -lambda*(q-0)^2.
      - "fixed_zero_key": non-X/Y tokens get K = (0, 0, 0), score = 0.
    layer2_mode:
      - "sink_free": all 2*n^2 non-workers get K = 0 (score 0, value 1), workers value 0,
                     accept iff output < 1 - 1/(2N).
      - "designated_ref": row 0 (a non-worker) gets K = 0 (score 0, value 0),
                          all other non-workers get K = (0,0,0,1,0..0) (score -lambda, value 0),
                          workers have value 1, accept iff output > 1/3.
    """
    r = ctx.r
    n = ctx.n
    N = ctx.N
    M = ctx.M
    lam = ctx.lam
    dctx = ctx.ctx

    assert len(seq) == N
    decoded = [decode_token(n, M, val) for val in seq]

    # ---------------- Layer 1: build explicit dim-3 keys and r-dim one-hot values ----------------
    KX: List[Tuple[int, int, int]] = []
    VX: List[Optional[int]] = []  # None => zero vector, t => e_t
    KY: List[Tuple[int, int, int]] = []
    VY: List[Optional[int]] = []

    worker_indices: List[int] = []
    worker_info: Dict[int, Tuple[int, int, int, int, int]] = {}  # row -> (j, i, k, a, b)

    for u, (kind, edge) in enumerate(decoded):
        if kind == "X":
            assert edge is not None
            x1, x2 = edge
            k_x = x2
            a_x = x1 // r
            t_x = x1 % r
            idx = 1 + k_x * r + a_x
            KX.append((1, idx, idx * idx))
            VX.append(t_x)
        else:
            if layer1_mode == "literal_id0":
                KX.append((1, 0, 0))
            elif layer1_mode == "fixed_zero_key":
                KX.append((0, 0, 0))
            else:
                raise ValueError(layer1_mode)
            VX.append(None)

        if kind == "Y":
            assert edge is not None
            y1, y2 = edge
            k_y = y1
            b_y = y2 // r
            t_y = y2 % r
            idy = 1 + k_y * r + b_y
            KY.append((1, idy, idy * idy))
            VY.append(t_y)
        else:
            if layer1_mode == "literal_id0":
                KY.append((1, 0, 0))
            elif layer1_mode == "fixed_zero_key":
                KY.append((0, 0, 0))
            else:
                raise ValueError(layer1_mode)
            VY.append(None)

        if kind == "Q":
            assert edge is not None
            j, i = edge
            # Bijection z = (j, i) -> (k, a, b) = (j, floor(i/r), i mod r)
            k_w, a_w, b_w = j, i // r, i % r
            worker_indices.append(u)
            worker_info[u] = (j, i, k_w, a_w, b_w)

    assert len(worker_indices) == n * n

    # Layer 1 attention for each worker
    worker_xbit: Dict[int, List[int]] = {}
    worker_ybit: Dict[int, List[int]] = {}

    l1_min_present_exact: Optional[Decimal] = None
    l1_max_absent_exact: Optional[Decimal] = None
    l1_min_present_quant: Optional[int] = None
    l1_max_absent_quant: Optional[int] = None
    max_abs_l1_score = 0

    def run_l1_head(
        q_id: int,
        K_list: Sequence[Tuple[int, int, int]],
        V_list: Sequence[Optional[int]],
    ) -> Tuple[List[int], List[Decimal], List[int], int]:
        # Explicit dim-3 query vector: Q = (-lam * q^2, 2*lam * q, -lam)
        Q0 = -lam * q_id * q_id
        Q1 = 2 * lam * q_id
        Q2 = -lam

        # Compute exact integer scores via explicit dim-3 dot product
        # Every score is a multiple of (-lam), so store integer d_raw = (-score) // lam >= 0
        d_raws: List[int] = [0] * N
        min_d = None
        local_max_abs = 0
        for u in range(N):
            k0, k1, k2 = K_list[u]
            score = Q0 * k0 + Q1 * k1 + Q2 * k2
            assert score <= 0 and score % lam == 0
            if -score > local_max_abs:
                local_max_abs = -score
            d = (-score) // lam
            d_raws[u] = d
            if min_d is None or d < min_d:
                min_d = d
        assert min_d is not None

        # Shift by max score (= -lam * min_d) for numerically exact softmax
        den_int = 0
        den_eps = Decimal(0)
        num_int = [0] * r
        num_eps = [Decimal(0)] * r

        for u in range(N):
            shift_d = d_raws[u] - min_d
            vt = V_list[u]
            if shift_d == 0:
                den_int += 1
                if vt is not None:
                    num_int[vt] += 1
            else:
                w = ctx.exp_neg_lam_d(shift_d)
                den_eps = dctx.add(den_eps, w)
                if vt is not None:
                    num_eps[vt] = dctx.add(num_eps[vt], w)

        bits: List[int] = [0] * r
        exacts: List[Decimal] = []
        quants: List[int] = []
        for t in range(r):
            x_exact, q_int = ctx.quantize_ratio(num_int[t], num_eps[t], den_int, den_eps)
            exacts.append(x_exact)
            quants.append(q_int)
            if use_quantized:
                bits[t] = 1 if ctx.l1_present_quant(q_int) else 0
            else:
                bits[t] = 1 if ctx.l1_present_exact(x_exact) else 0
        return bits, exacts, quants, local_max_abs

    # Run Layer 1 heads on all n^2 workers (cache by q_id since b doesn't change q_X and a doesn't change q_Y,
    # while still verifying all n^2 workers execute identically).
    x_head_cache: Dict[int, Tuple[List[int], List[Decimal], List[int], int]] = {}
    y_head_cache: Dict[int, Tuple[List[int], List[Decimal], List[int], int]] = {}

    for u in worker_indices:
        j, i, k_w, a_w, b_w = worker_info[u]
        q_x = 1 + k_w * r + a_w
        if q_x not in x_head_cache:
            x_head_cache[q_x] = run_l1_head(q_x, KX, VX)
        xb, x_ex, x_qu, x_maxs = x_head_cache[q_x]
        worker_xbit[u] = xb
        if x_maxs > max_abs_l1_score:
            max_abs_l1_score = x_maxs

        q_y = 1 + k_w * r + b_w
        if q_y not in y_head_cache:
            y_head_cache[q_y] = run_l1_head(q_y, KY, VY)
        yb, y_ex, y_qu, y_maxs = y_head_cache[q_y]
        worker_ybit[u] = yb
        if y_maxs > max_abs_l1_score:
            max_abs_l1_score = y_maxs

    # ---------------- Layer 2: explicit dim-(4+2r) keys & values ----------------
    # Key layout: [1, a, b, a^2+b^2, Xbit[0..r-1], Ybit[0..r-1]] (length 4 + 2r)
    dim2 = 4 + 2 * r
    K2: List[Tuple[int, ...]] = []
    V2: List[int] = []
    for u, (kind, _) in enumerate(decoded):
        if kind == "Q":
            _, _, _, a_w, b_w = worker_info[u]
            xb = worker_xbit[u]
            yb = worker_ybit[u]
            K2.append((1, a_w, b_w, a_w * a_w + b_w * b_w, *xb, *yb))
            V2.append(0 if layer2_mode == "sink_free" else 1)
        else:
            if layer2_mode == "sink_free":
                K2.append((0,) * dim2)
                V2.append(1)
            elif layer2_mode == "designated_ref":
                if u == 0:
                    # Designated reference row: score 0, value 0
                    K2.append((0,) * dim2)
                else:
                    # Other non-worker rows: K[3] = 1 -> dot with Q[3] = -lam gives -lam
                    vec = [0] * dim2
                    vec[3] = 1
                    K2.append(tuple(vec))
                V2.append(0)
            else:
                raise ValueError(layer2_mode)

    # Run Layer 2 at all n^2 query tokens (j, i) -> output P_pred[i][j]
    P_pred = [[0] * n for _ in range(n)]
    l2_exact_grid: List[List[Decimal]] = [[Decimal(0)] * n for _ in range(n)]
    l2_quant_grid: List[List[int]] = [[0] * n for _ in range(n)]
    max_abs_l2_score = 0

    for u_q in worker_indices:
        j, i, _, _, _ = worker_info[u_q]
        A = i // r
        B = j // r
        tx = i % r
        ty = j % r

        # Explicit dim-(4+2r) query vector:
        # Q = -lam * (A^2 + B^2 + 2, -2A, -2B, 1, -e_tx, -e_ty)
        Q2 = [0] * dim2
        Q2[0] = -lam * (A * A + B * B + 2)
        Q2[1] = 2 * lam * A
        Q2[2] = 2 * lam * B
        Q2[3] = -lam
        Q2[4 + tx] = lam
        Q2[4 + r + ty] = lam

        den_int = 0
        den_eps = Decimal(0)
        num_int = 0
        num_eps = Decimal(0)

        for u in range(N):
            ku = K2[u]
            # Explicit dot product in dim 4 + 2r
            # (non-workers have at most 1 nonzero entry; workers have full vector)
            score = 0
            for c in range(dim2):
                kc = ku[c]
                if kc:
                    score += Q2[c] * kc
            assert score <= 0 and score % lam == 0
            if -score > max_abs_l2_score:
                max_abs_l2_score = -score
            d = (-score) // lam
            vu = V2[u]
            if d == 0:
                den_int += 1
                if vu:
                    num_int += 1
            else:
                w = ctx.exp_neg_lam_d(d)
                den_eps = dctx.add(den_eps, w)
                if vu:
                    num_eps = dctx.add(num_eps, w)

        x_exact, q_int = ctx.quantize_ratio(num_int, num_eps, den_int, den_eps)
        l2_exact_grid[i][j] = x_exact
        l2_quant_grid[i][j] = q_int

        if layer2_mode == "sink_free":
            acc = ctx.l2_accept_quant(q_int) if use_quantized else ctx.l2_accept_exact(x_exact)
        else:
            # designated_ref: workers value 1, ref value 0 => W=0 gives <= n^2 e^-lam, W>=1 gives >= 1/2
            if use_quantized:
                acc = 3 * q_int > ctx.two_p
            else:
                acc = dctx.multiply(Decimal(3), x_exact) > Decimal(1)
        P_pred[i][j] = 1 if acc else 0

    return {
        "P_pred": P_pred,
        "x_head_cache": x_head_cache,
        "y_head_cache": y_head_cache,
        "worker_xbit": worker_xbit,
        "worker_ybit": worker_ybit,
        "worker_info": worker_info,
        "l2_exact": l2_exact_grid,
        "l2_quant": l2_quant_grid,
        "max_abs_l1_score": max_abs_l1_score,
        "max_abs_l2_score": max_abs_l2_score,
    }


# ---------------------------------------------------------------------------
# 5. Exact key-grouped evaluator (mathematically identical, scales to r = 5, 6, 8)
# ---------------------------------------------------------------------------

def run_grouped_algorithm(
    ctx: ExactSoftmaxContext,
    seq: Sequence[int],
    layer1_mode: str = "fixed_zero_key",
    use_quantized: bool = True,
) -> Dict[str, object]:
    """Mathematically identical to run_explicit_algorithm(layer2_mode='sink_free'),
    grouping identical keys so r = 5, 6, 8 (N up to 12,288) runs in < 1 second.
    """
    r = ctx.r
    n = ctx.n
    N = ctx.N
    M = ctx.M
    dctx = ctx.ctx

    assert len(seq) == N
    # Decode all tokens purely from values
    x_block_counts: Dict[int, List[int]] = {}  # id_x -> [c_0, ..., c_{r-1}]
    x_block_total: Dict[int, int] = {}
    y_block_counts: Dict[int, List[int]] = {}
    y_block_total: Dict[int, int] = {}
    non_x_count = 0
    non_y_count = 0
    non_worker_count = 0
    q_count = 0

    for val in seq:
        kind, edge = decode_token(n, M, val)
        if kind == "X":
            assert edge is not None
            x1, x2 = edge
            idx = 1 + x2 * r + (x1 // r)
            tx = x1 % r
            arr = x_block_counts.get(idx)
            if arr is None:
                arr = [0] * r
                x_block_counts[idx] = arr
            arr[tx] += 1
            x_block_total[idx] = x_block_total.get(idx, 0) + 1
            non_y_count += 1
            non_worker_count += 1
        elif kind == "Y":
            assert edge is not None
            y1, y2 = edge
            idy = 1 + y1 * r + (y2 // r)
            ty = y2 % r
            arr = y_block_counts.get(idy)
            if arr is None:
                arr = [0] * r
                y_block_counts[idy] = arr
            arr[ty] += 1
            y_block_total[idy] = y_block_total.get(idy, 0) + 1
            non_x_count += 1
            non_worker_count += 1
        elif kind == "F":
            non_x_count += 1
            non_y_count += 1
            non_worker_count += 1
        elif kind == "Q":
            non_x_count += 1
            non_y_count += 1
            q_count += 1

    assert q_count == n * n and non_worker_count == 2 * n * n

    def eval_l1_blocks(
        block_counts: Dict[int, List[int]],
        block_total: Dict[int, int],
        non_count: int,
    ) -> Tuple[List[List[int]], List[List[Decimal]], List[List[int]]]:
        num_ids = n * r
        bits_by_id: List[List[int]] = [[0] * r for _ in range(num_ids + 1)]
        exact_by_id: List[List[Decimal]] = [[] for _ in range(num_ids + 1)]
        quant_by_id: List[List[int]] = [[] for _ in range(num_ids + 1)]
        active_items = list(block_counts.items())

        for q in range(1, num_ids + 1):
            if layer1_mode == "fixed_zero_key":
                min_d = 0
                non_d = 0
            else:
                non_d = q * q
                min_d = non_d
                for idx in block_total:
                    d = (q - idx) * (q - idx)
                    if d < min_d:
                        min_d = d

            den_int = 0
            den_eps = Decimal(0)
            num_int = [0] * r
            num_eps = [Decimal(0)] * r

            if non_d == min_d:
                den_int += non_count
            else:
                den_eps = dctx.add(
                    den_eps,
                    dctx.multiply(Decimal(non_count), ctx.exp_neg_lam_d(non_d - min_d)),
                )

            for idx, arr in active_items:
                d = (q - idx) * (q - idx)
                shift_d = d - min_d
                tot = block_total[idx]
                if shift_d == 0:
                    den_int += tot
                    for t in range(r):
                        if arr[t]:
                            num_int[t] += arr[t]
                else:
                    w = ctx.exp_neg_lam_d(shift_d)
                    den_eps = dctx.add(den_eps, dctx.multiply(Decimal(tot), w))
                    for t in range(r):
                        if arr[t]:
                            num_eps[t] = dctx.add(num_eps[t], dctx.multiply(Decimal(arr[t]), w))

            b_out = [0] * r
            e_out: List[Decimal] = []
            q_out: List[int] = []
            for t in range(r):
                x_ex, q_int = ctx.quantize_ratio(num_int[t], num_eps[t], den_int, den_eps)
                e_out.append(x_ex)
                q_out.append(q_int)
                if use_quantized:
                    b_out[t] = 1 if ctx.l1_present_quant(q_int) else 0
                else:
                    b_out[t] = 1 if ctx.l1_present_exact(x_ex) else 0
            bits_by_id[q] = b_out
            exact_by_id[q] = e_out
            quant_by_id[q] = q_out
        return bits_by_id, exact_by_id, quant_by_id

    xbits, x_exact, x_quant = eval_l1_blocks(x_block_counts, x_block_total, non_x_count)
    ybits, y_exact, y_quant = eval_l1_blocks(y_block_counts, y_block_total, non_y_count)

    # Layer 2 (sink-free): for each (A, B, tx, ty), sum over all n^2 workers (k, a, b)
    # Key optimization: for fixed (a, b, tx, ty), count how many k in [n] have
    #   2 - xbit[1 + k*r + a][tx] - ybit[1 + k*r + b][ty] == m  for m in {0, 1, 2}!
    # Notice: for fixed (a, b) and (tx, ty), the worker bit penalty m in {0, 1, 2} only depends on k!
    # Even better: precompute for each (a, tx) the bitmask of k where Xbit == 1,
    # and for each (b, ty) the bitmask of k where Ybit == 1!
    x_mask: List[List[int]] = [[0] * r for _ in range(r)]  # x_mask[a][tx] = bitmask over k in [n]
    for a in range(r):
        for tx in range(r):
            mask = 0
            for k in range(n):
                if xbits[1 + k * r + a][tx]:
                    mask |= 1 << k
            x_mask[a][tx] = mask

    y_mask: List[List[int]] = [[0] * r for _ in range(r)]  # y_mask[b][ty] = bitmask over k in [n]
    for b in range(r):
        for ty in range(r):
            mask = 0
            for k in range(n):
                if ybits[1 + k * r + b][ty]:
                    mask |= 1 << k
            y_mask[b][ty] = mask

    P_pred = [[0] * n for _ in range(n)]
    l2_exact_grid: List[List[Decimal]] = [[Decimal(0)] * n for _ in range(n)]
    l2_quant_grid: List[List[int]] = [[0] * n for _ in range(n)]

    # Precompute exp weights for Layer 2 distances
    max_d2 = 2 * (r - 1) * (r - 1) + 2
    exp_d2 = [ctx.exp_neg_lam_d(d) for d in range(max_d2 + 1)]

    for i in range(n):
        A = i // r
        tx = i % r
        x_masks_tx = [x_mask[a][tx] for a in range(r)]
        x_pop_tx = [m.bit_count() for m in x_masks_tx]
        for j in range(n):
            B = j // r
            ty = j % r
            # Count workers at each exact integer distance d in 0..max_d2
            dist_counts = [0] * (max_d2 + 1)
            for a in range(r):
                da = (a - A) * (a - A)
                xm = x_masks_tx[a]
                xp = x_pop_tx[a]
                for b in range(r):
                    base_d = da + (b - B) * (b - B)
                    ym = y_mask[b][ty]
                    c_both = (xm & ym).bit_count()
                    c_one = xp + ym.bit_count() - 2 * c_both
                    c_none = n - c_both - c_one
                    dist_counts[base_d] += c_both
                    dist_counts[base_d + 1] += c_one
                    dist_counts[base_d + 2] += c_none

            den_int = non_worker_count + dist_counts[0]
            den_eps = Decimal(0)
            for d in range(1, max_d2 + 1):
                cnt = dist_counts[d]
                if cnt:
                    den_eps = dctx.add(den_eps, dctx.multiply(Decimal(cnt), exp_d2[d]))

            x_ex, q_int = ctx.quantize_ratio(non_worker_count, Decimal(0), den_int, den_eps)
            l2_exact_grid[i][j] = x_ex
            l2_quant_grid[i][j] = q_int
            acc = ctx.l2_accept_quant(q_int) if use_quantized else ctx.l2_accept_exact(x_ex)
            P_pred[i][j] = 1 if acc else 0

    return {
        "P_pred": P_pred,
        "xbits": xbits,
        "ybits": ybits,
        "x_exact": x_exact,
        "y_exact": y_exact,
        "x_quant": x_quant,
        "y_quant": y_quant,
        "l2_exact": l2_exact_grid,
        "l2_quant": l2_quant_grid,
    }


# ---------------------------------------------------------------------------
# 6. Structured, adversarial, and random Signed.seq instance generators
# ---------------------------------------------------------------------------

def make_list_from_edges(n: int, edges: Sequence[OptEdge]) -> List[OptEdge]:
    n2 = n * n
    out: List[OptEdge] = list(edges[:n2])
    while len(out) < n2:
        out.append(None)
    return out


def structured_instances(r: int) -> List[Tuple[str, List[OptEdge], List[OptEdge]]]:
    n = r * r
    n2 = n * n
    cases: List[Tuple[str, List[OptEdge], List[OptEdge]]] = []

    # 1. All None (pure filler 20*n^3: no unique non-worker row!)
    cases.append(("all_none", [None] * n2, [None] * n2))

    # 2. Minimal single matching edge (W = 1 at (0,0), 0 elsewhere)
    cases.append((
        "single_match_00",
        make_list_from_edges(n, [(0, 0)]),
        make_list_from_edges(n, [(0, 0)]),
    ))

    # 3. Minimal literal-Layer-1 Subcase 1b tie killer:
    #    X has single edge (r, 0) -> id_X = 2 (k=0, a=1, t=0);
    #    Y has single edge (0, 0) -> id_Y = 1 (k=0, b=0, t=0).
    #    True product (X*Y)[0][0] = 0 (only (r, 0) is 1).
    #    At worker (k=0, a=0, b=0), q_X = 1: id_X = 2 ties with id = 0 at distance 1 -> false positive!
    cases.append((
        "literal_l1_tie_killer_q1",
        make_list_from_edges(n, [(r, 0)]),
        make_list_from_edges(n, [(0, 0)]),
    ))

    # 4. Minimal literal-Layer-1 Subcase 1a strict-winner killer:
    #    X has single edge (0, 0) -> id_X = 1 (k=0, a=0, t=0);
    #    Y has single edge (0, 0) -> id_Y = 1 (k=0, b=0, t=0).
    #    At worker (k=0, a=1, b=0), q_X = 2: block empty, nearest X is id=1 (dist 1) << id=0 (dist 2)!
    #    Worker (0, 1, 0) gets Xbit[0] ≈ 1.0 -> query (j=0, i=r) falsely outputs TRUE!
    cases.append((
        "literal_l1_strict_killer_q2",
        make_list_from_edges(n, [(0, 0)]),
        make_list_from_edges(n, [(0, 0)]),
    ))

    # 5. Layer-1 worst-case dilution (exact 1/N boundary):
    #    1 copy of (0, 0) + (n^2 - 1) copies of (1, 0) in SAME block (k=0, a=0) in X;
    #    1 copy of (0, 0) + (n^2 - 1) copies of (0, 1) in SAME block (k=0, b=0) in Y.
    #    In fixed Layer 1, Z = N exactly, so Xbit[0] and Ybit[0] get exact normalized value 1/N!
    cases.append((
        "l1_worst_dilution_1_over_N",
        [(0, 0)] + [(1, 0)] * (n2 - 1),
        [(0, 0)] + [(0, 1)] * (n2 - 1),
    ))

    # 6. Layer-1 neighbor flood:
    #    n^2 copies of edge (r, 0) (block id=2) in X, n^2 copies of (0, 0) in Y.
    #    Block id=1 is empty while neighbor id=2 has n^2 copies!
    cases.append((
        "l1_neighbor_flood",
        [(r, 0)] * n2,
        [(0, 0)] * n2,
    ))

    # 7. Layer-2 worst-case D=1 crowding around W=0 query (j=0, i=0):
    #    Put (0, k) for all k in [n] in X, and NO (k, 0) in Y; also put (r, k) in X and (k, 1) in Y
    #    and (k, r) in Y so many workers sit at D=1 while W=0 at (0,0), plus a single witness at (r,r).
    X_crowd: List[OptEdge] = [(0, k) for k in range(n)] + [(r, k) for k in range(n)]
    Y_crowd: List[OptEdge] = [(k, r) for k in range(n)] + [(k, 1) for k in range(n)]
    cases.append((
        "l2_d1_crowding_w0",
        make_list_from_edges(n, X_crowd),
        make_list_from_edges(n, Y_crowd),
    ))

    # 8. Self-worker witness test:
    #    Query z = (j, i) has worker (k=j, a=i//r, b=i%r).
    #    Pick i = 1, j = r (so i%r = 1 = j//r) and ONLY witness k = j = r:
    #    X has only (1, r) and Y has only (r, r). Query (j=r, i=1) MUST attend to ITSELF!
    cases.append((
        "self_worker_only_witness",
        make_list_from_edges(n, [(1, r)]),
        make_list_from_edges(n, [(r, r)]),
    ))

    # 9. Full all-ones bijection (every edge once -> EVERY block nonempty, W = n everywhere)
    all_edges: List[OptEdge] = [(i, j) for i in range(n) for j in range(n)]
    cases.append(("all_ones_bijection", list(all_edges), list(all_edges)))

    # 10. Asymmetric permutation * upper-triangular (tests (j, i) <-> (X*Y)[i][j] orientation)
    X_perm: List[OptEdge] = [(i, (i + 1) % n) for i in range(n)]
    Y_tri: List[OptEdge] = [(i, j) for i in range(n) for j in range(i, n)]
    # Fill remaining slots of X with arbitrary repeats of existing edges + None
    X_perm_rep = [X_perm[idx % len(X_perm)] if idx % 3 != 0 else None for idx in range(n2)]
    cases.append((
        "asymmetric_perm_times_upper",
        X_perm_rep,
        make_list_from_edges(n, Y_tri),
    ))

    # 11. Block-boundary off-by-one edges:
    #     x1 = a*r + (r-1) and (a+1)*r + 0; y2 = b*r + (r-1) and (b+1)*r + 0
    X_bnd: List[OptEdge] = []
    Y_bnd: List[OptEdge] = []
    for k in range(n):
        for a in range(r):
            if (k + a) % 2 == 0:
                X_bnd.append((a * r + (r - 1), k))
            else:
                X_bnd.append((a * r, k))
        for b in range(r):
            if (k + b) % 2 == 0:
                Y_bnd.append((k, b * r))
            else:
                Y_bnd.append((k, b * r + (r - 1)))
    cases.append((
        "block_boundary_alternating",
        make_list_from_edges(n, X_bnd),
        make_list_from_edges(n, Y_bnd),
    ))

    # 12. Every block nonempty but sparse (1 edge per block -> literal Layer 1 SHOULD pass!)
    X_one_per_block: List[OptEdge] = [
        (a * r + ((k + a) % r), k) for k in range(n) for a in range(r)
    ]
    Y_one_per_block: List[OptEdge] = [
        (k, b * r + ((k + 2 * b) % r)) for k in range(n) for b in range(r)
    ]
    # Note len = n*r <= n^2, pad with arbitrary repeats of the first edge
    while len(X_one_per_block) < n2:
        X_one_per_block.append(X_one_per_block[0])
    while len(Y_one_per_block) < n2:
        Y_one_per_block.append(Y_one_per_block[0])
    cases.append((
        "all_blocks_nonempty_repeats",
        X_one_per_block,
        Y_one_per_block,
    ))

    return cases


def random_repeated_list(
    rng: random.Random, n: int, active_prob: float, pool_size: int
) -> List[OptEdge]:
    """Generate a length-n^2 list of OptEdge with controlled distinct pool and arbitrary repeats."""
    n2 = n * n
    all_edges = [(i, j) for i in range(n) for j in range(n)]
    k_pool = max(1, min(n2, pool_size))
    pool = rng.sample(all_edges, k_pool)
    out: List[OptEdge] = []
    for _ in range(n2):
        if rng.random() < active_prob:
            out.append(rng.choice(pool))
        else:
            out.append(None)
    return out


# ---------------------------------------------------------------------------
# 7. Margin tracker & main verification runner
# ---------------------------------------------------------------------------

class MarginTracker:
    def __init__(self, ctx: ExactSoftmaxContext) -> None:
        self.ctx = ctx
        self.l1_min_present_ex: Optional[Decimal] = None
        self.l1_max_absent_ex: Optional[Decimal] = None
        self.l1_min_present_q: Optional[int] = None
        self.l1_max_absent_q: Optional[int] = None
        self.l2_min_w0_ex: Optional[Decimal] = None
        self.l2_max_w1_ex: Optional[Decimal] = None
        self.l2_min_w0_q: Optional[int] = None
        self.l2_max_w1_q: Optional[int] = None

    def update_l1(
        self,
        true_set: set,
        exact_by_id: Sequence[Sequence[Decimal]],
        quant_by_id: Sequence[Sequence[int]],
        is_x: bool,
    ) -> None:
        r = self.ctx.r
        n = self.ctx.n
        for k in range(n):
            for blk in range(r):
                qid = 1 + k * r + blk
                ex_arr = exact_by_id[qid]
                qu_arr = quant_by_id[qid]
                for t in range(r):
                    edge = (blk * r + t, k) if is_x else (k, blk * r + t)
                    present = edge in true_set
                    ex = ex_arr[t]
                    qu = qu_arr[t]
                    if present:
                        if self.l1_min_present_ex is None or ex < self.l1_min_present_ex:
                            self.l1_min_present_ex = ex
                        if self.l1_min_present_q is None or qu < self.l1_min_present_q:
                            self.l1_min_present_q = qu
                    else:
                        if self.l1_max_absent_ex is None or ex > self.l1_max_absent_ex:
                            self.l1_max_absent_ex = ex
                        if self.l1_max_absent_q is None or qu > self.l1_max_absent_q:
                            self.l1_max_absent_q = qu

    def update_l2(
        self,
        P_true: Sequence[Sequence[int]],
        l2_ex: Sequence[Sequence[Decimal]],
        l2_qu: Sequence[Sequence[int]],
    ) -> None:
        n = self.ctx.n
        for i in range(n):
            for j in range(n):
                ex = l2_ex[i][j]
                qu = l2_qu[i][j]
                if P_true[i][j] == 0:
                    if self.l2_min_w0_ex is None or ex < self.l2_min_w0_ex:
                        self.l2_min_w0_ex = ex
                    if self.l2_min_w0_q is None or qu < self.l2_min_w0_q:
                        self.l2_min_w0_q = qu
                else:
                    if self.l2_max_w1_ex is None or ex > self.l2_max_w1_ex:
                        self.l2_max_w1_ex = ex
                    if self.l2_max_w1_q is None or qu > self.l2_max_w1_q:
                        self.l2_max_w1_q = qu


def fmt_dec(d: Optional[Decimal], dctx: decimal.Context, sig: int = 8) -> str:
    if d is None:
        return "N/A"
    if d == 0:
        return "0"
    one_minus = dctx.subtract(Decimal(1), d)
    if Decimal(0) < one_minus < Decimal("1e-12"):
        return f"1 - {one_minus:.4e}"
    if Decimal(0) < d < Decimal("1e-6"):
        return f"{d:.4e}"
    return f"{d:.{sig}g}"


def fmt_quant(q_int: Optional[int], ctx: ExactSoftmaxContext, sig: int = 8) -> str:
    if q_int is None:
        return "N/A"
    if q_int == 0:
        return "0"
    if q_int == ctx.two_p - 1:
        two_neg_p = ctx.ctx.divide(Decimal(1), ctx.two_p_dec)
        return f"1 - 2^-{ctx.p} ({two_neg_p:.4e})"
    val = ctx.ctx.divide(Decimal(q_int), ctx.two_p_dec)
    return fmt_dec(val, ctx.ctx, sig=sig)


def run_all_tests() -> str:
    t0 = time.perf_counter()
    lines: List[str] = []

    def log(msg: str = "") -> None:
        lines.append(msg)
        print(msg)

    log("=" * 80)
    log("INDEPENDENT NUMERICAL CHECK: 2-LAYER STAR-ATTENTION ON Signed.seq")
    log("=" * 80)
    log(f"Python: {sys.version.split()[0]} (standard library only, Decimal exact softmax)")
    log()

    # -----------------------------------------------------------------------
    # Section 1: Constants table
    # -----------------------------------------------------------------------
    log("[1] Parameter & Precision Constants (n = r^2, N = 3*n^2, M = N^4)")
    log("    lambda = 16*bit_length(N), p = 8*bit_length(N), grid = floor(x*2^p)/2^p")
    log(
        f"    {'r':>2} {'n':>3} {'N':>6} {'b':>3} {'lam':>4} {'p':>4} "
        f"{'1/(2N)':>11} {'2^-p':>11} {'e^-lam':>11} {'d_k1':>4} {'d_k2':>4} {'max|L1 s|':>11}"
    )
    ctxs: Dict[int, ExactSoftmaxContext] = {}
    for r in (2, 3, 4, 5, 6, 8):
        ctx = ExactSoftmaxContext(r)
        ctxs[r] = ctx
        max_l1 = ctx.lam * ((ctx.n * r) ** 2)
        e_neg_lam = ctx.exp_neg_lam_d(1)
        two_neg_p = ctx.ctx.divide(Decimal(1), ctx.two_p_dec)
        inv_2N = Decimal(1) / Decimal(2 * ctx.N)
        log(
            f"    {r:>2} {ctx.n:>3} {ctx.N:>6} {ctx.b:>3} {ctx.lam:>4} {ctx.p:>4} "
            f"{inv_2N:>11.3e} {two_neg_p:>11.3e} {e_neg_lam:>11.3e} {3:>4} {4+2*r:>4} {max_l1:>11,}"
        )
    log()

    # -----------------------------------------------------------------------
    # Section 2: Confirmed Bug in LITERAL Layer 1 (non-X/Y integer id = 0)
    # -----------------------------------------------------------------------
    log("[2] BUG CHECK: Literal Layer 1 (non-X/Y integer id = 0, score -lambda*(q-id)^2)")
    log("    Root cause: when block q = 1 + k*r + a is EMPTY in X (or Y), non-X tokens at")
    log("    id = 0 have score -lambda*q^2. Any active X token with 1 <= id' <= 2q has")
    log("    |q - id'| <= q, so it either strictly beats id = 0 (weight -> 1) or ties id = 0")
    log("    (weight >= 1/N > 1/(2N)), producing FALSE POSITIVE bits and FALSE POSITIVE outputs.")

    for r in (2, 3, 4):
        ctx = ctxs[r]
        n = ctx.n
        # Test the two minimal killers + all_blocks_nonempty control
        for case_name, X_l, Y_l in [
            (
                "Subcase 1b tie (q=1, id'=2)",
                make_list_from_edges(n, [(r, 0)]),
                make_list_from_edges(n, [(0, 0)]),
            ),
            (
                "Subcase 1a strict win (q=2, id'=1)",
                make_list_from_edges(n, [(0, 0)]),
                make_list_from_edges(n, [(0, 0)]),
            ),
        ]:
            seq, q_idx, N, M = build_signed_seq(n, X_l, Y_l)
            P_true, _ = verify_match3_and_product(n, X_l, Y_l, seq, q_idx, M, check_all_rows=False)
            res_lit = run_explicit_algorithm(
                ctx, seq, layer1_mode="literal_id0", layer2_mode="sink_free", use_quantized=True
            )
            P_lit = res_lit["P_pred"]
            fp = sum(
                1 for i in range(n) for j in range(n) if P_lit[i][j] == 1 and P_true[i][j] == 0
            )
            fn = sum(
                1 for i in range(n) for j in range(n) if P_lit[i][j] == 0 and P_true[i][j] == 1
            )
            assert fp > 0 and fn == 0, f"Expected literal Layer 1 FP on {case_name} at r={r}"
            # Inspect the exact leaking Layer-1 coordinate
            x_cache = res_lit["x_head_cache"]
            probe_q = 1 if "q=1" in case_name else 2
            leak_val = x_cache[probe_q][1][0]
            log(
                f"    BUG CONFIRMED r={r} [{case_name}]: "
                f"L1(q={probe_q})[0]={fmt_dec(leak_val, ctx.ctx)} > 1/(2N)={1/(2*N):.4g}; "
                f"end-to-end FP={fp}, FN={fn}"
            )

        # Measure literal failure rate across all structured + 10 random instances
        rng_lit = random.Random(1000 + r)
        lit_fail_struct = 0
        struct_cases = structured_instances(r)
        all_nonempty_ok = False
        for cname, X_l, Y_l in struct_cases:
            seq, q_idx, _, M = build_signed_seq(n, X_l, Y_l)
            P_true, _ = verify_match3_and_product(n, X_l, Y_l, seq, q_idx, M, check_all_rows=False)
            res_lit = run_grouped_algorithm(ctx, seq, layer1_mode="literal_id0", use_quantized=True)
            if res_lit["P_pred"] != P_true:
                lit_fail_struct += 1
            elif cname == "all_blocks_nonempty_repeats":
                all_nonempty_ok = True
        assert all_nonempty_ok, "Literal Layer 1 should pass when every block is nonempty"

        lit_fail_rand = 0
        for idx in range(10):
            pool_sz = max(1, (n * n) // (2 if idx % 2 == 0 else 4))
            X_l = random_repeated_list(rng_lit, n, 0.5, pool_sz)
            Y_l = random_repeated_list(rng_lit, n, 0.5, pool_sz)
            seq, q_idx, _, M = build_signed_seq(n, X_l, Y_l)
            P_true, _ = verify_match3_and_product(n, X_l, Y_l, seq, q_idx, M, check_all_rows=False)
            res_lit = run_grouped_algorithm(ctx, seq, layer1_mode="literal_id0", use_quantized=True)
            if res_lit["P_pred"] != P_true:
                lit_fail_rand += 1
        log(
            f"    Summary r={r}: literal Layer 1 FAILS on {lit_fail_struct}/{len(struct_cases)} "
            f"structured cases & {lit_fail_rand}/10 random cases; "
            f"PASSES when all blocks nonempty (control verified)."
        )
    log()

    # -----------------------------------------------------------------------
    # Section 3: Explicit N x N dot-product verification of FIXED Layer 1 + Layer 2
    #            for r = 2, 3, 4 (exact & 2^-p quantized; sink-free & designated_ref)
    # -----------------------------------------------------------------------
    log("[3] FIXED ALGORITHM VERIFICATION (explicit dim-3 & dim-(4+2r) dot products, r = 2, 3, 4)")
    log("    Fix: non-X/non-Y tokens emit zero key vector K = (0,0,0) in dim 3 -> score 0.")
    log("    Tested with BOTH exact Decimal softmax AND fixed-grid floor(x*2^p)/2^p,")
    log("    cross-checked against exact Match3 on ALL rows (query, X, Y, filler) and")
    log("    Boolean product, plus Variant 2A (designated ref) and grouped-evaluator equivalence.")

    grand_instances = 0
    grand_queries = 0
    grand_all_rows_checked = 0
    bf_cross_checks = 0

    for r in (2, 3, 4):
        ctx = ctxs[r]
        n = ctx.n
        N = ctx.N
        rng = random.Random(20261214 + r)
        tracker = MarginTracker(ctx)

        cases: List[Tuple[str, List[OptEdge], List[OptEdge]]] = list(structured_instances(r))
        # Add diverse random repetition & density cases
        rand_specs = (
            [(0.15, n), (0.35, 2 * n), (0.60, n * n // 2), (0.85, n * n), (1.0, max(2, n // 2))]
            if r == 4
            else [
                (0.08, max(2, n // 2)),
                (0.20, n),
                (0.40, 2 * n),
                (0.60, n * n // 2),
                (0.80, n * n),
                (0.95, n * n),
                (1.0, max(2, n // 2)),
                (0.50, n * n),
            ]
        )
        for idx, (act_p, pool_sz) in enumerate(rand_specs):
            X_l = random_repeated_list(rng, n, act_p, pool_sz)
            Y_l = random_repeated_list(rng, n, act_p, pool_sz)
            cases.append((f"rand_{idx}_p{act_p}_pool{pool_sz}", X_l, Y_l))

        inst_count = 0
        ref_count = 0
        max_l1_s = 0
        max_l2_s = 0

        for idx, (cname, X_l, Y_l) in enumerate(cases):
            seq, q_idx, _, M = build_signed_seq(n, X_l, Y_l)
            do_bf = (r == 2 and idx < 6) or (r == 3 and idx < 1)
            P_true, mstats = verify_match3_and_product(
                n, X_l, Y_l, seq, q_idx, M, check_all_rows=True, cross_check_bruteforce=do_bf
            )
            if do_bf:
                bf_cross_checks += 1
            grand_all_rows_checked += N

            _, SX, SY = boolean_product_from_lists(n, X_l, Y_l)

            # For r=2,3 run explicit N x N dot-product on EVERY case;
            # for r=4 run explicit N x N dot-product on 4 key adversarial/random cases
            # and exact grouped on all cases, verifying bit-for-bit equality on overlap.
            run_explicit_here = (r in (2, 3)) or (idx in (0, 4, 7, len(cases) - 1))

            res_grp_q = run_grouped_algorithm(ctx, seq, layer1_mode="fixed_zero_key", use_quantized=True)
            res_grp_e = run_grouped_algorithm(ctx, seq, layer1_mode="fixed_zero_key", use_quantized=False)
            assert res_grp_q["P_pred"] == P_true, f"Grouped quantized failed on r={r} {cname}"
            assert res_grp_e["P_pred"] == P_true, f"Grouped exact failed on r={r} {cname}"

            # Verify every single Layer-1 bit matches true membership in SX, SY
            for k in range(n):
                for a in range(r):
                    qid = 1 + k * r + a
                    for t in range(r):
                        assert res_grp_q["xbits"][qid][t] == (1 if (a * r + t, k) in SX else 0)
                        assert res_grp_e["xbits"][qid][t] == (1 if (a * r + t, k) in SX else 0)
                for b in range(r):
                    qid = 1 + k * r + b
                    for t in range(r):
                        assert res_grp_q["ybits"][qid][t] == (1 if (k, b * r + t) in SY else 0)
                        assert res_grp_e["ybits"][qid][t] == (1 if (k, b * r + t) in SY else 0)

            tracker.update_l1(SX, res_grp_q["x_exact"], res_grp_q["x_quant"], is_x=True)
            tracker.update_l1(SY, res_grp_q["y_exact"], res_grp_q["y_quant"], is_x=False)
            tracker.update_l2(P_true, res_grp_q["l2_exact"], res_grp_q["l2_quant"])

            if run_explicit_here:
                res_exp_q = run_explicit_algorithm(
                    ctx, seq, layer1_mode="fixed_zero_key", layer2_mode="sink_free", use_quantized=True
                )
                assert res_exp_q["P_pred"] == P_true, f"Explicit quantized failed on r={r} {cname}"
                # Bit-for-bit equality check between explicit N x N dot product and grouped evaluator
                assert res_exp_q["l2_quant"] == res_grp_q["l2_quant"], (
                    f"Explicit vs grouped L2 quantized mismatch on r={r} {cname}"
                )
                assert res_exp_q["l2_exact"] == res_grp_q["l2_exact"], (
                    f"Explicit vs grouped L2 exact mismatch on r={r} {cname}"
                )
                max_l1_s = max(max_l1_s, int(res_exp_q["max_abs_l1_score"]))
                max_l2_s = max(max_l2_s, int(res_exp_q["max_abs_l2_score"]))

                # Also test Layer 2 Variant 2A (designated reference row) on subset
                if idx < (5 if r <= 3 else 2):
                    res_ref = run_explicit_algorithm(
                        ctx,
                        seq,
                        layer1_mode="fixed_zero_key",
                        layer2_mode="designated_ref",
                        use_quantized=True,
                    )
                    assert res_ref["P_pred"] == P_true, f"Designated-ref L2 failed on r={r} {cname}"
                    ref_count += 1

            inst_count += 1
            grand_instances += 1
            grand_queries += n * n

        l1_thresh = ctx.ctx.divide(Decimal(1), Decimal(2 * N))
        l2_thresh = ctx.ctx.divide(Decimal(2 * N - 1), Decimal(2 * N))

        log(
            f"    PASS r={r} (n={n}, N={N}): {inst_count} instances "
            f"({inst_count * n * n:,} queries, {inst_count * N:,} all-row Match3 checks; "
            f"Variant 2A ref tested on {ref_count})"
        )
        log(
            f"      L1 exact: min_present={fmt_dec(tracker.l1_min_present_ex, ctx.ctx)}, "
            f"max_absent={fmt_dec(tracker.l1_max_absent_ex, ctx.ctx)}, "
            f"thresh=1/(2N)={fmt_dec(l1_thresh, ctx.ctx)}"
        )
        log(
            f"      L1 quant: min_present={fmt_quant(tracker.l1_min_present_q, ctx)}, "
            f"max_absent={fmt_quant(tracker.l1_max_absent_q, ctx)} (2^-p={1/ctx.two_p:.3e})"
        )
        log(
            f"      L2 exact: min_W0={fmt_dec(tracker.l2_min_w0_ex, ctx.ctx)}, "
            f"max_W>=1={fmt_dec(tracker.l2_max_w1_ex, ctx.ctx)}, "
            f"thresh=1-1/(2N)={fmt_dec(l2_thresh, ctx.ctx)}"
        )
        log(
            f"      L2 quant: min_W0={fmt_quant(tracker.l2_min_w0_q, ctx)}, "
            f"max_W>=1={fmt_quant(tracker.l2_max_w1_q, ctx)}"
        )
        log(f"      Max observed |dot product|: Layer 1 = {max_l1_s:,}, Layer 2 = {max_l2_s:,}")
    log()

    # -----------------------------------------------------------------------
    # Section 4: Larger r = 5, 6, 8 (optimized exact key-grouped Decimal check)
    # -----------------------------------------------------------------------
    log("[4] LARGER INSTANCES (exact key-grouped Decimal, r = 5, 6, 8)")
    for r, n_rand in [(5, 4), (6, 3), (8, 2)]:
        ctx = ctxs[r]
        n = ctx.n
        N = ctx.N
        rng = random.Random(99000 + r)
        tracker = MarginTracker(ctx)

        # Key adversarial + random cases
        large_cases: List[Tuple[str, List[OptEdge], List[OptEdge]]] = [
            ("all_none", [None] * (n * n), [None] * (n * n)),
            ("single_match_00", make_list_from_edges(n, [(0, 0)]), make_list_from_edges(n, [(0, 0)])),
            (
                "l1_worst_dilution_1_over_N",
                [(0, 0)] + [(1, 0)] * (n * n - 1),
                [(0, 0)] + [(0, 1)] * (n * n - 1),
            ),
            (
                "l2_d1_crowding_w0",
                make_list_from_edges(n, [(0, k) for k in range(n)] + [(r, k) for k in range(n)]),
                make_list_from_edges(n, [(k, r) for k in range(n)] + [(k, 1) for k in range(n)]),
            ),
            (
                "self_worker_only_witness",
                make_list_from_edges(n, [(1, r)]),
                make_list_from_edges(n, [(r, r)]),
            ),
        ]
        for idx in range(n_rand):
            act_p = 0.25 if idx % 2 == 0 else 0.70
            pool_sz = max(2, (n * n) // (4 if idx % 2 == 0 else 2))
            large_cases.append((
                f"rand_{idx}",
                random_repeated_list(rng, n, act_p, pool_sz),
                random_repeated_list(rng, n, act_p, pool_sz),
            ))

        t_r = time.perf_counter()
        sample_lim = None if r == 5 else 240
        for cname, X_l, Y_l in large_cases:
            seq, q_idx, _, M = build_signed_seq(n, X_l, Y_l)
            P_true, mstats = verify_match3_and_product(
                n,
                X_l,
                Y_l,
                seq,
                q_idx,
                M,
                check_all_rows=(r == 5),
                cross_check_bruteforce=False,
                sample_match3_limit=sample_lim,
            )
            grand_all_rows_checked += mstats["rows_checked"]
            _, SX, SY = boolean_product_from_lists(n, X_l, Y_l)

            res_q = run_grouped_algorithm(ctx, seq, layer1_mode="fixed_zero_key", use_quantized=True)
            assert res_q["P_pred"] == P_true, f"Failed on large r={r} {cname}"
            tracker.update_l1(SX, res_q["x_exact"], res_q["x_quant"], is_x=True)
            tracker.update_l1(SY, res_q["y_exact"], res_q["y_quant"], is_x=False)
            tracker.update_l2(P_true, res_q["l2_exact"], res_q["l2_quant"])
            grand_instances += 1
            grand_queries += n * n

        dt_r = time.perf_counter() - t_r
        m3_note = "all-row Match3" if r == 5 else "sampled-row Match3 + full Bool prod"
        log(
            f"    PASS r={r} (n={n}, N={N}): {len(large_cases)} instances "
            f"({len(large_cases)*n*n:,} queries, {m3_note}) in {dt_r:.2f}s"
        )
        log(
            f"      L1 min_present_q={fmt_quant(tracker.l1_min_present_q, ctx)} "
            f"(> 1/(2N)={1/(2*N):.3e}), L1 max_absent_q={fmt_quant(tracker.l1_max_absent_q, ctx)}"
        )
        log(
            f"      L2 min_W0_q={fmt_quant(tracker.l2_min_w0_q, ctx)}, "
            f"max_W>=1_q={fmt_quant(tracker.l2_max_w1_q, ctx)} "
            f"(vs 1-1/(2N)={1-1/(2*N):.6f})"
        )
    log()

    # -----------------------------------------------------------------------
    # Section 5: Analytical bounds & clear limitations
    # -----------------------------------------------------------------------
    log("[5] ANALYTICAL MARGINS, CONSTANTS & LIMITATIONS")
    log("    1. CONFIRMED BUG IN LITERAL LAYER 1:")
    log("       Setting non-X/non-Y keys to integer id = 0 with score -lambda*(q - id)^2")
    log("       gives non-X/Y tokens score -lambda*q^2 instead of 0. Whenever block q is")
    log("       empty and any active token has 1 <= id' <= 2q, that wrong block achieves")
    log("       weight >= 1/N (for |q-id'|=q) or -> 1 (for |q-id'|<q), breaking threshold")
    log("       1/(2N) for ALL lambda > 0 and p > 0. Confirmed on r = 2, 3, 4.")
    log("       Minimal dim-3 fix: map non-X/Y tokens to K = (0, 0, 0) in R^3 (score 0).")
    log("       (The '1+' shift in 1 + k*r + a is then unnecessary, though harmless.)")
    log("    2. LAYER 2 VARIANT 2A vs 2B ON Signed.seq:")
    log("       Variant 2A ('one designated reference row of score 0') cannot be realized")
    log("       position-freely on Signed.seq because all 2*n^2 non-worker rows can be")
    log("       identical (e.g. all None -> 20*n^3). Variant 2B (all 2*n^2 non-workers at")
    log("       score 0, value 1; workers value 0; accept iff output < 1 - 1/(2N)) is fully")
    log("       position-free and exact (and still holds for arbitrary padding d >= 0 since")
    log("       N - n^2 + 1 < 2N).")
    log("    3. ANALYTICAL WORST-CASE MARGINS (FIXED LAYER 1 + LAYER 2 VARIANT 2B):")
    log("       - Layer 1 present:  exact >= 1/N (tight at 1 + (n^2-1) same-block repeats),")
    log("                           quant >= 1/N - 2^-p >> 1/(2N).")
    log("       - Layer 1 absent:   exact <= 0.5*e^-lambda, quant == 0 (since 0.5*e^-lam < 2^-p).")
    log("       - Layer 2 W = 0:    exact >= 1 - 0.5*e^-lambda, quant = 1 - 2^-p >> 1 - 1/(2N).")
    log("       - Layer 2 W >= 1:   exact <= 2n^2/(2n^2 + 1) = 1 - 3/(2N + 3) < 1 - 1/(2N).")
    log("       - Sufficient minimal constants: lambda > ln(2N) and p >= bit_length(N) + 3;")
    log("         the chosen lambda = 16*bit_length(N) and p = 8*bit_length(N) have huge margin.")
    log("    4. PRECISION & REPRESENTATION LIMITATIONS:")
    log("       - Layer 1 dot-product terms reach lambda * (n*r)^2 = lambda * r^6 = O(N^1.5 log N)")
    log("         (e.g. 655,360 at r=4; 58.7M at r=8). Standard float32 (24-bit mantissa) loses")
    log("         unit-distance resolution by r=7; exact integer / O(log N)-bit pre-softmax")
    log("         accumulation is required.")
    log("       - Standard float64 (53-bit mantissa) cannot faithfully represent the p=8*b grid")
    log("         for r >= 3 (p >= 64) nor distinguish 1 - 0.5*e^-lambda from 1 even at r = 2;")
    log("         high-precision Decimal is required to evaluate exact floor(x*2^p)/2^p.")
    log("       - Self-attention MUST include self: query z=(j,i) can be its own sole witness")
    log("         worker when k=j and i%r == j//r (verified by 'self_worker_only_witness').")
    log("       - Non-query rows (X, Y, filler): Match3 verified on all rows (active X iff")
    log("         row k of Y nonempty; active Y iff col k of X nonempty; filler never accepts;")
    log("         strict == nonstrict everywhere). The 2-layer star head targets query tokens;")
    log("         non-query Match3 would use a separate 1-layer existence check on k.")
    log("       - Requires n = r^2 (perfect square) and all n^2 distinct query tokens present")
    log("         to supply all n^2 worker IDs (k, a, b).")
    log()

    elapsed = time.perf_counter() - t0
    log("=" * 80)
    log("SUMMARY")
    log("=" * 80)
    log(f"Literal Layer 1 (id=0):       BUG CONFIRMED (empty-block leak -> false positives)")
    log(f"Fixed Layer 1 + L2 sink-free: ALL CHECKS PASSED (0 errors, exact & 2^-p grid)")
    log(f"Total fixed instances tested: {grand_instances:,} (r in {{2, 3, 4, 5, 6, 8}})")
    log(f"Total query cells verified:   {grand_queries:,} (exact Match3 == Bool prod == model)")
    log(f"All-row Match3 checks:        {grand_all_rows_checked:,} rows (strict == nonstrict)")
    log(f"Raw O(N^3) brute-force xchk:  {bf_cross_checks} full instances")
    log(f"Elapsed wall time:            {elapsed:.3f} s")
    log("=" * 80)

    return "\n".join(lines) + "\n"


def main() -> int:
    summary = run_all_tests()
    if "--no-write" not in sys.argv:
        out_path = Path(__file__).resolve().parent / "star_results.txt"
        out_path.write_text(summary, encoding="utf-8")
        print(f"Saved results to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
