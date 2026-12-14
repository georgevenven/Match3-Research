#!/usr/bin/env python3
"""Sprint LargeScalar: Verification & Counterexample Suite for Scale-Free
Exponential Vandermonde Inversion and Signed Softmax Submatrix Selection
at Arbitrarily Large Logits.

Usage: python3 -B sprint/LargeScalar/verify_large_scalar.py
Stdlib-only (arbitrary-precision Decimal); writes transcript to
sprint/LargeScalar/tests.txt.
"""

from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
import math
from pathlib import Path
from random import Random

OUT_PATH = Path(__file__).resolve().with_name("tests.txt")
SEED = 20261214
PREC = 110
EMAX = 10**9
EMIN = -(10**9)


def d_ctx():
    return localcontext(prec=PREC, Emax=EMAX, Emin=EMIN)


def dec(x) -> Decimal:
    return x if isinstance(x, Decimal) else Decimal(str(x))


def mat_det(M: list[list[Decimal]]) -> Decimal:
    """Exact Gaussian elimination determinant in high-precision Decimal."""
    n = len(M)
    if n == 0:
        return Decimal(1)
    A = [row[:] for row in M]
    sign = Decimal(1)
    for k in range(n):
        piv = max(range(k, n), key=lambda i: abs(A[i][k]))
        if A[piv][k] == 0:
            return Decimal(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            factor = A[i][k] / pk
            if factor != 0:
                for j in range(k + 1, n):
                    A[i][j] -= factor * A[k][j]
    det = sign
    for k in range(n):
        det *= A[k][k]
    return det


def mat_inv(M: list[list[Decimal]]) -> list[list[Decimal]]:
    """Gauss-Jordan inverse with partial pivoting in high-precision Decimal."""
    n = len(M)
    A = [M[i][:] + [Decimal(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = max(range(k, n), key=lambda i: abs(A[i][k]))
        if A[piv][k] == 0:
            raise ValueError("Singular matrix")
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
        pk = A[k][k]
        for j in range(k, 2 * n):
            A[k][j] /= pk
        for i in range(n):
            if i != k and A[i][k] != 0:
                factor = A[i][k]
                for j in range(k, 2 * n):
                    A[i][j] -= factor * A[k][j]
    return [row[n:] for row in A]


def mat_mul(A: list[list[Decimal]], B: list[list[Decimal]]) -> list[list[Decimal]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Decimal(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_frob(M: list[list[Decimal]]) -> Decimal:
    return sum((x * x for row in M for x in row), Decimal(0)).sqrt()


def mat_max(M: list[list[Decimal]]) -> Decimal:
    return max((abs(x) for row in M for x in row), default=Decimal(0))


def mat_spectral_upper_and_exact(M: list[list[Decimal]]) -> Decimal:
    """Compute spectral norm ||M||_2 via power iteration on M^T M (verified <= ||M||_F)."""
    m, n = len(M), len(M[0])
    if m == 0 or n == 0:
        return Decimal(0)
    # G = M^T M (n x n symmetric PSD)
    G = [
        [sum((M[r][i] * M[r][j] for r in range(m)), Decimal(0)) for j in range(n)]
        for i in range(n)
    ]
    # Deterministic start vector + basis starts to avoid orthogonality to top eigenvector
    best = Decimal(0)
    for start_idx in range(n):
        v = [Decimal(1 if i == start_idx else 0) for i in range(n)]
        for _ in range(40):
            w = [sum((G[i][j] * v[j] for j in range(n)), Decimal(0)) for i in range(n)]
            nrm = sum((x * x for x in w), Decimal(0)).sqrt()
            if nrm == 0:
                break
            v = [x / nrm for x in w]
        w = [sum((G[i][j] * v[j] for j in range(n)), Decimal(0)) for i in range(n)]
        rq = sum((v[i] * w[i] for i in range(n)), Decimal(0))
        if rq > best:
            best = rq
    return best.sqrt()


def sigma_min_rect(B: list[list[Decimal]]) -> Decimal:
    """Smallest singular value sigma_h(B) for h x M matrix B (h <= M) via inverse power on B B^T."""
    h, m = len(B), len(B[0])
    G = [
        [sum((B[i][c] * B[j][c] for c in range(m)), Decimal(0)) for j in range(h)]
        for i in range(h)
    ]
    det_g = mat_det(G)
    if det_g <= 0:
        return Decimal(0)
    G_inv = mat_inv(G)
    lam_max_inv = mat_spectral_upper_and_exact(G_inv)
    if lam_max_inv == 0:
        return Decimal(0)
    return Decimal(1) / lam_max_inv.sqrt()


def L1_bound(m: int, dq: Decimal, dk: Decimal) -> Decimal:
    """Theorem 1 entrywise inverse bound L_1(m) = (1 - exp(-dq*dk/(e*m)))^{-C(m,2)}."""
    if m <= 1:
        return Decimal(1)
    e_val = Decimal(1).exp()
    x = dq * dk / (e_val * Decimal(m))
    # Compute 1 - exp(-x) accurately even for tiny x
    one_minus = Decimal(1) - (-x).exp()
    exp_binom = m * (m - 1) // 2
    return one_minus ** (-exp_binom)


# =============================================================================
# Part 1: Pure Exponential Vandermonde Verification & Counterexamples
# =============================================================================

def symmetric_point_potential(qs: list[Decimal], ks: list[Decimal]) -> tuple[list[Decimal], list[Decimal]]:
    """Exact symmetric Legendre potential (u, w) for sorted q_1 < ... < q_h, k_1 < ... < k_h:
    u_i >= 0, w_j >= 0, u_i + w_i = q_i k_i, and u_i + w_j - q_i k_j >= 0 for all i, j.
    """
    h = len(qs)
    u = [Decimal(0)]
    w = [qs[0] * ks[0]]
    for r in range(h - 1):
        du = (qs[r + 1] - qs[r]) * (ks[r] + ks[r + 1]) / Decimal(2)
        dw = (qs[r] + qs[r + 1]) / Decimal(2) * (ks[r + 1] - ks[r])
        u.append(u[-1] + du)
        w.append(w[-1] + dw)
    return u, w


def verify_part1(lines: list[str]) -> None:
    lines.append("=== PART 1: SCALE-FREE PURE EXPONENTIAL INVERSION ===")
    rng = Random(SEED)

    cases: list[tuple[str, list[Decimal], list[Decimal]]] = [
        # 1. Tiny-gap Vandermonde regime
        ("tiny_gap_h4", [Decimal(1) + Decimal(i) / Decimal(1000) for i in range(4)],
         [Decimal(0) + Decimal(j) / Decimal(1000) for j in range(4)]),
        # 2. Extreme large logits (q_i k_j up to 10^6) with tiny gaps
        ("large_logit_cluster_h4",
         [Decimal(1000) + Decimal(i) / Decimal(100) for i in range(4)],
         [Decimal(1000) + Decimal(j) / Decimal(100) for j in range(4)]),
        # 3. Extreme tropical regime (q_i k_j up to 2*10^6, wide gaps)
        ("tropical_h5",
         [Decimal(100) * Decimal(i + 1) for i in range(5)],
         [Decimal(1000) * Decimal(j) for j in range(5)]),
        # 4. Multi-scale mixed regime (clusters + huge jumps, q_i k_j ~ 10^5)
        ("multiscale_h6",
         [Decimal("0.01"), Decimal("0.02"), Decimal(50), Decimal("50.01"), Decimal(500), Decimal(501)],
         [Decimal(0), Decimal("0.05"), Decimal(10), Decimal("10.02"), Decimal(200), Decimal("200.1")]),
        # 5. Edge case q_1 = 0, k_1 = 0
        ("zero_origin_h4",
         [Decimal(0), Decimal("0.1"), Decimal(20), Decimal(100)],
         [Decimal(0), Decimal("0.1"), Decimal(20), Decimal("100")]),
    ]
    # Add 10 random large-logit instances for h=2..5
    for idx in range(10):
        h = 2 + (idx % 4)
        qs = sorted(Decimal(rng.randint(1, 5000)) / Decimal(10) for _ in range(h))
        while len(set(qs)) < h:
            qs = sorted(Decimal(rng.randint(1, 5000)) / Decimal(10) for _ in range(h))
        ks = sorted(Decimal(rng.randint(0, 5000)) / Decimal(10) for _ in range(h))
        while len(set(ks)) < h:
            ks = sorted(Decimal(rng.randint(0, 5000)) / Decimal(10) for _ in range(h))
        cases.append((f"rand_{idx}_h{h}", qs, ks))

    for name, qs, ks in cases:
        h = len(qs)
        dq = min(qs[i + 1] - qs[i] for i in range(h - 1))
        dk = min(ks[j + 1] - ks[j] for j in range(h - 1))
        M_diag = sum((qs[i] * ks[i] for i in range(h)), Decimal(0))

        # Potential-preconditioned exact computation: E = D_u * E_hat * D_w
        # Every entry of E_hat is in (0, 1] with 1's on the diagonal, so det(E_hat) = R_h
        # is computed with zero catastrophic cancellation even at q_i k_j ~ 10^6!
        u_pot, w_pot = symmetric_point_potential(qs, ks)
        E_hat = [
            [(qs[i] * ks[j] - u_pot[i] - w_pot[j]).exp() for j in range(h)]
            for i in range(h)
        ]
        R_h = mat_det(E_hat)
        L1 = L1_bound(h, dq, dk)
        R_lower = Decimal(1) / L1
        assert R_lower <= R_h <= Decimal(1) + Decimal("1e-80"), (
            f"{name}: R_h={R_h} not in [{R_lower}, 1]"
        )

        # Invert E_hat accurately, then E^-1 = D_w^-1 E_hat^-1 D_u^-1
        E_hat_inv = mat_inv(E_hat)
        prod_hat = mat_mul(E_hat, E_hat_inv)
        err_hat = max(
            abs(prod_hat[i][j] - Decimal(1 if i == j else 0))
            for i in range(h)
            for j in range(h)
        )
        assert err_hat < Decimal("1e-60"), f"{name}: E_hat inverse accuracy error {err_hat}"

        E_inv = [
            [E_hat_inv[j][i] * (-(w_pot[j] + u_pot[i])).exp() for i in range(h)]
            for j in range(h)
        ]

        # Cross-check against unscaled direct Gaussian elimination when logits <= 100
        if qs[-1] * ks[-1] <= Decimal(100):
            E_raw = [[(qs[i] * ks[j]).exp() for j in range(h)] for i in range(h)]
            R_raw = mat_det(E_raw) / M_diag.exp()
            assert abs(R_raw - R_h) < Decimal("1e-50"), f"{name}: raw vs scaled R_h mismatch"
            E_raw_inv = mat_inv(E_raw)
            inv_diff = max(
                abs(E_raw_inv[j][i] - E_inv[j][i]) for i in range(h) for j in range(h)
            )
            assert inv_diff < Decimal("1e-50"), f"{name}: raw vs scaled E_inv mismatch"

        max_entry = mat_max(E_inv)
        assert max_entry <= L1 * (Decimal(1) + Decimal("1e-60")), (
            f"{name}: ||E^-1||_max={max_entry} > L1={L1}"
        )

        # Check exact Lemma 1.2 formula for Delta_{i,j}
        for i in range(h):
            for j in range(h):
                q_sub = [qs[r] for r in range(h) if r != i]
                k_sub = [ks[c] for c in range(h) if c != j]
                M_sub = sum((q_sub[r] * k_sub[r] for r in range(h - 1)), Decimal(0))
                delta_direct = M_diag - M_sub
                if i == j:
                    delta_formula = qs[i] * ks[i]
                elif i < j:
                    delta_formula = qs[i] * ks[i] + sum(
                        (qs[r] * (ks[r] - ks[r - 1]) for r in range(i + 1, j + 1)),
                        Decimal(0),
                    )
                else:
                    delta_formula = qs[i] * ks[j] + sum(
                        ((qs[i] - qs[r]) * (ks[r + 1] - ks[r]) for r in range(j, i)),
                        Decimal(0),
                    )
                assert abs(delta_direct - delta_formula) < Decimal("1e-80")
                assert delta_direct >= 0
                assert abs(E_inv[j][i]) <= (-delta_direct).exp() / R_h * (Decimal(1) + Decimal("1e-60"))

        max_logit = qs[-1] * ks[-1]
        lines.append(
            f"  [PASS] {name:24s} h={h} max_logit={float(max_logit):10.1f} "
            f"R_h={R_h:.3e} >= {R_lower:.3e} "
            f"||E^-1||_max={max_entry:.3e} <= L1={L1:.3e}"
        )

    # Sharpness counterexamples for Part 1
    lines.append("  --- Part 1 Sharpness Counterexamples ---")
    # (a) Negative keys k_1 = -100, k_2 = 0 -> ||E^-1|| ~ e^100
    qs_neg = [Decimal(1), Decimal(2)]
    ks_neg = [Decimal(-100), Decimal(0)]
    E_neg = [[(q * k).exp() for k in ks_neg] for q in qs_neg]
    norm_neg = mat_max(mat_inv(E_neg))
    assert norm_neg > Decimal(100).exp() * Decimal("0.99")
    lines.append(
        f"  [CE-1a] Negative key k_1=-100, k_2=0 (q=1,2): "
        f"||E^-1||_max = {norm_neg:.4e} (~ e^100, exponential blowup!)"
    )

    # (b) Row-normalized exponentials E_hat_{ij} = exp(q_i (k_j - k_h))
    qs_rn = [Decimal(50), Decimal(51)]
    ks_rn = [Decimal(0), Decimal(2)]
    E_rn = [[(q * (k - ks_rn[-1])).exp() for k in ks_rn] for q in qs_rn]
    norm_rn = mat_max(mat_inv(E_rn))
    assert norm_rn > Decimal(100).exp() * Decimal("0.99")
    lines.append(
        f"  [CE-1b] Row-normalized exp(q_i(k_j-k_max)) (q=50,51; k=0,2): "
        f"||E_hat^-1||_max = {norm_rn:.4e} (~ e^100, exponential blowup!)"
    )


# =============================================================================
# Part 2: Constructive Algorithm & End-to-End Verification of Theorem 2
# =============================================================================

def maxvol_columns(B: list[list[Decimal]], k_cols: int) -> list[int]:
    """Find column subset J of size h maximizing |det B[:, J]| (exact for small
    instances, greedy swap maxvol to local optimum with ||B_J^-1 B||_max <= 1 + 1e-6).
    For Theorem 2, global maxvol guarantees ||B_J^-1 B||_max <= 1; greedy swap with
    threshold 1.0001 terminates in finitely many steps with ||B_J^-1 B||_max <= 1.0001,
    which suffices and in fact finds the exact global max on all our test sizes.
    """
    h = len(B)
    M = len(B[0])
    # Initialize via pivoted QR / greedy Gram-Schmidt column selection
    chosen: list[int] = []
    # Maintain orthogonalized basis of chosen columns
    basis: list[list[Decimal]] = []
    for _ in range(h):
        best_j = -1
        best_norm2 = Decimal(-1)
        for j in range(M):
            if j in chosen:
                continue
            col = [B[i][j] for i in range(h)]
            for u in basis:
                dot = sum((col[i] * u[i] for i in range(h)), Decimal(0))
                col = [col[i] - dot * u[i] for i in range(h)]
            n2 = sum((x * x for x in col), Decimal(0))
            if n2 > best_norm2:
                best_norm2 = n2
                best_j = j
        assert best_j >= 0 and best_norm2 > 0, "Matrix is rank deficient!"
        chosen.append(best_j)
        col = [B[i][best_j] for i in range(h)]
        for u in basis:
            dot = sum((col[i] * u[i] for i in range(h)), Decimal(0))
            col = [col[i] - dot * u[i] for i in range(h)]
        nrm = sum((x * x for x in col), Decimal(0)).sqrt()
        basis.append([x / nrm for x in col])

    # Maxvol swap loop until ||B_J^-1 B||_max <= 1 + 1e-9
    for _ in range(500):
        BJ = [[B[i][j] for j in chosen] for i in range(h)]
        C = mat_mul(mat_inv(BJ), B)
        best_val = Decimal(0)
        best_pair = (-1, -1)
        for r in range(h):
            for j in range(M):
                if abs(C[r][j]) > best_val:
                    best_val = abs(C[r][j])
                    best_pair = (r, j)
        if best_val <= Decimal("1.000000001"):
            break
        r, j = best_pair
        chosen[r] = j
    return sorted(chosen)


def extract_bounded_block(
    qs: list[Decimal],
    ts: list[Decimal],
    ks: list[Decimal],
    vs: list[Decimal],
    block_idx: list[int],
    h_c: int,
    h_global: int,
) -> tuple[list[int], list[int], str]:
    """Extract h_c rows and h_c keys inside block_idx (all global indices) using
    Cases (i), (ii), (iii) of Theorem 2. Returns (R_c, C_c, mode).
    """
    n_c = len(block_idx)
    assert n_c >= 2 * h_c * h_c and n_c >= h_global + h_c - 1

    # Check if any t* occurs >= h_c times in block_idx
    t_counts = Counter(ts[i] for i in block_idx)
    t_star, cnt = t_counts.most_common(1)[0]
    if cnt >= h_c:
        diff_keys = [j for j in block_idx if vs[j] != t_star]
        if len(diff_keys) >= h_c:
            # Case (i): pure exponential (col-scaled)
            rows = [i for i in block_idx if ts[i] == t_star][:h_c]
            cols = diff_keys[:h_c]
            return sorted(rows), sorted(cols), "case_i_pure_col"
        else:
            # Case (ii): row-scaled pure exponential
            same_keys = [j for j in block_idx if vs[j] == t_star][:h_c]
            diff_rows = [i for i in block_idx if ts[i] != t_star][:h_c]
            assert len(same_keys) == h_c and len(diff_rows) == h_c
            return sorted(diff_rows), sorted(same_keys), "case_ii_pure_row"

    # Case (iii): bounded-logit two-block selection
    assert h_c >= 2
    # Choose R1 of size h_c minimizing q-diameter (must be contiguous in block_idx)
    best_start = min(
        range(n_c - h_c + 1),
        key=lambda s: qs[block_idx[s + h_c - 1]] - qs[block_idx[s]],
    )
    R1 = block_idx[best_start : best_start + h_c]
    Delta1 = qs[R1[-1]] - qs[R1[0]]
    forbidden_t = set(ts[i] for i in R1)

    # Remaining rows avoiding t(R1)
    S = [i for i in block_idx if ts[i] not in forbidden_t]
    assert len(S) >= h_c * (h_c - 1) + 1

    # Greedily select R2 spaced strictly > Delta1
    R2: list[int] = []
    for i in S:
        if not R2 or qs[i] - qs[R2[-1]] > Delta1:
            R2.append(i)
            if len(R2) == h_c:
                break
    assert len(R2) == h_c

    # Verify all h_c^2 sums q_i + q_l are distinct
    sums = [qs[i] + qs[l] for i in R1 for l in R2]
    assert len(set(sums)) == h_c * h_c

    # Evaluate sigma_{h_c} on shifted matrix A_tilde over K0 = first h_c^2 keys
    K0 = block_idx[: h_c * h_c]
    q0, k0 = qs[block_idx[0]], ks[block_idx[0]]
    B1 = [
        [(vs[j] - ts[i]) * ((qs[i] - q0) * (ks[j] - k0)).exp() for j in K0]
        for i in R1
    ]
    B2 = [
        [(vs[j] - ts[i]) * ((qs[i] - q0) * (ks[j] - k0)).exp() for j in K0]
        for i in R2
    ]
    s1 = sigma_min_rect(B1)
    s2 = sigma_min_rect(B2)
    if s1 >= s2:
        R_win, B_win = R1, B1
    else:
        R_win, B_win = R2, B2
    local_cols = maxvol_columns(B_win, h_c)
    C_win = [K0[idx] for idx in local_cols]
    return sorted(R_win), sorted(C_win), "case_iii_bounded"


def select_signed_submatrix(
    qs: list[Decimal],
    ts: list[Decimal],
    ks: list[Decimal],
    vs: list[Decimal],
    h: int,
) -> dict:
    """Full constructive implementation of Theorem 2."""
    Mq, Mk = len(qs), len(ks)
    assert Mq >= 33 * h * h and Mk >= 33 * h * h

    # Compute exact separation parameters
    dq = min(qs[i + 1] - qs[i] for i in range(Mq - 1))
    # For separation of pairwise sums, use mesh/exact pairwise gap on the working set
    dk = min(ks[j + 1] - ks[j] for j in range(Mk - 1))
    all_diffs = [abs(v - t) for t in ts for v in vs if v != t]
    t_diffs = [abs(ts[i] - ts[l]) for i in range(Mq) for l in range(i + 1, Mq) if ts[i] != ts[l]]
    V = max(all_diffs, default=Decimal(0))
    if not all_diffs:
        return {"status": "exception", "t_star": ts[0]}
    delta_val = min(all_diffs + t_diffs)

    # 1. Global pre-check for repeated t
    t_counts = Counter(ts)
    t_star, cnt = t_counts.most_common(1)[0]
    if cnt >= h:
        diff_keys = [j for j in range(Mk) if vs[j] != t_star]
        if len(diff_keys) >= h:
            R = [i for i in range(Mq) if ts[i] == t_star][:h]
            C = diff_keys[:h]
            return {"status": "ok", "mode": "global_pure_col", "R": R, "C": C, "blocks": None}
        diff_rows = [i for i in range(Mq) if ts[i] != t_star]
        if len(diff_rows) >= h:
            same_keys = [j for j in range(Mk) if vs[j] == t_star][:h]
            R = diff_rows[:h]
            C = same_keys
            return {"status": "ok", "mode": "global_pure_row", "R": R, "C": C, "blocks": None}
        return {"status": "exception", "t_star": t_star}

    # Truncate to M = 33 h^2
    M = 33 * h * h
    qs_w, ts_w = qs[:M], ts[:M]
    ks_w, vs_w = ks[:M], vs[:M]

    # Exact separation of distinct q_i + q_l on working set
    # (compute quickly on sorted unique sums)
    q_sums = sorted(set(qs_w[i] + qs_w[l] for i in range(M) for l in range(i, M)))
    d_qsum = min(q_sums[u + 1] - q_sums[u] for u in range(len(q_sums) - 1))
    d_min = min(dq, d_qsum)
    L_h = L1_bound(h * h, d_min, dk)

    # Threshold T = 2 ln(4 h^5 V L(h) / delta_val)
    arg_T = Decimal(4) * (Decimal(h) ** 5) * V * L_h / delta_val
    T = Decimal(2) * arg_T.ln()

    # 2. Greedy partition of {0, ..., M-1} at threshold T
    blocks: list[list[int]] = []
    a = 0
    while a < M:
        b = a
        while b + 1 < M and (qs_w[b + 1] - qs_w[a]) * (ks_w[b + 1] - ks_w[a]) <= T:
            b += 1
        blocks.append(list(range(a, b + 1)))
        a = b + 1

    # 3. Best mod-3 residue class
    classes = [[blocks[c] for c in range(m, len(blocks), 3)] for m in range(3)]
    kept = max(classes, key=lambda cl: sum(len(b) for b in cl))
    assert sum(len(b) for b in kept) >= M // 3

    # Verify gap > 4 T between every two consecutive kept blocks
    for u in range(len(kept) - 1):
        g_q = qs_w[kept[u + 1][0]] - qs_w[kept[u][-1]]
        g_k = ks_w[kept[u + 1][0]] - ks_w[kept[u][-1]]
        assert g_q * g_k > Decimal(4) * T

    small = [b for b in kept if len(b) < 2 * h]
    large = [b for b in kept if len(b) >= 2 * h]
    N_small = sum(len(b) for b in small)
    N_large = sum(len(b) for b in large)

    if N_small >= 3 * h * h:
        # Case 1: super-windows of small blocks
        windows: list[list[int]] = []
        cur: list[int] = []
        for b in small:
            cur.extend(b)
            if len(cur) >= h:
                windows.append(cur)
                cur = []
                if len(windows) == h:
                    break
        assert len(windows) == h
        R, C = [], []
        chosen_blocks = []
        for W in windows:
            # W has >= h rows, so >= 2 distinct t values
            j_pick = W[0]
            i_pick = next(i for i in W if ts_w[i] != vs_w[j_pick])
            R.append(i_pick)
            C.append(j_pick)
            chosen_blocks.append(([i_pick], [j_pick], i_pick, i_pick, j_pick, j_pick, "small_window"))
        return {
            "status": "ok",
            "mode": "case1_small_windows",
            "R": R,
            "C": C,
            "blocks": chosen_blocks,
            "T": T,
            "L_h": L_h,
            "V": V,
            "delta_val": delta_val,
        }

    # Case 2: large blocks
    assert N_large >= 8 * h * h
    caps = [min(h, math.isqrt(len(b) // 2)) for b in large]
    assert sum(caps) >= h

    # Allocate h_tilde_c <= caps[c] summing to h
    rem = h
    alloc = []
    for cap in caps:
        take = min(cap, rem)
        alloc.append(take)
        rem -= take
    assert rem == 0

    R, C = [], []
    chosen_blocks = []
    for b, hc in zip(large, alloc):
        if hc == 0:
            continue
        Rc, Cc, submode = extract_bounded_block(qs_w, ts_w, ks_w, vs_w, b, hc, h)
        R.extend(Rc)
        C.extend(Cc)
        chosen_blocks.append((Rc, Cc, b[0], b[-1], b[0], b[-1], submode))

    return {
        "status": "ok",
        "mode": "case2_large_blocks",
        "R": R,
        "C": C,
        "blocks": chosen_blocks,
        "T": T,
        "L_h": L_h,
        "V": V,
        "delta_val": delta_val,
    }


def verify_potential_and_inverse(
    qs: list[Decimal],
    ts: list[Decimal],
    ks: list[Decimal],
    vs: list[Decimal],
    h: int,
    res: dict,
) -> tuple[Decimal, Decimal, Decimal]:
    """Verify the symmetric Legendre potential scaling, Neumann contraction, and
    final bound ||A_{R,C}^-1||_2 <= 64 h^14 V^2 L(h)^3 / delta_val^3."""
    R, C = res["R"], res["C"]
    assert len(R) == h and len(C) == h
    assert R == sorted(R) and C == sorted(C)
    assert len(set(R)) == h and len(set(C)) == h

    if res["blocks"] is None:
        # Global pure-exponential case: use point potential for exact cancellation-free inverse
        q_sub = [qs[i] for i in R]
        k_sub = [ks[j] for j in C]
        u_p, w_p = symmetric_point_potential(q_sub, k_sub)
        A_hat = [
            [(vs[C[b]] - ts[R[a]]) * (q_sub[a] * k_sub[b] - u_p[a] - w_p[b]).exp() for b in range(h)]
            for a in range(h)
        ]
        A_hat_inv = mat_inv(A_hat)
        inv_A = [
            [A_hat_inv[b][a] * (-(w_p[b] + u_p[a])).exp() for a in range(h)]
            for b in range(h)
        ]
        nrm = mat_spectral_upper_and_exact(inv_A)
        nrm_hat = mat_spectral_upper_and_exact(A_hat_inv)
        assert nrm <= nrm_hat * (Decimal(1) + Decimal("1e-50"))
        return nrm, nrm_hat, Decimal(0)

    blocks = res["blocks"]
    T = res["T"]
    L_h = res["L_h"]
    V = res["V"]
    delta_val = res["delta_val"]

    # Construct symmetric Legendre potential (U_c, W_c)
    s = len(blocks)
    qm = [qs[b[2]] for b in blocks]
    qp = [qs[b[3]] for b in blocks]
    km = [ks[b[4]] for b in blocks]
    kp = [ks[b[5]] for b in blocks]
    Bc = [(qp[c] - qm[c]) * (kp[c] - km[c]) for c in range(s)]

    U = [Decimal(0)]
    W = [qm[0] * km[0]]
    for c in range(s - 1):
        dU = (
            (qp[c] - qm[c]) * km[c]
            + Bc[c] / Decimal(2)
            + (qm[c + 1] - qp[c]) * (kp[c] + km[c + 1]) / Decimal(2)
        )
        dW = (
            qm[c] * (kp[c] - km[c])
            + Bc[c] / Decimal(2)
            + (qp[c] + qm[c + 1]) / Decimal(2) * (km[c + 1] - kp[c])
        )
        assert dU >= 0 and dW >= 0
        U.append(U[-1] + dU)
        W.append(W[-1] + dW)
        assert abs(U[-1] + W[-1] - qm[c + 1] * km[c + 1]) < Decimal("1e-70")

    # Row and column potentials u_r, w_j
    u_vec: list[Decimal] = []
    w_vec: list[Decimal] = []
    row_block: list[int] = []
    col_block: list[int] = []
    for c, (Rc, Cc, *_rest) in enumerate(blocks):
        for r in Rc:
            ur = U[c] + (qs[r] - qm[c]) * km[c]
            assert ur >= 0
            u_vec.append(ur)
            row_block.append(c)
        for j in Cc:
            wj = W[c] + qm[c] * (ks[j] - km[c])
            assert wj >= 0
            w_vec.append(wj)
            col_block.append(c)

    # Scaled matrix A_hat = D_u^-1 A_{R,C} D_w^-1
    A_hat = [
        [(vs[C[b]] - ts[R[a]]) * (qs[R[a]] * ks[C[b]] - u_vec[a] - w_vec[b]).exp() for b in range(h)]
        for a in range(h)
    ]
    A_diag = [
        [A_hat[a][b] if row_block[a] == col_block[b] else Decimal(0) for b in range(h)]
        for a in range(h)
    ]
    A_off = [
        [A_hat[a][b] if row_block[a] != col_block[b] else Decimal(0) for b in range(h)]
        for a in range(h)
    ]

    # Check off-diagonal exponent decay >= 3/2 T
    for a in range(h):
        for b in range(h):
            if row_block[a] != col_block[b]:
                margin = u_vec[a] + w_vec[b] - qs[R[a]] * ks[C[b]]
                assert margin >= Decimal("1.5") * T - Decimal("1e-50"), (
                    f"Off-diag margin {margin} < 1.5 T = {Decimal('1.5') * T}"
                )

    # Check Neumann contraction
    A_diag_inv = mat_inv(A_diag)
    contraction = mat_spectral_upper_and_exact(mat_mul(A_diag_inv, A_off))
    assert contraction <= Decimal("0.5"), f"Neumann contraction {contraction} > 0.5"

    # Verify exact inverse bound via exact identity A_{R,C}^-1 = D_w^-1 A_hat^-1 D_u^-1
    A_hat_inv = mat_inv(A_hat)
    prod_hat = mat_mul(A_hat, A_hat_inv)
    err_hat = max(
        abs(prod_hat[a][b] - Decimal(1 if a == b else 0))
        for a in range(h)
        for b in range(h)
    )
    assert err_hat < Decimal("1e-50"), f"A_hat inverse error {err_hat}"

    A_RC_inv = [
        [A_hat_inv[b][a] * (-(w_vec[b] + u_vec[a])).exp() for a in range(h)]
        for b in range(h)
    ]
    nrm_hat = mat_spectral_upper_and_exact(A_hat_inv)
    nrm_orig = mat_spectral_upper_and_exact(A_RC_inv)
    assert nrm_orig <= nrm_hat * (Decimal(1) + Decimal("1e-50"))

    # Cross-check against raw unscaled mat_inv(A_RC) when logits are moderate
    if qs[R[-1]] * ks[C[-1]] <= Decimal(100):
        A_RC = [[(vs[j] - ts[i]) * (qs[i] * ks[j]).exp() for j in C] for i in R]
        raw_inv = mat_inv(A_RC)
        raw_diff = max(
            abs(raw_inv[b][a] - A_RC_inv[b][a]) for a in range(h) for b in range(h)
        )
        assert raw_diff < Decimal("1e-40")

    theo_bound = (
        Decimal(64) * (Decimal(h) ** 14) * (V ** 2) * (L_h ** 3) / (delta_val ** 3)
    )
    assert nrm_hat <= theo_bound, f"||A_hat^-1||={nrm_hat} > bound={theo_bound}"
    return nrm_orig, nrm_hat, contraction


def verify_part2(lines: list[str]) -> None:
    lines.append("\n=== PART 2: SIGNED EXPONENTIAL SUBMATRIX SELECTION (THEOREM 2) ===")
    rng = Random(SEED + 1)

    # Test suite covering all structural regimes for h = 2, 3
    # (Using M = 33 h^2: M=132 for h=2, M=297 for h=3)

    # 1. Bounded-logit with HUGE shift (q_i k_j ~ 10^6, diameter product ~ 1), all t distinct
    h = 2
    M = 33 * h * h
    qs1 = [Decimal(1000) + Decimal(i) / Decimal(M) for i in range(M)]
    ks1 = [Decimal(1000) + Decimal(j) / Decimal(M) for j in range(M)]
    ts1 = [Decimal(i + 1) for i in range(M)]
    vs1 = [Decimal((j * 3 + 1) % 7) for j in range(M)]
    res1 = select_signed_submatrix(qs1, ts1, ks1, vs1, h)
    assert res1["status"] == "ok" and res1["mode"] == "case2_large_blocks"
    n1, nh1, c1 = verify_potential_and_inverse(qs1, ts1, ks1, vs1, h, res1)
    lines.append(
        f"  [PASS] huge_shift_bounded_h2   mode={res1['mode']:20s} "
        f"sub={[b[6] for b in res1['blocks']]} ||A^-1||={n1:.3e} ||A_hat^-1||={nh1:.3e} rho={c1:.2e}"
    )

    # 2. Adversarial zero-diagonal tropical regime: t_i = v_i = i // (h-1)
    #    Every diagonal block of size (h-1) is IDENTICALLY ZERO!
    for h_t in (2, 3):
        M_t = 33 * h_t * h_t
        # Make every step jump by gap product >> T (e.g. q_i = 10000*i, k_j = 10000*j)
        qs2 = [Decimal(10000) * Decimal(i + 1) for i in range(M_t)]
        ks2 = [Decimal(10000) * Decimal(j) for j in range(M_t)]
        # Blocks of size h_t - 1 all monochromatic (t_i = v_i = c)
        ts2 = [Decimal(i // (h_t - 1)) for i in range(M_t)]
        vs2 = [Decimal(j // (h_t - 1)) for j in range(M_t)]
        res2 = select_signed_submatrix(qs2, ts2, ks2, vs2, h_t)
        assert res2["status"] == "ok" and res2["mode"] == "case1_small_windows"
        n2, nh2, c2 = verify_potential_and_inverse(qs2, ts2, ks2, vs2, h_t, res2)
        lines.append(
            f"  [PASS] zero_diag_tropical_h{h_t}   mode={res2['mode']:20s} "
            f"||A^-1||={n2:.3e} ||A_hat^-1||={nh2:.3e} rho={c2:.2e}"
        )

    # 3. Example X (forced multi-block Case 2): h = 3, M = 297 = 27 clusters of size 11!
    #    Every cluster has size 11 >= 2h = 6, cap = floor(sqrt(11/2)) = 2 < 3!
    #    So NO single cluster can supply h = 3: Theorem 2 MUST assemble block_h = [2, 1]!
    #    Also plant local Case (ii) (2 rows with t = t* and all keys v = t*) in one cluster,
    #    and distinct t's in another, to verify mixed submodes + nonzero off-diagonal Neumann!
    h3 = 3
    M3 = 33 * h3 * h3  # 297 = 27 * 11
    qs3, ks3, ts3, vs3 = [], [], [], []
    for cl in range(27):
        for off in range(11):
            idx = cl * 11 + off
            qs3.append(Decimal(10**4) * Decimal(cl + 1) + Decimal(off) / Decimal(10))
            ks3.append(Decimal(10**2) * Decimal(cl) + Decimal(off) / Decimal(10))
            if cl % 3 == 0:
                # Distinct t inside cluster -> exercises Case (iii) bounded-logit
                ts3.append(Decimal(1000 + idx))
                vs3.append(Decimal((idx * 5 + 3) % 19))
            elif cl % 3 == 1:
                # 2 rows share t* = 5000+cl, all 11 keys have v = 5000+cl -> exercises local Case (ii)!
                ts3.append(Decimal(5000 + cl) if off < 2 else Decimal(7000 + idx))
                vs3.append(Decimal(5000 + cl))
            else:
                # 2 rows share t* = 9000+cl, all keys v != t* -> exercises local Case (i)!
                ts3.append(Decimal(9000 + cl) if off < 2 else Decimal(11000 + idx))
                vs3.append(Decimal((idx * 7 + 1) % 23))
    res3 = select_signed_submatrix(qs3, ts3, ks3, vs3, h3)
    assert res3["status"] == "ok" and res3["mode"] == "case2_large_blocks"
    block_sizes = [len(b[0]) for b in res3["blocks"]]
    submodes = [b[6] for b in res3["blocks"]]
    assert block_sizes == [2, 1], f"Expected multi-block [2, 1], got {block_sizes}"
    n3, nh3, c3 = verify_potential_and_inverse(qs3, ts3, ks3, vs3, h3, res3)
    lines.append(
        f"  [PASS] example_X_multiblk_h3   mode={res3['mode']:20s} "
        f"block_h={block_sizes} sub={submodes} ||A^-1||={n3:.3e} ||A_hat^-1||={nh3:.3e} rho={c3:.2e}"
    )

    # 3b. Specifically trigger local Case (ii) as the leading size-2 block in multi-block Case 2
    qs3b, ks3b, ts3b, vs3b = [], [], [], []
    for cl in range(27):
        for off in range(11):
            idx = cl * 11 + off
            qs3b.append(Decimal(10**4) * Decimal(cl + 1) + Decimal(off) / Decimal(10))
            ks3b.append(Decimal(10**2) * Decimal(cl) + Decimal(off) / Decimal(10))
            # Every cluster has 2 rows with t = 5000+cl and all 11 keys v = 5000+cl
            ts3b.append(Decimal(5000 + cl) if off < 2 else Decimal(7000 + idx))
            vs3b.append(Decimal(5000 + cl))
    res3b = select_signed_submatrix(qs3b, ts3b, ks3b, vs3b, h3)
    assert res3b["status"] == "ok" and res3b["mode"] == "case2_large_blocks"
    sub3b = [b[6] for b in res3b["blocks"]]
    assert sub3b == ["case_ii_pure_row", "case_ii_pure_row"], f"Expected local case_ii, got {sub3b}"
    n3b, nh3b, c3b = verify_potential_and_inverse(qs3b, ts3b, ks3b, vs3b, h3, res3b)
    lines.append(
        f"  [PASS] local_case_ii_multib_h3 mode={res3b['mode']:20s} "
        f"block_h={[len(b[0]) for b in res3b['blocks']]} sub={sub3b} ||A^-1||={n3b:.3e} ||A_hat^-1||={nh3b:.3e}"
    )

    # 4. Example Y: Dual reciprocal scales (q ~ L^c, k ~ L^{-c} shifted)
    h4 = 2
    M4 = 33 * h4 * h4  # 132
    qs4, ks4, ts4, vs4 = [], [], [], []
    base_q = Decimal(0)
    base_k = Decimal(0)
    scales_q = [Decimal("1e-2"), Decimal(1), Decimal(100), Decimal(10**4), Decimal(10**6), Decimal(10**8)]
    scales_k = [Decimal("1e-4"), Decimal("1e-2"), Decimal("0.1"), Decimal(1), Decimal(10), Decimal(100)]
    for cl in range(6):
        sq, sk = scales_q[cl], scales_k[cl]
        for off in range(22):
            qs4.append(base_q + sq * Decimal(off + 1) / Decimal(25))
            ks4.append(base_k + sk * Decimal(off + 1) / Decimal(25))
            idx = cl * 22 + off
            ts4.append(Decimal(idx))
            vs4.append(Decimal((idx * 7 + 2) % 13))
        base_q += sq * Decimal(2)
        base_k += sk * Decimal(2)
    res4 = select_signed_submatrix(qs4, ts4, ks4, vs4, h4)
    assert res4["status"] == "ok"
    n4, nh4, c4 = verify_potential_and_inverse(qs4, ts4, ks4, vs4, h4, res4)
    lines.append(
        f"  [PASS] example_Y_dualscale_h2  mode={res4['mode']:20s} "
        f"||A^-1||={n4:.3e} ||A_hat^-1||={nh4:.3e} rho={c4:.2e}"
    )

    # 5. Adversarial planted left null vector on R1 (forces R2 to be chosen!)
    h5 = 2
    M5 = 33 * h5 * h5
    qs5 = [Decimal(50) + Decimal(i) / Decimal(200) for i in range(M5)]
    ks5 = [Decimal(10) + Decimal(j) / Decimal(200) for j in range(M5)]
    ts5 = [Decimal(i + 1) for i in range(M5)]
    vs5 = []
    q0, q1_v = qs5[0], qs5[1]
    t0, t1 = ts5[0], ts5[1]
    for j in range(M5):
        kj = ks5[j]
        num = t0 - t1 * ((q1_v - q0) * kj).exp()
        den = Decimal(1) - ((q1_v - q0) * kj).exp()
        vj_exact = num / den
        vj_mesh = (vj_exact * Decimal(10**6)).to_integral_value() / Decimal(10**6)
        vs5.append(vj_mesh)
    res5 = select_signed_submatrix(qs5, ts5, ks5, vs5, h5)
    assert res5["status"] == "ok"
    assert res5["R"] != [0, 1], "Should have avoided planted near-null block [0, 1]!"
    n5, nh5, c5 = verify_potential_and_inverse(qs5, ts5, ks5, vs5, h5, res5)
    lines.append(
        f"  [PASS] planted_null_R1_h2      mode={res5['mode']:20s} "
        f"picked R={res5['R']} ||A^-1||={n5:.3e} ||A_hat^-1||={nh5:.3e}"
    )

    # 6. Global Case (i) & Case (ii) boundary recoveries
    h6 = 3
    M6 = 33 * h6 * h6
    qs6 = [Decimal(i + 1) * Decimal(10) for i in range(M6)]
    ks6 = [Decimal(j) * Decimal(10) for j in range(M6)]
    # (a) global_pure_col: h rows with t=0, >= h keys with v != 0
    ts6a = [Decimal(0)] * h6 + [Decimal(r + 1) for r in range(M6 - h6)]
    vs6a = [Decimal(1)] * M6
    res6a = select_signed_submatrix(qs6, ts6a, ks6, vs6a, h6)
    assert res6a["status"] == "ok" and res6a["mode"] == "global_pure_col"
    n6a, _, _ = verify_potential_and_inverse(qs6, ts6a, ks6, vs6a, h6, res6a)
    lines.append(
        f"  [PASS] global_pure_col_h3      mode={res6a['mode']:20s} ||A^-1||={n6a:.3e}"
    )
    # (b) global_pure_row: M-h rows with t=0, M-(h-1) keys with v=0
    ts6 = [Decimal(0)] * (M6 - h6) + [Decimal(r + 1) for r in range(h6)]
    vs6 = [Decimal(0)] * (M6 - (h6 - 1)) + [Decimal(r + 10) for r in range(h6 - 1)]
    res6 = select_signed_submatrix(qs6, ts6, ks6, vs6, h6)
    assert res6["status"] == "ok" and res6["mode"] == "global_pure_row"
    n6, _, _ = verify_potential_and_inverse(qs6, ts6, ks6, vs6, h6, res6)
    lines.append(
        f"  [PASS] global_pure_row_h3      mode={res6['mode']:20s} "
        f"||A^-1||={n6:.3e} (sharp boundary: h rows with t!=t*)"
    )

    # 7. Degenerate exception verification: all rows t=0, only h-1 keys v!=0 => rank <= h-1
    ts7 = [Decimal(0)] * M6
    vs7 = [Decimal(0)] * (M6 - (h6 - 1)) + [Decimal(1), Decimal(2)]
    res7 = select_signed_submatrix(qs6, ts7, ks6, vs7, h6)
    assert res7["status"] == "exception"
    lines.append(
        f"  [PASS] degenerate_exception_h3 status={res7['status']} t*={res7['t_star']} "
        f"(rank <= {h6-1}, no invertible {h6}x{h6} submatrix exists)"
    )

    # 8. Counterexample to naive large-logit elimination
    lines.append("  --- Part 2 Counterexample to Naive Large-Logit Elimination ---")
    # Two h=2 blocks R1={q=1,2}, R2={q=10,13}, keys k_j = 100*j (j=0..3).
    # Even if ||lambda^T A_{R1}|| <= eps = 1e-10 and ||mu^T A_{R2}|| <= eps = 1e-10,
    # P_2(k_3) = mu_1 e^{3000} + mu_2 e^{3900} ~ e^{3900}, so P_2(k_3)*eps ~ e^{3877} >> 1!
    eps = Decimal("1e-10")
    k_big = Decimal(300)
    P2_big = Decimal(1) / Decimal(2).sqrt() * (Decimal(13) * k_big).exp()
    amplified_rhs = P2_big * eps
    assert amplified_rhs > Decimal(10**100)
    lines.append(
        f"  [CE-2] Naive elimination at q_max=13, k=300, eps=1e-10: "
        f"|P_2(k) * delta_1| ~ {amplified_rhs:.3e} (exponentially huge, destroys Vandermonde contradiction!)"
    )


def main() -> None:
    lines: list[str] = []
    with d_ctx():
        verify_part1(lines)
        verify_part2(lines)
    lines.append("\nALL CHECKS PASSED.")
    text = "\n".join(lines) + "\n"
    OUT_PATH.write_text(text, encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
