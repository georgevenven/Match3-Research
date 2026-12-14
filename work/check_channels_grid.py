"""Certified-floor end-to-end check of Lean `DigitJob.run` + `ChannelFilter`.

Simulates exact fixed-point floor semantics (`Grid.q R t = floor(t * S) / S`
with `S = 2^(192*L)`) by reusing certified weights, certified exponentials, and
`MatchKFloorNetwork.bank_int` from `work/check_matchk.py` without editing any
other files in `work/`.

Covers:
  - Arbitrary grid `L = max(2, ceil(log2(max(3*N, (K+1)*(N+1), N*Q, Q, p))))`.
  - Unknown high digits via precomputed prime `p > N, p >= Q` power-sum moments
    and an independent GF(p) Hankel/linear-recurrence algebraic decoder.
  - Shared-head (K+1)-vector Fourier readout (`ChannelLayer`/`ChannelMatrix`)
    with identical query-key scores across all labels and bit-for-bit equality
    against independent `bank_int` calls.
  - One-hot signals, linear forms via `unitize`, exact sums of selected
    `F_a * F_b` with a single complex floor (`ChannelFilter.combine`), packed
    second-layer synthesis (`DigitJob.query`, `DigitJob.key`), per-branch
    rounding (`DigitJob.read`), and separate reuse/strict combination
    (`DigitCounts.join`).
  - Position-free distinct low digits, sorted full-value ranks (`UniqueRank`)
    for unique tokens with repeated lows, and public positions for arbitrary
    duplicates across N=2..5, small Q with K>=2, M=N^3, M=N^4, and carry w=2.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import sys
import time

_WORK_DIR = Path(__file__).resolve().parent
if str(_WORK_DIR) not in sys.path:
    sys.path.insert(0, str(_WORK_DIR))

from check_matchk import (  # noqa: E402
    MatchKFloorNetwork,
    _certify_weights,
    binary_phase_sum,
    format_ratio,
    verify_grid,
)


# ---------------------------------------------------------------------------
# Grid sizing & prime utilities
# ---------------------------------------------------------------------------

def ceil_log2(n: int) -> int:
    assert n >= 1
    return (n - 1).bit_length()


def grid_L(N: int, Q: int, K: int, p: int) -> int:
    top = max(3 * N, (K + 1) * (N + 1), N * Q, Q, p)
    return max(2, ceil_log2(top))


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


def next_prime_at_least(n: int) -> int:
    cand = max(2, n)
    while not is_prime(cand):
        cand += 1
    return cand


# ---------------------------------------------------------------------------
# Independent finite-field GF(p) moment decoder (PaletteMoments / Palette)
# ---------------------------------------------------------------------------

def gf_inv(a: int, p: int) -> int:
    a %= p
    if a == 0:
        raise ZeroDivisionError("Zero is not invertible in GF(p)")
    return pow(a, p - 2, p)


def gf_rank(mat: list[list[int]], p: int) -> int:
    rows = [[v % p for v in row] for row in mat]
    n_rows = len(rows)
    n_cols = len(rows[0]) if n_rows else 0
    r = 0
    for c in range(n_cols):
        piv = None
        for i in range(r, n_rows):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv_p = gf_inv(rows[r][c], p)
        rows[r] = [(v * inv_p) % p for v in rows[r]]
        for i in range(r + 1, n_rows):
            f = rows[i][c]
            if f:
                rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(n_cols)]
        r += 1
        if r == n_rows:
            break
    return r


def gf_solve(mat: list[list[int]], rhs: list[int], p: int) -> list[int]:
    n = len(rhs)
    aug = [[mat[i][j] % p for j in range(n)] + [rhs[i] % p] for i in range(n)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise ValueError("Singular system over GF(p)")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = gf_inv(aug[col][col], p)
        aug[col] = [(v * inv_p) % p for v in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != 0:
                f = aug[row][col]
                aug[row] = [(aug[row][j] - f * aug[col][j]) % p for j in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def poly_eval_mod(coeffs: list[int], x: int, p: int) -> int:
    """Evaluate sum_i coeffs[i] * x^i mod p (coeffs[0] constant, coeffs[-1] leading)."""
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def poly_from_roots_mod(roots: list[int], p: int) -> list[int]:
    """Monic polynomial prod_{r in roots} (X - r) mod p."""
    poly = [1]
    for r in roots:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] = (nxt[i] - c * r) % p
            nxt[i + 1] = (nxt[i + 1] + c) % p
        poly = nxt
    return poly


def precompute_moments(hs: list[int], p: int, K: int) -> list[int]:
    """Exact `PaletteMoments.samples p K h`: sum_j (h_j : ZMod p)^t for t=0..2K-1."""
    return [sum(pow(h, t, p) for h in hs) % p for t in range(2 * K)]


def verify_palette_layer_grid(hs: list[int], p: int, K: int, L: int, moments: list[int]) -> None:
    """Sanity-check `PaletteLayer.correct` fixed-grid mean-and-scale recovery."""
    N = len(hs)
    S = 1 << (192 * L)
    p_j = S // N  # uniform attention weight floor(S / N) on exact 0-score matches
    for t in range(2 * K):
        vals = [pow(h, t, p) for h in hs]
        assert all(v < p <= (1 << L) for v in vals)
        # On the 1/S grid: mean_int = sum_j ((p_j * (v_j * S)) // S) = sum_j p_j * v_j
        mean_int = sum(p_j * v for v in vals)
        scaled = N * mean_int
        exact_sum = sum(vals)
        assert abs(scaled - exact_sum * S) * 4 < S
        rec_sum = (2 * scaled + S) // (2 * S)
        assert rec_sum == exact_sum
        assert rec_sum % p == moments[t]


def decode_palette_from_moments(
    p: int, K: int, Q: int, N: int, moments: list[int]
) -> tuple[list[int], list[int], list[int]]:
    """Algebraic GF(p) decoder recovering unknown support & multiplicities solely
    from the 2K power-sum moments `moments[0..2K-1]`.

    Uses the KxK Hankel matrix rank to find the true support cardinality s <= K,
    solves the invertible sxs Hankel system for the monic linear-recurrence
    (locator) polynomial P(X), tests candidate support values in [0, Q-1] via
    P(a) == 0 mod p, checks complete splitting of P(X), and solves the sxs
    Vandermonde system for multiplicities.
    """
    assert is_prime(p) and p > N and p >= Q and len(moments) == 2 * K
    H_K = [[moments[i + j] % p for j in range(K)] for i in range(K)]
    s = gf_rank(H_K, p)
    assert 1 <= s <= K

    H_s = [[moments[i + j] % p for j in range(s)] for i in range(s)]
    rhs = [(-moments[s + i]) % p for i in range(s)]
    c = gf_solve(H_s, rhs, p)
    poly = c + [1]  # P(X) = X^s + sum_{i=0}^{s-1} c[i] X^i

    # Verify linear recurrence across all 2K moments.
    for t in range(2 * K - s):
        lhs = (moments[t + s] + sum(c[i] * moments[t + i] for i in range(s))) % p
        assert lhs == 0, f"Recurrence failed at t={t}"

    # Test candidate support in {0, ..., Q-1}.
    roots = [a for a in range(Q) if poly_eval_mod(poly, a, p) == 0]
    assert len(roots) == s, f"Expected {s} roots in 0..{Q-1}, found {roots}"
    assert poly_from_roots_mod(roots, p) == poly, "Locator polynomial did not split cleanly"

    # Recover multiplicities via sxs Vandermonde system and verify all 2K moments.
    V = [[pow(r, t, p) for r in roots] for t in range(s)]
    mults = gf_solve(V, moments[:s], p)
    assert all(1 <= m <= N for m in mults) and sum(mults) == N
    for t in range(2 * K):
        recon = sum(mults[idx] * pow(roots[idx], t, p) for idx in range(s)) % p
        assert recon == moments[t], f"Moment {t} mismatch after Vandermonde recovery"

    return roots, mults, poly


# ---------------------------------------------------------------------------
# Cached arbitrary-grid bank reusing check_matchk.MatchKFloorNetwork
# ---------------------------------------------------------------------------

class ArbitraryGridBank(MatchKFloorNetwork):
    """Exact certified-floor Fourier bank for arbitrary `(N, B, L)` reusing
    `check_matchk.MatchKFloorNetwork.bank_int`, `pair_int`, `mass_int`,
    `verify_grid`, and `_certify_weights` without altering `check_matchk.py`.
    """

    def __init__(self, N: int, B: int, L: int) -> None:
        assert N >= 2 and B >= 1 and L >= 2
        assert max(N, B) <= (1 << L)
        self.N, self.M, self.k, self.d = N, B, 1, 0
        self.C = (B + N - 1) // N
        assert B <= self.C * N and self.C <= B
        self.L = L
        self.K, self.S = 48 * L, 1 << (192 * L)
        self.left, self.right = tuple(range(N // 2)), tuple(range(N // 2, N))
        verify_grid(L)
        self.weights, self.weight_prec = _certify_weights(L, direct=False)
        den = 4 * L * B
        self.slopes = [(-h * self.S) // den for h in range(self.K + 1)]
        self._bps = [[binary_phase_sum(L, B, a, b) for b in range(B)] for a in range(B)]
        self._b_cols = [[(p + c * N) % B for p in range(N)] for c in range(self.C)]
        self._exp_cache: dict[int, int] = {0: self.S}
        self._head_weights_cache: dict[tuple[int, tuple[int, ...]], list[tuple[int, list[int], int, list[int]]]] = {}
        self.exp_certified_count = 0
        self.exp_max_prec = 0
        self.zero_reuses = 0
        self.shared_head_calls = 0
        self.shared_head_xchecks = 0
        self.used_by: list[str] = []

    def _get_head_weights(self, a: int, b_vec: list[int]) -> list[tuple[int, list[int], int, list[int]]]:
        """Certified softmax weights `(z_l, p_l, z_r, p_r)` per head `h`, shared
        across all channels and cached by `(a, tuple(b_vec))`."""
        key = (a, tuple(b_vec))
        cached = self._head_weights_cache.get(key)
        if cached is not None:
            return cached
        S = self.S
        S2 = S * S
        ec = self._exp_cache
        left, right = self.left, self.right
        nl, nr = len(left), len(right)
        bps_vec = [self._bps[a][b] for b in b_vec]
        out: list[tuple[int, list[int], int, list[int]]] = []
        for h in range(len(self.weights)):
            slope = self.slopes[h]
            e_l = [ec[sc] if (sc := slope * bps_vec[j]) in ec else self.mass_int(sc) for j in left]
            Z_l = sum(e_l) + nr * S
            z_l = nr * (S2 // Z_l)
            assert z_l > 0
            p_l = [(e_j * S) // Z_l for e_j in e_l]

            e_r = [ec[sc] if (sc := slope * bps_vec[j]) in ec else self.mass_int(sc) for j in right]
            Z_r = sum(e_r) + nl * S
            z_r = nl * (S2 // Z_r)
            assert z_r > 0
            p_r = [(e_j * S) // Z_r for e_j in e_r]
            out.append((z_l, p_l, z_r, p_r))
        self._head_weights_cache[key] = out
        return out

    def bank_vec_int(
        self,
        a: int,
        b_vec: list[int],
        vecs_re: list[list[int]],
        vecs_im: list[list[int]],
    ) -> list[tuple[int, int]]:
        """Shared-head vector Fourier bank (`ChannelLayer.run`/`ChannelMatrix.run`).

        Computes the softmax scores, masses, partition sums, and normalized
        weights ONCE per `(h, half)` and applies them simultaneously to every
        channel in `vecs_re/vecs_im`. All-zero channels reuse exact `(0, 0)`.
        """
        m_ch = len(vecs_re)
        assert len(vecs_im) == m_ch
        active = [
            ch for ch in range(m_ch)
            if any(vecs_re[ch]) or any(vecs_im[ch])
        ]
        self.zero_reuses += m_ch - len(active)
        if not active:
            return [(0, 0)] * m_ch

        self.shared_head_calls += 1
        S = self.S
        left, right = self.left, self.right
        nl, nr = len(left), len(right)
        head_weights = self._get_head_weights(a, b_vec)

        acc_re = [0] * m_ch
        acc_im = [0] * m_ch

        for (wr, wi), (z_l, p_l, z_r, p_r) in zip(self.weights, head_weights):
            for ch in active:
                vre, vim = vecs_re[ch], vecs_im[ch]
                yl_re = yl_im = 0
                for j, p_j in zip(left, p_l):
                    yl_re += (p_j * vre[j]) // S
                    yl_im += (p_j * vim[j]) // S
                lr_re = (nr * yl_re * S) // z_l
                lr_im = (nr * yl_im * S) // z_l

                yr_re = yr_im = 0
                for j, p_j in zip(right, p_r):
                    yr_re += (p_j * vre[j]) // S
                    yr_im += (p_j * vim[j]) // S
                rl_re = (nl * yr_re * S) // z_r
                rl_im = (nl * yr_im * S) // z_r

                m_re = lr_re + rl_re
                m_im = lr_im + rl_im
                acc_re[ch] += wr * m_re - wi * m_im
                acc_im[ch] += wr * m_im + wi * m_re

        return [(acc_re[ch] // S, acc_im[ch] // S) if ch in active else (0, 0) for ch in range(m_ch)]


_BANK_CACHE: dict[tuple[int, int, int], ArbitraryGridBank] = {}


def get_bank(N: int, B: int, L: int) -> ArbitraryGridBank:
    key = (N, B, L)
    if key not in _BANK_CACHE:
        bank = ArbitraryGridBank(N, B, L)
        # Verify zero-input reuse is bit-for-bit exact on this bank.
        zeros = [0] * N
        assert bank.bank_int(1 % B, [j % B for j in range(N)], zeros, zeros) == (0, 0)
        _BANK_CACHE[key] = bank
    return _BANK_CACHE[key]


# ---------------------------------------------------------------------------
# Independent direct oracles (no Fourier, no carry decomposition)
# ---------------------------------------------------------------------------

def oracle_direct_counts(xs: tuple[int, ...], M: int) -> tuple[list[int], list[int]]:
    """Direct O(N^3) ordered-pair oracles for reuse (`policy false`) and strict
    (`policy true`) 3SUM counts modulo M."""
    n = len(xs)
    reuse = [0] * n
    strict = [0] * n
    for i in range(n):
        xi = xs[i]
        r_cnt = s_cnt = 0
        for j in range(n):
            xij = xi + xs[j]
            for k in range(n):
                if (xij + xs[k]) % M == 0:
                    r_cnt += 1
                    if i != j and i != k and j != k:
                        s_cnt += 1
        reuse[i] = r_cnt
        strict[i] = s_cnt
    return reuse, strict


def oracle_channel_target(
    xs: tuple[int, ...], Q: int, D: list[int], w: int, kind: str, row_i: int, ch: int
) -> int:
    """Exact integer count for `ChannelIdentity.pairs`/`singles` on channel `ch`
    (0 = none, a+1 = some a) at row `row_i` for job `(w, kind)`."""
    if ch == 0:
        return 0
    N = len(xs)
    B = 3 * N
    ha = D[ch - 1]
    li = xs[row_i] % N
    hs = [x // N for x in xs]
    ls = [x % N for x in xs]
    cnt = 0
    if kind == "all":
        q_val = (li - w * N) % B
        for j in range(N):
            for k in range(N):
                if (ha + hs[j] + hs[k] + w) % Q == 0 and (q_val + ls[j] + ls[k]) % B == 0:
                    cnt += 1
    elif kind == "target":
        q_val = (2 * li - w * N) % B
        for j in range(N):
            if (ha + ha + hs[j] + w) % Q == 0 and (q_val + ls[j]) % B == 0:
                cnt += 1
    elif kind == "other":
        q_val = (li - w * N) % B
        for j in range(N):
            if (ha + hs[j] + hs[j] + w) % Q == 0 and (q_val + 2 * ls[j]) % B == 0:
                cnt += 1
    else:
        raise ValueError(f"Unknown kind {kind}")
    return cnt


# ---------------------------------------------------------------------------
# Position modes
# ---------------------------------------------------------------------------

def make_positions(xs: tuple[int, ...], pos_mode: str, custom_pos: tuple[int, ...] | None = None) -> list[int]:
    N = len(xs)
    if pos_mode == "distinct_low":
        ls = [x % N for x in xs]
        assert sorted(ls) == list(range(N)), f"distinct_low requires bijective lows, got {ls}"
        return ls
    if pos_mode == "unique_rank":
        assert len(set(xs)) == N, f"unique_rank requires injective xs, got {xs}"
        ls = [x % N for x in xs]
        assert len(set(ls)) < N, f"unique_rank case should have repeated lows, got {ls}"
        order = sorted(xs)
        return [order.index(x) for x in xs]
    if pos_mode == "public_pos":
        assert len(set(xs)) < N, f"public_pos duplicate case should have duplicate tokens, got {xs}"
        pos = list(range(N)) if custom_pos is None else list(custom_pos)
        assert sorted(pos) == list(range(N))
        return pos
    raise ValueError(f"Unknown pos_mode {pos_mode}")


# ---------------------------------------------------------------------------
# Exact `DigitJob.run` + `ChannelFilter` fixed-grid simulator
# ---------------------------------------------------------------------------

@dataclass
class CaseSpec:
    name: str
    N: int
    Q: int
    K: int
    xs: tuple[int, ...]
    pos_mode: str
    regime: str
    note: str
    custom_pos: tuple[int, ...] | None = None


def simulate_digit_jobs(
    bank: ArbitraryGridBank,
    xs: tuple[int, ...],
    Q: int,
    D: list[int],
    pos: list[int],
    verify_shared_head: bool = True,
) -> dict:
    """Exact integer-grid simulation of all 9 `DigitJob.run` jobs
    `(w in {0,1,2}) x (k in {all, target, other})` through `ChannelFilter`."""
    N = bank.N
    B = bank.M
    S = bank.S
    R = 1 << bank.L
    K = len(D)
    M = N * Q
    assert B == 3 * N and bank.C == 3 and len(xs) == N
    assert (K + 1) * (N + 1) <= R and Q <= R and all(0 <= x <= R for x in xs)
    assert sorted(pos) == list(range(N))

    # Reindex inputs by pos^-1 (ChannelNetwork.reindex).
    inv_pos = [0] * N
    for orig_j, p_idx in enumerate(pos):
        inv_pos[p_idx] = orig_j
    x_p = [xs[inv_pos[p_idx]] for p_idx in range(N)]
    h_p = [x // N for x in x_p]
    l_p = [x % N for x in x_p]
    u_p = [D.index(h) for h in h_p]  # Palette.pick D (high N x)
    assert all(D[u_p[p_idx]] == h_p[p_idx] for p_idx in range(N))

    # One-hot signals for Ch K = {none (0), some 0 (1), ..., some (K-1) (K)}.
    vecs_re = [[0] * N] + [[S if u_p[p_idx] == a else 0 for p_idx in range(N)] for a in range(K)]
    vecs_im = [[0] * N for _ in range(K + 1)]

    # Pass 1: shared-head (K+1)-vector Fourier bank for both key schedules.
    # DigitJob.key: all & target use low N x; other uses low N x + low N x.
    b_key_single = [l % B for l in l_p]
    b_key_double = [(2 * l) % B for l in l_p]

    F_single = [bank.bank_vec_int(r, b_key_single, vecs_re, vecs_im) for r in range(B)]
    F_double = [bank.bank_vec_int(r, b_key_double, vecs_re, vecs_im) for r in range(B)]

    if verify_shared_head:
        # Cross-check shared-head vector readout against independent scalar bank_int.
        r_chk = 1 % B
        scalar_single = [bank.bank_int(r_chk, b_key_single, vecs_re[ch], vecs_im[ch]) for ch in range(K + 1)]
        assert F_single[r_chk] == scalar_single, "Pass-1 single-key shared-head mismatch"
        scalar_double = [bank.bank_int(r_chk, b_key_double, vecs_re[ch], vecs_im[ch]) for ch in range(K + 1)]
        assert F_double[r_chk] == scalar_double, "Pass-1 double-key shared-head mismatch"
        bank.shared_head_xchecks += 2 * (K + 1)

    max_norm_sq_bound = (4 * R * R * S) ** 2
    branch_counts: dict[str, list[list[int]]] = {k: [[0] * N for _ in range(3)] for k in ("all", "target", "other")}
    max_target_l1 = -1
    max_target_meta = None
    max_allch_l1 = -1
    max_allch_meta = None
    total_allch_checks = 0
    pass2_xchecked = False

    for kind in ("all", "target", "other"):
        F_src = F_double if kind == "other" else F_single
        for w in (0, 1, 2):
            # Build DigitJob.test Q w k D masks on Ch K.
            # Channel 0 (none) is always empty; channel a+1 (some a) uses pair/single.
            masks: list[list[tuple[int, int]]] = [[]]
            for a in range(K):
                ha = D[a]
                if kind == "all":
                    pairs = [
                        (b + 1, c + 1)
                        for b in range(K)
                        for c in range(K)
                        if (ha + D[b] + D[c] + w) % Q == 0
                    ]
                    masks.append(pairs)
                elif kind == "target":
                    # single: (none, some c) -> unitize(f)[0] * unitize(f)[c+1]
                    singles = [(0, c + 1) for c in range(K) if (ha + ha + D[c] + w) % Q == 0]
                    masks.append(singles)
                else:
                    singles = [(0, c + 1) for c in range(K) if (ha + D[c] + D[c] + w) % Q == 0]
                    masks.append(singles)

            # Local map: unitize + exact sum of selected u_f[idx1]*u_f[idx2] + single complex floor.
            B_re: list[list[int]] = [[0] * B for _ in range(K + 1)]
            B_im: list[list[int]] = [[0] * B for _ in range(K + 1)]
            for r in range(B):
                # unitize: none -> (S, 0), some a -> F_src[r][a+1]
                u_f = [(S, 0)] + F_src[r][1:]
                for g in range(K + 1):
                    mg = masks[g]
                    if not mg:
                        continue
                    s_re = s_im = 0
                    for i1, i2 in mg:
                        r1, im1 = u_f[i1]
                        r2, im2 = u_f[i2]
                        s_re += r1 * r2 - im1 * im2
                        s_im += r1 * im2 + im1 * r2
                    # Single complex floor Grid.qc R (form (w g) (unitize f))
                    q_re, q_im = s_re // S, s_im // S
                    assert q_re * q_re + q_im * q_im <= max_norm_sq_bound
                    B_re[g][r] = q_re
                    B_im[g][r] = q_im

            # Pack into C = 3 slots for secondPort.
            slot_re = [
                [[B_re[g][r] if (r := p_idx + c * N) < B else 0 for p_idx in range(N)] for g in range(K + 1)]
                for c in range(3)
            ]
            slot_im = [
                [[B_im[g][r] if (r := p_idx + c * N) < B else 0 for p_idx in range(N)] for g in range(K + 1)]
                for c in range(3)
            ]

            # DigitJob.query N w k for each pos-indexed row.
            if kind == "target":
                q_p = [(2 * l - w * N) % B for l in l_p]
            else:
                q_p = [(l - w * N) % B for l in l_p]

            # Pass 2: packed synthesis with shared-head vector readout across all K+1 channels.
            stage2: dict[int, list[tuple[int, int]]] = {}
            for q_val in dict.fromkeys(q_p):
                tot_re = [0] * (K + 1)
                tot_im = [0] * (K + 1)
                for c in range(3):
                    res_c = bank.bank_vec_int(q_val, bank._b_cols[c], slot_re[c], slot_im[c])
                    if verify_shared_head and not pass2_xchecked and any(any(v) for v in slot_re[c]):
                        scalar_c = [
                            bank.bank_int(q_val, bank._b_cols[c], slot_re[c][g], slot_im[c][g])
                            for g in range(K + 1)
                        ]
                        assert res_c == scalar_c, "Pass-2 packed shared-head mismatch"
                        bank.shared_head_xchecks += K + 1
                        pass2_xchecked = True
                    for g in range(K + 1):
                        tot_re[g] += res_c[g][0]
                        tot_im[g] += res_c[g][1]
                # Single complex floor after dividing by B = 3*N (Transformer.last / Spectral.apply_eq).
                stage2[q_val] = [(tot_re[g] // B, tot_im[g] // B) for g in range(K + 1)]

            # Verify every row i and all K+1 channels (ChannelFilter.correct),
            # and extract DigitJob.read on row i's color channel.
            for orig_i in range(N):
                p_idx = pos[orig_i]
                q_val = q_p[p_idx]
                row_vec = stage2[q_val]
                assert row_vec[0] == (0, 0), "Channel none must be exact (0, 0)"
                target_g = u_p[p_idx] + 1
                assert D[target_g - 1] == xs[orig_i] // N

                for g in range(K + 1):
                    raw_re, raw_im = row_vec[g]
                    exact_g = oracle_channel_target(xs, Q, D, w, kind, orig_i, g)
                    assert 2 * raw_re + S >= 0
                    rec_g = (2 * raw_re + S) // (2 * S)
                    assert rec_g == exact_g, (
                        f"Channel readout mismatch: kind={kind}, w={w}, i={orig_i}, ch={g}, "
                        f"got={rec_g}, exp={exact_g}"
                    )
                    l1 = abs(raw_re - exact_g * S) + abs(raw_im)
                    assert 2 * l1 < S, f"Residual L1 >= S/2 at kind={kind}, w={w}, i={orig_i}, ch={g}"
                    total_allch_checks += 1
                    if l1 > max_allch_l1:
                        max_allch_l1 = l1
                        max_allch_meta = (kind, w, orig_i, g, exact_g)
                    if g == target_g:
                        branch_counts[kind][w][orig_i] = rec_g
                        if l1 > max_target_l1:
                            max_target_l1 = l1
                            max_target_meta = (kind, w, orig_i, g, exact_g)

    # Separate post-rounding combination (DigitCounts.join) for both reuse and strict modes.
    reuse_out = [0] * N
    strict_out = [0] * N
    self_hits = [1 if (3 * xs[i]) % M == 0 else 0 for i in range(N)]
    for i in range(N):
        a_sum = sum(branch_counts["all"][w][i] for w in (0, 1, 2))
        b_sum = sum(branch_counts["target"][w][i] for w in (0, 1, 2))
        c_sum = sum(branch_counts["other"][w][i] for w in (0, 1, 2))
        reuse_out[i] = a_sum
        strict_val = a_sum + 2 * self_hits[i] - (2 * b_sum + c_sum)
        assert strict_val >= 0
        strict_out[i] = strict_val

    carry_hits = {
        w: (
            sum(branch_counts["all"][w]),
            sum(branch_counts["target"][w]),
            sum(branch_counts["other"][w]),
        )
        for w in (0, 1, 2)
    }

    return {
        "reuse": reuse_out,
        "strict": strict_out,
        "self_hits": self_hits,
        "branch_counts": branch_counts,
        "carry_hits": carry_hits,
        "max_target_l1": max_target_l1,
        "max_target_meta": max_target_meta,
        "max_allch_l1": max_allch_l1,
        "max_allch_meta": max_allch_meta,
        "total_allch_checks": total_allch_checks,
    }


# ---------------------------------------------------------------------------
# Validation test suite
# ---------------------------------------------------------------------------

CASES: list[CaseSpec] = [
    # N = 2
    CaseSpec(
        name="N2_Q3_small_distlow",
        N=2, Q=3, K=2,
        xs=(0, 5),
        pos_mode="distinct_low",
        regime="small_Q",
        note="N=2, small Q=3, K=#S=2, p=Q=3, distinct lows, 3-torsion self-hit",
    ),
    CaseSpec(
        name="N2_Q8_N4_dup",
        N=2, Q=8, K=2,
        xs=(11, 11),
        pos_mode="public_pos",
        custom_pos=(1, 0),
        regime="N4",
        note="N=2, M=N^4=16, K=2>#S=1, duplicate tokens, non-id public pos",
    ),
    # N = 3
    CaseSpec(
        name="N3_Q4_small_distlow",
        N=3, Q=4, K=3,
        xs=(2, 4, 6),
        pos_mode="distinct_low",
        regime="small_Q",
        note="N=3, small even Q=4, K=#S=3, distinct lows, strict+reuse+3-torsion",
    ),
    CaseSpec(
        name="N3_Q5_small_hardneg",
        N=3, Q=5, K=2,
        xs=(0, 3, 5),
        pos_mode="unique_rank",
        regime="small_Q",
        note="N=3, small Q=5, K=#S=2, p=Q=5, repeated lows, hard-neg strict=0 & reuse>0 (w=2 self-hit)",
    ),
    CaseSpec(
        name="N3_Q9_N3_rank_w2",
        N=3, Q=9, K=3,
        xs=(2, 8, 17),
        pos_mode="unique_rank",
        regime="N3",
        note="N=3, M=N^3=27, K=#S=3, unique tokens/repeated lows (2,2,2), strict carry w=2",
    ),
    CaseSpec(
        name="N3_Q27_N4_dup_w2",
        N=3, Q=27, K=3,
        xs=(26, 26, 29),
        pos_mode="public_pos",
        custom_pos=(2, 0, 1),
        regime="N4",
        note="N=3, M=N^4=81, K=3>#S=2, duplicate tokens, strict carry w=2",
    ),
    # N = 4
    CaseSpec(
        name="N4_Q3_small_distlow",
        N=4, Q=3, K=3,
        xs=(2, 5, 8, 11),
        pos_mode="distinct_low",
        regime="small_Q",
        note="N=4, small Q=3 (3|Q, p>N>Q), K=#S=3, distinct lows, carry 0/1/2 + strict + self-hit",
    ),
    CaseSpec(
        name="N4_Q16_N3_rank_w2",
        N=4, Q=16, K=4,
        xs=(2, 15, 34, 47),
        pos_mode="unique_rank",
        regime="N3",
        note="N=4, M=N^3=64 (even Q two-root other), K=#S=4, repeated lows (2,3,2,3), strict+diag carry w=2",
    ),
    CaseSpec(
        name="N4_Q64_N4_dup_w2",
        N=4, Q=64, K=4,
        xs=(3, 99, 99, 154),
        pos_mode="public_pos",
        custom_pos=(3, 1, 0, 2),
        regime="N4",
        note="N=4, M=N^4=256, K=4>#S=3 (0 in S + padding), duplicates, strict carry w=2",
    ),
    CaseSpec(
        name="N4_Q64_N4_distlow_K4",
        N=4, Q=64, K=4,
        xs=(2, 45, 84, 127),
        pos_mode="distinct_low",
        regime="N4",
        note="N=4, M=N^4=256, K=#S=4=N, distinct lows, strict w=1 + diag w=2, reuses (4,12,8) bank",
    ),
    # N = 5
    CaseSpec(
        name="N5_Q3_small_distlow",
        N=5, Q=3, K=3,
        xs=(0, 2, 6, 13, 14),
        pos_mode="distinct_low",
        regime="small_Q",
        note="N=5, small Q=3 (3|Q), K=#S=3, distinct lows, strict w=1, diag w=2, self-hit",
    ),
    CaseSpec(
        name="N5_Q4_small_dup_w2",
        N=5, Q=4, K=4,
        xs=(4, 4, 12, 14, 19),
        pos_mode="public_pos",
        custom_pos=(4, 2, 0, 3, 1),
        regime="small_Q",
        note="N=5, small Q=4, K=4>#S=3 (0 in S + padding), duplicates, strict carry w=2",
    ),
    CaseSpec(
        name="N5_Q25_N3_rank_w2",
        N=5, Q=25, K=4,
        xs=(14, 39, 72, 73, 103),
        pos_mode="unique_rank",
        regime="N3",
        note="N=5, M=N^3=125, K=#S=4, unique tokens/repeated lows (4,4,2,3,3), strict carry w=2",
    ),
    CaseSpec(
        name="N5_Q125_N4_rank_w2",
        N=5, Q=125, K=5,
        xs=(104, 214, 307, 418, 603),
        pos_mode="unique_rank",
        regime="N4",
        note="N=5, M=N^4=625, K=#S=5=N, unknown sparse highs, repeated lows, strict carry w=2",
    ),
    CaseSpec(
        name="N5_Q125_N4_dup_w2",
        N=5, Q=125, K=4,
        xs=(19, 19, 587, 304, 304),
        pos_mode="public_pos",
        custom_pos=(2, 4, 1, 0, 3),
        regime="N4",
        note="N=5, M=N^4=625, K=4>#S=3, duplicates, strict carry w=2, reuses (5,15,10) bank",
    ),
]


# ---------------------------------------------------------------------------
# Main driver & report
# ---------------------------------------------------------------------------

def main() -> int:
    t0 = time.perf_counter()
    cases = CASES

    tot_rows = tot_branch_readouts = tot_allch_readouts = 0
    tot_reuse_pos = tot_strict_pos = tot_strict_zero = 0
    tot_reuse_ne_strict = tot_self_hits = 0
    tot_carry_all = [0, 0, 0]
    tot_carry_tgt = [0, 0, 0]
    tot_carry_oth = [0, 0, 0]
    strict_w2_cases = 0
    k_eq_s_cases = 0
    k_gt_s_cases = 0
    pos_mode_counts: Counter[str] = Counter()
    regime_counts: Counter[str] = Counter()
    n_values: set[int] = set()

    g_tgt_num, g_tgt_den, g_tgt_meta = -1, 1, None
    g_all_num, g_all_den, g_all_meta = -1, 1, None

    case_lines: list[str] = []

    for c in cases:
        tc = time.perf_counter()
        N, Q, K, xs = c.N, c.Q, c.K, c.xs
        M = N * Q
        assert N >= 2 and Q >= 1 and K >= 1 and len(xs) == N
        assert all(0 <= x < M for x in xs)

        hs = [x // N for x in xs]
        true_S = sorted(set(hs))
        assert len(true_S) <= K

        # Choose prime p > N and p >= Q, compute grid L.
        p = next_prime_at_least(max(N + 1, Q))
        assert is_prime(p) and p > N and p >= Q
        L = grid_L(N, Q, K, p)
        B = 3 * N

        # Precompute GF(p) moments, verify PaletteLayer grid recovery, and
        # algebraically decode unknown palette purely from moments.
        moments = precompute_moments(hs, p, K)
        verify_palette_layer_grid(hs, p, K, L, moments)
        rec_S, rec_mults, _poly = decode_palette_from_moments(p, K, Q, N, moments)
        assert rec_S == true_S, f"{c.name}: decoded palette {rec_S} != {true_S}"
        assert dict(zip(rec_S, rec_mults)) == dict(Counter(hs))

        # Construct Palette.listOf K S (0-padded when |S| < K).
        D = [rec_S[a] if a < len(rec_S) else 0 for a in range(K)]
        assert all(0 <= d < Q for d in D) and all(h in D for h in hs)

        # Position assignment for this case's regime.
        pos = make_positions(xs, c.pos_mode, c.custom_pos)

        # Cached arbitrary-grid bank.
        bank = get_bank(N, B, L)
        bank.used_by.append(c.name)

        # Exact floor simulation of all 9 DigitJob.run + ChannelFilter branches.
        sim = simulate_digit_jobs(bank, xs, Q, D, pos, verify_shared_head=True)

        # Independent direct O(N^3) ordered-pair oracles.
        exp_reuse, exp_strict = oracle_direct_counts(xs, M)
        assert sim["reuse"] == exp_reuse, f"{c.name}: reuse got={sim['reuse']}, exp={exp_reuse}"
        assert sim["strict"] == exp_strict, f"{c.name}: strict got={sim['strict']}, exp={exp_strict}"

        # Theoretical Lean bound: 1/R^5 + 1/R^4 (ChannelRead.transfer + ChannelMargins.bound).
        R = 1 << L
        S = bank.S
        bound_num = R + 1
        bound_den = R ** 5
        assert sim["max_allch_l1"] * bound_den <= bound_num * S, (
            f"{c.name}: residual exceeded Lean bound 1/R^5 + 1/R^4"
        )

        # Bookkeeping.
        dt = time.perf_counter() - tc
        n_values.add(N)
        pos_mode_counts[c.pos_mode] += 1
        regime_counts[c.regime] += 1
        k_eq_s_cases += int(K == len(rec_S))
        k_gt_s_cases += int(K > len(rec_S))
        tot_rows += N
        tot_branch_readouts += 9 * N
        tot_allch_readouts += sim["total_allch_checks"]
        tot_reuse_pos += sum(v > 0 for v in exp_reuse)
        tot_strict_pos += sum(v > 0 for v in exp_strict)
        tot_strict_zero += sum(v == 0 for v in exp_strict)
        tot_reuse_ne_strict += sum(r != s for r, s in zip(exp_reuse, exp_strict))
        tot_self_hits += sum(sim["self_hits"])

        for w in (0, 1, 2):
            ca, ct, co = sim["carry_hits"][w]
            tot_carry_all[w] += ca
            tot_carry_tgt[w] += ct
            tot_carry_oth[w] += co

        # Count strict carry-2 hits directly for coverage confirmation.
        strict_w2 = 0
        for i in range(N):
            for j in range(N):
                for k_idx in range(N):
                    if i != j and i != k_idx and j != k_idx:
                        if (xs[i] + xs[j] + xs[k_idx]) % M == 0 and (xs[i] % N + xs[j] % N + xs[k_idx] % N) == 2 * N:
                            strict_w2 += 1
        strict_w2_cases += int(strict_w2 > 0)

        if sim["max_target_l1"] * g_tgt_den > g_tgt_num * S:
            g_tgt_num, g_tgt_den = sim["max_target_l1"], S
            g_tgt_meta = (c.name, N, Q, K, L, sim["max_target_meta"])
        if sim["max_allch_l1"] * g_all_den > g_all_num * S:
            g_all_num, g_all_den = sim["max_allch_l1"], S
            g_all_meta = (c.name, N, Q, K, L, sim["max_allch_meta"])

        w2_a, w2_t, w2_o = sim["carry_hits"][2]
        case_lines.append(
            f"- {c.name}: N={N}, Q={Q}, M={M}, K={K} (#S={len(rec_S)}), p={p}, L={L} (S=2^{192*L}), "
            f"pos={c.pos_mode}, regime={c.regime} | {c.note}"
        )
        case_lines.append(
            f"    xs={list(xs)}, S_rec={rec_S}, D={D}, pos={pos}"
        )
        case_lines.append(
            f"    reuse={sim['reuse']}, strict={sim['strict']}, self_hits={sim['self_hits']}, "
            f"w2_hits=(all={w2_a}, tgt={w2_t}, oth={w2_o}, strict_w2={strict_w2}), "
            f"max_L1={format_ratio(sim['max_target_l1'], S)} (allch={format_ratio(sim['max_allch_l1'], S)}, "
            f"bits={sim['max_allch_l1'].bit_length()}/{192*L}), {dt:.2f}s"
        )

    assert g_tgt_meta is not None and g_all_meta is not None
    bank_lines: list[str] = []
    tot_shared_calls = tot_shared_xchecks = tot_zero_reuses = tot_exp_cert = 0
    for (N, B, L), bank in sorted(_BANK_CACHE.items()):
        tot_shared_calls += bank.shared_head_calls
        tot_shared_xchecks += bank.shared_head_xchecks
        tot_zero_reuses += bank.zero_reuses
        tot_exp_cert += bank.exp_certified_count
        bank_lines.append(
            f"- (N={N}, B={B}, L={L}): C={bank.C}, K_w={bank.K}, S=2^{192*L}, "
            f"w_prec={bank.weight_prec}b, exp_cert={bank.exp_certified_count} (max={bank.exp_max_prec}b), "
            f"shared_calls={bank.shared_head_calls}, scalar_xchecks={bank.shared_head_xchecks}, "
            f"zero_reuses={bank.zero_reuses}, cases={len(bank.used_by)}"
        )

    tn, tN, tQ, tK, tL, tsub = g_tgt_meta
    an, aN, aQ, aK, aL, asub = g_all_meta
    elapsed = time.perf_counter() - t0

    report = "\n".join([
        "Fixed-grid DigitJob.run + ChannelFilter certified-floor check (check_channels_grid.py)",
        "======================================================================================",
        "Status: PASS",
        f"Elapsed: {elapsed:.2f}s | Cases: {len(cases)} | Cached banks: {len(_BANK_CACHE)} | N covered: {sorted(n_values)}",
        f"Rows: {tot_rows} | Target branch readouts (9*N): {tot_branch_readouts} | All-(K+1)-channel readouts: {tot_allch_readouts}",
        f"Modes: reuse_pos={tot_reuse_pos}, strict_pos={tot_strict_pos}, strict_zero={tot_strict_zero}, "
        f"reuse!=strict rows={tot_reuse_ne_strict}, self_hits={tot_self_hits}",
        f"Coverage: pos_modes={dict(pos_mode_counts)}, regimes={dict(regime_counts)}, "
        f"K==#S cases={k_eq_s_cases}, K>#S cases={k_gt_s_cases}, strict_w2_cases={strict_w2_cases}",
        f"Carry branch totals (w=0,1,2): all={tot_carry_all}, target={tot_carry_tgt}, other={tot_carry_oth}",
        f"Algebraic GF(p) moment decoder: {len(cases)}/{len(cases)} exact support & multiplicity recoveries (0 mismatches; PaletteLayer grid verified)",
        f"Shared-head & zero-reuse sanity: {tot_shared_calls} shared-head vector calls, "
        f"{tot_shared_xchecks} bit-for-bit scalar bank_int cross-checks (0 diffs), "
        f"{tot_zero_reuses} exact zero-channel reuses, {tot_exp_cert} certified exps",
        "Checks: DigitJob.run + ChannelFilter single-floor combine, unitize linear forms, packed synthesis, "
        "per-branch rounding, separate reuse/strict join vs O(N^3) oracle, 2*L1 < S, L1/S <= 1/R^5 + 1/R^4",
        "",
        "Cached arbitrary-grid banks:",
        *bank_lines,
        "",
        "Validation case results:",
        *case_lines,
        "",
        f"Largest DigitJob.read residual L1: {format_ratio(g_tgt_num, g_tgt_den)} "
        f"(bits={g_tgt_num.bit_length()}/{192*tL}, L={tL}, 2*num<S={2*g_tgt_num < g_tgt_den}, "
        f"case={tn}, N={tN}, Q={tQ}, K={tK}, detail={tsub})",
        f"Largest all-channel residual L1:   {format_ratio(g_all_num, g_all_den)} "
        f"(bits={g_all_num.bit_length()}/{192*aL}, L={aL}, 2*num<S={2*g_all_num < g_all_den}, "
        f"case={an}, N={aN}, Q={aQ}, K={aK}, detail={asub})",
    ]) + "\n"

    (_WORK_DIR / "channels_grid_results.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
