"""Fast, deterministic NumPy/stdlib generators and oracle for Boolean ALL-OUTPUT Match3.

Problem definition (Boolean ALL-OUTPUT Match3, reuse allowed):
Given a sequence x in {0, ..., M - 1}^n, the Boolean label vector y in {False, True}^n is
    y[i] = exists j, k in {0, ..., n - 1} such that (x[i] + x[j] + x[k]) % M == 0,
where index reuse is allowed (j and k may equal one another or i).

Public API:
    FAMILIES: tuple of supported family names.
    oracle(x, modulus) -> np.ndarray[bool]
    make_split(n: int, family: str, size: int, seed: int) -> tuple[np.ndarray, np.ndarray, int]
"""

from __future__ import annotations

import math
from typing import Tuple

import numpy as np

FAMILIES: Tuple[str, ...] = (
    "iid_small",
    "iid_large",
    "small",
    "lift",
    "large",
    "matched_large",
)

# Upper modulus threshold for exact FFT circular-convolution oracle on presence tables.
# For M <= 2048, the maximum convolution entry is <= 2048, so float64 roundoff is < 1e-11 << 0.5.
_SMALL_MODULUS_FFT_LIMIT = 2048

# Filter bounds on per-example positive fraction y.mean(axis=1) for 'small', 'lift', 'matched_large'.
_MIN_POS_FRAC = 0.2
_MAX_POS_FRAC = 0.8


def small_distinct_count(n: int) -> int:
    """Return the distinct-value count d ~ sqrt(2 * M * ln 2) for M = 2 * n."""
    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}")
    m_small = 2 * n
    d = int(round(math.sqrt(2.0 * m_small * math.log(2.0))))
    return max(1, min(n, d))


def _oracle_python_big_modulus(x_mod: np.ndarray, modulus: int) -> np.ndarray:
    """Exact fallback oracle for huge moduli (> 2**62) using arbitrary-precision Python ints."""
    b_size, n = x_mod.shape
    y = np.zeros((b_size, n), dtype=np.bool_)
    m = int(modulus)
    for r in range(b_size):
        row = [int(v) for v in x_mod[r]]
        uniq = sorted(set(row))
        uniq_set = set(uniq)
        pos_vals = set()
        d = len(uniq)
        for j in range(d):
            uj = uniq[j]
            for k in range(j, d):
                uk = uniq[k]
                target = (-(uj + uk)) % m
                if target in uniq_set:
                    pos_vals.add(uj)
                    pos_vals.add(uk)
                    pos_vals.add(target)
        if pos_vals:
            for i, v in enumerate(row):
                if v in pos_vals:
                    y[r, i] = True
    return y


def oracle(x: np.ndarray, modulus: int) -> np.ndarray:
    """Compute exact Boolean ALL-OUTPUT Match3 labels (reuse allowed) on [batch, n] or [n].

    Independent of generator assumptions: works for arbitrary integer inputs (reduced mod `modulus`),
    arbitrary duplicates, and arbitrary positive `modulus`.

    Args:
        x: Integer array of shape [batch, n] (or [n]).
        modulus: Positive integer modulus M.

    Returns:
        Boolean ndarray of the same shape as `x`.
    """
    m = int(modulus)
    if m <= 0:
        raise ValueError(f"modulus must be positive, got {modulus}")

    x_arr = np.asarray(x)
    if x_arr.ndim not in (1, 2):
        raise ValueError(f"x must be 1D or 2D, got shape {x_arr.shape}")
    if not np.issubdtype(x_arr.dtype, np.integer):
        raise TypeError(f"x must have an integer dtype, got {x_arr.dtype}")

    squeeze = x_arr.ndim == 1
    if squeeze:
        x_2d = x_arr[None, :]
    else:
        x_2d = x_arr

    b_size, n = x_2d.shape
    if b_size == 0 or n == 0:
        out = np.zeros((b_size, n), dtype=np.bool_)
        return out[0] if squeeze else out

    if m == 1:
        out = np.ones((b_size, n), dtype=np.bool_)
        return out[0] if squeeze else out

    if m > (1 << 62):
        x_mod = np.mod(x_2d.astype(object, copy=False), m)
        out = _oracle_python_big_modulus(x_mod, m)
        return out[0] if squeeze else out

    x_mod = np.mod(x_2d.astype(np.int64, copy=False), m)

    if n == 1:
        # Only triple is (x[0], x[0], x[0]): 3 * x[0] == 0 (mod m)
        s = x_mod + x_mod
        np.subtract(s, m, out=s, where=(s >= m))
        s += x_mod
        np.subtract(s, m, out=s, where=(s >= m))
        out = s == 0
        return out[0] if squeeze else out

    # Fast exact path for small M via circular convolution of binary presence vectors.
    if m <= _SMALL_MODULUS_FFT_LIMIT:
        out = np.empty((b_size, n), dtype=np.bool_)
        chunk_size = min(b_size, max(1, 524288 // m))
        for start in range(0, b_size, chunk_size):
            end = min(start + chunk_size, b_size)
            c = end - start
            xc = x_mod[start:end]
            rows = np.arange(c)[:, None]
            present = np.zeros((c, m), dtype=np.float64)
            present[rows, xc] = 1.0
            freq = np.fft.rfft(present, axis=1)
            conv = np.fft.irfft(freq * freq, n=m, axis=1)
            sum_present = conv > 0.5
            neg = np.where(xc == 0, 0, m - xc)
            out[start:end] = sum_present[rows, neg]
        return out[0] if squeeze else out

    # General large-M path: exact sorted distinct-value compaction + bloom filter + searchsorted.
    # For any valid triple {a, b, c} sorted as 0 <= a <= b <= c < m, checking pairs (j <= k)
    # with target = (-(u_j + u_k)) % m satisfying u_k <= target <= u_max finds every valid triple
    # at least once (when u_j = a, u_k = b, target = c) and marks all three values.
    out = np.zeros((b_size, n), dtype=np.bool_)
    use_i32 = m < (1 << 30)
    dtype_w = np.int32 if use_i32 else np.int64
    m_w = dtype_w(m)

    # Keep c * m < 2**61 so shifted flat searchsorted never overflows int64.
    base_chunk = 32 if n >= 64 else (64 if n >= 32 else 128)
    max_chunk = max(1, min(base_chunk, (1 << 61) // m))

    # Bloom filter parameters (exact: zero false negatives; all positives verified by searchsorted).
    bloom_bits = 2048
    bloom_mask = bloom_bits - 1

    # Cache triu_indices by width to avoid regenerating every chunk.
    triu_cache: dict[int, Tuple[np.ndarray, np.ndarray]] = {}

    for start in range(0, b_size, max_chunk):
        end = min(start + max_chunk, b_size)
        c = end - start
        xc_i64 = x_mod[start:end]
        xc = xc_i64.astype(dtype_w, copy=False)
        u = np.sort(xc, axis=1)

        has_dups = bool(np.any(u[:, 1:] == u[:, :-1]))
        if has_dups:
            is_new = np.empty((c, n), dtype=np.bool_)
            is_new[:, 0] = True
            is_new[:, 1:] = u[:, 1:] != u[:, :-1]
            counts = is_new.sum(axis=1)
            d_w = int(counts.max())
            r_idx, col_idx = np.nonzero(is_new)
            vals = u[r_idx, col_idx]
            offs = np.cumsum(counts) - counts
            pos_in_row = np.arange(vals.size) - np.repeat(offs, counts)
            # Pad right tail with each row's maximum value to preserve sorted order.
            u_work = np.broadcast_to(u[:, -1:], (c, d_w)).copy()
            u_work[r_idx, pos_in_row] = vals
        else:
            u_work = u
            d_w = n
            counts = None

        if d_w not in triu_cache:
            triu_cache[d_w] = np.triu_indices(d_w)
        iu, ju = triu_cache[d_w]

        s = u_work[:, iu]
        s += u_work[:, ju]
        np.subtract(s, m_w, out=s, where=(s >= m_w))
        targets = m_w - s
        targets[s == 0] = 0

        if d_w >= 24:
            rows_col = np.arange(c)[:, None]
            bloom = np.zeros((c, bloom_bits), dtype=np.bool_)
            bloom[rows_col, u_work & bloom_mask] = True
            cand = bloom[rows_col, targets & bloom_mask]
            cand &= targets >= u_work[:, ju]
            cand &= targets <= u_work[:, -1:]
        else:
            cand = (targets >= u_work[:, ju]) & (targets <= u_work[:, -1:])

        rk, pk = np.nonzero(cand)
        if rk.size == 0:
            continue

        offsets = (np.arange(c, dtype=np.int64) * m)[:, None]
        u_flat = (u_work.astype(np.int64) + offsets).ravel()
        tq = targets[rk, pk].astype(np.int64) + rk.astype(np.int64) * m

        idx = np.searchsorted(u_flat, tq, side="left")
        valid = idx < u_flat.size
        idx_safe = np.where(valid, idx, 0)
        matched = valid & (u_flat[idx_safe] == tq)
        if not np.any(matched):
            continue

        hit = np.zeros(u_flat.size, dtype=np.bool_)
        hit[idx_safe[matched]] = True
        mr = rk[matched]
        mp = pk[matched]
        base = mr * d_w
        hit[base + iu[mp]] = True
        hit[base + ju[mp]] = True

        if has_dups:
            # The only duplicates in u_work[r] are padded copies of u_work[r, counts[r] - 1]
            # at positions >= counts[r] - 1. Propagate any hit in that tail back to its first index.
            hit_2d = hit.reshape(c, d_w)
            pad_mask = np.arange(d_w)[None, :] >= (counts[:, None] - 1)
            any_last = (hit_2d & pad_mask).any(axis=1)
            hit_2d[np.arange(c), counts - 1] |= any_last

        x_flat = (xc_i64 + offsets).ravel()
        pos = np.searchsorted(u_flat, x_flat, side="left")
        out[start:end] = hit[pos].reshape(c, n)

    return out[0] if squeeze else out


def _sample_balanced_multiplicities(
    rng: np.random.Generator, batch_size: int, n: int, d: int
) -> np.ndarray:
    """Sample balanced randomized multiplicities summing to n across d distinct values.

    Every value receives at least 1 occurrence. Multiplicities stay tightly centered within +/-1
    of round(n / d) to avoid boundary-selection class-multiplicity leakage while remaining
    genuinely randomized across rows.
    """
    q, r = divmod(n, d)
    counts = np.full((batch_size, d), q, dtype=np.int64)
    if r > 0:
        extra = np.zeros((batch_size, d), dtype=np.int64)
        extra[:, :r] = 1
        counts += rng.permuted(extra, axis=1)

    center = int(round(n / d))
    if d >= 2 and (center >= 3 or (r == 0 and q >= 2)):
        lo_c = max(1, center - 1)
        hi_c = center + 1
        n_swaps = max(1, d // 3) if center >= 3 else 1
        rows = np.arange(batch_size)
        for _ in range(n_swaps):
            src = rng.integers(0, d, size=batch_size)
            dst = rng.integers(0, d, size=batch_size)
            ok = (src != dst) & (counts[rows, src] > lo_c) & (counts[rows, dst] < hi_c)
            counts[rows[ok], src[ok]] -= 1
            counts[rows[ok], dst[ok]] += 1

    return counts


def _expand_and_shuffle(
    rng: np.random.Generator, vals: np.ndarray, counts: np.ndarray, n: int
) -> np.ndarray:
    """Expand [B, d] distinct values with [B, d] multiplicities to [B, n] and shuffle each row."""
    b_size = vals.shape[0]
    expanded = np.repeat(vals.ravel(), counts.ravel()).reshape(b_size, n)
    return rng.permuted(expanded, axis=1)


def _expand_and_shuffle_pair(
    rng: np.random.Generator,
    vals: np.ndarray,
    y_vals: np.ndarray,
    counts: np.ndarray,
    n: int,
) -> Tuple[np.ndarray, np.ndarray]:
    """Expand values and labels with multiplicities and apply identical per-row random shuffles."""
    b_size = vals.shape[0]
    counts_flat = counts.ravel()
    x_exp = np.repeat(vals.ravel(), counts_flat).reshape(b_size, n)
    y_exp = np.repeat(y_vals.ravel(), counts_flat).reshape(b_size, n)
    perm = rng.permuted(np.broadcast_to(np.arange(n), (b_size, n)), axis=1)
    rows = np.arange(b_size)[:, None]
    return x_exp[rows, perm], y_exp[rows, perm]


def _sample_distinct_small_universe(
    rng: np.random.Generator, batch_size: int, m: int, d: int
) -> np.ndarray:
    """Sample [batch_size, d] rows of d distinct values uniformly without replacement from Z_m."""
    base = np.broadcast_to(np.arange(m, dtype=np.int64), (batch_size, m))
    return rng.permuted(base, axis=1)[:, :d].copy()


def _binomial_weights(total: int, prob: float, support: np.ndarray) -> np.ndarray:
    """Normalized Binomial(total, prob) probability weights restricted to `support`."""
    p = min(max(prob, 1e-6), 1.0 - 1e-6)
    log_p = math.log(p)
    log_1mp = math.log(1.0 - p)
    lg_tot = math.lgamma(total + 1)
    logw = np.array(
        [
            lg_tot
            - math.lgamma(int(k) + 1)
            - math.lgamma(total - int(k) + 1)
            + int(k) * log_p
            + (total - int(k)) * log_1mp
            for k in support
        ],
        dtype=np.float64,
    )
    w = np.exp(logw - logw.max())
    w /= w.sum()
    return w


def _make_small(n: int, size: int, seed: int) -> Tuple[np.ndarray, np.ndarray, int]:
    m = 2 * n
    d = small_distinct_count(n)
    if size == 0:
        return np.empty((0, n), dtype=np.int64), np.empty((0, n), dtype=np.bool_), m

    rng = np.random.default_rng(seed)
    x_out = np.empty((size, n), dtype=np.int64)
    y_out = np.empty((size, n), dtype=np.bool_)

    collected = 0
    max_attempts = 2000
    chunk_cap = 2048

    for _ in range(max_attempts):
        need = size - collected
        if need <= 0:
            break
        # Oversample modestly to absorb [0.2, 0.8] rejection while bounding peak RAM.
        batch = min(chunk_cap, max(64, int(math.ceil(need * 1.65))))
        vals = _sample_distinct_small_universe(rng, batch, m, d)
        y_vals = oracle(vals, m)
        counts = _sample_balanced_multiplicities(rng, batch, n, d)
        pos_frac = (y_vals * counts).sum(axis=1) / float(n)
        keep = (pos_frac >= _MIN_POS_FRAC) & (pos_frac <= _MAX_POS_FRAC)
        if not np.any(keep):
            continue

        vals_k = vals[keep]
        y_vals_k = y_vals[keep]
        counts_k = counts[keep]
        take = min(need, vals_k.shape[0])
        x_shuf, y_shuf = _expand_and_shuffle_pair(
            rng, vals_k[:take], y_vals_k[:take], counts_k[:take], n
        )
        x_out[collected : collected + take] = x_shuf
        y_out[collected : collected + take] = y_shuf
        collected += take

    if collected < size:
        raise RuntimeError(
            f"'small' family failed to collect {size} valid examples for n={n}, d={d}, M={m} "
            f"within {max_attempts} chunks (collected {collected})."
        )
    return x_out, y_out, m


def _make_large(n: int, size: int, seed: int) -> Tuple[np.ndarray, np.ndarray, int]:
    if n < 3:
        raise ValueError(f"'large' family requires n >= 3 to plant a triple, got n={n}")
    m = n**4
    if size == 0:
        return np.empty((0, n), dtype=np.int64), np.empty((0, n), dtype=np.bool_), m

    t_cap = n // 3
    t_lo = max(1, int(math.ceil(_MIN_POS_FRAC * n / 3.0)))
    t_hi = min(t_cap, int(math.floor(_MAX_POS_FRAC * n / 3.0)))
    if t_lo > t_hi:
        t_lo = 1
        t_hi = t_cap
    t_support = np.arange(t_lo, t_hi + 1, dtype=np.int64)
    p_binom = (n / 6.0) / float(t_cap)
    t_weights = _binomial_weights(t_cap, p_binom, t_support)

    rng = np.random.default_rng(seed)
    x_out = np.empty((size, n), dtype=np.int64)
    y_out = np.empty((size, n), dtype=np.bool_)

    collected = 0
    max_attempts = 2000
    # Bound working memory to a few MB per chunk even at n=128.
    chunk_cap = 512 if n >= 64 else 1024
    col_idx = np.arange(n, dtype=np.int64)[None, :]

    for _ in range(max_attempts):
        need = size - collected
        if need <= 0:
            break
        # Rejection rate is very small (~2% at n=16, ~0.2% at n=128).
        batch = min(chunk_cap, max(32, int(math.ceil(need * 1.08))))
        t_counts = rng.choice(t_support, size=batch, p=t_weights)
        t_max = int(t_counts.max())

        a = rng.integers(0, m, size=(batch, t_max), dtype=np.int64)
        b = rng.integers(0, m, size=(batch, t_max), dtype=np.int64)
        s = a + b
        np.subtract(s, m, out=s, where=(s >= m))
        c_val = np.where(s == 0, 0, m - s)
        triples = np.stack((a, b, c_val), axis=2).reshape(batch, 3 * t_max)

        x_raw = rng.integers(0, m, size=(batch, n), dtype=np.int64)
        planted_cols = 3 * t_max
        mask_plant = col_idx[:, :planted_cols] < (3 * t_counts)[:, None]
        x_raw[:, :planted_cols] = np.where(mask_plant, triples, x_raw[:, :planted_cols])

        # Verify all n elements are distinct.
        x_sorted = np.sort(x_raw, axis=1)
        all_distinct = np.all(x_sorted[:, 1:] != x_sorted[:, :-1], axis=1)
        if not np.any(all_distinct):
            continue

        x_dist = rng.permuted(x_raw[all_distinct], axis=1)
        t_dist = t_counts[all_distinct]
        y_dist = oracle(x_dist, m)

        # Every planted triple element is guaranteed positive; equality holds iff no distractor
        # is an accidental positive.
        no_accidental = y_dist.sum(axis=1) == (3 * t_dist)
        if not np.any(no_accidental):
            continue

        x_ok = x_dist[no_accidental]
        y_ok = y_dist[no_accidental]
        take = min(need, x_ok.shape[0])
        x_out[collected : collected + take] = x_ok[:take]
        y_out[collected : collected + take] = y_ok[:take]
        collected += take

    if collected < size:
        raise RuntimeError(
            f"'large' family failed to collect {size} valid examples for n={n}, M={m} "
            f"within {max_attempts} chunks (collected {collected})."
        )
    return x_out, y_out, m


def _plant_pure_3triples_on_d(
    rng: np.random.Generator, p_counts: np.ndarray, d: int, m: int
) -> np.ndarray:
    """Plant p_counts[r] positive elements on [B, d] using only 3-element zero-sum triples.

    Each row r has p = p_counts[r] >= 3, p != 4, decomposed as:
      - p % 3 == 0: k_disjoint = p // 3 disjoint triples (a, b, -a-b)
      - p % 3 == 2: k_disjoint = (p - 2) // 3 disjoint triples + 1 overlapping triple
      - p % 3 == 1 (p >= 7): k_disjoint = (p - 4) // 3 disjoint triples + 2 overlapping triples
    Each overlapping triple selects a random previously planted anchor `anc`, draws a fresh
    uniform `b`, and sets `c = (-anc - b) % m`. Every planted element has exact Uniform(Z_m)
    marginal distribution (zero parity or value-range bias). Remaining d - p slots are uniform.
    """
    b_size = p_counts.shape[0]
    u = rng.integers(0, m, size=(b_size, d), dtype=np.int64)

    rem3 = p_counts % 3
    k_overlap = np.where(rem3 == 0, 0, np.where(rem3 == 2, 1, 2))
    k_disjoint = (p_counts - 2 * k_overlap) // 3
    max_disj = int(k_disjoint.max())

    # Fill disjoint 3-triples in positions [0, 3 * k_disjoint[r]).
    if max_disj > 0:
        a = rng.integers(0, m, size=(b_size, max_disj), dtype=np.int64)
        b = rng.integers(0, m, size=(b_size, max_disj), dtype=np.int64)
        s = a + b
        np.subtract(s, m, out=s, where=(s >= m))
        c_val = np.where(s == 0, 0, m - s)
        triples = np.stack((a, b, c_val), axis=2).reshape(b_size, 3 * max_disj)
        cols = np.arange(3 * max_disj, dtype=np.int64)[None, :]
        mask = cols < (3 * k_disjoint)[:, None]
        u[:, : 3 * max_disj] = np.where(mask, triples, u[:, : 3 * max_disj])

    # Add up to 2 overlapping 3-triples sharing random anchors from already-planted values.
    cur_len = 3 * k_disjoint
    for ov_step in range(1, 3):
        active = k_overlap >= ov_step
        if not np.any(active):
            continue
        idx_rows = np.nonzero(active)[0]
        avail = cur_len[idx_rows]
        # Uniform random anchor index in [0, avail[r]).
        anc_pos = (rng.random(idx_rows.size) * avail).astype(np.int64)
        anc_val = u[idx_rows, anc_pos]
        b_new = rng.integers(0, m, size=idx_rows.size, dtype=np.int64)
        s = anc_val + b_new
        np.subtract(s, m, out=s, where=(s >= m))
        c_new = np.where(s == 0, 0, m - s)
        pos0 = cur_len[idx_rows]
        u[idx_rows, pos0] = b_new
        u[idx_rows, pos0 + 1] = c_new
        cur_len[idx_rows] += 2

    return u


def _make_matched_large(n: int, size: int, seed: int) -> Tuple[np.ndarray, np.ndarray, int]:
    d = small_distinct_count(n)
    if n < 3 or d < 3:
        raise ValueError(
            f"'matched_large' family requires n >= 3 and d >= 3 to plant 3-element triples, "
            f"got n={n}, d={d}"
        )
    m = n**4
    if size == 0:
        return np.empty((0, n), dtype=np.int64), np.empty((0, n), dtype=np.bool_), m

    lo = max(3, int(math.ceil(_MIN_POS_FRAC * d)))
    hi = min(d, int(math.floor(_MAX_POS_FRAC * d)))
    p_cands = np.array([p for p in range(lo, hi + 1) if p != 4], dtype=np.int64)
    if p_cands.size == 0:
        p_cands = np.array([p for p in range(3, d + 1) if p != 4], dtype=np.int64)

    # Match 'small' prevalence using the analytical birthday marginal rate at M_small = 2 * n.
    q_small = 1.0 - (1.0 - 1.0 / (2.0 * n)) ** (d * (d + 1) / 2.0)
    p_weights = _binomial_weights(d, q_small, p_cands)

    rng = np.random.default_rng(seed)
    x_out = np.empty((size, n), dtype=np.int64)
    y_out = np.empty((size, n), dtype=np.bool_)

    collected = 0
    max_attempts = 2000
    chunk_cap = 2048

    for _ in range(max_attempts):
        need = size - collected
        if need <= 0:
            break
        batch = min(chunk_cap, max(64, int(math.ceil(need * 1.15))))
        p_counts = rng.choice(p_cands, size=batch, p=p_weights)
        u = _plant_pure_3triples_on_d(rng, p_counts, d, m)

        # Ensure all d distinct values are unique and there are no accidental positives among distractors.
        u_sorted = np.sort(u, axis=1)
        all_distinct = np.all(u_sorted[:, 1:] != u_sorted[:, :-1], axis=1)
        if not np.any(all_distinct):
            continue

        u_dist = u[all_distinct]
        p_dist = p_counts[all_distinct]
        y_d = oracle(u_dist, m)
        no_accidental = y_d.sum(axis=1) == p_dist
        if not np.any(no_accidental):
            continue

        # Randomly permute the d distinct values before assigning multiplicities so multiplicities
        # are completely independent of positive/negative class.
        u_ok = rng.permuted(u_dist[no_accidental], axis=1)
        counts = _sample_balanced_multiplicities(rng, u_ok.shape[0], n, d)
        x_cand = _expand_and_shuffle(rng, u_ok, counts, n)

        # Compute final labels independently from oracle(x_cand, m).
        y_cand = oracle(x_cand, m)
        pos_frac = y_cand.mean(axis=1)
        keep = (pos_frac >= _MIN_POS_FRAC) & (pos_frac <= _MAX_POS_FRAC)
        if not np.any(keep):
            continue

        x_keep = x_cand[keep]
        y_keep = y_cand[keep]
        take = min(need, x_keep.shape[0])
        x_out[collected : collected + take] = x_keep[:take]
        y_out[collected : collected + take] = y_keep[:take]
        collected += take

    if collected < size:
        raise RuntimeError(
            f"'matched_large' family failed to collect {size} valid examples for n={n}, d={d}, M={m} "
            f"within {max_attempts} chunks (collected {collected})."
        )
    return x_out, y_out, m


def make_split(n: int, family: str, size: int, seed: int) -> Tuple[np.ndarray, np.ndarray, int]:
    """Generate a deterministic dataset split for Boolean ALL-OUTPUT Match3.

    Args:
        n: Sequence length (target values: 16, 32, 64, 128).
        family: One of 'iid_small', 'iid_large', 'small', 'lift', 'large', 'matched_large'.
        size: Number of examples to generate.
        seed: Integer RNG seed for deterministic generation.

    Returns:
        (x, y, M):
            x: np.int64 array of shape [size, n] with entries in [0, M - 1].
            y: np.bool_ array of shape [size, n] with exact ALL-OUTPUT Match3 labels.
            M: Python int modulus.
    """
    n = int(n)
    size = int(size)
    seed = int(seed)

    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}")
    if size < 0:
        raise ValueError(f"size must be >= 0, got {size}")
    if family not in FAMILIES:
        raise ValueError(f"Unknown family {family!r}; expected one of {FAMILIES}")

    if family == "iid_small":
        m = 2 * n
        rng = np.random.default_rng(seed)
        x = rng.integers(0, m, size=(size, n), dtype=np.int64)
        y = oracle(x, m)
        return x, y, m

    if family == "iid_large":
        m = n**4
        rng = np.random.default_rng(seed)
        x = rng.integers(0, m, size=(size, n), dtype=np.int64)
        y = oracle(x, m)
        return x, y, m

    if family == "small":
        return _make_small(n, size, seed)

    if family == "lift":
        if n % 2 != 0:
            raise ValueError(
                f"'lift' family requires even n so that n**4 / (2 * n) is an integer, got n={n}"
            )
        x_small, y_small, m_small = _make_small(n, size, seed)
        m_lift = n**4
        scale = m_lift // m_small
        x_lift = x_small * np.int64(scale)
        return x_lift, y_small.copy(), m_lift

    if family == "large":
        return _make_large(n, size, seed)

    if family == "matched_large":
        return _make_matched_large(n, size, seed)

    raise AssertionError(f"Unhandled family {family!r}")
