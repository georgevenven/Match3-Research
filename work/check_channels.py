#!/usr/bin/env python3
"""Independent verification of the carry-split Fourier channel identity for
distinct ordered 3SUM pairs modulo N*Q.

Standard library only. Deterministic. Writes concise summary to
work/channels_results.txt (and stdout).
"""

from __future__ import annotations

import cmath
import itertools
import math
import os
import random
import time
from collections import Counter
from dataclasses import dataclass, field


# ---------------------------------------------------------------------------
# Independent count oracles (operate directly on x_i mod (N*Q), no Fourier)
# ---------------------------------------------------------------------------

def oracle_distinct_ordered_bruteforce(xs: list[int], modulus: int) -> list[int]:
    """O(N^3) direct enumeration oracle for distinct ordered pairs (j, k)."""
    n = len(xs)
    out = [0] * n
    for i in range(n):
        xi = xs[i]
        cnt = 0
        for j in range(n):
            if j == i:
                continue
            xij = xi + xs[j]
            for k in range(n):
                if k == i or k == j:
                    continue
                if (xij + xs[k]) % modulus == 0:
                    cnt += 1
        out[i] = cnt
    return out


def oracle_distinct_ordered_fast(xs: list[int], modulus: int) -> list[int]:
    """O(N^2) value-multiplicity oracle directly on x_i mod (N*Q)."""
    n = len(xs)
    freq = Counter(xs)
    out = [0] * n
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
        out[i] = total
    return out


def oracle_channel_breakdown(xs: list[int], n: int, q: int):
    """Exact integer counts for each (i, w, channel) and wrap/carry histograms.

    Used exclusively to measure exact floating-point readout errors and to
    audit wrap/carry coverage.
    """
    hs = [x // n for x in xs]
    ls = [x % n for x in xs]
    c1 = [[0, 0, 0] for _ in range(n)]
    c2 = [[0, 0, 0] for _ in range(n)]
    c3 = [[0, 0, 0] for _ in range(n)]
    distinct_uw = Counter()
    diag2_uw = Counter()
    diag3_uw = Counter()
    self3_uw = Counter()

    hl_freq = Counter(zip(hs, ls))
    for i in range(n):
        hi, li = hs[i], ls[i]
        if (3 * xs[i]) % (n * q) == 0:
            w = (3 * li) // n
            u = (3 * hi + w) // q
            self3_uw[(u, w)] += 1
        for k in range(n):
            s_l = 2 * li + ls[k]
            if s_l % n == 0:
                w = s_l // n
                s_h = 2 * hi + hs[k] + w
                if s_h % q == 0:
                    c2[i][w] += 1
                    diag2_uw[(s_h // q, w)] += 1
        for j in range(n):
            s_l = li + 2 * ls[j]
            if s_l % n == 0:
                w = s_l // n
                s_h = hi + 2 * hs[j] + w
                if s_h % q == 0:
                    c3[i][w] += 1
                    diag3_uw[(s_h // q, w)] += 1
        for j in range(n):
            hj, lj = hs[j], ls[j]
            for w in (0, 1, 2):
                lk = w * n - li - lj
                if 0 <= lk < n:
                    hk = (-hi - hj - w) % q
                    mult = hl_freq.get((hk, lk), 0)
                    if mult:
                        c1[i][w] += mult
                        if j != i:
                            d_mult = mult
                            if hi == hk and li == lk:
                                d_mult -= 1
                            if hj == hk and lj == lk:
                                d_mult -= 1
                            if d_mult > 0:
                                u = (hi + hj + hk + w) // q
                                distinct_uw[(u, w)] += d_mult
    return c1, c2, c3, distinct_uw, diag2_uw, diag3_uw, self3_uw


# ---------------------------------------------------------------------------
# Proposed carry-split Fourier channel algorithm
# ---------------------------------------------------------------------------

def run_channels_algorithm(
    xs: list[int],
    n: int,
    q: int,
    palette: list[int] | None = None,
    fourier_len: int | None = None,
    carries: tuple[int, ...] = (0, 1, 2),
    use_diag2: bool = True,
    use_diag3: bool = True,
    use_ie_corr: bool = True,
    direct_exp: bool = False,
):
    """Run the proposed Fourier channel identity (or an adverse control variant).

    Returns:
        counts: list[int] of rounded distinct ordered pair counts per row i.
        readouts: tuple (raw1, raw2, raw3) of [n][len(carries)] complex readouts.
        unrounded: list[complex] of combined unrounded value per row i.
    """
    assert len(xs) == n and n >= 2 and q >= 1
    modulus = n * q
    B = (3 * n) if fourier_len is None else fourier_len

    hs = [x // n for x in xs]
    ls = [x % n for x in xs]

    if palette is None:
        palette = sorted(set(hs))
    else:
        assert len(palette) == len(set(palette)), "Palette labels must be distinct"
        assert all(0 <= h < q for h in palette)

    K = len(palette)
    h_to_label = {h: idx for idx, h in enumerate(palette)}
    labels = [h_to_label[h] for h in hs]

    two_pi_over_B = 2.0 * math.pi / B
    if not direct_exp:
        twiddle = [cmath.exp(1j * two_pi_over_B * m) for m in range(B)]

    # F_a(r) = sum_{j: label(j)=a} exp(2*pi*i * r * l_j / B)
    lows_by_label: list[list[int]] = [[] for _ in range(K)]
    for j in range(n):
        lows_by_label[labels[j]].append(ls[j])

    F: list[list[complex]] = [[0j] * B for _ in range(K)]
    if not direct_exp:
        for a in range(K):
            a_lows = lows_by_label[a]
            if not a_lows:
                continue
            Fa = F[a]
            for lj in a_lows:
                if lj == 0:
                    for r in range(B):
                        Fa[r] += 1.0
                else:
                    idx = 0
                    for r in range(B):
                        Fa[r] += twiddle[idx]
                        idx += lj
                        if idx >= B:
                            idx -= B
    else:
        for a in range(K):
            a_lows = lows_by_label[a]
            if not a_lows:
                continue
            Fa = F[a]
            for lj in a_lows:
                for r in range(B):
                    Fa[r] += cmath.exp(1j * two_pi_over_B * (r * lj))

    rows_by_label: dict[int, list[int]] = {}
    for i, g in enumerate(labels):
        rows_by_label.setdefault(g, []).append(i)

    invB = 1.0 / B
    num_w = len(carries)
    raw1: list[list[complex]] = [[0j] * num_w for _ in range(n)]
    raw2: list[list[complex]] = [[0j] * num_w for _ in range(n)]
    raw3: list[list[complex]] = [[0j] * num_w for _ in range(n)]

    def eval_readout(spec: list[complex], query: int) -> complex:
        if not direct_exp:
            step = query % B
            if step == 0:
                return sum(spec) * invB
            acc = 0j
            idx = 0
            for r in range(B):
                acc += spec[r] * twiddle[idx]
                idx += step
                if idx >= B:
                    idx -= B
            return acc * invB
        else:
            acc = 0j
            for r in range(B):
                acc += spec[r] * cmath.exp(1j * two_pi_over_B * (r * query))
            return acc * invB

    for g, row_indices in rows_by_label.items():
        hg = palette[g]
        distinct_ls = set(ls[i] for i in row_indices)

        for wi, w in enumerate(carries):
            # Channel 1: sum_{a, b: h_g + h_a + h_b + w == 0 mod Q} F_a(r) * F_b(r)
            pairs = []
            for a in range(K):
                if not lows_by_label[a]:
                    continue
                hb_need = (-hg - palette[a] - w) % q
                b = h_to_label.get(hb_need)
                if b is not None and lows_by_label[b]:
                    pairs.append((a, b))

            if pairs:
                spec1 = [0j] * B
                for a, b in pairs:
                    Fa = F[a]
                    Fb = F[b]
                    for r in range(B):
                        spec1[r] += Fa[r] * Fb[r]
                q1_cache = {li: eval_readout(spec1, li - w * n) for li in distinct_ls}
                for i in row_indices:
                    raw1[i][wi] = q1_cache[ls[i]]

            # Channel 2: sum_{b: 2*h_g + h_b + w == 0 mod Q} F_b(r), query 2*l_i - w*N
            if use_diag2:
                hb_need2 = (-2 * hg - w) % q
                b2 = h_to_label.get(hb_need2)
                if b2 is not None and lows_by_label[b2]:
                    spec2 = F[b2]
                    q2_cache = {li: eval_readout(spec2, 2 * li - w * n) for li in distinct_ls}
                    for i in row_indices:
                        raw2[i][wi] = q2_cache[ls[i]]

            # Channel 3: sum_{a: h_g + 2*h_a + w == 0 mod Q} F_a(2r), query l_i - w*N
            if use_diag3:
                a_matches = [
                    a for a in range(K)
                    if lows_by_label[a] and (hg + 2 * palette[a] + w) % q == 0
                ]
                if a_matches:
                    spec3 = [0j] * B
                    for a in a_matches:
                        Fa = F[a]
                        idx2 = 0
                        for r in range(B):
                            spec3[r] += Fa[idx2]
                            idx2 += 2
                            if idx2 >= B:
                                idx2 -= B
                    q3_cache = {li: eval_readout(spec3, li - w * n) for li in distinct_ls}
                    for i in row_indices:
                        raw3[i][wi] = q3_cache[ls[i]]

    counts = [0] * n
    unrounded = [0j] * n
    for i in range(n):
        c1_sum = 0
        c2_sum = 0
        c3_sum = 0
        z1_sum = 0j
        z2_sum = 0j
        z3_sum = 0j
        for wi in range(num_w):
            z1 = raw1[i][wi]
            z2 = raw2[i][wi]
            z3 = raw3[i][wi]
            c1_sum += int(round(z1.real))
            z1_sum += z1
            if use_diag2:
                c2_sum += int(round(z2.real))
                z2_sum += z2
            if use_diag3:
                c3_sum += int(round(z3.real))
                z3_sum += z3
        ie = (2 if (3 * xs[i]) % modulus == 0 else 0) if use_ie_corr else 0
        counts[i] = c1_sum - 2 * c2_sum - c3_sum + ie
        unrounded[i] = z1_sum - 2.0 * z2_sum - z3_sum + ie

    return counts, (raw1, raw2, raw3), unrounded


# ---------------------------------------------------------------------------
# Metrics tracking (strictly for the valid identity, never adverse controls)
# ---------------------------------------------------------------------------

@dataclass
class IdentityStats:
    instances: int = 0
    rows: int = 0
    readouts: int = 0
    exact_mismatches: int = 0
    false_positives: int = 0
    false_negatives: int = 0
    positive_rows: int = 0
    zero_rows: int = 0
    max_real_err: float = 0.0
    max_imag_err: float = 0.0
    max_abs_err: float = 0.0
    max_ch_err: list[float] = field(default_factory=lambda: [0.0, 0.0, 0.0])
    max_combined_err: float = 0.0
    worst_case_desc: str = ""
    distinct_uw: Counter = field(default_factory=Counter)
    diag2_uw: Counter = field(default_factory=Counter)
    diag3_uw: Counter = field(default_factory=Counter)
    self3_uw: Counter = field(default_factory=Counter)
    suite_summaries: list[str] = field(default_factory=list)


def check_valid_instance(
    stats: IdentityStats,
    xs: list[int],
    n: int,
    q: int,
    label_desc: str,
    palette: list[int] | None = None,
    verify_bruteforce: bool = False,
    direct_exp: bool = False,
):
    """Run valid identity + independent oracle + error & coverage tracking."""
    modulus = n * q
    oracle = oracle_distinct_ordered_fast(xs, modulus)
    if verify_bruteforce:
        bf = oracle_distinct_ordered_bruteforce(xs, modulus)
        assert oracle == bf, f"Oracle self-check failed on {label_desc}"

    counts, (raw1, raw2, raw3), unrounded = run_channels_algorithm(
        xs, n, q, palette=palette, direct_exp=direct_exp
    )
    ec1, ec2, ec3, duw, d2uw, d3uw, s3uw = oracle_channel_breakdown(xs, n, q)

    stats.instances += 1
    stats.rows += n
    stats.readouts += 9 * n
    stats.distinct_uw.update(duw)
    stats.diag2_uw.update(d2uw)
    stats.diag3_uw.update(d3uw)
    stats.self3_uw.update(s3uw)

    for i in range(n):
        oi = oracle[i]
        ci = counts[i]
        if oi > 0:
            stats.positive_rows += 1
        else:
            stats.zero_rows += 1
        if ci != oi:
            stats.exact_mismatches += 1
            raise AssertionError(
                f"Mismatch on {label_desc}: N={n}, Q={q}, row={i}, "
                f"algo={ci}, oracle={oi}, xs={xs[:10]}"
            )
        if ci > 0 and oi == 0:
            stats.false_positives += 1
        if ci == 0 and oi > 0:
            stats.false_negatives += 1

        comb_err = abs(unrounded[i] - oi)
        if comb_err > stats.max_combined_err:
            stats.max_combined_err = comb_err

        for ch_idx, (raw_ch, ex_ch) in enumerate(((raw1, ec1), (raw2, ec2), (raw3, ec3))):
            for w in (0, 1, 2):
                z = raw_ch[i][w]
                ex = ex_ch[i][w]
                re_err = abs(z.real - ex)
                im_err = abs(z.imag)
                ab_err = abs(z - ex)
                if re_err > stats.max_real_err:
                    stats.max_real_err = re_err
                if im_err > stats.max_imag_err:
                    stats.max_imag_err = im_err
                if ab_err > stats.max_ch_err[ch_idx]:
                    stats.max_ch_err[ch_idx] = ab_err
                if ab_err > stats.max_abs_err:
                    stats.max_abs_err = ab_err
                    stats.worst_case_desc = (
                        f"{label_desc} (N={n}, Q={q}, ch={ch_idx+1}, w={w}, exact={ex})"
                    )
                if int(round(z.real)) != ex:
                    raise AssertionError(
                        f"Per-channel readout mismatch on {label_desc}: "
                        f"ch={ch_idx+1}, w={w}, row={i}, z={z}, exact={ex}"
                    )

    return counts, oracle


# ---------------------------------------------------------------------------
# Test suites
# ---------------------------------------------------------------------------

def suite_exhaustive_small_multisets(stats: IdentityStats):
    grids = [
        (2, 1), (2, 2), (2, 3), (2, 4), (2, 5),
        (3, 1), (3, 2), (3, 3), (3, 4),
        (4, 1), (4, 2), (4, 3), (4, 4),
        (5, 1), (5, 2),
        (6, 1),
    ]
    count = 0
    for n, q in grids:
        modulus = n * q
        bf_check = (n <= 4 and modulus <= 12)
        for comb in itertools.combinations_with_replacement(range(modulus), n):
            check_valid_instance(
                stats,
                list(comb),
                n,
                q,
                f"exhaustive_N{n}_Q{q}",
                verify_bruteforce=bf_check,
            )
            count += 1
    stats.suite_summaries.append(
        f"1. Exhaustive small multisets: {count} instances across {len(grids)} (N,Q) grids (N=2..6, Q=1..5) -> PASS"
    )


def suite_low_collisions(stats: IdentityStats, rng: random.Random):
    count = 0
    for n, q in [(6, 5), (12, 7), (15, 9), (19, 13), (24, 12), (33, 15)]:
        for low_val in sorted({0, 1, n // 3, (2 * n) // 3, n - 1}):
            xs = [n * rng.randrange(q) + low_val for _ in range(n)]
            check_valid_instance(stats, xs, n, q, f"const_low_N{n}_Q{q}_l{low_val}")
            count += 1
    for n, q in [(14, 6), (21, 9), (30, 10), (42, 18)]:
        bucket = [0, 1, n - 2, n - 1]
        xs = [n * rng.randrange(q) + rng.choice(bucket) for _ in range(n)]
        xs[0] = n * (q - 1) + (n - 1)
        xs[1] = n * (q - 1) + (n - 1)
        xs[2] = (-xs[0] - xs[1]) % (n * q)
        check_valid_instance(stats, xs, n, q, f"bucket_low_N{n}_Q{q}")
        count += 1
    stats.suite_summaries.append(
        f"2. Arbitrary low collisions: {count} instances (constant low, boundary buckets, mixed) -> PASS"
    )


def suite_duplicate_full_values(stats: IdentityStats, rng: random.Random):
    count = 0
    for n, q in [(3, 3), (4, 3), (6, 4), (9, 6), (12, 5)]:
        M = n * q
        vals = {0, 1, M - 1}
        if M % 3 == 0:
            vals.add(M // 3)
            vals.add((2 * M) // 3)
        for v in sorted(vals):
            check_valid_instance(stats, [v] * n, n, q, f"all_equal_N{n}_Q{q}_v{v}")
            count += 1

    # High-magnitude irrational-phase numerical stress: all 120 copies of N//3 (exact c1=14400)
    check_valid_instance(stats, [40] * 120, 120, 1, "num_stress_all40_N120_Q1")
    check_valid_instance(stats, [80] * 120, 120, 1, "num_stress_all80_N120_Q1")
    count += 2

    # Varying multiplicities m=1..5 of 3-torsion + repeated x_j in x_i + 2*x_j == 0
    for n, q in [(12, 9), (15, 6), (18, 12)]:
        M = n * q
        t1, t2 = M // 3, (2 * M) // 3
        for m in (1, 2, 3, 4, 5):
            xs = [t1] * m + [t2] * min(m, 3) + [0] * min(m, 2)
            xj = (n * 2 + 3) % M
            xi = (-2 * xj) % M
            xs.extend([xi, xj, xj, xj])
            while len(xs) < n:
                xs.append(rng.randrange(M))
            xs = xs[:n]
            check_valid_instance(stats, xs, n, q, f"dup_mult{m}_N{n}_Q{q}")
            count += 1

    for n, q in [(16, 8), (25, 15), (36, 9)]:
        M = n * q
        pool = [rng.randrange(M) for _ in range(4)]
        xs = [rng.choice(pool) for _ in range(n)]
        check_valid_instance(stats, xs, n, q, f"tiny_pool_N{n}_Q{q}")
        count += 1

    stats.suite_summaries.append(
        f"3. Duplicate full values & peak-magnitude stress: {count} instances (up to c1=14400) -> PASS"
    )


def suite_sparse_and_adversarial(stats: IdentityStats, rng: random.Random):
    count = 0

    # Cubic ambient modulus Q ~ N^2 (M ~ N^3) and Quartic Q ~ N^3 (M ~ N^4)
    sparse_configs = [
        ("cubic", 16, 256),
        ("cubic", 21, 441),
        ("cubic", 25, 625),
        ("cubic", 30, 900),
        ("quartic", 12, 1728),
        ("quartic", 18, 5832),
        ("quartic", 24, 13824),
        ("quartic", 27, 19683),
        ("quartic", 64, 262144),
    ]
    for kind, n, q in sparse_configs:
        M = n * q
        xs = [rng.randrange(M) for _ in range(n)]
        check_valid_instance(stats, xs, n, q, f"{kind}_rand_N{n}_Q{q}")
        count += 1

        # Single planted distinct hit buried in sparse background + near-misses + decoy diag
        xs2 = [rng.randrange(M) for _ in range(n)]
        a = rng.randrange(M)
        b = rng.randrange(M)
        c = (-a - b) % M
        xs2[0], xs2[1], xs2[2] = a, b, c
        if n >= 8:
            xs2[3] = (c + 1) % M
            xs2[4] = (c - 1) % M
            xs2[5] = (c + n) % M
            xs2[6] = (c - n) % M
            xs2[7] = (-2 * a) % M
        check_valid_instance(stats, xs2, n, q, f"{kind}_planted_N{n}_Q{q}")
        count += 1

    # Hard-negative zero-distinct-hit adversarial instances (only diagonal hits + near-misses)
    for n, q in [(10, 300), (15, 600), (20, 1200), (25, 15625)]:
        M = n * q
        xs = []
        if M % 3 == 0:
            xs.append(M // 3)  # single 3-torsion element (0 distinct triples)
        else:
            xs.append(0)
        x1 = 7 * n + 2
        xs.append(x1)
        xs.append((-2 * x1) % M)  # decoy diagonal 2*x1 + x2 == 0
        attempts = 0
        while len(xs) < n and attempts < 8000:
            attempts += 1
            cand = rng.randrange(M)
            ok = True
            for u_idx in range(len(xs)):
                for v_idx in range(u_idx + 1, len(xs)):
                    if (cand + xs[u_idx] + xs[v_idx]) % M == 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                xs.append(cand)
        assert len(xs) == n
        _, oracle = check_valid_instance(stats, xs, n, q, f"hard_neg_N{n}_Q{q}")
        assert all(v == 0 for v in oracle), "Hard-negative expected 0 distinct hits"
        count += 1

    # Adversarial even-Q: TWO distinct palette roots of h_g + 2*h_a + w == 0 mod Q
    for n, q in [(12, 10), (18, 24), (20, 100)]:
        assert q % 2 == 0
        M = n * q
        xs = []
        for w in (0, 1, 2):
            ha1 = 1
            ha2 = ha1 + q // 2
            hg = (-2 * ha1 - w) % q
            assert (hg + 2 * ha2 + w) % q == 0
            if w == 0:
                la, lg = 0, 0
            elif w == 1:
                la = n // 3 + 1
                lg = n - 2 * la
                if lg < 0:
                    la = 1
                    lg = n - 2
            else:
                la = n - 1
                lg = 2 * n - 2 * la
            xs.extend([n * hg + lg, n * ha1 + la, n * ha2 + la])
        while len(xs) < n:
            xs.append(rng.randrange(M))
        xs = xs[:n]
        check_valid_instance(stats, xs, n, q, f"evenQ_two_roots_N{n}_Q{q}")
        count += 1

    stats.suite_summaries.append(
        f"4. Sparse cubic/quartic & adversarial planted: {count} instances (up to N=64, Q=262144) -> PASS"
    )


def suite_unknown_palettes(stats: IdentityStats, rng: random.Random):
    count = 0
    configs = [
        (12, 1009, 5, 3),
        (18, 100003, 6, 4),
        (24, 999999, 7, 5),
        (25, 1000003, 5, 0),
        (30, 300000, 8, 6),
    ]
    for n, q, k_used, k_unused in configs:
        pal = rng.sample(range(q), k_used + k_unused)
        used = pal[:k_used]
        if k_used >= 3:
            used[2] = (-used[0] - used[1] - 1) % q
            pal = list(dict.fromkeys(used + pal[k_used:]))
            used = pal[:k_used]
        # Ensure at least one unused label satisfies a high congruence with used labels
        if k_unused > 0 and k_used >= 2:
            ghost = (-used[0] - used[1] - 2) % q
            if ghost not in used and ghost not in pal:
                pal.append(ghost)
        l0 = n // 2
        l1 = n - 1
        l2 = n - l0 - l1
        if l2 < 0:
            l2 += n
            w_p = 2
        else:
            w_p = 1
        h2_needed = (-used[0] - used[1] - w_p) % q
        if h2_needed not in pal:
            pal.append(h2_needed)
        xs = [n * used[0] + l0, n * used[1] + l1, n * h2_needed + l2]
        while len(xs) < n:
            xs.append(n * rng.choice(used) + rng.randrange(n))
        rng.shuffle(pal)
        check_valid_instance(stats, xs, n, q, f"unknown_pal_N{n}_Q{q}_K{len(pal)}", palette=pal)
        count += 1

    stats.suite_summaries.append(
        f"5. Unknown palettes: {count} instances (huge Q up to 1e6+3, shuffled & oversized palettes) -> PASS"
    )


def suite_q_divisible_by_3(stats: IdentityStats, rng: random.Random):
    count = 0
    cases = [
        (2, 3), (3, 3), (4, 3), (5, 3), (6, 3),
        (5, 6), (6, 6), (7, 9), (9, 9), (10, 12),
        (12, 15), (14, 27), (15, 99), (20, 300000),
        (6, 5), (9, 7), (12, 11),  # 3|N, 3!|Q -> 3-torsion has nonzero l_i in {N/3, 2N/3}
    ]
    for n, q in cases:
        M = n * q
        xs = [rng.randrange(M) for _ in range(n)]
        if M % 3 == 0:
            t1, t2 = M // 3, (2 * M) // 3
            xs[0] = 0
            xs[1] = t1
            if n >= 3:
                xs[2] = t2
            if n >= 5:
                xs[3] = t1
                xs[4] = t1
        check_valid_instance(stats, xs, n, q, f"div3_N{n}_Q{q}")
        count += 1

    stats.suite_summaries.append(
        f"6. Q divisible by 3 (& 3-torsion): {count} instances (all N mod 3, Q up to 300k) -> PASS"
    )


def suite_all_wraps(stats: IdentityStats, rng: random.Random):
    """Explicitly plant hits in ALL 7 feasible (wrap u, carry w) sectors."""
    count = 0
    feasible = [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
    for n, q in [(7, 5), (10, 6), (12, 9)]:
        M = n * q
        for u, w in feasible:
            if w == 0:
                l_trip = (0, 0, 0)
            elif w == 1:
                l_trip = (1, 2, n - 3)
            else:
                l_trip = (n - 1, n - 1, 2)
            assert sum(l_trip) == w * n and all(0 <= l < n for l in l_trip)
            target_h = u * q - w
            assert 0 <= target_h <= 3 * (q - 1)
            h0 = min(q - 1, target_h)
            rem = target_h - h0
            h1 = min(q - 1, rem)
            h2 = rem - h1
            inst = [n * h0 + l_trip[0], n * h1 + l_trip[1], n * h2 + l_trip[2]]
            while len(inst) < n:
                inst.append(rng.randrange(M))
            check_valid_instance(stats, inst, n, q, f"wrap_u{u}_w{w}_N{n}_Q{q}")
            count += 1

    for uw in feasible:
        assert stats.distinct_uw[uw] > 0, f"Missing distinct wrap/carry sector {uw}"

    stats.suite_summaries.append(
        f"7. All wraps & carries: {count} targeted instances; all 7 feasible (u,w) sectors covered -> PASS"
    )


def suite_k_regimes(stats: IdentityStats, rng: random.Random):
    count = 0

    # Regime A: K = 1
    k1_cases = [
        (10, 1, 0),
        (30, 1, 0),
        (60, 1, 0),
        (100, 1, 0),
        (25, 3, 1),    # 3*1 + 0 == 0 mod 3 (only w=0)
        (25, 7, 2),    # 3*2 + 1 == 0 mod 7 (only w=1)
        (25, 8, 2),    # 3*2 + 2 == 0 mod 8 (only w=2)
        (25, 11, 1),   # 3*1 + w in {3,4,5} != 0 mod 11 (always 0)
        (45, 9, 3),    # 3*3 + 0 == 0 mod 9
    ]
    for n, q, h0 in k1_cases:
        xs = [n * h0 + rng.randrange(n) for _ in range(n)]
        check_valid_instance(stats, xs, n, q, f"K1_N{n}_Q{q}_h{h0}", palette=[h0])
        count += 1

    # Regime B: K ~ N^(1/3)
    k_cbrt_cases = [
        (8, 2, 5),
        (27, 3, 9),
        (27, 3, 27),
        (64, 4, 16),
        (64, 4, 256),
        (125, 5, 25),
        (125, 5, 1009),
        (216, 6, 36),
    ]
    for n, k, q in k_cbrt_cases:
        pal = sorted(rng.sample(range(q), k))
        if k >= 3:
            h2 = (-pal[0] - pal[1] - 1) % q
            if h2 not in pal:
                pal[-1] = h2
                pal.sort()
        xs = [n * pal[i % k] + rng.randrange(n) for i in range(n)]
        xs[0] = n * pal[0] + 1
        xs[1] = n * pal[1 % k] + (n - 1)
        h_need = (-pal[0] - pal[1 % k] - 1) % q
        if h_need in pal:
            xs[2] = n * h_need + 0
        check_valid_instance(stats, xs, n, q, f"Kcbrt_N{n}_K{k}_Q{q}", palette=pal)
        count += 1

    # Regime C: K = N
    k_eq_n_cases = [
        (2, 2), (3, 3), (5, 5), (7, 9), (11, 15),
        (16, 16), (24, 36), (33, 99), (40, 200), (64, 64 * 64),
    ]
    for n, q in k_eq_n_cases:
        pal = rng.sample(range(q), n)
        xs = [n * pal[i] + rng.randrange(n) for i in range(n)]
        if n >= 3:
            h2 = (-pal[0] - pal[1] - 1) % q
            if h2 in pal:
                idx2 = pal.index(h2)
                if idx2 not in (0, 1):
                    xs[0] = n * pal[0] + 2
                    xs[1] = n * pal[1] + (n - 2)
                    xs[idx2] = n * h2 + 0
        check_valid_instance(stats, xs, n, q, f"KeqN_N{n}_Q{q}", palette=pal)
        count += 1

    stats.suite_summaries.append(
        f"8. K regimes (K=1, K~N^(1/3) up to N=216, K=N up to N=64): {count} instances -> PASS"
    )


def suite_row_permutations_and_direct_exp(stats: IdentityStats, rng: random.Random):
    perm_checks = 0
    base_instances = [
        (9, 6, [rng.randrange(54) for _ in range(9)]),
        (15, 9, [rng.randrange(135) for _ in range(15)]),
        (24, 12, [rng.randrange(288) for _ in range(24)]),
        (27, 9, [27 * (i % 3) + (i * 5) % 27 for i in range(27)]),
        (16, 16, [16 * i + (3 * i) % 16 for i in range(16)]),
        (20, 1, [rng.randrange(20) for _ in range(20)]),
    ]
    base_instances[0][2][0] = 0
    base_instances[0][2][1] = 18
    base_instances[0][2][2] = 18
    base_instances[0][2][3] = 36

    for idx, (n, q, xs) in enumerate(base_instances):
        pal = sorted(set(x // n for x in xs))
        base_counts, _ = check_valid_instance(
            stats, xs, n, q, f"perm_base_{idx}_N{n}_Q{q}", palette=pal
        )
        for p_trial in range(5):
            perm = list(range(n))
            rng.shuffle(perm)
            xs_perm = [xs[j] for j in perm]
            pal_perm = list(pal)
            rng.shuffle(pal_perm)
            p_counts, p_oracle = check_valid_instance(
                stats, xs_perm, n, q, f"perm_{idx}_t{p_trial}_N{n}_Q{q}", palette=pal_perm
            )
            expected_perm = [base_counts[j] for j in perm]
            assert p_counts == expected_perm, f"Permutation equivariance failed on base {idx}"
            assert p_oracle == expected_perm
            perm_checks += 1

    direct_checks = 0
    for n, q in [(7, 5), (15, 9), (32, 12), (64, 4)]:
        xs = [rng.randrange(n * q) for _ in range(n)]
        check_valid_instance(stats, xs, n, q, f"direct_exp_N{n}_Q{q}", direct_exp=True)
        direct_checks += 1

    stats.suite_summaries.append(
        f"9. Row/palette permutations & direct-exp check: {perm_checks} permutations + {direct_checks} direct-exp runs -> PASS"
    )


# ---------------------------------------------------------------------------
# Adverse controls (must FAIL against the oracle; errors NOT added to stats)
# ---------------------------------------------------------------------------

def run_adverse_controls() -> list[str]:
    """Build deterministic witness bank and verify every adverse control fails."""
    bank: list[tuple[str, int, int, list[int]]] = [
        ("w012_mix", 6, 3, [0, 6, 12, 5, 11, 2]),
        ("w1_carry", 5, 4, [3, 2, 15, 4, 16]),
        ("w2_carry", 7, 3, [6, 6, 9, 1, 13, 0, 7]),
        ("diag_only", 6, 3, [6, 1, 16, 4, 7, 11]),
        ("q1_alias", 6, 1, [0, 1, 2, 3, 4, 5]),
        ("b2n_fp", 6, 4, [5, 4, 3, 1, 1, 1]),  # M=24: 5+4+3=12=2N aliases onto w=0 under B=2N & B=N -> FP
    ]

    controls = [
        ("B=N instead of 3N",          dict(fourier_len="N")),
        ("B=2N instead of 3N (bonus)", dict(fourier_len="2N")),
        ("Skip all diagonal terms",    dict(use_diag2=False, use_diag3=False, use_ie_corr=False)),
        ("Skip diag2 (weight-2 term)", dict(use_diag2=False)),
        ("Skip diag3 (weight-1 term)", dict(use_diag3=False)),
        ("Skip +2*[3x_i=0] IE term",   dict(use_ie_corr=False)),
        ("Skip carries w=1,2 (w=0)",   dict(carries=(0,))),
        ("Skip carry w=1 (w=0,2)",     dict(carries=(0, 2))),
        ("Skip carry w=2 (w=0,1)",     dict(carries=(0, 1))),
    ]

    for name, n, q, xs in bank:
        oracle = oracle_distinct_ordered_bruteforce(xs, n * q)
        valid_counts, _, _ = run_channels_algorithm(xs, n, q)
        assert valid_counts == oracle, f"Valid identity failed on control bank {name}"

    lines = []
    for ctrl_name, kwargs in controls:
        mismatched_rows = 0
        fp = 0
        fn = 0
        neg_counts = 0
        first_ex = ""
        for name, n, q, xs in bank:
            oracle = oracle_distinct_ordered_bruteforce(xs, n * q)
            call_kw = dict(kwargs)
            if call_kw.get("fourier_len") == "N":
                call_kw["fourier_len"] = n
            elif call_kw.get("fourier_len") == "2N":
                call_kw["fourier_len"] = 2 * n
            got, _, _ = run_channels_algorithm(xs, n, q, **call_kw)
            for i, (g, o) in enumerate(zip(got, oracle)):
                if g != o:
                    mismatched_rows += 1
                    if g > 0 and o == 0:
                        fp += 1
                    if g <= 0 and o > 0:
                        fn += 1
                    if g < 0:
                        neg_counts += 1
                    if not first_ex:
                        first_ex = f"{name}[i={i}]: got={g} vs oracle={o}"
        assert mismatched_rows > 0, f"Adverse control '{ctrl_name}' unexpectedly passed!"
        lines.append(
            f"  - {ctrl_name:28s}: FAILED as expected "
            f"(mismatched_rows={mismatched_rows}, FP={fp}, FN={fn}, neg={neg_counts}; e.g. {first_ex})"
        )
    return lines


# ---------------------------------------------------------------------------
# Main entry point
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()
    rng = random.Random(20261213)
    stats = IdentityStats()

    suite_exhaustive_small_multisets(stats)
    suite_low_collisions(stats, rng)
    suite_duplicate_full_values(stats, rng)
    suite_sparse_and_adversarial(stats, rng)
    suite_unknown_palettes(stats, rng)
    suite_q_divisible_by_3(stats, rng)
    suite_all_wraps(stats, rng)
    suite_k_regimes(stats, rng)
    suite_row_permutations_and_direct_exp(stats, rng)

    control_lines = run_adverse_controls()
    elapsed = time.perf_counter() - t0

    assert stats.exact_mismatches == 0
    assert stats.false_positives == 0
    assert stats.false_negatives == 0
    assert stats.max_abs_err < 1e-6

    report_lines = [
        "=== Carry-Split Fourier Channel Identity Verification ===",
        f"Deterministic seed: 20261213 | Elapsed: {elapsed:.2f}s | Status: ALL VALID SUITES PASS, ALL CONTROLS DETECTED",
        "",
        "Valid Identity Test Suites:",
        *[f"  {s}" for s in stats.suite_summaries],
        "",
        "Aggregate Correctness (Valid Identity Only):",
        f"  Total instances:      {stats.instances}",
        f"  Total rows checked:   {stats.rows} (positive={stats.positive_rows}, zero={stats.zero_rows})",
        f"  Total readouts:       {stats.readouts} (9 per row: 3 channels x 3 carries)",
        f"  Exact mismatches:     {stats.exact_mismatches}",
        f"  False positives:      {stats.false_positives}",
        f"  False negatives:      {stats.false_negatives}",
        "",
        "Numerical Error Tracking (Valid Identity Only):",
        f"  Max readout |Re(z)-exact|:   {stats.max_real_err:.3e}",
        f"  Max readout |Im(z)|:         {stats.max_imag_err:.3e}",
        f"  Max readout |z-exact|:       {stats.max_abs_err:.3e}  (rounding margin: 0.5)",
        f"  Max per-channel |z-exact|:   ch1={stats.max_ch_err[0]:.3e}, ch2={stats.max_ch_err[1]:.3e}, ch3={stats.max_ch_err[2]:.3e}",
        f"  Max combined |unrnd-oracle|: {stats.max_combined_err:.3e}",
        f"  Worst readout case:          {stats.worst_case_desc}",
        "",
        "Wrap/Carry Sector Coverage (u = high-wrap in {0,1,2}, w = low-carry in {0,1,2}):",
        "  Distinct ordered hits: " + ", ".join(
            f"(u={u},w={w}):{stats.distinct_uw[(u, w)]}"
            for u, w in [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
        ),
        "  Diag-2 (2x_i+x_k=0):   " + ", ".join(
            f"(u={u},w={w}):{stats.diag2_uw[(u, w)]}"
            for u, w in sorted(stats.diag2_uw)
        ),
        "  Diag-3 (x_i+2x_j=0):   " + ", ".join(
            f"(u={u},w={w}):{stats.diag3_uw[(u, w)]}"
            for u, w in sorted(stats.diag3_uw)
        ),
        "  Self-3 (3x_i=0):       " + ", ".join(
            f"(u={u},w={w}):{stats.self3_uw[(u, w)]}"
            for u, w in sorted(stats.self3_uw)
        ),
        "",
        "Adverse Controls (excluded from identity error stats; all must fail):",
        *control_lines,
        "",
    ]

    report_text = "\n".join(report_lines)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "channels_results.txt")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    print(report_text, end="")


if __name__ == "__main__":
    main()
