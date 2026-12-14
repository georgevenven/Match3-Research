#!/usr/bin/env python3
"""Verification suite for the k = d + 1 (d >= 2) DISJ -> zero-sum reduction.

Encoding (from Tags.lean / KLower.lean / DistinctLower.lean, for bitstrings
a, b of length n >= 1, order k = d + 1 with d >= 2, modulus M):
  - target index 0:                  1 (mod M)
  - index 1 + i (i = 0..n-1):        (1 + d * u_i) % M if a[i] else 1 % M
  - index n + 1 + i (i = 0..n-1):    (1 - (d + 1) - d * u_i) % M if b[i] else 1 % M
  - extra sentinel j in [2n+1, N-1]: 1 % M
where u_i = n + i in [n, 2n).

Proven sharp modulus bound (Tags.sound, TagArithmetic.force, KLower.correct):
  For M >= 2 * d^2 * n (prime or composite) and N >= 2n + 1:
    There exist d ordered indices (j_1, ..., j_d) in {0, ..., N-1}^d (reuse allowed)
    such that (x[0] + sum_r x[j_r]) % M == 0  iff  exists i with a[i] == 1 and b[i] == 1.
  The bound is sharp for every d >= 2 and n >= 1: at M = 2 * d^2 * n - 1,
  the disjoint pair a = 0^n, b = 0^{n-1}1 admits the false-positive tuple (2n, ..., 2n).

Distinct-index witnesses (DistinctLower.correct):
  For M >= 2 * d^2 * n and N >= 2n + d - 1 (at least d - 2 extra copies of the
  sentinel 1 beyond index 0):
    There exists a d-element subset U of {1, ..., N-1} (distinct indices, excluding
    target 0) such that (x[0] + sum_{j in U} x[j]) % M == 0  iff  a and b intersect.
"""

from __future__ import annotations

import argparse
import itertools
import random
from typing import Dict, List, Optional, Sequence, Tuple


def encode(
    n: int,
    d: int,
    M: int,
    N: int,
    a: Sequence[int],
    b: Sequence[int],
) -> List[int]:
    """Build the length-N encoded token sequence modulo M."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if d < 2:
        raise ValueError("d must be >= 2")
    if M < 2:
        raise ValueError("M must be >= 2")
    if N < 2 * n + 1:
        raise ValueError("N must be >= 2n + 1")
    if len(a) != n or len(b) != n:
        raise ValueError("a and b must have length n")

    one = 1 % M
    seq = [one] * N
    for i in range(n):
        u = n + i
        if a[i]:
            seq[1 + i] = (1 + d * u) % M
        if b[i]:
            seq[n + 1 + i] = (1 - (d + 1) - d * u) % M
    return seq


def intersects(a: Sequence[int], b: Sequence[int]) -> bool:
    """Return True iff bitstrings a and b share a 1-coordinate."""
    return any(ai and bi for ai, bi in zip(a, b))


def int_to_bits(val: int, n: int) -> Tuple[int, ...]:
    """Convert integer bitmask in [0, 2^n) to length-n tuple of 0/1."""
    return tuple((val >> i) & 1 for i in range(n))


def bits_str(bits: Sequence[int]) -> str:
    return "".join("1" if bit else "0" for bit in bits)


def is_prime(m: int) -> bool:
    """Deterministic primality test for m >= 2."""
    if m < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if m == p:
            return True
        if m % p == 0:
            return False
    # Deterministic Miller-Rabin bases valid for all 64-bit integers.
    r = 0
    s = m - 1
    while s % 2 == 0:
        r += 1
        s //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= m:
            continue
        x = pow(a, s, m)
        if x == 1 or x == m - 1:
            continue
        for _ in range(r - 1):
            x = pow(x, 2, m)
            if x == m - 1:
                break
        else:
            return False
    return True


def next_prime(start: int) -> int:
    m = max(2, start)
    if m > 2 and m % 2 == 0:
        m += 1
    while not is_prime(m):
        m += 2 if m > 2 else 1
    return m


def next_composite(start: int) -> int:
    m = max(4, start)
    while is_prime(m):
        m += 1
    return m


def _first_index_by_value(seq: Sequence[int]) -> Dict[int, int]:
    mapping: Dict[int, int] = {}
    for idx, val in enumerate(seq):
        if val not in mapping:
            mapping[val] = idx
    return mapping


def has_zero_sum_bitset(
    seq: Sequence[int],
    d: int,
    M: int,
    return_witness: bool = False,
) -> Tuple[bool, Optional[Tuple[int, ...]]]:
    """Exact d-fold modular sumset check (reuse allowed) using Python big-int bitsets."""
    target = (-seq[0]) % M
    uniq_vals = sorted(set(seq))
    full_mask = (1 << M) - 1

    if return_witness:
        layers = [1]  # layer[t] has bit s set iff s is in t-fold sumset
        mask = 1
        for _ in range(d):
            nxt = 0
            for v in uniq_vals:
                if v == 0:
                    nxt |= mask
                else:
                    nxt |= ((mask << v) & full_mask) | (mask >> (M - v))
            mask = nxt
            layers.append(mask)
        if not ((mask >> target) & 1):
            return False, None
        val_to_idx = _first_index_by_value(seq)
        cur = target
        rev_witness: List[int] = []
        for t in range(d, 0, -1):
            prev_layer = layers[t - 1]
            found = False
            for v in uniq_vals:
                prev = (cur - v) % M
                if (prev_layer >> prev) & 1:
                    rev_witness.append(val_to_idx[v])
                    cur = prev
                    found = True
                    break
            if not found:
                raise AssertionError("Witness backtracking failed unexpectedly")
        witness = tuple(reversed(rev_witness))
        assert (seq[0] + sum(seq[j] for j in witness)) % M == 0
        return True, witness

    mask = 1
    for _ in range(d):
        nxt = 0
        for v in uniq_vals:
            if v == 0:
                nxt |= mask
            else:
                nxt |= ((mask << v) & full_mask) | (mask >> (M - v))
        mask = nxt
    return bool((mask >> target) & 1), None


def has_zero_sum_sparse(
    seq: Sequence[int],
    d: int,
    M: int,
    return_witness: bool = False,
) -> Tuple[bool, Optional[Tuple[int, ...]]]:
    """Exact d-fold modular sumset check using hash sets (for huge M, small d)."""
    target = (-seq[0]) % M
    uniq_vals = sorted(set(seq))

    if return_witness:
        layers: List[set[int]] = [{0}]
        cur_set = {0}
        for _ in range(d):
            nxt: set[int] = set()
            for s in cur_set:
                for v in uniq_vals:
                    nxt.add((s + v) % M)
            cur_set = nxt
            layers.append(cur_set)
        if target not in cur_set:
            return False, None
        val_to_idx = _first_index_by_value(seq)
        cur = target
        rev_witness: List[int] = []
        for t in range(d, 0, -1):
            prev_layer = layers[t - 1]
            for v in uniq_vals:
                prev = (cur - v) % M
                if prev in prev_layer:
                    rev_witness.append(val_to_idx[v])
                    cur = prev
                    break
            else:
                raise AssertionError("Sparse witness backtracking failed")
        witness = tuple(reversed(rev_witness))
        assert (seq[0] + sum(seq[j] for j in witness)) % M == 0
        return True, witness

    cur_set = {0}
    for _ in range(d):
        nxt = set()
        for s in cur_set:
            for v in uniq_vals:
                nxt.add((s + v) % M)
        cur_set = nxt
    return (target in cur_set), None


def has_zero_sum(
    seq: Sequence[int],
    d: int,
    M: int,
    return_witness: bool = False,
    bitset_threshold: int = 4_000_000,
) -> Tuple[bool, Optional[Tuple[int, ...]]]:
    if M <= bitset_threshold:
        return has_zero_sum_bitset(seq, d, M, return_witness=return_witness)
    return has_zero_sum_sparse(seq, d, M, return_witness=return_witness)


def has_zero_sum_bruteforce(
    seq: Sequence[int],
    d: int,
    M: int,
) -> Tuple[bool, int]:
    """Literal check over all N^d ordered d-tuples (j_1, ..., j_d)."""
    N = len(seq)
    x0 = seq[0]
    checked = 0
    for idxs in itertools.product(range(N), repeat=d):
        checked += 1
        if (x0 + sum(seq[j] for j in idxs)) % M == 0:
            return True, checked
    return False, checked


def has_zero_sum_no_target_reuse_bitset(seq: Sequence[int], d: int, M: int) -> bool:
    """Check zero sum when index 0 cannot be chosen among the d other indices (reuse of 1..N-1 allowed)."""
    target = (-seq[0]) % M
    uniq_vals = sorted(set(seq[1:]))
    full_mask = (1 << M) - 1
    mask = 1
    for _ in range(d):
        nxt = 0
        for v in uniq_vals:
            if v == 0:
                nxt |= mask
            else:
                nxt |= ((mask << v) & full_mask) | (mask >> (M - v))
        mask = nxt
    return bool((mask >> target) & 1)


def has_distinct_zero_sum_dp(
    seq: Sequence[int],
    d: int,
    M: int,
    return_witness: bool = False,
) -> Tuple[bool, Optional[Tuple[int, ...]]]:
    """Exact subset DP for d distinct indices in {1, ..., N-1} (excluding target 0)."""
    N = len(seq)
    if N - 1 < d:
        return False, None
    target = (-seq[0]) % M
    full_mask = (1 << M) - 1
    dp = [0] * (d + 1)
    dp[0] = 1

    if return_witness:
        history: List[List[int]] = [dp.copy()]
        for k in range(1, N):
            v = seq[k] % M
            limit = min(d, k)
            for c in range(limit, 0, -1):
                prev = dp[c - 1]
                if prev:
                    if v == 0:
                        dp[c] |= prev
                    else:
                        dp[c] |= ((prev << v) & full_mask) | (prev >> (M - v))
            history.append(dp.copy())
        if not ((dp[d] >> target) & 1):
            return False, None
        cur = target
        rem = d
        chosen: List[int] = []
        for k in range(N - 1, 0, -1):
            if rem == 0:
                break
            if (history[k - 1][rem] >> cur) & 1:
                continue
            v = seq[k] % M
            prev_sum = (cur - v) % M
            if (history[k - 1][rem - 1] >> prev_sum) & 1:
                chosen.append(k)
                cur = prev_sum
                rem -= 1
            else:
                raise AssertionError("Distinct witness backtracking failed unexpectedly")
        if rem != 0 or cur != 0:
            raise AssertionError("Distinct witness backtracking ended with non-zero remainder")
        witness = tuple(reversed(chosen))
        assert len(witness) == d
        assert len(set(witness)) == d
        assert 0 not in witness
        assert all(1 <= j < N for j in witness)
        assert (seq[0] + sum(seq[j] for j in witness)) % M == 0
        return True, witness

    for k in range(1, N):
        v = seq[k] % M
        limit = min(d, k)
        for c in range(limit, 0, -1):
            prev = dp[c - 1]
            if prev:
                if v == 0:
                    dp[c] |= prev
                else:
                    dp[c] |= ((prev << v) & full_mask) | (prev >> (M - v))
    return bool((dp[d] >> target) & 1), None


def has_distinct_zero_sum_combinations(
    seq: Sequence[int],
    d: int,
    M: int,
) -> Tuple[bool, int]:
    """Literal brute-force oracle over all C(N - 1, d) subsets of {1, ..., N-1}."""
    N = len(seq)
    if N - 1 < d:
        return False, 0
    x0 = seq[0]
    checked = 0
    for comb in itertools.combinations(range(1, N), d):
        checked += 1
        if (x0 + sum(seq[j] for j in comb)) % M == 0:
            return True, checked
    return False, checked


def run_bruteforce_crosscheck() -> Tuple[List[str], int, int]:
    """Suite 1: Cross-check sumset engine against literal N^d ordered-tuple search at sharp M."""
    lines = ["=== SUITE 1: BRUTE-FORCE ORDERED-TUPLE CROSS-CHECK (SHARP M >= 2*d^2*n) ==="]
    configs = [
        (1, 2, 3),
        (1, 2, 4),
        (1, 3, 3),
        (1, 4, 3),
        (2, 2, 5),
        (2, 2, 6),
        (2, 3, 5),
        (2, 4, 5),
        (3, 2, 7),
        (3, 3, 7),
    ]
    total_instances = 0
    total_tuples_checked = 0
    tp = tn = fp = fn = engine_mismatches = 0
    prime_instances = comp_instances = 0

    for n, d, N in configs:
        M_sharp = 2 * d * d * n
        M_prime = next_prime(M_sharp)
        for M, is_p in ((M_sharp, False), (M_prime, True)):
            assert is_prime(M) == is_p
            for ma in range(1 << n):
                a = int_to_bits(ma, n)
                for mb in range(1 << n):
                    b = int_to_bits(mb, n)
                    seq = encode(n, d, M, N, a, b)
                    exp = intersects(a, b)
                    bf_ans, checked = has_zero_sum_bruteforce(seq, d, M)
                    ss_ans, _ = has_zero_sum_bitset(seq, d, M)
                    total_instances += 1
                    total_tuples_checked += checked
                    if is_p:
                        prime_instances += 1
                    else:
                        comp_instances += 1
                    if bf_ans != ss_ans:
                        engine_mismatches += 1
                    if exp and bf_ans:
                        tp += 1
                    elif (not exp) and (not bf_ans):
                        tn += 1
                    elif (not exp) and bf_ans:
                        fp += 1
                    else:
                        fn += 1

    lines.append(
        f"Configs tested: {len(configs)} (each at sharp M=2*d^2*n composite & next_prime) | "
        f"Instances: {total_instances} (prime_M={prime_instances}, composite_M={comp_instances}) | "
        f"Ordered tuples evaluated: {total_tuples_checked}"
    )
    lines.append(
        f"TP={tp} TN={tn} FP={fp} FN={fn} | "
        f"Sumset-vs-bruteforce mismatches={engine_mismatches}"
    )
    return lines, fp + fn + engine_mismatches, total_instances


def run_exhaustive_small() -> Tuple[List[str], int, int]:
    """Suite 2: Exhaustive n in 1..5 and d in 2..10 via modular sumsets at sharp M >= 2*d^2*n."""
    lines = ["=== SUITE 2: EXHAUSTIVE SMALL n<=5, d=2..10 (MODULAR SUMSETS, M >= 2*d^2*n) ==="]
    lines.append(
        "Each (n, d) tested exhaustively over all 4^n bitstring pairs (a, b) at:"
    )
    lines.append(
        "  (a) sharp exact bound M = 2*d^2*n (composite), N = 2n + 1"
    )
    lines.append(
        "  (b) smallest prime M >= 2*d^2*n, N = 2n + 1"
    )
    lines.append(
        "  (c) padded sequence N = 2n + 4 at M = 2*d^2*n"
    )

    grand_total = grand_tp = grand_tn = grand_fp = grand_fn = 0
    per_n_stats: Dict[int, List[int]] = {n: [0, 0, 0, 0, 0] for n in range(1, 6)}
    per_d_stats: Dict[int, List[int]] = {d: [0, 0, 0, 0, 0] for d in range(2, 11)}

    for n in range(1, 6):
        bit_tuples = [int_to_bits(m, n) for m in range(1 << n)]
        for d in range(2, 11):
            M_bound = 2 * d * d * n
            M_prime = next_prime(M_bound)
            assert not is_prime(M_bound)
            assert is_prime(M_prime)
            test_modes = [
                (M_bound, 2 * n + 1),
                (M_prime, 2 * n + 1),
                (M_bound, 2 * n + 4),
            ]

            for M, N in test_modes:
                for a in bit_tuples:
                    for b in bit_tuples:
                        seq = encode(n, d, M, N, a, b)
                        exp = intersects(a, b)
                        got, _ = has_zero_sum_bitset(seq, d, M)
                        grand_total += 1
                        per_n_stats[n][0] += 1
                        per_d_stats[d][0] += 1
                        if exp and got:
                            grand_tp += 1
                            per_n_stats[n][1] += 1
                            per_d_stats[d][1] += 1
                        elif (not exp) and (not got):
                            grand_tn += 1
                            per_n_stats[n][2] += 1
                            per_d_stats[d][2] += 1
                        elif (not exp) and got:
                            grand_fp += 1
                            per_n_stats[n][3] += 1
                            per_d_stats[d][3] += 1
                        else:
                            grand_fn += 1
                            per_n_stats[n][4] += 1
                            per_d_stats[d][4] += 1

    lines.append("By n (aggregated over d=2..10 and modulus/padding modes):")
    for n in range(1, 6):
        tot, tp, tn, fp, fn = per_n_stats[n]
        lines.append(f"  n={n}: total={tot:6d} TP={tp:6d} TN={tn:5d} FP={fp} FN={fn}")

    lines.append("By d (aggregated over n=1..5 and modulus/padding modes):")
    for d in range(2, 11):
        tot, tp, tn, fp, fn = per_d_stats[d]
        lines.append(f"  d={d:2d}: total={tot:6d} TP={tp:6d} TN={tn:5d} FP={fp} FN={fn}")

    lines.append(
        f"Exhaustive subtotal: total={grand_total} TP={grand_tp} TN={grand_tn} "
        f"FP={grand_fp} FN={grand_fn}"
    )
    return lines, grand_fp + grand_fn, grand_total


def _random_pair(
    rng: random.Random,
    n: int,
    want_intersect: bool,
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Generate a random pair (a, b) with controlled intersection and varied density."""
    if not want_intersect:
        mode = rng.randrange(4)
        if mode == 0:
            # Maximal disjoint complement (high weight on both sides).
            a = [rng.randrange(2) for _ in range(n)]
            b = [1 - bit for bit in a]
        elif mode == 1:
            # Sparse disjoint.
            a = [0] * n
            b = [0] * n
            for i in range(n):
                r = rng.randrange(4)
                if r == 0:
                    a[i] = 1
                elif r == 1:
                    b[i] = 1
        elif mode == 2:
            # Disjoint random partition with random drop.
            a = [0] * n
            b = [0] * n
            for i in range(n):
                r = rng.randrange(3)
                if r == 0:
                    a[i] = 1
                elif r == 1:
                    b[i] = 1
        else:
            # One-sided dense, one-sided single bit.
            idx = rng.randrange(n)
            a = [1 if i != idx else 0 for i in range(n)]
            b = [1 if i == idx else 0 for i in range(n)]
            if rng.randrange(2):
                a, b = b, a
        return tuple(a), tuple(b)
    else:
        mode = rng.randrange(3)
        if mode == 0:
            # Exactly one shared 1-bit, all other bits complementary.
            idx = rng.randrange(n)
            a = [rng.randrange(2) for _ in range(n)]
            b = [1 - bit for bit in a]
            a[idx] = 1
            b[idx] = 1
        elif mode == 1:
            # Random density with forced overlap.
            a = [rng.randrange(2) for _ in range(n)]
            b = [rng.randrange(2) for _ in range(n)]
            idx = rng.randrange(n)
            a[idx] = 1
            b[idx] = 1
        else:
            # Sparse single overlap.
            idx = rng.randrange(n)
            a = [1 if i == idx else 0 for i in range(n)]
            b = [1 if i == idx else 0 for i in range(n)]
        return tuple(a), tuple(b)


def run_larger_random(seed: int) -> Tuple[List[str], int, int]:
    """Suite 3: Larger random d and composite/prime M >= 2*d^2*n (including huge M)."""
    lines = [f"=== SUITE 3: LARGER RANDOM d AND COMPOSITE/PRIME M >= 2*d^2*n (seed={seed}) ==="]
    rng = random.Random(seed)

    # Part 3A: Larger d (11..100) with sharp, resonant, random composite and prime M >= 2*d^2*n.
    milestone_ds = [12, 17, 25, 32, 48, 64, 80, 100]
    random_ds = [rng.randint(11, 75) for _ in range(24)]
    all_ds = milestone_ds + random_ds

    total_a = tp_a = tn_a = fp_a = fn_a = 0
    prime_count_a = comp_count_a = 0
    max_d_a = 0
    max_M_a = 0
    witnesses_verified = 0

    for d in all_ds:
        n_max = 12 if d <= 40 else (8 if d <= 70 else 6)
        n = rng.randint(2, n_max)
        bound = 2 * d * d * n
        N_choices = [2 * n + 1, 2 * n + 1 + rng.randint(1, 5)]

        # Construct both prime and composite moduli >= 2*d^2*n.
        m_comp_sharp = bound  # always composite since d >= 2 => even and >= 8
        lcm_step = d * (d + 1)
        m_comp_res = ((bound + lcm_step - 1) // lcm_step) * lcm_step
        if is_prime(m_comp_res):
            m_comp_res += lcm_step
        m_comp_rand = next_composite(bound + rng.randint(1, max(50, 3 * bound)))
        m_prime_1 = next_prime(bound)
        m_prime_2 = next_prime(bound + rng.randint(10, max(50, bound // 2)))

        moduli = [
            (m_comp_sharp, False),
            (m_comp_res, False),
            (m_comp_rand, False),
            (m_prime_1, True),
            (m_prime_2, True),
        ]

        for M, is_p in moduli:
            assert M >= bound
            assert is_prime(M) == is_p
            N = rng.choice(N_choices)
            # Test 1 disjoint + 1 intersecting pair per modulus.
            for want in (False, True):
                a, b = _random_pair(rng, n, want)
                seq = encode(n, d, M, N, a, b)
                exp = intersects(a, b)
                assert exp == want
                need_w = want and (d <= 25)
                got, wit = has_zero_sum(seq, d, M, return_witness=need_w)
                if need_w and got and wit is not None:
                    assert len(wit) == d
                    assert (seq[0] + sum(seq[j] for j in wit)) % M == 0
                    witnesses_verified += 1
                total_a += 1
                if is_p:
                    prime_count_a += 1
                else:
                    comp_count_a += 1
                max_d_a = max(max_d_a, d)
                max_M_a = max(max_M_a, M)
                if exp and got:
                    tp_a += 1
                elif (not exp) and (not got):
                    tn_a += 1
                elif (not exp) and got:
                    fp_a += 1
                else:
                    fn_a += 1

    lines.append(
        f"Part 3A (larger d in [11, {max_d_a}], bitset sumsets): "
        f"total={total_a} (prime_M={prime_count_a}, composite_M={comp_count_a})"
    )
    lines.append(
        f"  max_d={max_d_a}, max_M={max_M_a}, verified_witnesses={witnesses_verified} | "
        f"TP={tp_a} TN={tn_a} FP={fp_a} FN={fn_a}"
    )

    # Part 3B: Huge prime & composite moduli (up to ~10^9) via sparse sumsets.
    huge_moduli = [
        (10_000_019, True),
        (10_000_000, False),
        (100_000_007, True),
        (100_000_000, False),
        (1_000_000_007, True),
        (1_000_000_000, False),
        ((1 << 30), False),
        (next_prime(1 << 30), True),
    ]
    total_b = tp_b = tn_b = fp_b = fn_b = 0
    prime_count_b = comp_count_b = 0
    for M, is_p in huge_moduli:
        assert is_prime(M) == is_p
        for d in (2, 3, 4):
            n = 4 if d <= 3 else 3
            assert M >= 2 * d * d * n
            N = 2 * n + 1 + (d % 3)
            for want in (False, True):
                a, b = _random_pair(rng, n, want)
                seq = encode(n, d, M, N, a, b)
                exp = intersects(a, b)
                got, wit = has_zero_sum_sparse(seq, d, M, return_witness=want)
                if want and got and wit is not None:
                    assert (seq[0] + sum(seq[j] for j in wit)) % M == 0
                total_b += 1
                if is_p:
                    prime_count_b += 1
                else:
                    comp_count_b += 1
                if exp and got:
                    tp_b += 1
                elif (not exp) and (not got):
                    tn_b += 1
                elif (not exp) and got:
                    fp_b += 1
                else:
                    fn_b += 1

    lines.append(
        f"Part 3B (huge M up to {max(m for m, _ in huge_moduli)}, sparse sumsets): "
        f"total={total_b} (prime_M={prime_count_b}, composite_M={comp_count_b})"
    )
    lines.append(f"  TP={tp_b} TN={tn_b} FP={fp_b} FN={fn_b}")

    return lines, fp_a + fn_a + fp_b + fn_b, total_a + total_b


def run_adversarial(seed: int) -> Tuple[List[str], int, int]:
    """Suite 4: Targeted adversarial inputs and resonant moduli >= 2*d^2*n."""
    lines = ["=== SUITE 4: ADVERSARIAL EXAMPLES (M >= 2*d^2*n) ==="]
    rng = random.Random(seed + 101)

    param_pairs = [
        (4, 2),
        (5, 3),
        (6, 5),
        (8, 7),
        (10, 10),
        (12, 16),
        (8, 25),
    ]

    cat_counts: Dict[str, List[int]] = {}  # cat -> [total, tp, tn, fp, fn]
    reuse_required_verified = 0

    def record(cat: str, exp: bool, got: bool) -> None:
        if cat not in cat_counts:
            cat_counts[cat] = [0, 0, 0, 0, 0]
        rec = cat_counts[cat]
        rec[0] += 1
        if exp and got:
            rec[1] += 1
        elif (not exp) and (not got):
            rec[2] += 1
        elif (not exp) and got:
            rec[3] += 1
        else:
            rec[4] += 1

    for n, d in param_pairs:
        bound = 2 * d * d * n
        lcm_dd1 = d * (d + 1)
        m_div_d1 = ((bound + d) // (d + 1)) * (d + 1)
        m_div_dd1 = ((bound + lcm_dd1 - 1) // lcm_dd1) * lcm_dd1
        m_pow2 = 1 << (bound - 1).bit_length()
        m_prime = next_prime(bound)
        # Modulus divisible by largest tag u_{n-1} = 2n - 1.
        u_max = 2 * n - 1
        m_div_umax = ((bound + u_max - 1) // u_max) * u_max

        moduli = sorted(set([bound, m_div_d1, m_div_dd1, m_pow2, m_prime, m_div_umax]))

        cases: List[Tuple[str, Tuple[int, ...], Tuple[int, ...], int]] = [
            ("all_zeros", (0,) * n, (0,) * n, 2 * n + 1),
            ("all_ones_left_only", (1,) * n, (0,) * n, 2 * n + 1),
            ("all_ones_right_only", (0,) * n, (1,) * n, 2 * n + 1),
            (
                "disjoint_half_split",
                tuple(1 if i < n // 2 else 0 for i in range(n)),
                tuple(0 if i < n // 2 else 1 for i in range(n)),
                2 * n + 1,
            ),
            (
                "disjoint_alternating",
                tuple(i % 2 for i in range(n)),
                tuple(1 - (i % 2) for i in range(n)),
                2 * n + 1,
            ),
            (
                "disjoint_near_collision_2low_vs_high",
                tuple(1 if i in (0, 1) else 0 for i in range(n)),
                tuple(1 if i == n - 1 else 0 for i in range(n)),
                2 * n + 1,
            ),
            (
                "disjoint_near_collision_low_vs_high",
                tuple(1 if i == 0 else 0 for i in range(n)),
                tuple(1 if i == n - 1 else 0 for i in range(n)),
                2 * n + 1,
            ),
            (
                "disjoint_random_complement",
                (rc := tuple(rng.randrange(2) for _ in range(n))),
                tuple(1 - x for x in rc),
                2 * n + 5,
            ),
            (
                "intersect_all_ones_tight_N",
                (1,) * n,
                (1,) * n,
                2 * n + 1,
            ),
            (
                "intersect_single_at_0_rest_comp",
                tuple(1 if i == 0 else (i % 2) for i in range(n)),
                tuple(1 if i == 0 else (1 - (i % 2)) for i in range(n)),
                2 * n + 1,
            ),
            (
                "intersect_single_at_last_rest_comp",
                tuple(1 if i == n - 1 else (i % 2) for i in range(n)),
                tuple(1 if i == n - 1 else (1 - (i % 2)) for i in range(n)),
                2 * n + 1,
            ),
            (
                "intersect_extra_padding",
                tuple(1 if i == n // 2 else 0 for i in range(n)),
                tuple(1 if i == n // 2 else 0 for i in range(n)),
                2 * n + 10,
            ),
        ]

        for M in moduli:
            for cat, a, b, N in cases:
                seq = encode(n, d, M, N, a, b)
                exp = intersects(a, b)
                got, _ = has_zero_sum_bitset(seq, d, M)
                record(cat, exp, got)

                # For d >= 3, tight N = 2n + 1, and a = b = 1^n, index 0 is the
                # sole token equal to 1; verify reuse of index 0 is genuinely needed.
                if cat == "intersect_all_ones_tight_N" and d >= 3:
                    no_reuse = has_zero_sum_no_target_reuse_bitset(seq, d, M)
                    assert not no_reuse, (
                        f"Expected index-0 reuse to be necessary for n={n}, d={d}, M={M}"
                    )
                    reuse_required_verified += 1

    total = tp = tn = fp = fn = 0
    for cat, (c_tot, c_tp, c_tn, c_fp, c_fn) in cat_counts.items():
        total += c_tot
        tp += c_tp
        tn += c_tn
        fp += c_fp
        fn += c_fn
        lines.append(
            f"  {cat:38s}: total={c_tot:3d} TP={c_tp:3d} TN={c_tn:3d} FP={c_fp} FN={c_fn}"
        )

    lines.append(
        f"Adversarial subtotal: total={total} TP={tp} TN={tn} FP={fp} FN={fn}"
    )
    lines.append(
        f"Index-0 reuse necessity checks (d>=3, N=2n+1, a=b=1^n): "
        f"{reuse_required_verified}/{reuse_required_verified} confirmed "
        f"(0 zero-sums without reusing target index 0)"
    )
    return lines, fp + fn, total


def run_sharp_boundary_and_small_M() -> Tuple[List[str], int, int]:
    """Suite 5: Exact threshold scan, sharp M=2*d^2*n vs M=2*d^2*n-1 negative controls for d>=2."""
    lines = ["=== SUITE 5: SHARP BOUNDARY M=2*d^2*n VS M=2*d^2*n-1 NEGATIVE CONTROLS ==="]
    unexpected_errors = 0
    valid_checked = 0

    # Part 5A: Exhaustive scan of M in [2, 4*d^2*n] for small (n, d).
    lines.append("Part 5A: Exhaustive scan over M in [2, 4*d^2*n] (all 4^n pairs per M):")
    scan_configs = [(1, 2), (2, 2), (3, 2), (1, 3), (2, 3), (1, 4), (1, 5)]

    for n, d in scan_configs:
        sharp = 2 * d * d * n
        upper = 4 * d * d * n
        N = 2 * n + 1
        bit_tuples = [int_to_bits(m, n) for m in range(1 << n)]
        failing_Ms: List[int] = []
        failing_Ms_gt_d1: List[int] = []

        for M in range(2, upper + 1):
            failed = False
            for a in bit_tuples:
                for b in bit_tuples:
                    seq = encode(n, d, M, N, a, b)
                    if has_zero_sum_bitset(seq, d, M)[0] != intersects(a, b):
                        failed = True
                        break
                if failed:
                    break
            if failed:
                failing_Ms.append(M)
                if M > d + 1:
                    failing_Ms_gt_d1.append(M)

        max_fail = failing_Ms[-1] if failing_Ms else None
        fails_at_or_above_sharp = [m for m in failing_Ms if m >= sharp]
        if max_fail != sharp - 1 or fails_at_or_above_sharp:
            unexpected_errors += 1

        lines.append(
            f"  (n={n}, d={d}): 2*d^2*n={sharp:3d}, scan_upper={upper:3d} | "
            f"failing M count={len(failing_Ms):2d}, min_fail={failing_Ms[0]}, "
            f"min_fail(>d+1)={failing_Ms_gt_d1[0]}, "
            f"max_fail={max_fail} (== 2*d^2*n - 1), "
            f"failures in [2*d^2*n, {upper}]={len(fails_at_or_above_sharp)}"
        )

    # Part 5B: Systematic sharp M=2*d^2*n (pass) vs M=2*d^2*n-1 (fail) across all d=2..20 + large d.
    lines.append(
        "Part 5B: Sharpness sweep across d in 2..20 and large d in {25,32,48,64,80,100}:"
    )
    sweep_ds = list(range(2, 21)) + [25, 32, 48, 64, 80, 100]
    sweep_total = 0
    neg_confirmed = 0
    neg_prime_count = 0
    neg_comp_count = 0
    sharp_pass_count = 0
    prime_pass_count = 0

    for d in sweep_ds:
        n_values = (1, 2, 3) if d <= 20 else (1, 2)
        for n in n_values:
            M_sharp = 2 * d * d * n
            M_neg = M_sharp - 1
            M_prime = next_prime(M_sharp)
            N = 2 * n + 1
            a_disj = (0,) * n
            b_disj = (0,) * (n - 1) + (1,)
            a_hit = b_disj

            # Negative control at M = 2*d^2*n - 1: disjoint pair MUST falsely produce zero sum.
            seq_neg = encode(n, d, M_neg, N, a_disj, b_disj)
            got_neg, wit_neg = has_zero_sum_bitset(seq_neg, d, M_neg, return_witness=True)
            # Direct algebraic check: x[0] + d * x[2n] = 1 - 2*d^2*n == 0 (mod 2*d^2*n - 1).
            alg_ok = (seq_neg[0] + d * seq_neg[2 * n]) % M_neg == 0
            if got_neg and wit_neg is not None and alg_ok:
                assert (seq_neg[0] + sum(seq_neg[j] for j in wit_neg)) % M_neg == 0
                neg_confirmed += 1
            else:
                unexpected_errors += 1

            if is_prime(M_neg):
                neg_prime_count += 1
            else:
                neg_comp_count += 1

            # Positive controls at M = 2*d^2*n (composite) and next_prime(2*d^2*n) (prime).
            for M_ok, is_p in ((M_sharp, False), (M_prime, True)):
                seq_d = encode(n, d, M_ok, N, a_disj, b_disj)
                seq_h = encode(n, d, M_ok, N, a_hit, b_disj)
                ok_d = not has_zero_sum_bitset(seq_d, d, M_ok)[0]
                ok_h = has_zero_sum_bitset(seq_h, d, M_ok)[0]
                valid_checked += 2
                if ok_d and ok_h:
                    if is_p:
                        prime_pass_count += 1
                    else:
                        sharp_pass_count += 1
                else:
                    unexpected_errors += 1

            sweep_total += 1

    lines.append(
        f"  (n, d) pairs checked={sweep_total} (d in [2..20] U {{25,32,48,64,80,100}}): "
        f"M=2*d^2*n-1 false-positive confirmed={neg_confirmed}/{sweep_total} "
        f"(prime M_neg={neg_prime_count}, composite M_neg={neg_comp_count})"
    )
    lines.append(
        f"  Matching valid checks: M=2*d^2*n (composite) passed={sharp_pass_count}/{sweep_total}, "
        f"next_prime(2*d^2*n) passed={prime_pass_count}/{sweep_total}"
    )

    # Part 5C: Explicit verified small-M failure witnesses for M < 2*d^2*n.
    lines.append("Part 5C: Explicit verified M < 2*d^2*n failure witnesses (disjoint a, b with zero sum):")
    counterexample_specs = [
        ("trivial_padding_M=d+1", 2, 3, 4, (0, 0), (0, 0)),
        ("small_nontrivial_wrap", 1, 2, 5, (1,), (0,)),
        ("small_prime_wrap", 2, 2, 11, (0, 0), (1, 0)),
        ("sharp_boundary_M=2*d^2*n-1", 1, 2, 7, (0,), (1,)),
        ("sharp_boundary_M=2*d^2*n-1", 2, 2, 15, (0, 0), (0, 1)),
        ("sharp_boundary_M=2*d^2*n-1", 1, 3, 17, (0,), (1,)),
        ("sharp_boundary_M=2*d^2*n-1", 3, 3, 53, (0, 0, 0), (0, 0, 1)),
        ("sharp_boundary_M=2*d^2*n-1", 4, 5, 199, (0, 0, 0, 0), (0, 0, 0, 1)),
        ("sharp_boundary_M=2*d^2*n-1", 5, 10, 999, (0, 0, 0, 0, 0), (0, 0, 0, 0, 1)),
        (
            "sharp_boundary_M=2*d^2*n-1",
            10,
            20,
            7999,
            (0,) * 10,
            (0,) * 9 + (1,),
        ),
    ]

    verified_failures = 0
    for label, n, d, M, a, b in counterexample_specs:
        sharp = 2 * d * d * n
        m_prime = next_prime(sharp)
        N = 2 * n + 1
        assert M < sharp
        assert not intersects(a, b)
        seq = encode(n, d, M, N, a, b)
        got, wit = has_zero_sum_bitset(seq, d, M, return_witness=True)
        if not got or wit is None:
            unexpected_errors += 1
            lines.append(f"  ERROR: expected failure not found for {label}")
            continue
        raw_sum = seq[0] + sum(seq[j] for j in wit)
        assert raw_sum % M == 0
        verified_failures += 1

        # Verify M = 2*d^2*n (composite) and next_prime(2*d^2*n) (prime) both pass on this pair.
        ok_sharp = not has_zero_sum_bitset(encode(n, d, sharp, N, a, b), d, sharp)[0]
        ok_prime = not has_zero_sum_bitset(encode(n, d, m_prime, N, a, b), d, m_prime)[0]
        valid_checked += 2
        if not (ok_sharp and ok_prime):
            unexpected_errors += 1

        m_kind = "prime" if is_prime(M) else "comp"
        wit_str = str(wit) if len(wit) <= 6 else f"({wit[0]},) * {len(wit)}"
        tok_str = (
            str(seq)
            if len(seq) <= 7
            else f"[{seq[0]}, ..., seq[{wit[0]}]={seq[wit[0]]}] (len={len(seq)})"
        )
        lines.append(
            f"  [{label}] n={n}, d={d}, N={N}, M={M} ({m_kind}, < 2*d^2*n={sharp}): "
            f"a={bits_str(a)}, b={bits_str(b)} (disjoint) | "
            f"seq={tok_str} | witness={wit_str} | "
            f"sum={raw_sum} == 0 (mod {M}) | "
            f"M=2*d^2*n ok={ok_sharp}, next_prime={m_prime} ok={ok_prime}"
        )

    lines.append(
        f"Verified small-M counterexamples: {verified_failures}/{len(counterexample_specs)} "
        f"| unexpected_errors={unexpected_errors}"
    )
    return lines, unexpected_errors, valid_checked


def run_distinct_witnesses(seed: int) -> Tuple[List[str], int, int]:
    """Suite 6: Distinct-index witnesses (N >= 2n + d - 1, d - 2 extra sentinels, excluding 0)."""
    lines = [
        "=== SUITE 6: DISTINCT WITNESSES (N >= 2n + d - 1, d-2 EXTRA SENTINELS, EXCL. TARGET 0) ==="
    ]
    errors = 0
    valid_total = 0

    # Part 6A: Small combinations oracle vs Subset DP cross-check (exhaustive over 4^n pairs).
    oracle_configs = [
        (1, 2, 3),   # minimal N = 2n + d - 1 (0 extra sentinels)
        (1, 2, 4),   # 1 extra sentinel
        (1, 3, 4),   # minimal (1 extra sentinel)
        (1, 3, 5),   # 2 extra sentinels
        (1, 4, 5),   # minimal (2 extra sentinels)
        (2, 2, 5),   # minimal (0 extra sentinels)
        (2, 3, 6),   # minimal (1 extra sentinel)
        (2, 4, 7),   # minimal (2 extra sentinels)
        (2, 5, 8),   # minimal (3 extra sentinels)
        (3, 2, 7),   # minimal (0 extra sentinels)
        (3, 3, 8),   # minimal (1 extra sentinel)
        (3, 4, 9),   # minimal (2 extra sentinels)
        (4, 3, 10),  # minimal (1 extra sentinel)
    ]

    ora_inst = ora_combs = ora_tp = ora_tn = ora_fp = ora_fn = ora_mismatch = 0
    ora_witnesses = 0
    for n, d, N in oracle_configs:
        assert N >= 2 * n + d - 1
        M_sharp = 2 * d * d * n
        M_prime = next_prime(M_sharp)
        for M in (M_sharp, M_prime):
            for ma in range(1 << n):
                a = int_to_bits(ma, n)
                for mb in range(1 << n):
                    b = int_to_bits(mb, n)
                    seq = encode(n, d, M, N, a, b)
                    exp = intersects(a, b)
                    comb_ans, checked = has_distinct_zero_sum_combinations(seq, d, M)
                    need_w = exp and (n <= 3)
                    dp_ans, wit = has_distinct_zero_sum_dp(seq, d, M, return_witness=need_w)
                    if need_w and dp_ans and wit is not None:
                        ora_witnesses += 1
                    ora_inst += 1
                    ora_combs += checked
                    if comb_ans != dp_ans:
                        ora_mismatch += 1
                    if exp and dp_ans:
                        ora_tp += 1
                    elif (not exp) and (not dp_ans):
                        ora_tn += 1
                    elif (not exp) and dp_ans:
                        ora_fp += 1
                    else:
                        ora_fn += 1

    valid_total += ora_inst
    errors += ora_fp + ora_fn + ora_mismatch
    lines.append(
        f"Part 6A (combinations oracle vs subset DP, {len(oracle_configs)} configs at sharp & prime M): "
        f"instances={ora_inst}, combinations_evaluated={ora_combs}"
    )
    lines.append(
        f"  TP={ora_tp} TN={ora_tn} FP={ora_fp} FN={ora_fn} | "
        f"DP-vs-combinations mismatches={ora_mismatch}, verified_distinct_witnesses={ora_witnesses}"
    )

    # Part 6B: Exhaustive Subset DP for n in 1..4, d in 2..8.
    ex_total = ex_tp = ex_tn = ex_fp = ex_fn = 0
    per_n: Dict[int, List[int]] = {n: [0, 0, 0, 0, 0] for n in range(1, 5)}
    per_d: Dict[int, List[int]] = {d: [0, 0, 0, 0, 0] for d in range(2, 9)}

    for n in range(1, 5):
        bit_tuples = [int_to_bits(m, n) for m in range(1 << n)]
        for d in range(2, 9):
            M_sharp = 2 * d * d * n
            M_prime = next_prime(M_sharp)
            N_min = 2 * n + d - 1  # exact d - 2 extra copies of sentinel 1
            N_pad = 2 * n + d + 2  # d + 1 extra copies of sentinel 1
            for M, N in ((M_sharp, N_min), (M_prime, N_min), (M_sharp, N_pad)):
                for a in bit_tuples:
                    for b in bit_tuples:
                        seq = encode(n, d, M, N, a, b)
                        exp = intersects(a, b)
                        got, _ = has_distinct_zero_sum_dp(seq, d, M)
                        ex_total += 1
                        per_n[n][0] += 1
                        per_d[d][0] += 1
                        if exp and got:
                            ex_tp += 1
                            per_n[n][1] += 1
                            per_d[d][1] += 1
                        elif (not exp) and (not got):
                            ex_tn += 1
                            per_n[n][2] += 1
                            per_d[d][2] += 1
                        elif (not exp) and got:
                            ex_fp += 1
                            per_n[n][3] += 1
                            per_d[d][3] += 1
                        else:
                            ex_fn += 1
                            per_n[n][4] += 1
                            per_d[d][4] += 1

    valid_total += ex_total
    errors += ex_fp + ex_fn
    lines.append(
        "Part 6B (exhaustive subset DP, n=1..4, d=2..8 at M=2*d^2*n, next_prime, and padded N=2n+d+2):"
    )
    lines.append("  By n:")
    for n in range(1, 5):
        tot, tp, tn, fp, fn = per_n[n]
        lines.append(f"    n={n}: total={tot:5d} TP={tp:5d} TN={tn:4d} FP={fp} FN={fn}")
    lines.append("  By d (with d-2 minimal extra sentinels):")
    for d in range(2, 9):
        tot, tp, tn, fp, fn = per_d[d]
        lines.append(f"    d={d} (d-2={d-2}): total={tot:4d} TP={tp:4d} TN={tn:3d} FP={fp} FN={fn}")
    lines.append(
        f"  Exhaustive distinct subtotal: total={ex_total} TP={ex_tp} TN={ex_tn} FP={ex_fp} FN={ex_fn}"
    )

    # Part 6C: Larger d (10..40) & adversarial distinct-witness subset DP with witness verification.
    rng = random.Random(seed + 606)
    large_ds = [10, 12, 16, 20, 25, 32, 40]
    lg_total = lg_tp = lg_tn = lg_fp = lg_fn = 0
    lg_prime = lg_comp = lg_witnesses = 0

    for d in large_ds:
        n = 5 if d <= 20 else 4
        M_sharp = 2 * d * d * n
        M_prime = next_prime(M_sharp)
        lcm_dd1 = d * (d + 1)
        M_res = ((M_sharp + lcm_dd1 - 1) // lcm_dd1) * lcm_dd1
        if is_prime(M_res):
            M_res += lcm_dd1

        N_min = 2 * n + d - 1
        N_pad = 2 * n + d + 3
        cases = [
            ((1,) * n, (1,) * n, N_min),                          # forces all d-2 extra sentinels
            ((0,) * n, (0,) * n, N_min),                          # all sentinels, disjoint
            ((0,) * n, (0,) * (n - 1) + (1,), N_min),             # sharp boundary disjoint pair
            (*_random_pair(rng, n, False), N_pad),
            (*_random_pair(rng, n, True), N_pad),
        ]
        for M, is_p in ((M_sharp, False), (M_res, False), (M_prime, True)):
            assert is_prime(M) == is_p
            for a, b, N in cases:
                seq = encode(n, d, M, N, a, b)
                exp = intersects(a, b)
                need_w = exp and (d <= 25)
                got, wit = has_distinct_zero_sum_dp(seq, d, M, return_witness=need_w)
                if need_w and got and wit is not None:
                    lg_witnesses += 1
                lg_total += 1
                if is_p:
                    lg_prime += 1
                else:
                    lg_comp += 1
                if exp and got:
                    lg_tp += 1
                elif (not exp) and (not got):
                    lg_tn += 1
                elif (not exp) and got:
                    lg_fp += 1
                else:
                    lg_fn += 1

    valid_total += lg_total
    errors += lg_fp + lg_fn
    lines.append(
        f"Part 6C (larger d in {large_ds}, subset DP): total={lg_total} "
        f"(prime_M={lg_prime}, composite_M={lg_comp}), verified_distinct_witnesses={lg_witnesses} | "
        f"TP={lg_tp} TN={lg_tn} FP={lg_fp} FN={lg_fn}"
    )

    # Part 6D: Sharpness negative controls for distinct witnesses.
    # (i) Insufficient sentinel copies: N = 2n + d - 2 fails completeness on a = b = 1^n for d >= 3.
    pad_neg_configs = [
        (1, 3), (2, 3), (3, 3),
        (1, 4), (2, 4), (3, 4),
        (2, 5), (2, 6), (3, 7), (3, 8), (4, 10), (4, 16), (4, 25),
    ]
    pad_neg_confirmed = 0
    pad_pos_confirmed = 0
    pad_oracle_checked = 0
    for n, d in pad_neg_configs:
        a = (1,) * n
        b = (1,) * n
        M_sharp = 2 * d * d * n
        M_prime = next_prime(M_sharp)
        N_short = 2 * n + d - 2  # only d - 3 extra sentinel copies (1 too few)
        N_min = 2 * n + d - 1    # exact d - 2 extra sentinel copies
        for M in (M_sharp, M_prime):
            seq_short = encode(n, d, M, N_short, a, b)
            short_dp, _ = has_distinct_zero_sum_dp(seq_short, d, M)
            if n <= 3 and d <= 5:
                short_ora, _ = has_distinct_zero_sum_combinations(seq_short, d, M)
                pad_oracle_checked += 1
                if short_ora != short_dp:
                    errors += 1
            if not short_dp:
                pad_neg_confirmed += 1
            else:
                errors += 1

            seq_min = encode(n, d, M, N_min, a, b)
            min_dp, wit_min = has_distinct_zero_sum_dp(seq_min, d, M, return_witness=True)
            valid_total += 1
            if min_dp and wit_min is not None:
                # Verify all d - 2 extra sentinel indices [2n+1 .. 2n+d-2] are used.
                extra_sentinels = set(range(2 * n + 1, N_min))
                assert extra_sentinels.issubset(set(wit_min))
                pad_pos_confirmed += 1
            else:
                errors += 1

    total_pad_checks = 2 * len(pad_neg_configs)
    lines.append(
        f"Part 6D (padding sharpness negative control, d>=3, a=b=1^n): "
        f"N=2n+d-2 fails completeness={pad_neg_confirmed}/{total_pad_checks} "
        f"(oracle cross-checks={pad_oracle_checked}), "
        f"N=2n+d-1 succeeds with all d-2 sentinels={pad_pos_confirmed}/{total_pad_checks}"
    )

    # (ii) Small-M distinct-witness false-positive controls (M < 2*d^2*n).
    # For n >= d and a=0^n, b=1^n, picking the d largest distinct high tags gives
    # sum = 1 - 2*d^2*n + d^2*(d-1)/2 == 0 (mod M_distinct_fail).
    distinct_small_M_specs = [
        ("distinct_trivial_M=d+1", 2, 3, 4, (0, 0), (0, 0)),
        ("distinct_high_wrap_prime", 2, 2, 13, (0, 0), (1, 1)),
        ("distinct_high_wrap_comp", 3, 2, 21, (0, 0, 0), (1, 1, 1)),
        ("distinct_high_wrap_comp", 3, 3, 44, (0, 0, 0), (1, 1, 1)),
        ("distinct_high_wrap_prime", 4, 4, 103, (0, 0, 0, 0), (1, 1, 1, 1)),
    ]
    dist_fp_confirmed = 0
    for label, n, d, M, a, b in distinct_small_M_specs:
        if label.endswith("_prime"):
            assert is_prime(M)
        elif label.endswith("_comp"):
            assert not is_prime(M)
        sharp = 2 * d * d * n
        m_prime = next_prime(sharp)
        N = 2 * n + d - 1
        assert M < sharp
        assert not intersects(a, b)
        seq = encode(n, d, M, N, a, b)
        dp_ans, wit = has_distinct_zero_sum_dp(seq, d, M, return_witness=True)
        ora_ans, _ = has_distinct_zero_sum_combinations(seq, d, M)
        ok_sharp = not has_distinct_zero_sum_dp(encode(n, d, sharp, N, a, b), d, sharp)[0]
        ok_prime = not has_distinct_zero_sum_dp(encode(n, d, m_prime, N, a, b), d, m_prime)[0]
        valid_total += 2
        if dp_ans and ora_ans and wit is not None and ok_sharp and ok_prime:
            dist_fp_confirmed += 1
        else:
            errors += 1

    lines.append(
        f"Part 6E (distinct small-M false-positive controls, M < 2*d^2*n): "
        f"confirmed={dist_fp_confirmed}/{len(distinct_small_M_specs)} "
        f"(both DP & combinations oracle detect FP; M=2*d^2*n & next_prime pass)"
    )

    return lines, errors, valid_total


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Test the k = d + 1 (d >= 2) DISJ -> zero-sum reduction (M >= 2*d^2*n)."
    )
    parser.add_argument(
        "--seed",
        type=int,
        default=20261213,
        help="Deterministic PRNG seed (default: 20261213).",
    )
    args = parser.parse_args()

    out: List[str] = [
        "DISJ -> Order-(d+1) Zero-Sum Reduction Verification",
        (
            f"Parameters: k = d + 1 (d >= 2), u_i = n + i (n = number of bits), "
            f"proven sharp bound M >= 2*d^2*n, ordered N >= 2n + 1, "
            f"distinct N >= 2n + d - 1 (excl. target 0), seed = {args.seed}"
        ),
        "",
    ]

    total_errors = 0
    ordered_valid = 0
    for runner in (
        run_bruteforce_crosscheck,
        run_exhaustive_small,
        lambda: run_larger_random(args.seed),
        lambda: run_adversarial(args.seed),
        run_sharp_boundary_and_small_M,
    ):
        sec_lines, errs, count = runner()
        out.extend(sec_lines)
        out.append("")
        total_errors += errs
        ordered_valid += count

    sec_lines, errs, distinct_valid = run_distinct_witnesses(args.seed)
    out.extend(sec_lines)
    out.append("")
    total_errors += errs

    total_valid = ordered_valid + distinct_valid
    status = "PASS" if total_errors == 0 else f"FAIL ({total_errors} errors)"
    out.append(
        f"SUMMARY: valid_regime_instances={total_valid} "
        f"(ordered={ordered_valid}, distinct={distinct_valid}), "
        f"errors={total_errors}, status={status}"
    )
    print("\n".join(out))
    return 0 if total_errors == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
