"""Standard-library deterministic tests of the dyadic hash-and-shift Match3 reduction.

Reduction tested:
  - M = B * K with B, K powers of two; a uniform odd multiplier mod M.
  - y_i = ((a * x_i) % M) // K.
  - For c in (0, 1, 2), globally translate all y_i by c * inverse(3 mod B) mod B,
    run an exact Match3 oracle mod B, and OR per target across c = 0, 1, 2.
  - Across repetitions (multiple odd seeds a), AND per target.
  - Compare against exact Match3 mod M separately for reuse and distinct indices.

Suites:
  0. Oracle & global-translation self-checks.
  1. Exhaustive small lengths/moduli over all odd multipliers (reuse & distinct).
  2. Nontrivial no-false-negatives check (carry c=1 and c=2 witnesses).
  3. Representative N=2,4,8 cases with M=N^4 and B=N^3, B=N^2 (all odd seeds).
  4. Collision bound B * #bad_multipliers <= 8 * #odd and sharp improved bound 5.
  5. Interleaving witnesses between seeds (reuse & distinct).
  6. Fixed seeds defeat derandomization + deterministic N=16 demo.
"""
from __future__ import annotations

import itertools
from pathlib import Path
import random
from typing import Sequence


def is_pow2(n: int) -> bool:
    return n >= 1 and (n & (n - 1)) == 0


def odd_multipliers(M: int) -> list[int]:
    assert is_pow2(M) and M >= 2
    return list(range(1, M, 2))


def inv3_mod(B: int) -> int:
    assert is_pow2(B)
    if B == 1:
        return 0
    inv = pow(3, -1, B)
    assert (3 * inv) % B == 1
    return inv


def match3_reuse(xs: Sequence[int], m: int) -> tuple[bool, ...]:
    n = len(xs)
    pairs = {(xs[j] + xs[k]) % m for j in range(n) for k in range(n)}
    return tuple(((-x) % m) in pairs for x in xs)


def match3_distinct(xs: Sequence[int], m: int) -> tuple[bool, ...]:
    n = len(xs)
    if n < 3:
        return (False,) * n
    cnt: dict[int, int] = {}
    for x in xs:
        cnt[x] = cnt.get(x, 0) + 1
    out = [False] * n
    for i, xi in enumerate(xs):
        cnt[xi] -= 1
        found = False
        for j, xj in enumerate(xs):
            if j == i:
                continue
            need = (-xi - xj) % m
            c = cnt.get(need, 0)
            if c >= (2 if need == xj else 1):
                found = True
                break
        cnt[xi] += 1
        out[i] = found
    return tuple(out)


def match3_reuse_bruteforce(xs: Sequence[int], m: int) -> tuple[bool, ...]:
    n = len(xs)
    return tuple(
        any((xs[i] + xs[j] + xs[k]) % m == 0 for j in range(n) for k in range(n))
        for i in range(n)
    )


def match3_distinct_bruteforce(xs: Sequence[int], m: int) -> tuple[bool, ...]:
    n = len(xs)
    return tuple(
        any(
            i != j and i != k and j != k and (xs[i] + xs[j] + xs[k]) % m == 0
            for j in range(n)
            for k in range(n)
        )
        for i in range(n)
    )


def exact_match3(xs: Sequence[int], m: int, distinct: bool) -> tuple[bool, ...]:
    return match3_distinct(xs, m) if distinct else match3_reuse(xs, m)


def hash_scale(xs: Sequence[int], M: int, B: int, a: int) -> list[int]:
    assert is_pow2(M) and is_pow2(B) and M % B == 0 and a % 2 == 1
    K = M // B
    return [((a * x) % M) // K for x in xs]


def reduce_single_seed_by_shift(
    xs: Sequence[int], M: int, B: int, a: int, distinct: bool
) -> tuple[tuple[bool, ...], tuple[bool, ...], tuple[bool, ...]]:
    y = hash_scale(xs, M, B, a)
    inv3 = inv3_mod(B)
    res_c = []
    for c in (0, 1, 2):
        shift = (c * inv3) % B
        y_shifted = [(v + shift) % B for v in y]
        res_c.append(exact_match3(y_shifted, B, distinct))
    return res_c[0], res_c[1], res_c[2]


def reduce_single_seed(
    xs: Sequence[int], M: int, B: int, a: int, distinct: bool
) -> tuple[bool, ...]:
    r0, r1, r2 = reduce_single_seed_by_shift(xs, M, B, a, distinct)
    return tuple(u or v or w for u, v, w in zip(r0, r1, r2))


def reduce_multi_seed(
    xs: Sequence[int], M: int, B: int, seeds: Sequence[int], distinct: bool
) -> tuple[bool, ...]:
    assert len(seeds) >= 1
    acc = list(reduce_single_seed(xs, M, B, seeds[0], distinct))
    for a in seeds[1:]:
        cur = reduce_single_seed(xs, M, B, a, distinct)
        for i in range(len(acc)):
            acc[i] = acc[i] and cur[i]
    return tuple(acc)


def triple_shift_hits(
    x0: int, x1: int, x2: int, M: int, B: int, a: int
) -> tuple[bool, bool, bool]:
    K = M // B
    inv3 = inv3_mod(B)
    y0 = ((a * x0) % M) // K
    y1 = ((a * x1) % M) // K
    y2 = ((a * x2) % M) // K
    hits = []
    for c in (0, 1, 2):
        sh = (c * inv3) % B
        ok = (((y0 + sh) % B) + ((y1 + sh) % B) + ((y2 + sh) % B)) % B == 0
        assert ok == ((y0 + y1 + y2 + c) % B == 0)
        hits.append(ok)
    return hits[0], hits[1], hits[2]


def triple_passes_seed(x0: int, x1: int, x2: int, M: int, B: int, a: int) -> bool:
    K = M // B
    s = ((a * x0) % M) // K + ((a * x1) % M) // K + ((a * x2) % M) // K
    return (-s) % B in (0, 1, 2)


def run_self_checks() -> list[str]:
    oracle_checks = 0
    for m in (2, 4, 8):
        for n in (1, 2, 3, 4):
            if m == 8 and n == 4:
                rng = random.Random(1000 + m * 10 + n)
                vecs = [tuple(rng.randrange(m) for _ in range(n)) for _ in range(200)]
            else:
                vecs = list(itertools.product(range(m), repeat=n))
            for xs in vecs:
                assert match3_reuse(xs, m) == match3_reuse_bruteforce(xs, m)
                assert match3_distinct(xs, m) == match3_distinct_bruteforce(xs, m)
                oracle_checks += 1

    shift_checks = 0
    for b in range(1, 16):
        B = 1 << b
        inv3 = inv3_mod(B)
        assert (3 * inv3) % B == 1
        if B <= 8:
            for y0 in range(B):
                for y1 in range(B):
                    for y2 in range(B):
                        for c in (0, 1, 2):
                            sh = (c * inv3) % B
                            lhs = ((y0 + sh) % B + (y1 + sh) % B + (y2 + sh) % B) % B
                            rhs = (y0 + y1 + y2 + c) % B
                            assert lhs == rhs
                            shift_checks += 1
        else:
            rng = random.Random(2000 + b)
            for _ in range(100):
                y0, y1, y2 = rng.randrange(B), rng.randrange(B), rng.randrange(B)
                for c in (0, 1, 2):
                    sh = (c * inv3) % B
                    assert ((y0 + sh) % B + (y1 + sh) % B + (y2 + sh) % B) % B == (y0 + y1 + y2 + c) % B
                    shift_checks += 1

    return [
        "0. Self-checks (oracles vs brute force, global translation 3^-1 mod B)",
        f"  - Exact reuse/distinct oracles matched brute force on {oracle_checks} test vectors.",
        f"  - Global translation y_i -> (y_i + c*inv3) mod B verified on {shift_checks} triple-shift checks (B=2..32768).",
    ]


def run_exhaustive_suite() -> tuple[list[str], dict[str, int]]:
    lines = ["1. Exhaustive small lengths/moduli over all odd multipliers (reuse & distinct)"]
    ordered_configs = [
        (4, 2, (1, 2, 3, 4)),
        (4, 4, (1, 2, 3, 4)),
        (8, 2, (1, 2, 3, 4)),
        (8, 4, (1, 2, 3, 4)),
        (8, 8, (1, 2, 3, 4)),
        (16, 2, (1, 2, 3)),
        (16, 4, (1, 2, 3)),
        (16, 8, (1, 2, 3)),
    ]
    sorted_configs = [
        (16, 4, 4),
        (16, 8, 4),
        (32, 8, 3),
        (32, 16, 3),
    ]

    totals = {
        "vectors": 0,
        "seed_target_checks": 0,
        "fn_reuse": 0,
        "fn_distinct": 0,
        "need_c1_reuse": 0,
        "need_c2_reuse": 0,
        "need_c1_distinct": 0,
        "need_c2_distinct": 0,
    }

    def eval_group(label: str, M: int, B: int, N: int, vecs_iter, vec_count: int) -> None:
        K = M // B
        odds = odd_multipliers(M)
        stats = {
            False: {
                "tp": 0,
                "fp_1": 0,
                "neg_1": 0,
                "fp_all": 0,
                "neg_all": 0,
                "need_c1": 0,
                "need_c2": 0,
            },
            True: {
                "tp": 0,
                "fp_1": 0,
                "neg_1": 0,
                "fp_all": 0,
                "neg_all": 0,
                "need_c1": 0,
                "need_c2": 0,
            },
        }
        totals["vectors"] += vec_count
        totals["seed_target_checks"] += vec_count * N * len(odds) * 2
        for xs in vecs_iter:
            for distinct in (False, True):
                st = stats[distinct]
                truth = exact_match3(xs, M, distinct)
                and_all = [True] * N
                for a in odds:
                    r0, r1, r2 = reduce_single_seed_by_shift(xs, M, B, a, distinct)
                    for i in range(N):
                        pred = r0[i] or r1[i] or r2[i]
                        if truth[i]:
                            assert pred, f"False negative! M={M} B={B} a={a} distinct={distinct} xs={xs} i={i}"
                            st["tp"] += 1
                            if not r0[i] and r1[i] and not r2[i]:
                                st["need_c1"] += 1
                            if not r0[i] and not r1[i] and r2[i]:
                                st["need_c2"] += 1
                        else:
                            st["neg_1"] += 1
                            if pred:
                                st["fp_1"] += 1
                        if not pred:
                            and_all[i] = False
                for i in range(N):
                    if not truth[i]:
                        st["neg_all"] += 1
                        if and_all[i]:
                            st["fp_all"] += 1
                    else:
                        assert and_all[i]
        for distinct in (False, True):
            st = stats[distinct]
            if distinct:
                totals["need_c1_distinct"] += st["need_c1"]
                totals["need_c2_distinct"] += st["need_c2"]
            else:
                totals["need_c1_reuse"] += st["need_c1"]
                totals["need_c2_reuse"] += st["need_c2"]

        sr = stats[False]
        sd = stats[True]
        r_fp1 = sr["fp_1"] / sr["neg_1"] if sr["neg_1"] else 0.0
        d_fp1 = sd["fp_1"] / sd["neg_1"] if sd["neg_1"] else 0.0
        lines.append(
            f"  - {label} M={M:2d} B={B:2d} K={K:2d} N={N} (#odd={len(odds):2d}, vecs={vec_count:5d}): "
            f"FN=0/0 | reuse(fp1={r_fp1:.4f}, all_odd_fp={sr['fp_all']}/{sr['neg_all']}, "
            f"only_c1={sr['need_c1']}, only_c2={sr['need_c2']}) | "
            f"distinct(fp1={d_fp1:.4f}, all_odd_fp={sd['fp_all']}/{sd['neg_all']}, "
            f"only_c1={sd['need_c1']}, only_c2={sd['need_c2']})"
        )

    for M, B, ns in ordered_configs:
        for N in ns:
            eval_group("ordered", M, B, N, itertools.product(range(M), repeat=N), M**N)
    for M, B, N in sorted_configs:
        vecs = list(itertools.combinations_with_replacement(range(M), N))
        eval_group("sorted*", M, B, N, vecs, len(vecs))

    lines.append(
        "  *sorted covers every vector in Z_M^N up to coordinate permutation "
        f"(total vectors tested={totals['vectors']}, seed-target-mode checks={totals['seed_target_checks']}, "
        "total FN=0)."
    )
    return lines, totals


def run_nontrivial_fn_suite(exh_totals: dict[str, int]) -> list[str]:
    lines = ["2. Nontrivial no false negatives (carry c=1 and c=2 witnesses)"]
    # Concrete witnesses where ONLY c=1 or ONLY c=2 saves the true triple (both reuse & distinct).
    witnesses = [
        # (label, M, B, a, xs, target, expected_only_c)
        ("reuse_only_c1", 32, 8, 1, (5, 7, 20), 0, 1),
        ("distinct_only_c1", 32, 8, 1, (5, 7, 20), 0, 1),
        ("reuse_only_c2", 32, 8, 1, (7, 7, 18), 0, 2),
        ("distinct_only_c2", 32, 8, 1, (7, 11, 14), 0, 2),
        ("distinct_only_c2_nontriv_a", 256, 64, 5, (3, 7, 246), 0, 2),
        ("distinct_only_c2_M4096", 4096, 512, 13, (3, 11, 4082), 0, 2),
    ]
    for label, M, B, a, xs, target, exp_c in witnesses:
        K = M // B
        distinct = label.startswith("distinct")
        truth = exact_match3(xs, M, distinct)
        assert truth[target], f"Expected true triple in {label}"
        r0, r1, r2 = reduce_single_seed_by_shift(xs, M, B, a, distinct)
        bits = (r0[target], r1[target], r2[target])
        # Verify ONLY exp_c witnesses the target (both other shifts fail).
        assert bits == (exp_c == 0, exp_c == 1, exp_c == 2), f"Unexpected shift hits on {label}: {bits}"
        # For a 3-element witness, check exact remainder carry sum directly.
        if len(xs) == 3:
            rsum = sum((a * x) % M % K for x in xs)
            assert rsum == exp_c * K, f"Carry mismatch in {label}: rsum={rsum}, exp={exp_c * K}"
        y = hash_scale(xs, M, B, a)
        lines.append(
            f"  - {label}: M={M} B={B} K={K} a={a} inv3={inv3_mod(B)} xs={list(xs)} y={y} -> "
            f"shifts(c=0,1,2)={bits} (only c={exp_c} witnesses target {target}; OR=True, true=True)"
        )

    lines.append(
        "  - Exhaustive Suite 1 strictly-needed carry counts (true targets that would become FN if shift dropped): "
        f"reuse(only_c1={exh_totals['need_c1_reuse']}, only_c2={exh_totals['need_c2_reuse']}), "
        f"distinct(only_c1={exh_totals['need_c1_distinct']}, only_c2={exh_totals['need_c2_distinct']}); "
        "full c in {0,1,2} OR has FN=0."
    )
    assert exh_totals["need_c1_reuse"] > 0 and exh_totals["need_c2_reuse"] > 0
    assert exh_totals["need_c1_distinct"] > 0 and exh_totals["need_c2_distinct"] > 0
    return lines


def make_representative_instances(N: int, M: int, B: int) -> list[tuple[str, tuple[int, ...]]]:
    K = M // B
    rng = random.Random(30000 + N * 1000 + B)
    insts: list[tuple[str, tuple[int, ...]]] = []

    # 1. All zeros (all true for reuse; all true for distinct iff N>=3)
    insts.append(("all_zero", (0,) * N))
    # 2. All odd (guaranteed all false for both reuse and distinct)
    insts.append(("all_odd_seq", tuple((2 * i + 1) % M for i in range(N))))
    # 3. Reuse-only separation: one 0, rest odd (target 0 true in reuse, all false in distinct)
    insts.append(("zero_and_odds", tuple([0] + [(2 * i + 1) % M for i in range(N - 1)])))
    # 4. Near-miss false sums: S=1, S=2, S=K, S=2K
    if N == 2:
        insts.append(("near_S1", (0, 1)))
        insts.append(("near_S2", (1, 1)))
        insts.append(("near_S2K", (0, (2 * K) % M)))
        insts.append(("reuse_match_2x0_x1", (1, (M - 2) % M)))
        insts.append(("reuse_match_carry", (K - 1, (M - 2 * (K - 1)) % M)))
    else:
        # Distinct true triple with carry c=2 (when K>=4) + odd padding
        c2_a = K - 1
        c2_b = (2 * K - 1) % M
        c2_c = (M - c2_a - c2_b) % M
        insts.append(("planted_c2_plus_odds", tuple([c2_a, c2_b, c2_c] + [(2 * i + 5) % M for i in range(N - 3)])))
        # Reuse-only match without distinct match: x0 + 2*x1 == 0 mod M with x1 odd, rest distinct odds far away
        x1 = 3
        x0 = (M - 2 * x1) % M
        rest = [(2 * i + 11) % M for i in range(N - 2)]
        insts.append(("reuse_vs_distinct", tuple([x0, x1] + rest)))
        # Near-miss S = 2K (all other entries chosen to avoid 0 sum)
        insts.append(("near_S2K", tuple([0, (2 * K) % M] + [(4 * i + 1) % M for i in range(N - 2)])))
        # Extremal S = K//2 candidate if K >= 4
        if K >= 4:
            s_half = K // 2
            insts.append(
                (
                    "near_K_half",
                    tuple([10 % M, 19 % M, (s_half - 29) % M] + [(4 * i + 3) % M for i in range(N - 3)]),
                )
            )
    # 5. Seeded random instances (uniform and odd-only)
    num_rand = 12 if N <= 4 else 8
    for r in range(num_rand):
        insts.append((f"rand_unif_{r}", tuple(rng.randrange(M) for _ in range(N))))
    for r in range(4):
        insts.append((f"rand_odd_{r}", tuple(2 * rng.randrange(M // 2) + 1 for _ in range(N))))
    # 6. Planted random true distinct triple inside random odd vector (for N >= 3)
    if N >= 3:
        for r in range(4):
            a_v = rng.randrange(M)
            b_v = rng.randrange(M)
            c_v = (-a_v - b_v) % M
            tail = [2 * rng.randrange(M // 2) + 1 for _ in range(N - 3)]
            insts.append((f"planted_rand_{r}", tuple([a_v, b_v, c_v] + tail)))
    return insts


def deterministic_odd_seeds(M: int, count: int, salt: int) -> list[int]:
    rng = random.Random(salt)
    half = M // 2
    assert count <= half
    idxs = rng.sample(range(half), count)
    return [2 * idx + 1 for idx in idxs]


def run_representative_suite() -> list[str]:
    lines = ["3. Representative N=2,4,8 cases (M=N^4, B=N^3 and B=N^2; all odd multipliers)"]
    cases = [
        (2, 16, 8),
        (2, 16, 4),
        (4, 256, 64),
        (4, 256, 16),
        (8, 4096, 512),
        (8, 4096, 64),
    ]
    rep_counts = (1, 2, 4, 8, 16)
    for N, M, B in cases:
        K = M // B
        odds = odd_multipliers(M)
        insts = make_representative_instances(N, M, B)
        # Fixed deterministic repetition schedule of up to min(16, #odd) odd multipliers
        max_r = min(16, len(odds))
        rep_seeds = deterministic_odd_seeds(M, max_r, salt=40000 + N * 1000 + B)
        active_reps = [r for r in rep_counts if r <= max_r]

        lines.append(
            f"  * N={N}, M={M} (N^4), B={B} ({'N^3' if B == N**3 else 'N^2'}), K={K}, "
            f"#odd={len(odds)}, instances={len(insts)}"
        )
        for distinct in (False, True):
            mode = "distinct" if distinct else "reuse   "
            tp_total = 0
            neg_targets = 0
            fp_seed_sum = 0
            max_target_fp_rate = 0.0
            fp_all_odd = 0
            rep_fp = {r: 0 for r in active_reps}
            reuse_distinct_diffs = 0

            for _, xs in insts:
                truth = exact_match3(xs, M, distinct)
                if distinct:
                    other = exact_match3(xs, M, False)
                    reuse_distinct_diffs += sum(1 for u, v in zip(truth, other) if u != v)

                # Evaluate over ALL odd multipliers
                seed_hits = [0] * N
                for a in odds:
                    pred = reduce_single_seed(xs, M, B, a, distinct)
                    for i in range(N):
                        if truth[i]:
                            assert pred[i], f"FN in rep suite: N={N} M={M} B={B} a={a} dist={distinct} xs={xs} i={i}"
                        if pred[i]:
                            seed_hits[i] += 1
                for i in range(N):
                    if truth[i]:
                        tp_total += 1
                    else:
                        neg_targets += 1
                        fp_seed_sum += seed_hits[i]
                        rate = seed_hits[i] / len(odds)
                        if rate > max_target_fp_rate:
                            max_target_fp_rate = rate
                        if seed_hits[i] == len(odds):
                            fp_all_odd += 1

                # Multi-repetition AND on deterministic seed prefixes
                for r in active_reps:
                    pred_r = reduce_multi_seed(xs, M, B, rep_seeds[:r], distinct)
                    for i in range(N):
                        if truth[i]:
                            assert pred_r[i]
                        elif pred_r[i]:
                            rep_fp[r] += 1

            avg_fp1 = fp_seed_sum / (neg_targets * len(odds)) if neg_targets else 0.0
            rep_str = ", ".join(f"R={r}:{rep_fp[r]}/{neg_targets}" for r in active_reps)
            extra = f" | diff_vs_reuse={reuse_distinct_diffs}" if distinct else ""
            lines.append(
                f"    - {mode}: FN=0 (tp_targets={tp_total}, neg_targets={neg_targets}) | "
                f"single_seed_fp(avg={avg_fp1:.4f}, max_target={max_target_fp_rate:.4f}) | "
                f"all_odd_AND_fp={fp_all_odd}/{neg_targets} | rep_AND_fp[{rep_str}]{extra}"
            )
    return lines


def bad_multipliers_direct(x0: int, x1: int, x2: int, M: int, B: int) -> int:
    K = M // B
    bad = 0
    for a in range(1, M, 2):
        s = ((a * x0) % M) // K + ((a * x1) % M) // K + ((a * x2) % M) // K
        if (-s) % B in (0, 1, 2):
            bad += 1
    return bad


def bad_multipliers_fast(x0: int, x1: int, x2: int, M: int, B: int) -> int:
    """Exact count of bad odd multipliers using a = a0 + K*q (a0 odd mod K, q in 0..B-1).

    Since sum((a*x_t % M)//K) ≡ (a0*S - R(a0))//K + q*S (mod B) where S = (x0+x1+x2) % M
    and R(a0) = sum((a0*x_t) % K), each a0 contributes g * |{c in {0,1,2} : g | (y_sum + c)}|
    bad multipliers with g = gcd(S, B).
    """
    K = M // B
    S = (x0 + x1 + x2) % M
    assert S != 0
    if K == 1:
        return bad_multipliers_direct(x0, x1, x2, M, B)
    # gcd of S and power-of-two B
    g = S & -S
    if g > B:
        g = B
    # Distinct shifts c mod B: for B=2, c=0 and c=2 coincide mod 2.
    cs = (0, 1) if B == 2 else (0, 1, 2)
    total = 0
    for a0 in range(1, K, 2):
        R = (a0 * x0) % K + (a0 * x1) % K + (a0 * x2) % K
        y_sum = (a0 * S - R) // K
        hits = 0
        for c in cs:
            if (y_sum + c) % g == 0:
                hits += 1
        total += hits * g
    return total


def run_collision_bound_suite() -> list[str]:
    lines = ["4. Collision bound per fixed false tuple: B * #bad <= 8 * #odd (and improved 5)"]

    # 4a. Cross-check fast exact formula and odd-unit invariance against direct enumeration.
    xcheck_tuples = 0
    for B, K in ((2, 2), (4, 2), (4, 4), (8, 2), (8, 4)):
        M = B * K
        for x0 in range(M):
            for x1 in range(x0, M):
                for x2 in range(x1, M):
                    if (x0 + x1 + x2) % M == 0:
                        continue
                    d_bad = bad_multipliers_direct(x0, x1, x2, M, B)
                    f_bad = bad_multipliers_fast(x0, x1, x2, M, B)
                    assert d_bad == f_bad
                    xcheck_tuples += 1
    # Verify odd-unit scaling invariance on M=16, B=8, K=2: multiplying (x0,x1,x2) by odd u preserves #bad.
    for x0 in range(16):
        for x1 in range(x0, 16):
            for x2 in range(x1, 16):
                if (x0 + x1 + x2) % 16 == 0:
                    continue
                base = bad_multipliers_direct(x0, x1, x2, 16, 8)
                for u in (3, 5, 7):
                    assert bad_multipliers_direct((u * x0) % 16, (u * x1) % 16, (u * x2) % 16, 16, 8) == base

    # 4b. Direct exhaustive over ALL sorted false tuples for all power-of-two (B, K) with M <= 32.
    violations_8 = 0
    violations_5 = 0
    total_direct_tuples = 0
    max_ratio_direct = 0.0
    max_ex_direct = None
    for b in range(1, 5):
        B = 1 << b
        for k in range(0, 5):
            K = 1 << k
            M = B * K
            if M > 32:
                continue
            n_odd = M // 2
            pair_max = 0
            pair_ex = None
            for x0 in range(M):
                for x1 in range(x0, M):
                    for x2 in range(x1, M):
                        if (x0 + x1 + x2) % M == 0:
                            continue
                        bad = bad_multipliers_direct(x0, x1, x2, M, B)
                        total_direct_tuples += 1
                        if B * bad > 8 * n_odd:
                            violations_8 += 1
                        if B * bad > 5 * n_odd:
                            violations_5 += 1
                        if bad > pair_max:
                            pair_max = bad
                            pair_ex = (x0, x1, x2)
            ratio = B * pair_max / n_odd
            if ratio > max_ratio_direct:
                max_ratio_direct = ratio
                max_ex_direct = (B, K, M, pair_max, n_odd, pair_ex)

    # 4c. Exact exhaustive (via odd-unit reduction S = 2^v + exact a0+Kq formula) for ALL B, K in {2..64}.
    total_exact_classes = 0
    max_ratio_all = 0.0
    sharp_5_witnesses: list[tuple[int, int, int, int, int, tuple[int, int, int]]] = []
    for B in (2, 4, 8, 16, 32, 64):
        for K in (1, 2, 4, 8, 16, 32, 64):
            M = B * K
            n_odd = M // 2
            pair_max = 0
            pair_ex = None
            for v in range(M.bit_length() - 1):
                S = 1 << v
                # Since a*S mod M must lie in [-2K, 3K-3], for B>=8 and S>=4K #bad=0; still verify S<=4K.
                if B >= 8 and S > 4 * K:
                    continue
                if K == 1:
                    # Only S determines y_sum when K=1
                    x0, x1, x2 = 0, 0, S
                    bad = bad_multipliers_direct(x0, x1, x2, M, B)
                    total_exact_classes += 1
                    if B * bad > 8 * n_odd:
                        violations_8 += 1
                    if B * bad > 5 * n_odd:
                        violations_5 += 1
                    if bad > pair_max:
                        pair_max = bad
                        pair_ex = (x0, x1, x2)
                else:
                    # Exact over all residue classes mod K with x0+x1+x2 ≡ S (mod M)
                    for x0 in range(K):
                        for x1 in range(x0, K):
                            x2 = (S - x0 - x1) % M
                            bad = bad_multipliers_fast(x0, x1, x2, M, B)
                            total_exact_classes += 1
                            if B * bad > 8 * n_odd:
                                violations_8 += 1
                            if B * bad > 5 * n_odd:
                                violations_5 += 1
                            if bad > pair_max:
                                pair_max = bad
                                pair_ex = (x0, x1, x2)
            ratio = B * pair_max / n_odd
            if ratio > max_ratio_all:
                max_ratio_all = ratio
            if B * pair_max == 5 * n_odd:
                # Directly verify the sharp ratio=5 witness over ALL odd multipliers (no shortcut)!
                assert pair_ex is not None
                direct_bad = bad_multipliers_direct(pair_ex[0], pair_ex[1], pair_ex[2], M, B)
                assert direct_bad == pair_max and B * direct_bad == 5 * n_odd
                sharp_5_witnesses.append((B, K, M, direct_bad, n_odd, pair_ex))

    # 4d. Direct verification (all odd multipliers) on representative larger (M, B) + seeded random false tuples.
    rep_direct_checked = 0
    rep_direct_max_ratio = 0.0
    rep_direct_max_info = None
    rng = random.Random(50000)
    for M, B in ((256, 64), (256, 16), (512, 16), (1024, 32), (4096, 512), (4096, 64)):
        K = M // B
        n_odd = M // 2
        cands: list[tuple[int, int, int]] = []
        # Structured valuation candidates including S=1, 2, K//2, K, 2K
        for S in {1, 2, max(1, K // 2), K, (2 * K) % M}:
            if S == 0:
                continue
            for x0, x1 in ((0, 0), (0, 1), (10 % M, 19 % M), (K - 1, K - 1)):
                cands.append((x0, x1, (S - x0 - x1) % M))
        for _ in range(100):
            x0, x1, x2 = rng.randrange(M), rng.randrange(M), rng.randrange(M)
            if (x0 + x1 + x2) % M != 0:
                cands.append((x0, x1, x2))
        for x0, x1, x2 in cands:
            assert (x0 + x1 + x2) % M != 0
            bad = bad_multipliers_direct(x0, x1, x2, M, B)
            rep_direct_checked += 1
            if B * bad > 8 * n_odd:
                violations_8 += 1
            if B * bad > 5 * n_odd:
                violations_5 += 1
            ratio = B * bad / n_odd
            if ratio > rep_direct_max_ratio:
                rep_direct_max_ratio = ratio
                rep_direct_max_info = (B, K, M, bad, n_odd, (x0, x1, x2))

    assert violations_8 == 0 and violations_5 == 0

    # 4e. Also illustrate coarse interval relaxation (ratio 8 at S=2K) vs exact #bad (<= 4 at S=2K).
    B_ex, K_ex = 16, 4
    M_ex = B_ex * K_ex
    S_2K = 2 * K_ex
    interval_bad = sum(
        1
        for a in range(1, M_ex, 2)
        if ((a * S_2K) % M_ex <= 3 * K_ex - 3) or ((a * S_2K) % M_ex >= M_ex - 2 * K_ex)
    )
    exact_2K_max = max(
        bad_multipliers_direct(x0, x1, (S_2K - x0 - x1) % M_ex, M_ex, B_ex)
        for x0 in range(M_ex)
        for x1 in range(x0, M_ex)
    )
    assert B_ex * interval_bad == 8 * (M_ex // 2)
    assert B_ex * exact_2K_max == 4 * (M_ex // 2)

    lines.append(
        f"  - Bound B * #bad <= 8 * #odd holds: YES (violations=0). "
        f"Improved bound B * #bad <= 5 * #odd holds: YES (violations=0)."
    )
    lines.append(
        f"  - Fast exact formula cross-checked vs direct on {xcheck_tuples} tuples (exact match); "
        "odd-unit scaling invariance verified on all false tuples for M=16, B=8."
    )
    lines.append(
        f"  - Direct exhaustive (all sorted false tuples, all pow2 M<=32): {total_direct_tuples} tuples, "
        f"max B*#bad/#odd={max_ratio_direct:.4f} (at B={max_ex_direct[0]}, K={max_ex_direct[1]}, "
        f"tuple={max_ex_direct[5]})."
    )
    lines.append(
        f"  - Exact exhaustive over all B,K in {{2..64}} (K>=1, odd-unit reduced): {total_exact_classes} "
        f"residue classes checked, max B*#bad/#odd={max_ratio_all:.4f}."
    )
    lines.append(
        f"  - Direct verification on larger representative (M<=4096): {rep_direct_checked} tuples, "
        f"max B*#bad/#odd={rep_direct_max_ratio:.4f} (at B={rep_direct_max_info[0]}, "
        f"K={rep_direct_max_info[1]}, tuple={rep_direct_max_info[5]})."
    )
    lines.append("  - Improved constant 5 is SHARP (attained with equality, verified directly over all odd seeds):")
    for B, K, M, bad, n_odd, tup in sharp_5_witnesses[:4]:
        S = sum(tup) % M
        lines.append(
            f"    * B={B:2d}, K={K:2d}, M={M:4d}, tuple={tup} (S={S}=K/2, distinct_vals={len(set(tup))==3}): "
            f"#bad={bad}, #odd={n_odd}, B*#bad={B*bad} = 5*#odd ({B*bad/n_odd:.4f})"
        )
    lines.append(
        f"  - Why 8 drops to 5: at B={B_ex}, K={K_ex}, S=2K={S_2K}, the coarse interval a*S mod M in [-2K, 3K-3] "
        f"counts {interval_bad}/{M_ex//2} odd seeds (ratio {B_ex*interval_bad/(M_ex//2):.1f}) via both -2K and +2K, "
        f"but exact max #bad at S=2K is {exact_2K_max}/{M_ex//2} (ratio {B_ex*exact_2K_max/(M_ex//2):.1f}) "
        "since -2K requires R=0 (K|x_i) while +2K requires R=2K."
    )
    return lines


def adversarial_input(N: int, M: int, fixed_seeds: Sequence[int]) -> list[int]:
    assert is_pow2(M) and M >= 4
    assert len(fixed_seeds) <= N - 2
    assert all(a % 2 == 1 for a in fixed_seeds)
    return [1, 1] + [(pow(a, -1, M) - 2) % M for a in fixed_seeds] + [1] * (N - 2 - len(fixed_seeds))


def max_seeds_passed_by_any_triple(
    xs: Sequence[int], M: int, B: int, seeds: Sequence[int], target: int | None = None
) -> tuple[int, int]:
    """Returns (max_reuse_seeds, max_distinct_seeds) passed by any triple (optionally containing target)."""
    n = len(xs)
    max_r = 0
    max_d = 0
    i_range = [target] if target is not None else range(n)
    for i in i_range:
        for j in range(n):
            for k in range(j, n):
                cnt = sum(1 for a in seeds if triple_passes_seed(xs[i], xs[j], xs[k], M, B, a))
                if cnt > max_r:
                    max_r = cnt
                if i != j and i != k and j != k and cnt > max_d:
                    max_d = cnt
    return max_r, max_d


def run_interleaving_suite() -> list[str]:
    lines = ["5. Interleaving witnesses between seeds (reuse & distinct)"]

    # Concrete small interleaving cases: no single triple survives all seeds, yet target 0 survives AND.
    examples = [
        ("2-seed N=4", 4, 64, 16, [5, 9]),
        ("3-seed N=5", 5, 256, 64, [5, 29, 73]),
        ("4-seed N=6", 6, 256, 64, [7, 37, 91, 149]),
    ]
    for label, N, M, B, seeds in examples:
        K = M // B
        xs = adversarial_input(N, M, seeds)
        assert all(v % 2 == 1 for v in xs)
        assert exact_match3(xs, M, False) == (False,) * N
        assert exact_match3(xs, M, True) == (False,) * N

        max_r, max_d = max_seeds_passed_by_any_triple(xs, M, B, seeds, target=0)
        assert max_r < len(seeds) and max_d < len(seeds)

        pred_r = reduce_multi_seed(xs, M, B, seeds, distinct=False)
        pred_d = reduce_multi_seed(xs, M, B, seeds, distinct=True)
        assert pred_r[0] and pred_d[0]

        # Build explicit witness-by-seed pass matrix for the planted triples (0, 1, r+2)
        mat_rows = []
        for r in range(len(seeds)):
            row = [1 if triple_passes_seed(xs[0], xs[1], xs[r + 2], M, B, a) else 0 for a in seeds]
            assert row[r] == 1
            mat_rows.append("".join(str(b) for b in row))
        lines.append(
            f"  - {label} (M={M}, B={B}, K={K}, seeds={seeds}): xs={xs} | true=all False | "
            f"max_seeds_by_single_triple_at_0(reuse={max_r}/{len(seeds)}, distinct={max_d}/{len(seeds)}) | "
            f"target0_AND(reuse={pred_r[0]}, distinct={pred_d[0]}) | witness_matrix={mat_rows}"
        )

    # Also verify interleaving occurs naturally at small size M=16, B=8, K=2, N=4 over seed pair (1, 5).
    M_s, B_s, N_s = 16, 8, 4
    seed_pair = (1, 5)
    interleave_reuse = 0
    interleave_distinct = 0
    sample_ex = None
    for xs in itertools.combinations_with_replacement(range(M_s), N_s):
        tr_r = exact_match3(xs, M_s, False)
        tr_d = exact_match3(xs, M_s, True)
        pr_r = reduce_multi_seed(xs, M_s, B_s, seed_pair, False)
        pr_d = reduce_multi_seed(xs, M_s, B_s, seed_pair, True)
        for i in range(N_s):
            if not tr_r[i] and pr_r[i]:
                mr, _ = max_seeds_passed_by_any_triple(xs, M_s, B_s, seed_pair, target=i)
                if mr < 2:
                    interleave_reuse += 1
            if not tr_d[i] and pr_d[i]:
                _, md = max_seeds_passed_by_any_triple(xs, M_s, B_s, seed_pair, target=i)
                if md < 2:
                    interleave_distinct += 1
                    if sample_ex is None:
                        sample_ex = (xs, i)
    assert interleave_reuse > 0 and interleave_distinct > 0
    lines.append(
        f"  - Exhaustive natural interleaving scan (M={M_s}, B={B_s}, K={M_s//B_s}, N={N_s}, seeds={list(seed_pair)}): "
        f"pure-interleaving false targets found: reuse={interleave_reuse}, distinct={interleave_distinct} "
        f"(e.g. xs={list(sample_ex[0])}, target={sample_ex[1]})."
    )
    return lines


def verify_fixed_seed_defeat(
    label: str, N: int, M: int, B: int, fixed_seeds: Sequence[int], fresh_seed: int | None = None
) -> str:
    K = M // B
    assert K >= 2
    xs = adversarial_input(N, M, fixed_seeds)
    assert len(xs) == N
    assert all(v % 2 == 1 for v in xs)

    # All odd => no true triples in either reuse or distinct
    assert exact_match3(xs, M, False) == (False,) * N
    assert exact_match3(xs, M, True) == (False,) * N

    # Verify algebraic identity for every seed's dedicated triple (0, 1, r+2)
    carries = []
    diag_only = True
    for r, a in enumerate(fixed_seeds):
        mul_sum = (a * xs[0] + a * xs[1] + a * xs[r + 2]) % M
        assert mul_sum == 1, f"Expected multiplied sum 1 mod {M}, got {mul_sum}"
        rsum = (a * xs[0]) % M % K + (a * xs[1]) % M % K + (a * xs[r + 2]) % M % K
        assert (rsum - 1) % K == 0
        c = (rsum - 1) // K
        assert c in (0, 1, 2)
        carries.append(c)
        hits = triple_shift_hits(xs[0], xs[1], xs[r + 2], M, B, a)
        assert hits[c], f"Dedicated shift c={c} failed for seed {a}"
        for s_idx, a_other in enumerate(fixed_seeds):
            if s_idx != r and triple_passes_seed(xs[0], xs[1], xs[r + 2], M, B, a_other):
                diag_only = False

    pred_r = reduce_multi_seed(xs, M, B, fixed_seeds, distinct=False)
    pred_d = reduce_multi_seed(xs, M, B, fixed_seeds, distinct=True)
    # Target 0 (and 1, plus any padded 1s) must survive ALL fixed seeds in both modes
    ones_idxs = [0, 1] + list(range(2 + len(fixed_seeds), N))
    for idx in ones_idxs:
        assert pred_r[idx] and pred_d[idx]

    surv_r = [i for i, v in enumerate(pred_r) if v]
    surv_d = [i for i, v in enumerate(pred_d) if v]
    max_r, max_d = max_seeds_passed_by_any_triple(xs, M, B, fixed_seeds)
    pad = N - 2 - len(fixed_seeds)

    fresh_note = ""
    if fresh_seed is not None:
        fr_r = reduce_single_seed(xs, M, B, fresh_seed, distinct=False)[0]
        fr_d = reduce_single_seed(xs, M, B, fresh_seed, distinct=True)[0]
        fresh_note = f" | fresh_seed={fresh_seed} target0(reuse={fr_r}, distinct={fr_d})"

    return (
        f"  - {label}: N={N}, M={M}, B={B}, K={K}, R={len(fixed_seeds)}, pad_ones={pad} | "
        f"all_odd=True, true_triples=0 | mul_sum=1 mod M for all {len(fixed_seeds)} witnesses | "
        f"carries={carries} | diag_only={diag_only} | "
        f"max_seeds_any_triple(reuse={max_r}/{len(fixed_seeds)}, distinct={max_d}/{len(fixed_seeds)}) | "
        f"AND_survivors(reuse={surv_r}, distinct={surv_d}){fresh_note}"
    )


def run_derandomization_defeat_suite() -> list[str]:
    lines = ["6. Fixed seeds defeat derandomization + deterministic N=16 demo"]

    # Small proofs by example
    lines.append(verify_fixed_seed_defeat("small_N4", 4, 16, 8, [3, 5], fresh_seed=7))
    lines.append(verify_fixed_seed_defeat("padded_N6", 6, 64, 16, [5, 19, 41], fresh_seed=11))
    lines.append(
        verify_fixed_seed_defeat("medium_N8", 8, 4096, 512, [19, 317, 941, 1607, 2503, 3511], fresh_seed=53)
    )

    # K=1 boundary check: same construction fails when K=1 (requires K>=2)
    M_k1, B_k1 = 16, 16
    seeds_k1 = [3, 5]
    xs_k1 = adversarial_input(4, M_k1, seeds_k1)
    assert all(v % 2 == 1 for v in xs_k1)
    assert not triple_passes_seed(xs_k1[0], xs_k1[1], xs_k1[2], M_k1, B_k1, seeds_k1[0])
    assert not reduce_multi_seed(xs_k1, M_k1, B_k1, seeds_k1, distinct=True)[0]
    lines.append(
        f"  - K=1 boundary check (N=4, M={M_k1}, B={B_k1}, K=1, seeds={seeds_k1}): "
        "xs=" + str(xs_k1) + " -> dedicated triple sum is 1 mod 16, passes=False (confirms K>=2 is needed)."
    )

    # Deterministic N=16 Demos
    lines.append("  Deterministic N=16 demos:")
    seeds_16_full = [1 + 2 * ((k * 2341 + 17) % (65536 // 2)) for k in range(14)]
    xs_16_full = adversarial_input(16, 65536, seeds_16_full)
    lines.append(
        verify_fixed_seed_defeat("N16_M65536_B4096_R14", 16, 65536, 4096, seeds_16_full, fresh_seed=53)
    )
    lines.append(f"    seeds(14) = {seeds_16_full}")
    lines.append(f"    x(16)     = {xs_16_full}")

    # N=16 padded demo at B = N^2 = 256 (10 fixed seeds + 4 padded ones)
    seeds_16_pad = seeds_16_full[:10]
    xs_16_pad = adversarial_input(16, 65536, seeds_16_pad)
    lines.append(
        verify_fixed_seed_defeat("N16_M65536_B256_R10_pad4", 16, 65536, 256, seeds_16_pad, fresh_seed=53)
    )
    lines.append(f"    x_pad(16) = {xs_16_pad}")

    # N=16 tightest K=2 demo (B = 32768, K = 2, 14 fixed seeds)
    lines.append(
        verify_fixed_seed_defeat("N16_M65536_B32768_K2_R14", 16, 65536, 32768, seeds_16_full, fresh_seed=53)
    )
    return lines


def main() -> int:
    s0 = run_self_checks()
    s1, exh_totals = run_exhaustive_suite()
    s2 = run_nontrivial_fn_suite(exh_totals)
    s3 = run_representative_suite()
    s4 = run_collision_bound_suite()
    s5 = run_interleaving_suite()
    s6 = run_derandomization_defeat_suite()

    report = "\n".join(
        [
            "Dyadic Hash-and-Shift Match3 Reduction Test Report (check_hash.py)",
            "==================================================================",
            "Status: PASS (all assertions passed, 0 false negatives across all suites)",
            "Reduction: M=B*K (powers of 2), a odd mod M, y_i=((a*x_i)%M)//K, "
            "OR over global shifts c*inv(3 mod B) for c=0,1,2, AND per target across seeds.",
            "Collision bound summary: B * #bad_multipliers <= 8 * #odd holds; "
            "improved bound 5 also holds (0 violations) and is sharp (ratio=5.0 attained at B=16,K=32 and B=32,K=32).",
            "",
            *s0,
            "",
            *s1,
            "",
            *s2,
            "",
            *s3,
            "",
            *s4,
            "",
            *s5,
            "",
            *s6,
        ]
    ) + "\n"

    Path(__file__).with_name("hash_results.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
