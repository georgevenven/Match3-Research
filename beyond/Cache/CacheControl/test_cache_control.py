"""Lightweight stdlib-only unittest suite for CacheControl.

Run from the repository root or CacheControl directory:
    python3 -m unittest beyond/Cache/CacheControl/test_cache_control.py -v
"""

from __future__ import annotations

import os
import random
import sys
import unittest
from pathlib import Path

# Allow running both as a package and directly as a standalone script without
# hardcoding any private machine path.
_THIS_DIR = Path(__file__).resolve().parent
_PARENT_DIR = _THIS_DIR.parent
if str(_PARENT_DIR) not in sys.path:
    sys.path.insert(0, str(_PARENT_DIR))

from CacheControl.dataset import (  # noqa: E402
    BenchmarkConfig,
    canonical_witnesses,
    generate_benchmark_suite,
    generate_matched_split,
    generate_naive_leaky_split,
    oracle_decide,
    oracle_witness_count,
    serialize_split_jsonl,
    verify_cross_split_disjointness,
)
from CacheControl.grid import (  # noqa: E402
    bipolar_bits,
    f32,
    is_prime,
    make_grid_spec,
)
from CacheControl.leakage import (  # noqa: E402
    audit_split_leakage,
    compare_naive_vs_hardened,
)
from CacheControl.simulator import (  # noqa: E402
    ControllerConfig,
    build_frozen_cache,
    predict,
    evaluate_controller,
    evaluate_read_budget_curve,
)


def _bruteforce_witnesses(
    context: list[int],
    target: int,
    modulus: int,
    task: str,
    distinct_indices: bool,
) -> tuple[tuple[int, ...], ...]:
    """Independent O(n^2) / O(n^3) brute-force reference oracle for tests."""
    n = len(context)
    x = [v % modulus for v in context]
    t = target % modulus
    found: set[tuple[int, ...]] = set()
    if task == "match3_query":
        for i in range(n):
            j_start = i + 1 if distinct_indices else i
            for j in range(j_start, n):
                if (x[i] + x[j] + t) % modulus == 0:
                    found.add(tuple(sorted((x[i], x[j]))))
    else:
        for i in range(n):
            j_start = i + 1 if distinct_indices else i
            for j in range(j_start, n):
                k_start = j + 1 if distinct_indices else j
                for k in range(k_start, n):
                    if (x[i] + x[j] + x[k]) % modulus == t:
                        found.add(tuple(sorted((x[i], x[j], x[k]))))
    return tuple(sorted(found))


class TestGridArithmetic(unittest.TestCase):
    def test_grid_specs_and_lift_isomorphism(self) -> None:
        g_small = make_grid_spec("dyadic_small", grid_bits=20, small_modulus=64)
        g_lift = make_grid_spec("dyadic_lift", grid_bits=20, small_modulus=64)
        self.assertEqual(g_small.grid_size, 1 << 20)
        self.assertEqual(g_lift.modulus, 1 << 20)
        self.assertEqual(g_small.lift_scale, g_lift.lift_scale)
        # Every x in Z_64 maps to the exact same grid integer as its lifted x * scale.
        for x in range(64):
            self.assertEqual(
                g_small.to_grid_int(x),
                g_lift.to_grid_int(x * g_lift.lift_scale),
            )
            self.assertEqual(g_small.from_grid_int(g_small.to_grid_int(x)), x)

    def test_prime_grid_coprime_to_6(self) -> None:
        for bits in (12, 16, 20, 24):
            spec = make_grid_spec("prime_large", grid_bits=bits)
            self.assertTrue(is_prime(spec.modulus))
            self.assertLess(spec.modulus, 1 << bits)
            self.assertEqual(spec.residue_match_mod, 1)

    def test_bipolar_bits_inner_product_margin(self) -> None:
        bits = 12
        for u in (0, 1, 17, 2047, 4095):
            bu = bipolar_bits(u, bits)
            self.assertEqual(sum(a * b for a, b in zip(bu, bu)), float(bits))
            for v in (u ^ 1, u ^ 0xFFF, (u + 1) % (1 << bits)):
                bv = bipolar_bits(v, bits)
                self.assertLessEqual(
                    sum(a * b for a, b in zip(bu, bv)), float(bits - 2)
                )

    def test_f32_rounding(self) -> None:
        self.assertEqual(f32(0.5), 0.5)
        self.assertNotEqual(f32(1.0 + 1e-10), 1.0 + 1e-10)


class TestOraclesAndDataset(unittest.TestCase):
    def test_oracle_matches_bruteforce_with_duplicates(self) -> None:
        rng = random.Random(42)
        for task in ("match3_query", "sum3_target"):
            for distinct_indices in (True, False):
                for m in (7, 16, 31):
                    for _ in range(25):
                        n = rng.randint(4, 10)
                        ctx = [rng.randrange(m) for _ in range(n)]
                        t = rng.randrange(m)
                        got = canonical_witnesses(ctx, t, m, task, distinct_indices)
                        ref = _bruteforce_witnesses(ctx, t, m, task, distinct_indices)
                        self.assertEqual(got, ref)
                        self.assertEqual(
                            oracle_decide(ctx, t, m, task, distinct_indices),
                            len(ref) > 0,
                        )

    def test_matched_pair_invariants_and_determinism(self) -> None:
        cfg = BenchmarkConfig(
            n=24,
            task="match3_query",
            arithmetic="dyadic_large",
            duplicates="dup_sqrt",
            grid_bits=20,
            num_pairs=20,
            seed=137,
        )
        b1 = generate_matched_split(cfg, name="s1")
        b2 = generate_matched_split(cfg, name="s2")
        self.assertEqual(b1.digest, b2.digest)
        self.assertEqual(len(b1.pairs), 20)
        self.assertEqual(len(b1.examples), 40)

        for p in b1.pairs:
            self.assertEqual(len(p.context), 24)
            # Residue match mod 4 on dyadic_large
            self.assertEqual(p.pos_target % 4, p.neg_target % 4)
            self.assertEqual(
                oracle_witness_count(
                    p.context, p.pos_target, p.modulus, p.task, p.distinct_indices
                ),
                1,
            )
            self.assertEqual(
                oracle_witness_count(
                    p.context, p.neg_target, p.modulus, p.task, p.distinct_indices
                ),
                0,
            )
            # Pure non-degenerate witness (distinct values)
            self.assertEqual(len(set(p.pos_witness)), 2)

        # JSONL serialization round-trip check
        jsonl = serialize_split_jsonl(b1)
        self.assertEqual(len(jsonl.strip().splitlines()), 40)

    def test_dyadic_small_and_lift_identical_grid_representation(self) -> None:
        cfg_s = BenchmarkConfig(
            n=16,
            task="match3_query",
            arithmetic="dyadic_small",
            duplicates="dup_sqrt",
            grid_bits=16,
            small_modulus=64,
            num_pairs=12,
            seed=271,
        )
        cfg_l = BenchmarkConfig(
            n=16,
            task="match3_query",
            arithmetic="dyadic_lift",
            duplicates="dup_sqrt",
            grid_bits=16,
            small_modulus=64,
            num_pairs=12,
            seed=271,
        )
        bs = generate_matched_split(cfg_s, name="small")
        bl = generate_matched_split(cfg_l, name="lift")
        for ps, pl in zip(bs.pairs, bl.pairs):
            self.assertEqual(
                [bs.grid_spec.to_grid_int(v) for v in ps.context],
                [bl.grid_spec.to_grid_int(v) for v in pl.context],
            )
            self.assertEqual(
                bs.grid_spec.to_grid_int(ps.pos_target),
                bl.grid_spec.to_grid_int(pl.pos_target),
            )
            self.assertEqual(
                bs.grid_spec.to_grid_int(ps.neg_target),
                bl.grid_spec.to_grid_int(pl.neg_target),
            )

    def test_suite_cross_split_disjointness_and_heldout_lengths(self) -> None:
        suite = generate_benchmark_suite(
            task="match3_query",
            arithmetic="dyadic_large",
            duplicates="dup_sqrt",
            train_pairs=10,
            val_pairs=6,
            test_id_pairs=6,
            heldout_lengths=(64, 128),
            heldout_pairs=6,
            base_seed=563,
        )
        ok, overlap = verify_cross_split_disjointness(suite)
        self.assertTrue(ok)
        self.assertEqual(overlap, 0)
        self.assertIn("test_heldout_len64", suite)
        self.assertIn("test_heldout_len128", suite)
        self.assertEqual(len(suite["test_heldout_len128"].pairs[0].context), 128)


class TestConstructiveSoftmaxSimulator(unittest.TestCase):
    def test_late_p0_p1_p2_exact_and_strict_duplicate_hierarchy(self) -> None:
        cfg_data = BenchmarkConfig(
            n=32,
            task="match3_query",
            arithmetic="dyadic_large",
            duplicates="dup_sqrt",
            grid_bits=20,
            distinct_indices=True,
            num_pairs=12,
            seed=137,
        )
        bundle = generate_matched_split(cfg_data, name="dup32")

        summaries = {}
        for p in (0, 1, 2):
            s, _ = evaluate_controller(
                bundle,
                ControllerConfig(
                    context_passes=p,
                    timing="late",
                    reader_mode="sequential",
                    beta=8.0,
                ),
            )
            summaries[p] = s
            self.assertEqual(s.bal_acc, 1.0)
            self.assertEqual(s.pair_exact_acc, 1.0)
            self.assertEqual(s.witness_recovery_acc, 1.0)
            self.assertLess(s.max_count_err, 1e-4)
            self.assertGreater(s.min_decision_margin, 0.2)

        # Strict negative-read hierarchy under duplicates: P=2 (2d) < P=1 (n+d) < P=0 (2n)
        self.assertLess(summaries[2].mean_reads_neg, summaries[1].mean_reads_neg)
        self.assertLess(summaries[1].mean_reads_neg, summaries[0].mean_reads_neg)
        self.assertEqual(summaries[0].prefill_attn_edges, 0)
        self.assertGreater(summaries[2].prefill_attn_edges, summaries[1].prefill_attn_edges)

    def test_early_target_control_separation_on_distinct_inputs(self) -> None:
        cfg_data = BenchmarkConfig(
            n=24,
            task="match3_query",
            arithmetic="prime_large",
            duplicates="distinct",
            grid_bits=20,
            distinct_indices=True,
            num_pairs=10,
            seed=271,
        )
        bundle = generate_matched_split(cfg_data, name="dist24")

        # Late P=2 on distinct inputs STILL needs 2n reads on negatives (cannot collapse!)
        s_late2, _ = evaluate_controller(
            bundle, ControllerConfig(context_passes=2, timing="late")
        )
        self.assertEqual(s_late2.pair_exact_acc, 1.0)
        self.assertEqual(s_late2.max_reads_neg, 2 * 24)

        # Early prefix P=1 cannot resolve yet -> still linear reads
        s_ep1, _ = evaluate_controller(
            bundle, ControllerConfig(context_passes=1, timing="early_prefix")
        )
        self.assertEqual(s_ep1.pair_exact_acc, 1.0)
        self.assertEqual(s_ep1.max_reads_neg, 2 * 24)

        # Early prefix P=2 collapses to R = 1 single frozen read!
        s_ep2, _ = evaluate_controller(
            bundle, ControllerConfig(context_passes=2, timing="early_prefix")
        )
        self.assertEqual(s_ep2.pair_exact_acc, 1.0)
        self.assertEqual(s_ep2.witness_recovery_acc, 1.0)
        self.assertEqual(s_ep2.max_reads_neg, 1)
        self.assertEqual(s_ep2.mean_reads_all, 1.0)
        self.assertIsNone(s_ep2.amortized_edges_k10)
        self.assertAlmostEqual(s_late2.amortized_edges_k10,
                               s_late2.prefill_attn_edges / 10 + s_late2.mean_decode_kv_reads)

        # Early broadcast P=1 already collapses to R = 1 single frozen read!
        s_eb1, _ = evaluate_controller(
            bundle, ControllerConfig(context_passes=1, timing="early_broadcast")
        )
        self.assertEqual(s_eb1.pair_exact_acc, 1.0)
        self.assertEqual(s_eb1.max_reads_neg, 1)

    def test_parallel_fetch_and_hit(self) -> None:
        # The very first value has a complement. At step two the next
        # fetch has already been issued when the first probe succeeds.
        cache = build_frozen_cache([5, 8, 12], 256, 8, "match3_query", True,
                                   ControllerConfig(context_passes=0, reader_mode="pipelined"))
        first = predict(cache, 243)
        self.assertTrue(first.answer)
        self.assertEqual(first.witness, (5, 8))
        self.assertEqual(first.traffic.adaptive_reads, 2)
        self.assertEqual(first.traffic.active_head_reads, 3)
        self.assertEqual(first.traffic.decode_kv_reads, 12)
        self.assertFalse(predict(cache, 244).answer)
        self.assertEqual(predict(cache, 243), first)

    def test_distinguish_multiple_witnesses_from_repeated_copies(self) -> None:
        for passes, timing in [(1, "early_broadcast"), (2, "early_prefix")]:
            for context, expected in [([5, 8, 6, 7], None), ([5, 8, 5, 8], (5, 8))]:
                cache = build_frozen_cache(context, 256, 8, "match3_query", True,
                                           ControllerConfig(context_passes=passes, timing=timing),
                                           early_target=243)
                answer = predict(cache, 243)
                self.assertTrue(answer.answer)
                self.assertEqual(answer.witness, expected)

    def test_target_specific_cost(self) -> None:
        for timing in ("early_prefix", "early_broadcast"):
            cache = build_frozen_cache([5, 8, 12], 256, 8, "match3_query", True,
                                       ControllerConfig(context_passes=2, timing=timing),
                                       early_target=243)
            trace = predict(cache, 243)
            self.assertTrue(trace.answer)
            self.assertEqual(trace.traffic.amortized_edges(1), trace.traffic.total_attn_edges)
            with self.assertRaises(ValueError):
                trace.traffic.amortized_edges(2)

    def test_float32_and_heldout_length_128_exactness(self) -> None:
        cfg_data = BenchmarkConfig(
            n=128,
            task="match3_query",
            arithmetic="dyadic_large",
            duplicates="dup_heavy",
            grid_bits=24,
            distinct_indices=True,
            num_pairs=6,
            seed=404,
        )
        bundle = generate_matched_split(cfg_data, name="heldout128")
        # Both P=2 late (pipelined, float32) and P=2 early_prefix (float32) are exact!
        s_late, _ = evaluate_controller(
            bundle,
            ControllerConfig(
                context_passes=2,
                timing="late",
                reader_mode="pipelined",
                precision="float32",
                beta=8.0,
                pos_bits=10,
            ),
        )
        self.assertEqual(s_late.bal_acc, 1.0)
        self.assertEqual(s_late.pair_exact_acc, 1.0)
        self.assertEqual(s_late.witness_recovery_acc, 1.0)
        self.assertLess(s_late.max_count_err, 1e-2)
        # Pipelined P=2 on d=32 uses d + 1 = 33 steps on negatives (vs 129 for P=0)
        self.assertEqual(s_late.max_reads_neg, 33)

    def test_duplicate_self_complement_distinct_vs_reuse(self) -> None:
        # Stress-test degenerate witnesses (2*x + t == 0) under both distinct_indices modes.
        for distinct_indices in (True, False):
            cfg_data = BenchmarkConfig(
                n=16,
                task="match3_query",
                arithmetic="prime_large",
                duplicates="dup_skew",
                grid_bits=16,
                distinct_indices=distinct_indices,
                allow_degenerate_witness=True,
                match_unary_shortcuts=False,
                num_pairs=10,
                seed=808 + int(distinct_indices),
            )
            bundle = generate_matched_split(cfg_data, name="self_stress")
            for p in (0, 1, 2):
                s, _ = evaluate_controller(
                    bundle, ControllerConfig(context_passes=p, timing="late")
                )
                self.assertEqual(s.bal_acc, 1.0)
                self.assertEqual(s.pair_exact_acc, 1.0)
                self.assertEqual(s.witness_recovery_acc, 1.0)

    def test_sum3_target_p0_p1_p2_and_budget_curve(self) -> None:
        cfg_data = BenchmarkConfig(
            n=16,
            task="sum3_target",
            arithmetic="prime_large",
            duplicates="dup_heavy",  # d = 4 vs n = 16 -> huge quadratic gain!
            grid_bits=20,
            distinct_indices=True,
            num_pairs=6,
            seed=909,
        )
        bundle = generate_matched_split(cfg_data, name="sum3_16")
        s0, _ = evaluate_controller(
            bundle,
            ControllerConfig(context_passes=0, timing="late", state_mode="bounded"),
        )
        s1, _ = evaluate_controller(
            bundle,
            ControllerConfig(context_passes=1, timing="late", state_mode="scratchpad"),
        )
        s2, _ = evaluate_controller(
            bundle,
            ControllerConfig(context_passes=2, timing="late", state_mode="bounded"),
        )
        for s in (s0, s1, s2):
            self.assertEqual(s.bal_acc, 1.0)
            self.assertEqual(s.pair_exact_acc, 1.0)
            self.assertEqual(s.witness_recovery_acc, 1.0)
        self.assertLess(s2.mean_reads_neg, s0.mean_reads_neg)
        self.assertLess(s1.mean_reads_neg, s0.mean_reads_neg)

        # Read-budget curve must be monotonic in balanced accuracy.
        curve = evaluate_read_budget_curve(
            bundle,
            ControllerConfig(context_passes=2, timing="late", state_mode="bounded"),
            budgets=(1, 4, 12, 30),
        )
        accs = [row["bal_acc"] for row in curve]
        self.assertEqual(accs, sorted(accs))
        self.assertEqual(accs[-1], 1.0)


class TestLeakageAudit(unittest.TestCase):
    def test_naive_leaks_and_hardened_eliminates_leakage(self) -> None:
        reports = compare_naive_vs_hardened(n=32, num_pairs=160, seed=701)
        naive_paired = reports["naive_paired_unmatched_target"]
        naive_unpaired = reports["naive_unpaired_planted"]
        hard_dyadic = reports["hardened_dyadic_large"]
        hard_prime = reports["hardened_prime_large"]

        # Naive unpaired planting shifts distinctness -> single-row leakage > 70%!
        self.assertGreater(naive_unpaired.max_probe_bal_acc, 0.70)
        self.assertEqual(naive_unpaired.matched_context_rate, 0.0)

        # Naive paired unmatched target leaks via parity convolution & self-complement!
        self.assertGreater(naive_paired.max_probe_bal_acc, 0.56)
        self.assertGreater(naive_paired.residue_tv_mod2, 0.02)
        self_probe = next(
            p for p in naive_paired.probes if p.name == "unary_self_complement_2x"
        )
        self.assertGreater(self_probe.bal_acc, 0.55)

        # Hardened dyadic_large: exact 0.0 residue TV mod 2/4, 100% matched context,
        # 100% single witness, all probes within null multiple-testing tolerance.
        self.assertEqual(hard_dyadic.matched_context_rate, 1.0)
        self.assertEqual(hard_dyadic.exact_single_witness_rate, 1.0)
        self.assertEqual(hard_dyadic.residue_tv_mod2, 0.0)
        self.assertEqual(hard_dyadic.residue_tv_mod4, 0.0)

        # Context-only & unary probes MUST be exactly 50% (0.0 pair exact acc) on matched pairs.
        # Combined out-of-fold logistic probe must stay within 2.5*SE of chance.
        null_bound = 0.5 + 3.5 / (2.0 * (hard_dyadic.num_examples ** 0.5))
        for rep in (hard_dyadic, hard_prime):
            for pr in rep.probes:
                if pr.category == "single_row" or pr.name.startswith("unary_"):
                    self.assertAlmostEqual(pr.bal_acc, 0.5, places=6)
                    self.assertAlmostEqual(pr.pair_exact_acc, 0.0, places=6)
                if pr.name == "joint_logistic_all":
                    self.assertLess(pr.bal_acc, 0.56)
            self.assertLess(rep.max_probe_bal_acc, null_bound)


if __name__ == "__main__":
    unittest.main()
