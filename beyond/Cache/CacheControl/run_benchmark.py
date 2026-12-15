"""Reproducible stdlib-only benchmark and constructive softmax control runner.

Executes:
  1. Benchmark suite generation and cross-split disjointness verification
     across training lengths (16, 32) and held-out test lengths (64, 128).
  2. Constructive softmax control matrix comparing P in {0, 1, 2} context passes
     across late, early_prefix, and early_broadcast timings, duplicate regimes,
     arithmetic regimes (dyadic_large, prime_large, dyadic_small, dyadic_lift),
     sequential vs pipelined readers, float64 vs float32 precision, and both
     match3_query and sum3_target tasks.
  3. Read-budget curves for P=0, 1, 2 late vs P=2 early_prefix.
  4. Quantitative label leakage audit comparing naive leaky generators against
     hardened matched-pair generators.

Compares the generated JSON with the archive. Use --out to save it to a new
file. Elapsed time is printed separately.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from dataclasses import asdict
from pathlib import Path
from typing import Any, Dict, List

_THIS_DIR = Path(__file__).resolve().parent
_PARENT_DIR = _THIS_DIR.parent
if str(_PARENT_DIR) not in sys.path:
    sys.path.insert(0, str(_PARENT_DIR))

from CacheControl.dataset import (  # noqa: E402
    BenchmarkConfig,
    generate_benchmark_suite,
    generate_matched_split,
)
from CacheControl.leakage import compare_naive_vs_hardened  # noqa: E402
from CacheControl.simulator import (  # noqa: E402
    ControllerConfig,
    evaluate_controller,
    evaluate_read_budget_curve,
)


def _summary_row(summary: Any) -> Dict[str, Any]:
    return {
        "split": summary.split_name,
        "n": summary.n,
        "task": summary.task,
        "arithmetic": summary.arithmetic,
        "duplicates": summary.duplicates,
        "passes": summary.config.context_passes,
        "timing": summary.config.timing,
        "reader_mode": summary.config.reader_mode,
        "state_mode": summary.config.state_mode,
        "precision": summary.config.precision,
        "num_pairs": summary.num_pairs,
        "bal_acc": round(summary.bal_acc, 6),
        "pair_exact_acc": round(summary.pair_exact_acc, 6),
        "witness_recovery_acc": round(summary.witness_recovery_acc, 6),
        "mean_heads_all": round(summary.mean_head_reads_all, 3),
        "mean_heads_neg": round(summary.mean_head_reads_neg, 3),
        "mean_reads_all": round(summary.mean_reads_all, 3),
        "mean_reads_pos": round(summary.mean_reads_pos, 3),
        "mean_reads_neg": round(summary.mean_reads_neg, 3),
        "max_reads_neg": summary.max_reads_neg,
        "prefill_attn_edges": summary.prefill_attn_edges,
        "mean_decode_kv_reads": round(summary.mean_decode_kv_reads, 1),
        "mean_total_attn_edges": round(summary.mean_total_attn_edges, 1),
        "amortized_edges_k10": (round(summary.amortized_edges_k10, 1)
                                if summary.amortized_edges_k10 is not None else None),
        "cache_slots": summary.cache_slots,
        "cache_scalars": summary.cache_scalars,
        "max_count_err": float(f"{summary.max_count_err:.3e}"),
        "min_decision_margin": round(summary.min_decision_margin, 6),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write new JSON here instead of checking the archive")
    args = parser.parse_args()
    t0 = time.monotonic()

    # 1. Held-out length suite (match3_query, dyadic_large, dup_sqrt)
    suite = generate_benchmark_suite(
        task="match3_query",
        arithmetic="dyadic_large",
        duplicates="dup_sqrt",
        grid_bits=20,
        distinct_indices=True,
        train_pairs=32,
        val_pairs=16,
        test_id_pairs=16,
        heldout_lengths=(64, 128),
        heldout_pairs=12,
        base_seed=137,
    )
    suite_meta = {
        name: {
            "n": b.config.n,
            "num_pairs": len(b.pairs),
            "distinct_count": b.pairs[0].distinct_count,
            "modulus": b.grid_spec.modulus,
            "digest_prefix": b.digest[:16],
        }
        for name, b in suite.items()
    }

    # 2. Core control matrix on match3_query (n=32 & held-out n=64, 128)
    core_rows: List[Dict[str, Any]] = []

    # 2a. Timing x Passes on distinct (n=32, prime_large) and dup_sqrt (n=32, dyadic_large)
    split_dist32 = generate_matched_split(
        BenchmarkConfig(
            n=32,
            task="match3_query",
            arithmetic="prime_large",
            duplicates="distinct",
            grid_bits=20,
            num_pairs=16,
            seed=271,
        ),
        name="match3_distinct_n32_prime",
    )
    split_dup32 = suite["test_id_len32"]
    split_dup64 = suite["test_heldout_len64"]
    split_dup128 = suite["test_heldout_len128"]

    for bundle in (split_dist32, split_dup32):
        for timing in ("late", "early_prefix", "early_broadcast"):
            for passes in (0, 1, 2):
                s, _ = evaluate_controller(
                    bundle,
                    ControllerConfig(
                        context_passes=passes,
                        timing=timing,
                        reader_mode="sequential",
                        beta=8.0,
                    ),
                )
                core_rows.append(_summary_row(s))

    # 2b. Held-out length scaling (n=64, n=128) for P=0, 1, 2 (late seq + pipelined + early_prefix P=2)
    for bundle in (split_dup64, split_dup128):
        for passes in (0, 1, 2):
            for rmode in ("sequential", "pipelined"):
                s, _ = evaluate_controller(
                    bundle,
                    ControllerConfig(
                        context_passes=passes,
                        timing="late",
                        reader_mode=rmode,
                        beta=8.0,
                    ),
                )
                core_rows.append(_summary_row(s))
        s_ep2, _ = evaluate_controller(
            bundle,
            ControllerConfig(
                context_passes=2,
                timing="early_prefix",
                reader_mode="sequential",
                beta=8.0,
            ),
        )
        core_rows.append(_summary_row(s_ep2))

    # 2c. Float32 verification & dyadic_small vs dyadic_lift control
    f32_rows: List[Dict[str, Any]] = []
    for bundle in (split_dup32, split_dup128):
        s_f32, _ = evaluate_controller(
            bundle,
            ControllerConfig(
                context_passes=2,
                timing="late",
                reader_mode="pipelined",
                precision="float32",
                beta=8.0,
            ),
        )
        f32_rows.append(_summary_row(s_f32))

    lift_rows: List[Dict[str, Any]] = []
    for arith in ("dyadic_small", "dyadic_lift"):
        b_al = generate_matched_split(
            BenchmarkConfig(
                n=32,
                task="match3_query",
                arithmetic=arith,
                duplicates="dup_sqrt",
                grid_bits=20,
                small_modulus=64,
                num_pairs=16,
                seed=563,
            ),
            name=f"match3_{arith}_n32",
        )
        s_al, _ = evaluate_controller(
            b_al, ControllerConfig(context_passes=2, timing="late", beta=8.0)
        )
        lift_rows.append(_summary_row(s_al))

    # 2d. Secondary task: sum3_target (n=24, dup_heavy d=6 vs distinct n=12)
    sum3_rows: List[Dict[str, Any]] = []
    b_sum3_dup = generate_matched_split(
        BenchmarkConfig(
            n=24,
            task="sum3_target",
            arithmetic="prime_large",
            duplicates="dup_heavy",  # d = 6
            grid_bits=20,
            num_pairs=10,
            seed=809,
        ),
        name="sum3_dup_heavy_n24",
    )
    for passes in (0, 1, 2):
        for smode in ("bounded", "scratchpad"):
            s_3, _ = evaluate_controller(
                b_sum3_dup,
                ControllerConfig(
                    context_passes=passes,
                    timing="late",
                    state_mode=smode,
                    beta=8.0,
                ),
            )
            sum3_rows.append(_summary_row(s_3))

    # 3. Accuracy-vs-read-budget curves on held-out n=64 (dup_sqrt, d=13)
    budgets = (1, 4, 8, 16, 26, 40, 64, 96, 128)
    budget_curves: Dict[str, Any] = {}
    for label_k, ccfg in (
        ("late_p0_seq", ControllerConfig(context_passes=0, timing="late")),
        ("late_p1_seq", ControllerConfig(context_passes=1, timing="late")),
        ("late_p2_seq", ControllerConfig(context_passes=2, timing="late")),
        ("early_prefix_p2", ControllerConfig(context_passes=2, timing="early_prefix")),
    ):
        budget_curves[label_k] = evaluate_read_budget_curve(
            split_dup64, ccfg, budgets=budgets
        )

    # 4. Leakage audit comparison (naive vs hardened, n=32, 300 matched pairs = 600 examples)
    leak_reports = compare_naive_vs_hardened(n=32, num_pairs=300, seed=701)
    leak_json: Dict[str, Any] = {}
    for k, rep in leak_reports.items():
        leak_json[k] = {
            "num_examples": rep.num_examples,
            "num_pairs": rep.num_pairs,
            "max_probe_bal_acc": round(rep.max_probe_bal_acc, 4),
            "max_probe_name": rep.max_probe_name,
            "max_pair_exact_acc": round(rep.max_pair_exact_acc, 4),
            "residue_tv_mod2": round(rep.residue_tv_mod2, 4),
            "residue_tv_mod4": round(rep.residue_tv_mod4, 4),
            "residue_tv_mod12": round(rep.residue_tv_mod12, 4),
            "matched_context_rate": round(rep.matched_context_rate, 4),
            "exact_single_witness_rate": round(rep.exact_single_witness_rate, 4),
            "witness_pos_chi2_reduced": round(rep.witness_pos_chi2_reduced, 4),
            "witness_mult_vs_bg_ratio": round(rep.witness_mult_vs_bg_ratio, 4),
            "probes": [
                {
                    "name": p.name,
                    "category": p.category,
                    "bal_acc": round(p.bal_acc, 4),
                    "pair_exact_acc": round(p.pair_exact_acc, 4),
                }
                for p in rep.probes
            ],
        }

    elapsed = round(time.monotonic() - t0, 2)
    payload = {
        "suite_meta": suite_meta,
        "core_controls": core_rows,
        "float32_controls": f32_rows,
        "lift_controls": lift_rows,
        "sum3_controls": sum3_rows,
        "budget_curves_n64_dup_sqrt": budget_curves,
        "leakage_audit": leak_json,
    }

    text = json.dumps(payload, indent=2) + "\n"
    print(f"CacheControl benchmark completed in {elapsed:.2f}s")
    if args.out is not None:
        with args.out.open("x", encoding="utf-8") as stream:
            stream.write(text)
        print(f"Wrote summary JSON: {args.out.name}")
    else:
        assert text == (_THIS_DIR / "results" / "benchmark_summary.json").read_text()
        print("PASS: archived JSON reproduced")

    print("\n--- Key match3_query held-out n=128 (dup_sqrt, d=19) ---")
    for r in core_rows:
        if r["n"] == 128:
            amort = r["amortized_edges_k10"]
            amort_text = "n/a" if amort is None else f"{amort:.0f}"
            print(
                f"  P={r['passes']} {r['timing']:12s} {r['reader_mode']:10s} | "
                f"BA={r['bal_acc']:.3f} Pair={r['pair_exact_acc']:.3f} "
                f"Reads(pos/neg)={r['mean_reads_pos']:.1f}/{r['mean_reads_neg']:.1f} "
                f"Prefill={r['prefill_attn_edges']} DecodeKV={r['mean_decode_kv_reads']:.0f} "
                f"Amort10={amort_text}"
            )
    print("\n--- Leakage audit summary (n=32, 300 pairs) ---")
    for name, lj in leak_json.items():
        print(
            f"  {name:30s} | maxBA={lj['max_probe_bal_acc']:.4f} ({lj['max_probe_name']}) "
            f"TV2={lj['residue_tv_mod2']:.4f} TV4={lj['residue_tv_mod4']:.4f} "
            f"MatchCtx={lj['matched_context_rate']:.2f} SingleWit={lj['exact_single_witness_rate']:.2f}"
        )


if __name__ == "__main__":
    main()
