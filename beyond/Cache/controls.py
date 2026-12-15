"""Bounded late reads and coarsened sumsets on the trained models' test pairs."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

from audit import BASE, SPLITS, regenerate
from CacheControl.simulator import ControllerConfig, evaluate_controller


def report():
    data = {}
    regenerate(splits=data)
    text = ["Late sequential controller, at most eight reads, 512 pairs per split",
            "split       P  TP  TN both  BA     recall  prefill  decode  KV scalars   steps-"]
    extra = ["", "Coarsened sumset, k bits of each sum, all positives accepted",
             "split       k   TN    BA    positional witness counts (frequency)"]
    for seed, name in enumerate(SPLITS, 2002):
        split = data[seed]
        for p in (0, 1, 2):
            cfg = ControllerConfig(context_passes=p, timing="late", read_budget=8)
            s, traces = evaluate_controller(split, cfg)
            tp, tn, both = (sum(row.correct for row in traces[::2]),
                            sum(row.correct for row in traces[1::2]),
                            round(s.pair_exact_acc*len(split.pairs)))
            assert tn == 512 and tp == both
            assert all(tr.traffic.adaptive_reads <= 8 for tr in traces)
            assert all(tr.witness_exact for tr in traces if tr.predicted)
            if p == 0 or name != "repeated":
                assert all(tr.predicted == any(x in pair.pos_witness for x in pair.context[:4])
                           for tr, pair in zip(traces[::2], split.pairs))
            text.append(f"{name:11} {p} {tp:3} {tn:3} {both:3}  {s.bal_acc:.4f} "
                        f"{s.pos_recall:.4f}  {s.prefill_attn_edges:7d} "
                        f"{s.mean_decode_kv_reads:7.2f} {s.cache_scalars:10d} "
                        f"{s.mean_reads_neg:8.2f}")
        hits = Counter()
        counts = Counter()
        for pair in split.pairs:
            sums = [x+y for x, y in combinations(pair.context, 2)]
            counts[sum((z+pair.pos_target) % 4096 == 0 for z in sums)] += 1
            for k in (2, 4, 6, 8, 10, 12):
                mod = 1 << k
                table = {z % mod for z in sums}
                assert -pair.pos_target % mod in table
                hits[k] += -pair.neg_target % mod not in table
        for k, tn in sorted(hits.items()):
            extra.append(f"{name:11} {k:2d} {tn:4d} {(512+tn)/1024:.4f}" +
                         (f"  {dict(sorted(counts.items()))}" if k == 12 else ""))
    return "\n".join(text + [
        "Prefill = dense score entries per cache. Decode = mean slot visits per query.",
        "KV scalars = size of one frozen cache. Steps- = mean steps for a negative.",
        "An unresolved capped query predicts no. Complement arithmetic is external."
    ] + extra) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = report()
    if args.check:
        assert result == (BASE/"results"/"controls.txt").read_text()
        print("PASS: capped controller and coarsened sumsets")
    else:
        print(result, end="")
