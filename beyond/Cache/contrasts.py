"""Paired intervals on fresh contexts, raw timing comparisons and storage sensitivity.

The bootstrap fixes all fitted models. A resampled unit carries both targets,
every view, every read count, and all nine seed/width combinations together.
"""

import argparse
import csv
from itertools import product
import random
from statistics import mean

import analyze_views
import audit
import views

ROOT = audit.BASE/"results"


def per_context(masks, p, variant, policy, step, positive=False):
    runs = [r for r in audit.RUNS if r[2:] == ("early", (p, 1))]
    assert len(runs) == 9
    codes = [v for run in runs for v in masks[run, variant, policy, step][:(1 if positive else 2)]]
    return tuple(sum(c >> i & 1 for c in codes) for i in range(views.POPULATION))


def paired_intervals():
    data = analyze_views.masks(ROOT)
    values = {}
    for p in (0, 1):
        def add(label, a, b=None, tpr=False):
            first = per_context(data, p, *a, positive=tpr)
            other = per_context(data, p, *b, positive=tpr) if b else [0]*views.POPULATION
            values[p, label] = (tuple(x-y for x, y in zip(first, other)), 9 if tpr else 18)

        eight = ("extra48", "trained", 8)
        one = ("extra48", "trained", 1)
        fixed = ("extra48", "fixed", 8)
        add("BA  first read", one)
        add("BA  eighth read", eight)
        add("BA  fixed first pool", fixed)
        add("BA  eighth minus first", eight, one)
        add("BA  fixed minus eighth", fixed, eight)
        add("TPR eighth minus first", eight, one, True)
        add("TPR witness minus background", ("witness", "trained", 8),
            ("background", "trained", 8), True)
    out = ["Matched, supplied early kernel. Base unit is a pair, all nine fitted readers held fixed.",
           "2,000 paired bootstrap resamples of 512 contexts. All except the last contrast use extra48.",
           "P   metric                           estimate     2.5%    97.5%"]
    rng = random.Random(348237)
    boot = {key: [] for key in values}
    for _ in range(2000):
        ids = [rng.randrange(views.POPULATION) for _ in range(views.POPULATION)]
        for key, (counts, _) in values.items():
            boot[key].append(sum(counts[i] for i in ids))
    for key, (counts, den) in values.items():
        p, label = key
        scale = views.POPULATION*den
        numbers = sorted(boot[key])
        out.append(f"{p}   {label:32} {sum(counts)/scale:8.4f}"
                   f" {numbers[49]/scale:8.4f} {numbers[1949]/scale:8.4f}")
    return out


def raw_and_storage():
    out = ["", "Raw target only. Width 32, three seeds per cell, FP32, eight reads.",
           "split       timing  P    mean     low    high  recall   pair"]
    raw = {}
    with (ROOT/"raw.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            key = (row["split"], row["timing"], int(row["passes"]), int(row["seed"]), int(row["reads"]))
            tp, tn, both = [int(row[a]) for a in ("tp", "tn", "both")]
            assert key not in raw and max(0, tp+tn-512) <= both <= min(tp, tn) <= 512
            assert 0 <= tp <= 512 and 0 <= tn <= 512
            assert (tp+tn)/1024 == float(row["balanced"]) and tp/512 == float(row["recall"])
            raw[key] = ((tp+tn)/1024, tp/512, both/512)
    expected = set(product(audit.SPLITS, audit.TAGS, range(3), range(3), audit.READS))
    assert set(raw) == expected
    for split, tag, p in product(audit.SPLITS, audit.TAGS, range(3)):
        acc, tpr, pair = zip(*(raw[split, tag, p, seed, 8] for seed in range(3)))
        out.append(f"{split:11} {tag:6} {p:2}  {mean(acc):6.4f}  {min(acc):6.4f}  "
                   f"{max(acc):6.4f}  {mean(tpr):6.4f} {mean(pair):6.4f}")
    rows = audit.read(ROOT)
    out.extend(["", "Full sweep. Each difference compares one fitted reader to itself in FP32.",
                "Group, format, changed aggregate rows / total, mean and max absolute BA change."])
    for supplied, fmt in product((True, False), ("fp16", "int8", "int4")):
        label = "early kernel" if supplied else "all others"
        checked = [(x, rows[r, (split, "fp32", step)])
                   for (r, (split, mode, step)), x in rows.items()
                   if mode == fmt and (r[2] == "early" and r[3][1] == 1) == supplied]
        delta = [abs(x[0]-y[0]) for x, y in checked]
        out.append(f"{label:13} {fmt:4} {sum(x != y for x, y in checked):4} / "
                   f"{len(checked):4}   {mean(delta):.6f} {max(delta):.6f}")
    return out


def report():
    return "\n".join(paired_intervals()+raw_and_storage())+"\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        assert report() == (ROOT/"contrasts.txt").read_text()
        print("PASS: paired intervals, 288 raw timing rows and storage comparisons")
    else:
        print(report(), end="")
