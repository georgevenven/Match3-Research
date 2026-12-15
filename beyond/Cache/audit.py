"""Audit the trained controls with Python 3.11+ and no other dependencies.

By default the report is printed. Use --check to compare it to the archived
report. Use --data to regenerate all five splits and independently enumerate every
candidate positional pair. No model or training library is imported.
"""

import argparse
import csv
from collections import Counter
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
from statistics import mean

BASE = Path(__file__).resolve().parent
WIDTHS = (16, 32, 64)
TAGS = ("early", "late")
MODELS = ((0, 0), (1, 0), (2, 0), (0, 1), (1, 1))
SPLITS = {"same": 12, "long": 24, "longer": 48, "repeated": 24}
BITS = {"fp32": 32, "fp16": 16, "int8": 8, "int4": 4}
READS = (1, 2, 4, 8)
RUNS = tuple(product(WIDTHS, range(3), TAGS, MODELS))
DESIGN = tuple(product(SPLITS, BITS, READS))


def regenerate(splits=None, excluded=None):
    from CacheControl.dataset import BenchmarkConfig, generate_matched_split

    specs = [(12, 4096, 2001, "distinct")]
    specs.extend((n, 512, seed, "dup_sqrt" if name == "repeated" else "distinct")
                 for seed, (name, n) in enumerate(SPLITS.items(), 2002))
    contexts, hashes = set(), []
    positional = Counter()
    for n, size, seed, dup in specs:
        cfg = BenchmarkConfig(n=n, num_pairs=size, grid_bits=12,
                              seed=seed, duplicates=dup)
        data = generate_matched_split(cfg, forbidden_contexts=contexts)
        if splits is not None:
            splits[seed] = data
        hashes.append(hashlib.sha256((data.digest+str(seed)).encode()).hexdigest())
        assert len(data.examples) == 2*size
        for pos, neg in zip(data.examples[::2], data.examples[1::2]):
            assert (pos.label, neg.label) == (1, 0)
            assert pos.context == neg.context and pos.target % 4 == neg.target % 4
            for sign in (-1, 1):
                assert (sign*pos.target % 4096 in pos.context) == (sign*neg.target % 4096 in pos.context)
            for ex in (pos, neg):
                assert not any((2*x+ex.target) % 4096 == 0 for x in ex.context)
                solutions = [(min(x, y), max(x, y)) for x, y in combinations(ex.context, 2)
                             if (x+y+ex.target) % 4096 == 0]
                assert len(set(solutions)) == ex.label
                if ex.label:
                    positional[seed, int(len(solutions) == 1)] += 1
                if dup == "distinct":
                    assert len(solutions) == ex.label
    assert len(contexts) == sum(size for _, size, _, _ in specs)
    if excluded is not None:
        excluded.update(contexts)
    return hashes, positional


def read(directory, verify_data=False):
    rows = {}
    hashes = None
    for width in WIDTHS:
        path = directory/f"width{width}"
        lines = path.with_suffix(".log").read_text().splitlines()
        assert len(lines) == 6+30
        assert lines[0].endswith(f"width {width} bits 12 steps 700")
        current = [s.split()[-1] for s in lines[1:6]]
        assert hashes is None or current == hashes
        hashes = current
        with path.with_suffix(".csv").open(newline="") as stream:
            for values in csv.DictReader(stream):
                def i(key):
                    return int(values[key])
                seed, timing = i("seed"), values["timing"]
                n, r, p, k = i("n"), i("reads"), i("passes"), i("kernel")
                split, fmt = values["split"], values["format"]
                run = (width, seed, timing, (p, k))
                key = (run, (split, fmt, r))
                assert key not in rows and width == i("width") and n == SPLITS[split]
                assert i("parameters") == 9*width**2+53*width+1+p*(8*width**2+11*width)+2*k
                assert i("prefill_scores") == p*n*n + k*n*(n+1)
                assert i("decode_scores") == r*n
                per_read = (2*n*width*BITS[fmt]+7)//8 + 8*int(fmt.startswith("int"))
                assert i("logical_kv_bytes") == r*per_read
                tp, tn, both, size = map(i, ("tp", "tn", "both", "pairs"))
                assert size == 512 and tp <= size and tn <= size
                assert max(0, tp+tn-size) <= both <= min(tp, tn)
                assert float(values["balanced"]) == (tp+tn)/(2*size)
                assert float(values["recall"]) == tp/size
                # Balanced accuracy, positive recall, both answers correct, true negatives.
                rows[key] = ((tp+tn)/(2*size), tp/size, both/size, tn/size)
        observed = set()
        for summary in lines[6:]:
            seed, timing, p, k, params, loss, ba = summary.split()
            run = (width, int(seed), timing, (int(p), int(k)))
            assert run not in observed
            observed.add(run)
            assert ba == f"same_accuracy={rows[run, ('same', 'fp32', 8)][0]:.4f}"
        assert len(observed) == 30
    assert set(rows) == set(product(RUNS, DESIGN))
    if verify_data:
        from views import generate_views, digest, VIEWS
        excluded = set()
        regenerated, counts = regenerate(excluded=excluded)
        checked = generate_views(excluded)
        views = "".join(f"{name} {VIEWS[name][0]} {VIEWS[name][1]} {digest(population)}\n"
                        for name, population in checked.items())
        assert views == (directory / "views.txt").read_text()
        print("Verified seven paired views, their labels, disjointness and digests.")
        assert regenerated == hashes
        print(f"Verified 6,144 matched contexts and 12,288 labels. Repeated split has "
              f"{counts[2005, 1]} of 512 positives with a single positional pair.")
    return rows


def stats(rows, model, timing, split, fmt="fp32", r=8, width=None):
    a = [rows[run, (split, fmt, r)] for run in RUNS
         if run[2:] == (timing, model) and (width is None or run[0] == width)]
    assert len(a) == (9 if width is None else 3)
    acc = [t[0] for t in a]
    return (*[mean(v) for v in zip(*a)], min(acc), max(acc))


def report(rows):
    lines = [f"{len(RUNS)} final checkpoints, {len(rows)} evaluation rows, "
             "512 matched contexts per test split.",
             "Within a condition each width and seed is weighted equally.",
             "BA = balanced accuracy, TPR = recall, pair = both correct, TNR = specificity.",
             "Min and max are individual runs. The same test contexts recur across runs.", "",
             "Eight reads with FP32 storage",
             "split       timing learned kernel      BA     TPR    pair     TNR     min     max"]
    for split, timing, model in product(SPLITS, TAGS, MODELS):
        p, k = model
        vals = stats(rows, model, timing, split)
        lines.append(f"{split:11} {timing:6} {p:7d} {k:6d} " + " ".join(f"{v:7.4f}" for v in vals))
    lines.extend(["", "Length 48, early query, balanced accuracy by width and storage",
                  "width learned kernel format     one     two    four   eight"])
    for w, model, fmt in product(WIDTHS, ((0, 1), (1, 1)), BITS):
        vals = [stats(rows, model, "early", "longer", fmt, r, w)[0] for r in READS]
        lines.append(f"{w:5d} {model[0]:7d} {model[1]:6d} {fmt:6} " +
                     " ".join(f"{v:7.4f}" for v in vals))
    data = json.loads((BASE/"CacheControl/results/benchmark_summary.json").read_text())
    controls = sum((data[key] for key in ("core_controls", "float32_controls",
                                          "lift_controls", "sum3_controls")), [])
    assert len(controls) == 42
    assert all(r["bal_acc"] == r["pair_exact_acc"] == r["witness_recovery_acc"] == 1
               for r in controls)
    lines.extend(["", "Constructive softmax controls, held-out length 128",
                  "passes timing        reader       neg.steps    prefill    mean.KV  sum@1    mean@10"])
    for r in data["core_controls"]:
        if r["n"] != 128:
            continue
        # Early preprocessing depends on the target and cannot serve ten new targets.
        amort = f'{r["amortized_edges_k10"]:8.1f}' if r["timing"] == "late" else "     n/a"
        lines.append(f'{r["passes"]:6} {r["timing"]:13} {r["reader_mode"]:12} '
                     f'{r["mean_reads_neg"]:9.1f} {r["prefill_attn_edges"]:10} '
                     f'{r["mean_decode_kv_reads"]:10.1f} {r["mean_total_attn_edges"]:7.1f} {amort}')
    lines.append("")
    lines.append("Leakage audit at length 32, maximum balanced accuracy over the recorded probes")
    for name, r in data["leakage_audit"].items():
        lines.append(f'{name:32} {r["max_probe_name"]:25} {r["max_probe_bal_acc"]:.4f}')
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--dir", type=Path, default=BASE/"results")
    args = parser.parse_args()
    output = report(read(args.dir, args.data))
    if args.check:
        assert output == (args.dir/"summary.txt").read_text()
        print("PASS: 90 runs, 5,760 trained evaluation rows and 42 constructive controls")
    else:
        print(output, end="")
