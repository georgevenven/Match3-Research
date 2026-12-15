"""Check per-example bit masks, then report paired contrasts. No PyTorch needed."""

import argparse
import csv
from itertools import product
from pathlib import Path
from statistics import mean

import audit
import views


def masks(directory):
    with (directory/"diagnostics.csv").open(newline="", encoding="ascii") as f:
        data = {}
        for row in csv.DictReader(f):
            run = (int(row["width"]), int(row["seed"]), row["timing"],
                   (int(row["passes"]), int(row["kernel"])))
            key = run, row["view"], row["policy"], int(row["reads"])
            assert key not in data
            codes = [row[f"{name}_correct"] for name in ("positive", "negative")]
            assert all(len(c) == views.POPULATION//4 and c == f"{int(c, 16):0128x}" for c in codes)
            data[key] = tuple(int(c, 16) for c in codes)
    expected = set()
    for run, name, reads in product(audit.RUNS, views.VIEWS, audit.READS):
        expected.add((run, name, "trained", reads))
        if run[2] == "early" and run[3][1]:
            expected.update((run, name, policy, reads) for policy in ("fixed", "bias"))
            assert data[run, name, "fixed", 1] == data[run, name, "trained", 1]
            if name == "source":
                assert data[run, name, "bias", reads] == data[run, name, "trained", reads]
    assert set(data) == expected
    return data


def rates(codes):
    p, n = codes
    t = views.POPULATION
    return ((p.bit_count()+n.bit_count())/(2*t), p.bit_count()/t,
            n.bit_count()/t, (p & n).bit_count()/t)


def compare(before, after):
    """Fractions of positives lost and gained, from two paired bit masks."""
    a, b = before[0], after[0]
    return ((a & ~b).bit_count()/views.POPULATION, (b & ~a).bit_count()/views.POPULATION)


def rows(data, timing, model, view, policy="trained", width=None):
    runs = [r for r in audit.RUNS if r[2:] == (timing, model) and (width is None or r[0] == width)]
    assert len(runs) == (9 if width is None else 3)
    records = []
    for run in runs:
        key = run, view, policy
        one, two, four, eight = [data[(*key, n)] for n in audit.READS]
        lost, gained = compare(one, eight)
        assert rates(eight)[1] == rates(one)[1]-lost+gained
        v = [rates(q)[0] for q in (one, two, four)]
        records.append(v + list(rates(eight)) + [lost, gained])
    result = [mean(x) for x in zip(*records)]
    acc = [row[3] for row in records]
    return result + [min(acc), max(acc)]


def report(data):
    lines = [f"{len(data)} paired masks on {views.POPULATION} base pairs.",
             "One through eight report balanced accuracy. TPR, TNR, pair, min and max use eight reads.",
             "Lost and gained are fractions of ALL positives changing correctness from read 1 to 8.",
             "Each group averages the same nine runs over three widths and three seeds unless width is fixed.",
             "Controls fixed and bias are post hoc changes to the trained early reader with supplied kernel.",
             "No test-time storage quantization in these variants.",
             "", "Original reader"]
    header = "    one     two    four   eight     TPR     TNR    pair    lost  gained     min     max"

    def add(label, numbers):
        lines.append(f"{label:30} " + " ".join(f"{s:7.4f}" for s in numbers))

    lines.append(f"{'timing  learned kernel view':30} " + header)
    for timing, (p, k), view in product(audit.TAGS, audit.MODELS, views.VIEWS):
        add(f"{timing:7} {p:7} {k:6} {view}", rows(data, timing, (p, k), view))
    lines.extend(["", "Early target, supplied kernel", f"{'learned policy view':30} " + header])
    for p, policy, view in product((0, 1), ("fixed", "bias"), views.VIEWS):
        add(f"{p:7} {policy:6} {view}", rows(data, "early", (p, 1), view, policy))
    lines.extend(["", "Early target, supplied kernel at length 48",
                  f"{'width learned policy':30} " + header])
    for width, p, policy in product(audit.WIDTHS, (0, 1), ("trained", "fixed", "bias")):
        add(f"{width:5} {p:7} {policy}", rows(data, "early", (p, 1), "extra48", policy, width))
    lines.extend(["", "Early target, supplied kernel, eight reads. Same value support and targets.",
                  "learned  from        to           lost  gained  unchanged"])
    for p in (0, 1):
        for name in ("witness", "uniform"):
            pairs = [compare(data[r, "background", "trained", 8], data[r, name, "trained", 8])
                     for r in audit.RUNS if r[2:] == ("early", (p, 1))]
            lost, gained = map(mean, zip(*pairs))
            lines.append(f"{p:7}  background  {name:10} {lost:7.4f} {gained:7.4f} {1-lost-gained:10.4f}")
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=audit.BASE/"results")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = report(masks(args.dir))
    if args.check:
        assert text == (args.dir/"diagnostics.txt").read_text()
        print("PASS: matched prediction masks, control identities and paired contrasts")
    else:
        print(text, end="")
