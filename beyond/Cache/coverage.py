"""Empirical and randomly reordered coverage of a prefix of source positions."""

import argparse
import csv
from fractions import Fraction
from io import StringIO
from math import comb

from audit import BASE, SPLITS, regenerate


def report():
    data = {}
    regenerate(splits=data)
    buffer = StringIO()
    out = csv.writer(buffer, lineterminator="\n")
    out.writerow(["split", "n", "reads", "tp", "tn", "recall", "balanced",
                  "permuted_recall", "permuted_balanced"])
    counts = {}
    for seed, (name, n) in enumerate(SPLITS.items(), 2002):
        pairs = data[seed].pairs
        assert len(pairs) == 512
        earliest, occupancies = [], []
        for pair in pairs:
            x = pair.context
            endpoints = [i for i, v in enumerate(x)
                         if any((v+u+pair.pos_target) % 4096 == 0
                                for j, u in enumerate(x) if j != i)]
            assert 2 <= len(endpoints) <= n
            assert endpoints == [i for i, v in enumerate(x) if v in pair.pos_witness]
            earliest.append(min(endpoints))
            occupancies.append(len(endpoints))
        if name != "repeated":
            assert set(occupancies) == {2}
        for r in range(n+1):
            tp = sum(i < r for i in earliest)
            recall = tp/len(pairs)
            # The denominator counts the possible sets of r source indices.
            miss = Fraction(sum(comb(n-a, r) for a in occupancies),
                            len(pairs)*comb(n, r))
            if name != "repeated":
                assert miss == Fraction((n-r)*(n-r-1), n*(n-1))
            out.writerow([name, n, 2*r, tp, 512, recall, (1+recall)/2,
                          f"{float(1-miss):.9f}", f"{float(1-miss/2):.9f}"])
            counts[name, 2*r] = tp
        assert counts[name, 0] == 0 and counts[name, 2*(n-1)] == 512
    with (BASE/"results"/"positive.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            if row["schedule"].startswith("late"):
                assert counts[row["split"], int(row["reads"])] == int(row["tp"])
                assert int(row["tn"]) == 512
    return buffer.getvalue()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    data = report()
    if parser.parse_args().check:
        assert data == (BASE/"results"/"coverage.csv").read_text()
        print("PASS: prefix coverage, exact permutation means and archived late counts")
    else:
        print(data, end="")
