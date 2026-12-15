"""Timing-only comparison at width 32 with a broadcast target and no complement."""

import argparse
import csv
import sys
from io import StringIO

import torch

from audit import BASE, SPLITS
import train


def load_data():
    seen, labels = set(), []
    training = train.split(12, 4096, 2001, seen, labels)
    tests = {
        k: train.split(n, 512, s, seen, labels, "dup_sqrt" if k == "repeated" else "distinct")
        for s, (k, n) in enumerate(SPLITS.items(), 2002)
    }
    log = (BASE/"results"/"width32.log").read_text().splitlines()
    assert [l[-1] for l in labels] == [line.split()[-1] for line in log[1:6]]
    return training, tests


def setup():
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)


def run():
    setup()
    training, tests = load_data()
    assert train.WIDTH == 32
    output = StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(["seed", "timing", "passes", "split", "reads", "tp", "tn", "both",
                     "balanced", "recall", "last_batch_loss"])
    for seed in range(3):
        for passes in range(3):
            for early in (True, False):
                model, loss = train.fit(training, seed, passes, False, early, raw_target=True)
                for name, test in tests.items():
                    for reads, size, *stats in train.measure(model, test, early, "fp32"):
                        assert size == 512
                        writer.writerow([seed, "early" if early else "late", passes, name,
                                         reads, *stats, f"{loss.item():.6f}"])
    return output.getvalue()


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--check", action="store_true")
    if args.parse_args().check:
        assert run() == (BASE/"results"/"raw.csv").read_text()
        print("PASS: 18 raw target fits")
    else:
        sys.stdout.write(run())
