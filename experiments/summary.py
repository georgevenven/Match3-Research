"""Validate the completed factorial design and summarize its stored test metrics."""
import csv
import itertools
import math
from pathlib import Path
from statistics import mean

DATA = Path(__file__).with_name("two_layer.csv")


def rows():
    with DATA.open(newline="") as f:
        return list(csv.DictReader(f))


def main():
    data = rows()
    expected = {(n, name, width, seed, pos)
                for n, name, seed, pos in itertools.product(
                    (16, 32, 64, 128), ("small", "large", "matched_large", "lift"),
                    (137, 271, 563), ("False", "True"))
                for width in ((16, 32, 64) if name in ("small", "large") else (32,))}
    observed = {(int(r["n"]), r["family"], int(r["width"]), int(r["seed"]), r["positional"])
                for r in data}
    assert len(data) == len(observed) == len(expected) == 192 and observed == expected
    for r in data:
        n = int(r["n"])
        assert int(r["modulus"]) == (2*n if r["family"] == "small" else n**4)
        assert (r["train_size"], r["test_size"], r["steps"]) == ("8192", "512", "2")
        assert r["updates"] == "500" and r["precision"] == "fp32" and r["batch"] == "16"
        assert r["split_seed"] == "84007"
        for k in ("accuracy", "balanced_accuracy", "recall", "specificity", "exact", "prevalence"):
            assert 0 <= float(r[k]) <= 1
        assert math.isclose(2*float(r["balanced_accuracy"]), float(r["recall"]) + float(r["specificity"]))
        tp, tn, fp, fn, exact = (int(r[k]) for k in ("tp", "tn", "fp", "fn", "exact_sequences"))
        assert min(tp, tn, fp, fn, exact) >= 0 and tp+tn+fp+fn == n*512
        assert float(r["exact"])*512 == exact and exact*n <= tp+tn
        assert 512-exact <= fp+fn <= (512-exact)*n
        assert float(r["accuracy"]) == (tp+tn)/(512*n)
        assert float(r["prevalence"]) == (tp+fn)/(512*n)
        assert float(r["recall"]) == tp/(tp+fn) and float(r["specificity"]) == tn/(tn+fp)
        assert math.isfinite(float(r["bce"])) and float(r["bce"]) >= 0
        for field in ("inputs_sha256", "logits_sha256"):
            assert len(r[field]) == 64 and int(r[field],16) >= 0
    assert len({r["inputs_sha256"] for r in data}) == 16
    for n, name in itertools.product((16,32,64,128), ("small","large","lift","matched_large")):
        assert len({r["inputs_sha256"] for r in data if r["n"]==str(n) and r["family"]==name}) == 1
    # These two datasets have the same bit and Fourier features by construction.
    def paired(family):
        return {(r["n"], r["seed"], r["positional"]):
                tuple(r[field] for field in ("accuracy", "balanced_accuracy", "bce", "exact",
                                             "prevalence", "recall", "specificity", "logits_sha256"))
                for r in data if r["family"] == family and int(r["width"]) == 32}
    assert len(paired("lift")) == 24 and paired("lift") == paired("small")
    print("family          runs    mean BA    max BA    mean exact    max exact")
    for name in ("small", "large", "matched_large", "lift"):
        x = [r for r in data if r["family"] == name]
        b = [float(r["balanced_accuracy"]) for r in x]
        e = [float(r["exact"]) for r in x]
        print(f"{name:14}  {len(x):4}   {mean(b):8.5f}  {max(b):8.5f}     {mean(e):8.5f}     {max(e):8.5f}")
    print("PASS 24 paired width-32 lifts match their small-modulus controls")
    print("PASS 192 distinct complete two-layer configurations")


if __name__ == "__main__":
    main()
