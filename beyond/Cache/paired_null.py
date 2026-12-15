"""Refit the maximum over the 15 grouped probes after within-pair label swaps.

The observed column is checked against the separate stdlib implementation.
Use one BLAS thread. The NumPy columns are independent label permutations.
"""

import argparse
import random

import numpy as np

from audit import BASE, SPLITS, regenerate
from CacheControl.leakage import _extract_feature_dict, _group_folds, audit_split_leakage

DRAWS = 199


def score(z, labels, folds, discrete=False):
    z = np.asarray(z)
    # If the feature vectors coincide within every pair, each held-out
    # prediction pair is constant and exactly one of its answers is right.
    if np.array_equal(z[::2], z[1::2]):
        return np.full(labels.shape[1], 0.5)
    out = np.empty_like(labels)
    for f in range(5):
        valid = folds == f
        train = ~valid
        if discrete:
            # Each design row has a single 1 for its bin. Unseen bins and
            # actual ties predict the negative class.
            bins = np.eye(int(z.max())+1)[z]
            margins = bins[train].T @ (2*labels[train]-1)
            out[valid] = bins[valid] @ margins > 0
        else:
            mu, sd = z[train].mean(0), z[train].std(0)
            x = (z-mu)/np.where(sd > 1e-12, sd, 1.0)
            a = x[train]
            y = labels[train]
            w = np.zeros((x.shape[1], y.shape[1]))
            b = np.zeros(y.shape[1])
            for _ in range(80):
                error = 1/(1+np.exp(-(a @ w+b))) - y
                w -= (0.5/len(a))*(a.T @ error + 0.01*w)
                b -= (0.5/len(a))*error.sum(0)
            out[valid] = x[valid] @ w + b >= 0
    return (out == labels).mean(0)


def audit(examples, seed):
    observed = audit_split_leakage(examples)
    rows = [_extract_feature_dict(ex) for ex in examples]
    folds = np.array(_group_folds(examples))
    assert np.array_equal(folds[::2], folds[1::2])
    rng = random.Random(seed)
    labels = np.empty((len(examples), DRAWS+1))
    labels[:, 0] = [ex.label for ex in examples]
    labels[::2, 1:] = [[rng.getrandbits(1) for _ in range(DRAWS)] for _ in examples[::2]]
    labels[1::2, 1:] = 1-labels[::2, 1:]
    assert np.all(labels[::2] + labels[1::2] == 1)
    scores = {}

    def continuous(name, cols):
        scores[name] = score([[r[c] for c in cols] for r in rows], labels, folds)

    def categories(name, bins):
        scores[name] = score(bins, labels, folds, True)

    for g in (2, 4, 12):
        categories(f"target_mod{g}", [ex.target % g for ex in examples])
    categories("target_quantile_16", [16*ex.target//ex.modulus for ex in examples])
    continuous("target_fourier_low", [f"t_{fn}_{k}" for k in range(1, 5) for fn in ("cos", "sin")])
    continuous("row_distinct_count", ["row_d"])
    for key in ("row_max_mult", "row_even_frac"):
        continuous(key, [key])
    continuous("row_summary_all", ["row_d", "row_max_mult", "row_even_frac", "row_mean",
                                    "row_std", "row_mod_sum", "row_min", "row_max"])
    continuous("joint_parity_convolution", ["t_mod2", "row_even_frac", "cs_interaction"])
    for key in ("unary_t_in_x", "unary_neg_t_in_x", "unary_self2"):
        name = key if key != "unary_self2" else "unary_self_complement_2x"
        categories(name, [int(r[key]) for r in rows])
    continuous("joint_nearest_circular_dist", ["dist_t", "dist_neg_t"])
    continuous("joint_logistic_all", sorted(rows[0]))
    actual = {r.name: r.bal_acc for r in observed.probes}
    assert len(actual) == 15 and actual == {k: v[0] for k, v in scores.items()}
    return np.maximum.reduce(list(scores.values())), actual


def report():
    bundles = {}
    regenerate(splits=bundles)
    output = [f"Maximum paired five-fold score over 15 probes, {DRAWS} random sign flips per split.",
              "The last row also maximizes across the four splits.",
              "split       actual median   p95   >=actual  plus-one fraction   top observed probe"]
    top = []
    details = []

    def line(name, vals, best):
        exceed = int((vals[1:] >= vals[0]).sum())
        median, upper = np.quantile(vals[1:], [0.5, 0.95], method="higher")
        output.append(f"{name:11} {vals[0]:.4f} {median:.4f} {upper:.4f} {exceed:5} "
                      f"{(1+exceed)/(DRAWS+1):16.4f}   {best}".rstrip())

    for seed, name in enumerate(SPLITS, 2002):
        vals, actual = audit(bundles[seed].examples, seed+31000)
        top.append(vals)
        line(name, vals, max(actual, key=actual.get))
        details.append(actual)
    line("overall", np.maximum.reduce(top), "")
    output.extend(["", "Observed scores in the split order above"])
    for key in details[0]:
        output.append(f"{key:29} " + " ".join(f"{d[key]:.4f}" for d in details))
    return "\n".join(output)+"\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        assert report() == (BASE/"results"/"null.txt").read_text()
        print("PASS: 15 probes, grouped folds and paired swap reference")
    else:
        print(report(), end="")
