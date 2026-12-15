"""Replay final models on matched length and multiplicity variants.

This is a post hoc diagnostic. For the supplied early complement kernel also
repeat the original first attention vector at every read (same GRU), or apply
a length-dependent bias using a bit derived from the prefill feature. Neither
control was used for training or model selection. Writes to a fresh CSV path.
"""
import argparse
import csv
import math
from pathlib import Path

import torch

import audit
import train as tr
import views


def examples(rows):
    x = torch.tensor([row[0] for row in rows]).repeat_interleave(2, 0)
    targets = torch.tensor([row[1:] for row in rows]).flatten()
    return x, targets


def pack(v):
    """Little-endian bit string. Bit i records correctness on context i."""
    return f"{sum(1 << i for i, x in enumerate(v.tolist()) if x):0{len(v)//4}x}"


def controls(model, x, t, reference):
    k, v = model.prefill(x, t)
    z0 = torch.tanh(model.first(tr.bits(t)))
    n = x.shape[1]
    # Retaining this extra flag costs one bit per row. Only these early runs
    # have the target-dependent equality kernel. There is no oracle here.
    a, b = tr.bits(x), tr.bits((-x-t[:, None]) % tr.MOD)
    gain = model.temperature.clamp(1.0, 12.0)
    scores = gain * (b @ a.transpose(-1, -2) - tr.BITS + model.null_margin)
    sink = torch.zeros_like(scores[..., :1])
    signal = 1 - torch.softmax(torch.cat([scores, sink], -1), -1)[..., -1]
    adjustment = math.log((n-2)/10) * (signal > .5).float()
    for policy in ("fixed", "bias"):
        z = z0
        output = []
        for step in range(1, 9):
            if step == 1 or policy == "bias":
                logits = (k * model.query(z)[:, None]).sum(-1) / tr.WIDTH**.5
                if policy == "bias":
                    logits = logits + adjustment
                weights = torch.softmax(logits, -1)
                pooled = (weights[..., None]*v).sum(1)
            z = model.update(pooled, z)
            if step in tr.LEVELS:
                output.append(model.readout(z).squeeze(-1))
        out = torch.stack(output, -1)
        if policy == "fixed":
            assert torch.equal(out[:, 0], reference[:, 0])
        elif n == 12:
            assert torch.equal(out, reference)
        yield policy, out


@torch.no_grad()
def evaluate(model, data, early, diagnostics):
    per_policy = {}
    x, t = data
    for a, b in zip(x.split(128), t.split(128)):
        ref = model(a, b, early)
        per_policy.setdefault("trained", []).append(ref)
        if diagnostics:
            for tag, scores in controls(model, a, b, ref):
                per_policy.setdefault(tag, []).append(scores)
    for tag, batches in per_policy.items():
        logits = torch.cat(batches)
        assert torch.isfinite(logits).all()
        for reads, scores in zip(tr.LEVELS, logits.T):
            yield [tag, reads, pack(scores[::2] > 0), pack(scores[1::2] <= 0)]


def run(directory, destination):
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    archived = audit.read(directory)
    seen, names = set(), []
    train = tr.split(12, 4096, 2001, seen, names)
    tests = {name: tr.split(n, 512, seed, seen, names,
                            "dup_sqrt" if name == "repeated" else "distinct")
             for seed, (name, n) in enumerate(audit.SPLITS.items(), 2002)}
    assert len(seen) == 6144
    variants = views.generate_views(seen)
    digest = "".join(f"{name} {n} {count} {views.digest(variants[name])}\n"
                     for name, (n, count) in views.VIEWS.items())
    assert digest == (directory/"views.txt").read_text()
    inputs = {name: examples(rows) for name, rows in variants.items()}
    verified = 0
    with destination.open("x", newline="", encoding="ascii") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["width", "seed", "timing", "passes", "kernel", "view",
                         "policy", "reads", "positive_correct", "negative_correct"])
        for run in audit.RUNS:
            w, seed, timing, (p, k) = run
            tr.WIDTH = w
            early = timing == "early"
            model, _ = tr.fit(train, seed, p, bool(k), early)
            for split, data in tests.items():
                for fmt in tr.FORMATS:
                    for r, size, tp, tn, both, ba, recall in tr.measure(model, data, early, fmt):
                        assert (ba, recall, both/size, tn/size) == archived[run, (split, fmt, r)]
                        verified += 1
            for name, data in inputs.items():
                for row in evaluate(model, data, early, early and k):
                    writer.writerow([w, seed, timing, p, k, name] + row)
            f.flush()
            if verified % 640 == 0:
                print(f"{verified} archived rows matched", flush=True)
    assert verified == len(archived)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=audit.BASE/"results")
    parser.add_argument("--out", type=Path, default=Path("new-diagnostics.csv"))
    args = parser.parse_args()
    run(args.dir, args.out)
