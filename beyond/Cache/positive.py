"""A structured learned control trained on binary answers alone.

Complement arithmetic and the choice to sum attention odds are supplied.
The 12-by-12 score matrix and intercept are fitted together. No equality
indicator, witness, per-row annotation or test labels enter the optimization.
"""

import argparse
import csv
from io import StringIO
import json
from pathlib import Path

import torch
from torch.nn import functional as F

from audit import BASE
from raw import load_data, setup
from train import BITS, MOD, bits

STEPS = 2000


def fit(training, seed):
    x, t, y = training
    q, k = bits((-x-t[:, None]) % MOD), bits(x)
    generator = torch.Generator().manual_seed(3333+seed)
    # Centering makes the average identical-word score b. This is a
    # reparameterization with an equality prior in the optimization geometry.
    matrix = torch.zeros(BITS, BITS, requires_grad=True)
    b = torch.zeros((), requires_grad=True)
    opt = torch.optim.Adam([matrix, b], lr=0.05)
    for _ in range(STEPS):
        idx = 2*torch.randint(len(y)//2, (32, 1), generator=generator)
        rows = (idx + torch.arange(2)).flatten()
        logits = (q[rows] @ matrix @ k[rows].transpose(1, 2)) - matrix.trace() + b
        scores = torch.logsumexp(logits.flatten(1), dim=1)
        loss = F.binary_cross_entropy_with_logits(scores, y[rows])
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()
    return matrix.detach(), (b-matrix.trace()).detach(), float(loss.detach())


def make_cache(context):
    n = context.shape[1]
    assert n < 1024
    positions = ((torch.arange(n)[:, None] >> torch.arange(10)) & 1).float()*2-1
    return positions, bits(context)


def source_words(positions, words, count):
    # count independent address reads, evaluated in parallel here. Each
    # queries one public address. The reader does not index the source words.
    query = ((torch.arange(count)[:, None] >> torch.arange(10)) & 1).float()*2-1
    a = torch.softmax(8*(query @ positions.T), dim=-1)
    v = a @ words
    assert v.abs().min() > 0.99
    return ((v > 0).long() << torch.arange(BITS)).sum(dim=-1)


def odds(keys, sources, target, matrix, intercept, scale):
    q = bits((-sources-target[:, None]) % MOD)
    logits = scale*((q @ matrix) @ keys.transpose(1, 2)+intercept)
    null = torch.zeros_like(logits[..., :1])
    p = torch.softmax(torch.cat([logits, null], dim=-1), dim=-1)
    ratios = p[..., :-1].sum(dim=-1)/p[..., -1]
    assert torch.isfinite(ratios).all()
    return ratios


def predict(cache, t, matrix, intercept, scale, count):
    pos, words = cache
    # Both members of each pair access the same keys, fixed before seeing t.
    sources = source_words(pos, words, count)
    totals = [odds(words, sources, u, matrix, intercept, scale).sum(1)
              for u in (t[::2], t[1::2])]
    return torch.stack(totals, dim=1).flatten() > 1


def early(x, t, matrix, intercept, scale):
    n = x.shape[1]
    memory = odds(bits(x), x, t, matrix, intercept, scale)
    uniform = torch.softmax(torch.zeros_like(memory), dim=-1)
    return n*(uniform*memory).sum(dim=-1) > 1


@torch.no_grad()
def evaluate(test, matrix, intercept, scale):
    x, t, _ = test
    n = x.shape[1]
    predictions = {k: [] for k in ("early", "late8", "late_full")}
    for a, b in zip(x.split(64), t.split(64)):
        assert torch.equal(a[::2], a[1::2])
        cache = make_cache(a[::2])
        predictions["early"].append(early(a, b, matrix, intercept, scale))
        for key, count in (("late8", 4), ("late_full", n)):
            predictions[key].append(predict(cache, b, matrix, intercept, scale, count))
    results = {k: torch.cat(ps) for k, ps in predictions.items()}
    assert torch.equal(results["early"], results["late_full"])
    for key, preds in results.items():
        pos, neg = preds[::2], ~preds[1::2]
        tp, tn = int(pos.sum()), int(neg.sum())
        # A positional query scans ten address and twelve value scalars.
        # A matching query scans twelve keys per slot and a public null.
        # The early pass stores one scalar per address.
        p = key == "early"
        queries = 4 if key == "late8" else n
        prefill = n*(n+1) if p else 0
        reads = 1 if p else 2*queries
        decode = n if p else queries*(2*n+1)
        scalars = n if p else queries*34*n
        yield [key, tp, tn, int((pos & neg).sum()), (tp+tn)/1024, tp/512,
               prefill, reads, decode, scalars]


def run():
    setup()
    training, tests = load_data()
    weights = []
    out = StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["seed", "scale", "split", "schedule", "tp", "tn", "both",
                     "balanced", "recall", "prefill_scores", "reads",
                     "decode_scores", "decode_scalars"])
    for seed in range(3):
        matrix, intercept, loss = fit(training, seed)
        weights.append(dict(seed=seed, matrix=matrix.tolist(), intercept=intercept.item(),
                            last_batch_loss=loss))
        for scale in (1, 8):
            for name, data in tests.items():
                for row in evaluate(data, matrix, intercept, scale):
                    writer.writerow([seed, scale, name, *row])
    return {"positive.csv": out.getvalue(), "weights.json": json.dumps(weights, indent=2)+"\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write both files to this directory")
    args = parser.parse_args()
    for name, contents in run().items():
        if args.out:
            args.out.mkdir(parents=True, exist_ok=True)
            (args.out/name).write_text(contents)
        else:
            assert contents == (BASE/"results"/name).read_text(), name
        print("PASS", name)
