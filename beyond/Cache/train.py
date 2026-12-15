"""Small CPU training control for the matched late-query benchmark.

Run from this directory with PyTorch. Results use deterministic mini-batches
and the final step of each run. Test scores never choose weights or thresholds.
"""

import argparse
import csv
import hashlib
from pathlib import Path

import torch
from torch import nn
from torch.nn import functional as F

from CacheControl.dataset import BenchmarkConfig, generate_matched_split

BITS = 12
WIDTH = 32
FORMATS = ("fp32", "fp16", "int8", "int4")
MOD = 1 << BITS
CONFIGS = [(0, False), (1, False), (2, False), (0, True), (1, True)]
LEVELS = (1, 2, 4, 8)


def bits(a):
    return (((a[..., None] >> torch.arange(BITS)) & 1).float() * 2 - 1)


def cache_storage(memory, fmt):
    """Quantize each example's frozen arrays once, returning dequantized FP32."""
    if fmt == "fp32":
        return memory
    if fmt == "fp16":
        return tuple(v.half().float() for v in memory)
    if fmt not in ("int4", "int8"):
        raise ValueError(fmt)
    limit = 7 if fmt == "int4" else 127
    restored = []
    for v in memory:
        # One scale for all keys of one context, a second for its values.
        maximum = v.abs().amax(dim=(-1, -2), keepdim=True)
        scale = torch.where(maximum > 0, maximum / limit, torch.ones_like(maximum))
        rounded = (v / scale).round().clamp(-limit, limit)
        restored.append(rounded * scale)
    return tuple(restored)


def memory_bytes(n, width, fmt):
    # Logical bytes per scan of tightly packed K and V. Charge both scales.
    bits = {"fp32": 32, "fp16": 16, "int8": 8, "int4": 4}[fmt]
    return (2 * n * width * bits + 7) // 8 + (8 if fmt.startswith("int") else 0)


def split(n, copies, seed, seen, identifiers, duplicates="distinct"):
    cfg = BenchmarkConfig(n=n, num_pairs=copies, grid_bits=BITS, seed=seed, duplicates=duplicates)
    data = generate_matched_split(cfg, forbidden_contexts=seen)
    x = torch.tensor([v.context for v in data.examples])
    t = torch.tensor([v.target for v in data.examples])
    y = torch.tensor([v.label for v in data.examples], dtype=torch.float)
    assert torch.equal(x[::2], x[1::2])
    assert torch.equal(t[::2] % 4, t[1::2] % 4)
    assert not ((2 * x + t[:, None]) % MOD == 0).any()
    assert (y[::2] == 1).all() and (y[1::2] == 0).all()
    # Independent enumeration over positions, including multiplicity of a value.
    i, j = torch.triu_indices(n, n, offset=1)
    for a, b, c in zip(x.split(128), t.split(128), y.split(128)):
        count = ((a[:, i] + a[:, j] + b[:, None]) % MOD == 0).sum(dim=1)
        assert torch.equal(count > 0, c.bool())
        if duplicates == "distinct":
            assert torch.equal(count, c.long())
    digest = hashlib.sha256((data.digest + str(seed)).encode()).hexdigest()
    identifiers.append((n, copies, duplicates, seed, digest))
    return x, t, y


class Mixing(nn.Module):
    def __init__(self):
        super().__init__()
        self.norm = nn.LayerNorm(WIDTH)
        self.qkv = nn.Linear(WIDTH, 3 * WIDTH)
        self.proj = nn.Linear(WIDTH, WIDTH)
        self.mlp = nn.Sequential(nn.LayerNorm(WIDTH), nn.Linear(WIDTH, 2 * WIDTH),
                                 nn.GELU(), nn.Linear(2 * WIDTH, WIDTH))

    def forward(self, z):
        q, k, v = self.qkv(self.norm(z)).chunk(3, dim=-1)
        a = torch.softmax((q @ k.transpose(-1, -2)) / k.shape[-1]**0.5, -1)
        z = z + self.proj(a @ v)
        return z + self.mlp(z)


class Reader(nn.Module):
    """Each prediction uses an immutable memory and a recurrent single query."""
    def __init__(self, passes, calibrated, raw_target=False):
        super().__init__()
        if calibrated and raw_target:
            raise ValueError("The supplied kernel requires complements.")
        self.raw_target = raw_target
        self.calibrated = calibrated
        self.embed = nn.Linear(2 * BITS + 1, WIDTH)
        self.layers = nn.ModuleList(Mixing() for _ in range(passes))
        self.first = nn.Linear(BITS, WIDTH)
        self.project = nn.Sequential(nn.LayerNorm(WIDTH), nn.Linear(WIDTH, WIDTH * 2))
        self.query = nn.Linear(WIDTH, WIDTH)
        self.update = nn.GRUCell(WIDTH, WIDTH)
        self.readout = nn.Sequential(nn.LayerNorm(WIDTH), nn.Linear(WIDTH, 1))
        if self.calibrated:
            # Positive control only. This head is given the equality kernel.
            # The sigmoid-like output is a normalized attention read with one null key.
            self.temperature = nn.Parameter(torch.tensor(3.0))
            self.null_margin = nn.Parameter(torch.tensor(1.0))

    def prefill(self, x, known):
        a = bits(x)
        if self.raw_target:
            b = bits(known[:, None]).expand_as(a)
        else:
            b = bits((-x - known[:, None]) % MOD)
        feature = torch.zeros_like(a[..., :1])
        if self.calibrated:
            gain = self.temperature.clamp(1.0, 12.0)
            logits = gain * (b @ a.transpose(-1, -2) - BITS + self.null_margin)
            sink = torch.zeros_like(feature)
            feature = 10 * (1 - torch.softmax(torch.cat([logits, sink], dim=-1), -1)[..., -1:])
        state = self.embed(torch.cat([a, b, feature], dim=-1))
        for layer in self.layers:
            state = layer(state)
        return self.project(state).chunk(2, dim=-1)

    def decode(self, memory, t, reads=8):
        k, v = memory
        z = torch.tanh(self.first(bits(t)))
        scores = []
        for step in range(1, reads + 1):
            a = torch.softmax((k * self.query(z)[:, None]).sum(-1) / k.shape[-1]**0.5, -1)
            z = self.update((a[..., None] * v).sum(1), z)
            if step in LEVELS:
                scores.append(self.readout(z).squeeze(-1))
        return torch.stack(scores, -1)

    def forward(self, x, t, early, fmt="fp32"):
        # A late matched pair physically shares its keys and values.
        if early:
            memory = cache_storage(self.prefill(x, t), fmt)
        else:
            if not torch.equal(x[::2], x[1::2]):
                raise ValueError("Late batches must contain adjacent pairs with identical contexts.")
            base = cache_storage(self.prefill(x[::2], x.new_zeros(x[::2].shape[0])), fmt)
            memory = tuple(v.repeat_interleave(2, dim=0) for v in base)
        return self.decode(memory, t)


@torch.no_grad()
def measure(model, dataset, early, fmt):
    x, t, y = dataset
    logits = torch.cat([model(a, b, early, fmt) for a, b in zip(x.split(128), t.split(128))])
    assert torch.isfinite(logits).all()
    pos = logits[::2] > 0
    neg = logits[1::2] <= 0
    for i, reads in enumerate(LEVELS):
        tp, tn, paired = (int(v[:, i].sum()) for v in (pos, neg, pos & neg))
        yield [reads, int(len(y) // 2), tp, tn, paired, (tp + tn) / len(y), 2 * tp / len(y)]


def fit(train, seed, passes, calibrated, early, steps=700, raw_target=False):
    if steps <= 0:
        raise ValueError("At least one training step is required.")
    pairs = train[0].shape[0]//2
    torch.manual_seed(6000 + seed)
    model = Reader(passes, calibrated, raw_target)
    opt = torch.optim.AdamW(model.parameters(), lr=0.003, weight_decay=0.01)
    g = torch.Generator().manual_seed(17000 + seed)
    x, t, y = train
    for _ in range(steps):
        ids = torch.randint(pairs, (32,), generator=g)
        rows = (2 * ids[:, None] + torch.arange(2)).flatten()
        scores = model(x[rows], t[rows], early)
        loss = F.binary_cross_entropy_with_logits(scores, y[rows, None].expand_as(scores))
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.)
        opt.step()
    model.eval()
    return model, loss


def run(args):
    global WIDTH
    WIDTH = args.width
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    seen, names = set(), []
    train = split(12, args.pairs, 2001, seen, names)
    tests = {
        "same": split(12, args.test, 2002, seen, names),
        "long": split(24, args.test, 2003, seen, names),
        "longer": split(48, args.test, 2004, seen, names),
        "repeated": split(24, args.test, 2005, seen, names, "dup_sqrt"),
    }
    print("PyTorch", torch.__version__, "width", WIDTH, "bits", BITS, "steps", args.steps)
    for line in names:
        print(*line, flush=True)
    assert len(seen) == args.pairs + len(tests) * args.test
    dst = Path(args.out)
    with dst.open("w", newline="", encoding="utf8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["seed", "timing", "passes", "kernel", "parameters", "split", "n",
                         "reads", "pairs", "tp", "tn", "both", "balanced", "recall",
                         "prefill_scores", "decode_scores", "logical_kv_bytes", "width", "format"])
        for seed in range(args.seeds):
            for passes, calibrated in CONFIGS:
                for early in [True, False]:
                    model, loss = fit(train, seed, passes, calibrated, early, args.steps)
                    timing = "early" if early else "late"
                    prefix = [seed, timing, passes, int(calibrated),
                              sum(v.numel() for v in model.parameters())]
                    for split_name, dataset in tests.items():
                        n = dataset[0].shape[1]
                        for fmt in FORMATS:
                            for row in measure(model, dataset, early, fmt):
                                # Cost per query, without amortizing prefill across queries.
                                cost = [n*n*passes + n*(n+1)*int(calibrated),
                                        n*row[0], memory_bytes(n, WIDTH, fmt)*row[0]]
                                writer.writerow(prefix + [split_name, n] + row + cost + [WIDTH, fmt])
                                if split_name == "same" and row[0] == 8 and fmt == "fp32":
                                    print(*prefix, f"final_batch_loss={loss.item():.5f}",
                                          f"same_accuracy={row[5]:.4f}", flush=True)
                    f.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=32, choices=(16, 32, 64))
    parser.add_argument("--seeds", type=int, default=3)
    parser.add_argument("--pairs", type=int, default=4096)
    parser.add_argument("--test", type=int, default=512)
    parser.add_argument("--steps", type=int, default=700)
    parser.add_argument("--out", default="rerun.csv")
    run(parser.parse_args())
