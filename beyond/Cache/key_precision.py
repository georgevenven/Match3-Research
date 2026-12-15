"""Quantize the keys of a working learned lookup. No training library needed.

Write q^T A k = q^T (A k). Precompute A k on the context side, then store
the resulting keys at the chosen precision. All coefficient extrema are
computed as integers or dyadic rationals. The held-out scan is numerical.
"""

import argparse
from fractions import Fraction
import json
from math import ceil, exp, fsum
import struct

from audit import BASE, SPLITS, regenerate

ROOT = BASE/"results"
WORDS = [tuple(2*((k >> i) & 1)-1 for i in range(12)) for k in range(4096)]


def make_keys(record):
    rows = record["matrix"]
    b = record["intercept"]
    den = max(x.as_integer_ratio()[1] for row in rows for x in row)
    mat = [[int(x*den) for x in row] for row in rows]
    assert all(i/den == x for row, codes in zip(rows, mat) for x, i in zip(row, codes))
    raw = [tuple(sum(a*s for a, s in zip(row, word)) for row in mat) for word in WORDS]
    peak = max(sum(map(abs, row)) for row in mat)
    assert peak < 2**53
    assert peak == max(max(map(abs, vec)) for vec in raw)
    return raw, den, peak, Fraction(b)


def store(keys, den, peak, fmt):
    """Round to nearest, even at ties. Integer scale is common to the whole model."""
    if fmt.startswith("fp"):
        letter = "f" if fmt == "fp32" else "e"
        def rnd(x):
            return struct.unpack("<"+letter, struct.pack("<"+letter, x/den))[0]
        floats = [tuple(map(rnd, k)) for k in keys]
        d = max(x.as_integer_ratio()[1] for k in floats for x in k)
        codes = [tuple(int(v*d) for v in k) for k in floats]
        return codes, Fraction(1, d)
    limit = 2**(int(fmt[3:])-1)-1
    scale = Fraction(ceil(Fraction(256*peak, den*limit)), 256)
    # Exact nearest rounding of a rational number, avoiding double rounding.
    def quantize(x):
        return round(Fraction(x*scale.denominator, den*scale.numerator))
    codes = [tuple(map(quantize, k)) for k in keys]
    assert max(max(map(abs, row)) for row in codes) <= limit
    return codes, scale


def certify(codes, step, b):
    low, high = [], []
    for word, code in zip(WORDS, codes):
        m = [x*y for x, y in zip(word, code)]
        assert min(m) > 0
        low.append(sum(m))
        high.append(sum(m)-2*min(m))
    # Exact extrema including intercept on all 4096 by 4096 queries.
    lo, hi = min(low)*step+b, max(high)*step+b
    bad = sum(v*step+b >= 0 for v in high)
    return lo, hi, bad, high.index(max(high))


def negative_witness(y, codes, step, b):
    # Pick a wrong word maximizing its logit. Complete it to a negative
    # length-12 instance with no self-complements and all symbols distinct.
    flip = min(range(12), key=lambda j: WORDS[y][j]*codes[y][j])
    q = y ^ (1 << flip)
    x = next(i for i in range(4096) if i not in (y, q, (2*y-q) % 4096))
    t = (-x-q) % 4096
    context = [x, y]
    for v in range(4096):
        if v not in context and (-t-v) % 4096 not in context and (2*v+t) % 4096:
            context.append(v)
        if len(context) == 12:
            break
    assert len(context) == len(set(context)) == 12
    assert all((u+v+t) % 4096 for u in context for v in context)
    score = sum(i*j for i, j in zip(WORDS[q], codes[y]))*step+b
    assert score > 0
    return f"q={q} key={y} x={x} t={t}"


def empirical(codes, step, intercept, data):
    # Full and capped late decisions at gain 8. Compute the sum of odds
    # directly. No masked diagonal is needed on these matched examples.
    def accuracy(bundle):
        correct = [0, 0]
        for pair in bundle.pairs:
            x = pair.context
            memory = [codes[u] for u in x]
            for target, label in ((pair.pos_target, True), (pair.neg_target, False)):
                contributions = []
                for word in x:
                    query = WORDS[(-word-target) % 4096]
                    contributions.append(fsum(exp(8*(float(step)*sum(a*v for a, v in zip(query, key))
                                                          + float(intercept))) for key in memory))
                small, full = fsum(contributions[:4]), fsum(contributions)
                assert min(abs(small-1), abs(full-1)) > 1e-5
                correct[0] += (small > 1) == label
                correct[1] += (full > 1) == label
        return f"{correct[0]/1024:.4f}/{correct[1]/1024:.4f}"
    return " ".join(accuracy(data[s]) for s in range(2002, 2006))


def report():
    data = {}
    regenerate(splits=data)
    out = ["Worst single-key scores with unchanged learned intercept, before gain 8.",
           "Wrong+ counts keys with at least one nonmatching query scoring >= 0.",
           "Last columns give eight-read/full balanced accuracy on the four splits.",
           "seed storage  min match  max miss  wrong+  same          long          longer        repeated"]
    examples = []
    for model in json.loads((ROOT/"weights.json").read_text()):
        raw, den, peak, b = make_keys(model)
        for fmt in ("fp32", "fp16", "int8", "int4", "int3", "int2"):
            codes, scale = store(raw, den, peak, fmt)
            low, high, bad, y = certify(codes, scale, b)
            if fmt in ("int3", "int2"):
                assert low > 0 and high > 0
                examples.append(f"{model['seed']} {fmt} "+negative_witness(y, codes, scale, b))
                rates = empirical(codes, scale, b, data)
            else:
                assert low > 2 and high < -2 and Fraction(8, 3)**16 > 4*1023**2
                # A strict bound gives exact ideal decisions. First-four
                # coverage fully determines the capped score on every split.
                checked = []
                for seed in range(2002, 2002+len(SPLITS)):
                    hits = sum(any(v in p.pos_witness for v in p.context[:4]) for p in data[seed].pairs)
                    checked.append(f"{(hits+512)/1024:.4f}/1.0000")
                rates = " ".join(checked)
            out.append(f"{model['seed']:4} {fmt:7} {float(low):10.5f} {float(high):9.5f} "
                       f"{bad:7}  {rates}")
    out += ["FP32 through INT4 rates follow from the exact bound. INT3 and INT2 use numerical scans.",
            "Explicit negative examples for the unchanged intercept (see negative_witness).", *examples]
    return "\n".join(out)+"\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        assert report() == (ROOT/"key_precision.txt").read_text()
        print("PASS: quantized key certificates and low-precision counterexamples")
    else:
        print(report(), end="")
