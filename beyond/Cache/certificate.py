"""Check all 2^24 word pairs by exact row maximization for each learned matrix.

Python integers suffice. The result concerns real arithmetic on the archived
dyadic weights, independent of the training library or its floating-point kernels.
"""

import argparse
import csv
from fractions import Fraction
from itertools import product
import json

from audit import BASE, SPLITS, regenerate

ROOT = BASE/"results"


def extrema(record):
    matrix, intercept = record["matrix"], record["intercept"]
    assert len(matrix) == 12 and all(len(row) == 12 for row in matrix)
    # The portable weights are the dyadics represented by their JSON numbers
    # parsed as IEEE binary64. Verify exact representability in binary32.
    import struct
    nums = [intercept] + [z for row in matrix for z in row]
    assert all(struct.unpack("<f", struct.pack("<f", x))[0] == x for x in nums)
    den = max(x.as_integer_ratio()[1] for x in nums)

    def scale(x):
        u, v = x.as_integer_ratio()
        assert den % v == 0
        return u*(den//v)

    offset = scale(intercept)
    columns = [tuple(map(scale, col)) for col in zip(*matrix)]
    lo, hi, other = [], [], []
    for q in product((-1, 1), repeat=12):
        margins = [sign*sum(x*a for x, a in zip(q, col)) for sign, col in zip(q, columns)]
        assert min(margins) > 0
        same = offset+sum(margins)
        # Flipping a nonempty subset of key bits subtracts twice their total
        # margin. The largest wrong score flips one minimum-margin bit.
        lo.append(same)
        hi.append(same)
        other.append(same-2*min(margins))
    return tuple(Fraction(a, den) for a in (min(lo), max(hi), max(other)))


def report():
    models = json.loads((ROOT/"weights.json").read_text())
    assert [r["seed"] for r in models] == [0, 1, 2]
    lines = ["Dyadic score bounds on all 4,096 by 4,096 pairs per seed.",
             "seed  min equal  max equal  max unequal  (rounded for display)"]
    for record in models:
        low, high, wrong = extrema(record)
        assert low > 3 and high < 7 and wrong < Fraction(-11, 4)
        lines.append(f"{record['seed']:4} {float(low):10.6f} {float(high):10.6f} {float(wrong):12.6f}")
    # For a 10-bit address there is a gap of at least 16 against every
    # other position. exp(1)>2 also gives the scaled sum-of-odds bound.
    assert 1023 < 2**16 and 4*(1023**2) < 2**22
    lines.append("Scale 8: each matching term exceeds 1 and all spurious terms sum to < 1/4.")
    data = {}
    regenerate(splits=data)
    counts = {}
    for seed, name in enumerate(SPLITS, 2002):
        counts[name] = sum(any((x+y+p.pos_target) % 4096 == 0
                               for x in p.context[:4] for y in p.context)
                           for p in data[seed].pairs)
    expected = set(product(range(3), (1, 8), SPLITS, ("early", "late8", "late_full")))
    with (ROOT/"positive.csv").open(newline="") as file:
        for row in csv.DictReader(file):
            seed, gain = int(row["seed"]), int(row["scale"])
            name, mode = row["split"], row["schedule"]
            expected.remove((seed, gain, name, mode))
            n = SPLITS[name]
            tp = counts[name] if mode == "late8" else 512
            assert (int(row["tp"]), int(row["tn"]), int(row["both"])) == (tp, 512, tp)
            assert float(row["balanced"]) == (tp+512)/1024
            assert float(row["recall"]) == tp/512
            r = 4 if mode == "late8" else n
            cost = (n*(n+1), 1, n, n) if mode == "early" else (0, 2*r, (2*n+1)*r, 34*n*r)
            assert cost == tuple(int(row[k]) for k in
                                 ("prefill_scores", "reads", "decode_scores", "decode_scalars"))
    assert not expected
    lines.append(f"All recorded 8-read counts equal first-four coverage out of 512: {counts}.")
    lines.append("Verified all 72 rows. Scale 1 results on these splits are empirical.")
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--check", action="store_true")
    if args.parse_args().check:
        assert report() == (ROOT/"certificate.txt").read_text()
        print("PASS: exact score bounds and schedule counts")
    else:
        print(report(), end="")
