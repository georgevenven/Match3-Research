"""Counterfactual test sets with a common twelve-symbol support and two targets."""

from collections import Counter
import hashlib
from itertools import combinations
import random

from CacheControl.dataset import BenchmarkConfig, generate_matched_split

POPULATION = 512
MODULUS = 4096
VIEWS = {
    "source": (12, 1),
    "extra24": (24, 1), "extra48": (48, 1), "extra96": (96, 1),
    "background": (24, 1), "uniform": (24, 4), "witness": (24, 9),
}


def generate_views(excluded=None):
    seen = set() if excluded is None else excluded.copy()
    cfg = BenchmarkConfig(n=12, num_pairs=POPULATION, grid_bits=12,
                          seed=2006, duplicates="distinct")
    source = generate_matched_split(cfg, forbidden_contexts=seen)
    output = {k: [] for k in VIEWS}
    rng = random.Random(6324)
    order = random.Random(6325)
    for example in source.pairs:
        values = list(example.context)
        positive, negative = example.pos_target, example.neg_target
        targets = (positive, negative)
        witnesses = set(example.pos_witness)
        assert len(witnesses) == 2 and len(set(values)) == 12
        output["source"].append((tuple(values), *targets))

        # Only add new values if they cannot change either answer or introduce
        # a self-complement shortcut. Each longer view extends its predecessor.
        extended = values.copy()
        for size in (24, 48, 96):
            while len(extended) < size:
                candidate = rng.randrange(MODULUS)
                # Preserve the two target-membership indicators of the
                # matched base pair, including membership after negation.
                if candidate in extended or any(candidate in (t, -t % MODULUS) for t in targets):
                    continue
                if any((-candidate-t) % MODULUS in extended or
                       (2*candidate+t) % MODULUS == 0 for t in targets):
                    continue
                extended.append(candidate)
            shuffled = extended.copy()
            order.shuffle(shuffled)
            output[f"extra{size}"].append((tuple(shuffled), *targets))

        # Two views have identical multiplicity profiles. Transfer two of the
        # triple counts from background values to the two witness values.
        others = [x for x in values if x not in witnesses]
        rng.shuffle(others)
        for name, repeats in (("background", others[:6]*2),
                              ("uniform", values),
                              ("witness", (others[:4]+sorted(witnesses))*2)):
            x = values+repeats
            rng.shuffle(x)
            output[name].append((tuple(x), *targets))
    for name, rows in output.items():
        expected_n, pos_count = VIEWS[name]
        assert len(rows) == POPULATION
        for context, pos, neg in rows:
            assert len(context) == expected_n and pos % 4 == neg % 4
            for sign in (-1, 1):
                assert (sign*pos % MODULUS in context) == (sign*neg % MODULUS in context)
            if name != "source":
                key = tuple(sorted(context))
                assert key not in seen
                seen.add(key)
            if name in {"background", "witness"}:
                assert sorted(Counter(context).values()) == [1]*6 + [3]*6
            for target, count in ((pos, pos_count), (neg, 0)):
                assert all((2*x+target) % MODULUS != 0 for x in context)
                assert sum((x+y+target) % MODULUS == 0
                           for x, y in combinations(context, 2)) == count
    for family in zip(*output.values()):
        assert len({r[1:] for r in family}) == 1
        a, b, c, d, *others = (set(r[0]) for r in family)
        assert a < b < c < d
        assert all(group == a for group in others)
    return output


def digest(rows):
    return hashlib.sha256(repr(rows).encode("ascii")).hexdigest()


if __name__ == "__main__":
    for name, population in generate_views().items():
        print(name, *VIEWS[name], digest(population))
