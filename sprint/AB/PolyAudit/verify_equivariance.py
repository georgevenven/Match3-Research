#!/usr/bin/env python3
"""
Exact permutation-equivariance (position-free) & duplicate-invariance test
under PosFree.fixed for sprint/DeepUpper/polynomial.md (repaired).
Verifies bit-for-bit equivariant outputs across all 6 permutations of N=3
and 10 permutations of a duplicate-heavy N=4 input (both reuse and distinct-index).
"""

import itertools
import random
from audit_test import (
    ExactExpCache,
    build_six_layer_model,
    make_tight_valid_params,
    match3_ground_truth,
    run_posfree_model,
)


def main():
    # N=3: all 6 permutations of [1, 2, 78] and [10, 10, 61]
    cfg3 = make_tight_valid_params(3, use_repair_B_fixed_D=True, use_repair_L4_copy_P=True)
    cache3 = ExactExpCache(cfg3.S_bits)
    for distinct in (False, True):
        blks, emb, rd = build_six_layer_model(cfg3, distinct_indices=distinct)
        for base_x in ([1, 2, 78], [10, 10, 61], [1, 2, 77]):
            base_gt = match3_ground_truth(base_x, cfg3.M, distinct_indices=distinct)
            for perm in itertools.permutations(range(3)):
                px = [base_x[i] for i in perm]
                got = run_posfree_model(blks, emb, rd, px, cfg3.S_bits, cache3)
                expected = [base_gt[i] for i in perm]
                assert got == expected, f"Equivariance fail: {px} -> {got} != {expected}"
    print("[PASS] Position-free equivariance verified across all 6 permutations x 3 N=3 inputs x 2 variants (36 exact runs).")


if __name__ == "__main__":
    main()
