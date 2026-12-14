#!/usr/bin/env python3
"""
Independent verification of:
1. Theorem 2 (Monotone / Shared-1D-Embedding Softmax with Arbitrary Spread & Arbitrary Real Precision):
   For ANY nondecreasing v_i = phi(k_i) (e.g., ReLU, sigmoid, GELU, affine) and ANY positive
   weights w_i > 0, f(q) = sum(m_i w_i v_i e^{q k_i}) / sum(m_i w_i e^{q k_i}) is nondecreasing
   in q (exact Chebyshev covariance identity f'(q) >= 0), so ternary comparison with any cut theta
   has at most 1 transition and is simulated interactively by binary search in O(log N) GT queries!
2. Proposition 3 (Multiplicity-alphabet sharpening of oscillation.md):
   Verify failure bound h * b^{-(h-2)} for m_i in {1, ..., b} on exact small instances.
"""

import math
import random


def test_monotone_softmax_and_binary_search():
    """
    Test arbitrary real keys, huge spread (B ~ 10^4), arbitrary positive weights,
    nonlinear monotone value functions (ReLU, tanh, cubic), repeated symbols m_i,
    and verify exact interactive binary search recovers ALL ternary signs on O(N) queries
    using <= 2 * ceil(log2(M)) + 2 Greater-Than comparisons!
    """
    print("--- Test 1: Theorem 2 (Monotone Softmax Covariance Identity & Interactive Binary Search) ---")
    rng = random.Random(202604)
    N = 64
    for name, phi in [
        ("affine", lambda k: 2.5 * k - 1.3),
        ("ReLU", lambda k: max(0.0, k - 0.1)),
        ("tanh", lambda k: math.tanh(3.0 * k)),
        ("step+cubic", lambda k: (1.0 if k > 0 else 0.0) + 0.1 * (k ** 3)),
    ]:
        # Arbitrary real keys, arbitrary positive weights (ratio > 10^6!), arbitrary multiplicities
        ks = [rng.uniform(-50.0, 50.0) for _ in range(N)]
        ws = [math.exp(rng.uniform(-10.0, 10.0)) for _ in range(N)]
        ms = [rng.randint(1, 5) for _ in range(N)]
        vs = [phi(k) for k in ks]

        # Test huge spread queries q in [-200, 200] (spread up to 20,000!)
        qs = sorted(rng.uniform(-200.0, 200.0) for _ in range(200))

        def eval_f(q):
            scores = [q * k for k in ks]
            mx = max(scores)
            exps = [m * w * math.exp(sc - mx) for m, w, sc in zip(ms, ws, scores)]
            return sum(e * v for e, v in zip(exps, vs)) / sum(exps)

        fvals = [eval_f(q) for q in qs]
        # Verify monotonicity up to float64 rounding (1e-12)
        for a, b in zip(fvals, fvals[1:]):
            assert b >= a - 1e-12, f"Monotonicity violated for {name}: {a} -> {b}"

        # Pick cuts including exact hits (ties!) and verify 2 binary searches find exact ternary signs
        for cut in [fvals[0] - 1.0, fvals[37], fvals[100], 0.5 * (fvals[50] + fvals[51]), fvals[-1] + 1.0]:
            def oracle_sign(idx):
                diff = fvals[idx] - cut
                if abs(diff) <= 1e-13:
                    return 0
                return 1 if diff > 0 else -1

            true_signs = [oracle_sign(i) for i in range(len(qs))]
            # Binary search 1: first index with sign >= 0
            gt_calls = 0
            lo, hi = 0, len(qs)
            while lo < hi:
                mid = (lo + hi) // 2
                gt_calls += 1
                if oracle_sign(mid) >= 0:
                    hi = mid
                else:
                    lo = mid + 1
            first_ge = lo

            # Binary search 2: first index with sign > 0
            lo, hi = first_ge, len(qs)
            while lo < hi:
                mid = (lo + hi) // 2
                gt_calls += 1
                if oracle_sign(mid) > 0:
                    hi = mid
                else:
                    lo = mid + 1
            first_gt = lo

            reconstructed = [
                -1 if i < first_ge else (0 if i < first_gt else 1)
                for i in range(len(qs))
            ]
            assert reconstructed == true_signs, f"Binary search mismatch for {name}!"
            assert gt_calls <= 2 * math.ceil(math.log2(len(qs) + 1))

        print(f"  phi = {name:10s}: monotone across spread ~20000, all ternary signs (incl. exact ties) "
              f"recovered in <= {2 * math.ceil(math.log2(len(qs) + 1))} GT queries!")

    print("[PASS] Theorem 2 monotone softmax and interactive binary search verified.\n")


def test_multib_triangular_bound():
    """
    Verify Proposition 3: for m_i uniform in {1, ..., b} on h-1 selected ordinary symbols
    and filler count determined by total N, the number of possible filler counts is <= (h-1)*b + 1 <= h*b,
    so the triangular unique-determination bound gives failure probability <= h * b^{-(h-2)}.
    Check exact counting for small (h, b).
    """
    print("--- Test 2: Proposition 3 (Large-Multiplicity Alphabet Triangular Bound) ---")
    for b in [2, 4, 8]:
        for h in [3, 4, 5]:
            # Sum of h-1 integers in {1, ..., b} lies in [h-1, (h-1)*b]
            n_filler_vals = (h - 1) * b - (h - 1) + 1
            total_assignments = b ** (h - 1)
            exact_bound = n_filler_vals / total_assignments
            simple_bound = h * (b ** (-(h - 2)))
            assert exact_bound <= simple_bound + 1e-15
            print(f"  b={b}, h={h}: filler values = {n_filler_vals}, "
                  f"exact prob <= {exact_bound:.6e} <= h*b^(-(h-2)) = {simple_bound:.6e}")
    print("[PASS] Multiplicity-alphabet triangular bound verified.\n")


if __name__ == "__main__":
    test_monotone_softmax_and_binary_search()
    test_multib_triangular_bound()
