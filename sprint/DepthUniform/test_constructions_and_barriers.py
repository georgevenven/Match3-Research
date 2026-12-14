#!/usr/bin/env python3
"""
Independent tests for constructions and structural barriers on repeated symbols:
1. 1-layer super-linear precision solver (Lindemann-Weierstrass injectivity of f(1) on
   repeated symbols with r=1, d=1, B=1, w_i=1, v_i in {0,1}): shows output precision P'
   must appear polynomially in any lower bound.
2. 2-layer exact Non-Disjointness / Match3 mod N^4 solver on repeated symbols using
   d=2 / quadratic curve 2*q*k - k^2 with spread B = O(n^2 log N) and r=1 read per layer:
   shows spread control is necessary for d >= 2 even with arbitrary repeated symbols.
3. Exact algorithmic verification of the 8-line GPW Density Restoration Lemma on concrete
   distributions with deficiency k.
4. Adversarial Layer-2 Multiplicity-Cancellation Construction: leaked coordinates J cancel
   m_i via v_i = c_i / m_i while fresh coordinates outside J are silenced via v_j = y_0 = 0,
   realizing |J|-1 exact zeros per read independently of all fresh multiplicities m_{not in J}.
"""

import math
import random
from decimal import Decimal, getcontext
from itertools import combinations

getcontext().prec = 80


def test_1layer_high_precision_injectivity():
    """
    With r=1, d=1, B=1, w_i=1, k_i = -i/N, v_i = X_i in {0, 1} and repeated symbols m_i in {1, 2},
    check that the single scalar f(1) = sum m_i X_i e^{-i/N} / sum m_i e^{-i/N} uniquely
    identifies X across all 2^n strings X in {0,1}^n (fixed m) and measure required precision.
    """
    print("--- Construction 1: 1-layer high-precision injectivity (r=1, d=1, B=1, repeated symbols) ---")
    n = 8
    N = 32
    rng = random.Random(7)
    m = [rng.choice([1, 2]) for _ in range(n)]
    m_fill = N - sum(m)
    weights = [Decimal(m[i]) * (-Decimal(i) / Decimal(N)).exp() for i in range(n)]
    Z = sum(weights) + Decimal(m_fill) * Decimal(-1).exp()

    vals = []
    for mask in range(1 << n):
        num = sum(weights[i] for i in range(n) if (mask >> i) & 1)
        vals.append((num / Z, mask))
    vals.sort(key=lambda x: x[0])
    min_gap = min(vals[i + 1][0] - vals[i][0] for i in range(len(vals) - 1))
    bits_needed = -float(min_gap.ln() / Decimal(2).ln())
    print(f"  n = {n}, N = {N}, m = {m}: all 2^{n} = {1<<n} values of f(1) are DISTINCT!")
    print(f"  min gap = {float(min_gap):.3e} (~ {bits_needed:.1f} bits of output precision to decode all of X in 1 layer)")
    assert min_gap > 0
    print("[PASS] 1-layer injectivity verified: unbounded output precision solves Match3 in D=1, r=1, B=1.\n")


def test_2layer_quadratic_spread_solver():
    """
    Explicit 2-layer position-free transformer with r=1 scalar read per layer, quadratic
    score p_i(x) = -gamma * (x - k_i)^2 (equivalent up to receiver-only shift to 2*gamma*x*k_i - gamma*k_i^2,
    which is a d=2 dot product with spread B = O(n^2 log N)), solving Match3 mod N^4
    Non-Disjointness with 100% accuracy under arbitrary repeated symbols m_i in {1, ..., b}!
    """
    print("--- Construction 2: 2-layer d=2 / quadratic-curve Match3 solver on repeated symbols ---")
    N = 65  # odd N >= 16
    n = N // 8  # n = 8
    K = 4 * N * N
    M = N ** 4
    gamma = 2.0 * math.log(4 * N)  # ensures exp(-gamma) <= 1/(16 N^2)

    rng = random.Random(12345)
    for trial in range(50):
        X = [rng.choice([0, 1]) for _ in range(n)]
        Y = [rng.choice([0, 1]) for _ in range(n)]
        if trial % 2 == 0:
            # Force disjoint on half the trials
            Y = [0 if X[i] == 1 else rng.choice([0, 1]) for i in range(n)]
        expected = any(X[i] == 1 and Y[i] == 1 for i in range(n))

        # Build Match3 mod N^4 input with random multiplicities m_i in {1, 2}
        # Alice slots: K + i (X_i=1) or 7K + i (X_i=0)
        # Bob slots:   3K + n - 1 - j (Y_j=1) or 10K + n - 1 - j (Y_j=0)
        # Target:      (-4K - n + 1) mod M
        # Filler:      16K mod M
        symbols = []
        mults = []
        for i in range(n):
            symbols.append((K + i if X[i] == 1 else 7 * K + i) % M)
            mults.append(rng.choice([1, 2]))
        for j in range(n):
            symbols.append((3 * K + n - 1 - j if Y[j] == 1 else 10 * K + n - 1 - j) % M)
            mults.append(rng.choice([1, 2]))
        target_sym = (-4 * K - n + 1) % M
        symbols.append(target_sym)
        mults.append(rng.choice([1, 2]))
        filler_sym = (16 * K) % M
        m_fill = N - sum(mults)
        assert m_fill >= 1
        symbols.append(filler_sym)
        mults.append(m_fill)
        assert sum(mults) == N

        # Layer 1 (position-free, r=1 read, score -gamma*(q - k)^2):
        # Each symbol decodes its own tag locally:
        # - Bob's slot j (tag 3 or 10) sets key k = j, value v = 1 if tag==3 (Y_j=1) else 0
        # - Alice's slot i (tag 1 or 7) sets key k = -100 (isolated), query q = i
        # - Target & filler set key k = -100, value v = 0
        def decode_sym(s):
            if s == target_sym:
                return ("T", 0)
            if s == filler_sym:
                return ("F", 0)
            # Check Alice / Bob tags
            if K <= s < K + n:
                return ("A1", s - K)
            if 7 * K <= s < 7 * K + n:
                return ("A0", s - 7 * K)
            if 3 * K <= s < 3 * K + n:
                return ("B1", n - 1 - (s - 3 * K))
            if 10 * K <= s < 10 * K + n:
                return ("B0", n - 1 - (s - 10 * K))
            raise ValueError(f"Unknown symbol {s}")

        keys1 = []
        vals1 = []
        for s in symbols:
            kind, idx = decode_sym(s)
            if kind == "B1":
                keys1.append(float(idx))
                vals1.append(1.0)
            elif kind == "B0":
                keys1.append(float(idx))
                vals1.append(0.0)
            else:
                keys1.append(-100.0)
                vals1.append(0.0)

        # Layer 1 outputs at each symbol (threshold at 0.5):
        states1 = []
        for s in symbols:
            kind, idx = decode_sym(s)
            if kind in ("A1", "A0"):
                q = float(idx)
                scores = [-gamma * (q - k) ** 2 for k in keys1]
                mx = max(scores)
                ws = [mults[r] * math.exp(sc - mx) for r, sc in enumerate(scores)]
                mean1 = sum(w * v for w, v in zip(ws, vals1)) / sum(ws)
                y_hat = 1 if mean1 >= 0.5 else 0
                match_i = 1 if (kind == "A1" and y_hat == 1) else 0
                states1.append((kind, match_i))
            else:
                states1.append((kind, 0))

        # Layer 2 (unweighted average, score = 0): target reads average of match_i, cut at 1/(2N)
        num2 = sum(mults[r] * states1[r][1] for r in range(len(symbols)))
        den2 = sum(mults)
        mean2 = num2 / den2
        pred = (mean2 >= 1.0 / (2 * N))
        assert pred == expected, f"Mismatch on trial {trial}: pred={pred}, expected={expected}"

    print(f"  N = {N}, n = {n}: 50/50 trials (with random m_i in {{1,2}}) solved EXACTLY in D=2, r=1, d=2!")
    print("[PASS] 2-layer d=2 large-spread construction verified on Match3 mod N^4 with repeated symbols.\n")


def test_gpw_density_restoration():
    """
    Exact algorithmic verification of the 8-line GPW Density Restoration Lemma:
    Given any set X subset {0,1}^S of size >= 2^{S - k} (deficiency <= k), eps in (0, 1), delta > 0,
    repeatedly extract (J, alpha) maximizing Phi(J, alpha) = mu(J, alpha) * 2^{-eps*|J|}
    while |X_rem| > delta * 2^{S - k}.
    Verify: (1) |J| < (k + log2(1/delta)) / eps, (2) remaining bad fraction <= delta,
            (3) every extracted slice X_{J, alpha} is (1 - eps)-dense on ALL subsets T subset [S]\\J!
    """
    print("--- Verification 3: Exact 8-line GPW Density Restoration Lemma ---")
    S = 8
    eps = 0.5
    delta = 0.125  # 2^{-3}
    rng = random.Random(99)

    # Construct a highly structured non-product set X of size 2^{S - k} (k = 3, |X| = 32):
    # Mix two different correlated subcubes so simple coordinate conditioning wouldn't suffice!
    X = set()
    # Component 1: x_0 = x_1 = 0, x_2 = x_3 (16 elements, strong correlation on {0,1,2,3})
    for x in range(1 << S):
        b = [(x >> i) & 1 for i in range(S)]
        if b[0] == 0 and b[1] == 0 and b[2] == b[3] and b[4] == 1:
            X.add(x)
    # Component 2: x_5 = x_6 = x_7 = 1, x_0 = 1 (16 elements, correlation on {0,5,6,7})
    for x in range(1 << S):
        b = [(x >> i) & 1 for i in range(S)]
        if b[0] == 1 and b[5] == 1 and b[6] == 1 and b[7] == 1:
            X.add(x)
    # Total |X| = 32 = 2^{8 - 3}, so k = 3
    k = S - math.log2(len(X))
    orig_size = len(X)
    max_J_bound = (k + math.log2(1.0 / delta)) / eps

    X_rem = set(X)
    slices = []
    # Precompute all subsets J of [S]
    all_subsets = []
    for sz in range(S + 1):
        for comb in combinations(range(S), sz):
            all_subsets.append(comb)

    while len(X_rem) > delta * orig_size:
        best_phi = -1.0
        best_J = None
        best_alpha = None
        best_slice = None
        for J in all_subsets:
            # Group elements of X_rem by projection onto J
            buckets = {}
            for x in X_rem:
                proj = tuple((x >> i) & 1 for i in J)
                buckets.setdefault(proj, []).append(x)
            for alpha, elems in buckets.items():
                mu = len(elems) / (1 << (S - len(J)))
                phi = mu * (2.0 ** (-eps * len(J)))
                if phi > best_phi:
                    best_phi = phi
                    best_J = J
                    best_alpha = alpha
                    best_slice = elems
        slices.append((best_J, best_alpha, list(best_slice)))
        X_rem.difference_update(best_slice)

    # Verify all 3 guarantees of GPW Density Restoration!
    bad_frac = len(X_rem) / orig_size
    assert bad_frac <= delta + 1e-12
    for J, alpha, elems in slices:
        assert len(J) < max_J_bound + 1e-12, f"|J|={len(J)} exceeded bound {max_J_bound}"
        rem_coords = [i for i in range(S) if i not in J]
        # Check (1 - eps)-density on EVERY nonempty subset T of rem_coords!
        for sz in range(1, len(rem_coords) + 1):
            for T in combinations(rem_coords, sz):
                counts = {}
                for x in elems:
                    proj = tuple((x >> i) & 1 for i in T)
                    counts[proj] = counts.get(proj, 0) + 1
                max_prob = max(counts.values()) / len(elems)
                assert max_prob <= (2.0 ** (-(1.0 - eps) * sz)) + 1e-12, (
                    f"Density violated on T={T}: max_prob={max_prob} > 2^{-(1-eps)*sz}"
                )

    print(f"  S = {S}, |X| = {orig_size} (k = {k:.1f}), eps = {eps}, delta = {delta}")
    print(f"  Extracted {len(slices)} slices, bad mass = {bad_frac:.4f} <= {delta}, "
          f"max |J| = {max(len(s[0]) for s in slices)} < {max_J_bound:.1f}")
    print("  ALL slices exhaustively verified (1 - eps)-dense on EVERY subset T subset [S]\\J!")
    print("[PASS] GPW Density Restoration Lemma verified exactly.\n")


def test_adversarial_multiplicity_cancellation():
    """
    Adversarial Layer-2 Multiplicity-Cancellation Construction:
    Suppose |J| = 6 leaked multiplicities m_0, ..., m_5 in {1, 2} are known to all rows,
    while 20 fresh symbols have arbitrary unknown multiplicities m_6, ..., m_{25} in {1, 2}.
    By setting v_i = c_i / m_i for i in J and v_j = y_0 = 0 for all fresh j not in J,
    F(t) = T(t) - 0 * Z(t) = sum_{i in J} c_i e^{k_i t} is COMPLETELY INDEPENDENT of all
    fresh multiplicities m_{not in J}, and realizes |J| - 1 = 5 exact real zeros on [1, 2]!
    """
    print("--- Barrier 4: Adversarial Layer-2 Multiplicity-Cancellation (silencing fresh entropy) ---")
    J_size = 6
    fresh_size = 20
    rng = random.Random(2026)

    # Pick |J| keys k_i = -i (i = 0..5) and target zeros z_1..z_5 in (1, 2)
    # In variable u = e^{-t}, F(t) = sum_{i=0}^{5} c_i u^i = prod_{r=1}^5 (u - e^{-z_r})!
    zeros_t = [Decimal(11 + 2 * r) / Decimal(10) for r in range(5)]  # 1.1, 1.3, 1.5, 1.7, 1.9
    roots_u = [(-z).exp() for z in zeros_t]
    # Expand polynomial prod (u - r)
    poly = [Decimal(1)]
    for r in roots_u:
        new_poly = [Decimal(0)] * (len(poly) + 1)
        for deg, coef in enumerate(poly):
            new_poly[deg] -= coef * r
            new_poly[deg + 1] += coef
        poly = new_poly
    c_target = poly  # length 6

    m_J = [rng.choice([1, 2]) for _ in range(J_size)]
    # Leaked senders cancel m_i via v_i = c_i / m_i!
    v_J = [c_target[i] / Decimal(m_J[i]) for i in range(J_size)]

    # Test across 10 completely different random fresh multiplicity vectors m_fresh!
    pts = [Decimal(10 + 2 * r) / Decimal(10) for r in range(6)]  # 1.0, 1.2, 1.4, 1.6, 1.8, 2.0
    for trial in range(10):
        m_fresh = [rng.choice([1, 2]) for _ in range(fresh_size)]
        # Fresh senders set v_j = 0 (matching cut theta = 0)!
        vals = []
        for t in pts:
            num = sum(Decimal(m_J[i]) * v_J[i] * (-Decimal(i) * t).exp() for i in range(J_size))
            # Fresh contribution to num is identically 0!
            den = (
                sum(Decimal(m_J[i]) * (-Decimal(i) * t).exp() for i in range(J_size))
                + sum(Decimal(m_fresh[j]) * (-Decimal(j + 1) * t / Decimal(fresh_size)).exp() for j in range(fresh_size))
            )
            vals.append(num / den)
        sign_changes = sum(1 for a, b in zip(vals, vals[1:]) if a * b < 0)
        assert sign_changes == J_size - 1
    print(f"  |J| = {J_size}, fresh symbols = {fresh_size}: across all 10 fresh m vectors,")
    print(f"  F(t) = T(t) - 0*Z(t) has EXACTLY {J_size - 1} real zeros on [1, 2] — 100% invariant to m_fresh!")
    print("[PASS] Multiplicity-cancellation barrier verified.\n")


if __name__ == "__main__":
    test_1layer_high_precision_injectivity()
    test_2layer_quadratic_spread_solver()
    test_gpw_density_restoration()
    test_adversarial_multiplicity_cancellation()
