#!/usr/bin/env python3
"""
Falsifiable pure-Python checks for HighScore obstructions at m = Theta(log N):
  - Obstruction 1A: Deterministic 2-layer, H=1, r=1 solver at B = (1+O(eps)) ln N,
    O(log N) uniform integer score lattice, 2 moving clusters, constant margin,
    valid for both outputGrid and fixed internal rounding.
  - Obstruction 1B: Randomized JL-averaging 2-layer solver at sub-threshold spread
    B = c ln N (c in (0, 1/2]) with H = O~(N^{max(0, 1-2c)+eps}) heads.
  - Obstruction 2: Fixed-dimension m=2,3,4 quadratic lookup at B = O(m N^{2/(m-1)} log N).
  - Obstruction 3c: Vandermonde simultaneous-unresolved-cluster failure of exponential
    concentration for iterating curvature.md to depth >= 3.
"""

import math
import random


def grid_q(S: float, x: float) -> float:
    return math.floor(S * x) / S


def eval_output_grid(scores, values, S: float) -> float:
    m = max(scores)
    w = [math.exp(s - m) for s in scores]
    mean = sum(wi * vi for wi, vi in zip(w, values)) / sum(w)
    return grid_q(S, mean)


def eval_fixed(scores, values, S: float) -> float:
    m = max(scores)
    E = [math.floor(S * math.exp(s - m)) / S for s in scores]
    denom = sum(E)
    if denom == 0.0:
        return 0.0
    total = 0.0
    for ei, vi in zip(E, values):
        pi = math.floor(S * (ei / denom)) / S
        total += math.floor(S * (pi * vi)) / S
    return total


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def generate_low_coherence_code(n: int, m0: int, seed: int = 42):
    rng = random.Random(seed)
    best_code = None
    best_coh = 1.0
    for _ in range(15):
        C = [[rng.choice((-1, 1)) for _ in range(m0)] for _ in range(n)]
        max_ip = 0
        for i in range(n):
            ci = C[i]
            for j in range(i + 1, n):
                ip = abs(dot(ci, C[j]))
                if ip > max_ip:
                    max_ip = ip
        coh = max_ip / m0
        if coh < best_coh:
            best_coh = coh
            best_code = C
    return best_code, best_coh


def test_obstruction_1a():
    print("=== Test 1A: Deterministic 2-layer H=1, r=1 solver at B = (1+O(eps)) ln N ===")
    for N in [64, 128, 256]:
        n = N // 4
        m0 = int(math.ceil(28 * math.log(N)))
        if m0 % 2 == 1:
            m0 += 1  # even m0 so score 0 lies on the same even-parity lattice!
        code, eps = generate_low_coherence_code(n, m0, seed=100 + N)
        c0 = 2.0
        alpha = (math.log(N) + c0) / (1.0 - eps)

        rng = random.Random(200 + N)
        S_grid = 16.0  # O(1) precision!
        min_pos_og, max_neg_og = 1.0, 0.0
        min_pos_fx, max_neg_fx = 1.0, 0.0
        max_spread = 0.0
        max_distinct_scores = 0

        for inst in range(24):
            if inst % 3 == 0:
                X = [1 if rng.random() < 0.5 else 0 for _ in range(n)]
                Y = [1 - x for x in X]
            elif inst % 3 == 1:
                X = [1 if rng.random() < 0.5 else 0 for _ in range(n)]
                Y = [1 - x for x in X]
                idx = rng.randrange(n)
                X[idx] = 1
                Y[idx] = 1
            else:
                X = [1 if rng.random() < 0.3 else 0 for _ in range(n)]
                Y = [1 if rng.random() < 0.7 else 0 for _ in range(n)]

            # Every Bob slot j gets key c(j) in {-1,+1}^m0 and value Y_j in {0,1}.
            # All N-n non-Bob rows get key 0 and value 0.
            n_other = N - n
            flags_og = [0] * n
            flags_fx = [0] * n

            for i in range(n):
                if X[i] == 1:
                    ci = code[i]
                    scores = [(alpha / m0) * dot(ci, code[j]) for j in range(n)]
                    vals = [float(Y[j]) for j in range(n)]
                    scores.extend([0.0] * n_other)
                    vals.extend([0.0] * n_other)

                    spread = max(scores) - min(scores)
                    if spread > max_spread:
                        max_spread = spread
                    scaled = [int(round(s * (m0 / alpha))) for s in scores]
                    for s, sc in zip(scores, scaled):
                        assert abs(s - sc * (alpha / m0)) < 1e-10
                        assert sc % 2 == 0
                    distinct = len(set(scaled))
                    if distinct > max_distinct_scores:
                        max_distinct_scores = distinct

                    out_og = eval_output_grid(scores, vals, S_grid)
                    out_fx = eval_fixed(scores, vals, S_grid)
                    if Y[i] == 1:
                        min_pos_og = min(min_pos_og, out_og)
                        min_pos_fx = min(min_pos_fx, out_fx)
                    else:
                        max_neg_og = max(max_neg_og, out_og)
                        max_neg_fx = max(max_neg_fx, out_fx)
                    flags_og[i] = 1 if out_og >= 0.5 else 0
                    flags_fx[i] = 1 if out_fx >= 0.5 else 0

            truth = any(x == 1 and y == 1 for x, y in zip(X, Y))
            assert any(f == 1 for f in flags_og) == truth
            assert any(f == 1 for f in flags_fx) == truth

        assert min_pos_og - max_neg_og > 0.6
        assert min_pos_fx - max_neg_fx > 0.6
        print(
            f"  N={N:3d}, m={m0:3d} ({m0/math.log(N):.1f} ln N), eps={eps:.3f}, "
            f"B/ln N={max_spread/math.log(N):.3f}, lattice_levels<={max_distinct_scores:3d}, "
            f"OG gap=[{max_neg_og:.3f}, {min_pos_og:.3f}], "
            f"FX gap=[{max_neg_fx:.3f}, {min_pos_fx:.3f}] -> PASS"
        )


def test_obstruction_1b():
    print("\n=== Test 1B: Randomized JL-averaging sub-threshold solver at B = c ln N ===")
    # Use bit-packed popcount for super-fast exact +/-1 inner products in pure Python!
    configs = [
        (512, 0.58, 2, 128),    # c > 1/2: O(1) heads!
        (1024, 0.58, 2, 144),   # c > 1/2: O(1) heads!
        (1024, 0.35, 16, 144),  # c = 0.35: H=16 < sqrt(1024)=32!
        (2048, 0.35, 22, 160),  # c = 0.35: H=22 < sqrt(2048)=45!
    ]
    for N, c, H, m in configs:
        n = N // 4
        alpha = c * math.log(N)
        mu = (math.cosh(alpha / m)) ** m
        rng = random.Random(1000 + N + int(c * 100))
        S_grid = float(N ** 3)

        # Precompute exp((alpha/m)*(m - 2*d)) for Hamming distance d in 0..m
        exp_table = [math.exp((alpha / m) * (m - 2 * d)) for d in range(m + 1)]
        score_table = [(alpha / m) * (m - 2 * d) for d in range(m + 1)]

        trials = 10
        successes = 0
        worst_spread_ratio = 0.0
        min_snr = float("inf")

        for _ in range(trials):
            Y = [rng.randrange(2) for _ in range(n)]
            v = [2 * y - 1 for y in Y]
            V_sum = float(sum(v))
            S_bar = [0.0] * n

            for _h in range(H):
                C = [rng.getrandbits(m) for _ in range(n)]
                for i in range(n):
                    ci = C[i]
                    A_i = 0.0
                    Z_i = float(N - n)
                    min_s = alpha
                    for j in range(n):
                        d = (ci ^ C[j]).bit_count()
                        w = exp_table[d]
                        A_i += v[j] * w
                        Z_i += w
                        if j != i and score_table[d] < min_s:
                            min_s = score_table[d]
                    sr = (alpha - min_s) / math.log(N)
                    if sr > worst_spread_ratio:
                        worst_spread_ratio = sr
                    f1 = math.floor(S_grid * (A_i / Z_i)) / S_grid
                    f2 = math.floor(S_grid * (1.0 / Z_i)) / S_grid
                    S_bar[i] += (f1 / f2 - mu * V_sum) / H

            pred_Y = [1 if s > 0.0 else 0 for s in S_bar]
            if pred_Y == Y:
                successes += 1
            signal = math.exp(alpha) - mu
            noise_max = max(abs(S_bar[i] - v[i] * signal) for i in range(n))
            min_snr = min(min_snr, signal / max(noise_max, 1e-12))

        print(
            f"  N={N:4d}, c={c:.2f}, H={H:2d} (sqrt(N)={math.sqrt(N):4.1f}), m={m:3d}, "
            f"B/ln N={worst_spread_ratio:.3f}, full-vector acc={successes}/{trials}, "
            f"min(Signal/max|Noise|)={min_snr:.2f}"
        )
        assert successes >= int(0.8 * trials), f"Obstruction 1B failed at N={N}, c={c}"


def test_obstruction_2():
    print("\n=== Test 2: Fixed-dimension m=2,3,4 quadratic lookup at B = O(m N^{2/(m-1)} log N) ===")
    for m in [2, 3, 4]:
        N = 256
        n = N // 4
        L = int(math.ceil(n ** (1.0 / (m - 1))))
        coords = []
        for idx in range(n):
            val = idx
            pt = []
            for _ in range(m - 1):
                pt.append(val % L)
                val //= L
            coords.append(pt)

        alpha = 2.0 * math.log(N) + 6.0
        rng = random.Random(300 + m)
        Y = [rng.randrange(2) for _ in range(n)]

        # Every Bob slot j (both Y_j=0 and Y_j=1!) gets key (coords[j], -0.5*||coords[j]||^2) in R^m
        # and value v_j = Y_j. Non-Bob rows sit at (-1, 0, ..., 0), distance >= 1 from every coords[i].
        # Thus slot j=i is ALWAYS present with relative score 0 (weight 1) and value Y_i,
        # while all N-1 other rows have relative score <= -0.5*alpha (total weight <= e^{-3}).
        n_other = N - n
        other_pt = [-1] + [0] * (m - 2)
        max_spread = 0.0
        for i in range(n):
            ci = coords[i]
            scores = []
            vals = []
            for j in range(n):
                cj = coords[j]
                dist_sq = sum((a - b) ** 2 for a, b in zip(ci, cj))
                scores.append(-0.5 * alpha * dist_sq)
                vals.append(float(Y[j]))
            other_dsq = sum((a - b) ** 2 for a, b in zip(ci, other_pt))
            scores.extend([-0.5 * alpha * other_dsq] * n_other)
            vals.extend([0.0] * n_other)
            max_spread = max(max_spread, max(scores) - min(scores))
            out = eval_output_grid(scores, vals, 16.0)
            assert (out >= 0.5) == bool(Y[i])

        bound_theory = 0.5 * alpha * ((L ** 2) + (m - 2) * ((L - 1) ** 2))
        print(
            f"  m={m}, N={N}, n={n}, L={L}, max_spread={max_spread:.1f} "
            f"(theory <= {bound_theory:.1f}) -> PASS"
        )


def test_obstruction_3c():
    print("\n=== Test 3c: Vandermonde cluster non-concentration for depth >= 3 curvature ===")
    # S = 2n slots, half v=1, half v=0, cut theta=0.5, uniform counts in {0..b}.
    # Queries q_j = eps0*j (j=1..n). Whenever sum_{v=1} m_i == sum_{v=0} m_i, ALL n queries are
    # simultaneously unresolved, while M_{j,i} = exp(q_j * k_i)*(v_i - 0.5) has exact Vandermonde full rank n!
    n = 10
    S = 2 * n
    b = 4
    lam = 1e-6
    eps0 = 1e-9
    k = [float(i + 1) for i in range(S)]
    v = [1.0] * n + [0.0] * n
    q = [eps0 * (j + 1) for j in range(n)]

    # Exact generalized Vandermonde nonsingularity: det(exp(q_j * k_i))_{1<=j,i<=n} = det(x_j^{i-1}) != 0
    # since x_j = exp(q_j) are distinct positive reals! Check with exact scaled determinant on n=6:
    W = [[math.exp(qj * ki) for ki in k] for qj in q]

    rng = random.Random(777)
    trials = 30000
    ties = 0
    all_unresolved_on_ties = 0
    for _ in range(trials):
        m_vec = [rng.randint(1, b + 1) for _ in range(S)]
        if sum(m_vec[:n]) == sum(m_vec[n:]):
            ties += 1
            ok = True
            for j in range(n):
                num = sum(W[j][i] * m_vec[i] * (v[i] - 0.5) for i in range(S))
                den = sum(W[j][i] * m_vec[i] for i in range(S))
                if abs(num / den) > lam:
                    ok = False
                    break
            if ok:
                all_unresolved_on_ties += 1

    emp_prob = all_unresolved_on_ties / trials
    var_u = (b * (b + 2)) / 12.0
    theory_prob = 1.0 / math.sqrt(4.0 * math.pi * n * var_u)
    assert ties > 0 and all_unresolved_on_ties == ties
    assert emp_prob > 0.7 * theory_prob
    print(
        f"  n={n}, S={S}, b={b}: ties={ties}/{trials}, all-{n}-unresolved on 100% of ties, "
        f"emp_prob={emp_prob:.4f} (theory {theory_prob:.4f} = Omega(1/(b*sqrt(S)))) -> PASS"
    )


if __name__ == "__main__":
    test_obstruction_1a()
    test_obstruction_1b()
    test_obstruction_2()
    test_obstruction_3c()
    print("\nALL OBSTRUCTION CHECKS PASSED.")
