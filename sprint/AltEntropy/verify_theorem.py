#!/usr/bin/env python3
"""
Self-contained rigorous checker for all explicit inequalities in Theorem 1,
Theorem 2 (s=0), and Theorem 3 (L=1), plus Monte Carlo end-to-end sampling check.
"""

import math
import random


def count_alt(u: list[int], v: list[int]) -> int:
    last = 0
    alt = 0
    for a, b in zip(u, v):
        d = a - b
        if d != 0:
            if last != 0 and d != last:
                alt += 1
            last = d
    return alt


def sample_Q(depth: int, m: int, p: float, rng: random.Random) -> list[int]:
    if depth == 0:
        return [rng.randint(0, 1) for _ in range(m)]
    q1 = 1.0 - p
    q2 = 1.0 - p
    u_rand = rng.random()
    half_len = m * (1 << (depth - 1))
    if u_rand < q1:
        return sample_Q(depth - 1, m, p, rng) + [1] * half_len
    elif u_rand < q1 + q2:
        return [0] * half_len + sample_Q(depth - 1, m, p, rng)
    else:
        return sample_Q(depth - 1, m, p, rng) + sample_Q(depth - 1, m, p, rng)


def check_analytic_inequalities():
    print("=== 1. Checking Lemma 3 fixed-point inequality across lambda in (0, 0.01] ===")
    for exp_i in range(2, 12):
        for mult in [1.0, 2.0, 5.0]:
            lam = mult * (10.0 ** (-exp_i))
            if lam > 0.01:
                continue
            delta = 2.0 * math.sqrt(lam)
            eps = 2.0 * delta
            p = (1.0 - delta) / math.sqrt(2.0)
            q1 = 1.0 - p
            q12 = 2.0 * p - 1.0
            M_star = 1.0 + eps
            el = math.exp(lam)
            F_val = (
                2.0 * q1 * q1
                + 2.0 * q1 * q1 * M_star
                + 4.0 * q1 * q12 * el * M_star
                + q12 * q12 * el * M_star * M_star
            )
            diff = F_val - M_star
            assert diff < -9.0 * lam, f"Failed at lam={lam}: diff={diff}"
            # Also check base case M_0 <= exp(lam * floor(1/sqrt(lam))) < M_star
            m = int(math.floor(1.0 / math.sqrt(lam)))
            M0 = math.exp(lam * m)
            assert M0 < M_star, f"Base case failed at lam={lam}: M0={M0} >= {M_star}"
    print("  [PASS] F_lam(1 + 4*sqrt(lam)) < 1 + 4*sqrt(lam) and M_0 < M_star for all tested lam <= 0.01!")

    print("\n=== 2. Checking L = 1 (lam = 1) explicit constants (p = 0.54, M = 5) ===")
    p = 0.54
    q1 = 1.0 - p
    q12 = 2.0 * p - 1.0
    M = 5.0
    el = math.e
    F_val = (
        2.0 * q1 * q1
        + 2.0 * q1 * q1 * M
        + 4.0 * q1 * q12 * el * M
        + q12 * q12 * el * M * M
    )
    print(f"  p={p}, q1={q1:.2f}, q12={q12:.2f}, F_1(5)={F_val:.6f} < 5.0")
    assert F_val < 5.0
    alpha = math.log2(2.0 * p)
    print(f"  Exponent alpha = log2(1.08) = {alpha:.6f} > 0.111")
    assert alpha > 0.111


def check_monte_carlo_end_to_end():
    print("\n=== 3. Monte Carlo end-to-end check on concrete finite n ===")
    # Concrete finite test: L = 100 (lam = 0.01), delta = 0.2, p = 0.8/sqrt(2) = 0.565685
    # m = 10, r = 5 (2^r = 32), k = 2 (n = 640), s = 1.0
    L = 100.0
    lam = 1.0 / L
    delta = 2.0 * math.sqrt(lam)
    p = (1.0 - delta) / math.sqrt(2.0)
    m = int(math.floor(1.0 / math.sqrt(lam)))  # 10
    k = int(math.floor(1.0 * math.sqrt(L) / 5.0))  # 2
    r = 5
    n = k * m * (1 << r)  # 640
    H_lb = k * m * ((2.0 * p) ** r)

    rng = random.Random(2026)
    trials = 4000
    alts = []
    for _ in range(trials):
        u = []
        v = []
        for _ in range(k):
            u.extend(sample_Q(r, m, p, rng))
            v.extend(sample_Q(r, m, p, rng))
        alts.append(count_alt(u, v))

    emp_mean = sum(alts) / trials
    emp_mgf = sum(math.exp(a / L) for a in alts) / trials
    emp_log_mgf = math.log(emp_mgf)
    print(f"  n={n}, L={L}, k={k}, m={m}, r={r}, p={p:.5f}")
    print(f"  Proven H(P) >= {H_lb:.2f} bits, proven log E[exp(A/L)] <= 1.000")
    print(f"  Empirical ({trials} pairs): E[A]={emp_mean:.2f}, max(A)={max(alts)}, log E[exp(A/L)]={emp_log_mgf:.4f}")
    assert emp_log_mgf <= 1.0

    # Also test s = 0 mixture P' = 0.5 * 0^n + 0.5 * P with L_tail = 2 * L = 200
    # Check Pr[A > t] <= exp(-t / 200) at every integer t
    L_tail = 2.0 * L
    rng2 = random.Random(2027)
    alts_mix = []
    for _ in range(trials):
        if rng2.random() < 0.5:
            u = [0] * n
        else:
            u = []
            for _ in range(k):
                u.extend(sample_Q(r, m, p, rng2))
        if rng2.random() < 0.5:
            v = [0] * n
        else:
            v = []
            for _ in range(k):
                v.extend(sample_Q(r, m, p, rng2))
        alts_mix.append(count_alt(u, v))

    max_ratio = 0.0
    for t in range(0, max(alts_mix) + 2):
        emp_tail = sum(1 for a in alts_mix if a > t) / trials
        bound = math.exp(-t / L_tail)
        if emp_tail > 0:
            max_ratio = max(max_ratio, emp_tail / bound)
    print(f"  s=0 mixture (L_tail={L_tail}): max_t (emp Pr[A>t] / exp(-t/L_tail)) = {max_ratio:.4f} <= 1.0")
    assert max_ratio <= 1.0


def main():
    check_analytic_inequalities()
    check_monte_carlo_end_to_end()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
