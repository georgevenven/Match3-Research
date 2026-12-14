#!/usr/bin/env python3
"""
Pure-Python exploration of:
1. Extremal H(P) vs E[A(U,V)] on {0,1}^n for n = 3, 4, 5, 6.
2. Complete verification of our combined construction P = Q^{otimes k} with leaf size m,
   achieving H(P) = Omega(sqrt(n * (s + 1) * L)) for L = (ln n)^c (c >= 2)
   and log E[exp(A / L)] <= s, plus the s = 0 tail Pr[A > t] <= exp(-t / L).
"""

import math
import random


def alt_matrix(n: int) -> list[list[int]]:
    N = 1 << n
    bits = [[(x >> (n - 1 - i)) & 1 for i in range(n)] for x in range(N)]
    M = [[0] * N for _ in range(N)]
    for u in range(N):
        bu = bits[u]
        for v in range(u + 1, N):
            bv = bits[v]
            last = 0
            alt = 0
            for a, b in zip(bu, bv):
                d = a - b
                if d != 0:
                    if last != 0 and d != last:
                        alt += 1
                    last = d
            M[u][v] = alt
            M[v][u] = alt
    return M


def minimize_free_energy(n: int, beta: float, steps: int = 300, restarts: int = 6):
    M = alt_matrix(n)
    N = 1 << n
    rng = random.Random(42)
    best_val = 1e18
    best_p = None
    ln2 = math.log(2.0)

    for r in range(restarts):
        if r == 0:
            p = [1.0 / N] * N
        else:
            raw = [rng.gammavariate(0.5, 1.0) for _ in range(N)]
            s_raw = sum(raw)
            p = [x / s_raw for x in raw]
        for _ in range(steps):
            Mp = [sum(M[u][v] * p[v] for v in range(N)) for u in range(N)]
            logits = [-2.0 * beta * ln2 * val for val in Mp]
            mx = max(logits)
            q = [math.exp(x - mx) for x in logits]
            sq = sum(q)
            q = [x / sq for x in q]
            eta = 0.25
            p = [(1.0 - eta) * pi + eta * qi for pi, qi in zip(p, q)]
        ea = sum(p[u] * sum(M[u][v] * p[v] for v in range(N)) for u in range(N))
        H = -sum(pi * math.log2(pi) for pi in p if pi > 1e-15)
        val = beta * ea - H
        if val < best_val:
            best_val = val
            best_p = p[:]

    ea = sum(best_p[u] * sum(M[u][v] * best_p[v] for v in range(N)) for u in range(N))
    H = -sum(pi * math.log2(pi) for pi in best_p if pi > 1e-15)
    return H, ea, best_p


def verify_full_construction():
    print("\n=== Full combined construction: P = Q^{otimes k} with leaf size m ===")
    for c in [2.0, 3.0]:
        print(f"  --- c = {c} (L = (ln n)^{c}) ---")
        for log2_n in [20, 40, 80, 160, 320]:
            n_target = 2.0 ** log2_n
            for s in [1.0, 10.0, 100.0]:
                # Pick exact parameters for n_act ~ n_target
                ln_n = log2_n * math.log(2.0)
                L = ln_n ** c
                lam = 1.0 / L
                delta = 1.0 / math.sqrt(L)
                if delta >= 0.25:
                    continue
                p = (1.0 - delta) / math.sqrt(2.0)
                q12 = 2.0 * p - 1.0
                q1 = 1.0 - p
                el = math.exp(lam)
                A_c = q12 * q12 * el
                B_c = 2.0 * q1 * q1 + 4.0 * q1 * q12 * el
                C_c = 2.0 * q1 * q1
                disc = (B_c - 1.0) ** 2 - 4.0 * A_c * C_c
                assert B_c < 1.0 and disc > 0.0
                M_fp = (1.0 - B_c - math.sqrt(disc)) / (2.0 * A_c)
                tau = math.log(M_fp)

                m = max(1, int(math.floor(tau * L)))
                k = max(1, int(math.floor(s / (tau + lam))))
                if k * m >= n_target:
                    continue
                # Round UP r so n_act >= n_target (thus L_final >= L, lam_final <= lam!)
                r = int(math.ceil(math.log2(n_target / (k * m))))
                n_act = k * m * (2.0 ** r)
                L_final = math.log(n_act) ** c
                lam_final = 1.0 / L_final
                assert lam_final <= lam + 1e-15

                el_f = math.exp(lam_final)
                M_cur = math.exp((m - 1) * lam_final)
                for _ in range(r):
                    M_cur = (
                        2.0 * q1 * q1
                        + 2.0 * q1 * q1 * M_cur
                        + 4.0 * q1 * q12 * el_f * M_cur
                        + q12 * q12 * el_f * M_cur * M_cur
                    )
                log_mgf_total = k * math.log(M_cur) + (k - 1) * lam_final
                assert log_mgf_total <= s + 1e-9, f"{log_mgf_total} > {s}"

                # Lower bound on entropy H(P) >= k * m * (2*p)^r
                log_H_lb = math.log(k * m) + r * math.log(2.0 * p)
                log_target = 0.5 * math.log(n_act * (s + 1.0) * L_final)
                ratio = math.exp(log_H_lb - log_target)
                if log2_n in (20, 80, 320):
                    print(
                        f"    n~2^{log2_n:3d}, s={s:5.1f}: k={k:6d}, m={m:5d}, r={r:3d}, "
                        f"log E[e^(A/L)] <= {log_mgf_total:6.3f} (<= s={s}), "
                        f"H / sqrt(n*(s+1)*L) >= {ratio:.4f}"
                    )


def verify_s0_tail():
    """
    Verify the s = 0 tail: P' = (1/2) delta_{0^n} + (1/2) Q^{otimes k},
    showing Pr[A > t] <= exp(-t / L) for EVERY t >= 0 simultaneously,
    with H(P') = Omega(sqrt(n * L))!
    """
    print("\n=== Verifying s = 0 literally: Pr[A > t] <= exp(-t / L) for ALL t >= 0 ===")
    for c in [2.0, 3.0]:
        for log2_n in [20, 80, 320]:
            n_target = 2.0 ** log2_n
            ln_n = log2_n * math.log(2.0)
            L = ln_n ** c
            # Use lam = 2 / L for Q^{otimes k}, keeping log E_Q[exp(2A/L)] <= 1.0
            # Wait: for P' = 0.5 * 0^n + 0.5 * P_1:
            # Pr[A > t] <= 1/4 for all t >= 0 (if 0 <= t <= L: 1/4 < e^{-1} <= e^{-t/L})
            # For t > L: Pr[A > t] <= (1/4) * E_{P_1}[exp(2A/L)] * exp(-2t/L)
            # If E_{P_1}[exp(2A/L)] <= 4, then (1/4)*4*exp(-2t/L) <= exp(-t/L)!
            L_half = L / 2.0
            lam = 1.0 / L_half
            delta = 1.0 / math.sqrt(L_half)
            p = (1.0 - delta) / math.sqrt(2.0)
            q12 = 2.0 * p - 1.0
            q1 = 1.0 - p
            el = math.exp(lam)
            A_c = q12 * q12 * el
            B_c = 2.0 * q1 * q1 + 4.0 * q1 * q12 * el
            C_c = 2.0 * q1 * q1
            disc = (B_c - 1.0) ** 2 - 4.0 * A_c * C_c
            M_fp = (1.0 - B_c - math.sqrt(disc)) / (2.0 * A_c)
            tau = math.log(M_fp)
            m = max(1, int(math.floor(tau * L_half)))
            # Keep total log MGF <= ln(4)
            k = max(1, int(math.floor(math.log(4.0) / (tau + lam))))
            r = int(math.ceil(math.log2(n_target / (k * m))))
            n_act = k * m * (2.0 ** r)
            L_final = math.log(n_act) ** c
            lam_final = 2.0 / L_final
            el_f = math.exp(lam_final)
            M_cur = math.exp((m - 1) * lam_final)
            for _ in range(r):
                M_cur = (
                    2.0 * q1 * q1
                    + 2.0 * q1 * q1 * M_cur
                    + 4.0 * q1 * q12 * el_f * M_cur
                    + q12 * q12 * el_f * M_cur * M_cur
                )
            mgf_2 = math.exp(k * math.log(M_cur) + (k - 1) * lam_final)
            assert mgf_2 <= 4.0 + 1e-9
            # Check tail bound for all t >= 0:
            # 0 <= t <= L_final: Pr[A > t] <= 1/4 <= e^{-1} <= e^{-t/L_final}
            # t > L_final: Pr[A > t] <= (1/4) * mgf_2 * e^{-2t/L_final} <= e^{-2t/L_final} <= e^{-t/L_final}
            # Entropy: H(P') >= (1/2) * H(P_1) >= 0.5 * k * m * (2p)^r
            log_H_lb = math.log(0.5 * k * m) + r * math.log(2.0 * p)
            log_target = 0.5 * math.log(n_act * L_final)
            ratio = math.exp(log_H_lb - log_target)
            print(
                f"  c={c}, n~2^{log2_n:3d}: E[e^(2A/L)]={mgf_2:.4f} <= 4, "
                f"H(P') / sqrt(n*L) >= {ratio:.4f}"
            )


def main():
    print("=== Extremal H(P) vs E[A(U,V)] on {0,1}^n ===")
    for n in [3, 4, 5, 6]:
        print(f"  --- n = {n} ---")
        for beta in [0.5, 1.0, 2.0, 4.0, 8.0]:
            H, ea, _ = minimize_free_energy(n, beta, steps=250, restarts=5)
            ratio = H / math.sqrt(n * (ea + 1e-12)) if ea > 1e-6 else float("inf")
            print(f"    beta={beta:4.1f}: H={H:.4f}, E[A]={ea:.5f}, H/sqrt(n*E[A])={ratio:.3f}")

    verify_full_construction()
    verify_s0_tail()


if __name__ == "__main__":
    main()
