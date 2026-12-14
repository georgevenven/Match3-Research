#!/usr/bin/env python3
"""
Exact FullHead.head verification that Layers 1 & 2 (exact multiplicities, B_t, L_t,
support size d, and sorted distinct rank i) work at TRUE O(log N)-bit precision
using the 2-slot count primitive (v1 = 1, v2 = (S-1)/S), with S > 4 N^2 (N+1).
"""

import random
from audit_test import ExactExpCache, full_head_ticks


def test_layers12_true_logN_bits():
    rng = random.Random(42)
    total_cases = 0
    for N in (3, 4, 5, 6, 8, 12, 16):
        M = N ** 4
        B = (M - 1).bit_length()
        # True O(log N) bits! Need S > max(2*N*M, 4*N^2*(N+1)) for self-label copy & prefix means
        min_S = max(2 * N * M, 4 * (N ** 2) * (N + 1)) + 1
        S_bits = min_S.bit_length()
        S = 1 << S_bits
        assert S > 4 * (N ** 2) * (N + 1) and S > 2 * N * M and S > N
        eq_scale = 1 + S_bits
        cache = ExactExpCache(S_bits)

        def eq_scores(a: int, bs: list[int]) -> list[int]:
            return [(-eq_scale * ((a - b) ** 2)) << S_bits for b in bs]

        def count_2slot(scores: list[int]) -> int:
            y1 = full_head_ticks(scores, [S] * N, S_bits, cache)
            y2 = full_head_ticks(scores, [S - 1] * N, S_bits, cache)
            return y1 - y2

        # Test 20 random/adversarial multiplicity histograms per N
        for trial in range(20):
            if trial == 0:
                x = [0] * N
            elif trial == 1:
                x = [rng.randrange(M)] * (N - 1) + [rng.randrange(M)]
            elif trial == 2:
                x = [0, M // 2] * (N // 2) + ([1] if N % 2 else [])
            else:
                # Choose d distinct symbols and arbitrary multiplicities
                d_choice = rng.randint(1, N)
                syms = rng.sample(range(M), d_choice)
                x = list(syms) + [rng.choice(syms) for _ in range(N - d_choice)]
                rng.shuffle(x)

            # Layer 1: exact physical counts via 2-slot O(log N)-bit primitive!
            c_rec = []
            P_rec = []
            for i in range(N):
                t = x[i]
                sc_self = eq_scores(t, x)
                ct = count_2slot(sc_self)
                assert ct == x.count(t), f"c_t mismatch at N={N}: {ct} != {x.count(t)}"
                t_ticks = full_head_ticks(sc_self, [y << S_bits for y in x], S_bits, cache)
                t_rec = (t_ticks + (1 << (S_bits - 1))) >> S_bits
                assert t_rec == t, f"t mismatch at N={N}: {t_rec} != {t}"
                c_rec.append(ct)
                prefs = [N]
                for l in range(1, B):
                    pt = t >> (B - l)
                    p_all = [y >> (B - l) for y in x]
                    pl = count_2slot(eq_scores(pt, p_all))
                    assert pl == p_all.count(pt)
                    prefs.append(pl)
                P_rec.append(prefs)

            # Layer 2: exact d and sorted distinct rank via O(log N)-bit prefix means!
            wy = [(N + 1) // c_rec[j] for j in range(N)]
            U_sorted = sorted(set(x))
            true_d = len(U_sorted)
            for i in range(N):
                t = x[i]
                # Root head (score 0)
                m0_ticks = full_head_ticks([0] * N, [w << S_bits for w in wy], S_bits, cache)
                M0 = ((m0_ticks * N) + (1 << (S_bits - 1))) >> S_bits
                d_rec = (M0 + N) // (N + 1)
                assert d_rec == true_d, f"d mismatch at N={N}: {d_rec} != {true_d}"

                rk = 0
                for l in range(B):
                    if ((t >> (B - 1 - l)) & 1) == 1:
                        pt = t >> (B - l)
                        p_all = [y >> (B - l) for y in x]
                        sc = [0] * N if l == 0 else eq_scores(pt, p_all)
                        vals = [
                            (wy[j] << S_bits) if (((x[j] >> (B - 1 - l)) & 1) == 0) else 0
                            for j in range(N)
                        ]
                        ml_ticks = full_head_ticks(sc, vals, S_bits, cache)
                        Ml0 = ((ml_ticks * P_rec[i][l]) + (1 << (S_bits - 1))) >> S_bits
                        rk += (Ml0 + N) // (N + 1)
                assert rk == U_sorted.index(t), f"rank mismatch at N={N}: {rk} != {U_sorted.index(t)}"
            total_cases += 1
        print(f"[PASS] N={N:2d}, M={M:6d}: Layers 1 & 2 exact at S_bits={S_bits} (true O(log N) bits!) across 20 histograms.")
    print(f"[PASS] Total {total_cases} histograms verified for true O(log N)-bit Layers 1 & 2.")


if __name__ == "__main__":
    test_layers12_true_logN_bits()
