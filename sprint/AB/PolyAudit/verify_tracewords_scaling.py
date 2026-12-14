#!/usr/bin/env python3
"""
Exact resource & trade-off table for sprint/DeepUpper/polynomial.md:
- Computes exact literal vs tightened S_bits, m, H, worst-case |A| per layer,
  genuine hardware PosFree.cost vs alphabet-index cost, and B-block trade-off table.
"""

import math
from audit_test import first_prime_in_range


def literal_S_bits(N: int) -> tuple[int, int, int]:
    M = N ** 4
    p = first_prime_in_range(4 * M, 8 * M)
    G = (1 << 40) * (N ** 12) * (p ** 8)
    # 96*L >= 80*N * log2(G)
    # Compute exact minimal L via bit-length of G^(80N) for small N, or log2 for large N
    if N <= 20:
        rhs = G ** (80 * N)
        L = (rhs.bit_length() + 95) // 96
        while (1 << (96 * L)) < rhs:
            L += 1
    else:
        L = math.ceil(80 * N * math.log2(G) / 96)
    return p, G.bit_length(), 192 * L


def main():
    print("N | M=N^4 | p | log2(G) | S_bits (literal) | S_bits/(N log2 N) | m | H | Cost_hw=6*m*H*S_bits | Cost_idx=6*m*H*log2|A|")
    print("-" * 125)
    for N in (3, 4, 5, 6, 10, 32, 100, 1000):
        M = N ** 4
        p, g_bits, s_bits = literal_S_bits(N)
        B = (M - 1).bit_length()
        K4 = ((N + 1) * (p - 1)).bit_length()
        # Exact unified width m and head count H from our compiled 6-layer model (with Repair B + L4 P copy)
        m = max(3 + 2 * (B - 1), 8 + (B - 1), 3 + 2 * (B - 1) + (B - 1) + 4 + B, 2 * B + 4 + (B - 1), 10 + K4, 3 * K4 + 7, 49, 33)
        H = max(7 + (B - 1), B + 1, K4 + 1, 21, 16)
        # Worst-case |A| bound dominated by Layer 6 scores: 3*M*N queries * (5*N^3*p^3 holder keys)
        log2_A = math.ceil(math.log2(15 * M * (N ** 4) * (p ** 3)))
        cost_hw = 6 * m * H * s_bits
        cost_idx = 6 * m * H * log2_A
        ratio = s_bits / (N * math.log2(N))
        print(f"{N:4d} | {M:12d} | {p:13d} | {g_bits:7d} | {s_bits:16d} | {ratio:17.1f} | {m:3d} | {H:3d} | {cost_hw:20d} | {cost_idx:22d}")

    print("\n--- B-block trade-off at N=1000 (M=10^12, p~4*10^12, tight G~N^23 -> log2 G ~ 230b) ---")
    N = 1000
    log2_G = 230
    print("B (blocks) | R=ceil(N/B) | S_bits ~ 52*R*log2(G) | Parallel(depth=6): H,m ~ O(B+logN) | Seq(H,m=O(logN)): depth ~ 5+B")
    for B_blk in (1, 10, 32, 100, 500, 1000):
        R = math.ceil(N / B_blk)
        s_b = 52 * R * log2_G
        print(f"{B_blk:10d} | {R:11d} | {s_b:21d} | H,m ~ {max(60, 15*B_blk):6d} (cost ~ {6*max(60,15*B_blk)**2*s_b:.2e}) | depth ~ {5+B_blk:4d} (cost ~ {(5+B_blk)*60*60*s_b:.2e})")


if __name__ == "__main__":
    main()
