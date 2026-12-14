"""Verification script for the C3 audit:
1. Verifies the explicit mod-N^4 Match3 (reuse allowed) embedding on all (a,b) in {0,1}^d x {0,1}^d.
2. Computes exact constants for both word conventions (outputGrid via GT Potential.cap, fixed via GridVisible).
"""
import math
import itertools

def verify_embedding(N, t, d, rects):
    """Verify explicit mod-N^4 embedding for all (a, b) in {0,1}^d x {0,1}^d."""
    M = N ** 4
    s = math.isqrt(t - 1) + 1
    assert s * s >= t
    targets = [(i, j) for i in range(s) for j in range(s)][:t]
    alice_rows = [(l, i) for l in range(d) for i in rects[l][0]]
    bob_rows = [(l, j) for l in range(d) for j in rects[l][1]]
    n_used = len(targets) + len(alice_rows) + len(bob_rows)
    assert n_used <= N, f"Too many rows: {n_used} > {N}"
    n_pad = N - n_used

    B1 = 2 * s
    B2 = 2 * s * s
    K = M // 45
    Lmax = max(2 * s * s * d, s * d + n_pad)
    assert 4 * Lmax < K, f"Lmax={Lmax} not < K/4={K/4}"

    def encode(a, b):
        seq = []
        # Targets: tag -3K
        for (i, j) in targets:
            val = (-3 * K - (i + B1 * j)) % M
            seq.append(val)
        # Alice: active tag 1K, dummy tag 7K
        for (l, i) in alice_rows:
            if a[l] == 1:
                val = (1 * K + i + B2 * l) % M
            else:
                val = (7 * K + i + s * l) % M
            seq.append(val)
        # Bob: active tag 2K, dummy tag 10K
        for (l, j) in bob_rows:
            if b[l] == 1:
                val = (2 * K + B1 * j - B2 * l) % M
            else:
                val = (10 * K + j + s * l) % M
            seq.append(val)
        # Padding: tag 10K, offset s*d + k
        for k in range(n_pad):
            val = (10 * K + s * d + k) % M
            seq.append(val)
        return seq

    for a in itertools.product([0, 1], repeat=d):
        for b in itertools.product([0, 1], repeat=d):
            seq = encode(a, b)
            assert len(seq) == N
            # 1. All-distinctness
            assert len(set(seq)) == N, f"Duplicate tokens for a={a}, b={b}"
            # 2. Exact Match3 (reuse allowed) on EVERY row
            # Compute all pair sums
            pair_sums = set()
            for x in seq:
                for y in seq:
                    pair_sums.add((x + y) % M)
            is_disjoint = all(a[l] * b[l] == 0 for l in range(d))
            for idx, x in enumerate(seq):
                hit = ((-x) % M) in pair_sums
                if idx < t:
                    i, j = targets[idx]
                    expected = any(a[l] == 1 and b[l] == 1 and (i in rects[l][0]) and (j in rects[l][1]) for l in range(d))
                    assert hit == expected, f"Target {(i,j)} mismatch for a={a}, b={b}: got {hit}, exp {expected}"
                else:
                    if is_disjoint:
                        assert not hit, f"Non-target row {idx} hit on disjoint pair a={a}, b={b}"
    return True

# Test N = 16, t = 4 (s = 2), d = 3
rects_16 = [
    ([0], [0, 1]),
    ([1], [0, 1]),
    ([0, 1], [0]),
]
assert verify_embedding(16, 4, 3, rects_16)
print("N=16, t=4, d=3: ALL 64 (a,b) pairs passed all-distinct + exact Match3 + all-NO!")

# Test N = 25, t = 9 (s = 3), d = 4
rects_25 = [
    ([0, 1], [0, 1]),
    ([1, 2], [0, 2]),
    ([0, 2], [1, 2]),
    ([0], [0, 1, 2]),
]
assert verify_embedding(25, 9, 4, rects_25)
print("N=25, t=9, d=4: ALL 256 (a,b) pairs passed all-distinct + exact Match3 + all-NO!")

# Compute exact constants from Potential.cap and GridVisible
alpha_gt = math.log2(3) - 14 / 9          # ~0.0294069
beta_gt = math.log2(100)                  # ~6.643856
c_W_gt = 2 * beta_gt / alpha_gt           # ~451.856 (Potential.root uses 512)
c_log_gt = 2 / alpha_gt                   # ~68.011 (for t^2 union bound)

alpha_fix = math.log2(3 / 2)              # ~0.5849625
c_W_fix = 4 / alpha_fix                   # ~6.838 (times H(m+1)(p + ceil(log2 N) + 2))
c_log_fix = 2 / alpha_fix                 # ~3.419

print(f"GT (outputGrid): r > {c_W_gt:.2f}*W + {c_log_gt:.2f}*log2(t)")
print(f"Fixed-grid (GridVisible): r > {c_W_fix:.2f}*H*(m+1)*(p+ceil(log2 N)+2) + {c_log_fix:.2f}*log2(t)")
