"""Deep high-precision probe of:
1. Exact singular values of multiscale_h_clusters and block_zero_vt for larger n (n=24)
   to see whether the tail really decays super-exponentially or stays flat!
2. High-precision (50-digit Decimal) optimization of sigma_r(S)/sigma_1(S) for
   Signed d=1 (h=2) and Unsigned d=2 (h=2).
"""
from decimal import Decimal, getcontext
import math
import random
from probe_opt import svd_vals_one_sided_jacobi
from highprec_search import schur_complement_dec, eval_exact_tail

getcontext().prec = 60


def check_large_n():
    print("=== Checking larger n=24 for slow-looking configs from earlier ===")
    n = 24
    B = 2.0
    rng = random.Random(2025)

    # Case A: Unsigned d=2, h=4, multiscale_h_clusters
    d, h = 2, 4
    cq = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(h)]
    ck = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(h)]
    la = [10.0 * (i // h) for i in range(n)]
    lb = [10.0 * (j // h) for j in range(n)]
    Q = [[cq[i % h][c] + (1e-4 ** (i // h)) * rng.uniform(-1, 1) for c in range(d)] for i in range(n)]
    K = [[ck[j % h][c] + (1e-4 ** (j // h)) * rng.uniform(-1, 1) for c in range(d)] for j in range(n)]
    sv = eval_exact_tail(la, lb, Q, K, None, None, h, B, signed=False)
    print(f"Unsigned d=2, h=4, multiscale (n=24): sv[:18] =")
    print("  " + " ".join(f"{x:.2e}" for x in sv[:18]))

    # Case B: Signed d=2, h=2, block_zero_vt
    d, h = 2, 2
    la = [20.0 if i < n // 2 else -20.0 for i in range(n)]
    lb = [20.0 if j < n // 2 else -20.0 for j in range(n)]
    Q = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
    K = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
    v = [0.0 + (1e-16 * j if j < n // 2 else 1.0) for j in range(n)]
    t = [0.0 + (1e-16 * i if i < n // 2 else 1.0) for i in range(n)]
    sv = eval_exact_tail(la, lb, Q, K, v, t, h, B, signed=True)
    print(f"Signed d=2, h=2, block_zero_vt (n=24): sv[:18] =")
    print("  " + " ".join(f"{x:.2e}" for x in sv[:18]))

    # Case C: Signed d=1, h=2, K=6 blocks with v_j = t_i on each block + tiny noise
    d, h = 1, 2
    Kblocks = 6
    la = [15.0 * (i % Kblocks) for i in range(n)]
    lb = [-15.0 * (j % Kblocks) for j in range(n)]
    Q = [[rng.uniform(-1, 1)] for _ in range(n)]
    K = [[rng.uniform(-1, 1)] for _ in range(n)]
    vals = [float(b) for b in range(Kblocks)]
    v = [vals[j % Kblocks] + 1e-12 * j for j in range(n)]
    t = [vals[i % Kblocks] + 1e-12 * i for i in range(n)]
    sv = eval_exact_tail(la, lb, Q, K, v, t, h, B, signed=True)
    print(f"Signed d=1, h=2, 6-block staircase (n=24): sv[:18] =")
    print("  " + " ".join(f"{x:.2e}" for x in sv[:18]))


def optimize_highprec(d, h, signed, n=12, B=2.0, r=7, restarts=4, steps=45, seed=7):
    """Hill-climb sigma_r(S) / sigma_1(S) using 50-digit exact Schur complement."""
    rng = random.Random(seed)
    best_ratio = 0.0
    best_sv = None
    best_params = None

    for rst in range(restarts):
        la = [rng.uniform(-20, 20) for _ in range(n)]
        lb = [rng.uniform(-20, 20) for _ in range(n)]
        Q = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
        K = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)]
        v = [rng.uniform(-5, 5) for _ in range(n)]
        t = [rng.uniform(-5, 5) for _ in range(n)]
        if rst == 1:
            # Start near block_zero_vt
            la = [20.0 if i < n // 2 else -20.0 for i in range(n)]
            lb = [20.0 if j < n // 2 else -20.0 for j in range(n)]
            v = [1e-10 * j if j < n // 2 else 1.0 + 0.1 * j for j in range(n)]
            t = [1e-10 * i if i < n // 2 else 1.0 + 0.1 * i for i in range(n)]
        elif rst == 2:
            # Start near multiscale clusters
            cq = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(h)]
            ck = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(h)]
            la = [8.0 * (i // h) for i in range(n)]
            lb = [8.0 * (j // h) for j in range(n)]
            Q = [[cq[i % h][c] + (1e-3 ** (i // h)) * rng.uniform(-1, 1) for c in range(d)] for i in range(n)]
            K = [[ck[j % h][c] + (1e-3 ** (j // h)) * rng.uniform(-1, 1) for c in range(d)] for j in range(n)]

        sv = eval_exact_tail(la, lb, Q, K, v, t, h, B, signed)
        cur = sv[r - 1] / sv[0] if sv[0] > 0 else 0.0
        for st in range(steps):
            scale = 1.5 * (0.95 ** st)
            nla, nlb = la[:], lb[:]
            nQ = [row[:] for row in Q]
            nK = [row[:] for row in K]
            nv, nt = v[:], t[:]
            # Perturb 2 coordinates at a time
            for _ in range(2):
                which = rng.randrange(6 if signed else 4)
                idx = rng.randrange(n)
                if which == 0:
                    nla[idx] = max(-35.0, min(35.0, nla[idx] + rng.gauss(0, scale * 4.0)))
                elif which == 1:
                    nlb[idx] = max(-35.0, min(35.0, nlb[idx] + rng.gauss(0, scale * 4.0)))
                elif which == 2:
                    c = rng.randrange(d)
                    nQ[idx][c] += rng.gauss(0, scale * 0.4)
                elif which == 3:
                    c = rng.randrange(d)
                    nK[idx][c] += rng.gauss(0, scale * 0.4)
                elif which == 4:
                    nv[idx] += rng.gauss(0, scale * 1.5)
                else:
                    nt[idx] += rng.gauss(0, scale * 1.5)
            nsv = eval_exact_tail(nla, nlb, nQ, nK, nv, nt, h, B, signed)
            val = nsv[r - 1] / nsv[0] if nsv[0] > 0 else 0.0
            if val > cur:
                cur, sv = val, nsv
                la, lb, Q, K, v, t = nla, nlb, nQ, nK, nv, nt
        if cur > best_ratio:
            best_ratio = cur
            best_sv = sv
            best_params = (la, lb, Q, K, v, t)
    print(f"OPT signed={str(signed):5s} d={d} h={h} r={r} (n={n}, B={B}): best sigma_{r}(S)/sigma_1(S) = {best_ratio:.3e}")
    print("  sv[:10] = " + " ".join(f"{x:.2e}" for x in best_sv[:10]))


if __name__ == "__main__":
    check_large_n()
    print("\n=== High-precision optimization of sigma_r(S)/sigma_1(S) ===")
    optimize_highprec(d=1, h=2, signed=True, n=12, B=2.0, r=7, seed=11)
    optimize_highprec(d=1, h=3, signed=True, n=12, B=2.0, r=7, seed=12)
    optimize_highprec(d=2, h=2, signed=False, n=12, B=2.0, r=7, seed=13)
    optimize_highprec(d=2, h=2, signed=True, n=12, B=2.0, r=8, seed=14)
