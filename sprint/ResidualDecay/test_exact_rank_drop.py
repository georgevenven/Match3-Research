"""Test whether an m x m matrix A_ij = (v_j - t_i) exp(q_i k_j) with v_j in [1,2], t_i in [-1,0]
can achieve exact rank h (sigma_{h+1}(A) = 0) for h=2 and m=3, 4, 5, 6!
"""
import math
import random
from probe_opt import svd_vals_one_sided_jacobi


def min_sigma_hp1(m, h, B=2.0, tries=8, steps=400, seed=0):
    rng = random.Random(seed)
    best = 1e9
    best_cfg = None
    for tr in range(tries):
        q = sorted([rng.uniform(0.0, math.sqrt(B)) for _ in range(m)])
        k = sorted([rng.uniform(0.0, math.sqrt(B)) for _ in range(m)])
        v = [rng.uniform(1.0, 2.0) for _ in range(m)]
        t = [rng.uniform(-1.0, 0.0) for _ in range(m)]
        E = [[math.exp(q[i] * k[j]) for j in range(m)] for i in range(m)]

        def eval_vt(v, t):
            A = [[(v[j] - t[i]) * E[i][j] for j in range(m)] for i in range(m)]
            sv = svd_vals_one_sided_jacobi(A, max_sweeps=50)
            return sv[h] / sv[0]

        cur = eval_vt(v, t)
        for st in range(steps):
            sc = 0.5 * (0.98 ** st)
            nv, nt = v[:], t[:]
            idx = rng.randrange(m)
            if rng.randrange(2) == 0:
                nv[idx] = max(1.0, min(2.0, nv[idx] + rng.gauss(0, sc)))
            else:
                nt[idx] = max(-1.0, min(0.0, nt[idx] + rng.gauss(0, sc)))
            val = eval_vt(nv, nt)
            if val < cur:
                cur = val
                v, t = nv, nt
        if cur < best:
            best = cur
            best_cfg = (q, k, v, t)
    svE = svd_vals_one_sided_jacobi([[math.exp(best_cfg[0][i] * best_cfg[1][j]) for j in range(m)] for i in range(m)])
    print(f"m={m}, h={h}: min sigma_{h+1}(A)/sigma_1(A) = {best:.3e}  (compare sigma_{m}(E)/sigma_1(E) = {svE[m-1]/svE[0]:.3e})")


if __name__ == "__main__":
    for m in [3, 4, 5, 6]:
        min_sigma_hp1(m, h=2, seed=42 + m)
    print("---")
    for m in [4, 5, 6, 7]:
        min_sigma_hp1(m, h=3, seed=142 + m)
