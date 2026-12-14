"""High-precision (60-digit Decimal) search for extremal tail decay of the
max-volume / greedy-pivoted Schur complement S of:
  - Signed d=1:   A_ij = a_i b_j exp(q_i k_j) (v_j - t_i)
  - Unsigned d=2: M_ij = a_i b_j exp(q_i . k_j)
  - Signed d=2:   A_ij = a_i b_j exp(q_i . k_j) (v_j - t_i)
Eliminates ALL float64 catastrophic cancellation by computing S in Decimal(60),
normalizing S / max|S|, and then computing exact singular values of S_norm!
"""
from decimal import Decimal, getcontext
import math
import random
from probe_opt import svd_vals_one_sided_jacobi

getcontext().prec = 60


def schur_complement_dec(A, h):
    """Greedy complete pivoting + local max-vol swap in Decimal to compute rank-h Schur complement S."""
    n = len(A)
    R = [row[:] for row in A]
    I0 = []
    J0 = []
    for _ in range(h):
        best_v = Decimal(-1)
        pi, pj = -1, -1
        for i in range(n):
            if i in I0:
                continue
            row = R[i]
            for j in range(n):
                if j in J0:
                    continue
                v = abs(row[j])
                if v > best_v:
                    best_v = v
                    pi, pj = i, j
        if best_v <= 0:
            break
        I0.append(pi)
        J0.append(pj)
        piv = R[pi][pj]
        piv_row = R[pi]
        for i in range(n):
            if i == pi:
                continue
            fac = R[i][pj] / piv
            if fac != 0:
                ri = R[i]
                for j in range(n):
                    ri[j] -= fac * piv_row[j]
        for j in range(n):
            R[pi][j] = Decimal(0)
    return R


def eval_exact_tail(la, lb, Q, K, v, t, h, B_cap, signed):
    n = len(la)
    d = len(Q[0])
    dots = [[sum(Q[i][c] * K[j][c] for c in range(d)) for j in range(n)] for i in range(n)]
    max_dot = max(abs(dots[i][j]) for i in range(n) for j in range(n))
    scale = 1.0 if max_dot <= B_cap or max_dot == 0 else B_cap / max_dot

    a = [Decimal(str(x)).exp() for x in la]
    b = [Decimal(str(x)).exp() for x in lb]
    vd = [Decimal(str(x)) for x in v] if signed else None
    td = [Decimal(str(x)) for x in t] if signed else None

    A = [[Decimal(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            e = Decimal(str(dots[i][j] * scale)).exp()
            val = a[i] * b[j] * e
            if signed:
                val *= (vd[j] - td[i])
            A[i][j] = val

    S = schur_complement_dec(A, h)
    max_S = max(abs(S[i][j]) for i in range(n) for j in range(n))
    if max_S == 0:
        return [0.0] * n
    S_norm = [[float(S[i][j] / max_S) for j in range(n)] for i in range(n)]
    sv = svd_vals_one_sided_jacobi(S_norm, max_sweeps=60)
    return sv


def test_family(name, n, d, h, B, signed, configs):
    print(f"\n=== {name} (n={n}, d={d}, h={h}, B={B}) ===")
    for cname, (la, lb, Q, K, v, t) in configs:
        sv = eval_exact_tail(la, lb, Q, K, v, t, h, B, signed)
        r_idx = min(n - 1, h + 6)
        sv_str = " ".join(f"{x:.2e}" for x in sv[:min(n - h, 10)])
        print(f"  {cname:28s}: S_norm sv[:10] = {sv_str}")


def make_configs(n, d, h, seed=0):
    rng = random.Random(seed)
    configs = []

    # 1. Extreme random scalings + uniform Q, K, v, t
    configs.append(("extreme_random", (
        [rng.uniform(-40, 40) for _ in range(n)],
        [rng.uniform(-40, 40) for _ in range(n)],
        [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)],
        [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)],
        [rng.uniform(-10, 10) for _ in range(n)],
        [rng.uniform(-10, 10) for _ in range(n)],
    )))

    # 2. Geometric staircase a_i = e^{-5i}, b_j = e^{5j}, geometric t_i, v_j
    configs.append(("staircase_geom_vt", (
        [-5.0 * i for i in range(n)],
        [5.0 * j for j in range(n)],
        [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)],
        [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)],
        [math.exp(-2.0 * j) for j in range(n)],
        [math.exp(-2.0 * i) for i in range(n)],
    )))

    # 3. Interleaved v_j, t_i with huge matched scalings
    configs.append(("interleaved_vt_huge", (
        [4.0 * i for i in range(n)],
        [4.0 * j for j in range(n)],
        [[(i + 1) / n if c == 0 else rng.uniform(-1, 1) for c in range(d)] for i in range(n)],
        [[(j + 1) / n if c == 0 else rng.uniform(-1, 1) for c in range(d)] for j in range(n)],
        [float(j) + 0.001 for j in range(n)],
        [float(i) for i in range(n)],
    )))

    # 4. Multi-scale clusters around h centers
    cq = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(h)]
    ck = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(h)]
    configs.append(("multiscale_h_clusters", (
        [10.0 * (i // h) for i in range(n)],
        [10.0 * (j // h) for j in range(n)],
        [[cq[i % h][c] + (1e-4 ** (i // h)) * rng.uniform(-1, 1) for c in range(d)] for i in range(n)],
        [[ck[j % h][c] + (1e-4 ** (j // h)) * rng.uniform(-1, 1) for c in range(d)] for j in range(n)],
        [rng.uniform(-1, 1) for _ in range(n)],
        [rng.uniform(-1, 1) for _ in range(n)],
    )))

    # 5. Arithmetic progression k_j, Mobius t_i = 1/(1 + exp(q_i))
    q_ap = [rng.uniform(-1, 1) for _ in range(n)]
    configs.append(("ap_k_mobius_t", (
        [rng.uniform(-20, 20) for _ in range(n)],
        [rng.uniform(-20, 20) for _ in range(n)],
        [[q_ap[i] if c == 0 else rng.uniform(-1, 1) for c in range(d)] for i in range(n)],
        [[(j - n / 2) / n if c == 0 else rng.uniform(-1, 1) for c in range(d)] for j in range(n)],
        [1.0 / (1.0 + math.exp(-q_ap[j])) for j in range(n)],
        [1.0 / (1.0 + math.exp(q_ap[i])) for i in range(n)],
    )))

    # 6. Orthogonal/circle vectors in d=2 (or evenly spaced in d=1)
    configs.append(("circle_or_grid", (
        [rng.uniform(-30, 30) for _ in range(n)],
        [rng.uniform(-30, 30) for _ in range(n)],
        [[math.cos(2 * math.pi * i / n) if c == 0 else math.sin(2 * math.pi * i / n) for c in range(d)] for i in range(n)],
        [[math.cos(2 * math.pi * j / n) if c == 0 else math.sin(2 * math.pi * j / n) for c in range(d)] for j in range(n)],
        [math.sin(2 * math.pi * j / n) for j in range(n)],
        [math.sin(2 * math.pi * i / n) for i in range(n)],
    )))

    # 7. Exact rank-h cancellation attempt: v_j = t_i on diagonal blocks
    configs.append(("block_zero_vt", (
        [20.0 if i < n // 2 else -20.0 for i in range(n)],
        [20.0 if j < n // 2 else -20.0 for j in range(n)],
        [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)],
        [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(n)],
        [0.0 + (1e-16 * j if j < n // 2 else 1.0) for j in range(n)],
        [0.0 + (1e-16 * i if i < n // 2 else 1.0) for i in range(n)],
    )))

    return configs


if __name__ == "__main__":
    n = 16
    B = 2.0
    for name, d, h, signed in [
        ("Signed d=1, h=2", 1, 2, True),
        ("Signed d=1, h=4", 1, 4, True),
        ("Unsigned d=2, h=2", 2, 2, False),
        ("Unsigned d=2, h=4", 2, 4, False),
        ("Signed d=2, h=2", 2, 2, True),
        ("Signed d=2, h=4", 2, 4, True),
    ]:
        cfgs = make_configs(n, d, h, seed=100 + h + 10 * d)
        test_family(name, n, d, h, B, signed, cfgs)
