"""Test the Well-Separated Factor Lemma in d=1:
Let X_ij = r_i s_j exp(q_i k_j) (|q_i k_j| <= B), v_j in [1, 2], t_i in [-1, 0] (so v_j - t_i in [1, 3]).
Let A_ij = (v_j - t_i) X_ij.
Optimize to MAXIMIZE sigma_{h'+1}(X) / sigma_{h+1}(A) for h' = h, h+1, h+2, 2h, 2h+1!
Also test the Cauchy-fit hypothesis: try to make r_i s_j exp(q_i k_j) approximate R_h / (v_j - t_i).
"""
from decimal import Decimal, getcontext
import math
import random
from highprec_search import schur_complement_dec

getcontext().prec = 60


def max_schur(A_dec, h):
    S = schur_complement_dec(A_dec, h)
    return max(abs(S[i][j]) for i in range(len(S)) for j in range(len(S)))


def eval_ratio(lr, ls, q, k, v, t, h, h_primes, B=2.0):
    n = len(lr)
    max_dot = max(abs(q[i] * k[j]) for i in range(n) for j in range(n))
    sc = 1.0 if max_dot <= B or max_dot == 0 else B / max_dot
    r = [Decimal(str(x)).exp() for x in lr]
    s = [Decimal(str(x)).exp() for x in ls]
    vd = [Decimal(str(x)) for x in v]
    td = [Decimal(str(x)) for x in t]
    X = [[r[i] * s[j] * Decimal(str(q[i] * k[j] * sc)).exp() for j in range(n)] for i in range(n)]
    A = [[(vd[j] - td[i]) * X[i][j] for j in range(n)] for i in range(n)]
    sA = max_schur(A, h)
    if sA == 0:
        return [float("inf")] * len(h_primes), sA
    res = []
    for hp in h_primes:
        sX = max_schur(X, hp)
        res.append(float(sX / sA))
    return res, sA


def test_pade_and_opt():
    print("=== 1. Testing (h-1, 1) Pade-like cancellation with bounded v in [1,2], t in [-1,0] ===")
    # Note: 1 - eps * x_i * y_j can't be written with v in [1,2], t in [-1,0],
    # UNLESS we try to fit e^{q_i k_j} ~ 1 / (v_j - t_i)!
    # Wait: for small u, w: 1/(1 - u w) = 1 + u w + u^2 w^2 + ... vs e^{u w} = 1 + u w + (1/2) u^2 w^2 + ...
    # Try v_j = 1 + eps * y_j, t_i = -eps * x_i: v_j - t_i = 1 + eps(x_i + y_j)
    # Try general optimization to maximize sX(h') / sA(h)!
    n = 10
    B = 2.0
    for h in [1, 2, 3]:
        h_primes = [h, h + 1, 2 * h, 2 * h + 1]
        best = [0.0] * len(h_primes)
        for target_idx, target_hp in enumerate(h_primes):
            rng = random.Random(300 + 10 * h + target_hp)
            b_val = 0.0
            for rst in range(6):
                lr = [rng.uniform(-15, 15) for _ in range(n)]
                ls = [rng.uniform(-15, 15) for _ in range(n)]
                q = [rng.uniform(-1, 1) for _ in range(n)]
                k = [rng.uniform(-1, 1) for _ in range(n)]
                v = [rng.uniform(1.0, 2.0) for _ in range(n)]
                t = [rng.uniform(-1.0, 0.0) for _ in range(n)]
                if rst == 1:
                    # Tiny q, k
                    q = [1e-4 * (i - n / 2) for i in range(n)]
                    k = [1e-4 * (j - n / 2) for j in range(n)]
                elif rst == 2:
                    # Clustered into h clusters
                    cq = [rng.uniform(-1, 1) for _ in range(h)]
                    ck = [rng.uniform(-1, 1) for _ in range(h)]
                    q = [cq[i % h] + 1e-5 * rng.uniform(-1, 1) for i in range(n)]
                    k = [ck[j % h] + 1e-5 * rng.uniform(-1, 1) for j in range(n)]
                elif rst == 3:
                    # Extreme staircase r, s
                    lr = [4.0 * i for i in range(n)]
                    ls = [-4.0 * j for j in range(n)]
                vals, _ = eval_ratio(lr, ls, q, k, v, t, h, [target_hp], B)
                cur = vals[0]
                for st in range(50):
                    sc = 1.5 * (0.94 ** st)
                    nlr, nls, nq, nk, nv, nt = lr[:], ls[:], q[:], k[:], v[:], t[:]
                    for _ in range(2):
                        w = rng.randrange(6)
                        idx = rng.randrange(n)
                        if w == 0: nlr[idx] = max(-30, min(30, nlr[idx] + rng.gauss(0, sc * 4)))
                        elif w == 1: nls[idx] = max(-30, min(30, nls[idx] + rng.gauss(0, sc * 4)))
                        elif w == 2: nq[idx] += rng.gauss(0, sc * 0.3)
                        elif w == 3: nk[idx] += rng.gauss(0, sc * 0.3)
                        elif w == 4: nv[idx] = max(1.0, min(2.0, nv[idx] + rng.gauss(0, sc * 0.3)))
                        else: nt[idx] = max(-1.0, min(0.0, nt[idx] + rng.gauss(0, sc * 0.3)))
                    nv_list, _ = eval_ratio(nlr, nls, nq, nk, nv, nt, h, [target_hp], B)
                    if nv_list[0] > cur:
                        cur = nv_list[0]
                        lr, ls, q, k, v, t = nlr, nls, nq, nk, nv, nt
                if cur > b_val:
                    b_val = cur
            best[target_idx] = b_val
        s_str = "  ".join(f"h'={hp}: {val:.3e}" for hp, val in zip(h_primes, best))
        print(f"h={h} (n={n}, B={B}): max sX(h')/sA(h) -> {s_str}")


if __name__ == "__main__":
    test_pade_and_opt()
