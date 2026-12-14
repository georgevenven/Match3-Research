"""Attempt to break the 1-Parameter Splitting Conjecture and the Positive Sum Splitting Conjecture:
For A_ij = a_i b_j (v_j - t_i) exp(q_i k_j) (d=1, |q_i k_j| <= B):
Try to MAXIMIZE:
  R_split(A) := min_{c in cand} sigma_{h'+1}(M(D_v - c I)) / sigma_{h+1}(A)
Also test the Positive Sum case (v_j > 0, t_i > 0, P_ij = a_i b_j (v_j + t_i) exp(q_i k_j)):
Try to MAXIMIZE:
  R_pos(P) := min(sigma_{h'+1}(M D_v), sigma_{h'+1}(D_t M)) / sigma_{h+1}(P).
Uses 50-digit Decimal Schur complement for zero roundoff error.
"""
from decimal import Decimal, getcontext
import math
import random
from highprec_search import schur_complement_dec

getcontext().prec = 50


def max_schur(A_dec, h):
    S = schur_complement_dec(A_dec, h)
    return max(abs(S[i][j]) for i in range(len(S)) for j in range(len(S)))


def eval_pos_split(la, lb, q, k, lv, lt, h, h_prime, B=2.0):
    n = len(la)
    max_dot = max(abs(q[i] * k[j]) for i in range(n) for j in range(n))
    sc = 1.0 if max_dot <= B or max_dot == 0 else B / max_dot
    a = [Decimal(str(x)).exp() for x in la]
    b = [Decimal(str(x)).exp() for x in lb]
    v = [Decimal(str(x)).exp() for x in lv]
    t = [Decimal(str(x)).exp() for x in lt]
    E = [[Decimal(str(q[i] * k[j] * sc)).exp() for j in range(n)] for i in range(n)]
    P = [[a[i] * b[j] * (v[j] + t[i]) * E[i][j] for j in range(n)] for i in range(n)]
    M1 = [[a[i] * b[j] * v[j] * E[i][j] for j in range(n)] for i in range(n)]
    M2 = [[a[i] * b[j] * t[i] * E[i][j] for j in range(n)] for i in range(n)]
    sP = max_schur(P, h)
    if sP == 0:
        return 0.0
    s1 = max_schur(M1, h_prime)
    s2 = max_schur(M2, h_prime)
    return float(min(s1, s2) / sP)


def search_pos_split(n=10, h=2, h_prime=2, B=2.0, seed=42):
    rng = random.Random(seed)
    best = 0.0
    best_state = None
    for rst in range(8):
        la = [rng.uniform(-15, 15) for _ in range(n)]
        lb = [rng.uniform(-15, 15) for _ in range(n)]
        q = [rng.uniform(-1, 1) for _ in range(n)]
        k = [rng.uniform(-1, 1) for _ in range(n)]
        lv = [rng.uniform(-15, 15) for _ in range(n)]
        lt = [rng.uniform(-15, 15) for _ in range(n)]
        if rst == 1:
            # Two-scale adversarial
            lv = [20.0 if j < n // 2 else -20.0 for j in range(n)]
            lt = [-20.0 if i < n // 2 else 20.0 for i in range(n)]
            la = [10.0 if i < n // 2 else -10.0 for i in range(n)]
            lb = [-10.0 if j < n // 2 else 10.0 for j in range(n)]
        elif rst == 2:
            # Graded staircase
            lv = [5.0 * j for j in range(n)]
            lt = [5.0 * i for i in range(n)]
            la = [-5.0 * i for i in range(n)]
            lb = [-5.0 * j for j in range(n)]
        elif rst == 3:
            # Clustered q on first half, clustered k on second half!
            q = [1e-6 * i if i < n // 2 else rng.uniform(0.5, 1.0) for i in range(n)]
            k = [rng.uniform(0.5, 1.0) if j < n // 2 else 1e-6 * j for j in range(n)]
            lv = [20.0 if j < n // 2 else -20.0 for j in range(n)]
            lt = [-20.0 if i < n // 2 else 20.0 for i in range(n)]

        cur = eval_pos_split(la, lb, q, k, lv, lt, h, h_prime, B)
        for st in range(60):
            sc = 1.5 * (0.95 ** st)
            nla, nlb, nq, nk, nlv, nlt = la[:], lb[:], q[:], k[:], lv[:], lt[:]
            for _ in range(2):
                w = rng.randrange(6)
                idx = rng.randrange(n)
                if w == 0: nla[idx] = max(-30, min(30, nla[idx] + rng.gauss(0, sc * 4)))
                elif w == 1: nlb[idx] = max(-30, min(30, nlb[idx] + rng.gauss(0, sc * 4)))
                elif w == 2: nq[idx] += rng.gauss(0, sc * 0.4)
                elif w == 3: nk[idx] += rng.gauss(0, sc * 0.4)
                elif w == 4: nlv[idx] = max(-30, min(30, nlv[idx] + rng.gauss(0, sc * 4)))
                else: nlt[idx] = max(-30, min(30, nlt[idx] + rng.gauss(0, sc * 4)))
            val = eval_pos_split(nla, nlb, nq, nk, nlv, nlt, h, h_prime, B)
            if val > cur:
                cur = val
                la, lb, q, k, lv, lt = nla, nlb, nq, nk, nlv, nlt
        if cur > best:
            best = cur
            best_state = (la, lb, q, k, lv, lt)
    print(f"POS SPLIT (n={n}, h={h}, h'={h_prime}): max min(s(M1),s(M2))/s(P) = {best:.3e}")
    return best, best_state


if __name__ == "__main__":
    # First check the exact rst==3 construction directly!
    for h_prime in [2, 3, 4]:
        search_pos_split(n=10, h=2, h_prime=h_prime, B=2.0, seed=100 + h_prime)
