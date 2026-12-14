"""Test the Splitting Conjecture for Signed d=1:
Given A_ij = a_i b_j (v_j - t_i) exp(q_i k_j) with sigma_{h+1}(A) <= 1,
does there always exist c in R union {infty} (or a pair c1 != c2) such that
M(c1, c2)_ij = a_i (t_i - c2) b_j (v_j - c1) / (c1 - c2) * exp(q_i k_j)
has small sigma_{h'+1}(M(c1, c2)) / sigma_{h+1}(A)?

Let's test diverse adversarial configurations in 60-digit precision (using Schur complement).
"""
from decimal import Decimal, getcontext
import math
import random
from probe_opt import svd_vals_one_sided_jacobi
from highprec_search import schur_complement_dec, make_configs

getcontext().prec = 60


def exact_sigma_approx(A_dec, h):
    """Return max|S| where S is greedy rank-h Schur complement of A_dec.
    Note: sigma_{h+1}(A) <= ||S||_op <= n * max|S|, and for max-vol max|S| <= (h+1)*sigma_{h+1}(A).
    """
    S = schur_complement_dec(A_dec, h)
    return max(abs(S[i][j]) for i in range(len(S)) for j in range(len(S)))


def test_splitting():
    n = 12
    B = 2.0
    for h in [2, 3, 4]:
        print(f"\n=== Testing Splitting Conjecture for Signed d=1, h={h} (n={n}, B={B}) ===")
        cfgs = make_configs(n, 1, h, seed=500 + h)
        # Add an extra adversarial config: 2 blocks with matched t=v=0 and t=v=1, both huge,
        # and clustered q, k!
        rng = random.Random(777 + h)
        la_extra = [30.0 if i < n // 2 else 30.0 for i in range(n)]
        lb_extra = [30.0 if j < n // 2 else 30.0 for j in range(n)]
        eps = 1e-10
        Q_extra = [[(0.0 if i < n // 2 else 1.0) + eps * rng.uniform(-1, 1)] for i in range(n)]
        K_extra = [[(0.0 if j < n // 2 else 1.0) + eps * rng.uniform(-1, 1)] for j in range(n)]
        v_extra = [0.0 if j < n // 2 else 1.0 for j in range(n)]
        t_extra = [0.0 if i < n // 2 else 1.0 for i in range(n)]
        cfgs.append(("two_huge_zero_blocks_clust", (la_extra, lb_extra, Q_extra, K_extra, v_extra, t_extra)))

        # Another: 3 angles with different clustering scales
        la_3 = [25.0, 25.0, 25.0, 25.0, 15.0, 15.0, 15.0, 15.0, 5.0, 5.0, 5.0, 5.0]
        lb_3 = la_3[:]
        scales = [1e-12, 1e-8, 1e-4]
        Q_3 = [[float(i // 4) * 0.5 + scales[i // 4] * rng.uniform(-1, 1)] for i in range(n)]
        K_3 = [[float(j // 4) * 0.5 + scales[j // 4] * rng.uniform(-1, 1)] for j in range(n)]
        v_3 = [float(j // 4) for j in range(n)]
        t_3 = [float(i // 4) for i in range(n)]
        cfgs.append(("three_blocks_diff_scales", (la_3, lb_3, Q_3, K_3, v_3, t_3)))

        for cname, (la, lb, Q, K, v, t) in cfgs:
            dots = [[Q[i][0] * K[j][0] for j in range(n)] for i in range(n)]
            max_dot = max(abs(dots[i][j]) for i in range(n) for j in range(n))
            scale = 1.0 if max_dot <= B or max_dot == 0 else B / max_dot
            a = [Decimal(str(x)).exp() for x in la]
            b = [Decimal(str(x)).exp() for x in lb]
            vd = [Decimal(str(x)) for x in v]
            td = [Decimal(str(x)) for x in t]
            E = [[Decimal(str(dots[i][j] * scale)).exp() for j in range(n)] for i in range(n)]
            A = [[a[i] * b[j] * (vd[j] - td[i]) * E[i][j] for j in range(n)] for i in range(n)]

            sA = exact_sigma_approx(A, h)
            if sA == 0:
                print(f"  {cname:28s}: sA = 0 (exact rank <= h)")
                continue

            # Try candidate single-parameter c in {t_i} U {v_j} U {0}
            cand_c = list(set(td + vd + [Decimal(0)]))
            best_single_h = Decimal("1e1000")
            best_single_2h = Decimal("1e1000")
            for c in cand_c:
                # M1(c)_ij = a_i b_j (v_j - c) E_ij
                M1 = [[a[i] * b[j] * (vd[j] - c) * E[i][j] for j in range(n)] for i in range(n)]
                M2 = [[a[i] * b[j] * (td[i] - c) * E[i][j] for j in range(n)] for i in range(n)]
                v_h = max(exact_sigma_approx(M1, h), exact_sigma_approx(M2, h))
                v_2h = max(exact_sigma_approx(M1, min(n - 1, 2 * h)), exact_sigma_approx(M2, min(n - 1, 2 * h)))
                if v_h < best_single_h:
                    best_single_h = v_h
                if v_2h < best_single_2h:
                    best_single_2h = v_2h

            # Also try pairs (c1, c2) with c1 in vd, c2 in td
            best_pair_h = best_single_h
            for c1 in set(vd[:6]):
                for c2 in set(td[:6]):
                    if c1 == c2:
                        continue
                    diff = c1 - c2
                    M1 = [[a[i] * (td[i] - c2) * b[j] * (vd[j] - c1) / diff * E[i][j] for j in range(n)] for i in range(n)]
                    M2 = [[a[i] * (td[i] - c1) * b[j] * (vd[j] - c2) / diff * E[i][j] for j in range(n)] for i in range(n)]
                    v_h = max(exact_sigma_approx(M1, h), exact_sigma_approx(M2, h))
                    if v_h < best_pair_h:
                        best_pair_h = v_h

            print(f"  {cname:28s}: sA={float(sA):.2e} | best_1param(h)/sA={float(best_single_h/sA):.2e} "
                  f"| best_1param(2h)/sA={float(best_single_2h/sA):.2e} | best_2param(h)/sA={float(best_pair_h/sA):.2e}")


if __name__ == "__main__":
    test_splitting()
