#!/usr/bin/env python3
"""
Sprint A4 verification & falsification suite:
Tests the implicit N x N low-rank trilinear softmax primitive and certifies the exact
obstructions blocking sub-0.5 exponents for position-free Match3 (M = N^4) under:
  1. Asymmetric Zeta ground-set splits (Carmel arXiv:2612.10907; Chan et al. arXiv:2610.42012),
  2. Tensorized base-digit convolution with sparse random support,
  3. 2-copy factorized primes (P = P1 * P2) both untrimmed and trimmed,
  4. Nonlinear / sparse-recovery readout with low-rank masking (Turan obstruction),
  5. Rectangular MM embeddings (Alman-VW arXiv:2610.06783; Karingula-Lovett arXiv:2610.15663).
"""

import itertools
import math
import random
from decimal import Decimal, getcontext

getcontext().prec = 70


def H(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def ent(ps: list[float]) -> float:
    return -sum(p * math.log2(p) for p in ps if p > 1e-15)


# ---------------------------------------------------------------------------
# 1. Constructive check: 4 polynomial softmax heads (+4 transpose) compute
#    Phi = sum_{i,j} X_ij Y_ij Z_ij and gradients G = (X*Y)S, H = (X*Y)^T R
# ---------------------------------------------------------------------------

def test_trilinear_softmax_primitive():
    rng = random.Random(20261213)
    N, W = 12, 3
    U = [[rng.randint(-2, 2) for _ in range(W)] for _ in range(N)]
    V = [[rng.randint(-2, 2) for _ in range(W)] for _ in range(N)]
    P = [[rng.randint(-2, 2) for _ in range(W)] for _ in range(N)]
    Q = [[rng.randint(-2, 2) for _ in range(W)] for _ in range(N)]
    R = [[rng.randint(-2, 2) for _ in range(W)] for _ in range(N)]
    S = [[rng.randint(-2, 2) for _ in range(W)] for _ in range(N)]

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    X = [[dot(U[i], V[j]) for j in range(N)] for i in range(N)]
    Y = [[dot(P[i], Q[j]) for j in range(N)] for i in range(N)]
    Z = [[dot(R[i], S[j]) for j in range(N)] for i in range(N)]

    # Exact targets
    exact_G = [
        [sum(X[i][j] * Y[i][j] * S[j][w] for j in range(N)) for w in range(W)]
        for i in range(N)
    ]
    exact_H = [
        [sum(X[i][j] * Y[i][j] * R[i][w] for i in range(N)) for w in range(W)]
        for j in range(N)
    ]
    exact_Phi = sum(X[i][j] * Y[i][j] * Z[i][j] for i in range(N) for j in range(N))

    # 4 softmax heads with Q_i^{(s1,s2)} = (s1*eps*u_i, s2*eps*p_i), K_j = (v_j, q_j),
    # value V_j = (s_j, 1) plus one anchor row with K=0, V=(0, 1) to recover denominator Z_i.
    # Finite difference: (e^{eps(x+y)} - e^{eps(x-y)} - e^{eps(-x+y)} + e^{eps(-x-y)}) / (4*eps^2) = x*y + O(eps^2).
    eps = Decimal("1e-12")
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

    max_err_G = Decimal(0)
    for i in range(N):
        acc = [Decimal(0)] * W
        for s1, s2, coef in signs:
            ws = [(eps * Decimal(s1 * X[i][j] + s2 * Y[i][j])).exp() for j in range(N)]
            denom = Decimal(1) + sum(ws)  # anchor has weight exp(0) = 1
            anchor_out = Decimal(1) / denom
            for w in range(W):
                head_out = sum(ws[j] * Decimal(S[j][w]) for j in range(N)) / denom
                unnorm = head_out / anchor_out
                acc[w] += Decimal(coef) * unnorm
        for w in range(W):
            est = acc[w] / (Decimal(4) * eps * eps)
            max_err_G = max(max_err_G, abs(est - Decimal(exact_G[i][w])))

    # Transpose 4 heads for H = (X*Y)^T R
    max_err_H = Decimal(0)
    for j in range(N):
        acc = [Decimal(0)] * W
        for s1, s2, coef in signs:
            ws = [(eps * Decimal(s1 * X[i][j] + s2 * Y[i][j])).exp() for i in range(N)]
            denom = Decimal(1) + sum(ws)
            anchor_out = Decimal(1) / denom
            for w in range(W):
                head_out = sum(ws[i] * Decimal(R[i][w]) for i in range(N)) / denom
                unnorm = head_out / anchor_out
                acc[w] += Decimal(coef) * unnorm
        for w in range(W):
            est = acc[w] / (Decimal(4) * eps * eps)
            max_err_H = max(max_err_H, abs(est - Decimal(exact_H[j][w])))

    # Phi recovered from sum_i R_i . G_i
    phi_from_G = sum(R[i][w] * exact_G[i][w] for i in range(N) for w in range(W))
    assert phi_from_G == exact_Phi
    assert max_err_G < Decimal("1e-15") and max_err_H < Decimal("1e-15")
    print(f"[PASS 1] 4+4 polynomial softmax heads compute G=(X*Y)S, H=(X*Y)^T R, Phi exactly (err < 1e-15).")


# ---------------------------------------------------------------------------
# 2. Exact Linear-Algebra Checks: Zeta rank preservation, Tangent Space Lemma,
#    and Turan Mask-Rank Obstruction (over GF(p) for exact rank)
# ---------------------------------------------------------------------------

MOD_P = 1000000007


def gf_rank(mat: list[list[int]]) -> int:
    rows = [row[:] for row in mat]
    m = len(rows)
    n = len(rows[0]) if m else 0
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if rows[i][c] % MOD_P != 0:
                piv = i
                break
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], MOD_P - 2, MOD_P)
        rows[r] = [(x * inv) % MOD_P for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] % MOD_P != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % MOD_P for j in range(n)]
        r += 1
    return r


def matmul_mod(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % MOD_P for j in range(n)] for i in range(m)]


def test_rank_and_tangent_space():
    rng = random.Random(7)
    # 2a. Asymmetric Zeta split rank preservation: rank(zeta_1 F zeta_2^T) == rank(F)
    m1, m2 = 3, 4
    I_sets = list(range(1 << m1))
    J_sets = list(range(1 << m2))
    zeta1 = [[1 if (x & s) == x else 0 for x in I_sets] for s in I_sets]
    zeta2T = [[1 if (y & t) == y else 0 for t in J_sets] for y in J_sets]
    for target_rk in [1, 3, 5]:
        A = [[rng.randrange(1, 50) for _ in range(target_rk)] for _ in I_sets]
        B = [[rng.randrange(1, 50) for _ in J_sets] for _ in range(target_rk)]
        F = matmul_mod(A, B)
        X = matmul_mod(matmul_mod(zeta1, F), zeta2T)
        assert gf_rank(F) == gf_rank(X) == target_rk

    # 2b. Tangent Space Lemma: for R (N x W), S (N x W), check e_i e_j^T in T_{R,S}
    #     iff e_i in col(R) or e_j in col(S).
    N, W = 10, 3
    # Build R with e_0, e_1 in col(R) and 1 dense random col; S with e_2 in col(S) and 2 dense random cols
    R = [[0] * W for _ in range(N)]
    R[0][0] = 1
    R[1][1] = 1
    for i in range(N):
        R[i][2] = rng.randrange(1, 100)
    S = [[0] * W for _ in range(N)]
    S[2][0] = 1
    for i in range(N):
        S[i][1] = rng.randrange(1, 100)
        S[i][2] = rng.randrange(1, 100)

    # Basis for T_{R,S} = {A S^T + R B^T}: dim = 2*N*W - W^2 = 51
    basis = []
    for i in range(N):
        for w in range(W):
            # e_i s_w^T
            vec = [0] * (N * N)
            for j in range(N):
                vec[i * N + j] = S[j][w]
            basis.append(vec)
    for j in range(N):
        for w in range(W):
            # r_w e_j^T
            vec = [0] * (N * N)
            for i in range(N):
                vec[i * N + j] = R[i][w]
            basis.append(vec)
    dim_T = gf_rank(basis)
    assert dim_T == 2 * N * W - W * W

    readable = []
    for i in range(N):
        for j in range(N):
            vec = [0] * (N * N)
            vec[i * N + j] = 1
            if gf_rank(basis + [vec]) == dim_T:
                readable.append((i, j))
    expected = [(i, j) for i in range(N) for j in range(N) if (i in (0, 1)) or (j == 2)]
    assert readable == expected
    assert len(readable) <= 2 * W * N

    # 2c. Turan Mask-Rank Obstruction: any matrix M with nonzero diagonal on k indices
    #     and <= s off-diagonal nonzeros per row has rank(M) >= ceil(k / (2*s + 1)).
    for k, s in [(30, 2), (40, 3), (50, 4)]:
        for _ in range(10):
            M = [[0] * k for _ in range(k)]
            for i in range(k):
                M[i][i] = rng.randrange(1, 100)
                others = [j for j in range(k) if j != i]
                for j in rng.sample(others, s):
                    M[i][j] = rng.randrange(1, 100)
            rk = gf_rank(M)
            assert rk >= math.ceil(k / (2 * s + 1))

    print(
        f"[PASS 2] Zeta rank-preservation, Tangent Space Lemma ({len(readable)}/{N*N} readable cells = "
        f"exactly 2 rows U 1 col), and Turan rank >= ceil(k/(2s+1)) verified."
    )


# ---------------------------------------------------------------------------
# 3. Verify Summed-Copy-1 Collapse in 2-Copy Carmel:
#    Summing (f*g)(Z1 U Z2) over all Z1 with w1(Z1)=c1 collapses FP filter from 1/P1^2 to 1/P1.
# ---------------------------------------------------------------------------

def test_summed_copy1_collapse():
    rng = random.Random(12345)
    # Copy 1: m1 = 7, r1 = 1, 2r1 = 2, P1 = 7.
    # For a fixed non-solution pair (a', b') with a' + b' == c mod P1:
    # - Individual Z1: hits a specific Z1={x,y} (with w1(Z1)=c1) iff w1(x)=a1 or w1(y)=a1 (~ 2/P1).
    # - Summed over ALL Z1 with w1(Z1)=c1: hits with same count as a true triple (conditional on a'+b'==c mod P1)!
    m1, P1 = 7, 7
    trials = 4000
    ind_hits = 0
    sum_hits = 0
    true_sum_hits = 0
    for _ in range(trials):
        lam = [rng.randrange(P1) for _ in range(m1)]
        a, b = 1, 2
        c = (a + b) % P1
        # False positive (a', b') with a' + b' == c mod P1, but a' != a
        ap, bp = 4, 6  # 4 + 6 = 10 == 3 == c mod 7
        # Find all disjoint pairs (x, y) for true (a, b) and for false (a', b')
        true_Z1 = set()
        fp_Z1 = set()
        for x in range(m1):
            for y in range(m1):
                if x == y:
                    continue
                if lam[x] == a and lam[y] == b:
                    true_Z1.add((min(x, y), max(x, y)))
                if lam[x] == ap and lam[y] == bp:
                    fp_Z1.add((min(x, y), max(x, y)))
        if true_Z1:
            true_sum_hits += 1
            z_star = next(iter(true_Z1))
            if z_star in fp_Z1:
                ind_hits += 1
        if fp_Z1:
            sum_hits += 1
    p_ind_cond = ind_hits / true_sum_hits  # ~ 2 / P1
    p_sum_cond = sum_hits / trials         # ~ same as true_sum_hits / trials!
    p_true = true_sum_hits / trials
    assert abs(p_sum_cond - p_true) < 0.03
    assert p_ind_cond < 0.45 * p_sum_cond  # individual Z1 filters by ~2/P1; summing destroys it!
    print(
        f"[PASS 3] Summed Copy-1 collapse verified (P1={P1}): P(true)={p_true:.3f}, "
        f"P(FP | mod P1, summed Z1)={p_sum_cond:.3f} (no filter!), "
        f"P(FP | mod P1, individual Z1*)={p_ind_cond:.3f} (~2/P1)."
    )


# ---------------------------------------------------------------------------
# 4. Exact Exponent Audit Across All Trimmed / 2-Copy / Base-r Regimes
# ---------------------------------------------------------------------------

def test_exponent_audit():
    # 4a. Regime A (base r=2): mod P1 (N^w) + trimmed Carmel Copy 2 with C(m2, 2r2) = N^{2-w}
    best_A_opt = 999.0
    best_A_real = 999.0
    for iw in range(1, 50):
        w = iw * 0.01
        B = 2.0 - w
        for ir in range(1, 77):
            rho = ir * 0.01
            hr = H(rho)
            if rho >= hr:
                continue
            dA = B * (2 * H(rho / 2) - hr - rho) / (2 * hr)
            dC = B * (1.0 - rho / hr) / 2.0
            # Factor-production blowup if |A2| = C(m2, r2) > N:
            A2_exp = B * H(rho / 2) / hr
            fp_cost = w + max(0.0, A2_exp - 1.0)
            if B / hr <= 1.0:
                hi_per_Z = 0.0
            else:
                lo, hi = 0.0, 0.5
                for _ in range(40):
                    mid = (lo + hi) / 2
                    if B * H(mid) / hr <= 1.0:
                        lo = mid
                    else:
                        hi = mid
                th = min(lo, rho)
                hi_per_Z = B * rho * (1.0 if th < rho / 2 else H(th / rho)) / hr
            best_A_opt = min(best_A_opt, max(w, dA, dC + hi_per_Z))
            best_A_real = min(best_A_real, max(fp_cost, w + dC + hi_per_Z))

    # 4b. Regime A (base r=3, symmetric p01=p10, p02=p20 coarse grid + local check)
    def base3_level_ent(mu):
        if mu <= 0 or mu >= 2:
            return 0.0
        lo, hi = 0.0, 1e4
        for _ in range(50):
            t = (lo + hi) / 2
            if (t + 2 * t * t) / (1 + t + t * t) < mu:
                lo = t
            else:
                hi = t
        t = (lo + hi) / 2
        Z = 1 + t + t * t
        return ent([1 / Z, t / Z, t * t / Z])

    def base3_sub_ent(z1, z2, mu):
        if mu <= 0 or mu >= z1 + 2 * z2:
            return 0.0
        lo, hi = 0.0, 1e4
        for _ in range(50):
            t = (lo + hi) / 2
            val = z1 * (t / (1 + t)) + z2 * ((t + 2 * t * t) / (1 + t + t * t))
            if val < mu:
                lo = t
            else:
                hi = t
        t = (lo + hi) / 2
        e1 = ent([1 / (1 + t), t / (1 + t)]) if z1 > 0 else 0.0
        e2 = ent([1 / (1 + t + t * t), t / (1 + t + t * t), t * t / (1 + t + t * t)]) if z2 > 0 else 0.0
        return z1 * e1 + z2 * e2

    rng = random.Random(99)
    best_r3_opt = 999.0
    for w in [0.45, 0.49]:
        B = 2.0 - w
        for _ in range(5000):
            raw = [-math.log(rng.random()) for _ in range(6)]
            s = sum(raw)
            p00, p01, p10, p02, p20, p11 = [x / s for x in raw]
            z0, z1, z2 = p00, p01 + p10, p02 + p20 + p11
            Hz = ent([z0, z1, z2])
            Hx = ent([p00 + p01 + p02, p10 + p11, p20])
            Hy = ent([p00 + p10 + p20, p01 + p11, p02])
            Hp = ent([p00, p01, p10, p02, p20, p11])
            if Hz < 1e-6 or Hp > 2 * Hz:
                continue
            dA = B * (Hx - 0.5 * Hp) / Hz
            dB = B * (Hy - 0.5 * Hp) / Hz
            dC = B * (Hz - 0.5 * Hp) / Hz
            if max(w, dA, dB, dC) >= best_r3_opt:
                continue
            if B * math.log2(3) / Hz <= 1.0:
                hi_per_Z = 0.0
            else:
                lo, hi = 0.0, 1.0
                for _ in range(30):
                    mid = (lo + hi) / 2
                    if B * base3_level_ent(mid) / Hz <= 1.0:
                        lo = mid
                    else:
                        hi = mid
                mu_s = lo
                if mu_s <= 0.5 * z1 + z2:
                    hi_per_Z = B * (z1 + z2 * math.log2(3)) / Hz
                elif mu_s >= z1 + 2 * z2:
                    hi_per_Z = 0.0
                else:
                    hi_per_Z = B * base3_sub_ent(z1, z2, mu_s) / Hz
            best_r3_opt = min(best_r3_opt, max(w, dA, dB, dC + hi_per_Z))

    # 4c. Regime B: P1*P2 = N^2 (sum over Q_c)
    best_B = 999.0
    for iw in range(1, 50):
        w = iw * 0.01
        for ir in range(1, 99):
            rho = ir * 0.01
            hr = H(rho)
            m2 = (4.0 - 2.0 * w) / (hr + rho)
            dA = m2 * H(rho / 2) - (2.0 - w)
            dC = m2 * hr - (2.0 - w)
            lo, hi = 0.0, 0.5
            for _ in range(35):
                mid = (lo + hi) / 2
                if m2 * H(mid) <= 1.0:
                    lo = mid
                else:
                    hi = mid
            th = min(lo, rho)
            hi_per_Z = m2 * rho * (1.0 if th < rho / 2 else H(th / rho))
            best_B = min(best_B, max(w, dA, dC + hi_per_Z))

    assert 0.840 < best_A_opt < 0.845
    assert 1.120 < best_A_real < 1.135
    assert best_r3_opt > 0.90
    assert 1.505 < best_B < 1.515
    print(
        f"[PASS 4] Trimmed exponents certified: Regime A r=2 opt={best_A_opt:.4f}, real={best_A_real:.4f}; "
        f"r=3 opt={best_r3_opt:.4f}; Regime B (P1*P2=N^2)={best_B:.4f} (all >> 0.5)."
    )


if __name__ == "__main__":
    test_trilinear_softmax_primitive()
    test_rank_and_tangent_space()
    test_summed_copy1_collapse()
    test_exponent_audit()
    print("\nALL SPRINT A4 VERIFICATION & FALSIFICATION CHECKS PASSED.")
