#!/usr/bin/env python3
"""
Falsifiable pure-Python checks for HighScore new theorems at m = Theta(log N):
  - Theorem 1: Factored Taylor approximation + shifted-anchor curvature bound
    under unbounded longitudinal spread and m-D transverse perturbation.
  - Theorem 2: Beta-polynomial cluster isolator I_t(u) * T_d with gap cancellation
    (5*delta/G)^{t-d} for unbounded inter-cluster gaps G up to 10^12,
    multiscale 4-cluster hierarchical tree vs naive Lagrange blowup,
    and quadratic variance tie-detector V(q, theta) with zero-leakage Sub-branch 2.
  - Theorem 3: Dimension-free Bochner signed-importance RFF + Jensen centroid centering
    across m in {10, 50, 200} at B_2 = c ln N.
  - Theorem 4: Dimension-free multivariate cyclotomic prime-residue kernel lemma
    on {0, ..., U}^m (and exact vanishing at U=1, M_0 = O(log N)).
"""

import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def norm2(a):
    return math.sqrt(sum(x * x for x in a))


def beta_isolator_coeffs(t: int):
    B_tt = Fraction(math.factorial(t - 1) ** 2, math.factorial(2 * t - 1))
    coeffs = [Fraction(0)] * (2 * t)
    for j in range(t):
        coeffs[t + j] = Fraction((-1) ** j * math.comb(t - 1, j), t + j) / B_tt
    return coeffs


def eval_poly_decimal(coeffs, x: Decimal) -> Decimal:
    acc = Decimal(0)
    for c in reversed(coeffs):
        acc = acc * x + Decimal(c.numerator) / Decimal(c.denominator)
    return acc


def eval_taylor_exp_decimal(x: Decimal, d: int) -> Decimal:
    acc = Decimal(1)
    term = Decimal(1)
    for k in range(1, d):
        term = term * x / Decimal(k)
        acc += term
    return acc


def test_theorem_1():
    print("=== Test T1: Factored Taylor + Shifted-Anchor Curvature (Unbounded Longitudinal Spread) ===")
    rng = random.Random(101)
    getcontext().prec = 60
    m = 30
    N = 128
    B_perp = 1.5
    d_par = 95    # e * 20 ~ 55, so d_par = 95 gives 20^95 / 95! < 1e-24!
    d_perp = 20   # 1.5^20 / 20! < 1e-14

    # Unbounded longitudinal keys spanning [0, 10^9]
    k_par = [1e9] + [1e9 - rng.uniform(0.0, 20.0) for _ in range(9)] + [
        1e9 - rng.uniform(1e4, 1e9) for _ in range(N - 10)
    ]
    u_q = 1.0

    # m-D transverse keys and query with |q_perp . (k_perp(z) - k_perp(z0))| <= B_perp
    k_perp = []
    for _ in range(N):
        vec = [rng.gauss(0.0, 1.0) for _ in range(m)]
        nrm = norm2(vec)
        k_perp.append([x / nrm for x in vec])
    q_perp = [rng.gauss(0.0, 1.0) for _ in range(m)]
    qn = norm2(q_perp)
    q_perp = [0.5 * B_perp * x / qn for x in q_perp]
    y_perp = [dot([a - b for a, b in zip(k_perp[i], k_perp[0])], q_perp) for i in range(N)]
    assert max(abs(y) for y in y_perp) <= B_perp + 1e-12

    cutoff = B_perp + 30.0
    max_err = Decimal(0)
    for i in range(N):
        x_par = u_q * (k_par[0] - k_par[i])
        xd = Decimal(str(x_par))
        yd = Decimal(str(y_perp[i]))
        exact_w = (-xd + yd).exp() if x_par < 1000 else Decimal(0)
        if x_par <= cutoff:
            p_par = eval_taylor_exp_decimal(-xd, d_par)
            p_perp = eval_taylor_exp_decimal(yd, d_perp)
            approx_w = p_par * p_perp
        else:
            approx_w = Decimal(0)
        err = abs(exact_w - approx_w)
        if err > max_err:
            max_err = err
    assert max_err < Decimal("1e-12"), f"max_err={max_err}"

    # Verify shifted-anchor curvature bound and 5-direction basis lemma over 50 random trials
    min_ratio_g = float("inf")
    min_ratio_dir = float("inf")
    for _ in range(50):
        w_raw = [1.0] + [math.exp(rng.uniform(-5.0, B_perp)) for _ in range(N - 2)] + [1e-6]
        w_max = max(w_raw)
        w_tilde = [w / w_max for w in w_raw]
        rho = 1.0 - min(w_tilde)
        assert rho > 0.5
        v = [rng.uniform(-10.0, 10.0) for _ in range(N)]
        mults = [rng.randint(1, 5) for _ in range(N)]
        f_val = sum(mi * wi * vi for mi, wi, vi in zip(mults, w_tilde, v)) / sum(
            mi * wi for mi, wi in zip(mults, w_tilde)
        )
        G_sig = max(wi * abs(vi - v[0]) for wi, vi in zip(w_tilde, v))
        g = [wi * (vi - f_val) for wi, vi in zip(w_tilde, v)]
        max_g = max(abs(gi) for gi in g)
        min_ratio_g = min(min_ratio_g, max_g / (G_sig / (1.0 + math.exp(B_perp))))

        i_max = max(range(N), key=lambda i: w_tilde[i])
        i_min = min(range(N), key=lambda i: w_tilde[i])
        # Build 2-vector basis from (w_i - w_{i_min}, w_i v_i - w_{i_min} v_{i_min}) maximizing 2x2 det
        pts = [(w_tilde[i], w_tilde[i] * v[i]) for i in range(N)]
        # Exact max-volume pair over all pairs (a, b) with anchor i_min (for N=128 use exact max over all pairs)
        # More cleanly: pick pair (a1, b1) of max norm, then pair (a2, b2) maximizing |det| with (a1, b1)
        diffs = [(pts[i][0] - pts[i_min][0], pts[i][1] - pts[i_min][1]) for i in range(N)]
        b1 = max(range(N), key=lambda i: diffs[i][0] ** 2 + diffs[i][1] ** 2)
        b2 = max(range(N), key=lambda i: abs(diffs[b1][0] * diffs[i][1] - diffs[b1][1] * diffs[i][0]))
        # Basis differences: p = e_{i_max} - e_{i_min}, q_k = e_{b_k} - e_{i_min}
        def dir_dots(coeffs_dict):
            dw = sum(c * w_tilde[idx] for idx, c in coeffs_dict.items())
            dg = sum(c * g[idx] for idx, c in coeffs_dict.items())
            return abs(dw), abs(dg)

        def add_dicts(d1, d2, sgn):
            out = dict(d1)
            for k_idx, val in d2.items():
                out[k_idx] = out.get(k_idx, 0.0) + sgn * val
            return out

        p_d = {i_max: 1.0, i_min: -1.0}
        cands = [p_d]
        for b_idx in (b1, b2):
            q_d = {b_idx: 1.0, i_min: -1.0}
            cands.append(add_dicts(p_d, q_d, 1.0))
            cands.append(add_dicts(p_d, q_d, -1.0))
        best_dg = 0.0
        for cd in cands:
            dw, dg = dir_dots(cd)
            if dw >= rho / 2.0 - 1e-12:
                best_dg = max(best_dg, dg)
        min_ratio_dir = min(min_ratio_dir, best_dg / (G_sig * math.exp(-B_perp) / 8.0))

    assert min_ratio_g >= 1.0 - 1e-9
    assert min_ratio_dir >= 1.0 - 1e-9
    print(
        f"  Factored Taylor max_err={float(max_err):.2e} at total spread=1e9, m={m}, B_perp={B_perp}; "
        f"curvature min_ratio_g={min_ratio_g:.3f}, min_ratio_dir={min_ratio_dir:.3f} -> PASS"
    )


def test_theorem_2():
    print("\n=== Test T2: Beta-Polynomial Cluster Isolator + Gap Cancellation + Variance Tie-Test ===")
    getcontext().prec = 300
    delta = Decimal("0.5")
    d_delta = 14
    t = 22
    coeffs = beta_isolator_coeffs(t)

    print("  Checking gap cancellation as G grows from 20 to 1e12:")
    prev_leak = None
    for G_val in [20, 100, 10**4, 10**8, 10**12]:
        G = Decimal(G_val)
        u_c1 = delta / G
        I_c1 = eval_poly_decimal(coeffs, u_c1)
        T_c1 = eval_taylor_exp_decimal(-G + delta, d_delta)
        leak = abs(I_c1 * T_c1)

        u_c2 = Decimal(1) - delta / G
        I_c2 = eval_poly_decimal(coeffs, u_c2)
        T_c2 = eval_taylor_exp_decimal(-delta, d_delta)
        err_c2 = abs(I_c2 * T_c2 - (-delta).exp())

        if prev_leak is not None:
            assert leak < prev_leak
        prev_leak = leak
        assert leak < Decimal("1e-12") and err_c2 < Decimal("1e-12")
        print(
            f"    G={G_val:<12d}: |I_t(u)*T_d(s-s2)| on C1 = {float(leak):.3e}, "
            f"error on C2 = {float(err_c2):.3e}"
        )

    # 4-cluster multiscale (0, 10, 20, 10^10) with eps = 0.01
    mu4 = Decimal(10**10)
    eps = Decimal("0.01")
    s4 = mu4 + eps
    L2_naive_4 = (
        ((s4 - Decimal(0)) / Decimal(10))
        * ((s4 - Decimal(20)) / Decimal(-10))
        * ((s4 - mu4) / (Decimal(10) - mu4))
    )
    c_out = beta_isolator_coeffs(18)
    c_in = beta_isolator_coeffs(4)
    phi_out_s4 = Decimal(1) - eval_poly_decimal(c_out, (s4 - Decimal(10)) / (mu4 - Decimal(10)))
    L_in_s4 = ((s4 - Decimal(0)) / Decimal(10)) * ((s4 - Decimal(20)) / Decimal(-10))
    hier_s4 = abs(phi_out_s4 * eval_poly_decimal(c_in, L_in_s4))

    s2 = Decimal(10) + eps
    phi_out_s2 = Decimal(1) - eval_poly_decimal(c_out, (s2 - Decimal(10)) / (mu4 - Decimal(10)))
    L_in_s2 = ((s2 - Decimal(0)) / Decimal(10)) * ((s2 - Decimal(20)) / Decimal(-10))
    hier_err_s2 = abs(phi_out_s2 * eval_poly_decimal(c_in, L_in_s2) - Decimal(1))

    assert abs(L2_naive_4) > Decimal("9e5")
    assert hier_s4 < Decimal("1e-20") and hier_err_s2 < Decimal("1e-12")
    print(
        f"  4-cluster multiscale (0,10,20,1e10): naive |L2(1e10+0.01)|={float(abs(L2_naive_4)):.2e} (BLOWUP!), "
        f"hierarchical |Psi_2|={float(hier_s4):.2e}, target err={float(hier_err_s2):.2e} -> PASS"
    )

    # Sub-branch 2: G = 1000, v == theta on C2, mixed values on C1
    G_huge = Decimal(1000)
    scores_c2 = [G_huge + Decimal(k) * Decimal("0.05") for k in range(-5, 6)]
    scores_c1 = [Decimal(k) * Decimal("0.05") for k in range(-5, 6)]
    vals_c2 = [Decimal("3.0")] * len(scores_c2)
    vals_c1 = [Decimal("3.0") + Decimal(k) * Decimal("0.1") for k in range(-5, 6)]
    vals_c1[-1] += Decimal("0.001")
    theta = Decimal("3.0")

    all_s = scores_c2 + scores_c1
    all_v = vals_c2 + vals_c1
    V_stat = sum(
        eval_poly_decimal(coeffs, s / G_huge) * ((v - theta) ** 2)
        for s, v in zip(all_s, all_v)
    )
    S1_exact = sum(s.exp() * (v - theta) for s, v in zip(scores_c1, vals_c1))
    N1_approx = sum(
        (Decimal(1) - eval_poly_decimal(coeffs, s / G_huge))
        * eval_taylor_exp_decimal(s, d_delta)
        * (v - theta)
        for s, v in zip(all_s, all_v)
    )
    assert abs(V_stat) < Decimal("1e-30")
    assert abs(N1_approx - S1_exact) < Decimal("1e-12")
    assert (N1_approx > 0) == (S1_exact > 0)
    print(
        f"  Sub-branch 2 (G=1000, v=theta on C2): V_stat={float(abs(V_stat)):.2e}, "
        f"|N1 - S1|={float(abs(N1_approx - S1_exact)):.2e}, exact sign recovered -> PASS"
    )


def test_theorem_3():
    print("\n=== Test T3: Dimension-Free Bochner Signed-Importance RFF + Jensen Centering ===")
    rng = random.Random(303)
    N = 96
    c = 0.25
    B2 = c * math.log(N)
    R = 1200  # fixed R across m = 10, 50, 200 to test dimension independence!

    for m in [10, 50, 200]:
        keys = [[rng.gauss(0.0, 1.0) for _ in range(m)] for _ in range(N)]
        # Center keys so k_bar = 0
        mean_k = [sum(keys[i][d] for i in range(N)) / N for d in range(m)]
        keys = [[keys[i][d] - mean_k[d] for d in range(m)] for i in range(N)]
        max_kn = max(norm2(k) for k in keys)
        scale_k = math.sqrt(B2) / max_kn
        keys = [[x * scale_k for x in k] for k in keys]

        n_q = 20
        queries = []
        for _ in range(n_q):
            q = [rng.gauss(0.0, 1.0) for _ in range(m)]
            qn = norm2(q)
            queries.append([x * math.sqrt(B2) / qn for x in q])

        v = [rng.uniform(-1.0, 1.0) for _ in range(N)]
        exact_num = []
        exact_Z = []
        for q in queries:
            ws = [math.exp(dot(q, k)) for k in keys]
            Z = sum(ws)
            assert Z >= N - 1e-9
            exact_Z.append(Z)
            exact_num.append(sum(w * vi for w, vi in zip(ws, v)))

        exp_k = [math.exp(0.5 * sum(x * x for x in k)) for k in keys]
        exp_q = [math.exp(0.5 * sum(x * x for x in q)) for q in queries]

        approx_num = [0.0] * n_q
        approx_Z = [0.0] * n_q
        for _r in range(R):
            w_vec = [rng.gauss(0.0, 1.0) for _ in range(m)]
            s_cv = 0.0
            s_sv = 0.0
            s_c1 = 0.0
            s_s1 = 0.0
            for i in range(N):
                ang = dot(keys[i], w_vec)
                ek = exp_k[i]
                ca = ek * math.cos(ang)
                sa = ek * math.sin(ang)
                s_c1 += ca
                s_s1 += sa
                s_cv += ca * v[i]
                s_sv += sa * v[i]
            for qi in range(n_q):
                ang = dot(queries[qi], w_vec)
                cq = math.cos(ang)
                sq = math.sin(ang)
                approx_num[qi] += cq * s_cv + sq * s_sv
                approx_Z[qi] += cq * s_c1 + sq * s_s1

        norm_errs = []
        mean_errs = []
        for qi in range(n_q):
            an = (exp_q[qi] / R) * approx_num[qi]
            az = (exp_q[qi] / R) * approx_Z[qi]
            norm_errs.append(abs(an - exact_num[qi]) / exact_Z[qi])
            mean_errs.append(abs(an / az - exact_num[qi] / exact_Z[qi]))

        theory_sd = math.exp(B2) / math.sqrt(R)
        assert max(norm_errs) < 6.0 * theory_sd
        print(
            f"  m={m:3d}, N={N}, B2={B2:.2f} (c={c}), R={R}: min(Z/N)={min(exact_Z)/N:.3f}, "
            f"max|err|/Z={max(norm_errs):.4f} (e^B2/sqrt(R)={theory_sd:.4f}), "
            f"max|mean_err|={max(mean_errs):.4f} -> PASS"
        )


def primes_up_to(limit: int):
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            for mult in range(p * p, limit + 1, p):
                sieve[mult] = False
    return [p for p, ok in enumerate(sieve) if ok]


def matrix_rank_rational_mod(rows, ncols, mod=1000000007):
    """Exact rank over F_mod (with large prime mod, gives lower bound on Q-rank; for 0-1 matrices exact w.h.p.)."""
    mat = [[x % mod for x in row] for row in rows]
    rank = 0
    for col in range(ncols):
        piv = None
        for r in range(rank, len(mat)):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = pow(mat[rank][col], mod - 2, mod)
        piv_row = mat[rank]
        for r in range(rank + 1, len(mat)):
            factor = mat[r][col]
            if factor != 0:
                mult = (factor * inv) % mod
                row_r = mat[r]
                for c_idx in range(col, ncols):
                    row_r[c_idx] = (row_r[c_idx] - mult * piv_row[c_idx]) % mod
        rank += 1
    return rank


def test_theorem_4():
    print("\n=== Test T4: Dimension-Free Multivariate Cyclotomic Prime-Residue Kernel ===")
    # Part 4a: Binary hypercube {0,1}^m alternating subcube P(X) = prod_{j=1}^k (1 - X_j)
    for m in [4, 8, 12]:
        k = min(m, 5)
        s = 2 ** k
        keys = [[(idx >> b) & 1 if b < k else 0 for b in range(m)] for idx in range(s)]
        coeffs = [(-1) ** sum(pt) for pt in keys]
        rng = random.Random(400 + m)
        for _ in range(15):
            w = [rng.randint(-3, 3) for _ in range(m)]
            proj = [dot(pt, w) for pt in keys]
            for r in range(k):
                assert sum(c * (p ** r) for c, p in zip(coeffs, proj)) == 0
        w1 = [1] * m
        val_k = sum(c * (dot(pt, w1) ** k) for c, pt in zip(coeffs, keys))
        assert abs(val_k) == math.factorial(k)

    # Part 4b: General integer lattice {0, ..., U}^m across m = 2, 6, 12
    for m in [2, 6, 12]:
        rng = random.Random(500 + m)
        U = 200
        s = 48
        key_set = set()
        while len(key_set) < s:
            key_set.add(tuple(rng.randint(0, U) for _ in range(m)))
        keys = list(key_set)

        ps = primes_up_to(47)  # t = 15 primes
        t = len(ps)
        rows = []
        for p in ps:
            buckets = {}
            for idx, pt in enumerate(keys):
                r = tuple(x % p for x in pt)
                buckets.setdefault(r, []).append(idx)
            for idxs in buckets.values():
                row = [0] * s
                for idx in idxs:
                    row[idx] = 1
                rows.append(row)

        # Compute Gram matrix G = A^T A off-diagonal entries directly
        max_off = 0
        frob_sq = 0
        for i in range(s):
            for j in range(i + 1, s):
                # Count primes p dividing ALL coordinates of keys[i] - keys[j]
                cnt = 0
                for p in ps:
                    if all((keys[i][d] - keys[j][d]) % p == 0 for d in range(m)):
                        cnt += 1
                if cnt > max_off:
                    max_off = cnt
                frob_sq += 2 * cnt * cnt

        rank_A = matrix_rank_rational_mod(rows, s)
        nullity = s - rank_A
        gram_bound = frob_sq / (t * t)
        theory_bound = s * (s - 1) * (math.log2(U) ** 2) / (t * t)
        assert max_off <= math.log2(U) + 1e-9
        assert nullity <= gram_bound + 1e-9 <= theory_bound + 1e-9
        print(
            f"  m={m:2d}, s={s}, U={U}, t={t} primes: max_off_diag={max_off} (<= log2 U={math.log2(U):.2f}), "
            f"dim ker A_m={nullity}, Gram bound={gram_bound:.2f}, theory={theory_bound:.2f} -> PASS"
        )


if __name__ == "__main__":
    test_theorem_1()
    test_theorem_2()
    test_theorem_3()
    test_theorem_4()
    print("\nALL THEOREM CHECKS PASSED.")
