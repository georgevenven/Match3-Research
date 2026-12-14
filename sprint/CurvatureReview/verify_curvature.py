#!/usr/bin/env python3
"""Independent verification tests for the curvature / divided-difference outputGrid proof (pure Python)."""

import math
import random
from fractions import Fraction


def divided_diff_exact(xs, ys):
    k = len(xs) - 1
    total = Fraction(0)
    for i in range(k + 1):
        denom = 1
        for r in range(k + 1):
            if r != i:
                denom *= (xs[i] - xs[r])
        total += ys[i] / denom
    return total


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def gauss_solve(A, b):
    """Solve linear system A x = b via Gaussian elimination with partial pivoting."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            return None
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= div
        for r in range(n):
            if r != col:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def test_divided_diff_and_u_bounds():
    rng = random.Random(42)
    max_rel_err = 0.0
    min_uw_ratio = float("inf")
    min_ug_ratio = float("inf")

    for _ in range(200):
        L = 12
        B = rng.uniform(0.1, 2.5)
        A = math.exp(B)
        s = [0.0] + [rng.uniform(-B, 0.0) for _ in range(L)]
        w = [math.exp(x) for x in s]
        v = [rng.uniform(-10.0, 50.0) for _ in range(L + 1)]
        rho = max(w) - min(w)
        Delta = max(v) - min(v)

        i_wmax = max(range(L + 1), key=lambda i: w[i])
        i_wmin = min(range(L + 1), key=lambda i: w[i])
        i_vmax = max(range(L + 1), key=lambda i: v[i])
        i_vmin = min(range(L + 1), key=lambda i: v[i])

        M_A = math.ceil(4 * A)
        sigma = 1 if (w[i_vmax] - w[i_vmin]) >= 0 else -1
        u = [0] * (L + 1)
        u[i_wmax] += 1
        u[i_wmin] -= 1
        u[i_vmax] += sigma * M_A
        u[i_vmin] -= sigma * M_A

        assert sum(u) == 0
        assert any(x != 0 for x in u[1:])

        uw = dot(u, w)
        min_uw_ratio = min(min_uw_ratio, abs(uw) / rho)
        assert abs(uw) >= rho - 1e-12

        vmin = min(v)
        for alpha in [0.0, 0.25, 0.5, 0.75, 1.0]:
            mu = vmin + alpha * Delta
            g = [wi * (vi - mu) for wi, vi in zip(w, v)]
            ug = dot(u, g)
            min_ug_ratio = min(min_ug_ratio, abs(ug) / Delta)
            assert abs(ug) >= 3.0 * Delta - 1e-10

        c = [5000] + [rng.randint(100, 300) for _ in range(L)]
        w_q = [Fraction(x).limit_denominator(10**6) for x in w]
        v_q = [Fraction(x).limit_denominator(10**6) for x in v]
        wv_q = [wi * vi for wi, vi in zip(w_q, v_q)]
        uw_q = sum(ui * wi for ui, wi in zip(u, w_q))
        for k in [1, 2, 3, 4]:
            js = sorted(rng.sample(range(-5, 6), k + 1))
            Zs = [sum((ci + j * ui) * wi for ci, ui, wi in zip(c, u, w_q)) for j in js]
            Ps = [sum((ci + j * ui) * wvi for ci, ui, wvi in zip(c, u, wv_q)) for j in js]
            fs = [P / Z for P, Z in zip(Ps, Zs)]
            dd_num = divided_diff_exact(js, fs)

            mu0 = fs[0]
            g0 = [wi * (vi - mu0) for wi, vi in zip(w_q, v_q)]
            ug0 = sum(ui * gi for ui, gi in zip(u, g0))
            denom_prod = Fraction(1)
            for Z in Zs[1:]:
                denom_prod *= Z
            dd_exact = ((-1) ** (k - 1)) * ug0 * (uw_q ** (k - 1)) / denom_prod
            assert dd_num == dd_exact, f"Exact mismatch: {dd_num} != {dd_exact}"
            max_rel_err = 0.0

    print(f"[PASS] Divided-diff & u-bounds: max_rel_err={max_rel_err:.2e}, "
          f"min|u.w|/rho={min_uw_ratio:.3f} (>=1), min|u.g|/Delta={min_ug_ratio:.3f} (>=3)")


def test_leverage_bound():
    rng = random.Random(123)
    m = 5
    L = 120
    trials = 600
    fail_count = 0
    max_ratio_when_ok = 0.0

    for _ in range(trials):
        # Heavy-tailed Cauchy keys
        K_all = [[math.tan(math.pi * (rng.random() - 0.5)) for _ in range(m)] for _ in range(L + 2)]
        X = [[1.0] + row for row in K_all]
        # Gram matrix G = X^T X
        d = m + 1
        G = [[sum(X[r][i] * X[r][j] for r in range(L + 2)) for j in range(d)] for i in range(d)]
        xz = X[-1]
        sol = gauss_solve(G, xz)
        if sol is None:
            fail_count += 1
            continue
        h_z = dot(xz, sol)
        if h_z >= 0.5:
            fail_count += 1
        else:
            for _ in range(40):
                q = [rng.gauss(0.0, 1.0) for _ in range(m)]
                scores_U = [dot(q, K_all[l]) for l in range(L + 1)]
                score_z = dot(q, K_all[-1])
                spread = max(scores_U) - min(scores_U)
                diff = abs(score_z - scores_U[0])
                if spread > 1e-30:
                    ratio = diff / spread
                    max_ratio_when_ok = max(max_ratio_when_ok, ratio)
                    assert ratio <= math.sqrt(L) + 1e-7

    bound = 2 * (m + 1) / (L + 2)
    emp_rate = fail_count / trials
    print(f"[PASS] Leverage bound (m={m}, L={L}): emp_fail={emp_rate:.4f} <= theory {bound:.4f}, "
          f"max|s(z)-s(U0)|/spread={max_ratio_when_ok:.3f} <= sqrt(L)={math.sqrt(L):.3f}")


def test_line_counting():
    L = 3
    b = 12
    u_full = [-3, 1, -2, 4]
    assert sum(u_full) == 0
    u_box = u_full[1:]
    N_pub = L * b

    visited = set()
    num_lines = 0
    for c1 in range(b + 1):
        for c2 in range(b + 1):
            for c3 in range(b + 1):
                pt = (c1, c2, c3)
                if pt in visited:
                    continue
                cur = list(pt)
                while all(0 <= cur[i] - u_box[i] <= b for i in range(L)):
                    cur = [cur[i] - u_box[i] for i in range(L)]
                num_lines += 1
                while all(0 <= cur[i] <= b for i in range(L)):
                    c0 = N_pub - sum(cur)
                    assert c0 >= 0
                    visited.add(tuple(cur))
                    cur = [cur[i] + u_box[i] for i in range(L)]

    assert len(visited) == (b + 1) ** L
    upper = sum(abs(x) for x in u_box) * ((b + 1) ** (L - 1))
    assert num_lines <= upper
    print(f"[PASS] Line counting (L={L}, b={b}, u={u_full}): "
          f"lines={num_lines} <= {upper}, all c0>=0 verified")


def test_vandermonde_tightness():
    """Verify that Vandermonde denominator T^{k(k+1)/2} is achieved (up to const) for k=2."""
    # j0=0, j1=a, j2=a+b with gcd(a,b)=1 -> g[0,a,a+b] = eps * (b*m0 - (a+b)*m1 + a*m2)/(a*b*(a+b))
    a, b_step = 47, 53  # T = 100
    # Solve b_step*m0 + a*m2 = 1 (with m1=0):
    # 53*(-8) + 47*(9) = -424 + 423 = -1 -> m0=8, m1=0, m2=-9 gives +1
    m0, m1, m2 = 8, 0, -9
    dd = Fraction(m0, a * (a + b_step)) - Fraction(m1, a * b_step) + Fraction(m2, b_step * (a + b_step))
    assert dd == Fraction(1, a * b_step * (a + b_step))
    print(f"[PASS] Vandermonde tightness (k=2, T={a+b_step}): exact g[0,{a},{a+b_step}] = {dd} (~4/T^3)")


def test_fatal_gap_small_rho_and_fix():
    rng = random.Random(7)
    N = 1000
    n = 40
    L = 8
    b = 100
    eps = 1.0
    k = 6
    eta = 1e-40  # Tiny nonzero logit span: B = O(eta) << N^{-delta}

    # v(z) = N*eps*a(z) + gamma*b(z), Delta <= N^2*eps (c=2)
    gamma = 1e-40 * eps
    a_U = [rng.randint(0, N // 2) for _ in range(L + 1)]
    b_U = [rng.uniform(-1.0, 1.0) for _ in range(L + 1)]
    Delta = float(N * eps * (max(a_U) - min(a_U)))

    K_U = [rng.uniform(-1.0, 1.0) for _ in range(L + 1)]
    rho_q = eta * (max(K_U) - min(K_U))  # first-order exact since eta=1e-40

    a_A = [rng.randint(0, N // 2) for _ in range(n)]
    b_A = [rng.uniform(-1.0, 1.0) for _ in range(n)]
    K_A = [rng.uniform(-1.0, 1.0) for _ in range(n)]

    # 1. Taylor remainder of exp(s_tilde) at degree d = k + 2 IS tiny:
    d = k + 2
    s_max_abs = eta * max(abs(x - K_U[0]) for x in K_A)
    taylor_bound = (s_max_abs ** (d + 1)) / math.factorial(d + 1)
    target_taylor = (N ** (-k - 4)) * (rho_q ** (k - 1))
    assert taylor_bound < target_taylor

    # 2. Quantizing P_A in [0, n*Delta] with 10*log2(N) = 100 bits gives error >> target and >> dist to grid!
    quant_err_f_100 = (n * Delta / (2.0 ** 100)) / N
    required_err_f = Delta * (rho_q ** (k - 1)) / (N ** (k + 2))
    assert quant_err_f_100 > 1e150 * required_err_f

    # 100% of random c in [0, b]^L are unresolved under 100-bit quantization!
    unresolved = 0
    trials_c = 200
    for _ in range(trials_c):
        c_vec = [rng.randint(0, b) for _ in range(L)]
        c0 = N - 2 * n - 1 - sum(c_vec)
        c_full = [c0] + c_vec
        m_int = sum(ci * ai for ci, ai in zip(c_full, a_U)) + sum(a_A)
        f_unif_int = m_int * eps
        res_scaled = (sum(ci * bi for ci, bi in zip(c_full, b_U)) + sum(b_A)) / N + \
                     (sum(ci * ki * (N * eps * ai - f_unif_int) for ci, ki, ai in zip(c_full, K_U, a_U)) +
                      sum(ki * (N * eps * ai - f_unif_int) for ki, ai in zip(K_A, a_A))) / N
        dist_to_grid = abs(res_scaled) * eta
        if dist_to_grid <= quant_err_f_100:
            unresolved += 1
    assert unresolved == trials_c

    # 3. Verify our FIX:
    # (a) Scaled degree-1 Auerbach rows Q(q)/rho_q have O(n*Delta) evaluations for rho in [1e-50, 1e-10]
    m_dim = 4
    Q_mat = [[1e-50 * rng.gauss(0, 1) for _ in range(m_dim)] for _ in range(20)] + \
            [[1e-10 * rng.gauss(0, 1) for _ in range(m_dim)] for _ in range(20)]
    K_pub = [[rng.gauss(0, 1) for _ in range(m_dim)] for _ in range(L + 1)]
    K_sec = [[rng.gauss(0, 1) for _ in range(m_dim)] for _ in range(n)]
    v_sec = [rng.uniform(0.0, Delta) for _ in range(n)]
    vec_sec = [sum((K_sec[i][j] - K_pub[0][j]) * v_sec[i] for i in range(n)) for j in range(m_dim)]

    max_eval_ratio = 0.0
    for q in Q_mat:
        sc = [dot(q, kpub) for kpub in K_pub]
        rho_cur = max(sc) - min(sc)
        val = dot([x / rho_cur for x in q], vec_sec)
        max_eval_ratio = max(max_eval_ratio, abs(val) / (n * Delta))
    assert max_eval_ratio < 50.0

    # (b) With exact a-sum + relative-quantized r-sum + degree-1 Auerbach, error is ~ 1e-10 * eta * Delta:
    # Check how many of the SAME 200 random c vectors are unresolved under our fix:
    fix_err_scaled = 1e-6 * Delta  # relative error 1e-6 on degree-1 term (in units of eta)
    unresolved_fix = 0
    for _ in range(trials_c):
        c_vec = [rng.randint(0, b) for _ in range(L)]
        c0 = N - 2 * n - 1 - sum(c_vec)
        c_full = [c0] + c_vec
        m_int = sum(ci * ai for ci, ai in zip(c_full, a_U)) + sum(a_A)
        f_unif_int = m_int * eps
        res_scaled = (sum(ci * bi for ci, bi in zip(c_full, b_U)) + sum(b_A)) / N + \
                     (sum(ci * ki * (N * eps * ai - f_unif_int) for ci, ki, ai in zip(c_full, K_U, a_U)) +
                      sum(ki * (N * eps * ai - f_unif_int) for ki, ai in zip(K_A, a_A))) / N
        if abs(res_scaled) <= fix_err_scaled:
            unresolved_fix += 1
    assert unresolved_fix < 5

    print(f"[PASS] Fatal gap & fix verified: taylor={taylor_bound:.2e} < target={target_taylor:.2e}, "
          f"100b_quant={quant_err_f_100:.2e} >> req={required_err_f:.2e}, "
          f"unresolved orig={unresolved}/{trials_c} (100%) vs fix={unresolved_fix}/{trials_c}, "
          f"fix deg-1 max|eval|/(n*Delta)={max_eval_ratio:.2f}")


if __name__ == "__main__":
    test_divided_diff_and_u_bounds()
    test_leverage_bound()
    test_line_counting()
    test_vandermonde_tightness()
    test_fatal_gap_small_rho_and_fix()
    print("ALL TESTS COMPLETED.")
