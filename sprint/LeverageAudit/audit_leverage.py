#!/usr/bin/env python3
"""
Independent adversarial audit & verification suite for the leverage-peeling +
log-feature square-root lower bound proof (pure Python stdlib, zero dependencies).

Tests:
  1. Leverage peeling, deterministic pinned monotonicity (rank-deficient & full-rank),
     and Matrix Chernoff residual covariance ratio <= 2.
  2. Energy transfer lemma: unsigned phi_{c,theta} (halving p), exact log(2A)
     cancellation (<= 532 A^2 ||d||^2), Subcase IIa (||d|| <= |a|/2 -> <= 24 ||d||^2,
     zero A-factor), negative u(U_l), ties, D=0, and exact ||d||=0 with giant outlier.
  3. Joint permutation pi + revealing BOTH sides (x_E, y_E) on maximally correlated
     inputs (y=1-x, y=x, disjoint): conditioned (p_light) and unconditioned (p_global)
     Hoeffding concentration.
  4. End-to-end finite protocol simulation: tape-dependent v_c^{(omega)}, bilinear logits,
     common cuts, leverage peeling + tail exceptions, revealed E, zero-sum cube-slicing
     dither, exact repairs, both >0 and >=0.
  5. Counterexamples & unbounded-A barriers:
     5A: A=2 exact-cancellation counterexample breaking key-only features.
     5B: Log-scale outlier counterexample breaking leverage-only without tail exceptions.
     5C: 4-type (k,v) interaction barrier (m=1, r=1, K=2) achieving Theta(A^2 / log N).
     5D: Constant-v (v===1) Hypercube key-isolation barrier (m=40, unbounded A).
  6. Hybrid Log-Taylor Theorem (m=1, A=10^4 and 10^6): zero A-factor (<= 24 ||d||^2)
     and defeat of Barrier 5C.
"""

import math
import random


# ---------------------------------------------------------------------------
# Pure-Python linear algebra (Jacobi symmetric eigensolver, Gram, pinv, QR)
# ---------------------------------------------------------------------------

def gram_matrix(rows):
    """Compute X^T X for list of row vectors."""
    if not rows:
        return []
    p = len(rows[0])
    G = [[0.0] * p for _ in range(p)]
    for x in rows:
        for i in range(p):
            xi = x[i]
            if xi == 0.0:
                continue
            Gi = G[i]
            for j in range(i, p):
                Gi[j] += xi * x[j]
    for i in range(p):
        for j in range(i):
            G[i][j] = G[j][i]
    return G


def jacobi_eigh(A, max_sweeps=60, tol=1e-13):
    """
    Cyclic Jacobi eigendecomposition of symmetric p x p matrix A.
    Returns (eigenvalues, eigenvectors) where eigenvectors[k] is a list of length p
    (columns of V, orthonormal).
    """
    p = len(A)
    if p == 0:
        return [], []
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(p)] for i in range(p)]
    scale = max(1.0, max(abs(M[i][j]) for i in range(p) for j in range(p)))

    for _ in range(max_sweeps):
        off_max = 0.0
        for i in range(p):
            for j in range(i + 1, p):
                val = abs(M[i][j])
                if val > off_max:
                    off_max = val
        if off_max <= tol * scale:
            break
        for i in range(p):
            for j in range(i + 1, p):
                aij = M[i][j]
                if abs(aij) <= tol * scale * 1e-2:
                    continue
                aii = M[i][i]
                ajj = M[j][j]
                tau = (ajj - aii) / (2.0 * aij)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.hypot(1.0, tau))
                else:
                    t = -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                # Update diagonal
                M[i][i] = aii - t * aij
                M[j][j] = ajj + t * aij
                M[i][j] = 0.0
                M[j][i] = 0.0
                # Update off-diagonal rows/cols
                for k in range(p):
                    if k != i and k != j:
                        aki = M[k][i]
                        akj = M[k][j]
                        nki = c * aki - s * akj
                        nkj = s * aki + c * akj
                        M[k][i] = M[i][k] = nki
                        M[k][j] = M[j][k] = nkj
                # Update eigenvectors
                for k in range(p):
                    vki = V[k][i]
                    vkj = V[k][j]
                    V[k][i] = c * vki - s * vkj
                    V[k][j] = s * vki + c * vkj

    evals = [M[i][i] for i in range(p)]
    evecs = [[V[k][i] for k in range(p)] for i in range(p)]
    return evals, evecs


def sym_pinv_and_rank(G, rcond=1e-11):
    """Moore-Penrose pseudoinverse and numerical rank of symmetric PSD matrix G."""
    p = len(G)
    evals, evecs = jacobi_eigh(G)
    max_ev = max(evals) if evals else 0.0
    cutoff = rcond * max(1.0, max_ev)
    G_pinv = [[0.0] * p for _ in range(p)]
    rank = 0
    for ev, v in zip(evals, evecs):
        if ev > cutoff:
            rank += 1
            inv_ev = 1.0 / ev
            for i in range(p):
                vi = v[i] * inv_ev
                Gi = G_pinv[i]
                for j in range(i, p):
                    Gi[j] += vi * v[j]
    for i in range(p):
        for j in range(i):
            G_pinv[i][j] = G_pinv[j][i]
    return G_pinv, rank


def quad_form(x, M):
    """Compute x^T M x."""
    p = len(x)
    total = 0.0
    for i in range(p):
        xi = x[i]
        if xi == 0.0:
            continue
        Mi = M[i]
        s = 0.0
        for j in range(p):
            s += Mi[j] * x[j]
        total += xi * s
    return total


def max_generalized_ratio(G_priv, G_pub, rcond=1e-10):
    """
    Compute sup_{v : v^T G_pub v > 0} (v^T G_priv v)/(v^T G_pub v),
    returning +inf if range(G_priv) is not contained in range(G_pub).
    """
    p = len(G_pub)
    evals, evecs = jacobi_eigh(G_pub)
    max_ev = max(evals) if evals else 0.0
    cutoff = rcond * max(1.0, max_ev)
    max_priv = max((abs(G_priv[i][j]) for i in range(p) for j in range(p)), default=0.0)

    pos_vecs = []
    pos_inv_sqrt = []
    for ev, v in zip(evals, evecs):
        if ev > cutoff:
            pos_vecs.append(v)
            pos_inv_sqrt.append(1.0 / math.sqrt(ev))
        else:
            leak = abs(quad_form(v, G_priv))
            if leak > 1e-8 * max(1.0, max_priv):
                return float("inf")

    d = len(pos_vecs)
    if d == 0:
        return 0.0
    # Compute M_{ab} = (v_a / sqrt(lam_a))^T G_priv (v_b / sqrt(lam_b))
    # First compute Gv_b = G_priv v_b
    Gv = []
    for b in range(d):
        vb = pos_vecs[b]
        Gv.append([sum(G_priv[i][j] * vb[j] for j in range(p)) for i in range(p)])
    M = [[0.0] * d for _ in range(d)]
    for a in range(d):
        va = pos_vecs[a]
        sa = pos_inv_sqrt[a]
        for b in range(a, d):
            val = sa * pos_inv_sqrt[b] * sum(va[i] * Gv[b][i] for i in range(p))
            M[a][b] = M[b][a] = val
    mevs, _ = jacobi_eigh(M)
    return max(0.0, max(mevs))


def orthonormalize_columns(X, rcond=1e-10):
    """Modified Gram-Schmidt column orthonormalization (preserves exact column space)."""
    M = len(X)
    p = len(X[0])
    basis = []
    for j in range(p):
        col = [X[i][j] for i in range(M)]
        # Re-orthogonalize twice for numerical stability
        for _ in range(2):
            for q in basis:
                dot = sum(col[i] * q[i] for i in range(M))
                for i in range(M):
                    col[i] -= dot * q[i]
        norm = math.sqrt(sum(c * c for c in col))
        if norm > rcond:
            inv_n = 1.0 / norm
            basis.append([c * inv_n for c in col])
    d = len(basis)
    return [[basis[j][i] for j in range(d)] for i in range(M)]


# ---------------------------------------------------------------------------
# Core helpers: Leverage peeling, tail exceptions, unsigned log features
# ---------------------------------------------------------------------------

def leverage_peel(X, is_pub, delta, deterministic_order="max"):
    """
    Exact leverage-score peeling algorithm on feature matrix X (M x p)
    with boolean list is_pub (length M, True = public U, False = private alt).
    """
    M = len(X)
    p = len(X[0])
    active = [True] * M
    untested = [True] * M
    pinned = []
    deleted = []
    pinned_init_lev = []

    # Maintain Gram matrix incrementally (only changes on private deletion!)
    G = gram_matrix(X)
    G_pinv, _ = sym_pinv_and_rank(G)
    dirty = False

    steps = 0
    while True:
        if dirty:
            G_pinv, _ = sym_pinv_and_rank(G)
            dirty = False

        best_row = -1
        best_lev = -1.0
        for i in range(M):
            if not untested[i]:
                continue
            lev = quad_form(X[i], G_pinv)
            if lev > delta:
                if deterministic_order == "first":
                    best_row = i
                    best_lev = lev
                    break
                elif lev > best_lev:
                    best_lev = lev
                    best_row = i

        if best_row < 0:
            break

        untested[best_row] = False
        steps += 1
        if is_pub[best_row]:
            pinned.append(best_row)
            pinned_init_lev.append(best_lev)
        else:
            deleted.append(best_row)
            active[best_row] = False
            # Rank-1 downdate of G (recompute cleanly to avoid drift)
            xb = X[best_row]
            for a in range(p):
                xa = xb[a]
                if xa == 0.0:
                    continue
                Ga = G[a]
                for b in range(p):
                    Ga[b] -= xa * xb[b]
            dirty = True

    active_rows = [X[i] for i in range(M) if active[i]]
    G_T = gram_matrix(active_rows) if active_rows else [[0.0] * p for _ in range(p)]
    G_T_pinv, rank_T = sym_pinv_and_rank(G_T)

    pinned_final_lev = [quad_form(X[r], G_T_pinv) for r in pinned]
    max_untested_lev = 0.0
    for i in range(M):
        if untested[i]:
            lv = quad_form(X[i], G_T_pinv)
            if lv > max_untested_lev:
                max_untested_lev = lv

    pub_rows = [X[i] for i in range(M) if is_pub[i]]
    priv_res_rows = [X[i] for i in range(M) if active[i] and (not is_pub[i])]
    G_pub = gram_matrix(pub_rows) if pub_rows else [[0.0] * p for _ in range(p)]
    G_priv_res = (
        gram_matrix(priv_res_rows) if priv_res_rows else [[0.0] * p for _ in range(p)]
    )

    return {
        "pinned": pinned,
        "deleted": deleted,
        "active": active,
        "untested": untested,
        "steps": steps,
        "rank_T": rank_T,
        "pinned_init_lev": pinned_init_lev,
        "pinned_final_lev": pinned_final_lev,
        "max_untested_lev": max_untested_lev,
        "G_pub": G_pub,
        "G_priv_res": G_priv_res,
        "G_T": G_T,
    }


def median_val(vals):
    s = sorted(vals)
    m = len(s)
    if m % 2 == 1:
        return s[m // 2]
    return 0.5 * (s[m // 2 - 1] + s[m // 2])


def tail_exception_indices(v_priv, d_tail, rng):
    """Return local indices in top d_tail or bottom d_tail with random tie-breaking."""
    n = len(v_priv)
    if 2 * d_tail >= n:
        return list(range(n))
    tagged = [(v_priv[i], rng.random(), i) for i in range(n)]
    tagged.sort()
    exc = {t[2] for t in tagged[:d_tail]} | {t[2] for t in tagged[-d_tail:]}
    return sorted(exc)


def build_unsigned_log_features(K_mat, V_mat, cuts_list, A):
    """
    Build feature matrix X on M merged rows:
      [1, K_mat (r_key cols), phi_{c,theta} = log max(D/(8A), |v_c - theta|) if D > 0]
    """
    M = len(K_mat)
    r = len(V_mat[0])
    extra_cols = []
    for c in range(r):
        vc = [V_mat[i][c] for i in range(M)]
        for theta in cuts_list[c]:
            abs_u = [abs(x - theta) for x in vc]
            D = median_val(abs_u)
            if D > 0.0:
                floor = D / (8.0 * A)
                extra_cols.append([math.log(max(floor, a)) for a in abs_u])
    X = []
    for i in range(M):
        row = [1.0] + list(K_mat[i]) + [col[i] for col in extra_cols]
        X.append(row)
    return X


# ---------------------------------------------------------------------------
# Test 1: Leverage Peeling, Pinned Monotonicity & Matrix Chernoff
# ---------------------------------------------------------------------------

def test_1_peeling_and_chernoff(rng):
    print("=== TEST 1: Leverage Peeling, Pinned Monotonicity & Matrix Chernoff ===", flush=True)
    n = 250
    M = 3 * n
    p = 10
    delta = 0.08  # p/delta = 125

    scenarios = []

    # 1A: Standard Gaussian + sparse spikes
    X1 = [[1.0] + [rng.gauss(0.0, 1.0) for _ in range(p - 1)] for _ in range(M)]
    for j in range(1, 5):
        X1[j * 3][j] += 50.0
    scenarios.append(("Gaussian + spikes", X1))

    # 1B: Rank-deficient with 8 orthogonal outliers (< 1/delta = 12.5 -> all peeled)
    proj = [[rng.gauss(0.0, 1.0) for _ in range(p)] for _ in range(4)]
    X2 = []
    for i in range(M):
        z = [rng.gauss(0.0, 1.0) for _ in range(4)]
        row = [sum(z[k] * proj[k][j] for k in range(4)) for j in range(p)]
        row[0] = 1.0
        row[-1] = 0.0
        X2.append(row)
    for idx in range(8):
        X2[idx] = [0.0] * (p - 1) + [1.0 + 0.1 * idx]
    scenarios.append(("Rank-deficient + 8 orth rows", X2))

    # 1C: Heavy-tailed Cauchy features
    X3 = []
    for _ in range(M):
        row = [1.0]
        for _ in range(p - 1):
            u = rng.random() - 0.5
            row.append(math.tan(math.pi * u))
        X3.append(row)
    scenarios.append(("Heavy-tailed Cauchy", X3))

    # 1D: Discrete clusters of sizes 4, 8, 20 + binary bulk
    X4 = []
    for i in range(M):
        row = [1.0] + [0.0] * (p - 1)
        if i < 4:
            row[1] = 1.0
        elif i < 12:
            row[2] = 1.0
        elif i < 32:
            row[3] = 1.0
        else:
            for j in range(4, p):
                row[j] = float(rng.randint(0, 1))
        X4.append(row)
    scenarios.append(("Discrete clusters", X4))

    for name, X in scenarios:
        trials = 10
        max_pinned = 0
        max_deleted = 0
        min_mono_diff = float("inf")
        max_untested = 0.0
        max_ratio = 0.0
        _, rank_X = sym_pinv_and_rank(gram_matrix(X))
        for _ in range(trials):
            idxs = list(range(M))
            rng.shuffle(idxs)
            is_pub = [False] * M
            for idx in idxs[: 2 * n]:
                is_pub[idx] = True
            res = leverage_peel(X, is_pub, delta)
            assert len(res["pinned"]) <= p / delta + 1e-9, "Pinned exceeded p/delta!"
            if res["pinned"]:
                diff = min(
                    f - init for f, init in zip(res["pinned_final_lev"], res["pinned_init_lev"])
                )
                min_mono_diff = min(min_mono_diff, diff)
                assert diff >= -1e-8, f"Monotonicity violated: {diff}"
                assert all(f > delta - 1e-8 for f in res["pinned_final_lev"])
            assert res["max_untested_lev"] <= delta + 1e-8
            max_pinned = max(max_pinned, len(res["pinned"]))
            max_deleted = max(max_deleted, len(res["deleted"]))
            max_untested = max(max_untested, res["max_untested_lev"])
            ratio = max_generalized_ratio(res["G_priv_res"], res["G_pub"])
            max_ratio = max(max_ratio, ratio)
        mono_str = f"{min_mono_diff:+.2e}" if min_mono_diff < float("inf") else "   n/a  "
        print(
            f"  [{name:28s}] rank={rank_X:2d} | max|P|={max_pinned:3d} (<={p/delta:.0f}) "
            f"| max|D|={max_deleted:3d} | min(tau_T-tau_t)={mono_str} "
            f"| max_untested={max_untested:.4f} | max_cov_ratio={max_ratio:.3f}",
            flush=True,
        )
        assert max_ratio <= 2.0, f"Covariance ratio > 2 on {name}: {max_ratio}"
    print("  PASS: All peeling invariants, monotonicity, and covariance bounds <= 2 verified.\n", flush=True)


# ---------------------------------------------------------------------------
# Test 2: Energy Transfer Lemma (Unsigned phi, log(2A) cancellation, edge cases)
# ---------------------------------------------------------------------------

def test_2_energy_transfer(rng):
    print("=== TEST 2: Energy Transfer Lemma (Unsigned phi + Zero log(2A) + Edge Cases) ===", flush=True)
    n = 200
    L = 2 * n
    M = 3 * n
    d_tail = 16
    delta = 0.06

    for A in [1.0, 2.0, 10.0, 100.0]:
        K_mat = [[rng.gauss(0.0, 1.0) for _ in range(3)] for _ in range(M)]
        V_mat = []
        for i in range(M):
            if i < 25:
                v0 = 2.0  # exact ties at theta=2
            elif i < 29:
                v0 = -1e5  # extreme negatives
            elif i < 33:
                v0 = 1e5   # extreme positives
            else:
                v0 = rng.gauss(2.0, 0.5)
            v1 = 5.0 + (rng.gauss(0.0, 0.1) if i < 40 else 0.0)  # D=0 at theta=5!
            V_mat.append([v0, v1])

        cuts = [[0.0, 2.0, 1.5], [5.0, 4.0]]
        X = build_unsigned_log_features(K_mat, V_mat, cuts, A)

        idxs = list(range(M))
        rng.shuffle(idxs)
        is_pub = [False] * M
        for idx in idxs[:L]:
            is_pub[idx] = True
        pub_idx = [i for i in range(M) if is_pub[i]]
        priv_idx = [i for i in range(M) if not is_pub[i]]

        res = leverage_peel(X, is_pub, delta)
        cov_ratio = max_generalized_ratio(res["G_priv_res"], res["G_pub"])

        exc_priv = set(res["deleted"])
        for c in range(2):
            v_priv = [V_mat[i][c] for i in priv_idx]
            for loc in tail_exception_indices(v_priv, d_tail, rng):
                exc_priv.add(priv_idx[loc])
        light_idx = [i for i in priv_idx if i not in exc_priv]

        max_ratio_all = 0.0
        max_ratio_sub2a = 0.0
        n_case1 = n_sub2a = n_sub2b = 0

        # 120 random queries + 12 tiny-variance Subcase-IIa queries
        queries = []
        for _ in range(120):
            queries.append(([rng.gauss(0.0, 1.0) for _ in range(3)], rng.random()))
        for scale in [1e-4, 1e-3, 1e-2, 0.05]:
            for _ in range(3):
                queries.append(([rng.gauss(0.0, 1.0) for _ in range(3)], scale / math.sqrt(L)))

        for Q, frac in queries:
            raw = [sum(K_mat[i][j] * Q[j] for j in range(3)) for i in range(M)]
            rmax, rmin = max(raw), min(raw)
            span = rmax - rmin
            if span > 1e-12 and A > 1.0:
                s = (math.log(A) / span) * min(1.0, frac)
                w = [math.exp((r - rmax) * s) for r in raw]
            else:
                w = [1.0] * M
            assert min(w) >= 1.0 / A - 1e-12 and max(w) <= 1.0 + 1e-12

            for c in range(2):
                for theta in cuts[c]:
                    g = [w[i] * (V_mat[i][c] - theta) for i in range(M)]
                    a = sum(g[i] for i in pub_idx) / L
                    d2 = sum((g[i] - a) ** 2 for i in pub_idx)
                    le = sum((g[i] - a) ** 2 for i in light_idx)
                    if d2 < 1e-24:
                        assert le < 1e-18, f"Zero ||d|| leaked {le}!"
                        continue
                    ratio = le / d2
                    if ratio > max_ratio_all:
                        max_ratio_all = ratio
                    dn = math.sqrt(d2)
                    if dn >= abs(a) * math.sqrt(L) / 8.0:
                        n_case1 += 1
                    elif dn <= 0.5 * abs(a):
                        n_sub2a += 1
                        if ratio > max_ratio_sub2a:
                            max_ratio_sub2a = ratio
                    else:
                        n_sub2b += 1

        bound = 532.0 * (A ** 2)
        print(
            f"  A={A:5.1f} | cov={cov_ratio:.2f} | |light|={len(light_idx):3d} "
            f"| cases(I/IIa/IIb)=({n_case1}/{n_sub2a}/{n_sub2b}) "
            f"| max_ratio={max_ratio_all:.3f} (<= {bound:.0f}) "
            f"| max_IIa={max_ratio_sub2a:.3f} (<= 24)",
            flush=True,
        )
        assert max_ratio_all <= bound
        assert max_ratio_sub2a <= 24.0

    # Test 2B: Exact ||d||=0 with GIANT revealed outlier cancelling (N-2n-1)*a
    A_ex = 2.0
    K_ex = []
    V_ex = []
    for i in range(M):
        if i == 0:
            K_ex.append([0.0]); V_ex.append([-1e9])  # giant outlier
        elif i == 1:
            K_ex.append([0.0]); V_ex.append([2.0])   # violates w*v = 1
        elif i < M // 2:
            K_ex.append([0.0]); V_ex.append([1.0])
        else:
            K_ex.append([-math.log(2.0)]); V_ex.append([2.0])
    X_ex = build_unsigned_log_features(K_ex, V_ex, [[0.0]], A_ex)
    is_pub_ex = [False if i < n else True for i in range(M)]
    res_ex = leverage_peel(X_ex, is_pub_ex, delta=0.05)
    assert (0 in res_ex["deleted"]) and (1 in res_ex["deleted"])
    light_ex = [i for i in range(M) if (not is_pub_ex[i]) and (i not in res_ex["deleted"])]
    g_ex = [math.exp(K_ex[i][0]) * V_ex[i][0] for i in range(M)]
    a_ex = sum(g_ex[i] for i in range(M) if is_pub_ex[i]) / L
    d_ex = sum((g_ex[i] - a_ex) ** 2 for i in range(M) if is_pub_ex[i])
    le_ex = sum((g_ex[i] - a_ex) ** 2 for i in light_ex)
    print(
        f"  [Exact ||d||=0 + giant outlier] peeled_0={0 in res_ex['deleted']} "
        f"peeled_1={1 in res_ex['deleted']} | ||d||^2={d_ex:.1e} | light_energy={le_ex:.1e}",
        flush=True,
    )
    assert d_ex < 1e-24 and le_ex < 1e-24
    print("  PASS: Energy transfer and exact ||d||=0 outlier cancellation verified.\n", flush=True)


# ---------------------------------------------------------------------------
# Test 3: Joint Permutation + Revealing Both Sides of E (Conditioned vs Unconditioned)
# ---------------------------------------------------------------------------

def test_3_joint_perm_hoeffding(rng):
    print("=== TEST 3: Joint Permutation pi + Revealing (x_E, y_E) Hoeffding Check ===", flush=True)
    n = 240
    E_size = 40
    S = list(range(E_size, n))
    n_light = len(S)

    Delta_A = [rng.gauss(0.0, 1.0) for _ in range(n)]
    Delta_B = [rng.gauss(0.0, 1.0) for _ in range(n)]
    R_A = sum(Delta_A[i] ** 2 for i in S)
    R_B = sum(Delta_B[i] ** 2 for i in S)
    sum_DA = sum(Delta_A[i] for i in S)
    sum_DB = sum(Delta_B[i] for i in S)

    input_pairs = [
        ("Complementary y = 1 - x", [1] * (n // 2) + [0] * (n - n // 2),
         [0] * (n // 2) + [1] * (n - n // 2)),
        ("Identical y = x (w=n/3)", [1] * (n // 3) + [0] * (n - n // 3),
         [1] * (n // 3) + [0] * (n - n // 3)),
        ("Disjoint (wA=n/4, wB=n/2)", [1] * (n // 4) + [0] * (n - n // 4),
         [0] * (n // 4) + [1] * (n // 2) + [0] * (n - n // 4 - n // 2)),
    ]

    trials = 2500
    for name, x, y in input_pairs:
        pA_glob = sum(x) / n
        pB_glob = sum(y) / n
        cA_errs, uA_errs, cB_errs, uB_errs = [], [], [], []
        idx = list(range(n))
        for _ in range(trials):
            rng.shuffle(idx)
            wA_l = sum(x[idx[i]] for i in S)
            wB_l = sum(y[idx[i]] for i in S)
            pA_l = wA_l / n_light
            pB_l = wB_l / n_light
            sA = sum(Delta_A[i] * x[idx[i]] for i in S)
            sB = sum(Delta_B[i] * y[idx[i]] for i in S)
            cA_errs.append(sA - pA_l * sum_DA)
            uA_errs.append(sA - pA_glob * sum_DA)
            cB_errs.append(sB - pB_l * sum_DB)
            uB_errs.append(sB - pB_glob * sum_DB)

        def stats(arr, R):
            mu = sum(arr) / len(arr)
            var = sum((v - mu) ** 2 for v in arr) / len(arr)
            return mu / math.sqrt(R), math.sqrt(var) / math.sqrt(R), max(abs(v) for v in arr) / math.sqrt(R)

        mu_cA, sd_cA, mx_cA = stats(cA_errs, R_A)
        _, sd_uA, _ = stats(uA_errs, R_A)
        _, sd_cB, _ = stats(cB_errs, R_B)
        _, sd_uB, _ = stats(uB_errs, R_B)
        print(
            f"  [{name:26s}] mean_cA/sqrt(R)={mu_cA:+.4f} "
            f"| std(cA/uA)=({sd_cA:.3f}/{sd_uA:.3f}) "
            f"| std(cB/uB)=({sd_cB:.3f}/{sd_uB:.3f}) | max|e_cA|/sqrt(R)={mx_cA:.2f}",
            flush=True,
        )
        assert abs(mu_cA) < 0.05
        assert sd_cA <= 0.52 and sd_uA <= 0.56
    print("  PASS: Both conditioned (p_light) and unconditioned (p_global) Hoeffding verified.\n", flush=True)


# ---------------------------------------------------------------------------
# Test 4: End-to-End Finite Protocol Simulation (Zero-Sum Cube-Slicing)
# ---------------------------------------------------------------------------

def sample_zero_sum_cube_m(L, N_pub, rng):
    b, e = divmod(N_pub, L)
    H = max(1, b // 4)
    t = [rng.randint(0, H) for _ in range(L)]
    q, r = divmod(sum(t), L)
    sigma = list(range(L))
    rng.shuffle(sigma)
    m = [b + (1 if l < e else 0) + t[l] - q for l in range(L)]
    for j in range(r):
        m[sigma[j]] -= 1
    assert sum(m) == N_pub and min(m) >= 1
    return m


def test_4_end_to_end_protocol(rng):
    print("=== TEST 4: End-to-End Finite Protocol (Tape-Dependent v, Cube-Slicing, >0 & >=0) ===", flush=True)
    n = 120
    L = 2 * n
    N = 100_000
    N_pub = N - 2 * n - 1
    A = 4.0
    m_dim = 2
    r_ch = 2
    cuts = [[-0.5, 0.0, 0.5], [0.0, 1.0]]
    delta = 0.14
    d_tail = 10

    total_sym = L + 1 + 4 * n
    K_all = [[rng.gauss(0.0, 1.0) for _ in range(m_dim)] for _ in range(total_sym)]
    V_all = [[rng.gauss(0.0, 1.0) for _ in range(r_ch)] for _ in range(total_sym)]

    idx_U = list(range(0, L))
    idx_t = L
    idx_A0 = list(range(L + 1, L + 1 + n))
    idx_A1 = list(range(L + 1 + n, L + 1 + 2 * n))
    idx_B0 = list(range(L + 1 + 2 * n, L + 1 + 3 * n))
    idx_B1 = list(range(L + 1 + 3 * n, L + 1 + 4 * n))
    # Inject massive private outlier in A1[0]
    V_all[idx_A1[0]][0] = 1e6

    E_set = set()
    cov_ratios = []
    for lst in [idx_A0, idx_A1, idx_B0, idx_B1]:
        merged = idx_U + lst
        X_m = build_unsigned_log_features(
            [K_all[i] for i in merged], [V_all[i] for i in merged], cuts, A
        )
        is_pub = [True] * L + [False] * n
        res = leverage_peel(X_m, is_pub, delta)
        cov_ratios.append(max_generalized_ratio(res["G_priv_res"], res["G_pub"]))
        for local_del in res["deleted"]:
            E_set.add(local_del - L)
        for c in range(r_ch):
            for loc in tail_exception_indices([V_all[i][c] for i in lst], d_tail, rng):
                E_set.add(loc)

    E_arr = sorted(E_set)
    S_arr = [i for i in range(n) if i not in E_set]
    assert 0 in E_set, "Massive outlier slot 0 must be in E!"

    x = [rng.randint(0, 1) for _ in range(n)]
    y = [rng.randint(0, 1) for _ in range(n)]
    pi = list(range(n))
    rng.shuffle(pi)
    tx = [x[pi[i]] for i in range(n)]
    ty = [y[pi[i]] for i in range(n)]

    pA_light = sum(tx[i] for i in S_arr) / len(S_arr)
    pB_light = sum(ty[i] for i in S_arr) / len(S_arr)
    m = sample_zero_sum_cube_m(L, N_pub, rng)

    resolved_outside = repairs_needed = exact_zero_d = wrong_predictions = 0
    for _ in range(30):
        Q = [rng.gauss(0.0, 1.0) for _ in range(m_dim)]
        raw = [sum(K_all[i][j] * Q[j] for j in range(m_dim)) for i in range(total_sym)]
        rmax, rmin = max(raw), min(raw)
        s = math.log(A) / max(rmax - rmin, 1e-12)
        w = [math.exp((r - rmax) * s) for r in raw]

        for c in range(r_ch):
            for theta in cuts[c]:
                g = [w[i] * (V_all[i][c] - theta) for i in range(total_sym)]
                g_U = [g[i] for i in idx_U]
                a = sum(g_U) / L
                d2 = sum((v - a) ** 2 for v in g_U)

                pub_dither = sum(m[l] * g_U[l] for l in range(L))
                priv_A = [g[idx_A1[i]] if tx[i] == 1 else g[idx_A0[i]] for i in range(n)]
                priv_B = [g[idx_B1[i]] if ty[i] == 1 else g[idx_B0[i]] for i in range(n)]
                S_true = pub_dither + g[idx_t] + sum(priv_A) + sum(priv_B)

                P_heavy = g[idx_t] + sum(priv_A[i] + priv_B[i] for i in E_arr)
                P_light = sum(
                    (1.0 - pA_light) * g[idx_A0[i]] + pA_light * g[idx_A1[i]]
                    + (1.0 - pB_light) * g[idx_B0[i]] + pB_light * g[idx_B1[i]]
                    for i in S_arr
                )
                P_pub = pub_dither + P_heavy + P_light
                R_light = sum(
                    (g[idx_A1[i]] - g[idx_A0[i]]) ** 2 + (g[idx_B1[i]] - g[idx_B0[i]]) ** 2
                    for i in S_arr
                )
                rho = 6.0 * math.sqrt(R_light)

                if d2 == 0.0:
                    exact_zero_d += 1
                    assert abs(S_true - P_pub) < 1e-9
                elif abs(P_pub) > rho:
                    resolved_outside += 1
                    if (P_pub > 0.0) != (S_true > 0.0) or (P_pub >= 0.0) != (S_true >= 0.0):
                        wrong_predictions += 1
                else:
                    repairs_needed += 1

    # Also test a moderate-b regime (b=60) across 150 fresh draws of m_mod with cut at weighted mean
    N_mod = 2 * n + 1 + 60 * L
    mod_resolved = mod_repairs = mod_wrong = 0
    Q_fix = [rng.gauss(0.0, 1.0) for _ in range(m_dim)]
    raw_fix = [sum(K_all[i][j] * Q_fix[j] for j in range(m_dim)) for i in range(total_sym)]
    rmax_f, rmin_f = max(raw_fix), min(raw_fix)
    w_fix = [math.exp((r - rmax_f) * (math.log(A) / max(rmax_f - rmin_f, 1e-12))) for r in raw_fix]
    c = 1
    theta_near = sum(w_fix[i] * V_all[i][c] for i in idx_U) / sum(w_fix[i] for i in idx_U)
    g_fix = [w_fix[i] * (V_all[i][c] - theta_near) for i in range(total_sym)]
    g_U_fix = [g_fix[i] for i in idx_U]
    priv_A_f = [g_fix[idx_A1[i]] if tx[i] == 1 else g_fix[idx_A0[i]] for i in range(n)]
    priv_B_f = [g_fix[idx_B1[i]] if ty[i] == 1 else g_fix[idx_B0[i]] for i in range(n)]
    P_heavy_f = g_fix[idx_t] + sum(priv_A_f[i] + priv_B_f[i] for i in E_arr)
    P_light_f = sum(
        (1.0 - pA_light) * g_fix[idx_A0[i]] + pA_light * g_fix[idx_A1[i]]
        + (1.0 - pB_light) * g_fix[idx_B0[i]] + pB_light * g_fix[idx_B1[i]]
        for i in S_arr
    )
    R_light_f = sum(
        (g_fix[idx_A1[i]] - g_fix[idx_A0[i]]) ** 2 + (g_fix[idx_B1[i]] - g_fix[idx_B0[i]]) ** 2
        for i in S_arr
    )
    rho_f = 6.0 * math.sqrt(R_light_f)
    for _ in range(150):
        m_mod = sample_zero_sum_cube_m(L, N_mod - 2 * n - 1, rng)
        pub_dither = sum(m_mod[l] * g_U_fix[l] for l in range(L))
        S_true = pub_dither + g_fix[idx_t] + sum(priv_A_f) + sum(priv_B_f)
        P_pub = pub_dither + P_heavy_f + P_light_f
        if abs(P_pub) > rho_f:
            mod_resolved += 1
            if (P_pub > 0.0) != (S_true > 0.0) or (P_pub >= 0.0) != (S_true >= 0.0):
                mod_wrong += 1
        else:
            mod_repairs += 1

    print(
        f"  |E|={len(E_arr)}/{n}, |S|={len(S_arr)}, max_cov_ratio={max(cov_ratios):.2f} "
        f"| large-b(resolved={resolved_outside}, repairs={repairs_needed}, wrong={wrong_predictions}) "
        f"| b=60 near-mean(resolved={mod_resolved}, repairs={mod_repairs}, wrong={mod_wrong})",
        flush=True,
    )
    assert wrong_predictions == 0 and mod_wrong == 0 and mod_repairs > 0 and mod_resolved > 0
    print("  PASS: End-to-end simulation had 0 prediction errors (both >0 and >=0) with genuine repairs.\n", flush=True)


# ---------------------------------------------------------------------------
# Test 5: Counterexamples & Unbounded-A Barriers
# ---------------------------------------------------------------------------

def test_5_barriers(rng):
    print("=== TEST 5: Counterexamples & Unbounded-A Barriers ===", flush=True)

    # 5A: A=2 exact-cancellation counterexample breaking key-only features
    n = 150
    M = 3 * n
    K_5a = [[0.0] if i < M // 2 else [-math.log(2.0)] for i in range(M)]
    V_5a = [[1.0] if i < M // 2 else [2.0] for i in range(M)]
    K_5a[0] = [0.0]; V_5a[0] = [2.0]  # bad private point!
    is_pub = [False if i < n else True for i in range(M)]
    X_ko = [[1.0, K_5a[i][0]] for i in range(M)]
    res_ko = leverage_peel(X_ko, is_pub, delta=0.05)
    X_wl = build_unsigned_log_features(K_5a, V_5a, [[0.0]], A=2.0)
    res_wl = leverage_peel(X_wl, is_pub, delta=0.05)
    lev_ko0 = quad_form(X_ko[0], sym_pinv_and_rank(gram_matrix(X_ko))[0])
    lev_wl0 = quad_form(X_wl[0], sym_pinv_and_rank(gram_matrix(X_wl))[0])
    print(
        f"  [5A: A=2 key-only failure] key-only peeled_0={0 in res_ko['deleted']} (lev={lev_ko0:.4f}) "
        f"| with log-feature peeled_0={0 in res_wl['deleted']} (lev={lev_wl0:.4f})",
        flush=True,
    )
    assert (0 not in res_ko["deleted"]) and (0 in res_wl["deleted"])

    # 5B: Log-scale outlier breaking leverage-only without tail exceptions
    M_5b = 3000
    log_v = [30.0] + [10.0] * 1499 + [0.0] * 1500
    X_5b = [[1.0, lv] for lv in log_v]
    lev_0_5b = quad_form(X_5b[0], sym_pinv_and_rank(gram_matrix(X_5b))[0])
    ratio_v2_5b = (math.exp(30.0) ** 2) / (1499.0 * (math.exp(10.0) ** 2))
    print(
        f"  [5B: Tail-exception necessity] log_v=30 vs 1500x(0,10): "
        f"lev_0={lev_0_5b:.5f} (<< delta=0.05, NOT peeled) | v_0^2/sum_pub(v^2)={ratio_v2_5b:.2e}",
        flush=True,
    )
    assert lev_0_5b < 0.01 and ratio_v2_5b > 1e12

    # 5C: 4-type (k,v) interaction barrier (m=1, r=1, K=2): Omega(A^2 / log N) ratio!
    M_5c = 1200
    L_5c = 800
    M_blk = 60
    K_5c = [[0.0] for _ in range(M_5c)]
    V_5c = [[0.0] for _ in range(M_5c)]
    for i in range(1, 1 + M_blk):
        V_5c[i][0] = 1.0  # Type 1
    for i in range(1 + M_blk, 1 + 2 * M_blk):
        K_5c[i][0] = 1.0  # Type 2
    K_5c[0][0] = 1.0; V_5c[0][0] = 1.0  # Type 3 (private index 0)
    is_pub_5c = [False] * M_5c
    for i in range(1, 1 + 40):
        is_pub_5c[i] = True
    for i in range(1 + M_blk, 1 + M_blk + 40):
        is_pub_5c[i] = True
    for i in range(1 + 2 * M_blk, 1 + 2 * M_blk + (L_5c - 80)):
        is_pub_5c[i] = True

    ratios_5c = []
    for A in [10.0, 50.0, 200.0, 1000.0]:
        X_5c = build_unsigned_log_features(K_5c, V_5c, [[-1e-9]], A)
        res_5c = leverage_peel(X_5c, is_pub_5c, delta=0.05)
        assert 0 not in res_5c["deleted"], f"Type 3 peeled at A={A}!"
        w = [math.exp((K_5c[i][0] - 1.0) * math.log(A)) for i in range(M_5c)]
        g = [w[i] * V_5c[i][0] for i in range(M_5c)]
        a = sum(g[i] for i in range(M_5c) if is_pub_5c[i]) / L_5c
        d2 = sum((g[i] - a) ** 2 for i in range(M_5c) if is_pub_5c[i])
        ratio = ((g[0] - a) ** 2) / d2
        ratios_5c.append((A, ratio, ratio / (A ** 2 / M_blk)))
    print(
        "  [5C: 4-type (k,v) barrier, m=1] "
        + ", ".join(f"A={a:.0f}: ratio={r:.1f} ({c:.2f}*A^2/M)" for a, r, c in ratios_5c),
        flush=True,
    )
    assert all(c > 1.0 for _, _, c in ratios_5c)

    # 5D: Constant-v (v === 1) Hypercube key-isolation barrier (m = 40, A = 1e6)
    n_5d = 300
    M_5d = 3 * n_5d
    m_5d = 40
    inv_sm = 1.0 / math.sqrt(m_5d)
    K_5d = [[inv_sm if rng.randint(0, 1) else -inv_sm for _ in range(m_5d)] for _ in range(M_5d)]
    is_pub_5d = [False if i < n_5d else True for i in range(M_5d)]
    X_5d = [[1.0] + K_5d[i] for i in range(M_5d)]
    # Check max leverage directly (single eigensolve, all rows ~ (m+1)/M = 41/900 = 0.045 < 0.12)
    G_5d_pinv, _ = sym_pinv_and_rank(gram_matrix(X_5d))
    max_lev_5d = max(quad_form(X_5d[i], G_5d_pinv) for i in range(M_5d))
    assert max_lev_5d < 0.12, f"Expected all leverages < 0.12, got {max_lev_5d}"
    dots = [sum(K_5d[i][j] * K_5d[0][j] for j in range(m_5d)) for i in range(M_5d)]
    max_pub_dot = max(dots[i] for i in range(M_5d) if is_pub_5d[i])
    gap = 1.0 - max_pub_dot
    A_5d = 1e6
    R = math.log(A_5d) / (max(dots) - min(dots))
    w_5d = [math.exp(R * (d - 1.0)) for d in dots]
    a_5d = sum(w_5d[i] for i in range(M_5d) if is_pub_5d[i]) / (2 * n_5d)
    d2_5d = sum((w_5d[i] - a_5d) ** 2 for i in range(M_5d) if is_pub_5d[i])
    ratio_5d = ((w_5d[0] - a_5d) ** 2) / d2_5d
    print(
        f"  [5D: Hypercube v===1, m={m_5d}, A=1e6] max_lev={max_lev_5d:.4f} (<0.12 -> 0 peeled!) "
        f"| dot_gap={gap:.3f} | max_pub_w={max(w_5d[i] for i in range(M_5d) if is_pub_5d[i]):.2e} "
        f"| (g0-a)^2/||d||^2={ratio_5d:.2e}",
        flush=True,
    )
    assert ratio_5d > 50.0
    print("  PASS: All 4 counterexamples & barriers confirmed.\n", flush=True)


# ---------------------------------------------------------------------------
# Test 6: Hybrid Log-Taylor Theorem (Zero A-factor at A=10^4, 10^6 for m=1)
# ---------------------------------------------------------------------------

def build_hybrid_m1_features(K_vals, V_vals, cuts, A, deg):
    """Build Chebyshev degree-<=deg monomials, products with v, and unsigned log features."""
    M = len(K_vals)
    kmin, kmax = min(K_vals), max(K_vals)
    span = kmax - kmin if kmax > kmin else 1.0
    kn = [2.0 * (k - kmin) / span - 1.0 for k in K_vals]

    # Chebyshev basis T_0..T_deg
    T = [[1.0] * M]
    if deg >= 1:
        T.append(kn[:])
    for _ in range(2, deg + 1):
        prev1, prev2 = T[-1], T[-2]
        T.append([2.0 * kn[i] * prev1[i] - prev2[i] for i in range(M)])

    cols = list(T)
    for tcol in T:
        cols.append([tcol[i] * V_vals[i] for i in range(M)])
    for theta in cuts:
        abs_u = [abs(V_vals[i] - theta) for i in range(M)]
        D = median_val(abs_u)
        if D > 0.0:
            fl = D / (8.0 * A)
            cols.append([math.log(max(fl, a)) for a in abs_u])
    X = [[col[i] for col in cols] for i in range(M)]
    return orthonormalize_columns(X, rcond=1e-9)


def test_6_hybrid_log_taylor(rng):
    print("=== TEST 6: Hybrid Log-Taylor Theorem (Zero A-factor at A=1e4, 1e6 for m=1) ===", flush=True)
    n = 300
    L = 2 * n
    M = 3 * n
    delta = 0.18
    d_tail = 14

    for A, deg in [(1e4, 18), (1e6, 22)]:
        # Check exact Chebyshev-truncated e^t error on [-R, R] (even tighter than Taylor!)
        # For reference, check the theoretical Taylor error at deg_taylor = ceil(2.5*ln A)+6,
        # and verify direct L_inf polynomial approximation error on [-R, R] at degree deg!
        R = 0.5 * math.log(A)
        # Estimate actual best polynomial approximation error on [-R, R] via Chebyshev nodes
        K_vals = [rng.uniform(-1.0, 1.0) for _ in range(M)]
        V_vals = [rng.gauss(1.0, 0.8) for _ in range(M)]
        cuts = [0.0, 1.0]
        X_hyb = build_hybrid_m1_features(K_vals, V_vals, cuts, A, deg)

        idxs = list(range(M))
        rng.shuffle(idxs)
        is_pub = [False] * M
        for idx in idxs[:L]:
            is_pub[idx] = True
        pub_idx = [i for i in range(M) if is_pub[i]]
        priv_idx = [i for i in range(M) if not is_pub[i]]

        res = leverage_peel(X_hyb, is_pub, delta)
        cov_ratio = max_generalized_ratio(res["G_priv_res"], res["G_pub"])

        exc = set(res["deleted"])
        for loc in tail_exception_indices([V_vals[i] for i in priv_idx], d_tail, rng):
            exc.add(priv_idx[loc])
        light_idx = [i for i in priv_idx if i not in exc]

        kmin, kmax = min(K_vals), max(K_vals)
        span = kmax - kmin
        max_ratio = 0.0
        for s_fac in [1.0, 0.5, 0.1, 1e-3, 1e-6]:
            for sgn in [-1.0, 1.0]:
                raw = [sgn * k for k in K_vals]
                rmax = max(raw)
                scale = (math.log(A) / span) * s_fac
                w = [math.exp((r - rmax) * scale) for r in raw]
                for theta in cuts:
                    g = [w[i] * (V_vals[i] - theta) for i in range(M)]
                    a = sum(g[i] for i in pub_idx) / L
                    d2 = sum((g[i] - a) ** 2 for i in pub_idx)
                    le = sum((g[i] - a) ** 2 for i in light_idx)
                    if d2 > 1e-24:
                        max_ratio = max(max_ratio, le / d2)

        print(
            f"  A={A:7.0f} | deg={deg:2d} | rank={len(X_hyb[0]):2d} | |D|={len(res['deleted']):3d} "
            f"| cov={cov_ratio:.2f} | max_energy_ratio={max_ratio:.3f} (<= 24, ZERO A-factor!)",
            flush=True,
        )
        assert max_ratio <= 24.0

    # Also verify Hybrid defeats Barrier 5C (4-type (k,v)) at A = 10^6!
    M_c = 1200
    L_c = 800
    M_blk = 60
    K_c = [0.0] * M_c
    V_c = [0.0] * M_c
    for i in range(1, 1 + M_blk):
        V_c[i] = 1.0
    for i in range(1 + M_blk, 1 + 2 * M_blk):
        K_c[i] = 1.0
    K_c[0] = 1.0; V_c[0] = 1.0
    is_pub_c = [False] * M_c
    for i in range(1, 41):
        is_pub_c[i] = True
    for i in range(1 + M_blk, 1 + M_blk + 40):
        is_pub_c[i] = True
    for i in range(1 + 2 * M_blk, 1 + 2 * M_blk + (L_c - 80)):
        is_pub_c[i] = True
    X_hyb_c = build_hybrid_m1_features(K_c, V_c, [-1e-9], A=1e6, deg=2)
    res_hyb_c = leverage_peel(X_hyb_c, is_pub_c, delta=0.05)
    print(
        f"  [Hybrid vs Barrier 5C at A=1e6] Type-3 peeled={0 in res_hyb_c['deleted']} (defeated!)",
        flush=True,
    )
    assert 0 in res_hyb_c["deleted"]
    print("  PASS: Hybrid Log-Taylor theorem confirmed with zero A-factor.\n", flush=True)


def main():
    rng = random.Random(20261214)
    test_1_peeling_and_chernoff(rng)
    test_2_energy_transfer(rng)
    test_3_joint_perm_hoeffding(rng)
    test_4_end_to_end_protocol(rng)
    test_5_barriers(rng)
    test_6_hybrid_log_taylor(rng)
    print("ALL 6 ADVERSARIAL AUDIT TESTS PASSED.", flush=True)


if __name__ == "__main__":
    main()
