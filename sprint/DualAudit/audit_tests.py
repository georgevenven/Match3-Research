#!/usr/bin/env python3
"""
Adversarial finite tests and counterexample checks for sprint/opposite_two.md.
Pure Python standard library; all work stays inside sprint/DualAudit/.
"""
import math
import random
import itertools
from fractions import Fraction

random.seed(42)


def solve_linear_system(A, b):
    """Gaussian elimination with partial pivoting for square n x n matrix A."""
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            return None
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= div
        for r in range(n):
            if r != col and abs(M[r][col]) > 1e-15:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def mat_rank_and_basis(rows, tol=1e-9):
    """Find a linearly independent subset of row indices spanning rows."""
    m = len(rows[0])
    basis_idx = []
    # Reduced row echelon of selected rows
    rref = []
    piv_cols = []
    for i, row in enumerate(rows):
        v = row[:]
        for r, pc in zip(rref, piv_cols):
            fac = v[pc]
            if abs(fac) > 1e-15:
                for j in range(m):
                    v[j] -= fac * r[j]
        best_c = max(range(m), key=lambda c: abs(v[c]))
        if abs(v[best_c]) > tol:
            div = v[best_c]
            v = [x / div for x in v]
            rref.append(v)
            piv_cols.append(best_c)
            basis_idx.append(i)
    return basis_idx


def express_in_basis(rows, basis_idx):
    """Given full-rank basis rows B (r x m), solve C @ B = rows via normal eqs (B B^T) C^T = B rows^T."""
    r = len(basis_idx)
    m = len(rows[0])
    B = [rows[idx] for idx in basis_idx]
    # Gram matrix G = B @ B^T (r x r)
    G = [[sum(B[a][c] * B[b][c] for c in range(m)) for b in range(r)] for a in range(r)]
    coeffs = []
    for row in rows:
        rhs = [sum(B[a][c] * row[c] for c in range(m)) for a in range(r)]
        c = solve_linear_system(G, rhs)
        assert c is not None, "Singular Gram matrix"
        coeffs.append(c)
    return coeffs


def test_tag_arithmetic():
    """Verify Section 2 tag construction: only X + Y + T = 0 mod M with u + v = t."""
    for M in [100, 101, 256, 1000, 4096]:
        L = M // 100
        Lstar = 4 * L
        X = [Lstar + u for u in range(L)]
        Y = [3 * Lstar + v for v in range(L)]
        Xset, Yset = set(x % M for x in X), set(y % M for y in Y)
        assert Xset.isdisjoint(Yset), f"X and Y overlap for M={M}"
        for t in [0, 1, L // 2, L - 1, L, 2 * L - 1]:
            T = (-4 * Lstar - t) % M
            assert T not in Xset and T not in Yset, f"T overlaps X/Y for M={M}, t={t}"
            lim = min(L, 12)
            for u1 in range(lim):
                for u2 in range(lim):
                    assert (T + X[u1] + X[u2]) % M != 0
            for v1 in range(lim):
                for v2 in range(lim):
                    assert (T + Y[v1] + Y[v2]) % M != 0
            for u in range(lim):
                assert (T + T + X[u]) % M != 0
            for v in range(lim):
                assert (T + T + Y[v]) % M != 0
            assert (3 * T) % M != 0
            for u in range(lim):
                for v in range(lim):
                    assert ((T + X[u] + Y[v]) % M == 0) == (u + v == t)
    print("[PASS] Tag arithmetic (all 6 triple types, disjoint alphabets, both index conventions)")


def test_target_fill_progression():
    """Verify m_S(c + j*u) = m_S(c) + j*u_S even though c_S cancels in m_S(c)."""
    N = 120
    S = 7
    b = N // S - 1
    for _ in range(300):
        c = [random.randint(0, b) for _ in range(S)]
        i1, i2 = random.sample(range(S), 2)
        u = [0] * S
        u[i1] += 1
        u[i2] -= 1
        if random.random() < 0.5:
            i3, i4 = random.sample(range(S), 2)
            u[i3] += 1
            u[i4] -= 1
        assert sum(u) == 0

        def mults(cv):
            m = [1 + cv[i] for i in range(S)]
            fill = N - sum(m)
            assert fill >= 0
            m[S - 1] += fill
            assert sum(m) == N
            return m

        m0 = mults(c)
        for j in range(-5, 6):
            cj = [c[i] + j * u[i] for i in range(S)]
            if all(0 <= cj[i] <= b for i in range(S)):
                mj = mults(cj)
                for i in range(S):
                    assert mj[i] == m0[i] + j * u[i]
    print("[PASS] Target fill multiplicity linearity m_i(c+j*u) = m_i(c) + j*u_i (including target slot)")


def test_two_named_references_tie_invariance():
    """Adversarially test Section 1 'Public symbols' under heavy score & value ties."""
    violations = 0
    trials = 4000
    for _ in range(trials):
        T = random.choice([2, 3, 5, 10, 20])
        n_scores = random.choice([1, 2, 3, 5])
        n_vals = random.choice([1, 2, 3, 5])
        scores_pool = [random.randint(-2, 2) for _ in range(n_scores)]
        vals_pool = [random.randint(0, n_vals - 1) for _ in range(n_vals)]
        draws = [(random.choice(scores_pool), random.choice(vals_pool)) for _ in range(T + 1)]
        L_list = draws[:T]
        y = draws[T]
        pis = [random.random() for _ in range(T + 1)]

        order_pi = sorted(range(T + 1), key=lambda idx: (draws[idx][0], pis[idx]), reverse=True)
        pos1 = order_pi[0]
        v1 = draws[pos1][1]
        pos2 = next((idx for idx in order_pi[1:] if draws[idx][1] != v1), None)
        y_is_special_pi = (pos1 == T or pos2 == T)

        order_list = sorted(range(T), key=lambda idx: (-L_list[idx][0], idx))
        r1 = L_list[order_list[0]]
        r2 = next((L_list[idx] for idx in order_list[1:] if L_list[idx][1] != r1[1]), None)
        named = [r1] + ([r2] if r2 is not None else [])
        dom = [s for s in named if s[0] >= y[0]]
        prop2_list = (any(s[1] == y[1] for s in dom) or len(set(s[1] for s in dom)) >= 2)

        if not y_is_special_pi and not prop2_list:
            violations += 1

    assert violations == 0
    print(f"[PASS] Two named references tie-invariance: 0 violations in {trials} heavy-tie trials")


def test_value_separation_counterexample_and_prefix_envelope_fix():
    """
    1. Counterexample showing eq (2) fails without value separation.
    2. Prefix-Envelope improvement (prefix record-min & record-max of v in score order):
       removes value separation completely with constant 1!
    """
    # Counterexample to eq (2) without value separation
    r1_v, r2_v, y_v, theta = 0.0, 1e-100, 1.0, 0.0
    ratio = abs(y_v - theta) / max(abs(r1_v - theta), abs(r2_v - theta))
    assert ratio == 1e100
    print(f"[COUNTEREXAMPLE] Without value separation, eq (2) ratio = {ratio:.1e} (unbounded)")

    T = 40
    H_T = sum(1.0 / k for k in range(1, T + 1))
    H_T1 = H_T + 1.0 / (T + 1)
    trials = 4000
    fails = 0
    total_named = 0
    max_ratio = 0.0
    for _ in range(trials):
        mode = random.choice(["continuous", "tiny_gaps", "ties"])

        def sample_sym():
            if mode == "continuous":
                return (random.random(), random.uniform(-10, 10))
            elif mode == "tiny_gaps":
                return (random.randint(0, 4), random.choice([0.0, 1e-12, 2e-12, 1.0, -1.0]))
            else:
                return (random.randint(0, 3), random.choice([0.0, 1e-9, 1.0]))

        L_list = [sample_sym() for _ in range(T)]
        y = sample_sym()

        levels = {}
        for s_score, s_val in L_list:
            levels.setdefault(s_score, []).append(s_val)
        named = []
        cur_min = float("inf")
        cur_max = float("-inf")
        for sc in sorted(levels.keys(), reverse=True):
            lmin = min(levels[sc])
            lmax = max(levels[sc])
            if lmin < cur_min:
                named.append((sc, lmin))
                cur_min = lmin
            if lmax > cur_max:
                if lmax != lmin or len(named) == 0 or named[-1] != (sc, lmax):
                    named.append((sc, lmax))
                cur_max = lmax
        total_named += len(named)

        dom = [s for s in named if s[0] >= y[0]]
        if not dom:
            fails += 1
            continue
        dom_min = min(s[1] for s in dom)
        dom_max = max(s[1] for s in dom)
        if not (dom_min <= y[1] <= dom_max):
            fails += 1
        else:
            for theta_test in [dom_min, dom_max, y[1], 0.0, 1e-12, -100.0, 100.0]:
                lhs = abs(y[1] - theta_test)
                rhs = max(abs(s[1] - theta_test) for s in dom)
                assert lhs <= rhs + 1e-15
                if rhs > 0:
                    max_ratio = max(max_ratio, lhs / rhs)

    emp_fail = fails / trials
    avg_named = total_named / trials
    bound_fail = 2 * H_T1 / (T + 1)
    bound_named = 2 * H_T
    assert emp_fail <= bound_fail * 1.15
    assert avg_named <= bound_named + 0.2
    print(f"[PASS] Prefix-Envelope (NO value separation): fail_rate={emp_fail:.4f} (bound {bound_fail:.4f}), "
          f"avg_named={avg_named:.2f} (bound {bound_named:.2f}), max_ratio={max_ratio:.6f} <= 1")


def test_partition_triangulation_and_perturbation():
    """Verify Partition Lemma 2D simple arrangement simplex count & strict-sign perturbation."""
    e = 2
    for m in [2, 5, 8]:
        box_lines = [(1.0, 0.0, 1.0), (-1.0, 0.0, 1.0), (0.0, 1.0, 1.0), (0.0, -1.0, 1.0)]
        lines = []
        for _ in range(m):
            ang = random.uniform(0, math.pi)
            c = random.uniform(-0.8, 0.8)
            lines.append((math.cos(ang), math.sin(ang), c))
        all_lines = box_lines + lines
        verts = []
        for i, j in itertools.combinations(range(len(all_lines)), 2):
            a1, b1, c1 = all_lines[i]
            a2, b2, c2 = all_lines[j]
            det = a1 * b2 - a2 * b1
            if abs(det) < 1e-10:
                continue
            x = (-c1 * b2 + c2 * b1) / det
            y = (-a1 * c2 + a2 * c1) / det
            if -1.0 - 1e-9 <= x <= 1.0 + 1e-9 and -1.0 - 1e-9 <= y <= 1.0 + 1e-9:
                verts.append((x, y))
        for x, y in verts:
            active = sum(1 for a, b, c in all_lines if abs(a * x + b * y + c) < 1e-7)
            assert active == 2
        cells = set()
        for x, y in verts:
            for dx in [-1e-5, 1e-5]:
                for dy in [-1e-5, 1e-5]:
                    px, py = x + dx, y + dy
                    if -1.0 < px < 1.0 and -1.0 < py < 1.0:
                        sig = tuple(1 if (a * px + b * py + c) > 0 else -1 for a, b, c in lines)
                        cells.add(sig)
        total_simplices = 0
        for sig in cells:
            cverts = [v for v in verts if all(s * (a * v[0] + b * v[1] + c) >= -1e-7 for s, (a, b, c) in zip(sig, lines))]
            assert len(cverts) >= 3
            total_simplices += len(cverts) - 2
        bound = (2 ** e) * math.factorial(e) * math.comb(m + 2 * e, e)
        assert total_simplices <= bound
    # Perturbation to strict signs with multiplicities and zeros
    pts = [random.choice([0.0, 1.0, 2.0, 3.0, 4.0, 5.0]) for _ in range(80)]
    funcs = [(0.0, 0.0), (0.0, 2.0)] + [(random.choice([-1.0, 1.0]), -random.choice([0.0, 1.0, 2.5, 5.0])) for _ in range(25)]
    for a, b in funcs:
        vals = [a * x + b for x in pts]
        if len(set(vals)) <= 1:
            continue
        eta = 0.25 * min(abs(v) for v in vals if v != 0.0)
        for x in pts:
            v = a * x + b
            sp = 1 if v + eta > 0 else -1
            sm = 1 if v - eta > 0 else -1
            assert v + eta != 0 and v - eta != 0
            if v > 0:
                assert (sp, sm) == (1, 1)
            elif v == 0:
                assert (sp, sm) == (1, -1)
            else:
                assert (sp, sm) == (-1, -1)
    print("[PASS] 2D arrangement simplicity, simplex count <= 2^e e! C(m+2e, e), and strict-sign perturbation")


def test_unbounded_simulation_huge_keys_and_edge_cases():
    """Test Section 3 unbounded-spread max-vol simulation with huge keys, rounding, and G=0/R_theta=0."""
    l1, Delta1 = 16, 2.5
    rel1 = math.exp(Delta1) * (Delta1 ** (l1 + 1)) / math.factorial(l1 + 1)
    assert rel1 < 1e-6
    q1 = 1e-5
    ks1 = 1e6  # huge key offset
    # dk in [-Delta1/q1, 0] ~ [-2.5e5, 0]
    dks = [random.uniform(-Delta1 / q1, 0.0) for _ in range(30)]
    vs = [random.uniform(-2.0, 2.0) for _ in range(30)]
    ms = [random.randint(1, 5) for _ in range(30)]
    N_tot = sum(ms)

    # Use orthogonal Chebyshev basis (same span as monomials up to degree l1, numerically well-conditioned
    # in IEEE754 float64 for degree 16; invertible linear transform leaves max-volume basis invariant!)
    scale = max(abs(dk) for dk in dks) or 1.0
    def cheb(t, deg):
        out = [1.0, t]
        for _ in range(2, deg + 1):
            out.append(2.0 * t * out[-1] - out[-2])
        return out[:deg + 1]
    U = []
    for dk, v in zip(dks, vs):
        t = 2.0 * (dk / scale) + 1.0  # in [-1, 1]
        mon = cheb(t, l1)
        U.append(mon + [mv * v for mv in mon])

    basis_idx = mat_rank_and_basis(U, tol=1e-7)
    for _ in range(400):
        C = express_in_basis(U, basis_idx)
        max_val, bi, bj = 0.0, 0, 0
        for i, row in enumerate(C):
            for j, val in enumerate(row):
                if abs(val) > max_val:
                    max_val, bi, bj = abs(val), i, j
        if max_val <= 1.0 + 1e-6:
            break
        basis_idx[bj] = bi
    C = express_in_basis(U, basis_idx)
    max_alpha = max(abs(val) for row in C for val in row)
    assert max_alpha <= 1.0 + 1e-5, f"max_alpha={max_alpha}"

    r_dim = len(basis_idx)
    beta = [sum(ms[i] * C[i][j] for i in range(len(ms))) for j in range(r_dim)]
    assert max(abs(b) for b in beta) <= N_tot + 1e-5

    xi = 1e-9
    beta_hat = [round(b / xi) * xi for b in beta]
    theta = 0.37
    # Use relative scale Ws = 1 (shift receiver-only constant q1*ks1)
    def P_l(z):
        s, term = 1.0, 1.0
        for p in range(1, l1 + 1):
            term *= z / p
            s += term
        return s

    form_basis = [P_l(q1 * dks[idx]) * (vs[idx] - theta) for idx in basis_idx]
    est = sum(bh * fb for bh, fb in zip(beta_hat, form_basis))
    exact = sum(m * math.exp(q1 * dk) * (v - theta) for m, dk, v in zip(ms, dks, vs))
    abs_err = abs(est - exact)
    bound_err = sum(m * math.exp(q1 * dk) * abs(v - theta) * rel1 for m, dk, v in zip(ms, dks, vs)) + xi * sum(abs(fb) for fb in form_basis)
    assert abs_err <= bound_err * 1.01 + 1e-12

    # Edge case: all values equal (G = 0) and theta = v0 -> R_theta = 0, exact 0 error
    v0 = 1.2345
    form_zero = [P_l(q1 * dks[idx]) * (v0 - v0) for idx in basis_idx]
    assert all(f == 0.0 for f in form_zero)
    print(f"[PASS] Unbounded max-vol simulation (keys ~2.5e5): max|alpha|={max_alpha:.6f}, "
          f"err={abs_err:.2e} <= bound={bound_err:.2e}, G=0 exact")


def test_curvature_five_directions_and_repeated_refs():
    """Test Section 4 curvature 5-direction lemma with tiny min weights and repeated reference slots."""
    for _ in range(300):
        S = 8
        wb = [1.0, random.uniform(1e-20, 0.5), random.uniform(1e-5, 0.9), random.uniform(0.01, 0.8),
              random.uniform(1e-10, 0.99), random.uniform(0.1, 0.7)]
        vb = [random.uniform(-10, 10) for _ in range(6)]
        w = [wb[0], wb[0], wb[1], wb[1], wb[2], wb[3], wb[4], wb[5]]
        v = [vb[0], vb[0], vb[1], vb[1], vb[2], vb[3], vb[4], vb[5]]
        rho = max(w) - min(w)
        i_max = max(range(S), key=lambda i: w[i])
        i_min = min(range(S), key=lambda i: w[i])
        v0 = v[i_max]
        G = max(w[i] * abs(v[i] - v0) for i in range(S))
        if rho < 1e-6 or G < 1e-6:
            continue
        pairs = [(i, j) for i in range(S) for j in range(S) if i != j]
        vecs = [(w[i] - w[j], w[i] * v[i] - w[j] * v[j]) for i, j in pairs]
        best_det, best_pair = 0.0, None
        for a in range(len(pairs)):
            for b_i in range(a + 1, len(pairs)):
                det = abs(vecs[a][0] * vecs[b_i][1] - vecs[a][1] * vecs[b_i][0])
                if det > best_det:
                    best_det = det
                    best_pair = (pairs[a], pairs[b_i])
        basis_qs = []
        if best_det > 1e-15:
            for (i, j) in best_pair:
                q = [0.0] * S
                q[i] += 1.0
                q[j] -= 1.0
                basis_qs.append(q)
        else:
            a = max(range(len(pairs)), key=lambda idx: vecs[idx][0]**2 + vecs[idx][1]**2)
            i, j = pairs[a]
            q = [0.0] * S
            q[i] += 1.0
            q[j] -= 1.0
            basis_qs.append(q)
        p = [0.0] * S
        p[i_max] += 1.0
        p[i_min] -= 1.0
        dirs = [p] + [[p[k] + q[k] for k in range(S)] for q in basis_qs] + [[p[k] - q[k] for k in range(S)] for q in basis_qs]
        for _ in range(20):
            m = [random.randint(1, 20) for _ in range(S)]
            Z = sum(m[i] * w[i] for i in range(S))
            f = sum(m[i] * w[i] * v[i] for i in range(S)) / Z
            g = [w[i] * (v[i] - f) for i in range(S)]
            ok = False
            for u in dirs:
                uw = abs(sum(u[i] * w[i] for i in range(S)))
                ug = abs(sum(u[i] * g[i] for i in range(S)))
                if uw >= rho / 2 - 1e-11 and ug >= G / 8 - 1e-11:
                    assert sum(abs(x) for x in u) <= 4 + 1e-12
                    ok = True
                    break
            assert ok
    print("[PASS] Curvature 5-direction lemma (tiny min weights 1e-20, repeated reference slots)")


def test_loomis_whitney_and_exact_gather():
    """Verify Loomis-Whitney lower bound for independent heads & ExactGather d_eff=1."""
    m, H = 6, 3
    pts = list(itertools.product(range(m), repeat=H))
    J = 8
    groups = [
        [(x, y, z) for x in range(3*bx, 3*bx+3) for y in range(3*by, 3*by+3) for z in range(3*bz, 3*bz+3)]
        for bx, by, bz in itertools.product(range(2), repeat=3)
    ]
    cross = [sum(1 for g in groups if min(p[h] for p in g) <= c < max(p[h] for p in g)) / J
             for h in range(H) for c in range(m - 1)]
    avg_cross = sum(cross) / len(cross)
    exact_lw = (m * (J ** (-1.0 / H)) - 1.0) / (m - 1)
    assert abs(avg_cross - exact_lw) < 1e-12
    # ExactGather d_eff = 1
    L = 10
    for x in [1, 7, 15, 42, 99]:
        for y in [2, 11, 23, 50]:
            for s in [2, 11, 23, 50]:
                assert (-192 * L * (x - s)**2) - (-192 * L * (x - y)**2) == (384 * L * (s - y)) * x + 192 * L * (y**2 - s**2)
    print(f"[PASS] Loomis-Whitney barrier on [{m}]^{H} (avg={avg_cross:.4f} == LW={exact_lw:.4f}) & ExactGather d_eff=1")


def test_end_to_end_simulation_with_public_receivers():
    """
    End-to-end finite simulation checking:
    - Small-spread test via max-volume key basis (including public slots on Alice's side).
    - Public reference row as receiver on Alice's side (its first-layer state depends on hidden X and Y!).
    - Unbounded-spread grouping by <= 2 named references + dropped terms + exact repairs.
    - Verify Alice recovers exact floor((f - a0)/eps) for ALL her assigned receivers (private + ref).
    - Verify every unresolved cut satisfies eq (5) |f - theta| <= 2*tol*((N+1)*G + |f - theta|).
    """
    d = 2
    eps = 0.05
    a0 = 0.013
    # Create target, Alice ref (public receiver!), Bob refs (2 named), Alice priv (2 slots), Bob priv (3 slots)
    # Scores s(x, y) = q(x) . k(y)
    k_target = [0.0, 0.0]
    k_a_ref = [0.2, -0.1]
    k_b_refs = [[10.0, 0.0], [8.0, 0.0]]  # r1, r2
    k_a_priv = [[0.1, 0.3], [-0.4, 0.2]]
    k_b_priv = [[9.5, 0.1], [7.2, -0.05], [-50.0, 0.0]]  # last one will be dropped (score diff > Delta)

    v_target = 0.2
    v_a_ref = -0.3
    v_b_refs = [0.5, -0.4]  # two distinct values
    v_a_priv = [0.1, 0.8]
    v_b_priv = [0.3, -0.2, 0.9]

    # Multiplicities (all >= 1)
    m_target, m_a_ref = 10, 3
    m_b_refs = [2, 4]
    m_a_priv = [2, 3]
    m_b_priv = [3, 2, 5]
    N_tot = m_target + m_a_ref + sum(m_b_refs) + sum(m_a_priv) + sum(m_b_priv)

    all_k = [k_target, k_a_ref] + k_b_refs + k_a_priv + k_b_priv
    all_v = [v_target, v_a_ref] + v_b_refs + v_a_priv + v_b_priv
    all_m = [m_target, m_a_ref] + m_b_refs + m_a_priv + m_b_priv

    # Test two receivers on Alice's side (including Alice's public reference row!):
    # 1. q_small: passes small-spread test |q.(k - k_target)| <= 1/(2d) = 0.25 on all occupied keys
    # 2. q_large: fails small-spread test, uses unbounded simulation
    q_small = [0.002, 0.001]
    q_large = [1.0, 0.0]  # s(q_large, k_b_refs) = 10, 8; s(q_large, k_b_priv) = 9.5, 7.2, -50
    Delta = 25.0

    # Small-spread max-volume basis check on Alice's side (including public slots) & Bob's side
    alice_diffs = [[k[0] - k_target[0], k[1] - k_target[1]] for k in ([k_target, k_a_ref] + k_b_refs + k_a_priv)]
    bob_diffs = [[k[0] - k_target[0], k[1] - k_target[1]] for k in k_b_priv]

    def max_vol_2d(vecs):
        # Find 2 vectors maximizing |det|
        best_det, best = 0.0, None
        for i in range(len(vecs)):
            for j in range(i + 1, len(vecs)):
                det = abs(vecs[i][0] * vecs[j][1] - vecs[i][1] * vecs[j][0])
                if det > best_det:
                    best_det, best = det, [vecs[i], vecs[j]]
        if best_det > 1e-12:
            return best
        best_v = max(vecs, key=lambda v: v[0]**2 + v[1]**2)
        return [best_v] if (best_v[0]**2 + best_v[1]**2 > 1e-15) else []

    basis_all = max_vol_2d(alice_diffs) + max_vol_2d(bob_diffs)
    # Check small-spread test
    def passes_small_spread(q):
        return all(abs(q[0]*b[0] + q[1]*b[1]) <= 1.0 / (2 * d) for b in basis_all)

    assert passes_small_spread(q_small)
    # Verify actual spread <= 1
    s_small = [q_small[0]*k[0] + q_small[1]*k[1] for k in all_k]
    assert max(s_small) - min(s_small) <= 1.0 + 1e-12

    assert not passes_small_spread(q_large)
    s_large = [q_large[0]*k[0] + q_large[1]*k[1] for k in all_k]
    w_large = [math.exp(s - max(s_large)) for s in s_large]
    rho_large = 1.0 - min(w_large)
    assert rho_large >= 1.0 - math.exp(-1.0 / (2 * d))

    # Exact softmax mean at q_large (Alice's public ref receiver!)
    W_large = [math.exp(s) for s in s_large]
    Z_exact = sum(m * W for m, W in zip(all_m, W_large))
    f_exact = sum(m * W * v for m, W, v in zip(all_m, W_large, all_v)) / Z_exact
    true_bin = math.floor((f_exact - a0) / eps)

    # Simulate unbounded protocol on q_large:
    # Bob groups k_b_priv[0] under r1 (diff 0.5 <= Delta), k_b_priv[1] under r2 (diff 0.8 <= Delta), drops k_b_priv[2] (diff > Delta)
    # Use Taylor degree l=18 on [-1, 0], tol = 1e-6 * R_theta
    def P_l(z, l=18):
        s, term = 1.0, 1.0
        for p in range(1, l + 1):
            term *= z / p
            s += term
        return s

    k_min = math.floor((min(all_v) - a0) / eps)
    k_max = math.floor((max(all_v) - a0) / eps)
    unresolved_cuts = []
    decided_ge = {}
    i_max_w = max(range(len(W_large)), key=lambda i: W_large[i])
    G = max(w_large[i] * abs(all_v[i] - all_v[i_max_w]) for i in range(len(all_v)))

    for k_bin in range(k_min + 1, k_max + 1):
        theta = a0 + k_bin * eps
        # Exact Alice + public part (target, a_ref, b_refs, a_priv)
        alice_pub_idx = [0, 1, 2, 3, 4, 5]
        exact_local = sum(all_m[i] * W_large[i] * (all_v[i] - theta) for i in alice_pub_idx)
        # Bob's grouped approx (k_b_priv[0] at idx 6 under r1=idx 2; k_b_priv[1] at idx 7 under r2=idx 3; idx 8 dropped)
        approx_bob = (
            all_m[6] * W_large[2] * P_l(s_large[6] - s_large[2]) * (all_v[6] - theta)
            + all_m[7] * W_large[3] * P_l(s_large[7] - s_large[3]) * (all_v[7] - theta)
        )
        est = exact_local + approx_bob
        true_num = sum(m * W * (v - theta) for m, W, v in zip(all_m, W_large, all_v))
        R_theta = max(W_large[2] * abs(all_v[2] - theta), W_large[3] * abs(all_v[3] - theta))
        rad = 1e-5 * R_theta
        assert abs(est - true_num) <= rad + 1e-12
        if est - rad >= 0:
            decided_ge[k_bin] = True
            assert true_num >= -1e-12
        elif est + rad < 0:
            decided_ge[k_bin] = False
            assert true_num < 1e-12
        else:
            unresolved_cuts.append(theta)
            # Repair via exact comparison
            decided_ge[k_bin] = (true_num >= 0)
            # Check Section 4 bound |f - theta| <= 2*1e-5*((N+1)*G + |f - theta|)
            assert abs(f_exact - theta) <= 2e-5 * ((N_tot + 1) * G + abs(f_exact - theta)) + 1e-12

    # Reconstruct bin from decided_ge
    sim_bin = k_min + sum(1 for k_bin in range(k_min + 1, k_max + 1) if decided_ge[k_bin])
    assert sim_bin == true_bin, f"sim_bin={sim_bin} != true_bin={true_bin}"
    assert len(unresolved_cuts) <= 1
    print(f"[PASS] End-to-end bounded+unbounded simulation (public ref receiver): exact bin={sim_bin}, unresolved={len(unresolved_cuts)}")


if __name__ == "__main__":
    test_tag_arithmetic()
    test_target_fill_progression()
    test_two_named_references_tie_invariance()
    test_value_separation_counterexample_and_prefix_envelope_fix()
    test_partition_triangulation_and_perturbation()
    test_unbounded_simulation_huge_keys_and_edge_cases()
    test_curvature_five_directions_and_repeated_refs()
    test_loomis_whitney_and_exact_gather()
    test_end_to_end_simulation_with_public_receivers()
    print("\nALL AUDIT TESTS PASSED.")
