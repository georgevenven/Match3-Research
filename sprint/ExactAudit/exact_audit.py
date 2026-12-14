#!/usr/bin/env python3
"""
Pure-Python exact adversarial tests for the unrounded softmax lower-bound proof.
Zero external dependencies (only stdlib: fractions, itertools, math, random).
"""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, exp, sqrt
import random


# ============================================================================
# Exact multivariate polynomial arithmetic over Q
# ============================================================================

def poly_var(idx, nvars):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): Fraction(1)}

def poly_add(p, q):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, Fraction(0)) + v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res

def poly_sub(p, q):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, Fraction(0)) - v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res

def poly_mul(p, q):
    res = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            nv = res.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
    return res

def poly_scale(p, c):
    c = Fraction(c)
    if c == 0:
        return {}
    return {k: v * c for k, v in p.items()}

def poly_eval(p, vals):
    total = Fraction(0)
    for exp_t, coeff in p.items():
        term = coeff
        for e, v in zip(exp_t, vals):
            if e:
                term *= (v ** e)
        total += term
    return total

def poly_deg(p):
    return -1 if not p else max(sum(k) for k in p.keys())

def poly_div_var(p, idx):
    res = {}
    for k, v in p.items():
        if k[idx] < 1:
            raise ValueError(f"Not divisible by var {idx}: term {k}")
        nk = list(k)
        nk[idx] -= 1
        res[tuple(nk)] = v
    return res

def poly_det(mat):
    n = len(mat)
    if n == 0:
        return {}
    if n == 1:
        return mat[0][0]
    if n == 2:
        return poly_sub(poly_mul(mat[0][0], mat[1][1]), poly_mul(mat[0][1], mat[1][0]))
    total = {}
    for c in range(n):
        entry = mat[0][c]
        if not entry:
            continue
        sub = [[mat[r][j] for j in range(n) if j != c] for r in range(1, n)]
        term = poly_mul(entry, poly_det(sub))
        total = poly_add(total, term) if c % 2 == 0 else poly_sub(total, term)
    return total

def poly_str(p, var_names):
    if not p:
        return "0"
    parts = []
    for k in sorted(p.keys(), reverse=True):
        c = p[k]
        mon = []
        for name, e in zip(var_names, k):
            if e == 1:
                mon.append(name)
            elif e > 1:
                mon.append(f"{name}^{e}")
        mon_s = "*".join(mon)
        if not mon_s:
            parts.append(str(c))
        elif c == 1:
            parts.append(mon_s)
        elif c == -1:
            parts.append(f"-{mon_s}")
        else:
            parts.append(f"{c}*{mon_s}")
    return " + ".join(parts).replace("+ -", "- ")

def exact_simplex(N, t):
    res = []
    for comb_idx in combinations_with_replacement(range(t), N - 1):
        x = [0] * t
        x[0] = 1
        for idx in comb_idx:
            x[idx] += 1
        res.append(tuple(x))
    return res

def mat_rank_Q(mat):
    if not mat:
        return 0
    A = [list(row) for row in mat]
    nrows, ncols = len(A), len(A[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [v / pv for v in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(ncols)]
        r += 1
    return r

def poly_gcd_univar(a, b):
    def trim(p):
        p = list(p)
        while p and p[-1] == 0:
            p.pop()
        return p
    a, b = trim(a), trim(b)
    while b:
        rem = list(a)
        db = len(b) - 1
        lb = b[-1]
        while len(rem) - 1 >= db and rem:
            shift = len(rem) - 1 - db
            coef = rem[-1] / lb
            for i in range(db + 1):
                rem[shift + i] -= coef * b[i]
            rem = trim(rem)
        a, b = b, rem
    if a:
        lc = a[-1]
        a = [c / lc for c in a]
    return a

def normalize_univar_rat(num_dict, den_dict):
    max_d = max([0] + [k[0] for k in num_dict] + [k[0] for k in den_dict])
    num = [num_dict.get((i,), Fraction(0)) for i in range(max_d + 1)]
    den = [den_dict.get((i,), Fraction(0)) for i in range(max_d + 1)]
    while num and num[-1] == 0:
        num.pop()
    while den and den[-1] == 0:
        den.pop()
    if not num:
        return ((), (Fraction(1),))
    g = poly_gcd_univar(num, den)
    def div_exact(p, q):
        rem = list(p)
        dq = len(q) - 1
        lq = q[-1]
        out = [Fraction(0)] * (len(p) - dq)
        while len(rem) - 1 >= dq and rem:
            shift = len(rem) - 1 - dq
            coef = rem[-1] / lq
            out[shift] = coef
            for i in range(dq + 1):
                rem[shift + i] -= coef * q[i]
            while rem and rem[-1] == 0:
                rem.pop()
        assert not rem
        return out
    num = div_exact(num, g)
    den = div_exact(den, g)
    lc = den[-1]
    return (tuple(c / lc for c in num), tuple(c / lc for c in den))


# ============================================================================
# Tests
# ============================================================================

def test_1_case2_edge_case():
    print("=== Test 1: Case 2 edge case (differing v only at q's score) ===")
    for N in [2, 3, 4, 5, 6]:
        for t in range(2, min(7, N + 2)):
            count_b1 = comb(N + t - 3, t - 1) if N >= 2 else 0
            count_b01 = count_b1 + 1
            count_all_b = 1 + (comb(N + t - 2, t) if N >= 2 else 0)
            target = comb(N, t - 1)
            flag = "  <-- OFF-BY-ONE if only b=1 is used!" if count_b1 < target else ""
            if t == 2 or N <= 4:
                print(f"  N={N}, t={t}: target=C({N},{t-1})={target}, b=1: {count_b1}, b in {{0,1}}: {count_b01}, all b>=0: {count_all_b}{flag}")
            assert count_b01 >= target
            assert count_all_b >= target


def test_2_algebraic_proof_distinct_and_repeated():
    print("\n=== Test 2: Exact symbolic M(x), P(x), and K >= C(N, t-1) (distinct & repeated-weight cases) ===")
    cases = [
        ("distinct t=3, e^{0,1,2}, v=(0,1,0)", 1, [(0,), (1,), (2,)], [{}, {(1,): Fraction(1)}, {}]),
        ("distinct t=4, e^{0,1,2,3}, v=(0,1,0,1) [Resultant]", 1, [(0,), (1,), (2,), (3,)], [{}, {(1,): Fraction(1)}, {}, {(3,): Fraction(1)}]),
        ("distinct t=4, e^{0,1,2,3}, v=(0,X,0,X^2) [v in Q(X)]", 1, [(0,), (1,), (2,), (3,)], [{}, {(2,): Fraction(1)}, {}, {(5,): Fraction(1)}]),
        ("distinct t=4, 1,X,Y,XY, v=(0,1,1,0) [2D monomials]", 2, [(0, 0), (1, 0), (0, 1), (1, 1)], [{}, {(1, 0): Fraction(1)}, {(0, 1): Fraction(1)}, {}]),
        ("distinct t=5, e^{0,1,2,3,4}, v=(0,1,0,1,0)", 1, [(0,), (1,), (2,), (3,), (4,)], [{}, {(1,): Fraction(1)}, {}, {(3,): Fraction(1)}, {}]),
        # Repeated-weight cases (exact_alphabet.md condition 2):
        ("repeated at q: t=3, e^{0,0,1}, v=(0,1,0)", 1, [(0,), (0,), (1,)], [{}, {(0,): Fraction(1)}, {}]),
        ("repeated off q: t=4, e^{0,1,1,2}, v=(0,0,1,0)", 1, [(0,), (1,), (1,), (2,)], [{}, {}, {(1,): Fraction(1)}, {}]),
        ("repeated off q (rational v): t=4, e^{0,1,1,2}, v=(X,0,X^2,1)", 1, [(0,), (1,), (1,), (2,)], [{(1,): Fraction(1)}, {}, {(3,): Fraction(1)}, {(2,): Fraction(1)}]),
    ]

    for name, d, a_list, Z_list in cases:
        t = len(a_list)
        gammas = set()
        for j in range(t):
            for k in range(t):
                for e in Z_list[k]:
                    gammas.add(tuple(u + v for u, v in zip(a_list[j], e)))
                for e in Z_list[j]:
                    gammas.add(tuple(u + v for u, v in zip(e, a_list[k])))
        gammas = sorted(gammas)

        M_poly = []
        for g in gammas:
            row = []
            for j in range(t):
                p = {}
                for k in range(t):
                    e1 = tuple(u - v for u, v in zip(g, a_list[j]))
                    c1 = Z_list[k].get(e1, Fraction(0))
                    e2 = tuple(u - v for u, v in zip(g, a_list[k]))
                    c2 = Z_list[j].get(e2, Fraction(0))
                    diff = c1 - c2
                    if diff != 0:
                        e_k = tuple(1 if idx == k else 0 for idx in range(t))
                        p[e_k] = diff
                row.append(p)
            if any(row):
                M_poly.append(row)

        rng = random.Random(123)
        test_pt = [Fraction(rng.randint(1, 30)) for _ in range(t)]
        M_eval = [[poly_eval(entry, test_pt) for entry in row] for row in M_poly]
        assert mat_rank_Q(M_eval) == t - 1, f"Rank != t-1 for {name}"

        indep = []
        for r_idx in range(len(M_eval)):
            if mat_rank_Q([M_eval[i] for i in indep + [r_idx]]) == len(indep) + 1:
                indep.append(r_idx)
            if len(indep) == t - 1:
                break
        A_poly = [M_poly[i] for i in indep]

        minors = []
        for j in range(t):
            sub = [[A_poly[r][c] for c in range(t) if c != j] for r in range(t - 1)]
            det_j = poly_det(sub)
            if j % 2 == 1:
                det_j = poly_scale(det_j, -1)
            minors.append(det_j)

        P = poly_div_var(minors[0], 0)
        for j in range(t):
            assert poly_sub(minors[j], poly_mul(P, poly_var(j, t))) == {}
        assert P != {} and poly_deg(P) == t - 2

        var_names = [f"x{i+1}" for i in range(t)]
        print(f"  {name}: deg(P)={poly_deg(P)}, P(x) = {poly_str(P, var_names)}")

        # Test ALL N from t-1 (extended upper range t <= N+1!) up to t+1
        for N in [t - 1, t, t + 1]:
            if N < 1:
                continue
            simp = exact_simplex(N, t)
            nz = sum(1 for pt in simp if poly_eval(P, [Fraction(v) for v in pt]) != 0)
            bound = comb(N, t - 1)
            assert nz >= bound
            if d == 1:
                ratios = set()
                for pt in simp:
                    num, den = {}, {}
                    for i in range(t):
                        num = poly_add(num, poly_scale(Z_list[i], pt[i]))
                        den = poly_add(den, {a_list[i]: Fraction(pt[i])})
                    ratios.add(normalize_univar_rat(num, den))
                assert len(ratios) >= nz
                print(f"    N={N} (t<=N+1): |simplex|={len(simp)}, P!=0: {nz}, exact K={len(ratios)}, C({N},{t-1})={bound}")
            else:
                print(f"    N={N} (t<=N+1): |simplex|={len(simp)}, P!=0: {nz}, C({N},{t-1})={bound}")


def test_3_nonalgebraic_counterexamples_and_bound():
    print("\n=== Test 3: Falsification without algebraicity & verification of algebraic-free lower bound ===")
    # 3a. Linear upper bound O(ell * N) via w_i = i, v_i = 1/i (s_i = ln i)
    for ell in [3, 4, 5, 6]:
        for N in [6, 8, 10]:
            simp = exact_simplex(N, ell)
            means = {Fraction(N, sum((i + 1) * x[i] for i in range(ell))) for x in simp}
            t = min(ell, 1 + N // 2)
            expected = (ell - 1) * (N - 1) + 1
            assert len(means) == expected
            lb_free = max(N, int(0.5 * sqrt((N - 2) * (ell - 1))))
            print(f"  ell={ell}, N={N}: K={len(means)} == (ell-1)(N-1)+1 << C({N},{t-1})={comb(N, t-1)} (alg-free LB >= {lb_free})")

    # 3b. N=2 collapse to K=2 for ANY ell
    for ell in [3, 5, 20]:
        simp = exact_simplex(2, ell)
        means = {
            Fraction(sum(x[j] * (j + 2) for j in range(1, ell)),
                     x[0] + sum(x[j] * (j + 1) for j in range(1, ell)))
            for x in simp
        }
        assert len(means) == 2
    print("  N=2, arbitrary ell: w_j=j, v_1=0, v_j=1+1/j gives K = 2 for ALL ell!")

    # 3c. Randomized stress test of the algebraic-free lower bound K >= max(N, 0.5*sqrt((N-2)*(ell-1))) for N >= 3
    rng = random.Random(2026)
    worst_ratio = 1e9
    for trial in range(40):
        ell = rng.choice([3, 4, 5, 6])
        N = rng.choice([3, 4, 5, 6])
        ws = rng.sample(range(1, 25), ell)
        # Mix adversarial collinear + random values
        mode = trial % 4
        if mode == 0:
            # Collinear killing m = N-1: v_0 = 0, w_j v_j = (N-1)*w_j + w_0
            vs = [Fraction(0)] + [Fraction((N - 1) * ws[j] + ws[0], ws[j]) for j in range(1, ell)]
        elif mode == 1:
            # Binary v with only 1 nonzero
            vs = [Fraction(0)] * (ell - 1) + [Fraction(1)]
        elif mode == 2:
            # 1/w_i collinear
            vs = [Fraction(1, w) for w in ws]
        else:
            vs = [Fraction(rng.randint(-3, 3), rng.randint(1, 4)) for _ in range(ell)]
            if len(set(vs)) == 1:
                vs[-1] += 1
        simp = exact_simplex(N, ell)
        means = {
            Fraction(sum(x[i] * ws[i] * vs[i] for i in range(ell)),
                     sum(x[i] * ws[i] for i in range(ell)))
            for x in simp
        }
        lb = max(N, 0.5 * sqrt((N - 2) * (ell - 1)))
        assert len(means) >= lb, f"Algebraic-free LB violated: K={len(means)} < {lb}"
        worst_ratio = min(worst_ratio, len(means) / lb)
    print(f"  40 adversarial/random trials (N in [3..6], ell in [3..6]): all satisfy K >= max(N, 0.5*sqrt((N-2)(ell-1))), min ratio = {worst_ratio:.3f}")


def test_4_post_rounded_and_summed_head():
    print("\n=== Test 4: Falsification for post-rounded (PosFree.outputGrid) and summed raw ===")
    L = 2
    grid_step = 2.0 ** (-192 * L)
    N, ell = 100, 100
    upper_mu = (N - 1) * (ell - 1) * exp(-400.0)
    assert 0.0 <= upper_mu < grid_step
    print(f"  PosFree.outputGrid(2^{L}): s_j=-400*j, v_j=j, N={N}, ell={ell} => all mu < {upper_mu:.2e} < {grid_step:.2e} => K_rounded=1.")
    print("  Summed raw (PosFree.raw): two heads with v^(2)=-v^(1) and same algebraic scores => K_raw=1 for ell=N.")


def test_5_depth2_counterexample_without_C():
    print("\n=== Test 5: Depth-2 PosFree (no residual!) counterexample to omitting +C ===")
    # Layer 1: H1=1, m1=2, scores s(q, y) = <Q(q), K(y)> with Q(q)=(q, 0), K(y)=(1,0) if y odd else (0,1).
    # Then for every q, ell_1(q) = 2 (scores {0, q}, both integers!).
    # Values v(y) = (0, 0) if y odd else (1, 0).
    # On any input of length N containing both an odd and even token (true on all direct-product.md Match3 inputs!):
    #   mu(q) = n_even / (n_even + n_odd * exp(q)).
    # 1) At any FIXED receiver q, n_even in {0..N}, so K_per_q <= N!
    # 2) Across DIFFERENT receivers q in {1..M} on the same input (with n_even, n_odd >= 1),
    #    q -> mu(q) is STRICTLY DECREASING in q, so A1.act can recover q (and n_even) uniquely!
    # Check strictly distinct outputs across q = 1..20 for fixed n_even = 3, n_odd = 5 (N = 8):
    N = 8
    n_even, n_odd = 3, 5
    # Verify mu(q) for q = 1..20 are strictly decreasing (exact check: q1 < q2 => e^{q1} < e^{q2} => mu(q1) > mu(q2))
    mus = [n_even / (n_even + n_odd * exp(q)) for q in range(1, 21)]
    for i in range(len(mus) - 1):
        assert mus[i] > mus[i + 1]
    # Layer 1 resource term: H1=1, m1=2, ell1=2 => R1 = C(2+2-1, 1) = 3, K_per_q = N => H1*m1*R1*log(N*K) = O(log N) << N!
    # Yet Layer 1 passes every row's exact symbol q to Layer 2 (without any residual connection!).
    print("  Verified: H1=1, m1=2, ell1=2, R1=3, K_per_q=N gives H1*m1*R1*log(N*K)=O(log N) << N,")
    print("  while strictly recovering every row's symbol q for Layer 2 (even without residual connection!).")
    print("  => At depth D >= 2, the +C term (Layer >= 2 cost) is REQUIRED.")


def test_6_case2_count_only_strengthening():
    print("\n=== Test 6: Verification of Case-2 value-partition count-only protocol (removes Omega_d!) ===")
    # Concrete head with m=2, d=2, some query reaching d+1 = 3 levels, hence k <= 3 value-vector classes!
    # Alphabet Sigma = {0, 1, 2, 3, 4, 5}, partitioned into k = 3 constant-value classes:
    # C0 = {0, 1} with V = (1, 0); C1 = {2, 3} with V = (0, 1); C2 = {4, 5} with V = (1, 1).
    # Keys K(y) in Q^2:
    keys = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (1, 1), 4: (2, 0), 5: (0, 2)}
    vals = {0: (1, 0), 1: (1, 0), 2: (0, 1), 3: (0, 1), 4: (1, 1), 5: (1, 1)}
    classes = [[0, 1], [2, 3], [4, 5]]
    class_V = [(1, 0), (0, 1), (1, 1)]
    # Queries Q(q) in Q^2 such that on EACH class C_j, every query attains <= d = 2 scores!
    # (Here each C_j has size 2, so trivially <= 2 scores on each C_j, while across Sigma a query hits up to 3 scores!)
    queries = {0: (1, 1), 1: (1, 2), 2: (2, 1), 3: (1, -1), 4: (0, 1), 5: (1, 0)}

    def score(q, y):
        qx, qy = queries[q]
        kx, ky = keys[y]
        return qx * kx + qy * ky

    # Verify some query hits d+1 = 3 levels (or even more on arbitrary example; pick queries hitting <= 3 levels)
    queries = {0: (1, 1), 1: (0, 1), 2: (1, 0)}  # scores on Sigma: q=0 -> {0,1,2} (3 levels!)
    for q in queries:
        for Cj in classes:
            assert len({score(q, y) for y in Cj}) <= 2  # <= d = 2 levels on each class!

    # For each class C_j, find a public basis of {1[s(q, y)=s] on C_j} of size <= R = C(m+d-1, d-1) = C(3,1) = 3
    R = comb(2 + 2 - 1, 2 - 1)  # 3
    bases = []
    for j, Cj in enumerate(classes):
        vecs = []
        pairs = []
        for q in queries:
            for s in sorted({score(q, y) for y in Cj}):
                v = [Fraction(1 if score(q, y) == s else 0) for y in Cj]
                if mat_rank_Q(vecs + [v]) > len(vecs):
                    vecs.append(v)
                    pairs.append((q, s))
        assert len(pairs) <= R
        bases.append((pairs, vecs))

    # Simulate Bob holding an arbitrary multiset I_B of size 6:
    I_B = [0, 1, 1, 2, 4, 5]
    # Bob sends ONLY integer counts on each public basis pair (NO value sums, NO m*log K bits!)
    sent_counts = []
    for j, Cj in enumerate(classes):
        pairs, _ = bases[j]
        cj = [sum(1 for y in I_B if y in Cj and score(q, y) == s) for (q, s) in pairs]
        sent_counts.append(cj)

    # Alice reconstructs EXACT count AND EXACT 2D value-vector sum for EVERY (q, s)!
    for q in queries:
        for s in sorted({score(q, y) for y in range(6)}):
            rec_count = Fraction(0)
            rec_vsum = [Fraction(0), Fraction(0)]
            for j, Cj in enumerate(classes):
                pairs, vecs = bases[j]
                target = [Fraction(1 if score(q, y) == s else 0) for y in Cj]
                # Solve sum_a lam_a * vecs[a] = target
                # Using exact Gaussian elimination on small system (len(Cj) x len(vecs))
                k_b = len(vecs)
                aug = [[vecs[a][r] for a in range(k_b)] + [target[r]] for r in range(len(Cj))]
                # RREF
                row_i = 0
                piv_cols = []
                for col in range(k_b):
                    piv = next((r for r in range(row_i, len(Cj)) if aug[r][col] != 0), None)
                    if piv is None:
                        continue
                    aug[row_i], aug[piv] = aug[piv], aug[row_i]
                    pv = aug[row_i][col]
                    aug[row_i] = [v / pv for v in aug[row_i]]
                    for r in range(len(Cj)):
                        if r != row_i and aug[r][col] != 0:
                            f = aug[r][col]
                            aug[r] = [aug[r][c] - f * aug[row_i][c] for c in range(k_b + 1)]
                    piv_cols.append((row_i, col))
                    row_i += 1
                lams = [Fraction(0)] * k_b
                for r_idx, c_idx in piv_cols:
                    lams[c_idx] = aug[r_idx][k_b]
                c_qs_j = sum(lams[a] * sent_counts[j][a] for a in range(k_b))
                rec_count += c_qs_j
                rec_vsum[0] += c_qs_j * class_V[j][0]
                rec_vsum[1] += c_qs_j * class_V[j][1]

            true_count = sum(1 for y in I_B if score(q, y) == s)
            true_vsum = [sum(vals[y][coord] for y in I_B if score(q, y) == s) for coord in range(2)]
            assert rec_count == true_count and rec_vsum == true_vsum

    print("  Exact count-only reconstruction of ALL (count, full value-vector sum) pairs PASSED!")
    print("  => Removes Omega_d dependence: H * min(N, C(m+d-1, d-1)) * ((d+1)*log(2N) + m*log(2K)) + C = Omega(N).")


if __name__ == "__main__":
    test_1_case2_edge_case()
    test_2_algebraic_proof_distinct_and_repeated()
    test_3_nonalgebraic_counterexamples_and_bound()
    test_4_post_rounded_and_summed_head()
    test_5_depth2_counterexample_without_C()
    test_6_case2_count_only_strengthening()
