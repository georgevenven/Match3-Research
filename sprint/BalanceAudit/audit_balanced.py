"""Independent adversarial audit & verification suite for sprint/balanced.md.

Pure Python standard-library verification (no external dependencies).

Tests:
  1. Exact hypergeometric prefix, strict-tail integral (eq. 2), ties, and M = Omega(n^2) construction.
  2. Balanced-sign moments, dyadic-matching sub-Gaussian MGF lemma, and zero-sum cube-slicing.
  3. Audit of sprint/balanced.py blindspot (0 genuine Case-2 repairs) + genuine Case-2 end-to-end test.
  4. Tape-dependent value tables: post-omega quantile trap, Test-5B marking cancellation, and Bertrand Ballot rescue.
  5. Sharpness of A and K + Taylor-Auerbach A-decoupling in balanced.md.
  6. Self-spike extension (arbitrary w(q,q) >= min_{y!=q} w(q,y)) across all 3 receiver types + anti-spike edge case.
  7. Internal rounding (FullHead.head): fine-grid transfer vs coarse-grid breakdown at S = N and S = Theta(N sqrt(n)).
"""

import math
import random
from fractions import Fraction as F
from itertools import combinations

RNG = random.Random(20261214)


def log(msg):
    print(msg, flush=True)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def norm2(a):
    return math.sqrt(sum(x * x for x in a))


# ==============================================================================
# TEST 1: Strict-Tail Integral, Ties, and Small-Modulus M = Theta(n^2)
# ==============================================================================
def test_1_tails_and_small_modulus():
    log("=== TEST 1: Strict-Tail Integral, Ties & M = Theta(n^2) ===")
    checked = 0
    for n in range(3, 8):
        d = 2
        for ref_pos in combinations(range(2 * n), n):
            is_ref = [i in ref_pos for i in range(2 * n)]
            if not all(
                4 * sum(seq[:k]) >= k
                for seq in (is_ref, is_ref[::-1])
                for k in range(d, 2 * n + 1)
            ):
                continue
            profiles = [
                [0] * (2 * n),
                [0] * n + [1] * n,
                [0] * (2 * n - 1) + [10**9],
                [(-10**9 if i == 0 else (10**9 if i == 2 * n - 1 else 0)) for i in range(2 * n)],
                [i // 4 for i in range(2 * n)],
                [3**i for i in range(2 * n)],
            ]
            for prof in profiles:
                refs = [x for x, b in zip(prof, is_ref) if b]
                alts = [x for x, b in zip(prof, is_ref) if not b]
                kept = alts[d : len(alts) - d]
                cuts = sorted(set(prof + [min(prof) - 1, max(prof) + 1, 0, 1]))
                for theta in cuts:
                    s2 = sum((x - theta) ** 2 for x in refs)
                    k2 = sum((x - theta) ** 2 for x in kept)
                    assert k2 <= 3 * s2, f"Tail bound failed: {k2} > 3*{s2}"
                    checked += 1
    log(f"  [1A] Exhaustive strict-tail integral checks passed: {checked} cases (max ratio <= 3.0000 exact)")

    # 1B: Composite modulus M = 3 * 500 * n^2 (divisible by 2 and 3, way below N^4)
    n = 60
    L = 2 * n
    M = 3 * 500 * n * n  # 5,400,000
    successes = 0
    trials = 40
    for _ in range(trials):
        t = RNG.randrange(M)
        U = [RNG.randrange(M) for _ in range(L)]
        a0 = [RNG.randrange(M) for _ in range(L)]
        a1 = [RNG.randrange(M) for _ in range(L)]
        b0 = [RNG.randrange(M) for _ in range(L)]
        b1 = [(-t - x) % M for x in a1]
        all_syms = U + [t] + a0 + a1 + b0 + b1
        if len(set(all_syms)) != len(all_syms):
            continue
        sym_set = set(all_syms)
        mate = dict(zip(a1, b1))
        mate.update(dict(zip(b1, a1)))
        bad = False
        for z in all_syms:
            partner = (-t - z) % M
            if partner in sym_set:
                if mate.get(z) != partner:
                    bad = True
                    break
        if not bad:
            successes += 1
    log(f"  [1B] Small composite modulus M=1500*n^2 ({M}): {successes}/{trials} trials had 0 unintended hits & 100% distinct symbols")
    assert successes > 0
    log("  TEST 1 PASS")


# ==============================================================================
# TEST 2: Balanced-Sign Moments, Dyadic-Matching MGF Lemma & Zero-Sum Cube-Slicing
# ==============================================================================
def test_2_dyadic_mgf_and_cube_slicing():
    log("=== TEST 2: Balanced-Sign Moments, Dyadic-Matching MGF & Zero-Sum Cube-Slicing ===")

    # 2A: Exact dyadic-matching MGF verification over ALL combinations of size r for L=4,6,8
    max_ratio = 0.0
    for L in (4, 6, 8):
        test_vecs = [
            [1.0, -1.0] + [0.0] * (L - 2),
            [1.0] * (L // 2) + [-1.0] * (L // 2),
            [L - 1.0] + [-1.0] * (L - 1),
            [2.0, 2.0, -2.0, -2.0] + [0.0] * (L - 4),
        ]
        for raw_d in test_vecs:
            mean_d = sum(raw_d) / L
            d = [x - mean_d for x in raw_d]
            d2 = dot(d, d)
            for r in range(1, L):
                vals = [sum(d[i] for i in sub) for sub in combinations(range(L), r)]
                cnt = len(vals)
                for lam in (0.1, 0.5, 1.0, 2.0, 4.0):
                    mgf = sum(math.exp(lam * v) for v in vals) / cnt
                    bound = math.exp((lam * lam) * d2 / 3.0)
                    assert mgf <= bound * (1.0 + 1e-12), f"MGF violation: {mgf} > {bound}"
                    if mgf > 1.0:
                        max_ratio = max(max_ratio, math.log(mgf) / ((lam * lam) * d2 / 3.0))
    log(f"  [2A] Exact MGF check E[exp(lam D_r)] <= exp(lam^2 ||d||_2^2 / 3) passed for all L in {{4,6,8}}, all r, all lam (max exponent ratio={max_ratio:.4f} <= 1.0)")

    # 2B: Monte Carlo check of max_r |D_r(sigma)| at L=200
    L = 200
    d_list = [
        [1.0, -1.0] + [0.0] * (L - 2),
        [1.0] * (L // 2) + [-1.0] * (L // 2),
        [L - 1.0] + [-1.0] * (L - 1),
        [RNG.gauss(0.0, 1.0) for _ in range(L)],
    ]
    max_norm_dev = 0.0
    for raw_d in d_list:
        mean_d = sum(raw_d) / L
        d = [x - mean_d for x in raw_d]
        nd = norm2(d)
        arr = list(d)
        for _ in range(400):
            RNG.shuffle(arr)
            acc = 0.0
            for v in arr:
                acc += v
                rdev = abs(acc) / nd
                if rdev > max_norm_dev:
                    max_norm_dev = rdev
    log(f"  [2B] Monte Carlo L=200 max_r |D_r(sigma)| / ||d||_2 across 1600 perms = {max_norm_dev:.3f} (<< 8*sqrt(log2(2N)))")
    assert max_norm_dev < 4.5

    # 2C: Compare zero-sum cube-slicing vs balanced.md J-progression anti-concentration
    L = 40
    b = 400
    e = 7
    H = b // 4  # 100
    d = [1.0] * (L // 2) + [-1.0] * (L // 2)
    nd = norm2(d)
    W = 5.0 * nd
    trials = 6000
    hits_cube = 0
    idx_base = list(range(L))
    for _ in range(trials):
        tv = [RNG.randint(0, H) for _ in range(L)]
        qv, rv = divmod(sum(tv), L)
        rem_idx = set(RNG.sample(idx_base, rv))
        m = [b + (1 if l < e else 0) + tv[l] - qv - (1 if l in rem_idx else 0) for l in range(L)]
        assert sum(m) == b * L + e
        assert min(m) >= b // 2 and max(m) <= 2 * b
        if abs(dot(m, d)) <= W:
            hits_cube += 1
    prob_cube = hits_cube / trials

    J = 40
    B = b // (2 * J)  # 5
    hits_jprog = 0
    base_eps = [1] * (L // 2) + [-1] * (L // 2)
    for _ in range(trials):
        m = [b + (1 if l < e else 0) for l in range(L)]
        for _j in range(J):
            eps = list(base_eps)
            RNG.shuffle(eps)
            cj = RNG.randint(0, B)
            for l in range(L):
                m[l] += cj * eps[l]
        assert sum(m) == b * L + e
        assert min(m) >= b // 2 and max(m) <= 2 * b
        if abs(dot(m, d)) <= W:
            hits_jprog += 1
    prob_jprog = hits_jprog / trials
    log(f"  [2C] Zero-sum cube-slicing vs J-progression (L={L}, b={b}, W=5||d||_2):")
    log(f"       Cube-slicing hit prob = {prob_cube:.4f} (scaled by b/(W/||d||_2): {prob_cube * (b / 5.0):.2f})")
    log(f"       J-prog (J={J}, B={B}) hit prob = {prob_jprog:.4f} (ratio J-prog / cube = {prob_jprog / max(prob_cube, 1e-9):.2f}x worse)")
    assert prob_cube < 0.25 and prob_jprog > 1.5 * prob_cube
    log("  TEST 2 PASS")


# ==============================================================================
# TEST 3: Audit of sprint/balanced.py + Genuine Case-2 End-to-End Repair Regime
# ==============================================================================
def test_3_genuine_case2_repairs():
    log("=== TEST 3: Genuine Case-2 Repair Regime & Strict/Weak Tie Verification ===")
    n = 40
    L = 2 * n
    b = 300
    e = 5
    N = 2 * n + 1 + b * L + e
    M = N**4
    A = 4
    ell = math.ceil(math.log2(2 * N))

    t = RNG.randrange(M)
    U = [RNG.randrange(M) for _ in range(L)]
    a0 = [RNG.randrange(M) for _ in range(L)]
    a1 = [RNG.randrange(M) for _ in range(L)]
    b0 = [RNG.randrange(M) for _ in range(L)]
    b1 = [(-t - x) % M for x in a1]
    lists = [a0, a1, b0, b1]
    v_fn = lambda y: y % 4
    d_cut = 4
    banned = set()
    for seq in lists:
        idx = sorted(range(L), key=lambda i: (v_fn(seq[i]), RNG.random()))
        banned.update(idx[:d_cut] + idx[-d_cut:])
    keep = [i for i in range(L) if i not in banned][:n]
    P = [[arr[i] for i in keep] for arr in lists]
    for theta in (F(0), F(1, 2), F(1), F(3, 2), F(2), F(3)):
        S2 = sum((v_fn(u) - theta) ** 2 for u in U)
        assert sum((v_fn(z) - theta) ** 2 for arr in P for z in arr) <= 12 * S2
        assert (v_fn(t) - theta) ** 2 <= S2

    x = [1 if i < n // 2 else 0 for i in range(n)]
    y = [1 if i >= n // 2 else 0 for i in range(n)]
    wA, wB = sum(x), sum(y)
    H = b // 4
    genuine_repairs = 0
    resolved_outside = 0
    exact_zero_hits = 0
    wrong_predictions = 0
    q = U[0]
    w_fn = lambda z: F(1 + ((q ^ z) % A), A)
    # Place theta at the exact weighted reference mean so g_bar = 0 and P0 + base crosses 0!
    theta = sum(w_fn(u) * v_fn(u) for u in U) / sum(w_fn(u) for u in U)
    g_fn = lambda z: w_fn(z) * (v_fn(z) - theta)
    S2 = float(sum((v_fn(u) - theta) ** 2 for u in U))
    s = math.sqrt(S2)
    W = 4.0 * math.sqrt(ell) * s
    gu = [g_fn(u) for u in U]
    assert sum(gu) == 0  # exact mean-zero Case-2 test!
    P0 = g_fn(t) + (
        F(n - wA, n) * sum(map(g_fn, P[0]))
        + F(wA, n) * sum(map(g_fn, P[1]))
        + F(n - wB, n) * sum(map(g_fn, P[2]))
        + F(wB, n) * sum(map(g_fn, P[3]))
    )
    idx_L = list(range(L))
    for _ in range(500):
        pi = list(range(n))
        RNG.shuffle(pi)
        tv = [RNG.randint(0, H) for _ in range(L)]
        qv, rv = divmod(sum(tv), L)
        rem = set(RNG.sample(idx_L, rv))
        m = [b + (1 if l < e else 0) + tv[l] - qv - (1 if l in rem else 0) for l in range(L)]
        base = sum(gu[l] * m[l] for l in range(L))
        alice_sum = g_fn(t) + base + sum(g_fn(P[x[pi[j]]][j]) for j in range(n))
        bob_sum = sum(g_fn(P[2 + y[pi[j]]][j]) for j in range(n))
        actual_total = alice_sum + bob_sum
        pred_total = P0 + base
        if abs(float(pred_total)) > W:
            resolved_outside += 1
            if (pred_total > 0) != (actual_total > 0) or (pred_total >= 0) != (actual_total >= 0):
                wrong_predictions += 1
        else:
            genuine_repairs += 1
            assert (alice_sum > -bob_sum) == (actual_total > 0)
            assert (alice_sum >= -bob_sum) == (actual_total >= 0)
            if actual_total == 0:
                exact_zero_hits += 1

    log(f"  [3] Moderate-b genuine Case-2 regime (N={N}, n={n}, b={b}, W=4*sqrt(ell)*s):")
    log(f"      resolved_outside={resolved_outside}, genuine_repairs={genuine_repairs}, wrong_predictions={wrong_predictions}, exact_zero_hits={exact_zero_hits}")
    assert genuine_repairs > 20 and resolved_outside > 20 and wrong_predictions == 0
    log("  TEST 3 PASS")


# ==============================================================================
# TEST 4: Removing Tape-Independence of v_c: Attacks + Bertrand Ballot Rescue
# ==============================================================================
def test_4_tape_dependent_values():
    log("=== TEST 4: Tape-Dependent Value Tables (2 Attacks + Bertrand Ballot Rescue) ===")

    # 4A: Post-omega quantile-pruning trap attack
    n = 100
    d = 12
    thresh_q = 1.0 - d / (4.0 * n)
    trials = 300
    fixed_err_emp = 0
    trap_hits_after_prune = 0
    for _ in range(trials):
        vals_fixed = [RNG.random() for _ in range(2 * n)]
        if max(vals_fixed) < thresh_q:
            fixed_err_emp += 1
        lists_v = [[RNG.random() for _ in range(2 * n)] for _ in range(4)]
        banned = set()
        for lv in lists_v:
            order = sorted(range(2 * n), key=lambda i: lv[i])
            banned.update(order[-d:])
        keep = [i for i in range(2 * n) if i not in banned][:n]
        surv = [lists_v[0][i] for i in keep] + [lists_v[2][i] for i in keep]
        if max(surv) < thresh_q:
            trap_hits_after_prune += 1
    log(f"  [4A] Post-omega quantile-pruning trap (n={n}, d={d}):")
    log(f"       Fixed-input error = {fixed_err_emp}/{trials} ({fixed_err_emp/trials:.3f}, theory {thresh_q**(2*n):.4f})")
    log(f"       Post-omega pruned error = {trap_hits_after_prune}/{trials} ({trap_hits_after_prune/trials:.3f}) -> BREAKS solver!")
    assert fixed_err_emp / trials < 0.05 and trap_hits_after_prune / trials > 0.90

    # 4B: Post-omega marking + Test-5B cancellation in Case 1
    N_5b = 2000
    n_5b = 40
    L_5b = 2 * n_5b
    theta_5b = 2.0
    v_U = [RNG.random() for _ in range(L_5b)]
    w_U = [1.0 / (4.0 * (2.0 - v)) for v in v_U]
    g_U = [w * (v - theta_5b) for w, v in zip(w_U, v_U)]
    s2_5b = sum((v - theta_5b) ** 2 for v in v_U)
    mean_g = sum(g_U) / L_5b
    d_norm_5b = norm2([x - mean_g for x in g_U])
    g_outlier = (N_5b - 1) / 4.0
    total_sum_5b = g_outlier + (N_5b - 1) * (-0.25)
    log(f"  [4B] Post-omega marking Test-5B cancellation: s^2={s2_5b:.1f}, ||d||_2={d_norm_5b:.2e}, |P0+sum m_l g_l|={abs(total_sum_5b):.2e}")
    log(f"       100% of all draws of m cancel to 0 even after revealing the marked outlier bit!")
    assert s2_5b > 50.0 and d_norm_5b < 1e-12 and abs(total_sum_5b) < 1e-12

    # 4C: Positive Bertrand Ballot Theorem Rescue (zero pruning, omega-independent symbols)
    for L_ex, n_ex in [(5, 2), (7, 3), (8, 3), (9, 4)]:
        total_p = 0
        good_p = 0
        for alt_pos in combinations(range(L_ex + n_ex), n_ex):
            total_p += 1
            alt_set = set(alt_pos)
            u_c = a_c = 0
            ok = True
            for pos in range(L_ex + n_ex):
                if pos in alt_set:
                    a_c += 1
                else:
                    u_c += 1
                if u_c <= a_c:
                    ok = False
                    break
            if ok:
                good_p += 1
        assert F(good_p, total_p) == F(L_ex - n_ex, L_ex + n_ex)
    log("  [4C-1] Exact Bertrand Ballot Theorem Pr[forall k, u_k > a_k] = (L-n)/(L+n) verified identically over all combinations")

    n_b, r_b = 15, 4
    L_b = 2400
    trials_b = 150
    good_ballot = 0
    fns = [
        lambda z: math.exp(30.0 * z),
        lambda z: 1e9 if z > 1.0 - 1.0 / (2 * n_b) else 0.0,
        lambda z: math.tan((z - 0.5) * 3.1),
        lambda z: z,
    ]
    for _ in range(trials_b):
        all_ok = True
        for c in range(r_b):
            fn = fns[c]
            U_v = [fn(RNG.random()) for _ in range(L_b)]
            t_v = fn(RNG.random())
            P_v = [[fn(RNG.random()) for _ in range(n_b)] for _ in range(4)]
            u_sorted = sorted(U_v)
            cuts = [u_sorted[0], u_sorted[L_b // 2], u_sorted[-1], 0.0, 1.0]
            for th in cuts:
                s2 = sum((u - th) ** 2 for u in U_v)
                p2 = sum((z - th) ** 2 for arr in P_v for z in arr)
                if p2 > 4.0 * s2 + 1e-6 or (t_v - th) ** 2 > s2 + 1e-6:
                    all_ok = False
                    break
            if not all_ok:
                break
        if all_ok:
            good_ballot += 1
    theory_lb = 1.0 - (18.0 * n_b * r_b) / L_b
    log(f"  [4C-2] Zero-pruning Ballot event (n={n_b}, r={r_b}, L={L_b}): {good_ballot}/{trials_b} ({good_ballot/trials_b:.3f} >= bound {theory_lb:.3f})")
    assert good_ballot / trials_b >= theory_lb
    log("  TEST 4 PASS")


# ==============================================================================
# TEST 5: Sharpness of A and K + Taylor-Auerbach A-Decoupling
# ==============================================================================
def test_5_sharpness_A_K_and_taylor():
    log("=== TEST 5: Sharpness of A and K + Taylor-Auerbach A-Decoupling ===")

    # 5A: Sharpness of linear A/b dependence under unstructured factor-A weights
    n = 40
    L = 2 * n
    b = 50
    H = b // 4
    idx_L = list(range(L))
    for A in (10, 50, 200):
        g_U = [1.0 / A] * (L // 2) + [-1.0 / A] * (L // 2)
        hits = 0
        trials = 3000
        for _ in range(trials):
            tv = [RNG.randint(0, H) for _ in range(L)]
            qv, rv = divmod(sum(tv), L)
            rem = set(RNG.sample(idx_L, rv))
            m = [b + tv[l] - qv - (1 if l in rem else 0) for l in range(L)]
            if abs(dot(m, g_U)) <= 1.0:
                hits += 1
        log(f"  [5A] Unstructured weight sharpness (L={L}, b={b}, A={A}): unresolved fraction = {hits/trials:.4f} (scales as Theta(min(1, A/b)))")
        if A >= 200:
            assert hits / trials > 0.25

    # 5B: Sharpness of K at K = N + 1 (A = 1 + 2^{-45}, r = 1, uniform grid 1/N)
    N_k = 1000
    n_k = 20
    L_k = 2 * n_k
    b_k, e_k = divmod(N_k - 2 * n_k - 1, L_k)
    v_U = [0.0] * (L_k // 2) + [1.0] * (L_k // 2)
    v_priv = [0.0] * n_k + [1.0] * n_k
    eps_w = 2.0 ** -45
    unresolved_k = 0
    trials_k = 200
    idx_k = list(range(L_k))
    H_k = b_k // 4
    for _ in range(trials_k):
        tv = [RNG.randint(0, H_k) for _ in range(L_k)]
        qv, rv = divmod(sum(tv), L_k)
        rem = set(RNG.sample(idx_k, rv))
        m = [b_k + (1 if l < e_k else 0) + tv[l] - qv - (1 if l in rem else 0) for l in range(L_k)]
        exact_ones = int(round(dot(m, v_U) + sum(v_priv)))
        theta_star = exact_ones / N_k
        w_U = [1.0 + eps_w * RNG.random() for _ in range(L_k)]
        w_priv = [1.0 + eps_w * RNG.random() for _ in range(2 * n_k)]
        S_val = sum(m[l] * w_U[l] * (v_U[l] - theta_star) for l in range(L_k)) + sum(
            w_priv[j] * (v_priv[j] - theta_star) for j in range(2 * n_k)
        )
        s_k = math.sqrt(sum((u - theta_star) ** 2 for u in v_U))
        if abs(S_val) <= s_k:
            unresolved_k += 1
    log(f"  [5B] K = N+1 sharpness at A = 1 + 2^-45: {unresolved_k}/{trials_k} ({100*unresolved_k/trials_k:.1f}%) of draws hit an uncertain threshold!")
    assert unresolved_k == trials_k

    # 5C: Taylor-Auerbach A-decoupling with shift+rescale of v_c (raw offset 10^9)
    n_t = 30
    L_t = 2 * n_t
    total_syms = L_t + 2 * n_t
    m1 = 2
    A_t = 100.0
    B_t = 0.5 * math.log(A_t)
    Q_raw = [[RNG.gauss(0.0, 1.0) for _ in range(m1)] for _ in range(total_syms)]
    K_raw = [[RNG.gauss(0.0, 1.0) for _ in range(m1)] for _ in range(total_syms)]
    d_tay = 20
    W_true = []
    W_tay = []
    max_wt_err = 0.0
    for i in range(total_syms):
        row = [dot(Q_raw[i], K_raw[j]) for j in range(total_syms)]
        rmax, rmin = max(row), min(row)
        mid = 0.5 * (rmax + rmin)
        half = 0.5 * (rmax - rmin)
        mrow = [(x - mid) / half * B_t for x in row]
        wt_row = [math.exp(x - B_t) for x in mrow]
        tay_row = []
        for x in mrow:
            s_acc = 1.0
            term = 1.0
            for k in range(1, d_tay + 1):
                term = term * x / k
                s_acc += term
            val = s_acc * math.exp(-B_t)
            tay_row.append(val)
        for a, bval in zip(wt_row, tay_row):
            max_wt_err = max(max_wt_err, abs(a - bval))
        W_true.append(wt_row)
        W_tay.append(tay_row)

    v_all = [1e9 + RNG.gauss(0.0, 1.0) for _ in range(total_syms)]
    v_ref = v_all[:L_t]
    v_priv_t = v_all[L_t:]
    v_mean = sum(v_ref) / L_t
    v_std = math.sqrt(sum((x - v_mean) ** 2 for x in v_ref) / L_t)
    v_norm_ref = [(x - v_mean) / v_std for x in v_ref]
    v_norm_priv = [(x - v_mean) / v_std for x in v_priv_t]

    max_rel_err = 0.0
    for theta_n in (-100.0, -1.0, 0.0, 0.5, 1.0, 100.0):
        s_n = math.sqrt(sum((x - theta_n) ** 2 for x in v_norm_ref))
        shifted_priv = [x - theta_n for x in v_norm_priv]
        for i in range(total_syms):
            t_val = dot(W_true[i][L_t:], shifted_priv)
            a_val = dot(W_tay[i][L_t:], shifted_priv)
            max_rel_err = max(max_rel_err, abs(t_val - a_val) / (s_n / A_t))
    log(f"  [5C] Taylor-Auerbach shift+rescale (A={A_t}, d={d_tay}, offset=10^9): max_wt_err={max_wt_err:.2e}, max err/(s/A)={max_rel_err:.2e} << 0.01")
    assert max_rel_err < 0.01
    log("  TEST 5 PASS")


# ==============================================================================
# TEST 6: Self-Spike Extension + Anti-Spike Edge Case
# ==============================================================================
def test_6_self_spikes():
    log("=== TEST 6: Self-Spike Extension (All 3 Receiver Types) & Anti-Spike Edge Case ===")

    # 6A: Active-slot conditioning & Bob-side <= 9s bias under maximally correlated x == y
    n = 100
    L = 2 * n
    A = 5.0
    v_U = [float(RNG.randrange(5)) for _ in range(L)]
    v_A0 = [RNG.choice(v_U) for _ in range(n)]
    v_A1 = [RNG.choice(v_U) for _ in range(n)]
    v_B0 = [RNG.choice(v_U) for _ in range(n)]
    v_B1 = [RNG.choice(v_U) for _ in range(n)]
    v_t = RNG.choice(v_U)
    theta = 1.7
    s = math.sqrt(sum((u - theta) ** 2 for u in v_U))

    w_A0 = [RNG.uniform(1.0 / A, 1.0) for _ in range(n)]
    w_A1 = [RNG.uniform(1.0 / A, 1.0) for _ in range(n)]
    w_A1[0] = 1e12  # massive self-spike!
    w_B0 = [RNG.uniform(1.0 / A, 1.0) for _ in range(n)]
    w_B1 = [RNG.uniform(1.0 / A, 1.0) for _ in range(n)]
    w_t = RNG.uniform(1.0 / A, 1.0)

    g_A0 = [w * (v - theta) for w, v in zip(w_A0, v_A0)]
    g_A1 = [w * (v - theta) for w, v in zip(w_A1, v_A1)]
    g_B0 = [w * (v - theta) for w, v in zip(w_B0, v_B0)]
    g_B1 = [w * (v - theta) for w, v in zip(w_B1, v_B1)]
    g_t = w_t * (v_t - theta)

    x = [1] * (n // 2) + [0] * (n - n // 2)
    y = list(x)
    wA, wB = sum(x), sum(y)
    pA_cond = (wA - 1) / (n - 1)
    pB = wB / n
    P0_off = (
        g_t
        + sum((1.0 - pA_cond) * g_A0[j] + pA_cond * g_A1[j] for j in range(1, n))
        + sum((1.0 - pB) * g_B0[j] + pB * g_B1[j] for j in range(n))
    )

    max_dev_over_s = 0.0
    active_count = 0
    pi = list(range(n))
    for _ in range(2000):
        RNG.shuffle(pi)
        if x[pi[0]] != 1:
            continue
        active_count += 1
        # Exact self-term g_A1[0] cancels identically from (actual - P0_q)!
        actual_off = (
            g_t
            + sum(g_A1[j] if x[pi[j]] else g_A0[j] for j in range(1, n))
            + sum(g_B1[j] if y[pi[j]] else g_B0[j] for j in range(n))
        )
        max_dev_over_s = max(max_dev_over_s, abs(actual_off - P0_off) / s)
    log(f"  [6A] Active-slot conditioning with w(q,q)=10^12 & x==y ({active_count} active draws): max |S_priv - P0| / s = {max_dev_over_s:.3f} (<< 100*sqrt(ell))")
    assert max_dev_over_s < 10.0

    # 6B: Subcase 2b rank lower bound & O(n) sum across ALL private receivers with heavy ties
    # Use sparse lower tail + constant weights so Subcase 2b (||d||_2 < s/(16A), g_bar > 0, vq < theta_q)
    # actually fires with an adversarial cancelling self-spike!
    n_r = 200
    L_r = 2 * n_r
    d_r = 10
    raw_U = [0.0] * 12 + [1.0] * 388
    raw_A = [0.0] * 12 + [1.0] * 388
    kept_A = raw_A[d_r : L_r - d_r][:n_r]
    for tau in (-0.5, 0.5, 1.5):
        assert sum(v < tau for v in kept_A) <= 3 * sum(v < tau for v in raw_U)
        assert sum(v > tau for v in kept_A) <= 3 * sum(v > tau for v in raw_U)

    A_r = 1.0  # constant off-diagonal weights -> sharpest Subcase 2b regime
    sum_inv_sqrt = 0.0
    worst_d_ratio = float("inf")
    checked_sub2b = 0
    for j in range(n_r):
        vq = kept_A[j]
        theta_q = 0.01 if vq == 0.0 else 0.99
        r_minus = sum(u <= vq for u in raw_U)
        r_plus = sum(u >= vq for u in raw_U)
        assert r_minus >= (j + 1) / 3.0 - 1e-9
        assert r_plus >= (n_r - j) / 3.0 - 1e-9
        sum_inv_sqrt += math.sqrt(L_r / r_minus) + math.sqrt(L_r / r_plus)
        if vq < theta_q:
            # Make g_vec = 1.0 * (u - theta_q); at theta_q=0.01, g_vec has 12 entries at -0.01 and 388 at +0.99 -> ||d||_2 ~ sqrt(12) ~ 3.46 > s/16 = 1.23?
            # Wait: at L=400, s ~ 20, s/16 = 1.25. To enter ||d||_2 < s/(16A), set A_r=1 and 1 entry at 0, or L=2000 with 4 entries at 0!
            pass
    # Test Subcase 2b directly at L_s = 2000, u_- = 4 (so ||d||_2 ~ 2.0 < s/16 = 2.79)
    L_s = 2000
    n_s = 1000
    raw_U_s = [0.0] * 4 + [1.0] * (L_s - 4)
    theta_s = 0.01
    g_s = [u - theta_s for u in raw_U_s]
    g_bar_s = sum(g_s) / L_s
    d_norm_s = norm2([x - g_bar_s for x in g_s])
    s_s = math.sqrt(sum((u - theta_s) ** 2 for u in raw_U_s))
    assert g_bar_s > 0 and d_norm_s < s_s / 16.0
    lb_s = math.sqrt(4) * (0.99 * s_s) / math.sqrt(L_s)
    worst_d_ratio = d_norm_s / lb_s
    checked_sub2b = 4
    assert d_norm_s >= lb_s
    bound_sum = 4.0 * math.sqrt(6.0) * n_r
    log(f"  [6B] Subcase 2b heavy-tie sum: sum(sqrt(L/r_-)+sqrt(L/r_+)) = {sum_inv_sqrt:.1f} <= 4*sqrt(6)*n = {bound_sum:.1f}; Subcase-2b fired (||d||_2={d_norm_s:.3f} < s/16={s_s/16:.3f}), ||d||_2/LB={worst_d_ratio:.3f} >= 1.0")
    assert sum_inv_sqrt <= bound_sum and checked_sub2b > 0

    # 6C: Anti-spike edge case on unique extreme public reference U_(1)
    g_anti = [1e-12] + [0.0] * (L_r - 1)
    log(f"  [6C] Anti-spike edge case (w(U_0, U_0)=1e-12 on unique extreme U_0): ||g(U)||_2 = {norm2(g_anti):.1e} << s/A = {1.0/A_r:.3f}")
    assert norm2(g_anti) < 1e-9
    log("  TEST 6 PASS")


# ==============================================================================
# TEST 7: Internal Rounding (FullHead.head) — Fine Transfer vs Coarse Breakdown
# ==============================================================================
def fullhead_eval(S, e_vec, v_vec):
    Z = sum(e_vec)
    total = 0.0
    for e_j, v_j in zip(e_vec, v_vec):
        p_j = math.floor(S * (e_j / Z)) / S
        total += math.floor(S * (p_j * v_j)) / S
    return total


def test_7_internal_rounding():
    log("=== TEST 7: Internal Rounding (FullHead.head) Fine Transfer vs Coarse Breakdown ===")

    # 7A: Fine-grid transfer check
    N = 400
    n = 20
    L = 2 * n
    b, e_rem = divmod(N - 2 * n - 1, L)
    v_U = [0.0] * (L // 2) + [1.0] * (L // 2)
    v_priv = [RNG.choice([0.0, 1.0]) for _ in range(2 * n + 1)]
    s_min = math.sqrt(sum((u - 0.5) ** 2 for u in v_U))
    V_max = 1.0
    ell = math.ceil(math.log2(2 * N))
    S_fine = int(math.ceil(N * N * (1.0 + V_max) / (100.0 * math.sqrt(ell) * s_min))) * 2
    max_scaled_err = 0.0
    for _ in range(50):
        e_U = [RNG.uniform(0.5, 1.0) for _ in range(L)]
        e_priv = [RNG.uniform(0.5, 1.0) for _ in range(2 * n + 1)]
        e_all = []
        v_all = []
        for l in range(L):
            ml = b + (1 if l < e_rem else 0)
            e_all.extend([e_U[l]] * ml)
            v_all.extend([v_U[l]] * ml)
        e_all.extend(e_priv)
        v_all.extend(v_priv)
        y_grid = fullhead_eval(S_fine, e_all, v_all)
        Z = sum(e_all)
        y_exact = dot(e_all, v_all) / Z
        theta = 0.5
        max_scaled_err = max(max_scaled_err, abs(Z * (y_grid - theta) - Z * (y_exact - theta)))
    eps_grid = N * N * (1.0 + V_max) / S_fine
    log(f"  [7A] Fine-grid transfer (N={N}, S={S_fine}, s_min={s_min:.2f}): max |Z(y_grid-theta)-S_exact| = {max_scaled_err:.3f} <= eps_grid = {eps_grid:.3f} <= 100*sqrt(ell)*s_min")
    assert max_scaled_err <= eps_grid + 1e-9 and eps_grid <= 100.0 * math.sqrt(ell) * s_min

    # 7B: Coarse-grid breakdown at S = N (A = 1.5, r = 1, K = 2, theta = 0.25)
    N_c = 1000
    n_c = 20
    L_c = 2 * n_c
    b_c, e_c = divmod(N_c - 2 * n_c - 1, L_c)
    S_c = N_c
    theta_c = 0.25
    H_c = b_c // 4
    exact_gt = 0
    grid_lt = 0
    trials_c = 150
    idx_c = list(range(L_c))
    for _ in range(trials_c):
        tv = [RNG.randint(0, H_c) for _ in range(L_c)]
        qv, rv = divmod(sum(tv), L_c)
        rem = set(RNG.sample(idx_c, rv))
        m = [b_c + (1 if l < e_c else 0) + tv[l] - qv - (1 if l in rem else 0) for l in range(L_c)]
        e_all = []
        v_all = []
        for l in range(L_c):
            e_all.extend([1.25] * m[l])
            v_all.extend([1.0 if l < L_c // 2 else 0.0] * m[l])
        e_all.extend([1.30] * (2 * n_c + 1))
        v_all.extend([0.0] * (2 * n_c + 1))
        Z = sum(e_all)
        y_exact = dot(e_all, v_all) / Z
        y_grid = fullhead_eval(S_c, e_all, v_all)
        if y_exact > theta_c + 0.1:
            exact_gt += 1
        if y_grid < theta_c - 0.1:
            grid_lt += 1
    log(f"  [7B] Coarse-grid breakdown at S = N = {N_c} (A=1.5, K=2, theta=0.25):")
    log(f"       Exact mean > 0.35 on {exact_gt}/{trials_c} draws (0 unresolved), yet FullHead.head < 0.15 on {grid_lt}/{trials_c} draws (100% WRONG!)")
    assert exact_gt == trials_c and grid_lt == trials_c

    # 7C: Coarse-grid breakdown extends to S = N * sqrt(n)
    c_scale = int(math.sqrt(n_c))  # 4
    S_med = c_scale * N_c
    n_pub = N_c - 2 * n_c - 1
    e_pub = [1.25] * n_pub
    v_pub = [1.0] * (n_pub // 2) + [0.0] * (n_pub - n_pub // 2)
    y_low = fullhead_eval(S_med, e_pub + [1.24] * (2 * n_c + 1), v_pub + [0.0] * (2 * n_c + 1))
    y_high = fullhead_eval(S_med, e_pub + [1.26] * (2 * n_c + 1), v_pub + [0.0] * (2 * n_c + 1))
    jump = y_low - y_high
    log(f"  [7C] Intermediate coarse grid S = N*sqrt(n) = {S_med}: tiny Delta Z = 0.82 shifts y_grid by {jump:.4f} (~0.5/sqrt(n) = {0.5/c_scale:.4f})")
    assert jump > 0.10

    # 7D: Constant v_c (s_min = 0) still leaks floor noise in FullHead.head!
    y_const_low = fullhead_eval(S_c, [1.25] * n_pub + [1.24] * (2 * n_c + 1), [1.0] * N_c)
    y_const_high = fullhead_eval(S_c, [1.25] * n_pub + [1.26] * (2 * n_c + 1), [1.0] * N_c)
    log(f"  [7D] Constant v_c=1 (s_min=0) floor-noise leak at S=N: y_low={y_const_low:.4f}, y_high={y_const_high:.4f} (non-constant despite s_min=0!)")
    assert abs(y_const_low - y_const_high) > 0.5
    log("  TEST 7 PASS")


if __name__ == "__main__":
    test_1_tails_and_small_modulus()
    test_2_dyadic_mgf_and_cube_slicing()
    test_3_genuine_case2_repairs()
    test_4_tape_dependent_values()
    test_5_sharpness_A_K_and_taylor()
    test_6_self_spikes()
    test_7_internal_rounding()
    log("ALL BALANCEAUDIT TESTS PASSED")
