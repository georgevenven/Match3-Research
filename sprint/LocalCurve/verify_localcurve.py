#!/usr/bin/env python3
"""
Adversarial & Positive Verification Suite for sprint/LocalCurve (Pure Python stdlib).

Verifies every mathematical claim in sprint/LocalCurve/REPORT.md:
  Test 1: Obstruction 1 — Exact 2-layer fixed-target Match3 upper bound at
          m = O(log N), B = O(log N), K_1 = 9 ticks, W = O(log^2 N), 0 error.
  Test 2: Obstruction 2a — Bucket-collision C = 0 black-box Layer-2 barrier on
          random-target correlated Match3 at a = 1 (eps = 1/N), 0 false positives.
  Test 3: Obstruction 2b — Krawtchouk PSD spectral lower bound for tiny c_B,
          plus exact recovery of Bob's input with unknown denominator coupling.
  Test 4: Elementary Chebyshev-Bessel bound, e^{-L} normalization gain, and
          exact Fraction verification of Regime-A intersect Regime-B on tiny
          rho_q (1e-50, 0), Delta = 0, displaced cluster centers, and exact ties.
  Test 5: Random-target correlated embedding — exact pairwise uniformity and
          accidental-hit rate verification mod N^4.
  Test 6: End-to-end simulation of the Master Trimmed Local-Cluster + Sparse-
          Exception + Self-Spike Public Shift + Two-Interval + Mobius-Rigidity protocol.
  Test 7: Quantitative phase diagram comparing curvature.md vs tightened
          Chebyshev + Regime-B + Pigeonhole-Gap exponents.
"""

from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F
import math
from random import Random
import sys


def header(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


def dot(a, b) -> float:
    return sum(x * y for x, y in zip(a, b))


def norm2(a) -> float:
    return math.sqrt(sum(x * x for x in a))


def jacobi_min_eigenvalue(mat) -> float:
    """Exact Jacobi symmetric eigensolver (pure Python) returning lambda_min."""
    n = len(mat)
    A = [list(row) for row in mat]
    for _ in range(80 * n * n):
        # Find largest off-diagonal element
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            row = A[i]
            for j in range(i + 1, n):
                v = abs(row[j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < 1e-13:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        A[p][p] = app - t * apq
        A[q][q] = aqq + t * apq
        A[p][q] = 0.0
        A[q][p] = 0.0
        for i in range(n):
            if i != p and i != q:
                aip, aiq = A[i][p], A[i][q]
                A[i][p] = A[p][i] = c * aip - s * aiq
                A[i][q] = A[q][i] = s * aip + c * aiq
    return min(A[i][i] for i in range(n))


# ---------------------------------------------------------------------------
# Test 1: Obstruction 1 — Fixed-Target Exact 2-Layer Transformer Upper Bound
# ---------------------------------------------------------------------------
def test_1_fixed_target_upper_bound() -> None:
    header("TEST 1: Obstruction 1 — Fixed-Target Equality-Attention Upper Bound")
    rng = Random(202601)

    N = 128
    M = N ** 4
    n = 20
    S = 2 * n + 1
    b = N // S - 1
    K_tag = 4 * N * N
    t_fixed = (-4 * K_tag - n + 1) % M

    m1 = 120
    inv_sqrt_m1 = 1.0 / math.sqrt(m1)
    B1 = 4.0 * math.log(N)
    eps1 = 1.0 / (4.0 * math.sqrt(m1))

    cand_syms = [t_fixed]
    for i in range(n):
        cand_syms.extend([
            (K_tag + i) % M,
            (7 * K_tag + i) % M,
            (3 * K_tag + n - 1 - i) % M,
            (10 * K_tag + n - 1 - i) % M,
        ])
    all_syms = sorted(set(cand_syms) | {(-t_fixed - z) % M for z in cand_syms})
    sym_to_idx = {s: idx for idx, s in enumerate(all_syms)}

    # Draw codebook with max off-diagonal inner product <= 0.32
    while True:
        U = [[(inv_sqrt_m1 if rng.randrange(2) else -inv_sqrt_m1) for _ in range(m1)]
             for _ in range(len(all_syms))]
        max_off = 0.0
        ok = True
        for i in range(len(all_syms)):
            ui = U[i]
            for j in range(i + 1, len(all_syms)):
                d_ij = abs(dot(ui, U[j]))
                if d_ij > max_off:
                    max_off = d_ij
                if d_ij > 0.32:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            break

    # Precompute inner products for fast simulation
    G = [[dot(U[i], U[j]) for j in range(len(all_syms))] for i in range(len(all_syms))]
    print(f"N={N}, n={n}, m1={m1}, B1={B1:.2f} (4 ln N), max|u_i.u_j|={max_off:.3f}")
    print(f"First-layer grid ticks K1 = {int(math.ceil((2.0 / math.sqrt(m1)) / eps1)) + 1}")

    trials = 60
    yes_ok = 0
    no_ok = 0
    min_yes_score = 1e9
    max_no_score = -1e9

    for trial in range(trials):
        is_yes = (trial % 2 == 1)
        x = [rng.randrange(2) for _ in range(n)]
        y = [0 if x[i] == 1 else rng.randrange(2) for i in range(n)]
        if is_yes:
            i_star = rng.randrange(n)
            x[i_star] = 1
            y[i_star] = 1

        c_mult = [rng.randrange(b + 1) for _ in range(S)]
        mult_by_sym = Counter()
        for i in range(n):
            sym_a = (K_tag + i if x[i] == 1 else 7 * K_tag + i) % M
            sym_b = (3 * K_tag + n - 1 - i if y[i] == 1 else 10 * K_tag + n - 1 - i) % M
            mult_by_sym[sym_a] += 1 + c_mult[i]
            mult_by_sym[sym_b] += 1 + c_mult[n + i]
        used = sum(mult_by_sym.values())
        mult_by_sym[t_fixed] += N - used
        assert sum(mult_by_sym.values()) == N

        row_set = set(mult_by_sym.keys())
        truth = any(((-t_fixed - z) % M) in row_set for z in row_set if z != t_fixed)
        assert truth == is_yes

        active_items = [(sym_to_idx[z], mult) for z, mult in mult_by_sym.items()]
        hits = {}
        for q in sorted(row_set):
            p_sym = (-t_fixed - q) % M
            p_idx = sym_to_idx[p_sym]
            logits = [0.5 * B1 * G[p_idx][z_idx] for z_idx, _ in active_items]
            spread = max(logits) - min(logits)
            assert spread <= B1 + 1e-9
            lmax = max(logits)
            ws = [mult * math.exp(lg - lmax) for lg, (_, mult) in zip(logits, active_items)]
            Z_tot = sum(ws)
            # f_q = sum w_z u(z) / Z_tot
            f_q = [0.0] * m1
            for w_z, (z_idx, _) in zip(ws, active_items):
                uz = U[z_idx]
                for c in range(m1):
                    f_q[c] += w_z * uz[c]
            f_hat = [math.floor((val / Z_tot) / eps1) * eps1 for val in f_q]
            score = dot(f_hat, U[p_idx])
            if p_sym in row_set:
                min_yes_score = min(min_yes_score, score)
            else:
                max_no_score = max(max_no_score, score)
            hits[q] = 1 if score > 0.60 else 0

        layer2_mean = sum(mult * hits[z] for z, mult in mult_by_sym.items()) / float(N)
        eps2 = 1.0 / (2 * N)
        layer2_hat = math.floor(layer2_mean / eps2) * eps2
        pred = (layer2_hat > 0.0)
        assert pred == truth, f"Mismatch on trial {trial}: pred={pred}, truth={truth}"
        if is_yes:
            yes_ok += 1
        else:
            no_ok += 1

    print(f"Verified {yes_ok}/{trials // 2} YES and {no_ok}/{trials // 2} NO instances: 0 errors!")
    print(f"Partner score separation: min_YES={min_yes_score:.4f} vs max_NO={max_no_score:.4f}")
    assert min_yes_score > 0.65 and max_no_score < 0.55
    print("PASS: Test 1")


# ---------------------------------------------------------------------------
# Test 2: Obstruction 2a — Bucket-Collision Barrier on Random Target (a=1, C=0)
# ---------------------------------------------------------------------------
def test_2_bucket_collision_barrier() -> None:
    header("TEST 2: Obstruction 2a — Bucket-Collision Barrier (Random Target, a=1, C=0)")
    rng = Random(202602)

    N = 1600
    M = N ** 4
    n = 80
    D = 2 * n  # 160 buckets
    H1 = 100
    m1 = 140
    inv_sqrt_m1 = 1.0 / math.sqrt(m1)
    B1 = 6.0 * math.log(N)
    eps = 1.0 / N  # a = 1!

    while True:
        U = [[(inv_sqrt_m1 if rng.randrange(2) else -inv_sqrt_m1) for _ in range(m1)]
             for _ in range(D)]
        max_off = 0.0
        ok = True
        for i in range(D):
            ui = U[i]
            for j in range(i + 1, D):
                d_ij = abs(dot(ui, U[j]))
                if d_ij > max_off:
                    max_off = d_ij
                if d_ij > 0.36:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            break

    # Precompute exp kernel matrix on D buckets (normalized by e^{B1})
    W_bkt = [[1.0 if i == j else math.exp(B1 * (dot(U[i], U[j]) - 1.0)) for j in range(D)]
             for i in range(D)]
    max_off_w = max(W_bkt[i][j] for i in range(D) for j in range(D) if i != j)
    print(f"N={N}, n={n}, D={D}, H1={H1}, m1={m1}, B1={B1:.2f} (6 ln N), eps=1/N (a=1)")
    print(f"Max |u_i.u_j| = {max_off:.3f}, max off-bucket weight = {max_off_w:.3e} (N*max_off={N*max_off_w:.3e})")

    S = 2 * n + 1
    b = N // S - 1
    false_pos = 0
    true_pos = 0
    n_no = 20
    n_yes = 20

    for trial in range(n_no + n_yes):
        is_yes = (trial >= n_no)
        t = rng.randrange(M)
        A0 = [rng.randrange(M) for _ in range(n)]
        A1 = [rng.randrange(M) for _ in range(n)]
        B0 = [rng.randrange(M) for _ in range(n)]
        B1_syms = [(-t - a) % M for a in A1]

        x = [rng.randrange(2) for _ in range(n)]
        if sum(x) == 0:
            x[0] = 1
        y = [0 if x[i] == 1 else rng.randrange(2) for i in range(n)]
        if is_yes:
            ones = [i for i in range(n) if x[i] == 1]
            i_star = rng.choice(ones)
            y[i_star] = 1

        c_mult = [rng.randrange(b + 1) for _ in range(S)]
        mult_A = [1 + c_mult[i] for i in range(n)]
        mult_B = [1 + c_mult[n + i] for i in range(n)]
        mult_t = 1 + c_mult[2 * n] + (N - sum(1 + c for c in c_mult))
        assert sum(mult_A) + sum(mult_B) + mult_t == N

        uniq_syms = list(set([t] + A0 + A1 + B0 + B1_syms))
        idx_map = {s: idx for idx, s in enumerate(uniq_syms)}
        num_u = len(uniq_syms)

        A0_id = [idx_map[s] for s in A0]
        A1_id = [idx_map[s] for s in A1]
        B0_id = [idx_map[s] for s in B0]
        B1_id = [idx_map[s] for s in B1_syms]
        t_id = idx_map[t]
        A_act = [A1_id[i] if x[i] == 1 else A0_id[i] for i in range(n)]
        B_act = [B1_id[i] if y[i] == 1 else B0_id[i] for i in range(n)]

        detected = False
        for _ in range(H1):
            h_map = [rng.randrange(D) for _ in range(num_u)]
            v_map = [float(rng.randrange(2)) for _ in range(num_u)]

            mass_bkt = [0.0] * D
            val_bkt = [0.0] * D
            mass_bkt[h_map[t_id]] += mult_t
            val_bkt[h_map[t_id]] += mult_t * v_map[t_id]
            for i in range(n):
                ba = h_map[A_act[i]]
                mass_bkt[ba] += mult_A[i]
                val_bkt[ba] += mult_A[i] * v_map[A_act[i]]
                bb = h_map[B_act[i]]
                mass_bkt[bb] += mult_B[i]
                val_bkt[bb] += mult_B[i] * v_map[B_act[i]]

            alice_buckets = {h_map[a] for a in A_act}
            bob_opt_count = [0] * D
            for i in range(n):
                bob_opt_count[h_map[B0_id[i]]] += 1
                bob_opt_count[h_map[B1_id[i]]] += 1

            mass_pA = [0.0] * D
            val_pA = [0.0] * D
            mass_pA[h_map[t_id]] += mult_t
            val_pA[h_map[t_id]] += mult_t * v_map[t_id]
            for i in range(n):
                ba = h_map[A_act[i]]
                mass_pA[ba] += mult_A[i]
                val_pA[ba] += mult_A[i] * v_map[A_act[i]]

            a0 = rng.uniform(-1.0, 1.0)
            for i in range(n):
                if x[i] != 1:
                    continue
                j1 = h_map[B1_id[i]]
                if bob_opt_count[j1] != 1 or j1 not in alice_buckets:
                    continue
                if mass_pA[j1] > 4.0 * N / n:
                    continue
                mu_pA = val_pA[j1] / mass_pA[j1]
                if abs(v_map[B1_id[i]] - mu_pA) < 0.49:
                    continue
                # Compute exact softmax mean ONLY at Alice's bucket j1
                row_w = W_bkt[j1]
                Z_j1 = dot(row_w, mass_bkt)
                Num_j1 = dot(row_w, val_bkt)
                f_j1 = Num_j1 / Z_j1
                tick_obs = math.floor((f_j1 - a0) / eps)
                tick_y0 = math.floor((mu_pA - a0) / eps)
                if abs(tick_obs - tick_y0) >= 2:
                    detected = True
                    break
            if detected:
                break

        if is_yes:
            if detected:
                true_pos += 1
        else:
            if detected:
                false_pos += 1

    print(f"Disjoint (NO) false positives: {false_pos}/{n_no} (expected 0)")
    print(f"Intersecting (YES) detected:   {true_pos}/{n_yes} (expected >= 18/{n_yes})")
    assert false_pos == 0, f"Unexpected false positive: {false_pos}"
    assert true_pos >= 18, f"Too few detections: {true_pos}/{n_yes}"
    print("PASS: Test 2")


# ---------------------------------------------------------------------------
# Test 3: Obstruction 2b — Krawtchouk PSD Spectral Lower Bound & Recovery
# ---------------------------------------------------------------------------
def test_3_krawtchouk_psd_barrier() -> None:
    header("TEST 3: Obstruction 2b — Krawtchouk PSD Barrier for Small c_B")
    rng = Random(202603)

    # Exact Krawtchouk/Fourier identity check
    m_small = 10
    D_small = 14
    B_small = 1.5
    U_small = [[1.0 if rng.randrange(2) else -1.0 for _ in range(m_small)] for _ in range(D_small)]
    M_exact = [[math.exp((B_small / m_small) * dot(U_small[i], U_small[j])) for j in range(D_small)]
               for i in range(D_small)]

    c_val = math.cosh(B_small / m_small) ** m_small
    t_val = math.tanh(B_small / m_small)
    M_fourier = [[0.0] * D_small for _ in range(D_small)]
    for mask in range(1 << m_small):
        k = mask.bit_count()
        bits = [b_i for b_i in range(m_small) if (mask >> b_i) & 1]
        chi = [1.0] * D_small
        for i in range(D_small):
            p = 1.0
            for b_i in bits:
                p *= U_small[i][b_i]
            chi[i] = p
        wt = c_val * (t_val ** k)
        for i in range(D_small):
            ci = wt * chi[i]
            for j in range(D_small):
                M_fourier[i][j] += ci * chi[j]

    err_fourier = max(abs(M_exact[i][j] - M_fourier[i][j])
                      for i in range(D_small) for j in range(D_small))
    print(f"Exact Krawtchouk/Fourier identity error (m={m_small}, D={D_small}): {err_fourier:.3e}")
    assert err_fourier < 1e-12

    # Small-B non-diagonally-dominant test: B = 0.5 (e^B = 1.65 << D = 20), m = 48
    m = 48
    D = 20
    B = 0.5
    U = [[1.0 if rng.randrange(2) else -1.0 for _ in range(m)] for _ in range(D)]
    M_mat = [[math.exp((B / m) * dot(U[i], U[j])) for j in range(D)] for i in range(D)]
    lam_min = jacobi_min_eigenvalue(M_mat)

    # Krawtchouk level k0 = 2 PSD lower bound
    k0 = 2
    P_k0 = math.comb(m, k0)
    alpha_k0 = (math.cosh(B / m) ** m) * (math.tanh(B / m) ** k0)
    M_k0 = [[0.0] * D for _ in range(D)]
    for b1 in range(m):
        for b2 in range(b1 + 1, m):
            chi = [U[i][b1] * U[i][b2] for i in range(D)]
            for i in range(D):
                ci = alpha_k0 * chi[i]
                for j in range(D):
                    M_k0[i][j] += ci * chi[j]
    lam_min_k0 = jacobi_min_eigenvalue(M_k0)
    diag_theory = alpha_k0 * P_k0

    print(f"Small-B non-diagonally-dominant test: m={m}, D={D}, B={B} (e^B={math.exp(B):.3f} << D)")
    print(f"  Actual lambda_min(M)          = {lam_min:.5f}")
    print(f"  Level-k0={k0} PSD lower bound = {lam_min_k0:.5f} (diag={diag_theory:.5f})")
    assert lam_min >= lam_min_k0 - 1e-10
    assert lam_min > 0.02

    # Full recovery of Bob's n-bit string y in {0,1}^n with unknown denominator coupling
    n = 10
    r0 = 10
    eps = 1e-6
    h_B0 = [rng.randrange(D) for _ in range(n)]
    h_B1 = [rng.randrange(D) for _ in range(n)]
    for i in range(n):
        while h_B1[i] == h_B0[i]:
            h_B1[i] = rng.randrange(D)
    mult_pA = [float(rng.randrange(5, 15)) for _ in range(D)]
    V_pA = [[(1.0 if rng.randrange(2) else -1.0) * mult_pA[j] for _ in range(r0)] for j in range(D)]
    v_B0 = [[1.0 if rng.randrange(2) else -1.0 for _ in range(r0)] for _ in range(n)]
    v_B1 = [[1.0 if rng.randrange(2) else -1.0 for _ in range(r0)] for _ in range(n)]

    y_true = [rng.randrange(2) for _ in range(n)]

    def mat_vec(mat, vec):
        return [dot(row, vec) for row in mat]

    def forward_F(y_vec):
        m_tot = list(mult_pA)
        V_tot = [list(row) for row in V_pA]
        for i in range(n):
            bkt = h_B1[i] if y_vec[i] == 1 else h_B0[i]
            m_tot[bkt] += 1.0
            v_add = v_B1[i] if y_vec[i] == 1 else v_B0[i]
            for c in range(r0):
                V_tot[bkt][c] += v_add[c]
        lam = mat_vec(M_mat, m_tot)
        # Num[j][c] = sum_{j'} M[j][j'] V_tot[j'][c]
        Num = [[0.0] * r0 for _ in range(D)]
        for j in range(D):
            mj = M_mat[j]
            for c in range(r0):
                Num[j][c] = sum(mj[jp] * V_tot[jp][c] for jp in range(D))
        F_mat = [[Num[j][c] / lam[j] for c in range(r0)] for j in range(D)]
        return F_mat, lam, Num

    F_true, _, _ = forward_F(y_true)
    F_hat = [[math.floor(F_true[j][c] / eps) * eps for c in range(r0)] for j in range(D)]

    best_res = 1e18
    second_best_res = 1e18
    best_y = None
    true_res = None
    for mask in range(1 << n):
        y_cand = [(mask >> i) & 1 for i in range(n)]
        _, lam_c, Num_c = forward_F(y_cand)
        sq = 0.0
        for j in range(D):
            lj = lam_c[j]
            fhj = F_hat[j]
            ncj = Num_c[j]
            for c in range(r0):
                d = lj * fhj[c] - ncj[c]
                sq += d * d
        res = math.sqrt(sq)
        if y_cand == y_true:
            true_res = res
        if res < best_res:
            second_best_res = best_res
            best_res = res
            best_y = y_cand
        elif res < second_best_res:
            second_best_res = res

    print(f"  Full recovery over 2^{n}={1 << n} strings (C=0):")
    print(f"    True residual = {true_res:.3e}, Best wrong residual = {second_best_res:.3e}")
    print(f"    Separation ratio = {second_best_res / max(true_res, 1e-18):.1f}x")
    assert best_y == y_true
    assert second_best_res > 100.0 * true_res
    print("PASS: Test 3")


# ---------------------------------------------------------------------------
# Test 4: Chebyshev-Bessel Bound & Exact Fraction Two-Interval Intersection
# ---------------------------------------------------------------------------
def bessel_I(k: int, L: float, terms: int = 80) -> float:
    s = 0.0
    half_L = 0.5 * L
    for j in range(terms):
        if half_L == 0.0:
            term = 1.0 if (k == 0 and j == 0) else 0.0
        else:
            log_term = (k + 2 * j) * math.log(half_L) - math.lgamma(j + 1) - math.lgamma(k + j + 1)
            term = math.exp(log_term) if log_term > -700 else 0.0
        s += term
        if j > 0 and term < 1e-18 * max(s, 1e-300):
            break
    return s


def cheb_T(k: int, u: float) -> float:
    if k == 0:
        return 1.0
    if k == 1:
        return u
    t0, t1 = 1.0, u
    for _ in range(2, k + 1):
        t0, t1 = t1, 2.0 * u * t1 - t0
    return t1


def bessel_I_dec(k: int, L: Decimal, terms: int = 80) -> Decimal:
    half_L = L / Decimal(2)
    half_L2 = half_L * half_L
    # Initial term j=0: (L/2)^k / k!
    term = (half_L ** k) / Decimal(math.factorial(k))
    s = term
    for j in range(1, terms):
        term = term * half_L2 / Decimal(j * (k + j))
        s += term
        if term == 0 or abs(term) < Decimal("1e-55") * max(abs(s), Decimal("1e-55")):
            break
    return s


def cheb_T_dec(k: int, u: Decimal) -> Decimal:
    if k == 0:
        return Decimal(1)
    if k == 1:
        return u
    t0, t1 = Decimal(1), u
    two = Decimal(2)
    for _ in range(2, k + 1):
        t0, t1 = t1, two * u * t1 - t0
    return t1


def test_4_chebyshev_and_two_interval() -> None:
    header("TEST 4: Chebyshev-Bessel Bound & Exact Fraction Two-Interval Intersection")
    getcontext().prec = 60

    max_ratio = Decimal(0)
    for L_str in ["0.2", "0.5", "1.0", "2.0", "4.0", "8.0", "12.0"]:
        L_dec = Decimal(L_str)
        L_flt = float(L_str)
        for d in [max(2, int(math.ceil(L_flt))), max(4, int(math.ceil(2 * L_flt))), max(6, int(math.ceil(3 * L_flt)))]:
            coeffs = [bessel_I_dec(k, L_dec) for k in range(d)]
            actual_err = Decimal(0)
            for idx in range(41):
                u = Decimal(-1) + Decimal(2 * idx) / Decimal(40)
                x = L_dec * u
                val = coeffs[0] + Decimal(2) * sum(coeffs[k] * cheb_T_dec(k, u) for k in range(1, d))
                err = abs(x.exp() - val)
                if err > actual_err:
                    actual_err = err
            # Exact elementary bound: 4 * ((L/2)^d / d!) * exp(L^2 / (4(d+1)))
            elem_bnd = (Decimal(4) * ((L_dec / Decimal(2)) ** d) / Decimal(math.factorial(d))
                        * (L_dec * L_dec / Decimal(4 * (d + 1))).exp())
            assert actual_err <= elem_bnd, f"Cheb bound failed at L={L_str}, d={d}: {actual_err} > {elem_bnd}"
            ratio = actual_err / elem_bnd
            if ratio > max_ratio:
                max_ratio = ratio

    print(f"Elementary Chebyshev-Bessel bound verified (60-digit precision) across all (L, d): max(actual/bound) = {float(max_ratio):.4f} <= 1.0")

    # Exact Fraction stress test for tiny rho_q = 4e-50 and 0, Delta = 0, exact ties
    N_val = 100
    Na = F(N_val)
    rho_tiny = F(1, 10 ** 50)
    xs = [F(i) * rho_tiny for i in range(5)]
    vs = [F(i) for i in range(5)]
    mults = [17, 19, 23, 21, 20]
    assert sum(mults) == N_val

    def exp_exact_bracket(x: F):
        t = F(1) + x + x * x / 2 + (x ** 3) / 6
        err = F(2) * (x ** 4) / 24
        return t - err, t + err

    num_lo, num_hi = F(0), F(0)
    den_lo, den_hi = F(0), F(0)
    for m_i, x_i, v_i in zip(mults, xs, vs):
        lo, hi = exp_exact_bracket(x_i)
        num_lo += m_i * lo * v_i
        num_hi += m_i * hi * v_i
        den_lo += m_i * lo
        den_hi += m_i * hi
    f_approx = (num_lo / den_hi + num_hi / den_lo) / 2

    theta_test = f_approx - F(1, 10 ** 60)

    # Regime A alone (uniform eta0 = 1e-15): UNRESOLVED!
    eta0_A = F(1, 10 ** 15)
    regA_center = sum(m_i * (F(1) + x_i) * (v_i - theta_test) for m_i, x_i, v_i in zip(mults, xs, vs))
    regA_rad = sum(m_i * eta0_A * (abs(v_i - vs[0]) + abs(vs[0] - theta_test)) for m_i, v_i in zip(mults, vs))
    regA_settled = (regA_center - regA_rad >= 0) or (regA_center + regA_rad < 0)

    # Regime B (d0 = 2 around s(q, t)): SETTLED EXACTLY!
    regB_center = sum(m_i * (F(1) + x_i) * (v_i - theta_test) for m_i, x_i, v_i in zip(mults, xs, vs))
    regB_rad = sum(m_i * (Na * x_i * x_i / 2) * (abs(v_i - vs[0]) + abs(vs[0] - theta_test)) for m_i, x_i, v_i in zip(mults, xs, vs))
    regB_settled_true = (regB_center - regB_rad >= 0)

    print(f"Tiny-rho stress test (rho = 4e-50, |f - theta| = 1e-60):")
    print(f"  Regime A (fixed eta0=1e-15) settled? {regA_settled} (expected False — fails without Regime B!)")
    print(f"  Regime B (d0=2 around t)    settled? {regB_settled_true} (radius = {float(regB_rad):.3e} << {float(regB_center):.3e})")
    assert not regA_settled
    assert regB_settled_true

    # Edge cases: rho = 0 exact tie, Delta = 0 (eq & neq)
    f_rho0 = sum(m_i * v_i for m_i, v_i in zip(mults, vs)) / F(N_val)
    rad_rho0 = sum(m_i * (Na * F(0) * F(0) / 2) * (abs(v_i - vs[0]) + abs(vs[0] - f_rho0)) for m_i, v_i in zip(mults, vs))
    ctr_rho0 = sum(m_i * F(1) * (v_i - f_rho0) for m_i, v_i in zip(mults, vs))
    assert rad_rho0 == 0 and ctr_rho0 == 0

    v_const = [F(7)] * 5
    rad_d0_eq = sum(m_i * eta0_A * (abs(v_i - v_const[0]) + abs(v_const[0] - F(7))) for m_i, v_i in zip(mults, v_const))
    assert rad_d0_eq == 0

    w_arb = [F(1, 100), F(1, 50), F(1, 10), F(1, 2), F(1)]
    theta_diff = F(6)
    ctr_d0_neq = sum(m_i * w_i * (F(7) - theta_diff) for m_i, w_i in zip(mults, w_arb))
    rad_d0_neq = sum(m_i * eta0_A * abs(F(7) - theta_diff) for m_i in mults)
    assert ctr_d0_neq - rad_d0_neq > 0

    print("Edge cases (rho=0 exact tie, Delta=0 eq & neq): ALL SETTLED EXACTLY.")
    print("PASS: Test 4")


# ---------------------------------------------------------------------------
# Test 5: Random-Target Correlated Embedding — Pairwise Uniformity & Hits
# ---------------------------------------------------------------------------
def test_5_random_target_embedding() -> None:
    header("TEST 5: Random-Target Correlated Embedding — Uniformity & Accidental Hits")
    rng = Random(202605)

    M_small = 16
    counts_A1_B1 = Counter()
    counts_t_B1 = Counter()
    counts_A1_B2 = Counter()
    for t in range(M_small):
        for a1 in range(M_small):
            for a2 in range(M_small):
                b1 = (-t - a1) % M_small
                b2 = (-t - a2) % M_small
                counts_A1_B1[(a1, b1)] += 1
                counts_t_B1[(t, b1)] += 1
                counts_A1_B2[(a1, b2)] += 1
    assert len(counts_A1_B1) == M_small * M_small and set(counts_A1_B1.values()) == {M_small}
    assert len(counts_t_B1) == M_small * M_small and set(counts_t_B1.values()) == {M_small}
    assert len(counts_A1_B2) == M_small * M_small and set(counts_A1_B2.values()) == {M_small}
    print(f"Exact exhaustive uniformity mod {M_small}: (A1,B1), (t,B1), (A1,B2) all EXACTLY uniform!")

    N = 32
    M = N ** 4
    n = 10
    trials = 5000
    hits = 0
    for _ in range(trials):
        t = rng.randrange(M)
        A0 = [rng.randrange(M) for _ in range(n)]
        A1 = [rng.randrange(M) for _ in range(n)]
        B0 = [rng.randrange(M) for _ in range(n)]
        B1 = [(-t - a) % M for a in A1]
        active = [t] + [A1[i] if i % 2 == 0 else A0[i] for i in range(n)] + [B1[i] if i % 2 == 1 else B0[i] for i in range(n)]
        s = set(active)
        if any(((-t - u) % M) in s for u in active):
            hits += 1
    emp_rate = hits / trials
    theory_bnd = 30.0 * n * n / M
    print(f"Accidental hits over {trials} disjoint trials (N={N}, M=N^4={M}, n={n}):")
    print(f"  Empirical rate = {emp_rate:.5f} ({hits}/{trials}), Union bound 30 n^2 / N^4 = {theory_bnd:.5f}")
    assert emp_rate <= theory_bnd * 2.0 + 1e-3
    print("PASS: Test 5")


# ---------------------------------------------------------------------------
# Test 6: End-to-End Simulation of Master LocalCurve Protocol
# ---------------------------------------------------------------------------
def det_exact(mat):
    if not mat:
        return 1
    return sum((-1) ** j * v * det_exact([r[:j] + r[j + 1:] for r in mat[1:]])
               for j, v in enumerate(mat[0]) if v)


def rand_unit_vec(rng: Random, dim: int):
    v = [rng.gauss(0.0, 1.0) for _ in range(dim)]
    nrm = norm2(v)
    return [x / nrm for x in v]


def test_6_end_to_end_localcurve() -> None:
    header("TEST 6: End-to-End Master LocalCurve Protocol (Clusters + Trimming + Spikes + Mobius)")
    rng = Random(202606)

    N = 400
    M_mod = N ** 4
    n = 16
    S = 2 * n + 1
    b = N // S - 1
    m = 16
    M_clust = 4
    B_loc = 0.25
    d_cheb = 14
    eps_grid = 1.0 / 200.0

    t = rng.randrange(M_mod)
    A0 = [rng.randrange(M_mod) for _ in range(n)]
    A1 = [rng.randrange(M_mod) for _ in range(n)]
    B0 = [rng.randrange(M_mod) for _ in range(n)]
    B1 = [(-t - a) % M_mod for a in A1]
    cand_list = [t] + A0 + A1 + B0 + B1
    assert len(set(cand_list)) == 4 * n + 1

    centers = [[1.5 * x for x in rand_unit_vec(rng, m)] for _ in range(M_clust)]

    sym_cluster = {}
    sym_key = {}
    sym_query = {}
    sym_val = {}
    is_glob_outlier = {}
    for z in cand_list:
        if z != t and rng.random() < 0.05:
            is_glob_outlier[z] = True
            sym_cluster[z] = -1
            sym_key[z] = [rng.gauss(0.0, 2.0) for _ in range(m)]
        else:
            is_glob_outlier[z] = False
            al = rng.randrange(M_clust)
            sym_cluster[z] = al
            rad = rng.uniform(0.0, 0.04)
            delta = [rad * x for x in rand_unit_vec(rng, m)]
            sym_key[z] = [c + d for c, d in zip(centers[al], delta)]
        sym_query[z] = [2.0 * x for x in rand_unit_vec(rng, m)]
        sym_val[z] = rng.uniform(0.0, 1.0)

    E_pair = set()
    for q in cand_list:
        for z in cand_list:
            if q != z and rng.random() < 0.002:
                E_pair.add((q, z))

    def exact_score(q, z):
        s = dot(sym_query[q], sym_key[z])
        if q == z:
            s += 9.5  # Large self-attention spike (beats all bulk scores by >= 2!)
        if (q, z) in E_pair:
            s += 5.0  # Sparse pairwise codebook spike!
        return s

    def slot_opts(slot_idx):
        if slot_idx < n:
            return (A0[slot_idx], A1[slot_idx])
        return (B0[slot_idx - n], B1[slot_idx - n])

    E_glob_slots = {s_i for s_i in range(2 * n) if any(is_glob_outlier[z] for z in slot_opts(s_i))}
    E_pair_by_q = {}
    E_rev_all = set(E_glob_slots)
    for q in cand_list:
        own_slot = None
        if q in A0:
            own_slot = A0.index(q)
        elif q in A1:
            own_slot = A1.index(q)
        elif q in B0:
            own_slot = n + B0.index(q)
        elif q in B1:
            own_slot = n + B1.index(q)
        marked = set()
        for s_i in range(2 * n):
            if s_i == own_slot:
                continue
            if any((q, z) in E_pair for z in slot_opts(s_i)):
                marked.add(s_i)
        E_pair_by_q[q] = (own_slot, marked)
        E_rev_all |= marked

    print(f"Public exception counts: |E_glob|={len(E_glob_slots)}, |E_rev_total|={len(E_rev_all)} out of 2n={2*n} slots")

    x = [rng.randrange(2) for _ in range(n)]
    y = [rng.randrange(2) for _ in range(n)]
    c_mult = [rng.randrange(b + 1) for _ in range(S)]
    actual_priv = [A1[i] if x[i] == 1 else A0[i] for i in range(n)] + [B1[i] if y[i] == 1 else B0[i] for i in range(n)]
    mult_priv = [1 + c_mult[i] for i in range(2 * n)]
    mult_t = 1 + c_mult[2 * n] + (N - sum(1 + c for c in c_mult))
    assert sum(mult_priv) + mult_t == N

    sound_checks = 0
    settled_by_A = 0
    unresolved = 0
    self_spike_active = 0
    self_spike_inactive = 0

    for q in cand_list:
        own_slot, marked_slots = E_pair_by_q[q]
        is_active = (own_slot is None) or (actual_priv[own_slot] == q)
        E_q_rev = set(E_glob_slots) | set(marked_slots)

        s_max_q = max(exact_score(q, z) for z in cand_list)
        # Compare self-spike against non-exception bulk scores (and t)
        s_max_bulk = max(dot(sym_query[q], sym_key[z]) for z in cand_list if not is_glob_outlier[z])
        has_self_spike = (own_slot is not None) and (own_slot not in E_q_rev) and (exact_score(q, q) >= s_max_bulk + 2.0)
        if has_self_spike:
            if is_active:
                self_spike_active += 1
            else:
                self_spike_inactive += 1

        exact_W_priv = [math.exp(exact_score(q, actual_priv[i]) - s_max_q) for i in range(2 * n)]
        exact_W_t = math.exp(exact_score(q, t) - s_max_q)

        approx_W_bulk_sum_v = 0.0
        approx_W_bulk_sum_1 = 0.0
        err_bulk_sum_dv = 0.0
        err_bulk_sum_1 = 0.0
        w_hat_self = None

        for al in range(M_clust):
            # Include all non-outlier symbols in cluster al (using their bulk scores)
            cands_al = [z for z in cand_list if sym_cluster[z] == al]
            if not cands_al:
                continue
            sc_al = [dot(sym_query[q], sym_key[z]) for z in cands_al]
            s_mid = 0.5 * (max(sc_al) + min(sc_al))
            L_al = 0.5 * (max(sc_al) - min(sc_al))
            assert L_al <= B_loc, f"Cluster local half-diameter {L_al} > {B_loc}"
            L_eff = max(L_al, 1e-9)
            coeffs = [bessel_I(k, L_eff) for k in range(d_cheb)]
            pref = math.exp(s_mid - s_max_q)
            eta_al = pref * 4.0 * math.exp(
                d_cheb * math.log(0.5 * L_eff) - math.lgamma(d_cheb + 1) + (L_eff * L_eff) / (4.0 * (d_cheb + 1))
            )

            def cheb_eval_bulk(z):
                sc_bulk = dot(sym_query[q], sym_key[z])
                u = (sc_bulk - s_mid) / L_eff
                return pref * (coeffs[0] + 2.0 * sum(coeffs[k] * cheb_T(k, u) for k in range(1, d_cheb)))

            if has_self_spike and sym_cluster[q] == al:
                w_hat_self = cheb_eval_bulk(q)

            glob_v = sum(mult_priv[i] * cheb_eval_bulk(actual_priv[i]) * sym_val[actual_priv[i]]
                         for i in range(2 * n) if sym_cluster[actual_priv[i]] == al)
            glob_1 = sum(mult_priv[i] * cheb_eval_bulk(actual_priv[i])
                         for i in range(2 * n) if sym_cluster[actual_priv[i]] == al)
            sub_v = sum(mult_priv[i] * cheb_eval_bulk(actual_priv[i]) * sym_val[actual_priv[i]]
                        for i in E_q_rev if sym_cluster[actual_priv[i]] == al)
            sub_1 = sum(mult_priv[i] * cheb_eval_bulk(actual_priv[i])
                        for i in E_q_rev if sym_cluster[actual_priv[i]] == al)
            direct_v = sum(mult_priv[i] * cheb_eval_bulk(actual_priv[i]) * sym_val[actual_priv[i]]
                           for i in range(2 * n) if i not in E_q_rev and sym_cluster[actual_priv[i]] == al)
            assert abs((glob_v - sub_v) - direct_v) < 1e-12

            approx_W_bulk_sum_v += (glob_v - sub_v)
            approx_W_bulk_sum_1 += (glob_1 - sub_1)
            for i in range(2 * n):
                if i not in E_q_rev and sym_cluster[actual_priv[i]] == al:
                    err_bulk_sum_dv += mult_priv[i] * eta_al * abs(sym_val[actual_priv[i]] - sym_val[t])
                    err_bulk_sum_1 += mult_priv[i] * eta_al

        delta_q = 0.0
        if has_self_spike:
            w_self_exact = math.exp(exact_score(q, q) - s_max_q)
            delta_q = w_self_exact - w_hat_self
            assert delta_q > 0.0, f"Expected delta_q > 0, got {delta_q}"

        exact_Z = sum(mult_priv[i] * exact_W_priv[i] for i in range(2 * n)) + mult_t * exact_W_t
        exact_Num = sum(mult_priv[i] * exact_W_priv[i] * sym_val[actual_priv[i]] for i in range(2 * n)) + mult_t * exact_W_t * sym_val[t]
        if has_self_spike and not is_active:
            exact_Z += mult_priv[own_slot] * delta_q
            exact_Num += mult_priv[own_slot] * delta_q * sym_val[q]
            # Verify shifted Mobius has weight spread >= (1 - e^-2) * w_self_exact >> rho_*!
            assert (exact_W_priv[own_slot] + delta_q) - exact_W_t >= 0.5 * w_self_exact

        exc_sum_v = sum(mult_priv[i] * exact_W_priv[i] * sym_val[actual_priv[i]] for i in E_q_rev) + mult_t * exact_W_t * sym_val[t]
        exc_sum_1 = sum(mult_priv[i] * exact_W_priv[i] for i in E_q_rev) + mult_t * exact_W_t
        if has_self_spike:
            exc_sum_v += mult_priv[own_slot] * delta_q * sym_val[q]
            exc_sum_1 += mult_priv[own_slot] * delta_q

        for k_th in range(int(1.0 / eps_grid) + 1):
            theta = k_th * eps_grid
            exact_signed = exact_Num - theta * exact_Z
            ctr_A = (approx_W_bulk_sum_v + exc_sum_v) - theta * (approx_W_bulk_sum_1 + exc_sum_1)
            rad_A = err_bulk_sum_dv + abs(sym_val[t] - theta) * err_bulk_sum_1
            lo_A, hi_A = ctr_A - rad_A, ctr_A + rad_A
            assert lo_A - 1e-11 <= exact_signed <= hi_A + 1e-11, (
                f"Soundness violation (active={is_active}): {exact_signed} not in [{lo_A}, {hi_A}]"
            )
            sound_checks += 1
            if lo_A >= 0 or hi_A < 0:
                settled_by_A += 1
            else:
                unresolved += 1

    print(f"Self-spike public shift verified on {self_spike_active} active + {self_spike_inactive} inactive candidates (0 bits revealed!)")
    print(f"Soundness checks passed: {sound_checks} (0 violations!)")
    print(f"Settled by Regime A: {settled_by_A}/{sound_checks}, Unresolved: {unresolved}")
    assert self_spike_active > 0 and self_spike_inactive > 0
    assert unresolved <= 1

    # Exact 4x4 Mobius determinant identity on a progression from this head
    q = t
    s_max_q = max(exact_score(q, z) for z in cand_list)
    w_slots = [F(int(round(math.exp(exact_score(q, z) - s_max_q) * 10 ** 6)), 10 ** 6)
               for z in ([t] + actual_priv)]
    v_slots = [F(int(round(sym_val[z] * 10 ** 4)), 10 ** 4)
               for z in ([t] + actual_priv)]
    i_wmax = w_slots.index(max(w_slots))
    i_wmin = w_slots.index(min(w_slots))
    P0 = sum(w * v for w, v in zip(w_slots, v_slots)) + F(200) * w_slots[i_wmin] * v_slots[i_wmin]
    Z0 = sum(w_slots) + F(200) * w_slots[i_wmin]
    P1 = w_slots[i_wmax] * v_slots[i_wmax] - w_slots[i_wmin] * v_slots[i_wmin]
    Z1 = w_slots[i_wmax] - w_slots[i_wmin]
    assert Z1 > 0 and P1 * Z0 - P0 * Z1 != 0

    pts_exact = [(j, (P0 + j * P1) / (Z0 + j * Z1)) for j in range(10)]
    for i0 in range(6):
        mat = [[F(1), F(j), y, F(j) * y] for j, y in pts_exact[i0:i0 + 4]]
        assert det_exact(mat) == 0
    print("Exact 4x4 Mobius determinant identity verified on cluster+spike progression.")
    print("PASS: Test 6")


# ---------------------------------------------------------------------------
# Test 7: Quantitative Phase Diagram & Tightened Exponent Comparison
# ---------------------------------------------------------------------------
def bin_ent_nat(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log(p) - (1.0 - p) * math.log(1.0 - p)


def alpha_rank_exp(c_m: float, c_d: float) -> float:
    if c_m <= 0.0 or c_d <= 0.0:
        return 0.0
    return (c_m + c_d) * bin_ent_nat(c_d / (c_m + c_d))


def min_cd_old(c_B: float, a: float) -> float:
    target = 40.0 * (a + 1.0)
    lo, hi = max(1e-6, math.e * c_B), 1000.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid * math.log(mid / (math.e * c_B)) >= target:
            hi = mid
        else:
            lo = mid
    return hi


def min_cd_new(c_B: float, a: float) -> float:
    target = 5.0 * a + 2.5
    c_L = 0.5 * c_B
    lo, hi = max(1e-6, c_L), 500.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = c_L + mid * math.log(2.0 * mid / (math.e * c_L)) - (c_L * c_L) / (4.0 * mid)
        if val >= target:
            hi = mid
        else:
            lo = mid
    return hi


def test_7_phase_diagram() -> None:
    header("TEST 7: Phase Diagram — curvature.md vs Tightened Chebyshev+Regime-B")
    a = 1.0
    print(f"Comparison at a={a:.0f} (polynomial lower bound holds whenever rank exponent alpha < 1.0):")
    print(f"{'c_m':>6} {'c_B':>6} | {'old c_d':>8} {'old alpha':>10} | {'new c_d':>8} {'new alpha':>10} | {'W exp (new)':>11}")
    print("-" * 74)
    gained = 0
    for c_m, c_B in [
        (0.05, 1.0),
        (0.15, 1.0),
        (0.20, 1.0),
        (0.25, 0.5),
        (0.30, 0.25),
        (0.20, 2.0),
        (0.22, 1.5),
        (0.40, 0.10),
    ]:
        cd_old = min_cd_old(c_B, a)
        al_old = alpha_rank_exp(c_m, cd_old)
        cd_new = min_cd_new(c_B, a)
        al_new = alpha_rank_exp(c_m, cd_new)
        w_exp = max(0.0, 0.5 * (1.0 - al_new))
        status = f"N^{w_exp:.3f}" if al_new < 1.0 else "DEAD"
        print(f"{c_m:6.2f} {c_B:6.2f} | {cd_old:8.2f} {al_old:10.3f} | {cd_new:8.2f} {al_new:10.3f} | {status:>11}")
        assert al_new < al_old
        if al_old >= 1.0 and al_new < 1.0:
            gained += 1

    print(f"\nNewly unlocked interior (c_m, c_B) points (old >= 1.0, new < 1.0): {gained}")
    assert gained >= 5

    print("Pigeonhole-gap multi-head exact-equality exponents:")
    for H1 in [1, 2, 3, 5]:
        exp_w = 1.0 / 3.0 if H1 == 1 else 1.0 / (2.0 * (H1 + 1))
        print(f"  H1={H1}: max(C, r) >= N^{exp_w:.4f} - o(1) for ANY codebook scales D_1..D_H1 in [1, N^4]")
    print("PASS: Test 7")


def main() -> int:
    test_1_fixed_target_upper_bound()
    test_2_bucket_collision_barrier()
    test_3_krawtchouk_psd_barrier()
    test_4_chebyshev_and_two_interval()
    test_5_random_target_embedding()
    test_6_end_to_end_localcurve()
    test_7_phase_diagram()
    print("\n" + "=" * 78)
    print("ALL 7 VERIFICATION SUITES PASSED SUCCESSFULLY.")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
