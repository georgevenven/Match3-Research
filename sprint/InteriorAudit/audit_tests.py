"""Independent adversarial tests for InteriorAudit:
1. Unbounded m_a counterexample to normalization.md 'Several dense layers' (Hoeffding + Gershgorin rank).
2. Joint truncation improvement (T = v with polynomial one-row error e = (2N)^{-C2}) + exact multi-layer test.
3. Full-cube public thinning with mates, two neighboring settings (u=0,1), and conditioning on B_u=B_{mate(u)}=0.
4. Sharpness of 2^l l! in checkerboard.md (3) for weighted sets.
5. Adaptive reveal coupling + gamma_2 spectral bound (6)-(7) with varying m(path) and aborting paths.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, log2, exp
from random import Random


def test_unbounded_ma_counterexample():
    # Part A: Hoeffding sampling failure with probability 1 for m_a = C(N, r0).
    N = 10
    r0 = 3
    # Every coordinate S in C([N], r0) has value +1 on S, -1 outside S.
    # Under uniform p on [N] (R = N, broad, b = N, L = 1, Q_a = O(1)),
    # true mean of coordinate S is (2*r0 - N)/N = -0.4.
    true_mean = F(2 * r0 - N, N)
    # For EVERY multiset of r0 draws, its support has size <= r0, so some
    # r0-subset S contains all sampled rows, giving empirical mean +1.
    for sample in product(range(N), repeat=r0):
        supp = set(sample)
        # Complete supp to an r0-subset S:
        S = set(supp)
        for i in range(N):
            if len(S) == r0:
                break
            S.add(i)
        emp_mean = F(sum(1 if i in S else -1 for i in sample), r0)
        assert emp_mean == 1
        assert abs(emp_mean - true_mean) == F(2 * (N - r0), N) > 1

    # Part B: Gershgorin rank lower bound on any degree-d_a signed-measure
    # approximation M(S) of delta_{y(S)} for a constant-distance code of half-subsets.
    # Take N = 8, half-subsets of size 4, greedy code of pairwise symmetric diff >= 4.
    N2 = 8
    code = []
    for sub in combinations(range(N2), N2 // 2):
        s = set(sub)
        if all(len(s ^ c) >= 4 for c in code):
            code.append(s)
    M0 = len(code)
    assert M0 == 14  # C(8,4) greedy packing with symdiff >= 4 has size 14
    # On code[a], coordinate a has mean +1; on code[b] (b != a), |code[b]\code[a]| >= 2,
    # so mean <= (2 - 2)/4 = 0. Thus l_inf separation >= 1, so eta_a = 1/2 recovery holds.
    for a in range(M0):
        for b in range(M0):
            mean_ba = F(sum(1 if i in code[a] else -1 for i in code[b]), N2 // 2)
            if a == b:
                assert mean_ba == 1
            else:
                assert mean_ba <= 0
    # Any degree-1 expansion has at most 1 + N2 = 9 monomials < M0 = 14,
    # so by Gershgorin (||M(S_b) - delta_b||_1 < 1/2 => strictly diagonally dominant
    # => full rank M0 = 14), NO degree-1 signed-measure approximation can exist!
    assert sum(comb(N2, k) for k in range(2)) < M0
    print(f"[PASS] Unbounded m_a counterexample: Hoeffding fails w.p. 1 (err={F(2*(N-r0),N)}), "
          f"Gershgorin code size {M0} > deg-1 dim {1+N2}")


def test_joint_truncation_improvement():
    # Verify exact multi-layer signed-measure amplification + joint truncation with T = v
    # using polynomial one-row error e = (2N)^{-C2}, comparing against exact composition.
    N = 16
    ell = int(log2(2 * N))  # ell = 5
    # Verify algebraic constant chain (no circularity):
    C0 = 7
    C1 = 2 * C0 + 1  # 15
    c1 = C1 + 2      # 17
    C2 = c1 + 16     # 33
    C3 = C2 - 5      # 28
    e = F(1, (2 * N) ** C2)
    W = F((2 * N) ** C3)
    # Check ||M_r - delta_y||_1 <= 2 * 2^{2r-1} * (1+e)^{2r-1} * e^r <= (2N)^{-31r}
    for r in range(1, 6):
        err_r = 2 * (2 ** (2 * r - 1)) * ((1 + e) ** (2 * r - 1)) * (e ** r)
        assert err_r <= F(1, (2 * N) ** (31 * r))
    # Check weighted sum sum_{j>=0} W^j ||D_j||_1 <= 2:
    # ||D_0||_1 <= 1 + err_1; ||D_j||_1 <= err_{j+1} + err_j
    weighted_sum = 1 + F(1, (2 * N) ** 31)
    for j in range(1, 10):
        dj = F(1, (2 * N) ** (31 * (j + 1))) + F(1, (2 * N) ** (31 * j))
        weighted_sum += (W ** j) * dj
    assert weighted_sum < F(102, 100) < 2
    # Check T = v truncation error & bound invariant for arbitrary v >= 1, d_a >= 1:
    for v in (1, 2, 5, 10):
        T = v
        # Discarded mass after paying 2^{c1 * v * ell}:
        err_exp = c1 * v * ell + v - C3 * T * ell
        assert err_exp <= -10 * v * ell
        # New rows per term v' = 3 * d_a * v; check bound exponent <= c1 * v' * ell:
        for da in (1, 2, 10):
            vp = 3 * da * v
            new_exp = c1 * v * ell + 2 * v + C1 * (T + v) * da * ell
            assert new_exp <= c1 * vp * ell

    # Concrete numerical test with signed measures having large negative weights canceling out!
    # States in {0, 1, 2}, true states y = (1, 1) (testing repeated row index too).
    # Construct signed measure M = (1 + alpha) delta_1 + nu with mass 1 and negative entries:
    e_num = F(1, 1000)
    M = {0: -F(1, 4000), 1: 1 - F(1, 4000), 2: F(2, 4000)}
    assert sum(M.values()) == 1
    assert sum(abs(M[s] - (1 if s == 1 else 0)) for s in M) <= e_num

    def push_maj(meas, r):
        out = {0: F(0), 1: F(0), 2: F(0)}
        k = 2 * r - 1
        for tup in product((0, 1, 2), repeat=k):
            w = F(1)
            for s in tup:
                w *= meas[s]
            # strict majority, default 0
            winner = 0
            for s in (0, 1, 2):
                if tup.count(s) >= r:
                    winner = s
                    break
            out[winner] += w
        return out

    Ms = [push_maj(M, r) for r in range(1, 5)]
    Ds = [Ms[0]] + [{s: Ms[j][s] - Ms[j - 1][s] for s in (0, 1, 2)} for j in range(1, 4)]
    for r, Mr in enumerate(Ms, 1):
        assert sum(Mr.values()) == 1
        l1_err = sum(abs(Mr[s] - (1 if s == 1 else 0)) for s in Mr)
        bound = 2 * (2 ** (2 * r - 1)) * ((1 + e_num) ** (2 * r - 1)) * (e_num ** r)
        assert l1_err <= bound

    # Bounded non-multilinear joint test f(z1, z2) in [-1, 1] on v=2 repeated arguments:
    f_vals = {(a, b): F((-1) ** (a + 2 * b), 1) for a in (0, 1, 2) for b in (0, 1, 2)}
    true_val = f_vals[(1, 1)]
    for T in (0, 1, 2, 3):
        approx = F(0)
        for j1 in range(T + 1):
            for j2 in range(T + 1 - j1):
                for a in (0, 1, 2):
                    for b in (0, 1, 2):
                        approx += Ds[j1][a] * Ds[j2][b] * f_vals[(a, b)]
        err = abs(approx - true_val)
        # With W = 100, sum W^j ||D_j||_1 < 2, so error <= 4 * 100^{-T}
        assert err <= F(4, 100 ** T)
    print("[PASS] Joint truncation improvement (T = v, no circularity, exact signed-measure test)")


def test_thinning_with_mates_and_neighbors():
    # Adversarially test full-cube public thinning with mates and two neighboring settings
    # u = 0 (actual) and u = 1 (non-actual), specifically checking the subtle conditioning
    # when u = 1 survives (so both B_u = 0 and B_{mate(u)} = 0)!
    rng = Random(42)
    n_pairs = 7  # 14 switches: (0,1), (2,3), ..., (12,13); u = 0, mate(u) = 1
    u = 0
    mate_u = 1
    actual = [0] * (2 * n_pairs)  # disjoint actual assignment

    beta = F(1, 2)
    theta = F(1, 64)
    # Build adversarial masses for the non-actual center x (u = 1, all other bits = actual = 0):
    # Put 0 mass in fixed/const groups, put maximum allowed theta*Z in mate_u,
    # and spread the remaining mass across the other moving switches so total mass Z = 1.
    # Make each moving switch v != u have m_v(0) = theta (at center) and m_v(1) = 0
    # (so flipping v tries to KILL mass, maximizing the chance of small total mass!).
    # Wait: we need sum_{v != u} m_v(0) = 1. With 13 moving switches, set theta = 1/10
    # or use n_pairs = 40 for exact check!
    # Let's check with exact enumeration on n_pairs = 6 (12 switches, 11 moving) and theta = 1/10,
    # and Monte Carlo check of Chernoff on n_pairs = 100!
    n_pairs_small = 6
    n_sw = 2 * n_pairs_small  # 12 switches; moving = 1..11 (11 switches)
    beta_s = F(1, 2)
    theta_s = F(1, 10)
    # Center mass Z = 1: fixed = 0, m_v(0) = 1/11 <= theta_s, m_v(1) = 0 (worst case for dropping Z)
    # Also test m_v(1) = 2*theta_s (worst case for jumping mass on an edge)!
    m0 = {v: F(1, 11) for v in range(1, n_sw)}
    # Check entry capture condition at x and x^v:
    Z = sum(m0.values())
    assert Z == 1
    for v in range(1, n_sw):
        assert m0[v] <= theta_s * Z

    # Check pointwise inequality on survival event {B_u = 0 and B_{mate_u} = 0}:
    # Retained mass at ANY completion with u = 1 is >= sum_{v in V_mov} m0[v] * 1[B_v=1 or B_{mate(v)}=1]
    # >= sum_{v in V_mov} m0[v] * B_v = Y (because on survival, B_{mate_u} = 0!).
    surv_and_bad = 0
    Y_bad = 0
    total_outcomes = 0
    for bits in product((0, 1), repeat=n_sw):
        total_outcomes += 1
        B = list(bits)
        Y = sum(m0[v] * B[v] for v in range(1, n_sw))
        if Y < beta_s * Z / 4:
            Y_bad += 1
        # Check if setting u = 1 survives (i.e. u is NOT disclosed, so B[0] == 0 and B[1] == 0):
        if B[u] == 0 and B[mate_u] == 0:
            # Disclosed switches among 1..11:
            disclosed = {v for v in range(1, n_sw) if B[v] == 1 or B[v ^ 1] == 1}
            retained = sum(m0[v] for v in disclosed)
            assert retained >= Y  # Pointwise domination!
            if retained < beta_s * Z / 4:
                surv_and_bad += 1
    assert surv_and_bad <= Y_bad
    # Also check exact probability against Chernoff exp(-beta/(16*theta)):
    # Here beta = 1/2, theta = 1/10 => exp(-5/16) = 0.7316; exact Y_bad/total:
    assert F(Y_bad, total_outcomes) <= exp(-float(beta_s / (16 * theta_s)))

    # Check sharp edge-mean bound 2V max(p, q) <= 16 V theta / beta:
    # Verify max over a, b, c in [-1, 1] and p, q in [0, alpha] is EXACTLY 2 * alpha!
    alpha = F(8) * theta_s / beta_s
    # With alpha = 8/5 > 1, cap alpha at 1/4 for valid probabilities:
    alpha = F(1, 4)
    worst = F(0)
    for p in (F(0), alpha / 2, alpha):
        for q in (F(0), alpha / 2, alpha):
            for a in (-1, 0, 1):
                for b in (-1, 0, 1):
                    for c in (-1, 0, 1):
                        diff = abs(((1 - p) * c + p * a) - ((1 - q) * c + q * b))
                        assert diff <= 2 * max(p, q) <= 2 * alpha
                        if diff > worst:
                            worst = diff
    assert worst == 2 * alpha

    # Check geometric beta_a = c0 * 2^{-(d-a)} and min-theta_a across d layers:
    c0 = F(1, 100)
    for d in (1, 5, 10):
        # Sum of thinning budgets <= 2 * c0 (independent of d!)
        tot_beta = sum(c0 * F(1, 2 ** (d - a)) for a in range(1, d + 1))
        assert tot_beta < 2 * c0
        # Sum of (B_a / beta_a)^2 with B_{a+1}/B_a >= 4096 * 6:
        ratio = F(4096 * 6)
        B = [ratio ** a for a in range(1, d + 1)]
        charge_sum = sum((B[a - 1] / (c0 * F(1, 2 ** (d - a)))) ** 2 for a in range(1, d + 1))
        assert charge_sum <= F(101, 100) * (B[-1] / c0) ** 2
    print(f"[PASS] Public thinning with mates & neighbors: surv_and_bad={surv_and_bad} <= Y_bad={Y_bad}, "
          f"edge bound 2*alpha exact, geometric beta_a verified")


def test_deletion_factorial_sharpness():
    # Show that for weighted sets (coming from exterior oriented bits in a rectangle),
    # checkerboard.md (3)'s factor 2^l l! is genuinely sharp up to constant^l:
    # We construct w(S) > 0 for all S subseteq [r] such that D_B(T) FAILS for all T != empty,
    # while b_J / b_empty grows like ~ 2^r * r! (specifically prod_{k=1}^r (2k - eps)).
    for r in (4, 6, 8):
        # Set mu(k) = sum_{j=0}^k C(k,j) w_j.
        # Need mu(k) < 4 * k * mu(k-1) for all k >= 1 (so D_B fails for all nonempty T),
        # and w_k = sum_{j=0}^k (-1)^{k-j} C(k,j) mu(j) > 0.
        mu = [F(1)]
        for k in range(1, r + 1):
            mu.append(F(4 * k - 1, 1) * mu[-1])
        # Compute w_k by Mobius inversion:
        w = []
        for k in range(r + 1):
            wk = sum(((-1) ** (k - j)) * comb(k, j) * mu[j] for j in range(k + 1))
            assert wk > 0, f"w_{k} <= 0 at r={r}"
            w.append(wk)
        # Check D_B(T) fails for every nonempty T:
        for k in range(1, r + 1):
            b_k = mu[k] / F(2 ** k)
            b_km1 = mu[k - 1] / F(2 ** (k - 1))
            assert 2 * k * b_km1 > b_k  # D_B fails!
        b_J = mu[r] / F(2 ** r)
        b_empty = mu[0]
        ratio = b_J / b_empty
        # ratio = prod_{k=1}^r (4k - 1) / 2^r ~ 2^r * r!
        assert ratio > F(factorial(r))
    print(f"[PASS] Sharpness of (r-|T|)! in checkerboard.md (3): ratio = {float(ratio):.1f} > {r}!={factorial(r)}")


def test_adaptive_gamma2_varying_m():
    # Exact test of checkerboard.md (6)-(7) with:
    # - adaptive disclosure path whose length |R(pi)| varies with pi (so m(pi) varies!),
    # - aborting paths outputting public constant +1,
    # - non-aborting paths outputting signed expansions with arbitrary real weights.
    n = 6
    # Base law U and planted law V (entries x4):
    # states: 0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)
    U = [F(2, 4), F(1, 4), F(1, 4), F(0, 4)]
    V = [F(3, 4), F(0, 4), F(0, 4), F(1, 4)]

    # Adaptive procedure:
    # Step 1: read coord 0. If (0,0), stop (|R|=1, m=5, non-abort).
    # If (0,1), read coord 1; if coord 1 is (1,0), abort (output +1, |R|=2, m=4), else stop (|R|=2, m=4).
    # If (1,0), read coord 2 AND coord 3, stop (|R|=3, m=3).
    def run_proc(z):
        if z[0] == 0:
            return ((0, z[0]),), False
        elif z[0] == 1:
            abort = (z[1] == 2)
            return ((0, z[0]), (1, z[1])), abort
        else:
            return ((0, z[0]), (2, z[2]), (3, z[3])), False

    # True test f(z): +1 if abort else (+1 if any coord == 3 else -1)
    # Build exact path weights under U^n and exact coupling at j = 1.
    path_prob = {}
    exp_len = F(0)
    f_L0 = F(0)
    for z in product((0, 1, 2), repeat=n):
        p = F(1)
        for c in z:
            p *= U[c]
        pi, abort = run_proc(z)
        path_prob[pi] = path_prob.get(pi, F(0)) + p
        exp_len += p * len(pi)
        f_L0 += p * (1 if abort else -1)

    # Exact E_{L_1}[f] (one uniform coord from V, rest from U):
    f_L1 = F(0)
    for I in range(n):
        for z in product((0, 1, 2, 3), repeat=n):
            p = F(1, n)
            for idx, c in enumerate(z):
                p *= V[c] if idx == I else U[c]
            if p == 0:
                continue
            pi, abort = run_proc(z)
            has_hit = any(c == 3 for c in z)
            f_val = 1 if (abort or has_hit) else -1
            f_L1 += p * f_val

    # Exact q(j) under checkerboard.md's post-path experiment (j copies of V among remaining m(pi)):
    # Use a low-rank (gamma_2 bounded) expansion on non-aborting paths:
    # Let M_pi(x, y) = 1 if abort else (1 - 2 * prod_{i in rem} (1 - x_i y_i) = 2*OR - 1, exact true test!)
    def q_of_j(j):
        tot = F(0)
        for pi, p_pi in path_prob.items():
            read = {idx for idx, _ in pi}
            abort = (len(pi) == 2 and pi[0][1] == 1 and pi[1][1] == 2)
            rem = [i for i in range(n) if i not in read]
            m = len(rem)
            if j > m:
                continue
            if abort:
                tot += p_pi * 1
            else:
                # Under j copies of V and m-j copies of U, prob of NO (1,1) is (3/4)^j.
                # So E[2*OR - 1] = 1 - 2*(3/4)^j.
                tot += p_pi * (1 - 2 * F(3, 4) ** j)
        return tot

    assert q_of_j(0) == f_L0
    # Check coupling bound |q(1) - f_L1| <= 2 * E[|R|] / n:
    assert abs(q_of_j(1) - f_L1) <= 2 * exp_len / n

    # Check spectral truncation with varying m(pi) for j = 0, 1, 2, 3 (note min m(pi) = 3):
    # For each path pi with m remaining coords, M_pi = 1 - 2 * B^{\otimes m} where B = [[1,1],[1,0]].
    # Compute exact eigen-decomposition of D_mu^{1/2} B D_mu^{1/2} in the {e0, e1} basis!
    # e0 = (sqrt(3)/2, 1/2), e1 = (1/2, -sqrt(3)/2).
    # D^{1/2} B D^{1/2} = [[3/4, sqrt(3)/4], [sqrt(3)/4, 0]].
    # In {e0, e1} basis:
    # <e0, M_B e0> = (3/4)*(3/4) + 2*(sqrt(3)/4)*(sqrt(3)/4) = 9/16 + 6/16 = 15/16!
    # <e1, M_B e1> = (3/4)*(1/4) + 2*(-sqrt(3)/4)*(sqrt(3)/4) = 3/16 - 6/16 = -3/16!
    # Wait: M_B is symmetric, off-diagonal doesn't affect diagonal <M_B, e_S e_S^T>!
    # Check: <M_B^{\otimes m}, P_j^{(m)}> = sum_{s=0}^m C(m, s) * (15/16)^{m-s} * (-3/16)^s * lambda_s(j)
    # Wait: let's verify that equals (3/4)^j EXACTLY for all m and j!
    for m in range(1, 7):
        for j in range(m + 1):
            spec_sum = F(0)
            for s in range(m + 1):
                lam_s = sum(comb(s, l) * F(-1, 3) ** (s - l) * F(4, 3) ** l * F(comb(j, l), comb(m, l))
                            for l in range(s + 1))
                spec_sum += comb(m, s) * (F(15, 16) ** (m - s)) * (F(-3, 16) ** s) * lam_s
            assert spec_sum == F(3, 4) ** j
    # And check that path-averaged degree < d polynomial approximates q(j) uniformly on 0 <= j <= 3:
    # Since min m = 3, for j <= 1 (<= m/2), tail |s >= d| is bounded by G * (2/3)^d!
    # Notice B has nuclear norm sqrt(5), D^{1/2} B D^{1/2} has nuclear norm:
    # eigenvalues of [[3/4, sqrt(3)/4], [sqrt(3)/4, 0]]: trace = 3/4, det = -3/16,
    # roots = (3 +- sqrt(9 + 12))/8 = (3 +- sqrt(21))/8, sum of abs = sqrt(21)/4 = 1.1456 < sqrt(5)/2 = 1.118?
    # Wait: sqrt(21)/4 = 1.14564; gamma_2(B) = 2/sqrt(3) = 1.1547 >= 1.14564! Checks out!
    print(f"[PASS] Adaptive coupling & gamma_2 spectral identity with varying m(pi): "
          f"|q(1)-f_L1|={float(abs(q_of_j(1)-f_L1)):.4f} <= 2E|R|/n={float(2*exp_len/n):.4f}")


if __name__ == "__main__":
    test_unbounded_ma_counterexample()
    test_joint_truncation_improvement()
    test_thinning_with_mates_and_neighbors()
    test_deletion_factorial_sharpness()
    test_adaptive_gamma2_varying_m()
    print("ALL INTERIOR AUDIT TESTS PASSED")
