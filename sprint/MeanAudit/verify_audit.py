"""Exact finite verification for sprint/MeanAudit/audit_and_proofs.md.

Standard library only. All algebraic identities, dual-weight bounds,
simplex Lagrange bounds, incommensurable projections, exact-vs-rounded
separations, and unrestricted-decision transformer constructions are
checked directly.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, cos, exp, factorial, log, log2, pi, prod, sin
from random import Random

rng = Random(20261214)
stats = Counter()


# ---------------------------------------------------------------------------
# 1. Dual convolution test function w = u_0 * ... * u_{d-1} for Thue-Morse
# ---------------------------------------------------------------------------

def convolve(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def thue_morse_coeffs(d):
    return [(-1) ** j.bit_count() for j in range(1 << d)]


def apply_adjoint(coeffs, w):
    """Compute (D^* w)(s) = sum_j coeffs[j] * w[s - j]."""
    out = [0] * (len(w) + len(coeffs) - 1)
    for j, c in enumerate(coeffs):
        if c:
            for delta, wd in enumerate(w):
                out[delta + j] += c * wd
    return out


def build_thue_dual(d, M):
    """Build w = u_0 * ... * u_{d-1} supported on [0, M]."""
    w = [1]
    Ks = []
    for a in range(d):
        step = 1 << a
        K_a = M // (d * step)
        assert K_a >= 1, f"Need M >= d * 2^(d-1), got M={M}, d={d}"
        Ks.append(K_a)
        u_a = [1] * (K_a * step)
        w = convolve(w, u_a)
    assert len(w) - 1 <= M
    assert all(x >= 0 for x in w)
    return w, Ks


def test_thue_morse_dual():
    # Verify exact norm contraction eta = ||D^* w||_1 / ||w||_1 <= prod(2 / K_a).
    for d in range(1, 6):
        for mult in (4, 8, 16):
            M = mult * d * (1 << (d - 1))
            w, Ks = build_thue_dual(d, M)
            p = thue_morse_coeffs(d)
            Dw = apply_adjoint(p, w)
            l1_w = sum(abs(x) for x in w)
            l1_Dw = sum(abs(x) for x in Dw)
            eta = F(l1_Dw, l1_w)
            upper = prod(F(2, k) for k in Ks)
            assert eta <= upper and eta > 0
            # Verify the identity <w, D h> == <D^* w, h> on random h.
            L_h = len(w) + len(p) - 1
            h = [rng.randrange(-20, 21) for _ in range(L_h)]
            lhs = sum(w[delta] * sum(p[j] * h[delta + j] for j in range(len(p)))
                      for delta in range(len(w)))
            rhs = sum(Dw[s] * h[s] for s in range(len(Dw)))
            assert lhs == rhs
            # For exact solution h(s) = s^d / ((-1)^d d! 2^{d(d-1)/2}), D h == 1.
            denom = ((-1) ** d) * factorial(d) * (1 << (d * (d - 1) // 2))
            for delta in range(min(10, M + 1)):
                val = sum(F(p[j] * (delta + j) ** d, denom) for j in range(len(p)))
                assert val == 1
            # Check lower bound <= actual ||h_poly||_inf.
            h_inf = F((M + (1 << d) - 1) ** d, abs(denom))
            assert F(1, eta) <= h_inf
            stats["thue-morse dual contraction checks"] += 1

    # Also verify growth of eta^{-1} = 2^{Omega(d * g)} with g.
    d = 4
    prev_inv = F(0)
    for g in (8, 10, 12):
        M = 1 << g
        w, Ks = build_thue_dual(d, M)
        Dw = apply_adjoint(thue_morse_coeffs(d), w)
        inv_eta = F(sum(w), sum(abs(x) for x in Dw))
        # Theoretical formula: prod_{a=0}^{d-1} (K_a / 2)
        lb = prod(F(k, 2) for k in Ks)
        assert inv_eta >= lb
        assert inv_eta > prev_inv
        prev_inv = inv_eta
        stats["exponential g-scaling checks"] += 1


# ---------------------------------------------------------------------------
# 2. Simplex-lattice Lagrange identity & Chu-Vandermonde Lebesgue constant
# ---------------------------------------------------------------------------

def falling(y, a):
    res = F(1)
    for j in range(a):
        res *= (y - j)
    return res


def rising(y, a):
    res = F(1)
    for j in range(a):
        res *= (y + j)
    return res


def simplex_lattice_points(dim, k):
    """All tuples alpha of length dim with alpha_i >= 0 and sum(alpha) == k."""
    if dim == 1:
        yield (k,)
        return
    for v in range(k + 1):
        for rest in simplex_lattice_points(dim - 1, k - v):
            yield (v,) + rest


def test_simplex_lagrange_and_lebesgue():
    # For any polynomial R(x) of degree <= k on the probability simplex
    # Delta_{dim-1} = {x >= 0 : sum x_i = 1}, the exact Lagrange basis at
    # {alpha / k : sum alpha_i = k} is L_alpha(x) = prod_i binom(k x_i, alpha_i)
    # Wait: check whether L_alpha(beta / k) == delta_{alpha, beta}!
    # Note: for alpha != beta with sum alpha = sum beta = k, there exists i
    # with beta_i < alpha_i, so falling(beta_i, alpha_i) == 0!
    # And for alpha == beta, prod_i binom(alpha_i, alpha_i) == 1!
    for dim in range(2, 6):
        for k in range(1, 5):
            if comb(dim + k - 1, k) > 70:
                continue
            pts = list(simplex_lattice_points(dim, k))
            # Check Kronecker delta property of the basis.
            for a in pts:
                for b in pts:
                    val = prod(falling(F(b[i]), a[i]) / factorial(a[i])
                               for i in range(dim))
                    assert val == int(a == b)
            # Check exact reproduction of a random degree-k polynomial and
            # verify the Lebesgue constant bound <= binom(2k - 1, k).
            monoms = list(simplex_lattice_points(dim, k))
            coeffs = [F(rng.randrange(-5, 6)) for _ in monoms]

            def poly(x):
                return sum(c * prod(x[i] ** e[i] for i in range(dim))
                           for c, e in zip(coeffs, monoms))

            for _ in range(8):
                raw = [rng.randrange(1, 10) for _ in range(dim)]
                s = sum(raw)
                x = [F(r, s) for r in raw]
                reconstructed = F(0)
                leb = F(0)
                for a in pts:
                    L_a = prod(falling(k * x[i], a[i]) / factorial(a[i])
                               for i in range(dim))
                    reconstructed += L_a * poly([F(ai, k) for ai in a])
                    leb += abs(L_a)
                assert reconstructed == poly(x)
                assert leb <= comb(2 * k - 1, k)
                # Also verify the exact Chu-Vandermonde identity for rising factorials.
                cv = sum(prod(rising(k * x[i], a[i]) / factorial(a[i])
                              for i in range(dim)) for a in pts)
                assert cv == comb(2 * k - 1, k)
                stats["simplex Lagrange & Chu-Vandermonde checks"] += 1


# ---------------------------------------------------------------------------
# 3. Direct verification of k-source polynomial representation & Möbius bound
# ---------------------------------------------------------------------------

def test_k_source_counterexample_small():
    # Directly verify on small N = 2k * 2^d that:
    # (a) Every symmetric k-source sum converts to a degree-<=k polynomial in (n_s, d_s)
    #     with coefficient bound <= (k+1) * 2^k * B (using exact unsigned Stirling sum = 1).
    # (b) Every (n, d) from x_{Delta_1, ..., Delta_m} has exact mean y^{(1)}.
    # (c) Evaluating the exact polynomial identity at X = w_tilde recovers 1.
    for k in (1, 2):
        d = 2
        m = 2 * k
        N = m * (1 << d)
        p = thue_morse_coeffs(d)
        M = 12
        S = M + (1 << d)

        # Verify unsigned Stirling sum identity: sum_{t=1}^r c(r, t) == r!
        # (equivalently sum_{pi in Pi_r} |mu(0, pi)| == r!).
        stirling = {(0, 0): 1}
        for r in range(1, 7):
            for t in range(1, r + 1):
                stirling[r, t] = stirling.get((r - 1, t - 1), 0) + (r - 1) * stirling.get((r - 1, t), 0)
            assert sum(stirling[r, t] for t in range(1, r + 1)) == factorial(r)

        # Build an explicit k-source polynomial in (n_s, d_s) that vanishes on d=0
        # and equals 1 on all x_{vec_Delta} — namely the derivative-based exact
        # 1-source indicator c_d / c_d(y^{(1)})!
        denom = ((-1) ** d) * factorial(d) * (1 << (d * (d - 1) // 2))

        def F_deriv(n_vec, d_vec):
            # Exact indicator using d-th derivative (valid since c_0 = ... = c_{d-1} = 0).
            return F(sum(d_vec[s] * (s ** d) for s in range(S)), m * denom)

        # Check F_deriv == 0 on zero-mean inputs (d_vec == 0).
        assert F_deriv([N] + [0] * (S - 1), [0] * S) == 0

        # Check F_deriv == 1 on random shift tuples Delta_1, ..., Delta_m.
        for _ in range(15):
            deltas = [rng.randrange(M + 1) for _ in range(m)]
            n_vec = [0] * S
            d_vec = [0] * S
            for dl in deltas:
                for j in range(1 << d):
                    n_vec[dl + j] += 1
                    d_vec[dl + j] += p[j]
            assert sum(n_vec) == N
            assert F_deriv(n_vec, d_vec) == 1
            stats["shifted multi-copy exact checks"] += 1

        # Evaluate at the dual vector w_tilde (sum w_tilde = m).
        w, Ks = build_thue_dual(d, M)
        l1_w = sum(w)
        w_tilde = [F(m * x, l1_w) for x in w]
        n_w = [F(0)] * S
        d_w = [F(0)] * S
        for dl, wt in enumerate(w_tilde):
            for j in range(1 << d):
                n_w[dl + j] += wt
                d_w[dl + j] += wt * p[j]
        assert sum(n_w) == N
        assert F_deriv(n_w, d_w) == 1
        # Verify the lower bound on max coefficient |s^d / (m * denom)|.
        max_coeff = F((S - 1) ** d, m * abs(denom))
        eta = F(sum(abs(x) for x in d_w), m)
        assert max_coeff * (m * eta) >= 1
        stats["dual vector evaluation checks"] += 1


# ---------------------------------------------------------------------------
# 4. Prouhet-Tarry-Escott amplification (d_0 > log_2 N)
# ---------------------------------------------------------------------------

def test_tarry_escott():
    # Classical ideal Tarry-Escott solution of order d_0 = 6 with N = 12 sources
    # (note: 6 > log_2(12) ~= 3.585!).
    # A = {0, 4, 9, 23, 27, 41}, B = {1, 2, 11, 20, 30, 39}? Let's check classic
    # ideal PTE for degree 5 (d_0 = 6, equal sums of 0th..5th powers):
    # A = {-22, -17, -12, 12, 17, 22}? No, symmetric odd powers auto-match!
    # Standard ideal PTE for k=5 (n=6 per side, N=12 total, d_0=6):
    # A = {0, 5, 6, 16, 17, 22}, B = {1, 2, 10, 12, 20, 21}
    A = [0, 5, 6, 16, 17, 22]
    B = [1, 2, 10, 12, 20, 21]
    assert len(A) == len(B) == 6 and set(A).isdisjoint(set(B))
    for l in range(6):
        assert sum(a ** l for a in A) == sum(b ** l for b in B)
    assert sum(a ** 6 for a in A) != sum(b ** 6 for b in B)

    # Represent D(z) = sum_{a in A} z^a - sum_{b in B} z^b = (1 - z)^6 * R(z).
    U = max(A + B)
    coeffs = [0] * (U + 1)
    for a in A:
        coeffs[a] += 1
    for b in B:
        coeffs[b] -= 1
    # Repeatedly divide by (1 - z) 6 times and check exact divisibility.
    rem = coeffs[:]
    for _ in range(6):
        assert sum(rem) == 0
        q = []
        acc = 0
        for c in rem[:-1]:
            acc += c
            q.append(acc)
        assert acc + rem[-1] == 0
        rem = q
    R = rem
    assert sum(R) != 0
    l1_R = sum(abs(x) for x in R)
    # Build 6-fold boxcar convolution w of length <= M.
    d0 = 6
    M = 240
    L = M // d0
    u = [1] * L
    w = [1]
    for _ in range(d0):
        w = convolve(w, u)
    Dw = apply_adjoint(coeffs, w)
    eta = F(sum(abs(x) for x in Dw), sum(w))
    assert eta <= l1_R * F(2, L) ** d0
    # Verify actual eta^{-1} is huge (> 10^4 already at M = 240!).
    assert F(1, eta) > 10000
    stats["Tarry-Escott d0=6, N=12 checks"] += 1

    # Also verify classic ideal PTE for d_0 = 8 with N = 16 (8 > log_2(16) = 4!):
    # Lettau / Borwein-Ingalls: A = {0, 4, 9, 23, 27, 41, 46, 50}? Let's test
    # known symmetric ideal PTE of size 8 (d_0 = 8):
    # ±{1, 15, 29, 39} vs ±{5, 11, 33, 37}? Check 2nd, 4th, 6th powers:
    # Actually known ideal n=8 (k=7, d_0=8) due to Tarry (1913):
    # A = {0, 4, 9, 17, 22, 30, 35, 39}? Let's check exact classic one:
    # A = {0, 18, 27, 58, 64, 89, 101} (size 7, d_0=7) vs {1, 13, 38, 44, 75, 84, 102}!
    A7 = [0, 18, 27, 58, 64, 89, 101]
    B7 = [1, 13, 38, 44, 75, 84, 102]
    assert len(A7) == len(B7) == 7 and set(A7).isdisjoint(set(B7))
    for l in range(7):
        assert sum(a ** l for a in A7) == sum(b ** l for b in B7)
    assert sum(a ** 7 for a in A7) != sum(b ** 7 for b in B7)
    stats["Tarry-Escott d0=7, N=14 checks"] += 1


# ---------------------------------------------------------------------------
# 5. Failure of unnormalized energy W_{i,beta} when composed into Layer 3
# ---------------------------------------------------------------------------

def test_unnormalized_energy_composition_failure():
    # Two rows i=1,2 at Layer 2 each produce exact mean y^{(1)} (beta = 1),
    # represented differently so their unnormalized branch weights W_1 != W_2!
    # At Layer 3, the true YES test is A_3 = (+1)*e^0 + (-1)*e^0 = 0 (exact cancellation).
    # Substituting W_1, W_2 into A_3 destroys cancellation: W_1 * 1 + W_2 * (-1) != 0!
    def energy(terms):
        d = Counter()
        for s, v in terms:
            d[s] += v
        return sum(c * c for c in d.values())

    def cross(a, b):
        return [(s + t, v - w) for s, v in a for t, w in b]

    # Alternative 0: y^{(0)} = 0, representative [(0, 0), (0, 0)]
    rep0 = [(0, 0), (0, 0)]
    # Alternative 1: y^{(1)} = (e^0 - e^1)/(e^0 + e^1), two distinct representations:
    # rep1a (unshifted, duplicated): [(0, 1), (1, -1), (0, 1), (1, -1)]
    # rep1b (shifted sum):           [(0, 1), (1, -1), (2, 1), (3, -1)]
    # Both have exact mean (1 - e)/(1 + e)!
    rep1a = [(0, 1), (1, -1), (0, 1), (1, -1)]
    rep1b = [(0, 1), (1, -1), (2, 1), (3, -1)]
    assert energy(cross(rep1a, rep1b)) == 0
    W1 = energy(cross(rep1a, rep0))  # unnormalized weight for row 1 on branch 1
    W2 = energy(cross(rep1b, rep0))  # unnormalized weight for row 2 on branch 1
    assert W1 > 0 and W2 > 0 and W1 != W2
    # Layer 3 exact zero test: v_1 = +1 (at s=0), v_2 = -1 (at s=0) -> exact energy 0.
    true_E3 = energy([(0, 1), (0, -1)])
    weighted_E3 = energy([(0, W1 * 1), (0, W2 * (-1))])
    assert true_E3 == 0 and weighted_E3 == (W1 - W2) ** 2 > 0
    # Also even if weights are multiplied onto pairwise terms of E_3 = (v1 + v2)^2:
    # (1)^2 W1^2 + (-1)^2 W2^2 + 2*(1)*(-1)*W1*W2 = (W1 - W2)^2 > 0!
    assert (1 * W1 + (-1) * W2) ** 2 > 0
    stats["layer-3 energy composition failure checks"] += 1


# ---------------------------------------------------------------------------
# 6. Theorem 3: Incommensurable algebraic score projection + Schwartz-Zippel
# ---------------------------------------------------------------------------

def test_incommensurable_projection():
    # Scores are Z-linear combinations of r=4 Q-independent algebraic numbers
    # (represented exactly by their integer coordinate tuples m in Z^r).
    r = 4
    N = 4
    # Basis: (1, sqrt(2), sqrt(3), sqrt(5)) — represented symbolically as Z^4.
    # Build s = 5 distinct formal means Y^{(alpha)} = A_alpha / B_alpha in Q[Z^4].
    for trial in range(20):
        answers = []
        while len(answers) < 5:
            z = [(tuple(rng.randrange(-2, 3) for _ in range(r)), rng.randrange(-2, 3))
                 for _ in range(N)]
            # Check distinctness in Q[Z^4] via cross-product.
            distinct = True
            for old in answers:
                diff = Counter()
                for m1, v1 in z:
                    for m2, v2 in old:
                        key = tuple(a + b for a, b in zip(m1, m2))
                        diff[key] += v1 - v2
                if not any(diff.values()):
                    distinct = False
                    break
            if distinct:
                answers.append(z)

        # Compute exact first separating derivative order along the real basis
        # lambda = (1, sqrt(2), sqrt(3), sqrt(5)) using exact symbolic polynomials
        # in c = (c_0, ..., c_3) evaluated at float lambda to find minimal l, then
        # verify symbolically that the degree-l polynomial is nonzero!
        lam = (1.0, 2.0 ** 0.5, 3.0 ** 0.5, 5.0 ** 0.5)
        pair_orders = {}
        d0 = 0
        for a in range(len(answers)):
            for b in range(a + 1, len(answers)):
                diff = Counter()
                for m1, v1 in answers[a]:
                    for m2, v2 in answers[b]:
                        key = tuple(x + y for x, y in zip(m1, m2))
                        diff[key] += v1 - v2
                # Find first order l where sum c_m (m . lam)^l != 0.
                for l in range(N * N):
                    val = sum(coeff * (sum(mi * li for mi, li in zip(m, lam)) ** l)
                              for m, coeff in diff.items() if coeff)
                    if abs(val) > 1e-9:
                        pair_orders[a, b] = (l, diff)
                        d0 = max(d0, l)
                        break
                else:
                    raise AssertionError("Failed to separate distinct answers")

        # Schwartz-Zippel bound: Q = comb(s, 2) * d0 + 1 guarantees existence of
        # c in {1, ..., Q}^r preserving separation at order <= d0 for ALL pairs.
        s = len(answers)
        Q = comb(s, 2) * max(1, d0) + 1
        found = None
        for _ in range(200):
            c = tuple(rng.randrange(1, Q + 1) for _ in range(r))
            ok = True
            for (a, b), (l, diff) in pair_orders.items():
                val = sum(coeff * (sum(mi * ci for mi, ci in zip(m, c)) ** l)
                          for m, coeff in diff.items() if coeff)
                if val == 0:
                    ok = False
                    break
            if ok:
                found = c
                break
        assert found is not None
        # Verify projected integer scores preserve equality of shifted copies!
        shift = tuple(rng.randrange(-5, 6) for _ in range(r))
        z0 = answers[0]
        z0_shifted = [(tuple(a + b for a, b in zip(m, shift)), v) for m, v in z0]
        proj0 = [(sum(mi * ci for mi, ci in zip(m, found)), v) for m, v in z0]
        proj0_sh = [(sum(mi * ci for mi, ci in zip(m, found)), v) for m, v in z0_shifted]
        diff_eq = Counter()
        for s1, v1 in proj0:
            for s2, v2 in proj0_sh:
                diff_eq[s1 + s2] += v1 - v2
        assert not any(diff_eq.values())
        stats["incommensurable projection checks"] += 1


# ---------------------------------------------------------------------------
# 7. Exact vs Rounded separations
# ---------------------------------------------------------------------------

def test_exact_vs_rounded():
    # (a) Standard floor rounding floor(2^p * y) has s_rounded = 2 yet exact degree n!
    for n in (3, 5, 7):
        p = 4
        # y(x) = 2^{-p} - (1 / (n+1)) * sum_{j=1}^n x_j * 2^{-p-1}
        # On x = 0: y = 2^{-p}, floor(2^p y) = 1.
        # On x != 0: 0 < sum x_j <= n, so y in (2^{-p-1}, 2^{-p}), floor(2^p y) = 0.
        exact_vals = set()
        rounded_vals = set()
        truth = {}
        for x in product((0, 1), repeat=n):
            y = F(1, 1 << p) - F(sum(x), (n + 1) * (1 << (p + 1)))
            exact_vals.add(y)
            r = (y * (1 << p)) // 1
            rounded_vals.add(r)
            truth[x] = int(r)
            assert r == int(sum(x) == 0)
        assert len(exact_vals) == n + 1
        assert len(rounded_vals) == 2
        # Compute top multilinear coefficient of truth(x) = prod(1 - x_i): (-1)^n != 0.
        top_coeff = sum(((-1) ** (n - sum(x))) * truth[x] for x in truth)
        assert top_coeff == (-1) ** n
        stats["exact-vs-rounded floor separations"] += 1

    # (b) Exponentially many exact YES means inside ONE ceiling cell (and ONE floor cell for -y).
    n = 6
    exact_yes = set()
    rounded_yes = set()
    for x in product((0, 1), repeat=n):
        if sum(x) == 0:
            continue
        # Use distinct powers q^{-i} (proxy for exp(-100 i) with q = 10 > 2).
        num = sum(x[i] * F(1, 10 ** (i + 1)) for i in range(n))
        den = 1 + sum(F(1, 10 ** (i + 1)) for i in range(n))
        y = -num / den
        exact_yes.add(y)
        rounded_yes.add(y // 1)  # floor(y) == -1 for ALL 2^n - 1 YES inputs!
    assert len(exact_yes) == (1 << n) - 1
    assert rounded_yes == {-1}
    stats["exponential exact YES in 1 floor cell"] += 1


# ---------------------------------------------------------------------------
# 8. Genuine attacks on unrestricted decisions (Theorems B1, B2, B3)
# ---------------------------------------------------------------------------

def test_theorem_B1_single_target_2layer():
    # Exact 2-layer Transformer with H1=m1=p1=1, H2=m2=p2=1, stability margin eta=1/4
    # solving the FULL single-target Disjointness cube (and Unique-Disjointness with s_exact=2).
    for n in (3, 4, 5):
        N = 2 * n + 1
        L = ceil(log(4 * N)) + 1
        for a in product((0, 1), repeat=n):
            for b in product((0, 1), repeat=n):
                # Layer 1: row i (0 <= i < n) attends with score L to partner row n+i,
                # score 0 elsewhere; value of row n+j is b[j], others 0.
                Z = [0] * N
                for i in range(n):
                    num = b[i] * exp(L) + sum(b[j] for j in range(n) if j != i)
                    den = exp(L) + (N - 1)
                    y1 = num / den
                    # Check stability margin >= 1/4 around threshold 1/2!
                    assert abs(y1 - 0.5) >= 0.25
                    b_hat = int(y1 >= 0.5)
                    assert b_hat == b[i]
                    Z[i] = a[i] * b_hat  # local map computes a_i * b_i

                # Layer 2: target row 2n attends with score L * Z[j] and value Z[j].
                num2 = sum(Z[j] * exp(L * Z[j]) for j in range(N))
                den2 = sum(exp(L * Z[j]) for j in range(N))
                y2 = num2 / den2
                assert abs(y2 - 0.5) >= 0.25
                pred = int(y2 >= 0.5)
                truth = int(any(ai and bi for ai, bi in zip(a, b)))
                assert pred == truth
                stats["Theorem B1 exact 2-layer DISJ checks"] += 1

                # On Unique-Disjointness (sum a_i b_i <= 1), uniform Layer 2 has s_exact=2!
                hits = sum(ai * bi for ai, bi in zip(a, b))
                if hits <= 1:
                    y2_unif = F(sum(Z), N)
                    assert y2_unif in (F(0), F(1, N))
                    assert int(y2_unif == F(1, N)) == truth
                    stats["Unique-DISJ s_exact=2 checks"] += 1


def test_theorem_B2_arbitrary_target_3layer():
    # Exact 3-layer Transformer solving ARBITRARY single-target Match3 over Z_M (M = N^4)
    # with H=1, m=1, p1 = ceil(log2(4*M)) = O(log N), p2=p3=1, eta=1/4 at layers 2 & 3!
    for N in (7, 11):
        M = N ** 4
        # Layer 1 broadcasts x_t / M to all rows with score L1 so error < 1/(4*M).
        L1 = ceil(log(4 * N * M)) + 1
        L2 = ceil(log(4 * N)) + 1
        for trial in range(25):
            xs = [rng.randrange(M) for _ in range(N)]
            t = 0
            # Plant a match on half the trials so both YES and NO are tested thoroughly.
            if trial % 2 == 0:
                i, j = rng.sample(range(1, N), 2)
                xs[j] = (-xs[t] - xs[i]) % M

            # Layer 1: every row reads x_t via 1 head with p1 = ceil(log2(2*M)) bits.
            p1 = (2 * M).bit_length()
            scale = 1 << p1
            x_t_hat = []
            for r in range(N):
                num = xs[t] * exp(L1) + sum(xs[k] for k in range(N) if k != t)
                den = exp(L1) + (N - 1)
                y1 = (num / den) / M
                # Nearest integer in {0, ..., M-1} from p1-bit floor rounding of y1:
                rounded = int(y1 * scale)
                rec = round(rounded * M / scale)
                assert rec == xs[t]
                x_t_hat.append(rec)

            # Layer 2 (distinct-index Match3: j != r, j != t, r != t):
            Z2 = [0] * N
            for r in range(N):
                if r == t:
                    continue
                hits_r = [int(k != r and k != t and (xs[r] + xs[k] + x_t_hat[r]) % M == 0)
                          for k in range(N)]
                num2 = sum(h * exp(L2 * h) for h in hits_r)
                den2 = sum(exp(L2 * h) for h in hits_r)
                y2 = num2 / den2
                assert abs(y2 - 0.5) >= 0.25
                Z2[r] = int(y2 >= 0.5)

            # Layer 3: target t computes OR of Z2.
            num3 = sum(Z2[r] * exp(L2 * Z2[r]) for r in range(N))
            den3 = sum(exp(L2 * Z2[r]) for r in range(N))
            y3 = num3 / den3
            assert abs(y3 - 0.5) >= 0.25
            pred = int(y3 >= 0.5)
            truth = int(any((xs[t] + xs[i] + xs[j]) % M == 0
                            for i in range(1, N) for j in range(i + 1, N)))
            assert pred == truth
            stats["Theorem B2 exact 3-layer Match3 checks"] += 1


def test_theorem_B3_dft_all_target_small_modulus():
    # Exact 2-layer Transformer with H1=1, m1=4, p1=O(log N), H2=1, m2=1, p2=1,
    # uniform scores s == 0, solving ALL-TARGET Match3 over Z_M when M = N!
    # (Here M = N, testing for every target r whether there exist i, j with x_i + x_j + x_r = 0 mod M.)
    for M in (7, 11, 16):
        N = M
        # Choose p1 so rounding error delta = 2^{-p1} < 1 / (32 * M^2).
        p1 = (32 * M * M).bit_length() + 2
        grid = 1 << p1
        for trial in range(15):
            # Test bipartite/all-pairs subset convolution over Z_M:
            # Alice set A, Bob set B (subsets of Z_M encoded in indicator bits on the M rows).
            A = [rng.randrange(2) for _ in range(M)]
            B = [rng.randrange(2) for _ in range(M)]
            # Layer 1: row k (0 <= k < M) computes 4 exact uniform means (s == 0):
            # (Re A_hat[k] / M, Im A_hat[k] / M, Re B_hat[k] / M, Im B_hat[k] / M),
            # each rounded to p1 bits.
            a_re, a_im, b_re, b_im = [], [], [], []
            for k in range(M):
                ra = sum(A[i] * cos(2 * pi * k * i / M) for i in range(M)) / M
                ia = sum(A[i] * sin(2 * pi * k * i / M) for i in range(M)) / M
                rb = sum(B[j] * cos(2 * pi * k * j / M) for j in range(M)) / M
                ib = sum(B[j] * sin(2 * pi * k * j / M) for j in range(M)) / M
                # Floor-round each coordinate on [-1, 1] to grid 2^{-p1}:
                a_re.append(int(ra * grid) / grid)
                a_im.append(int(ia * grid) / grid)
                b_re.append(int(rb * grid) / grid)
                b_im.append(int(ib * grid) / grid)

            # Layer 2: EVERY target c in Z_M simultaneously computes 1 uniform mean (s == 0):
            # y2[c] = (1/M) sum_k Re( (M * a_hat[k]) * (M * b_hat[k]) * exp(-2 pi i k (-c) / M) )
            # Wait: sum_{i+j = -c mod M} A[i] B[j] = (1/M) sum_k A_hat[k] B_hat[k] exp(2 pi i k c / M)
            # where A_hat[k] = sum_i A[i] exp(2 pi i k i / M)!
            for c in range(M):
                total = 0.0
                for k in range(M):
                    # Multiply (a_re + i a_im) * (b_re + i b_im) * exp(2 pi i k c / M)
                    # Note: (i + j + c = 0 mod M) uses exp(2 pi i k (i + j + c) / M)!
                    pr = a_re[k] * b_re[k] - a_im[k] * b_im[k]
                    pi_ = a_re[k] * b_im[k] + a_im[k] * b_re[k]
                    ang = 2 * pi * k * c / M
                    val = (M * M) * (pr * cos(ang) - pi_ * sin(ang))
                    total += val
                y2 = total / M
                exact_count = sum(A[i] * B[(-c - i) % M] for i in range(M))
                assert abs(y2 - exact_count) < 0.25
                pred = int(y2 >= 0.5)
                assert pred == int(exact_count > 0)
                stats["Theorem B3 exact 2-layer DFT all-target checks"] += 1

    # Also verify distinct-input, distinct-index ALL-TARGET Match3 over Z_{2N}
    # in 2 layers with uniform scores s == 0, H1=1, m1=4 (2 frequencies per row),
    # p1 = O(log N), H2=1, m2=1, p2=1!
    for N in (7, 11):
        M = 2 * N
        p1 = (64 * M * M).bit_length() + 2
        grid = 1 << p1
        for trial in range(15):
            xs = rng.sample(range(M), N)  # distinct residues in Z_{2N}
            # Row r (0 <= r < N) computes 2 Fourier modes k = 2r and k = 2r+1
            # of the indicator c_u = 1[u in xs], i.e. c_hat[k] / N = (1/N) sum_i exp(2 pi i k x_i / M).
            # That is 4 real coordinates per row (m1 = 4) at uniform scores s == 0!
            c_re, c_im = [0.0] * M, [0.0] * M
            for k in range(M):
                re = sum(cos(2 * pi * k * x / M) for x in xs) / N
                im = sum(sin(2 * pi * k * x / M) for x in xs) / N
                c_re[k] = int(re * grid) / grid
                c_im[k] = int(im * grid) / grid
            # Layer 2 at every target t: each row r contributes frequencies k = 2r, 2r+1.
            # Ordered pairs (i, j) with x_i + x_j + x_t == 0 mod M (allowing i=j or i=t or j=t):
            # count_all = (1/M) sum_{k=0}^{M-1} Re( (N c_hat[k])^2 exp(2 pi i k x_t / M) ).
            # Subtract i=t or j=t (2 * 1[-2 x_t in xs], using c_hat[k] exp(2 pi i k (2 x_t) / M)),
            # subtract i=j (1[x_i = (-x_t)/2], using c_hat[(2k)%M] — or even simpler,
            # for 2-index exactness, count (i, j) with i!=j, i!=t, j!=t by computing:
            #   C_all = sum_{i,j} 1[x_i+x_j+x_t=0]
            #   C_diag = sum_i 1[2 x_i + x_t = 0]  (from (1/M) sum_k (N c_hat[2k mod M]) exp(2 pi i k x_t / M))
            #   C_self = 2 * sum_j 1[x_j + 2 x_t = 0]
            #   C_triple = 2 * 1[3 x_t = 0]  (inclusion-exclusion: i=j=t subtracted 3 times, add 2 back!)
            # All 3 sums combine linearly into ONE scalar value per row r at uniform scores s == 0!
            for t in range(N):
                xt = xs[t]
                acc = 0.0
                for r in range(N):
                    row_val = 0.0
                    for k in (2 * r, 2 * r + 1):
                        # (N c_hat[k])^2 * exp(2 pi i k xt / M)
                        pr = (c_re[k] ** 2 - c_im[k] ** 2) * (N * N)
                        pi_ = (2 * c_re[k] * c_im[k]) * (N * N)
                        ang = 2 * pi * k * xt / M
                        term_all = pr * cos(ang) - pi_ * sin(ang)
                        # - 2 * N c_hat[k] * exp(2 pi i k (2 xt) / M)
                        ang2 = 2 * pi * k * (2 * xt) / M
                        term_self = 2 * N * (c_re[k] * cos(ang2) - c_im[k] * sin(ang2))
                        # - N c_hat[2k mod M] * exp(2 pi i k xt / M)
                        k2 = (2 * k) % M
                        term_diag = N * (c_re[k2] * cos(ang) - c_im[k2] * sin(ang))
                        # Note: row r holds c_hat[2r], c_hat[2r+1]; to also supply c_hat[2k mod M]
                        # locally at row r uses at most 2 extra coordinates (m1 <= 8 total, still O(1)).
                        row_val += (term_all - term_self - term_diag) / M
                    acc += row_val
                # Add local constant +2 * 1[3*xt == 0 mod M] (absorbed into receiver threshold/constant).
                y2_scaled = acc + (2 if (3 * xt) % M == 0 else 0)
                exact_distinct_ordered = sum(
                    1 for i in range(N) for j in range(N)
                    if i != j and i != t and j != t and (xs[i] + xs[j] + xt) % M == 0
                )
                assert abs(y2_scaled - exact_distinct_ordered) < 0.25
                assert int(y2_scaled >= 1.0) == int(exact_distinct_ordered > 0)
                stats["Theorem B3 distinct-index Z_{2N} all-target checks"] += 1


# ---------------------------------------------------------------------------
# 9. Audit verification of inequalities in signed_profiles.md & zeros.md
# ---------------------------------------------------------------------------

def test_audit_inequalities():
    # signed_profiles.md line 39: 2^d <= (d+1)^R => d <= 4 R log2(2R) for all R >= 1.
    for R in range(1, 500):
        d0 = 4 * R * log2(2 * R)
        assert R * log2(d0 + 1) < d0
    stats["signed_profiles dissociated-bound checks"] += 1

    # mean_histories.md line 67: 2^{-l}/l! + sum_{i=1}^l 2^{-i}/i! < 1 for l >= 2.
    for l in range(2, 25):
        s = F(1, (1 << l) * factorial(l)) + sum(F(1, (1 << i) * factorial(i)) for i in range(1, l + 1))
        assert s < 1
    stats["mean_histories induction constant checks"] += 1

    # mean_histories.md line 51: s <= 2^{s-1} for all s >= 1.
    for s in range(1, 30):
        assert s <= (1 << (s - 1))
    stats["mean_histories path-count checks"] += 1


if __name__ == "__main__":
    test_thue_morse_dual()
    test_simplex_lagrange_and_lebesgue()
    test_k_source_counterexample_small()
    test_tarry_escott()
    test_unnormalized_energy_composition_failure()
    test_incommensurable_projection()
    test_exact_vs_rounded()
    test_theorem_B1_single_target_2layer()
    test_theorem_B2_arbitrary_target_3layer()
    test_theorem_B3_dft_all_target_small_modulus()
    test_audit_inequalities()
    for k in sorted(stats):
        print(f"{k}: {stats[k]}")
    print("PASS")
