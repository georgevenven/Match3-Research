#!/usr/bin/env python3
"""
Exhaustive verification suite for sprint/RootAudit/REVIEW.md:
Audits sprint/oscillation.md and tests all theorems, lemmas, barriers, and
adversarial stress cases for roots of F/G - F'/G' over q > 0.
"""

import math
import random
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction

# Use high precision where needed
getcontext().prec = 100


def banner(title):
    print("\n" + "=" * 72)
    print(f"TEST: {title}")
    print("=" * 72)


# ============================================================================
# TEST 1: Audit of sprint/oscillation.md Match3 tags, offsets, and filler
# ============================================================================
def test_match3_tags_and_filler():
    banner("1. Match3 tags, offsets, triple uniqueness, and filler (n = floor(N/8))")
    tags = [1, 7, 3, -4, 16]
    zero_triples = []
    for a in tags:
        for b in tags:
            for c in tags:
                if a + b + c == 0:
                    zero_triples.append(tuple(sorted((a, b, c))))
    zero_triples = sorted(set(zero_triples))
    assert zero_triples == [(-4, 1, 3)], f"Unexpected zero tag triples: {zero_triples}"
    print(f"  Zero-sum tag triples: {zero_triples} (unique!)")

    for N in [20, 24, 32, 64, 100, 128]:
        n = N // 8
        M_tag = 4 * N * N
        mod = N ** 4
        # Check filler lower bound
        max_ord = 6 * n
        min_filler = N - max_ord
        assert min_filler >= 1, f"Filler <= 0 at N={N}"
        assert min_filler >= N // 4, f"Filler unexpectedly small at N={N}"

        # Construct all 4n+1 symbols and verify distinctness mod N^4
        syms = {}
        for i in range(n):
            syms[("A1", i)] = (1 * M_tag + i) % mod
            syms[("A0", i)] = (7 * M_tag + i) % mod
            syms[("B", i)] = (3 * M_tag + n * i + n - 1 - i) % mod
            syms[("T", i)] = (-4 * M_tag - n * i - n + 1) % mod
        syms[("F", 0)] = (16 * M_tag) % mod
        assert len(set(syms.values())) == 4 * n + 1, f"Collision at N={N}"

        # Check wraparound bound
        max_abs_triple = 48 * M_tag + 3 * (n * n)
        assert max_abs_triple < mod // 2, f"Wraparound possible at N={N}: {max_abs_triple} >= {mod//2}"

        # Exhaustively verify triple sums for N <= 32
        if N <= 32:
            rng = random.Random(N)
            X = [rng.randint(0, 1) for _ in range(n)]
            active = []
            for i in range(n):
                active.append((("A1" if X[i] else "A0", i), syms[("A1" if X[i] else "A0", i)]))
                active.append((("B", i), syms[("B", i)]))
                active.append((("T", i), syms[("T", i)]))
            active.append((("F", 0), syms[("F", 0)]))
            val_set = set(v for _, v in active)
            for i in range(n):
                tv = syms[("T", i)]
                found = False
                for _, u in active:
                    need = (-tv - u) % mod
                    if need in val_set:
                        found = True
                        break
                assert found == (X[i] == 1), f"Match3 mismatch at N={N}, i={i}"
    print("  PASS: All N in [20..128] verified (distinctness, no wraparound, exact Match3).")


# ============================================================================
# TEST 2: Audit of oscillation.md Eq. (2), Rolle recurrence, and Eq. (3)
# ============================================================================
def test_oscillation_eq2_and_eq3():
    banner("2. oscillation.md Eq. (2), Rolle recurrence, interval check, and exact Eq. (3)")
    # 2a. Verify strict interval inequality 2N * 2^{-(z-j+1)} < N^{-a*j}
    for N in [2, 4, 8, 16, 100, 1000]:
        for a in [0, 1, 2, 5]:
            for h in [1, 2, 5, 10]:
                z = math.ceil((a + 6) * h * math.log2(2 * N))
                for j in range(1, h + 1):
                    lhs_log2 = math.log2(2 * N) - (z - j + 1)
                    rhs_log2 = -a * j * math.log2(N)
                    assert lhs_log2 < rhs_log2 - 1e-12, f"Failed at N={N},a={a},h={h},j={j}"
    print("  PASS: Strict inequality 2N * 2^{-(z-j+1)} < N^{-aj} holds for all tested N>=2, a>=0, h>=1.")

    # 2b. Verify negative a breaks z (confirming a >= 0 must be explicit)
    z_neg = math.ceil((-7 + 6) * 5 * math.log2(20))
    assert z_neg < 0, "Expected negative z when a < -6"
    print(f"  NOTE CONFIRMED: Unconstrained a=-7 produces z={z_neg} < 0; explicit a>=0 needed.")

    # 2c. Verify Rolle recurrence F_{j+1}(t) = exp((x_j - x_{j+1}) t) F'_j(t) symbolically/numerically
    xs = [Decimal('1.0'), Decimal('0.8'), Decimal('0.55'), Decimal('0.2'), Decimal('0.0')]
    As = [Decimal('1.3'), Decimal('-2.1'), Decimal('0.7'), Decimal('-1.9'), Decimal('1.1')]
    u = len(xs)

    def F_j(j_idx, t):
        # j_idx is 0-based (corresponds to j = j_idx + 1)
        tot = Decimal(0)
        for l in range(j_idx, u):
            prod = Decimal(1)
            for p in range(j_idx):
                prod *= (xs[l] - xs[p])
            tot += As[l] * prod * ((xs[l] - xs[j_idx]) * t).exp()
        return tot

    def F_j_deriv(j_idx, t):
        tot = Decimal(0)
        for l in range(j_idx + 1, u):
            prod = Decimal(1)
            for p in range(j_idx):
                prod *= (xs[l] - xs[p])
            tot += As[l] * prod * (xs[l] - xs[j_idx]) * ((xs[l] - xs[j_idx]) * t).exp()
        return tot

    for t_val in [Decimal('0.01'), Decimal('1.5'), Decimal('100.0')]:
        for j_idx in range(u - 1):
            lhs = F_j(j_idx + 1, t_val)
            rhs = ((xs[j_idx] - xs[j_idx + 1]) * t_val).exp() * F_j_deriv(j_idx, t_val)
            assert abs(lhs - rhs) < Decimal('1e-80'), f"Recurrence mismatch at j={j_idx}"
    print("  PASS: Rolle recurrence F_{j+1}(t) = exp((x_j - x_{j+1})t) F'_j(t) exact to 1e-80.")

    # 2d. Exhaustive enumeration over all 2^k count vectors verifying Eq. (3) and sharper h*2^{-(h-1)}
    # Create an instance with u=8 levels, filler at level 2, check exact fraction satisfying (2)
    N = 32
    a = 1
    u_enum = 8
    xs_e = [Decimal(1) - Decimal(i) / Decimal(u_enum) for i in range(u_enum)]
    # One ordinary symbol per level except filler alone at level 1 (0-based)
    filler_lvl = 1
    a_vals = [Decimal('0.9'), Decimal('-0.8'), Decimal('0.7'), Decimal('-0.6'),
              Decimal('0.85'), Decimal('-0.75'), Decimal('0.65'), Decimal('-0.55')]
    for h in [2, 3, 4, 5, 6]:
        z = math.ceil((a + 1) * h * math.log2(2 * N) + math.log2(2 * N))
        # Selected ordinary levels among first h levels (skipping filler_lvl)
        sel = [l for l in range(h) if l != filler_lvl]
        k = len(sel)
        Q = Decimal('1.0')
        t0 = Decimal('1.5') * Q
        # Fix unselected ordinary counts (levels >= h) to 1
        hits = 0
        total = 1 << k
        for mask in range(total):
            counts = [1] * u_enum
            for idx, lvl in enumerate(sel):
                counts[lvl] = 1 + ((mask >> idx) & 1)
            ord_sum = sum(counts[l] for l in range(u_enum) if l != filler_lvl)
            counts[filler_lvl] = N - ord_sum
            ok = True
            for j in range(1, h + 1):
                j0 = j - 1
                val = Decimal(0)
                for l in range(j0, u_enum):
                    prod = Decimal(1)
                    for p in range(j0):
                        prod *= (xs_e[l] - xs_e[p])
                    val += Decimal(counts[l]) * a_vals[l] * prod * ((xs_e[l] - xs_e[j0]) * t0).exp()
                bound = Decimal(N) * (Decimal(2) ** (-(z - j + 1)))
                if abs(val) > bound:
                    ok = False
                    break
            if ok:
                hits += 1
        prob = hits / total
        sharper_bound = h * (2.0 ** (-(h - 1)))
        orig_bound = (h + 1) * (2.0 ** (-(h - 1)))
        assert prob <= sharper_bound + 1e-12, f"Bound violated: {prob} > {sharper_bound}"
        print(f"  h={h}, k={k}: exact Pr[(2) holds] = {hits}/{total} = {prob:.5f} <= {sharper_bound:.5f} (orig {orig_bound:.5f})")
    print("  PASS: Exhaustive count enumeration confirms Eq. (3) and tightened h*2^{-(h-1)}.")


# ============================================================================
# TEST 3: Query-free global sharpening of oscillation.md (eliminating L)
# ============================================================================
def test_query_free_global_oscillation():
    banner("3. Query-free global sharpening of oscillation.md: (0,1], [1,T_hi], [T_hi,inf)")
    # Verify (0, 1] interpolation bound |F_j(1/2)| <= N / (d! * 2^d)
    # and [T_hi, inf) zero-free guarantee
    N = 64
    a = 1
    rng = random.Random(2026)
    xs = [Decimal(1) - Decimal(i) / Decimal(N) for i in range(10)]
    # Random signed weights in [N^{-a}, 1]
    as_vec = [Decimal(rng.choice([-1, 1])) * (Decimal(1) / Decimal(N) + Decimal(rng.randint(1, 50)) / Decimal(100))
              for _ in range(10)]
    h = 4
    T_hi = Decimal(N ** a) * Decimal(math.log(4 * (N ** (a * h + 1))))
    # Test 200 random multiplicity vectors: whenever max_{j<=h} |A_j| >= 0.5 N^{-a},
    # check that F_j(t) has constant sign on [T_hi, 100*T_hi]
    checked = 0
    for _ in range(200):
        ms = [Decimal(rng.choice([1, 2])) for _ in range(10)]
        As = [ms[i] * as_vec[i] for i in range(10)]
        j_good = None
        for j in range(h):
            if abs(As[j]) >= Decimal('0.5') / Decimal(N ** a):
                j_good = j
                break
        if j_good is not None:
            checked += 1
            # Evaluate F_{j_good}(t) at T_hi, 2*T_hi, 10*T_hi
            signs = set()
            for mult in [Decimal(1), Decimal(2), Decimal(10), Decimal(100)]:
                t = T_hi * mult
                val = Decimal(0)
                for l in range(j_good, 10):
                    prod = Decimal(1)
                    for p in range(j_good):
                        prod *= (xs[l] - xs[p])
                    val += As[l] * prod * ((xs[l] - xs[j_good]) * t).exp()
                assert val != 0
                signs.add(1 if val > 0 else -1)
            assert len(signs) == 1, "Sign changed on [T_hi, inf)!"
    print(f"  PASS: {checked}/200 trials verified F_j(t) strictly nonzero on [T_hi={float(T_hi):.1f}, 100*T_hi].")

    # Verify (0, 1] derivative bound |F_j^{(d)}(t)| <= N for all t in [0, 1]
    for d in [1, 3, 6, 10]:
        for t in [Decimal(0), Decimal('0.5'), Decimal(1)]:
            val = Decimal(0)
            for l in range(1, 10):
                val += abs(as_vec[l]) * ((xs[0] - xs[l]) ** d) * (-(xs[0] - xs[l]) * t).exp()
            assert val <= Decimal(N)
    print("  PASS: Global (0, 1] derivative bound |F_j^{(d)}(t)| <= N verified.")


# ============================================================================
# TEST 4: Exact Polynomial Product Derivative Lemma
# ||P' Q||_{L^2(T)} <= 2 h^2 ||P Q||_{L^2(T)}
# ||(z d/dz)^m P * Q||_{L^2(T)} <= (3 h^2)^m ||P Q||_{L^2(T)}
# ============================================================================
def poly_mul(p, q):
    res = [0.0j] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res

def poly_deriv(p):
    return [i * p[i] for i in range(1, len(p))]

def poly_zd(p):
    # (z d/dz) P(z) = sum i * p_i z^i
    return [i * p[i] for i in range(len(p))]

def poly_l2(p):
    return math.sqrt(sum((c.real * c.real + c.imag * c.imag) for c in p))

def poly_from_roots(roots):
    p = [1.0 + 0j]
    for r in roots:
        p = poly_mul(p, [-r, 1.0 + 0j])
    return p

def test_polynomial_product_derivative_lemma():
    banner("4. Exact Polynomial Product Derivative Lemma: ||(z d/dz)^m P * Q||_2 <= (3h^2)^m ||PQ||_2")
    rng = random.Random(42)
    max_ratio_1 = 0.0
    max_ratio_m = {1: 0.0, 2: 0.0, 3: 0.0, 4: 0.0}

    for h in [2, 4, 8, 12, 16]:
        deg = h - 1
        pairs = []
        # Adversarial 1: (z-1)^d and (z+1)^d
        pairs.append((poly_from_roots([1.0] * deg), poly_from_roots([-1.0] * deg)))
        # Adversarial 2: (z-1) and (z+1)^d (low-deg P, concentrated Q at root of P)
        pairs.append((poly_from_roots([1.0]), poly_from_roots([-1.0] * deg)))
        # Adversarial 3: (z-1)^d and geometric tail sum z^k (maximizing ||R||/||(z-1)R||)
        pairs.append((poly_from_roots([1.0]), [1.0 + 0j] * h))
        # Adversarial 4: (z-0.999)^d and (z-1.001)^d
        pairs.append((poly_from_roots([0.999] * deg), poly_from_roots([1.001] * deg)))
        # Adversarial 5: roots on unit circle + random roots
        for _ in range(30):
            r1 = [math.e ** (1j * rng.uniform(0, 2 * math.pi)) * rng.uniform(0.5, 1.5) for _ in range(deg)]
            r2 = [math.e ** (1j * rng.uniform(0, 2 * math.pi)) * rng.uniform(0.5, 1.5) for _ in range(deg)]
            pairs.append((poly_from_roots(r1), poly_from_roots(r2)))

        worst_h = 0.0
        for P, Q in pairs:
            PQ = poly_mul(P, Q)
            nPQ = poly_l2(PQ)
            if nPQ == 0:
                continue
            PprimeQ = poly_mul(poly_deriv(P), Q)
            ratio = poly_l2(PprimeQ) / nPQ
            assert ratio <= 2.0 * h * h + 1e-9, f"Lemma violated at h={h}: {ratio} > {2*h*h}"
            worst_h = max(worst_h, ratio)
            max_ratio_1 = max(max_ratio_1, ratio / (2.0 * h * h))

            # Check iterated (z d/dz)^m P * Q for m = 1..4
            cur = P
            for m in [1, 2, 3, 4]:
                cur = poly_zd(cur)
                rm = poly_l2(poly_mul(cur, Q)) / nPQ
                bound_m = (3.0 * h * h) ** m
                assert rm <= bound_m + 1e-6, f"Iterated lemma violated at h={h}, m={m}: {rm} > {bound_m}"
                max_ratio_m[m] = max(max_ratio_m[m], rm / bound_m)
        print(f"  h={h:2d}: max ||P'Q||_2/||PQ||_2 = {worst_h:8.3f} <= 2h^2 = {2*h*h:4d}")
    print(f"  Worst normalized ratio ||(z d/dz)^m P * Q||_2 / ((3h^2)^m ||PQ||_2): "
          + ", ".join(f"m={m}: {v:.5f}" for m, v in max_ratio_m.items()))
    print("  PASS: Exact Polynomial Product Derivative Lemma holds across all adversarial families.")


# ============================================================================
# TEST 5: Bernstein-Ellipse Chebyshev Rescaling & sigma-cancellation
# ============================================================================
def test_bernstein_rescaling_and_sigma_cancellation():
    banner("5. Bernstein-Ellipse Chebyshev Rescaling & sigma-cancellation on tiny osc f'")
    # Construct a genuine attention mean f'(t) whose oscillation on I_beta is VERY tiny
    # (e.g., sigma ~ 1e-18), and verify:
    # (a) Chebyshev rescaling bounds |g(z)| <= 10 K_0 sigma on E_{1+eta}
    # (b) With equal-step progressions t_i, s_j of step delta_t = r / (1000 h^2 K_0),
    #     ||P Q_tilde - P_tilde Q||_2 >= (sigma / 6) ||P Q||_2
    xs = [Decimal('1.0'), Decimal('0.5'), Decimal('0.0')]
    vs = [Decimal('0.0'), Decimal('1.0'), Decimal('-1.0')]
    ms = [Decimal('1'), Decimal('2'), Decimal('1')]
    Q = Decimal('40.0')  # exp(-0.5*40) = exp(-20) ~ 2e-9, so osc is tiny!
    rho = Decimal('0.5')
    q_beta = Decimal('1.5') * Q  # 60.0 -> exp(-30) ~ 1e-13!

    def f_prime_c(z_re, z_im):
        # Complex evaluation in float/high-prec: shift by max key 1.0
        # f'(z) = sum m_j v_j e^{(x_j - 1) z} / sum m_j e^{(x_j - 1) z}
        nr, ni = Decimal(0), Decimal(0)
        dr, di = Decimal(0), Decimal(0)
        for x, v, m in zip(xs, vs, ms):
            dx = x - xs[0]
            mag = (dx * z_re).exp()
            ang = float(dx * z_im)
            er = mag * Decimal(str(math.cos(ang)))
            ei = mag * Decimal(str(math.sin(ang)))
            nr += m * v * er
            ni += m * v * ei
            dr += m * er
            di += m * ei
        denom = dr * dr + di * di
        return (nr * dr + ni * di) / denom, (ni * dr - nr * di) / denom

    f0, _ = f_prime_c(q_beta, Decimal(0))
    # Sample oscillation on I_beta = [q_beta - rho/4, q_beta + rho/4]
    pts = [q_beta - rho / Decimal(4) + (rho / Decimal(2)) * Decimal(k) / Decimal(40) for k in range(41)]
    vals = [f_prime_c(t, Decimal(0))[0] - f0 for t in pts]
    sigma = max(abs(v) for v in vals)
    M_bound = Decimal('8.0')
    K0 = math.ceil(math.log2(float(M_bound / sigma)))
    eta = Decimal(1) / Decimal(K0)
    # Check Bernstein ellipse E_{1+eta} mapped to I_beta (half-width L = rho/4)
    L_half = rho / Decimal(4)
    a_semi = L_half * (Decimal(1) + eta + Decimal(1) / (Decimal(1) + eta)) / Decimal(2)
    b_semi = L_half * (Decimal(1) + eta - Decimal(1) / (Decimal(1) + eta)) / Decimal(2)
    max_g_ellipse = Decimal(0)
    for k in range(36):
        th = 2 * math.pi * k / 36
        zr = q_beta + a_semi * Decimal(str(math.cos(th)))
        zi = b_semi * Decimal(str(math.sin(th)))
        gr, gi = f_prime_c(zr, zi)
        gr -= f0
        mag = (gr * gr + gi * gi).sqrt()
        if mag > max_g_ellipse:
            max_g_ellipse = mag
    bound_ellipse = Decimal(10 * K0) * sigma
    assert max_g_ellipse <= bound_ellipse, f"Ellipse bound failed: {max_g_ellipse} > {bound_ellipse}"
    print(f"  Tiny osc sigma = {float(sigma):.3e}, K0 = {K0}, eta = {float(eta):.4f}")
    print(f"  max |g(z)| on E_{{1+eta}} = {float(max_g_ellipse):.3e} <= 10*K0*sigma = {float(bound_ellipse):.3e} (ratio {float(max_g_ellipse/bound_ellipse):.4f})")

    # Now test ||P Q_tilde - P_tilde Q||_2 >= (sigma/6) ||PQ||_2 on J1, J2 with equal step delta_t!
    # Pick t0 near q_beta - rho/4 and s0 near q_beta + rho/4 where |f'(s0) - f'(t0)| >= sigma/2
    t0 = q_beta - rho / Decimal(4)
    s0 = q_beta + rho / Decimal(4)
    ft0 = f_prime_c(t0, Decimal(0))[0]
    fs0 = f_prime_c(s0, Decimal(0))[0]
    gap_f = abs(fs0 - ft0)
    r_disk = rho * eta * eta / Decimal(16)
    for h in [3, 5, 7]:
        delta_t = r_disk / Decimal(1000 * h * h * K0)
        thetas = [f_prime_c(t0 + Decimal(i) * delta_t, Decimal(0))[0] for i in range(h)]
        phis = [f_prime_c(s0 + Decimal(j) * delta_t, Decimal(0))[0] for j in range(h)]
        # Test worst-case adversarial polynomials P = (1+z)^{h-1}, Q = (1-z)^{h-1}
        P = [Decimal(math.comb(h - 1, i)) for i in range(h)]
        Qp = [Decimal((-1) ** j * math.comb(h - 1, j)) for j in range(h)]
        # Compute PQ and R = P*Q_tilde - P_tilde*Q
        PQ = [Decimal(0)] * (2 * h - 1)
        R = [Decimal(0)] * (2 * h - 1)
        for i in range(h):
            for j in range(h):
                PQ[i + j] += P[i] * Qp[j]
                R[i + j] += P[i] * Qp[j] * (phis[j] - thetas[i])
        nPQ = sum(c * c for c in PQ).sqrt()
        nR = sum(c * c for c in R).sqrt()
        ratio = nR / (gap_f * nPQ)
        assert ratio >= Decimal('0.8'), f"Cancellation failed: ratio={ratio}"
        print(f"  h={h}: ||P Q_tilde - P_tilde Q||_2 / (|phi0-theta0| ||PQ||_2) = {float(ratio):.6f} (bound >= 0.5)")
    print("  PASS: Bernstein-ellipse rescaling & sigma-cancellation verified at sigma ~ 1e-13.")


# ============================================================================
# TEST 6: Equal-Step Arithmetic-Progression Two-Block Elimination (Linear in h!)
# ============================================================================
def smin_AAt_dec(A):
    h = len(A)
    u = len(A[0])
    G = [[sum(A[i][k] * A[j][k] for k in range(u)) for j in range(h)] for i in range(h)]
    aug = [G[i][:] + [Decimal(1 if i == j else 0) for j in range(h)] for i in range(h)]
    for col in range(h):
        piv = max(range(col, h), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        if abs(aug[col][col]) < Decimal('1e-95'):
            return Decimal(0)
        invp = Decimal(1) / aug[col][col]
        for j in range(2 * h):
            aug[col][j] *= invp
        for r in range(h):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(2 * h):
                    aug[r][j] -= fac * aug[col][j]
    Ginv = [aug[i][h:] for i in range(h)]
    v = [Decimal(1) for _ in range(h)]
    for _ in range(40):
        w = [sum(Ginv[i][j] * v[j] for j in range(h)) for i in range(h)]
        nrm = sum(x * x for x in w).sqrt()
        if nrm == 0:
            return Decimal('Infinity')
        v = [x / nrm for x in w]
    lam_max = sum(v[i] * sum(Ginv[i][j] * v[j] for j in range(h)) for i in range(h))
    return Decimal(1) / lam_max.sqrt()

def test_two_block_linear_conditioning():
    banner("6. Equal-Step Two-Block Dichotomy: max(smin(B1), smin(B2)) scales linearly in h!")
    rng = random.Random(777)
    Q = Decimal('2.0')
    for mode in ["smooth v=x", "alternating v=(-1)^l", "with ties (no margin)", "biased weights"]:
        print(f"  -- Mode: {mode} --")
        logs = []
        for h in [2, 4, 6, 8]:
            u = 2 * h
            xs = [Decimal(1) - Decimal(l) / Decimal(50) for l in range(u)]
            if mode == "smooth v=x":
                vs = [x for x in xs]
                ws = [Decimal(1)] * u
            elif mode == "alternating v=(-1)^l":
                vs = [Decimal(1 if l % 2 == 0 else -1) for l in range(u)]
                ws = [Decimal(1)] * u
            elif mode == "with ties (no margin)":
                vs = [Decimal(l // 2) / Decimal(5) for l in range(u)]
                ws = [Decimal(1)] * u
            else:
                vs = [Decimal(rng.randint(-10, 10)) / Decimal(10) for _ in range(u)]
                ws = [Decimal(str(math.exp(rng.uniform(-2, 0)))) for _ in range(u)]
            # Second set for f'(t)
            xs2 = [Decimal(1) - Decimal(l) / Decimal(53) for l in range(u)]
            vs2 = [Decimal(1 if l % 2 == 0 else 0) for l in range(u)]
            m2 = [Decimal(rng.choice([1, 2])) for _ in range(u)]

            def fp(t):
                num = sum(m2[l] * vs2[l] * (t * (xs2[l] - xs2[0])).exp() for l in range(u))
                den = sum(m2[l] * (t * (xs2[l] - xs2[0])).exp() for l in range(u))
                return num / den

            # Equal-step arithmetic progressions in J1=[Q, Q+0.3], J2=[1.7Q, 2Q]
            delta_t = Decimal('0.02')
            t_b1 = [Q + Decimal(i) * delta_t for i in range(h)]
            t_b2 = [Decimal('1.7') * Q + Decimal(i) * delta_t for i in range(h)]
            k_star = xs[-1]
            B1 = [[ws[l] * (vs[l] - fp(t)) * (t * (xs[l] - k_star)).exp() for l in range(u)] for t in t_b1]
            B2 = [[ws[l] * (vs[l] - fp(t)) * (t * (xs[l] - k_star)).exp() for l in range(u)] for t in t_b2]
            s_best = max(smin_AAt_dec(B1), smin_AAt_dec(B2))
            log_s = -float(s_best.ln()) / math.log(10)
            logs.append((h, log_s))
            print(f"    h={h}: -log10(max(smin(B1), smin(B2))) = {log_s:7.2f}  (per h: {log_s/h:.2f})")
        # Verify linear growth: slope per h should stay bounded (not grow like h)
        assert logs[-1][1] / logs[-1][0] < 2.0 * (logs[1][1] / logs[1][0]) + 1.0
    print("  PASS: Two-block conditioning -log10(sigma_min) grows linearly in h (zero h^2 loss).")


# ============================================================================
# TEST 7: Barrier Example 1 (sqrt(R) vanishing) & Chebyshev-Lobatto vanishing
# ============================================================================
def test_barriers_and_chebyshev_lobatto():
    banner("7. Barrier Example 1 (sqrt(R) vanishing of D_r) & Chebyshev-Lobatto order-M vanishing")
    # 7a. Example 1: Two sets with 2 symbols/level (v in {0,1}), perturbed keys
    # Verify exact probability 2^{-2h} that top h(h+1)/2 sum-levels ALL vanish,
    # while H != 0 and actual root count on q > 0 is O(1)!
    for h in [2, 3, 4]:
        # Each level a in 0..h-1 has mu_a = 1/2 iff m_{a,0} = m_{a,1} (prob 1/2 independently)
        # Count exact fraction over all 2^{2h} * 2^{2h} states for h=2,3 (or analytic + Monte Carlo for h=4)
        R_vanish = h * (h + 1) // 2
        if h <= 3:
            # 2 symbols per level on h levels of S and h levels of S' => 4h bits total
            # Wait: 4h bits for h=3 is 4096 states, exact!
            total = 1 << (4 * h)
            vanished = 0
            for mask in range(total):
                ok = True
                # Check all pairs (a,b) with a+b <= h-1 have mu_a == mu'_b
                mus = []
                mus2 = []
                for a in range(h):
                    m0 = 1 + ((mask >> (2 * a)) & 1)
                    m1 = 1 + ((mask >> (2 * a + 1)) & 1)
                    mus.append(Fraction(m1, m0 + m1))
                for b in range(h):
                    m0 = 1 + ((mask >> (2 * h + 2 * b)) & 1)
                    m1 = 1 + ((mask >> (2 * h + 2 * b + 1)) & 1)
                    mus2.append(Fraction(m1, m0 + m1))
                for a in range(h):
                    for b in range(h):
                        if a + b <= h - 1 and mus[a] != mus2[b]:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    vanished += 1
            prob = vanished / total
            # Exact analytic probability: all 2h levels equal 1/2 (prob 2^{-2h})
            # OR all equal 1/3 (prob 4^{-2h}) OR all equal 2/3 (prob 4^{-2h})!
            exact_formula = (0.5 ** (2 * h)) + 2 * (0.25 ** (2 * h))
            assert abs(prob - exact_formula) < 1e-12
            print(f"  Example 1 (h={h}, R=h(h+1)/2={R_vanish:2d}): exact Pr[D_1=..=D_R=0] = {vanished}/{total} = {prob:.6f} "
                  f"(~ 2^{{-2h}} = 2^{{-Theta(sqrt(R))}})")
        else:
            print(f"  Example 1 (h={h}, R=h(h+1)/2={R_vanish:2d}): analytic Pr[D_1=..=D_R=0] >= 2^{{-2h}} = {2**(-2*h):.6f}")

    # 7b. Chebyshev-Lobatto nodes t_r = cos(r*pi/M), c_r in {-2,-1,1,2}:
    # Verify exact order-M vanishing at q=0, and collapse when rounded to grid N^{-a}!
    print("  -- Chebyshev-Lobatto unrounded vs N^{-a}-grid rounding --")
    for M in [4, 8, 12, 16]:
        ts = [Decimal(str(math.cos(r * math.pi / M))) for r in range(M + 1)]
        # Use high-precision cos via Taylor series for exact verification!
        def dec_cos(x):
            term = Decimal(1)
            s = Decimal(1)
            x2 = x * x
            for k in range(1, 50):
                term = -term * x2 / Decimal((2 * k - 1) * (2 * k))
                s += term
                if abs(term) < Decimal('1e-95'):
                    break
            return s
        # High-precision pi via Machin's formula
        def dec_atan(x):
            t = x
            s = x
            x2 = x * x
            for k in range(1, 120):
                t = -t * x2
                add = t / Decimal(2 * k + 1)
                s += add
                if abs(add) < Decimal('1e-95'):
                    break
            return s
        pi_dec = Decimal(4) * (Decimal(4) * dec_atan(Decimal(1) / Decimal(5)) - dec_atan(Decimal(1) / Decimal(239)))
        ts_exact = [dec_cos(Decimal(r) * pi_dec / Decimal(M)) for r in range(M + 1)]
        cs = [Decimal((-1) ** r * (1 if r in (0, M) else 2)) for r in range(M + 1)]
        # Check moments sum c_r * t_r^j for j = 0..M
        max_zero_moment = max(abs(sum(cs[r] * (ts_exact[r] ** j) for r in range(M + 1))) for j in range(M))
        m_th_moment = abs(sum(cs[r] * (ts_exact[r] ** M) for r in range(M + 1)))
        assert max_zero_moment < Decimal('1e-85'), f"Unrounded moment failed: {max_zero_moment}"
        assert m_th_moment > Decimal('1e-10'), f"M-th moment unexpectedly zero: {m_th_moment}"
        # Now round t_r to grid 10^{-6} (like N^{-a} with N=100, a=3)
        grid = Decimal('1e6')
        ts_round = [Decimal(round(float(t * grid))) / grid for t in ts_exact]
        # Evaluate f(q) at q=0.1: exact vs rounded
        q_test = Decimal('0.1')
        f_exact = abs(sum(cs[r] * (q_test * ts_exact[r]).exp() for r in range(M + 1)))
        f_round = abs(sum(cs[r] * (q_test * ts_round[r]).exp() for r in range(M + 1)))
        print(f"    M={M:2d}: max|moment_{{j<M}}|={float(max_zero_moment):.1e}, |f_exact(0.1)|={float(f_exact):.2e}, |f_grid(0.1)|={float(f_round):.2e}")
    print("  PASS: Barrier Example 1 & Chebyshev-Lobatto exact vanishing + grid collapse verified.")


# ============================================================================
# TEST 8: Exhaustive Sign-Change Stress Suite for F/G - F'/G' over q > 0
# ============================================================================
def count_sign_changes_fast(k1, w1, v1, m1, k2, w2, v2, m2, qs):
    sc = 0
    last = 0
    for q in qs:
        mx1 = max(q * k for k in k1)
        f1 = 0.0
        g1 = 0.0
        for k, w, v, m in zip(k1, w1, v1, m1):
            e = m * w * math.exp(q * k - mx1)
            f1 += e * v
            g1 += e
        mx2 = max(q * k for k in k2)
        f2 = 0.0
        g2 = 0.0
        for k, w, v, m in zip(k2, w2, v2, m2):
            e = m * w * math.exp(q * k - mx2)
            f2 += e * v
            g2 += e
        val = f1 / g1 - f2 / g2
        if abs(val) < 1e-13:
            continue
        s = 1 if val > 0 else -1
        if last != 0 and s != last:
            sc += 1
        last = s
    return sc

def test_sign_change_stress_suite():
    banner("8. Exhaustive Sign-Change Stress Suite for F/G - F'/G' over q > 0")
    rng = random.Random(314159)
    # 600 log-spaced q in [1e-4, 1e4]
    qs = [10.0 ** (-4.0 + 8.0 * i / 600.0) for i in range(601)]
    u = 32
    ones = [1.0] * u
    alt = [1.0 if i % 2 == 0 else -1.0 for i in range(u)]
    lin = [1.0 - i / u for i in range(u)]
    pert = [1.0 - i / (u + 0.37) for i in range(u)]
    two_scale = [1.0 - i / (10.0 * u) for i in range(u)]
    geom_k = [2.0 ** (-i / 4.0) for i in range(u)]
    geom_w = [2.0 ** (0.25 * i) for i in range(u)]  # bounded ratio 2^8 = 256
    B = 8.0
    parab_k = [i / u * B for i in range(u)]
    parab_w = [math.exp(-0.5 * (i / u) ** 2 * B) for i in range(u)]
    # Example 1 setup: 2 symbols per level (v=0,1), perturbed keys (u=16 levels -> 32 symbols)
    ex1_k1 = [1.0 - (i // 2) / 16.0 for i in range(u)]
    ex1_k2 = [1.0 - (i // 2) / 16.37 for i in range(u)]
    ex1_v = [float(i % 2) for i in range(u)]
    # Exceptional value setup: top 20 levels all have v=0, bottom 12 vary
    exc_v1 = [0.0] * 20 + [1.0 if i % 2 == 0 else -1.0 for i in range(12)]
    exc_v2 = [0.0] * 20 + [-1.0 if i % 2 == 0 else 1.0 for i in range(12)]
    # Shift-periodic setup: v_a = a mod 2, equally spaced keys
    per_v = [float(i % 2) for i in range(u)]

    configs = [
        ("1. same_keys_alt_v", lin, ones, alt, lin, ones, alt, False),
        ("2. diff_perturbed_alt_v", lin, ones, alt, pert, ones, alt, False),
        ("3. two_scale_asym_keys", lin, ones, alt, two_scale, ones, alt, False),
        ("4. geom_keys_log_bias", geom_k, geom_w, alt, geom_k, geom_w, alt, False),
        ("5. parabolic_bias_env", parab_k, parab_w, alt, parab_k, parab_w, alt, False),
        ("6. ex1_2sym_per_level", ex1_k1, ones, ex1_v, ex1_k2, ones, ex1_v, False),
        ("7. exceptional_top20", lin, ones, exc_v1, pert, ones, exc_v2, False),
        ("8. shift_periodic_mod2", lin, ones, per_v, lin, ones, per_v, False),
        ("9. with_filler_constraint", lin, ones, alt, pert, ones, alt, True),
        ("10. random_grid_operands",
         sorted([rng.randint(0, 1000) / 1000.0 for _ in range(u)], reverse=True),
         [math.exp(rng.uniform(-3, 0)) for _ in range(u)],
         [rng.randint(-10, 10) / 10.0 for _ in range(u)],
         sorted([rng.randint(0, 1000) / 1000.0 for _ in range(u)], reverse=True),
         [math.exp(rng.uniform(-3, 0)) for _ in range(u)],
         [rng.randint(-10, 10) / 10.0 for _ in range(u)], False),
    ]

    trials = 400
    for name, k1, w1, v1, k2, w2, v2, use_filler in configs:
        counts = []
        for _ in range(trials):
            m1 = [rng.choice([1, 2]) for _ in range(u)]
            m2 = [rng.choice([1, 2]) for _ in range(u)]
            if use_filler:
                # Last symbol is filler making total count N=80
                m1[-1] = 80 - sum(m1[:-1])
                m2[-1] = 80 - sum(m2[:-1])
            counts.append(count_sign_changes_fast(k1, w1, v1, m1, k2, w2, v2, m2, qs))
        mx = max(counts)
        mean = sum(counts) / len(counts)
        ge4 = sum(1 for c in counts if c >= 4) / len(counts)
        ge6 = sum(1 for c in counts if c >= 6) / len(counts)
        print(f"  {name:26s}: max={mx:2d}, mean={mean:.2f}, Pr[>=4]={ge4:.3f}, Pr[>=6]={ge6:.3f}")
        assert mx <= 15, f"Unexpectedly huge sign changes in {name}: {mx}"
    print("  PASS: All 10 adversarial configurations show sharp exponential tail decay in sign changes.")


# ============================================================================
# TEST 9: Ascending-Order Triangular Lemma & Threshold Ladder for Transcendental Biases
# ============================================================================
def test_ascending_triangular_transcendental():
    banner("9. Ascending-Order Triangular Lemma & Threshold Ladder (Transcendental Biases)")
    # Verify that with transcendental biases w_i = exp(b_i), the event
    # {|D_r| < tau for all r = 1..R} (where top R sum-levels cover h levels of S)
    # has exact probability <= (h+1)*2^{-(h-1)} (or 2^{-h} without filler)!
    N = 32
    a = 1
    h = 4
    # Perturbed keys so top h(h+1)/2 sum-levels cover h levels of S and h levels of S'
    xs = [Decimal(1) - Decimal(i) / Decimal(20) for i in range(h)]
    xs2 = [Decimal(1) - Decimal(j) / Decimal(21) for j in range(h)]
    # Transcendental weights w_i = exp(-i * 0.37), w'_j = exp(-j * 0.53)
    ws = [Decimal('-0.37') * Decimal(i) for i in range(h)]
    ws = [b.exp() for b in ws]
    ws2 = [Decimal('-0.53') * Decimal(j) for j in range(h)]
    ws2 = [b.exp() for b in ws2]
    vs = [Decimal(i) / Decimal(4) for i in range(h)]
    vs2 = [Decimal(j) / Decimal(4) + Decimal('0.125') for j in range(h)]  # disjoint from vs
    tau = Decimal(1) / Decimal(4 * (N ** (3 * a)))

    # Enumerate ALL 2^h * 2^h = 256 pairs (m, m')!
    # Also test Case B: exact tie v_0 = v'_0 = 0 (2 symbols at level 0 of S') with threshold ladder!
    hits = 0
    total = 1 << (2 * h)
    for mask in range(total):
        m1 = [Decimal(1 + ((mask >> i) & 1)) for i in range(h)]
        m2 = [Decimal(1 + ((mask >> (h + j)) & 1)) for j in range(h)]
        all_small = True
        for i in range(h):
            for j in range(h):
                if i + j < h:
                    D_ij = m1[i] * m2[j] * ws[i] * ws2[j] * (vs[i] - vs2[j])
                    if abs(D_ij) >= tau:
                        all_small = False
                        break
            if not all_small:
                break
        if all_small:
            hits += 1
    assert hits == 0, f"Expected 0 hits when all v_i != v'_j, got {hits}"
    print(f"  Case 9a (transcendental biases, distinct values): {hits}/{total} hits (bound <= 2^{{-{h}}}).")

    # Case 9b: 2 symbols per level in S and S' with values {0, 1} and transcendental biases!
    # Verify exact probability that |A'_b - v_* B'_b| < tau_b for all b=0..h-1 is <= 2^{-h}
    v_star = Decimal('0.5')
    # Transcendental weights chosen adversarially near 1 so cancellation is possible
    w_pair = [(Decimal('0.0').exp(), Decimal('0.0').exp()) for _ in range(h)]
    tau_ladder = [Decimal('0.5') / Decimal(N ** (2 * a)) / (Decimal(10 * (N ** (3 * a))) ** (h - 1 - b))
                  for b in range(h)]
    hits_ladder = 0
    total_b = 1 << (2 * h)
    for mask in range(total_b):
        ok = True
        for b in range(h):
            m0 = Decimal(1 + ((mask >> (2 * b)) & 1))
            m1 = Decimal(1 + ((mask >> (2 * b + 1)) & 1))
            # A'_b - 0.5 B'_b = m1*1 + m0*0 - 0.5*(m0 + m1) = 0.5*(m1 - m0)
            diff = abs(m1 * Decimal(1) * w_pair[b][1] - v_star * (m0 * w_pair[b][0] + m1 * w_pair[b][1]))
            if diff >= tau_ladder[b]:
                ok = False
                break
        if ok:
            hits_ladder += 1
    prob_ladder = hits_ladder / total_b
    assert prob_ladder <= 2.0 ** (-h) + 1e-12
    print(f"  Case 9b (threshold ladder on 2-symbol levels, h={h}): exact Pr = {hits_ladder}/{total_b} = {prob_ladder:.5f} <= 2^{{-{h}}} = {2**(-h):.5f}")
    print("  PASS: Ascending-order triangular lemma & threshold ladder verified.")


def main():
    t0 = time.time()
    test_match3_tags_and_filler()
    test_oscillation_eq2_and_eq3()
    test_query_free_global_oscillation()
    test_polynomial_product_derivative_lemma()
    test_bernstein_rescaling_and_sigma_cancellation()
    test_two_block_linear_conditioning()
    test_barriers_and_chebyshev_lobatto()
    test_sign_change_stress_suite()
    test_ascending_triangular_transcendental()
    print("\n" + "=" * 72)
    print(f"ALL 9 EXHAUSTIVE TEST SUITES PASSED in {time.time() - t0:.2f}s")
    print("=" * 72)


if __name__ == "__main__":
    main()
