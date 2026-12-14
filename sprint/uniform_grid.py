"""Exact and high-precision finite tests for sprint/uniform_grid.md.
Standalone Python 3.10+, standard library only, deterministic.
"""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, isqrt, log
from random import Random

stats = Counter()
rng = Random(20261214)


# ---------- Exact polynomial and integer linear algebra helpers ----------

def poly_trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    res[i + j] += x * y
    return poly_trim(res)


def poly_divmod_monic(a, b):
    """Exact polynomial division of a by monic b over Z."""
    assert b[-1] == 1
    rem = list(a)
    db = len(b) - 1
    if len(rem) - 1 < db:
        return [0], poly_trim(rem)
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i]
        if c:
            q[i - db] = c
            for j in range(db + 1):
                rem[i - db + j] -= c * b[j]
    return poly_trim(q), poly_trim(rem)


def bareiss_det(mat):
    """Exact integer determinant via fraction-free Bareiss elimination."""
    n = len(mat)
    if n == 0:
        return 1
    a = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        piv = next((r for r in range(k, n) if a[r][k] != 0), None)
        if piv is None:
            return 0
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            sign = -sign
        pk = a[k][k]
        for i in range(k + 1, n):
            aik = a[i][k]
            for j in range(k + 1, n):
                num = a[i][j] * pk - aik * a[k][j]
                assert num % prev == 0
                a[i][j] = num // prev
            a[i][k] = 0
        prev = pk
    return sign * a[n - 1][n - 1]


def cyclotomic_norm(poly, p):
    """Exact norm N_{Q(zeta_p)/Q}(poly(zeta_p)) = prod_{v=1}^{p-1} poly(zeta_p^v)."""
    phi = [1] * p
    _, r = poly_divmod_monic(poly, phi)
    if r == [0]:
        return 0
    deg = p - 1
    r = r + [0] * (deg - len(r))
    # Columns are X^k * r(X) mod Phi_p(X) in basis 1, X, ..., X^{p-2}.
    mat = [[0] * deg for _ in range(deg)]
    cur = list(r)
    for col in range(deg):
        for row in range(deg):
            mat[row][col] = cur[row]
        top = cur[-1]
        cur = [0] + cur[:-1]
        if top:
            # X^{p-1} = -(1 + X + ... + X^{p-2}) mod Phi_p(X).
            for row in range(deg):
                cur[row] -= top
    return bareiss_det(mat)


def multiplicity_at_one(poly):
    """Exact multiplicity m of (X - 1) in nonzero Z[X] polynomial, and quotient."""
    q = poly_trim(poly)
    assert any(q)
    m = 0
    while True:
        quo, rem = poly_divmod_monic(q, [-1, 1])
        if rem != [0]:
            return m, q
        q = quo
        m += 1


def primes_up_to(limit):
    sieve = [True] * (limit + 1)
    sieve[0:2] = [False, False]
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i, ok in enumerate(sieve) if ok]


def prod_dec(it):
    out = Decimal(1)
    for x in it:
        out *= x
    return out


# ---------- 1. Sharp polynomial multiplicity bounds (Section 1) ----------

def test_cyclotomic_multiplicity():
    primes = primes_up_to(60)
    # 1a. Exact tightness family P_m(X) = prod_{k=1}^m (X^k - 1):
    # deg = m(m+1)/2 (so m = floor(sqrt(2U))), tiny L1 norm via pentagonal
    # cancellation, Phi_p | P_m for all p <= m, and |N(P_m(zeta_p))| == p^m
    # with EXACT equality at every odd prime p > m (cyclotomic unit norm).
    p_poly = [1]
    for m in range(1, 15):
        fac = [-1] + [0] * (m - 1) + [1]
        p_poly = poly_mul(p_poly, fac)
        deg = len(p_poly) - 1
        assert deg == m * (m + 1) // 2
        mult, q_poly = multiplicity_at_one(p_poly)
        assert mult == m
        l1 = sum(abs(c) for c in p_poly)
        for p in primes:
            if p <= m:
                assert cyclotomic_norm(p_poly, p) == 0
                stats["cyclotomic vanishing primes"] += 1
            elif p <= 23:
                norm_val = cyclotomic_norm(p_poly, p)
                norm_q = cyclotomic_norm(q_poly, p)
                assert abs(norm_q) == 1
                assert abs(norm_val) == p ** m
                assert p ** m <= abs(norm_val) <= l1 ** (p - 1)
                assert m <= (p - 1) * log(l1) / log(p) + 1e-12
                stats["cyclotomic unit tightness checks"] += 1
    assert sum(abs(c) for c in p_poly) == 104 and len(p_poly) - 1 == 105

    # 1b. {-1, 0, 1} Prouhet-Tarry-Escott witness: m = 6, deg = 22, L1 = 12,
    # giving m > sqrt(deg) with unit coefficients!
    pte_pos = (0, 5, 6, 16, 17, 22)
    pte_neg = (1, 2, 10, 12, 20, 21)
    pte = [0] * 23
    for i in pte_pos:
        pte[i] = 1
    for i in pte_neg:
        pte[i] = -1
    assert all(c in (-1, 0, 1) for c in pte) and sum(abs(c) for c in pte) == 12
    mult_pte, q_pte = multiplicity_at_one(pte)
    assert mult_pte == 6 and mult_pte ** 2 > len(pte) - 1
    # Check first non-dividing prime gives p^m | N and p^m <= |N| <= L1^{p-1}.
    hit_p = None
    for p in primes:
        nv = cyclotomic_norm(pte, p)
        if nv != 0:
            assert nv % (p ** mult_pte) == 0
            assert abs(nv) == p ** mult_pte * abs(cyclotomic_norm(q_pte, p))
            assert p ** mult_pte <= abs(nv) <= 12 ** (p - 1)
            hit_p = p
            break
    assert hit_p == 11 and abs(cyclotomic_norm(pte, 11)) == 11 ** 6
    stats["sharp PTE witnesses"] += 1

    # 1c. Thue-Morse polynomials T_m(X) = prod_{j=0}^{m-1} (1 - X^{2^j}): all coeffs +-1.
    tm = [1]
    for m in range(1, 6):
        fac = [1] + [0] * ((1 << (m - 1)) - 1) + [-1]
        tm = poly_mul(tm, fac)
        assert all(abs(c) == 1 for c in tm)
        mult_tm, _ = multiplicity_at_one(tm)
        assert mult_tm == m
        if m >= 2:
            assert cyclotomic_norm(tm, 2) == 0
        else:
            assert abs(cyclotomic_norm(tm, 2)) == 2
        nv3 = cyclotomic_norm(tm, 3)
        assert abs(nv3) == 3 ** m and 3 ** m <= len(tm) ** 2
        stats["Thue-Morse norm checks"] += 1

    # 1d. Random polynomials forced divisible by (X-1)^m * prod_{p in S} Phi_p(X).
    for trial in range(25):
        m = rng.randint(2, 6)
        skip = rng.sample([2, 3, 5, 7], rng.randint(1, 3))
        poly = [1]
        for _ in range(m):
            poly = poly_mul(poly, [-1, 1])
        for p in skip:
            poly = poly_mul(poly, [1] * p)
        extra = [rng.randint(-3, 3) for _ in range(rng.randint(2, 5))]
        if not any(extra):
            extra[0] = 1
        poly = poly_mul(poly, extra)
        mult_r, q_r = multiplicity_at_one(poly)
        l1 = sum(abs(c) for c in poly)
        # Prime-sum pigeonhole: some prime with sum_{q<=p}(q-1) > deg must work.
        deg = len(poly) - 1
        found = False
        psum = 0
        for p in primes:
            psum += p - 1
            nv = cyclotomic_norm(poly, p)
            if nv != 0:
                assert nv % (p ** mult_r) == 0
                assert p ** mult_r <= abs(nv) <= l1 ** (p - 1)
                found = True
                break
            if psum > deg:
                break
        assert found
        stats["random cyclotomic norm checks"] += 1

    # 1e. Central binomial prime-counting and sum_{p<=X0} (p-1) bound (Section 1).
    all_p = primes_up_to(600)
    for u in (10, 25, 50, 100, 200):
        cb = comb(2 * u, u)
        assert cb * (2 * u + 1) >= 4 ** u
        ps = [p for p in all_p if p <= 2 * u]
        for p in ps:
            # Legendre valuation of comb(2u, u) is <= floor(log_p(2u)).
            val = 0
            pk = p
            while pk <= 2 * u:
                val += (2 * u) // pk - 2 * (u // pk)
                pk *= p
            assert p ** val <= 2 * u
        assert len(ps) >= log(4 ** u / (2 * u + 1)) / log(2 * u)
        assert sum(p - 1 for p in ps) >= len(ps) * (len(ps) + 1) // 2
        stats["central binomial prime bounds"] += 1


# ---------- 2. Removing P(t, y_*) factors & constant-frequency p_0 (Sec 2 & 4) ----------

def bivar_mul(f, g):
    h = defaultdict(int)
    for (i1, j1), c1 in f.items():
        for (i2, j2), c2 in g.items():
            h[i1 + i2, j1 + j2] += c1 * c2
    return {k: v for k, v in h.items() if v}


def bivar_eval(P, t, y):
    return sum((F(c) * (t ** i) * (y ** j) for (i, j), c in P.items()), F(0))


def bivar_eval_y(P, y_star):
    """Univariate polynomial in t: P(t, y_star) as dict {deg_t: Fraction}."""
    out = defaultdict(F)
    for (i, j), c in P.items():
        out[i] += F(c) * (y_star ** j)
    return {k: v for k, v in out.items() if v}


def deflate_y_factor(P, y_star):
    """Divide out maximal power of (q*y - p) from P in Z[t, y] (Gauss's lemma)."""
    p, q = y_star.numerator, y_star.denominator
    cur = dict(P)
    removed = 0
    while cur and not bivar_eval_y(cur, y_star):
        # Exact division of cur by (q*y - p) in Z[t][y].
        by_t = defaultdict(dict)
        for (i, j), c in cur.items():
            by_t[i][j] = c
        nxt = {}
        for i, row in by_t.items():
            dj = max(row)
            rem = [row.get(j, 0) for j in range(dj + 1)]
            for j in range(dj, 0, -1):
                c = rem[j]
                if c:
                    assert c % q == 0
                    coef = c // q
                    nxt[i, j - 1] = coef
                    rem[j - 1] += coef * p
            assert rem[0] == 0
        cur = {k: v for k, v in nxt.items() if v}
        removed += 1
    return cur, removed


def expand_G_exp_poly(P, Z_poly, T_poly):
    """Expand G(t) = Z(X)^d P(t, T(X)/Z(X)) as {(dist_j, deg_t): Fraction}."""
    d = max((j for _, j in P), default=0)

    def xmul(a, b):
        out = defaultdict(F)
        for (e1, t1), c1 in a.items():
            for (e2, t2), c2 in b.items():
                out[e1 + e2, t1 + t2] += c1 * c2
        return {k: v for k, v in out.items() if v}

    Z_e = {(j, 0): c for j, c in Z_poly.items() if c}
    T_e = {(j, 0): c for j, c in T_poly.items() if c}
    G = defaultdict(F)
    for (ti, yj), coef in P.items():
        term = {(0, ti): F(coef)}
        for k in range(d):
            term = xmul(term, T_e if k < yj else Z_e)
        for key, val in term.items():
            G[key] += val
    return {k: v for k, v in G.items() if v}


def test_remove_y_star_factors():
    # Test multiple multiplicities r in {1, 2, 3}, rational y_inf, and deg_y(P_hat) == 0.
    for trial in range(20):
        pmax = rng.choice((4, 6, 9, 12))
        Z_poly = {0: F(rng.randint(1, pmax), pmax)}
        T_poly = {0: F(rng.randint(-pmax, pmax), pmax)}
        for j in (1, 2, 4, 7):
            Z_poly[j] = F(rng.randint(0, pmax), pmax)
            T_poly[j] = F(rng.randint(-pmax, pmax), pmax)
        y_inf = T_poly[0] / Z_poly[0]
        p, q = y_inf.numerator, y_inf.denominator
        r = rng.randint(1, 3)
        # Base factor Q(t, y) with Q(t, y_inf) != 0; include deg_y == 0 edge case.
        if trial == 0:
            base = {(0, 0): 3, (1, 0): -2, (2, 0): 1}
        else:
            dt = rng.randint(1, 3)
            dy = rng.randint(1, 2)
            base = {(i, j): rng.randint(-3, 3)
                    for i in range(dt + 1) for j in range(dy + 1)}
            base[0, 0] = base.get((0, 0), 0) + 1
            while not bivar_eval_y(base, y_inf):
                base[0, 0] += 1
        P = dict(base)
        fac = {(0, 1): q, (0, 0): -p}
        for _ in range(r):
            P = bivar_mul(P, fac)
        P_hat, removed = deflate_y_factor(P, y_inf)
        assert removed >= r
        assert bivar_eval_y(P_hat, y_inf)
        # Exact polynomial identity P == (q*y - p)^removed * P_hat.
        rebuilt = dict(P_hat)
        for _ in range(removed):
            rebuilt = bivar_mul(rebuilt, fac)
        assert rebuilt == P
        # Equivalence on theta != y_inf.
        for t_val in (F(1), F(3, 2), F(2)):
            for theta in (y_inf - F(1, 5), y_inf + F(2, 7)):
                assert (bivar_eval(P, t_val, theta) == 0) == (bivar_eval(P_hat, t_val, theta) == 0)
        # Expand G(t) = Z^d P_hat(t, T/Z) and verify p_0(t) == A_0^d P_hat(t, y_inf).
        d_hat = max((j for _, j in P_hat), default=0)
        G = expand_G_exp_poly(P_hat, Z_poly, T_poly)
        p0_from_G = {ti: v for (ej, ti), v in G.items() if ej == 0}
        p0_formula = {ti: (Z_poly[0] ** d_hat) * v
                      for ti, v in bivar_eval_y(P_hat, y_inf).items()}
        assert p0_from_G == p0_formula and p0_from_G
        # Common denominator bound: pmax^d_hat * p_0(t) in Z[t].
        for c in p0_from_G.values():
            assert (c * (pmax ** d_hat)).denominator == 1
        stats["y_inf factor deflations"] += 1

    # Adversarial witness search: force p_0(t) to vanish at s consecutive integers
    # R0, ..., R0 + s - 1; the (s+1)-th integer R0 + s MUST be nonzero and >= pmax^-d.
    s = 4
    R0 = 20
    # Build univariate prod_{k=0}^{s-1} (t - (R0 + k)).
    poly_t = [1]
    for k in range(s):
        poly_t = poly_mul(poly_t, [-(R0 + k), 1])
    P_adv = {(i, 0): c for i, c in enumerate(poly_t) if c}
    P_adv[0, 1] = 3  # Add a y-term vanishing at y_inf = 0 so p_0(t) = A_0 * poly_t(t).
    Z_adv = {0: F(1, 5), 3: F(2, 5)}
    T_adv = {0: F(0), 3: F(1, 5)}
    G_adv = expand_G_exp_poly(P_adv, Z_adv, T_adv)
    p0_adv = {ti: v for (ej, ti), v in G_adv.items() if ej == 0}
    vals = [sum(c * (F(R) ** ti) for ti, c in p0_adv.items()) for R in range(R0, R0 + s + 1)]
    assert vals[:s] == [0] * s and abs(vals[s]) >= F(1, 5)
    stats["adversarial consecutive-root witnesses"] += 1


# ---------- 3. Large dyadic scales + Blaschke interpolation + long zero block (Sec 4) ----------

def test_large_scales_and_long_zero_block():
    with localcontext() as ctx:
        ctx.prec = 260
        # 3a. Verify |b_i(R)| = (R - t_i)/(R + t_i) <= exp(-1/R) for t_i in [1,2], R >= 4,
        # and |t^r / (1+t)^s| <= 1 on Re(t) >= 0.
        for R in (Decimal(4), Decimal(10), Decimal(40), Decimal(200)):
            for k in range(11):
                ti = Decimal(1) + Decimal(k) / 10
                bi = (R - ti) / (R + ti)
                assert Decimal(0) < bi <= (-Decimal(1) / R).exp()
        for re_t in (Decimal(0), Decimal("0.5"), Decimal(2), Decimal(15)):
            for im_t in (Decimal(-20), Decimal(-1), Decimal(0), Decimal(7)):
                mod_1pt_sq = (1 + re_t) ** 2 + im_t ** 2
                mod_t_sq = re_t ** 2 + im_t ** 2
                assert mod_1pt_sq >= max(Decimal(1), mod_t_sq)
        stats["half-plane elementary bounds"] += 1

        # 3b. Long zero leading block for exceptional cut y_inf at large scale Q:
        # U = 400, j_* = 280, Q in {4, 16}, so Q*j_* up to 4480 (unshifted S ~ e^{-4480}).
        for Q_int, j_star in ((4, 280), (16, 280)):
            Q = Decimal(Q_int)
            # S(X) = sum_{j>=j_star} c_j X^j, c_{j_star} = 1/3, tail at j_star + {1, 3, 17, 120}.
            shifted_terms = [(0, Decimal(1) / 3), (1, Decimal(-7) / 5),
                             (3, Decimal(11) / 7), (17, Decimal(-2)), (120, Decimal(3) / 4)]
            c_jstar = shifted_terms[0][1]
            H_norm = sum(abs(c) for _, c in shifted_terms)

            def H_fn(t):
                return sum(c * (-Q * r * t).exp() for r, c in shifted_terms)

            # Check unshifted S(e^{-Qt}) is astronomically tiny while shifted H(t) is O(1).
            unshifted_at_1 = (-Q * j_star).exp() * H_fn(Decimal(1))
            assert abs(unshifted_at_1) < Decimal(-1000).exp()
            assert abs(H_fn(Decimal(1))) > Decimal("1e-2")

            # Blaschke interpolation on u separated nodes in [1, 2] at real witness R.
            R = Decimal(20)
            tail_R = sum(abs(c) * (-Q * r * R).exp() for r, c in shifted_terms[1:])
            assert tail_R < abs(c_jstar) / 2
            assert abs(H_fn(R)) >= abs(c_jstar) / 2
            for u in (12, 24, 40):
                nodes = [Decimal(1) + Decimal(i) / u for i in range(u)]
                vals = [H_fn(t) for t in nodes]

                def b_fac(z, ti):
                    return (z - ti) / (z + ti)

                # Evaluate exact Blaschke interpolant I(z) at R and at nodes.
                I_R = Decimal(0)
                I_sup = Decimal(0)
                for i, ti in enumerate(nodes):
                    denom = prod_dec(b_fac(ti, tj) for j, tj in enumerate(nodes) if j != i)
                    num_R = prod_dec(b_fac(R, tj) for j, tj in enumerate(nodes) if j != i)
                    I_R += vals[i] * (num_R / denom)
                    I_sup += abs(vals[i]) / abs(denom)
                prod_bR = prod_dec(b_fac(R, ti) for ti in nodes)
                assert prod_bR <= (-Decimal(u) / R).exp()
                # Exact Schwarz-Blaschke bound: |H(R) - I(R)| <= (||H|| + ||I||) * prod b_i(R).
                assert abs(H_fn(R) - I_R) <= (H_norm + I_sup) * prod_bR
                assert abs(H_fn(R) - I_R) <= (H_norm + I_sup) * (-Decimal(u) / R).exp()
                stats["Blaschke long-block interpolation checks"] += 1

            # Contradiction check: if u = 200 nodes had |H(t_i)| <= e^{-L} with L = 4000,
            # the RHS of Eq. (80-81) is strictly smaller than |H(R)|!
            u_big = 200
            L_big = Decimal(4000)
            nodes_big = [Decimal(1) + Decimal(i) / u_big for i in range(u_big)]
            # Worst-case ||I||_infty <= u * e^{-L} * max_i prod_{j!=i} (t_i + t_j)/|t_i - t_j|.
            # With spacing >= 1/u_big and t_i+t_j <= 4, factor <= (4*u_big)^u_big / (u_big/2)!^2
            # Use exact product at worst index i = u_big // 2.
            mid = u_big // 2
            lag_max = prod_dec((nodes_big[mid] + tj) / abs(nodes_big[mid] - tj)
                               for j, tj in enumerate(nodes_big) if j != mid)
            I_bound = Decimal(u_big) * (-L_big).exp() * lag_max
            rhs = I_bound + (H_norm + I_bound) * (-Decimal(u_big) / R).exp()
            assert rhs < abs(H_fn(R))
            stats["Blaschke contradiction checks"] += 1

        # 3c. Ordinary large-scale H(t) = G(t)/(1+t)^s with theta != y_inf (Q = 2).
        # Z(X) = 1 + (1/2)X + (1/4)X^5, T(X) = 2 - X + 3 X^5 => y_inf = 2.
        # P(t, y) = (t - 2) + (y - 1)^2, so P(t, y_inf) = t - 1 != 0, d = 2, s = 1.
        Q = Decimal(2)
        Z_fn = lambda t: Decimal(1) + Decimal("0.5") * (-Q * t).exp() + Decimal("0.25") * (-5 * Q * t).exp()
        T_fn = lambda t: Decimal(2) - (-Q * t).exp() + Decimal(3) * (-5 * Q * t).exp()
        G_fn = lambda t: (t - 2) * Z_fn(t) ** 2 + (T_fn(t) - Z_fn(t)) ** 2
        H_ord = lambda t: G_fn(t) / (1 + t)
        # Upper bound on Re(t) >= 0: ||Z||_1 = 7/4, ||T||_1 = 6, ||T-Z||_1 <= 7.75.
        # On Re(t)>=0, |(t-2)/(1+t)| <= (|t|+2)/|1+t| <= 3, and |1/(1+t)| <= 1.
        H_ord_sup = Decimal(3) * Decimal("1.75") ** 2 + Decimal("7.75") ** 2
        R_ord = Decimal(12)
        p0_R = (R_ord - 1) / (1 + R_ord)  # A_0^2 * P(R, 2) / (1+R) = (R-1)/(R+1)
        assert abs(H_ord(R_ord) - p0_R) < abs(p0_R) / 100
        u = 28
        nodes = [Decimal(1) + Decimal(i) / u for i in range(u)]
        vals = [H_ord(t) for t in nodes]
        I_R = Decimal(0)
        I_sup = Decimal(0)
        for i, ti in enumerate(nodes):
            denom = prod_dec((ti - tj) / (ti + tj) for j, tj in enumerate(nodes) if j != i)
            num_R = prod_dec((R_ord - tj) / (R_ord + tj) for j, tj in enumerate(nodes) if j != i)
            I_R += vals[i] * (num_R / denom)
            I_sup += abs(vals[i]) / abs(denom)
        assert abs(H_ord(R_ord) - I_R) <= (H_ord_sup + I_sup) * (-Decimal(u) / R_ord).exp()
        stats["ordinary large-scale H(t) checks"] += 1


# ---------- 4. Shifted cancellation across parties & protocol Steps 1-3 (Sec 5) ----------

def canonical_rat_bits(x, width=32):
    """Fixed-field binary encoding of reduced rational Fraction(p, q)."""
    p, q = x.numerator, x.denominator
    sign_bit = 1 if p < 0 else 0
    ap = abs(p)
    assert ap < (1 << width) and q < (1 << width)
    bits = [sign_bit]
    for b in range(width):
        bits.append((ap >> b) & 1)
    for b in range(width):
        bits.append((q >> b) & 1)
    return bits


def f2_fingerprint_equal(vec_a, vec_b_neg, probes, seed):
    """Test whether vec_a[j] == -vec_b_neg[j] for all j via b F_2 inner products."""
    local = Random(seed)
    enc_a = [bit for x in vec_a for bit in canonical_rat_bits(x)]
    enc_b = [bit for x in vec_b_neg for bit in canonical_rat_bits(-x)]
    for _ in range(probes):
        pa = 0
        pb = 0
        for ba, bb in zip(enc_a, enc_b):
            if local.getrandbits(1):
                pa ^= ba
                pb ^= bb
        if pa != pb:
            return False
    return True


def find_j_star_by_binary_search(c_a, c_b, U, probes=32, base_seed=1000):
    """Step 2 protocol: binary search first j in [0, U] with c_a[j] + c_b[j] != 0."""
    # First test if S == 0 identically across [0, U].
    if f2_fingerprint_equal(c_a[:U + 1], c_b[:U + 1], probes, base_seed):
        return None, 1
    lo, hi = 0, U
    rounds = 1
    while lo < hi:
        mid = (lo + hi) // 2
        rounds += 1
        if f2_fingerprint_equal(c_a[:mid + 1], c_b[:mid + 1], probes, base_seed + rounds):
            lo = mid + 1
        else:
            hi = mid
    return lo, rounds


def test_shifted_cancellation_across_parties():
    with localcontext() as ctx:
        ctx.prec = 220
        # 4a. Step 1: unknown irrational common rescaling sigma = sqrt(2) * 10^25.
        sigma = Decimal(2).sqrt() * Decimal(10) ** 25
        D = 12
        # Alice's and Bob's true integer numerators (p_i, q_i) before sigma/D scaling.
        alice_raw = [(0, 5, 10), (12, 3, -4), (40, 7, 14), (200, 4, 1)]
        bob_raw = [(0, 4, 8), (12, 6, 22), (40, 2, -14), (200, 8, 23), (205, 3, -9)]
        # Unnormalized real factors with hidden sigma.
        a_A_real = max(sigma * p / D for _, p, _ in alice_raw)
        a_B_real = max(sigma * p / D for _, p, _ in bob_raw)
        # Public ordered rational list {p/q : 1 <= p, q <= 12}.
        cand_ratios = sorted({F(p, q) for p in range(1, D + 1) for q in range(1, D + 1)})
        lo, hi = 0, len(cand_ratios) - 1
        found_ratio = None
        while lo <= hi:
            mid = (lo + hi) // 2
            c = cand_ratios[mid]
            lhs = a_A_real * c.denominator
            rhs = a_B_real * c.numerator
            # Exact comparison (here separated by >> 10^{-180} relative).
            diff = lhs - rhs
            if abs(diff) < Decimal("1e-180") * max(abs(lhs), abs(rhs)):
                found_ratio = c
                break
            elif diff < 0:
                hi = mid - 1
            else:
                lo = mid + 1
        assert found_ratio == F(7, 8)
        # Normalize both sides by max(a_A, a_B) = a_B (since ratio = 7/8 < 1).
        A_a = defaultdict(F)
        B_a = defaultdict(F)
        A_b = defaultdict(F)
        B_b = defaultdict(F)
        for j, p, q in alice_raw:
            A_a[j] += F(p, 7) * found_ratio
            B_a[j] += F(q, 7) * found_ratio
        for j, p, q in bob_raw:
            A_b[j] += F(p, 8)
            B_b[j] += F(q, 8)
        # Verify exact common denominator pmax = 8 and exact y_inf, y_0.
        for d_map in (A_a, B_a, A_b, B_b):
            for v in d_map.values():
                assert (v * 8).denominator == 1
        y_inf = (B_a[0] + B_b[0]) / (A_a[0] + A_b[0])
        assert y_inf == F(2)
        stats["hidden-scale Step 1 recoveries"] += 1

        # 4b. Shifted cancellation across Alice & Bob on a long zero block j < j_star = 200.
        U = 320
        j_star_true = 200
        c_a = [F(0)] * (U + 1)
        c_b = [F(0)] * (U + 1)
        # Nonzero cancelling coefficients on 30 indices in [0, 200).
        for j in range(0, j_star_true, 7):
            val = F(rng.choice((-5, -3, -1, 1, 3, 5)), 8)
            c_a[j] = val
            c_b[j] = -val
        assert sum(1 for j in range(j_star_true) if c_a[j] != 0) >= 25
        # Nonzero aggregate at j_star = 200, plus decaying tail.
        c_a[j_star_true] = F(3, 8)
        c_b[j_star_true] = F(5, 8)  # sum = 1
        c_a[j_star_true + 1] = F(-7, 8)
        c_b[j_star_true + 2] = F(5, 8)
        c_a[j_star_true + 50] = F(-9, 8)
        c_b[j_star_true + 100] = F(11, 8)

        found_j, rounds = find_j_star_by_binary_search(c_a, c_b, U, probes=24, base_seed=501)
        assert found_j == j_star_true
        assert rounds <= 11  # 1 + ceil(log2(321)) = 10
        stats["Step 2 j_star binary searches"] += 1

        # Also check S == 0 full-cancellation detection across nonconstant parties.
        c_a0 = [F(rng.randint(-4, 4), 8) for _ in range(U + 1)]
        c_b0 = [-x for x in c_a0]
        assert any(c_a0)
        found_zero, r0 = find_j_star_by_binary_search(c_a0, c_b0, U, probes=24, base_seed=601)
        assert found_zero is None and r0 == 1
        stats["Step 2 constant-mean detections"] += 1

        # 4c. Step 3 additive Taylor approximation on shifted H(t), omitting j < j_star.
        for Q_int in (2, 8, 32):
            Q = Decimal(Q_int)
            tau = Decimal(90)   # discard Q*(j - j_star) > tau (e^{-90} ~ 8e-40)
            deg_t = 620         # d' > 2*e*tau so (2*tau)^(d'+1)/(d'+1)! << 1e-40
            # Alice and Bob independently compute their degree-d' Taylor coefficients.
            def party_taylor(c_vec):
                poly = [Decimal(0)] * (deg_t + 1)
                for j in range(j_star_true, U + 1):
                    if c_vec[j] == 0:
                        continue
                    r = j - j_star_true
                    qr = Q * r
                    if qr > tau:
                        continue
                    cj = Decimal(c_vec[j].numerator) / c_vec[j].denominator
                    term = cj
                    poly[0] += term
                    for k in range(1, deg_t + 1):
                        term = term * (-qr) / k
                        poly[k] += term
                return poly

            pa = party_taylor(c_a)
            pb = party_taylor(c_b)
            p_sum = [x + y for x, y in zip(pa, pb)]
            # Verify against exact H(t) on [1, 2], and exact remainder bound.
            mass = sum(abs(Decimal((c_a[j] + c_b[j]).numerator) / (c_a[j] + c_b[j]).denominator)
                       for j in range(j_star_true, U + 1))
            rem_bound = mass * ((-tau).exp() + (2 * tau) ** (deg_t + 1) / Decimal(factorial(deg_t + 1)))
            assert rem_bound < Decimal("1e-35")
            for k in range(11):
                t = Decimal(1) + Decimal(k) / 10
                exact_H = sum(
                    (Decimal((c_a[j] + c_b[j]).numerator) / (c_a[j] + c_b[j]).denominator)
                    * (-Q * (j - j_star_true) * t).exp()
                    for j in range(j_star_true, U + 1) if c_a[j] + c_b[j] != 0
                )
                approx_H = Decimal(0)
                tp = Decimal(1)
                for coef in p_sum:
                    approx_H += coef * tp
                    tp *= t
                err = abs(exact_H - approx_H)
                assert err <= rem_bound
                assert (approx_H > 0) == (exact_H > 0)
                stats["Step 3 shifted Taylor evaluations"] += 1


# ---------- 5. Small dyadic scales Q <= 1/K, including y_0 jet & contour (Sec 3) ----------

def exp_poly_deriv(f, l):
    """Exact l-th derivative at t=0 of sum c * t^i * e^{lam * t}."""
    return sum((c * factorial(i) * comb(l, i) * (lam ** (l - i))
                for (lam, i), c in f.items() if i <= l), F(0))


def mod_p(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def test_small_scales():
    # 5a. Ordinary cuts theta != y_0 at small scale Q = 2^-e <= 1/K via modular derivative test.
    primes = primes_up_to(80)
    for trial in range(30):
        Q = F(1, rng.choice((4, 8, 16)))
        pmax = rng.choice((3, 5, 8))
        A_den = pmax * Q.denominator
        Z_poly = {0: F(rng.randint(1, pmax), pmax)}
        T_poly = {0: F(rng.randint(-pmax, pmax), pmax)}
        for j in (1, 2, 4, 6):
            Z_poly[j] = F(rng.randint(0, pmax), pmax)
            T_poly[j] = F(rng.randint(-pmax, pmax), pmax)
        y0 = sum(T_poly.values()) / sum(Z_poly.values())
        P = {(i, j): rng.randint(-3, 3) for i in range(3) for j in range(3)}
        P_hat, _ = deflate_y_factor(P, y0)
        if not P_hat:
            continue
        d = max((j for _, j in P_hat), default=0)
        dt = max((i for i, _ in P_hat), default=0)
        G_dist = expand_G_exp_poly(P_hat, Z_poly, T_poly)
        # Convert distance j -> exponent lam = -Q * j.
        G = {(-Q * j, ti): c for (j, ti), c in G_dist.items()}
        z0 = sum(Z_poly.values())
        cj_map = bivar_eval_y(P_hat, y0)
        j_idx = max(cj_map)
        c_j = (z0 ** d) * cj_map[j_idx]
        assert c_j != 0 and (c_j * (A_den ** d)).denominator == 1
        p = next(p for p in primes if p > dt and A_den % p != 0 and mod_p(c_j, p) != 0)
        vals = [exp_poly_deriv(G, l) for l in range(p * j_idx + 1)]
        for l, qv in enumerate(vals):
            assert (qv * (A_den ** (d + l))).denominator == 1
        combo = sum(((-1) ** (j_idx - i)) * comb(j_idx, i) * vals[p * i + (j_idx - i)]
                    for i in range(j_idx + 1))
        assert mod_p(combo, p) == mod_p(((-1) ** j_idx) * factorial(j_idx) * c_j, p) != 0
        assert any(abs(qv) * (A_den ** (d + p * j_idx)) >= 1 for qv in vals)
        stats["small-scale modular jet checks"] += 1

    # 5b. Exceptional cut y_0 at small scale Q <= 1/K: exact order-m derivative at 0
    # and Cauchy contour Lagrange remainder on |z| <= 1 vs |w| = 8.
    # Build S(X) = T(X) - y_0 Z(X) with high multiplicity m at X = 1.
    witnesses = []
    # Witness 1: prod_{k=1}^m (X^k - 1) for m in (4, 5, 6).
    for m in (4, 5, 6):
        s_int = [1]
        for k in range(1, m + 1):
            s_int = poly_mul(s_int, [-1] + [0] * (k - 1) + [1])
        witnesses.append((m, s_int, F(1, 8)))
    # Witness 2: sharp {-1, 0, 1} PTE polynomial (m = 6, deg = 22).
    pte = [0] * 23
    for i in (0, 5, 6, 16, 17, 22):
        pte[i] = 1
    for i in (1, 2, 10, 12, 20, 21):
        pte[i] = -1
    witnesses.append((6, pte, F(1, 8)))

    for m, s_int, Q in witnesses:
        D_S = 5
        # Construct valid Z(X) > 0 and T(X) = y_0 Z(X) + s_int(X)/D_S with y_0 = 1/2.
        y0 = F(1, 2)
        Z_w = {j: F(1, 2) for j in range(len(s_int))}
        T_w = {j: y0 * Z_w[j] + F(c, D_S) for j, c in enumerate(s_int)}
        assert sum(T_w.values()) / sum(Z_w.values()) == y0
        S_exp = {(-Q * j, 0): F(c, D_S) for j, c in enumerate(s_int) if c}
        # Exact derivatives at 0: G_0^{(r)}(0) == 0 for r < m, and G_0^{(m)}(0) == m! c_m (-Q)^m.
        mult, q_int = multiplicity_at_one(s_int)
        assert mult == m
        c_m = F(sum(q_int), D_S)  # [u^m] S(1 + u) = Q(1) / D_S
        assert c_m != 0 and (c_m * D_S).denominator == 1
        for r in range(m):
            assert exp_poly_deriv(S_exp, r) == 0
        dm = exp_poly_deriv(S_exp, m)
        assert dm == factorial(m) * c_m * ((-Q) ** m)
        assert abs(dm) >= factorial(m) * (Q ** m) / D_S
        stats["small-scale y_0 exact jet checks"] += 1

        # High-precision Cauchy contour interpolation check on |z| <= 1 vs |w| = 8.
        with localcontext() as ctx:
            ctx.prec = 240
            Qd = Decimal(Q.numerator) / Q.denominator
            M8 = sum((abs(Decimal(c)) / D_S) * (8 * Qd * j).exp()
                     for j, c in enumerate(s_int) if c)

            def G0(z):
                return sum((Decimal(c) / D_S) * (-Qd * j * z).exp()
                           for j, c in enumerate(s_int) if c)

            for u in (20, 45, 70):
                X = [Decimal(1) + Decimal(i) / u for i in range(u)]
                W = [G0(x) / prod_dec(x - y for y in X if y != x) for x in X]
                for z in (Decimal(-1), Decimal("-0.5"), Decimal(0), Decimal("0.5"), Decimal("0.9")):
                    pz = prod_dec(z - y for y in X)
                    interp = pz * sum(w / (z - x) for w, x in zip(W, X))
                    assert abs(G0(z) - interp) <= 2 * M8 / (Decimal(2) ** u)
                    stats["small-scale contour checks"] += 1


# ---------- 6. Exact ties (Section 2, 5) ----------

def exact_rank_cmp(val_a, val_b, all_a, all_b):
    """Exact ternary comparison of val_a vs val_b via rank in union(all_a, all_b)."""
    # Maps both values into their rank in the public sorted union (size <= |all_a| + |all_b|).
    universe = sorted(set(all_a) | set(all_b))
    ra = universe.index(val_a)
    rb = universe.index(val_b)
    return (ra > rb) - (ra < rb), len(universe)


def test_exact_ties():
    # 6a. q = 0 exact tie with y_0.
    Z_0 = {0: F(1, 2), 3: F(1, 3), 9: F(1, 6)}  # Z(1) = 1
    T_0 = {0: F(1, 4), 3: F(1, 2), 9: F(-1, 4)}  # T(1) = 1/2
    y0 = sum(T_0.values()) / sum(Z_0.values())
    assert y0 == F(1, 2)
    for theta, want in ((F(1, 3), 1), (F(1, 2), 0), (F(2, 3), -1)):
        diff = sum(T_0.values()) - theta * sum(Z_0.values())
        assert ((diff > 0) - (diff < 0)) == want
        stats["q=0 ternary tie checks"] += 1

    # 6b. Constant mean S == 0 via nontrivial Alice/Bob cancellation across all j:
    # f(q) == theta identically for every query q (exact tie everywhere).
    theta_const = F(3, 5)
    # Alice has nonconstant values; Bob cancels every T_j - theta*Z_j identically.
    A_alice = {0: F(1), 5: F(2), 17: F(3)}
    B_alice = {0: F(1), 5: F(0), 17: F(4)}
    A_bob = {0: F(1), 5: F(3), 17: F(2)}
    B_bob = {j: theta_const * (A_alice[j] + A_bob[j]) - B_alice[j] for j in (0, 5, 17)}
    # Check neither party alone has constant ratio 3/5.
    assert any(B_alice[j] != theta_const * A_alice[j] for j in A_alice)
    assert any(B_bob[j] != theta_const * A_bob[j] for j in A_bob)
    with localcontext() as ctx:
        ctx.prec = 180
        for q_val in (Decimal(0), Decimal("0.125"), Decimal(1), Decimal("3.75"), Decimal(10)):
            num = sum((Decimal((B_alice[j] + B_bob[j]).numerator) / (B_alice[j] + B_bob[j]).denominator)
                      * (-q_val * j).exp() for j in (0, 5, 17))
            den = sum((Decimal((A_alice[j] + A_bob[j]).numerator) / (A_alice[j] + A_bob[j]).denominator)
                      * (-q_val * j).exp() for j in (0, 5, 17))
            # Exact polynomial identity S == 0 guarantees exact tie 0.
            assert all(B_alice[j] + B_bob[j] == theta_const * (A_alice[j] + A_bob[j]) for j in (0, 5, 17))
            assert abs(num / den - Decimal("0.6")) < Decimal("1e-170")
            stats["constant-mean tie checks"] += 1

    # 6c. Exact rank-comparison tie (e.g. X = 1/2 exact root of S(X) = 1 - 2X) AND
    # ultra-close nonzero separation (gap ~ 10^-60) distinguished cleanly from 0!
    with localcontext() as ctx:
        ctx.prec = 200
        # Exact tie at X = 1/2: S_A(1/2) = 1, S_B(1/2) = -2*(1/2) = -1 => sum = 0.
        all_a = [Decimal(1), Decimal("1.5"), Decimal("0.5")]
        all_b_neg = [Decimal(1), Decimal(1) + Decimal("1e-60"), Decimal(1) - Decimal("1e-60")]
        # Comparing val_a + val_b vs 0 is comparing val_a vs (-val_b).
        s_eq, sz = exact_rank_cmp(Decimal(1), Decimal(1), all_a, all_b_neg)
        s_lt, _ = exact_rank_cmp(Decimal(1), Decimal(1) + Decimal("1e-60"), all_a, all_b_neg)
        s_gt, _ = exact_rank_cmp(Decimal(1), Decimal(1) - Decimal("1e-60"), all_a, all_b_neg)
        assert (s_eq, s_lt, s_gt) == (0, -1, 1) and sz <= 6
        # Nonzero rational q near-tie: S(X) = 1 - 2 X^{140} at q = 1 (gap ~ e^{-140} ~ 1.5e-61).
        # Step 4 flags |S(e^{-1})| < e^{-40}, Step 5 resolves exact nonzero sign (+1).
        q_rat = Decimal(1)
        exact_s = Decimal(1) - Decimal(2) * (-Decimal(140) * q_rat).exp()
        # Better: near-tie where 1 - e^{q} * e^{-q} isn't trivial: use rational approximation
        # to ln(2): q = 693147/1000000 => 1 - 2*e^{-q} is tiny (~ -3.6e-7), or q = 1 with
        # j_star = 140 giving |f(1) - y_inf| ~ 1.5e-61 (flagged), resolved to -1.
        val_a = Decimal(0)
        val_b = -Decimal(2) * (-Decimal(140)).exp()
        sgn_near, _ = exact_rank_cmp(val_a, -val_b, [val_a, Decimal(1)], [-val_b, Decimal(0)])
        assert sgn_near == -1 and abs(val_a + val_b) < Decimal("1e-55")
        stats["exact rank tie and near-tie checks"] += 1


# ---------- 7. Hard Match3 instance + depth iteration with changing cut lists (Sec 5 & 6) ----------

def build_hard_instance(N, x, y):
    """Direct Section 6 distinct-row non-disjointness encoding at M = N^4."""
    n = N // 4
    M = N ** 4
    L = M // 100
    t = (-16 * L - 3 * n) % M
    alice_priv = [4 * L + (i if x[i] else n + i) for i in range(n)]
    bob_priv = [12 * L + (3 * n - (i if y[i] else 2 * n + i)) for i in range(n)]
    pads = [30 * L + p for p in range(N - 2 * n - 1)]
    return alice_priv, bob_priv, t, pads, M


def test_depth_iteration_vs_hard_instance():
    # 7a. Exhaustive verification of Section 6 hard instance for N in {4, 5, 6, 8, 12}
    # and deterministic sample for N in {16, 20}.
    for N in (4, 5, 6, 8, 12):
        n = N // 4
        for x in product((0, 1), repeat=n):
            for y in product((0, 1), repeat=n):
                A, B, t, P, M = build_hard_instance(N, x, y)
                vals = A + B + [t] + P
                assert len(vals) == N and len(set(vals)) == N
                want = any(x[i] and y[i] for i in range(n))
                # Reuse convention: any u, v in vals with u + v + t == 0 mod M.
                hit_reuse = any((u + v + t) % M == 0 for u in vals for v in vals)
                # Distinct-index convention: distinct indices a, b != target index.
                t_idx = 2 * n
                hit_dist = any((vals[a] + vals[b] + t) % M == 0
                               for a in range(N) if a != t_idx
                               for b in range(a + 1, N) if b != t_idx)
                assert hit_reuse == want and hit_dist == want
                # Verify no padding or target-target match ever occurs.
                for p_val in P:
                    assert all((p_val + u + t) % M != 0 for u in vals)
                assert (t + t + t) % M != 0
                stats["hard-instance exhaustive checks"] += 1

    for N in (16, 20):
        n = N // 4
        for _ in range(30):
            x = tuple(rng.getrandbits(1) for _ in range(n))
            y = tuple(rng.getrandbits(1) for _ in range(n))
            A, B, t, P, M = build_hard_instance(N, x, y)
            vals = A + B + [t] + P
            assert len(vals) == N and len(set(vals)) == N
            want = any(x[i] and y[i] for i in range(n))
            val_set = set(vals)
            hit_reuse = any((-(u + t)) % M in val_set for u in vals)
            assert hit_reuse == want
            stats["hard-instance sampled checks"] += 1

    # 7b. Multi-layer (D=4, 3 prefix layers) simulation on the N=12 (n=3) hard instance
    # with CHANGING, PRIVATE-INPUT-DEPENDENT queries and cut lists at every layer!
    N = 12
    n = 3
    U = 12
    # Complete public rational grid of queries and cuts (Section 5 answers ALL pairs
    # without knowing either party's actual private queries or cut lists).
    public_qs = [F(-2), F(-1), F(-1, 2), F(-1, 4), F(0), F(1, 4), F(1, 2), F(1), F(2)]
    public_cuts = [F(-2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2)]
    all_grid_pairs = [(q, th) for q in public_qs for th in public_cuts]
    all_x = list(product((0, 1), repeat=n))
    all_y = list(product((0, 1), repeat=n))

    def row_sender_data(sym, pos, state, layer):
        """Local sender map (knows symbol, position, prior state): returns (key, a_i, v_i)."""
        h = (sym * 37 + pos * 13 + state * 17 + layer * 29) & 0xFFFFFFFF
        key = h % (U + 1)
        a_i = F(1 + (h // 13) % 4, 4)  # common denominator 4
        v_i = F(((h // 53) % 9) - 4, 2)  # a_i * v_i has common denominator 8
        return key, a_i, v_i

    def row_query_and_cuts(sym, pos, state, layer):
        """Input-dependent query and cut list that CHANGES across inputs and layers!"""
        h = (sym * 53 + pos * 19 + state * 31 + layer * 41) & 0xFFFFFFFF
        q = public_qs[h % len(public_qs)]
        c0 = public_cuts[(h // 7) % len(public_cuts)]
        c1 = public_cuts[(h // 11 + layer) % len(public_cuts)]
        c2 = public_cuts[(h // 23 + state) % len(public_cuts)]
        return q, sorted({c0, c1, c2})

    def update_state(st, sym, pos, layer, signs):
        code = st * 27 + layer * 7 + (sym % 11) + pos
        for sgn in signs:
            code = (code * 3 + (sgn + 1)) % 997
        return code

    def evolve_side_under_transcript(rows, transcript):
        """Deterministically evolve a party's row states using ONLY forced public answers."""
        st = [0] * len(rows)
        for lyr, pub_ans in enumerate(transcript):
            for idx, (sym, pos) in enumerate(rows):
                q_r, cuts_r = row_query_and_cuts(sym, pos, st[idx], lyr)
                st[idx] = update_state(st[idx], sym, pos, lyr,
                                       [pub_ans[q_r, th] for th in cuts_r])
        return st

    with localcontext() as ctx:
        ctx.prec = 140
        exp_cache = {}
        taylor_cache = {}
        eps_flag = Decimal("1e-1")
        tau_cut = Decimal(55)   # e^{-55} ~ 1.3e-24 << eps_flag
        deg_t = 160             # max(|q|*U)=24; 24^161 / 161! ~ 1e-62 << eps_flag

        def dec_exp(val_frac):
            if val_frac not in exp_cache:
                exp_cache[val_frac] = (Decimal(val_frac.numerator) / val_frac.denominator).exp()
            return exp_cache[val_frac]

        def taylor_exp_neg(x_pos_frac):
            if x_pos_frac not in taylor_cache:
                x_pos = Decimal(x_pos_frac.numerator) / x_pos_frac.denominator
                if x_pos > tau_cut:
                    taylor_cache[x_pos_frac] = Decimal(0)
                else:
                    term = Decimal(1)
                    s_val = term
                    for deg_k in range(1, deg_t + 1):
                        term = term * (-x_pos) / deg_k
                        s_val += term
                    taylor_cache[x_pos_frac] = s_val
            return taylor_cache[x_pos_frac]

        def exact_f(senders, q):
            num = Decimal(0)
            den = Decimal(0)
            max_k = max(k for k, _, _ in senders)
            min_k = min(k for k, _, _ in senders)
            ref = max_k if q >= 0 else min_k
            for k, a_i, v_i in senders:
                w = (Decimal(a_i.numerator) / a_i.denominator) * dec_exp(q * (k - ref))
                den += w
                num += w * (Decimal(v_i.numerator) / v_i.denominator)
            return num / den

        def exact_cmp_f(senders, q, theta):
            if q == 0:
                num = sum((a_i * v_i for _, a_i, v_i in senders), F(0))
                den = sum((a_i for _, a_i, _ in senders), F(0))
                diff = num - theta * den
                return (diff > 0) - (diff < 0)
            by_k = defaultdict(F)
            for k, a_i, v_i in senders:
                by_k[k] += a_i * (v_i - theta)
            if all(v == 0 for v in by_k.values()):
                return 0
            val = exact_f(senders, q) - (Decimal(theta.numerator) / theta.denominator)
            assert abs(val) > Decimal("1e-100")
            return 1 if val > 0 else -1

        def side_signed_sum(senders, q, theta, ref_key, omit_below=0, shift_by=0):
            sgn_q = 1 if q >= 0 else -1
            aq = abs(q)
            tot = Decimal(0)
            for k, a_i, v_i in senders:
                dist = (ref_key - k) if sgn_q > 0 else (k - ref_key)
                if dist < omit_below:
                    continue
                c = a_i * (v_i - theta)
                if c == 0:
                    continue
                tot += (Decimal(c.numerator) / c.denominator) * dec_exp(-aq * (dist - shift_by))
            return tot

        # Precompute row templates for each x_alt and y_alt.
        alice_rows_by_x = {}
        for x_alt in all_x:
            Aa, _, ta, Pa, _ = build_hard_instance(N, x_alt, all_y[0])
            alice_rows_by_x[x_alt] = [(Aa[i], i) for i in range(n)] + [(ta, n)] + [
                (Pa[p], n + 1 + p) for p in range(len(Pa))
            ]
        bob_rows_by_y = {}
        for y_alt in all_y:
            _, Bb, _, _, _ = build_hard_instance(N, all_x[0], y_alt)
            bob_rows_by_y[y_alt] = [(Bb[i], N - n + i) for i in range(n)]

        max_rank_size = 0
        total_flags_per_layer = [0, 0, 0]
        depth_ties = 0
        seen_cut_sets = set()
        for pair_idx, (x, y) in enumerate(product(all_x, all_y)):
            alice_rows = alice_rows_by_x[x]
            bob_rows = bob_rows_by_y[y]
            t_sym = alice_rows[n][0]

            gt_a = [0] * len(alice_rows)
            gt_b = [0] * len(bob_rows)
            pr_a = [0] * len(alice_rows)
            pr_b = [0] * len(bob_rows)
            pub_target_state = 0
            forced_transcript = []

            for layer in range(3):
                s_a = [row_sender_data(sym, pos, st, layer)
                       for (sym, pos), st in zip(alice_rows, pr_a)]
                s_b = [row_sender_data(sym, pos, st, layer)
                       for (sym, pos), st in zip(bob_rows, pr_b)]
                senders = s_a + s_b

                # --- Section 5 protocol for this layer (blind to private queries/cuts) ---
                k_max = max(k for k, _, _ in senders)
                k_min = min(k for k, _, _ in senders)
                y0 = (sum((a * v for _, a, v in senders), F(0)) /
                      sum((a for _, a, _ in senders), F(0)))
                y_inf_pos = (sum((a * v for k, a, v in senders if k == k_max), F(0)) /
                             sum((a for k, a, _ in senders if k == k_max), F(0)))
                y_inf_neg = (sum((a * v for k, a, v in senders if k == k_min), F(0)) /
                             sum((a for k, a, _ in senders if k == k_min), F(0)))

                def locate_j_star(sgn_q, y_inf_s):
                    ref = k_max if sgn_q > 0 else k_min
                    ca = [F(0)] * (U + 1)
                    cb = [F(0)] * (U + 1)
                    for k, a, v in s_a:
                        ca[(ref - k) if sgn_q > 0 else (k - ref)] += a * (v - y_inf_s)
                    for k, a, v in s_b:
                        cb[(ref - k) if sgn_q > 0 else (k - ref)] += a * (v - y_inf_s)
                    js, _ = find_j_star_by_binary_search(ca, cb, U, probes=16, base_seed=900 + layer)
                    return js

                j_star_pos = locate_j_star(1, y_inf_pos)
                j_star_neg = locate_j_star(-1, y_inf_neg)

                def approx_sign_sum(q, theta, ref_key, omit_below=0, shift_by=0):
                    sgn_q = 1 if q >= 0 else -1
                    aq = abs(q)
                    def part_approx(part_s):
                        tot = Decimal(0)
                        for k, a, v in part_s:
                            dist = (ref_key - k) if sgn_q > 0 else (k - ref_key)
                            if dist < omit_below:
                                continue
                            c = a * (v - theta)
                            if c == 0:
                                continue
                            tot += (Decimal(c.numerator) / c.denominator) * taylor_exp_neg(aq * (dist - shift_by))
                        return tot
                    return part_approx(s_a) + part_approx(s_b)

                # For pair_idx < 4, precompute EVERY x_alt and y_alt's true forced-transcript
                # sender table at this layer (at most 2^n = 8 per side at every depth!).
                if pair_idx < 4:
                    alt_sa = {
                        xa: [row_sender_data(sy, po, st, layer)
                             for (sy, po), st in zip(
                                 alice_rows_by_x[xa],
                                 evolve_side_under_transcript(alice_rows_by_x[xa], forced_transcript),
                             )]
                        for xa in all_x
                    }
                    alt_sb = {
                        yb: [row_sender_data(sy, po, st, layer)
                             for (sy, po), st in zip(
                                 bob_rows_by_y[yb],
                                 evolve_side_under_transcript(bob_rows_by_y[yb], forced_transcript),
                             )]
                        for yb in all_y
                    }
                    assert alt_sa[x] == s_a and alt_sb[y] == s_b

                # Answer ALL 63 public (q, theta) pairs blindly.
                public_answers = {}
                for q_r, th in all_grid_pairs:
                    if q_r == 0:
                        ans = (y0 > th) - (y0 < th)
                        if ans == 0:
                            depth_ties += 1
                        public_answers[q_r, th] = ans
                        continue
                    sgn_q = 1 if q_r > 0 else -1
                    ref = k_max if sgn_q > 0 else k_min
                    y_inf_s = y_inf_pos if sgn_q > 0 else y_inf_neg
                    j_star_s = j_star_pos if sgn_q > 0 else j_star_neg
                    if j_star_s is None:
                        public_answers[q_r, th] = (y_inf_s > th) - (y_inf_s < th)
                        continue
                    omit, shift = (j_star_s, j_star_s) if th == y_inf_s else (0, 0)
                    approx_v = approx_sign_sum(q_r, th, ref, omit, shift)
                    if abs(approx_v) > eps_flag:
                        ans = 1 if approx_v > 0 else -1
                    else:
                        total_flags_per_layer[layer] += 1
                        va = side_signed_sum(s_a, q_r, th, ref, omit, shift)
                        vb = side_signed_sum(s_b, q_r, th, ref, omit, shift)
                        if pair_idx < 4:
                            ua = [side_signed_sum(alt_sa[xa], q_r, th, ref, omit, shift) for xa in all_x]
                            ub_neg = [-side_signed_sum(alt_sb[yb], q_r, th, ref, omit, shift) for yb in all_y]
                            assert len(set(ua)) <= (1 << n) and len(set(ub_neg)) <= (1 << n)
                            ans, usz = exact_rank_cmp(va, -vb, ua, ub_neg)
                            max_rank_size = max(max_rank_size, usz)
                        else:
                            by_k = defaultdict(F)
                            for k, a_i, v_i in senders:
                                by_k[k] += a_i * (v_i - th)
                            if all(v == 0 for v in by_k.values()):
                                ans = 0
                            else:
                                s_tot = va + vb
                                assert abs(s_tot) > Decimal("1e-100")
                                ans = 1 if s_tot > 0 else -1
                    public_answers[q_r, th] = ans

                forced_transcript.append(public_answers)

                # Each private row reads its OWN changing input-dependent query & cut list!
                for idx, (sym, pos) in enumerate(alice_rows):
                    q_r, cuts_r = row_query_and_cuts(sym, pos, pr_a[idx], layer)
                    seen_cut_sets.add((layer, tuple(cuts_r)))
                    gt_signs = [exact_cmp_f(senders, q_r, th) for th in cuts_r]
                    pr_signs = [public_answers[q_r, th] for th in cuts_r]
                    assert pr_signs == gt_signs
                    gt_a[idx] = update_state(gt_a[idx], sym, pos, layer, gt_signs)
                    pr_a[idx] = update_state(pr_a[idx], sym, pos, layer, pr_signs)

                for idx, (sym, pos) in enumerate(bob_rows):
                    q_r, cuts_r = row_query_and_cuts(sym, pos, pr_b[idx], layer)
                    seen_cut_sets.add((layer, tuple(cuts_r)))
                    gt_signs = [exact_cmp_f(senders, q_r, th) for th in cuts_r]
                    pr_signs = [public_answers[q_r, th] for th in cuts_r]
                    assert pr_signs == gt_signs
                    gt_b[idx] = update_state(gt_b[idx], sym, pos, layer, gt_signs)
                    pr_b[idx] = update_state(pr_b[idx], sym, pos, layer, pr_signs)

                # Public target trajectory: updated using ONLY public_answers (0 state bits!).
                q_t, cuts_t = row_query_and_cuts(t_sym, n, pub_target_state, layer)
                pub_t_signs = [public_answers[q_t, th] for th in cuts_t]
                pub_target_state = update_state(pub_target_state, t_sym, n, layer, pub_t_signs)
                assert pub_target_state == gt_a[n] == pr_a[n]
                stats["depth-layer exact simulations"] += 1

        # Verify changing input-dependent cut lists really varied, ties occurred, and rank <= 2^{n+1}.
        assert len(seen_cut_sets) >= 30
        assert 2 <= max_rank_size <= (1 << (n + 1))
        assert all(f > 0 for f in total_flags_per_layer)
        assert depth_ties > 0
        stats["distinct input-dependent cut lists"] = len(seen_cut_sets)
        stats["flagged pairs resolved across 3 layers"] = sum(total_flags_per_layer)
        stats["depth-grid exact ties"] = depth_ties
        stats["max rank-universe size (<=16)"] = max_rank_size


# ---------- 8. Necessity of exclusion & recentering (negative controls) ----------

def test_necessity_of_exclusion_and_recentering():
    with localcontext() as ctx:
        ctx.prec = 280
        # 8a. Necessity of excluding y_inf & removing (y - y_inf) from P(t, y).
        # Long zero leading block: j_star = 80 out of U = 120, Q = 4, L = 100.
        Q = Decimal(4)
        j_star = 80
        L = Decimal(100)
        Z_terms = [(0, Decimal(1)), (j_star, Decimal("0.5")), (j_star + 1, Decimal("0.25"))]
        T_terms = [(0, Decimal(2)), (j_star, Decimal(2)), (j_star + 1, Decimal("0.25"))]
        # y_inf = 2/1 = 2; S(X) = T(X) - 2*Z(X) = 0 + 1*X^80 - 0.25*X^81.
        S_terms = [(j_star, Decimal(1)), (j_star + 1, Decimal("-0.25"))]
        # Retaining (y - 2) in P(t, y) = (y - 2)*(t + 1) makes p_0(t) = A_0^1 P(t, 2) == 0!
        P_bad = {(0, 1): 1, (1, 1): 1, (0, 0): -2, (1, 0): -2}
        assert not bivar_eval_y(P_bad, F(2))
        # Unshifted error |f_Q(t) - y_inf| < e^{-300} << e^{-L} on ALL 50 separated nodes in [1,2]!
        nodes = [Decimal(1) + Decimal(i) / 50 for i in range(50)]
        unshifted_flags = 0
        for t in nodes:
            Z_v = sum(c * (-Q * j * t).exp() for j, c in Z_terms)
            T_v = sum(c * (-Q * j * t).exp() for j, c in T_terms)
            if abs(T_v / Z_v - Decimal(2)) <= (-L).exp():
                unshifted_flags += 1
        assert unshifted_flags == 50  # 100% of queries flagged without exclusion!
        stats["unexcluded y_inf failure controls"] += 1

        # 8b. Necessity of recentering/shifting H(t) = e^{Q j_star t} S(e^{-Qt}):
        # Unshifted Taylor truncation (dropping Qj > 2L = 200) drops EVERY term (Q*80 = 320 > 200),
        # returning 0 and flagging 50/50 nodes; shifted H(t) flags 0/50 nodes!
        unshifted_trunc_flags = 0
        shifted_flags = 0
        for t in nodes:
            approx_unshifted = sum(c * (-Q * j * t).exp() for j, c in S_terms if Q * j <= 2 * L)
            assert approx_unshifted == 0
            if abs(approx_unshifted) <= (-L).exp():
                unshifted_trunc_flags += 1
            H_v = sum(c * (-Q * (j - j_star) * t).exp() for j, c in S_terms)
            assert H_v > Decimal("0.9")
            if abs(H_v) <= (-L).exp():
                shifted_flags += 1
        assert unshifted_trunc_flags == 50 and shifted_flags == 0
        stats["recentering necessity controls"] += 1

        # 8c. Necessity of OMITTING cancelled j < j_star terms across parties before shifting:
        # Alice has c_{A,0} = +1, Bob has c_{B,0} = -1 (exact aggregate 0 at j=0).
        # Shifting WITHOUT omitting j=0 turns Alice's term into +e^{+Q*j_star*t} = +e^{+320 t},
        # whose degree-70 Taylor polynomial at t=2 has error > 10^200!
        t_test = Decimal(2)
        deg_k = 70
        # Exact +e^{+320*2} vs its degree-70 Taylor partial sum.
        exact_blow = (Q * j_star * t_test).exp()
        taylor_blow = Decimal(0)
        term = Decimal(1)
        x_pos = Q * j_star * t_test
        for k in range(deg_k + 1):
            taylor_blow += term
            term = term * x_pos / (k + 1)
        blowup_err = abs(exact_blow - taylor_blow)
        assert blowup_err > Decimal("1e200")
        # Contrast: omitting j < j_star leaves only r = 0, 1 (exponent -Q*r*t in [-8, 0]),
        # where degree-70 Taylor error is < 10^-30!
        exact_H2 = Decimal(1) - Decimal("0.25") * (-Q * t_test).exp()
        taylor_H2 = Decimal(1)
        term = Decimal("-0.25")
        x_neg = -Q * t_test
        for k in range(deg_k + 1):
            taylor_H2 += term
            term = term * x_neg / (k + 1)
        assert abs(exact_H2 - taylor_H2) < Decimal("1e-30")
        stats["omit-cancelled-prefix controls"] += 1

        # 8d. Necessity of excluding y_0 at small scales (and Section 1 multiplicity bound):
        # Retaining (y - y_0) kills P(t, y_0) == 0 (modular jet test has no nonzero c_j),
        # and S(X) = prod_{k=1}^6 (X^k - 1) kills all 6 lowest derivatives at t = 0.
        P_y0 = {(0, 1): 2, (0, 0): -1, (1, 1): 2, (1, 0): -1}  # (2y - 1)(1 + t)
        assert not bivar_eval_y(P_y0, F(1, 2))
        s6 = [1]
        for k in range(1, 7):
            s6 = poly_mul(s6, [-1] + [0] * (k - 1) + [1])
        S6_exp = {(-F(1, 8) * j, 0): F(c) for j, c in enumerate(s6) if c}
        assert all(exp_poly_deriv(S6_exp, r) == 0 for r in range(6))
        assert exp_poly_deriv(S6_exp, 6) != 0
        stats["small-scale y_0 exclusion controls"] += 1


if __name__ == "__main__":
    test_cyclotomic_multiplicity()
    test_remove_y_star_factors()
    test_large_scales_and_long_zero_block()
    test_shifted_cancellation_across_parties()
    test_small_scales()
    test_exact_ties()
    test_depth_iteration_vs_hard_instance()
    test_necessity_of_exclusion_and_recentering()
    for name in sorted(stats):
        print(name, stats[name])
    print("PASS")
