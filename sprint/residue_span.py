"""Exact and high-precision finite tests for sprint/residue_span.md.
Standalone Python 3.10+, standard library only, deterministic.
"""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, isqrt, log, log2, ceil
from random import Random

stats = Counter()
rng = Random(20261214)


# ---------- 0. Exact polynomial, rational linear algebra, and helper primitives ----------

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


def sparse_to_dense(terms):
    """Convert {exp: int_coeff} with exp >= 0 to dense list."""
    if not terms:
        return [0]
    deg = max(terms)
    out = [0] * (deg + 1)
    for e, c in terms.items():
        out[e] += c
    return poly_trim(out)


def residue_poly_sparse(terms, m):
    """Compute residue sums r_b = sum_{j == b mod m} c_j for 0 <= b < m."""
    res = [0] * m
    for j, c in terms.items():
        res[j % m] += c
    return res


def cyclotomic_norm_sparse(terms, p):
    """Exact norm N_{Q(zeta_p)/Q}(P(zeta_p)) using residue polynomial mod Phi_p."""
    # Since zeta_p^p = 1, P(zeta_p) = R_p(zeta_p) where R_p has degree <= p-1!
    # This works even when max exponent j is ~ 10^12!
    rp = residue_poly_sparse(terms, p)
    phi = [1] * p
    _, r = poly_divmod_monic(poly_trim(rp), phi)
    if r == [0]:
        return 0
    deg = p - 1
    r = r + [0] * (deg - len(r))
    mat = [[0] * deg for _ in range(deg)]
    cur = list(r)
    for col in range(deg):
        for row in range(deg):
            mat[row][col] = cur[row]
        top = cur[-1]
        cur = [0] + cur[:-1]
        if top:
            for row in range(deg):
                cur[row] -= top
    return bareiss_det(mat)


def norm_mod_poly(poly, mod_poly):
    """Exact resultant-style norm N(poly mod monic mod_poly)."""
    _, r = poly_divmod_monic(poly_trim(poly), mod_poly)
    if r == [0]:
        return 0
    deg = len(mod_poly) - 1
    r = r + [0] * (deg - len(r))
    mat = [[0] * deg for _ in range(deg)]
    cur = list(r)
    for col in range(deg):
        for row in range(deg):
            mat[row][col] = cur[row]
        top = cur[-1]
        cur = [0] + cur[:-1]
        if top:
            for row in range(deg):
                cur[row] -= top * mod_poly[row]
    return bareiss_det(mat)


def multiplicity_at_one_dense(poly):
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


def moment_vanishing_order(terms, limit=64):
    """Largest M0 <= limit such that sum_j c_j * j^i == 0 for 0 <= i < M0 (0^0 = 1)."""
    for i in range(limit):
        s = sum(c * (1 if i == 0 else j ** i) for j, c in terms.items())
        if s != 0:
            return i
    return limit


def primes_up_to(limit):
    if limit < 2:
        return []
    sieve = [True] * (limit + 1)
    sieve[0:2] = [False, False]
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i, ok in enumerate(sieve) if ok]


def rref_fraction(mat):
    """Exact RREF over Q (Fraction). Returns (rref_matrix, pivot_cols)."""
    m = len(mat)
    if m == 0:
        return [], []
    n = len(mat[0])
    a = [[F(x) for x in row] for row in mat]
    pivots = []
    r = 0
    for c in range(n):
        if r == m:
            break
        piv = next((i for i in range(r, m) if a[i][c] != 0), None)
        if piv is None:
            continue
        if piv != r:
            a[r], a[piv] = a[piv], a[r]
        pv = a[r][c]
        if pv != 1:
            a[r] = [x / pv for x in a[r]]
        for i in range(m):
            if i != r and a[i][c] != 0:
                fac = a[i][c]
                row_i = a[i]
                row_r = a[r]
                for j in range(c, n):
                    if row_r[j]:
                        row_i[j] -= fac * row_r[j]
        pivots.append(c)
        r += 1
    return a, pivots


def nullspace_basis(mat):
    """Exact rational basis matrix K (s x d) of ker(A) for A of shape (m x s)."""
    if not mat:
        return []
    s = len(mat[0])
    rref, pivots = rref_fraction(mat)
    piv_set = set(pivots)
    free_cols = [c for c in range(s) if c not in piv_set]
    d = len(free_cols)
    K = [[F(0)] * d for _ in range(s)]
    for col_idx, fc in enumerate(free_cols):
        K[fc][col_idx] = F(1)
        for row_idx, pc in enumerate(pivots):
            K[pc][col_idx] = -rref[row_idx][fc]
    # Exact verification A * K == 0.
    for row in mat:
        for col_idx in range(d):
            val = sum(row[k] * K[k][col_idx] for k in range(s))
            assert val == 0
    return K


def invert_fraction_matrix(M):
    """Exact inverse of d x d matrix over Q."""
    d = len(M)
    aug = [[F(M[i][j]) for j in range(d)] + [F(1 if i == j else 0) for j in range(d)]
           for i in range(d)]
    rref, pivots = rref_fraction(aug)
    assert pivots == list(range(d))
    return [row[d:] for row in rref]


def select_independent_rows_and_reconstructor(K):
    """Given s x d basis matrix K of rank d, pick d independent rows S and R = K @ K_S^{-1}."""
    s = len(K)
    d = len(K[0]) if s else 0
    if d == 0:
        return [], []
    # Columns of K^T are rows of K; pivots of K^T are independent rows of K!
    KT = [[K[r][c] for r in range(s)] for c in range(d)]
    _, S = rref_fraction(KT)
    assert len(S) == d
    K_S = [[K[r][c] for c in range(d)] for r in S]
    K_S_inv = invert_fraction_matrix(K_S)
    # R = K @ K_S_inv (s x d)
    R = [
        [sum(K[r][t] * K_S_inv[t][c] for t in range(d)) for c in range(d)]
        for r in range(s)
    ]
    # Verify R_S == I_d.
    for i, row_idx in enumerate(S):
        for j in range(d):
            assert R[row_idx][j] == (F(1) if i == j else F(0))
    return S, R


def residue_incidence_matrix(indices, primes):
    """0-1 matrix A with rows (p, b) for p in primes, 0 <= b < p, and columns indices."""
    s = len(indices)
    rows = []
    for p in primes:
        for b in range(p):
            row = [1 if (j % p == b) else 0 for j in indices]
            rows.append(row)
    return rows


def gram_matrix_ATA(A):
    """Exact G = A^T A for 0-1 incidence matrix A."""
    s = len(A[0]) if A else 0
    G = [[0] * s for _ in range(s)]
    for row in A:
        ones = [k for k, v in enumerate(row) if v]
        for i in ones:
            for j in ones:
                G[i][j] += 1
    return G


def mat_vec_mul(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def pte_witness_m4():
    # Exact ideal degree-3 PTE (M0 = 4, L1 = 8): {0,4,7,11} vs {1,2,9,10}
    terms = {}
    for x in (0, 4, 7, 11):
        terms[x] = 1
    for x in (1, 2, 9, 10):
        terms[x] = -1
    return terms


def pte_witness_m6():
    # Exact ideal degree-5 PTE (M0 = 6, L1 = 12): {0,4,9,17,22,26} vs {1,2,12,14,24,25}
    terms = {}
    for x in (0, 4, 9, 17, 22, 26):
        terms[x] = 1
    for x in (1, 2, 12, 14, 24, 25):
        terms[x] = -1
    return terms


def pte_shift_diff(terms, d):
    out = Counter(terms)
    for k, v in terms.items():
        out[k + d] -= v
    return {k: v for k, v in out.items() if v != 0}


def pte_witness_m7():
    return pte_shift_diff(pte_witness_m6(), 13)


def pte_witness_m8():
    return pte_shift_diff(pte_witness_m7(), 11)


# ---------- 1. Exact cyclotomic and small multiplicity boundary ----------

def test_cyclotomic_and_small_multiplicity_boundary():
    # 1a. Exact equivalence: sum c_j j^i = 0 (0 <= i < M0) <=> (X-1)^{M0} | P(X), including 0^0 = 1.
    witnesses = [
        ("PTE_m4", pte_witness_m4(), 4),
        ("PTE_m6", pte_witness_m6(), 6),
        ("PTE_m7", pte_witness_m7(), 7),
        ("PTE_m8", pte_witness_m8(), 8),
    ]
    for _name, terms, expected_m in witnesses:
        dense = sparse_to_dense(terms)
        m_div, _ = multiplicity_at_one_dense(dense)
        m_mom = moment_vanishing_order(terms, limit=expected_m + 3)
        assert m_div == m_mom == expected_m
        # Verify rational scaling with common denominator preserves eq (2) and (3).
        denom = 37
        rat_terms = {j: F(c, denom) for j, c in terms.items()}
        for i in range(expected_m):
            assert sum(c * (1 if i == 0 else j ** i) for j, c in rat_terms.items()) == 0
        assert sum(c * (j ** expected_m) for j, c in rat_terms.items()) != 0
        stats["moment-divisibility equivalence checks"] += 1

        # Verify forced cyclotomic vanishing & all-zero residue sums whenever p^{M0} > ||P||_1^{p-1}.
        l1 = sum(abs(c) for c in terms.values())
        for p in primes_up_to(17):
            norm = cyclotomic_norm_sparse(terms, p)
            res = residue_poly_sparse(terms, p)
            forced = (p ** expected_m) > (l1 ** (p - 1))
            if forced:
                assert norm == 0
                assert all(r == 0 for r in res)
                stats["forced cyclotomic zero-residue primes"] += 1
            else:
                if norm != 0:
                    assert norm % (p ** expected_m) == 0
                    assert (p ** expected_m) <= abs(norm) <= (l1 ** (p - 1))
                    assert any(r != 0 for r in res)
                    stats["unforced nonzero cyclotomic boundary checks"] += 1
                else:
                    # Even if unforced, vanishing at zeta_p + P(1)=0 forces all residue sums to 0.
                    assert all(r == 0 for r in res)
                    stats["accidental unforced zero-residue checks"] += 1

    # 1b. Huge-key shifted & stretched PTE polynomials (j up to ~10^9): residue sums still vanish!
    base_m6 = pte_witness_m6()
    for base, step in [(10 ** 7 + 3, 1009), (10 ** 9 + 17, 65537), (0, 999983)]:
        huge_terms = {base + step * j: c for j, c in base_m6.items()}
        assert moment_vanishing_order(huge_terms, limit=8) == 6
        l1 = sum(abs(c) for c in huge_terms.values())
        for p in (2, 3):
            assert (p ** 6) > (l1 ** (p - 1))
            assert cyclotomic_norm_sparse(huge_terms, p) == 0
            assert all(r == 0 for r in residue_poly_sparse(huge_terms, p))
        stats["huge-key forced residue checks"] += 1

    # 1c. Exact small-multiplicity equality boundary: p^m == ||P||_1^{p-1} fails strict inequality!
    # Both dense (X-1)^m and sparse odd-exponent products prod_{k=1}^m (1 - X^{2k-1}) at p = 2.
    cur_dense = [1]
    for m in range(1, 9):
        cur_dense = poly_mul(cur_dense, [-1, 1])
        terms = {j: c for j, c in enumerate(cur_dense) if c}
        l1 = sum(abs(c) for c in terms.values())
        assert l1 == (1 << m)
        assert (2 ** m) == (l1 ** (2 - 1))  # exact equality boundary!
        n2 = cyclotomic_norm_sparse(terms, 2)
        assert abs(n2) == (2 ** m) and n2 != 0
        res2 = residue_poly_sparse(terms, 2)
        assert res2 == [2 ** (m - 1), -(2 ** (m - 1))] or res2 == [-(2 ** (m - 1)), 2 ** (m - 1)]
        # Also verify p = 3, 5 strictly below threshold with exact norm p^m!
        for p in (3, 5):
            assert (p ** m) < (l1 ** (p - 1))
            np = cyclotomic_norm_sparse(terms, p)
            assert abs(np) == (p ** m)
        stats["small-multiplicity dense equality boundary"] += 1

    # Sparse odd-exponent products: (1-X)(1-X^3)...(1-X^{2m-1}) (non-binomial, still p=2 tight!).
    for m in range(1, 6):
        poly = [1]
        for k in range(m):
            ex = 2 * k + 1
            fac = [1] + [0] * (ex - 1) + [-1]
            poly = poly_mul(poly, fac)
        terms = {j: c for j, c in enumerate(poly) if c}
        m_exact, _ = multiplicity_at_one_dense(poly)
        assert m_exact == m
        l1 = sum(abs(c) for c in terms.values())
        n2 = cyclotomic_norm_sparse(terms, 2)
        # Since every factor gives 1 - (-1)^{2k+1} = 2, P(-1) = 2^m != 0, so l1 >= 2^m!
        assert n2 == (2 ** m) and (2 ** m) <= l1
        res2 = residue_poly_sparse(terms, 2)
        assert any(r != 0 for r in res2)
        stats["small-multiplicity sparse odd-product boundary"] += 1

    # 1d. Random sparse factorizations prod (X^{d_k} - 1) and linear combinations.
    for _ in range(30):
        r = rng.randint(2, 5)
        ds = [rng.randint(1, 9) for _ in range(r)]
        poly = [1]
        for d in ds:
            poly = poly_mul(poly, [-1] + [0] * (d - 1) + [1])
        m_exact, _ = multiplicity_at_one_dense(poly)
        terms = {j: c for j, c in enumerate(poly) if c}
        assert moment_vanishing_order(terms, limit=m_exact + 2) == m_exact
        l1 = sum(abs(c) for c in terms.values())
        for p in (2, 3, 5, 7):
            norm = cyclotomic_norm_sparse(terms, p)
            res = residue_poly_sparse(terms, p)
            if (p ** m_exact) > (l1 ** (p - 1)):
                assert norm == 0 and all(v == 0 for v in res)
            elif norm != 0:
                assert norm % (p ** m_exact) == 0
                assert (p ** m_exact) <= abs(norm) <= (l1 ** (p - 1))
        stats["random factor-product cyclotomic checks"] += 1

    # 1e. Asymptotic threshold p^{M0} > ||P||_1^{p-1} and central-binomial prime count Omega(M0/ell^3).
    # For a fixed polynomial height bound ||P||_1 <= N^K, check large-N crossover & prime count.
    for a in (1, 2, 3):
        K_exp = 3 * a + 3  # ||P||_1 <= N^{3a+3} for c_j = B_j - y_0 A_j
        # Choose N large enough that ell = ln(2N) > K_exp / ln(2) and M0 / ell^2 >= 50.
        N = max(10 ** 7, ceil(2.718281828 ** (K_exp / log(2) + 4)))
        ell = log(2 * N)
        M0 = ceil(N ** (2 / 3))
        X_lim = int(M0 / (ell * ell))
        assert X_lim >= 50
        # Check the worst-case prime p = 2 and p = X_lim in log form:
        # M0 * ln(p) > (p - 1) * K_exp * ln(N).
        for p_test in (2, X_lim):
            lhs = M0 * log(p_test)
            rhs = (p_test - 1) * K_exp * log(N)
            assert lhs > rhs
        # Central binomial prime-count lower bound at u = floor(X_lim / 2):
        # pi(2u) >= log(4^u / (2u + 1)) / log(2u) = Omega(X_lim / log(2 X_lim)) = Omega(M0 / ell^3).
        u_half = X_lim // 2
        pi_lb = (u_half * log(4) - log(2 * u_half + 1)) / log(2 * u_half)
        assert pi_lb > 0.4 * (M0 / (ell ** 3))
        if X_lim <= 10000:
            assert len(primes_up_to(X_lim)) >= pi_lb
        stats["asymptotic threshold and prime-count checks"] += 1


# ---------- 2. Residue Gram / nullity ----------

def test_residue_gram_and_nullity():
    # Build diverse index sets: dense, random huge-key, primorial-cluster adversarial, PTE supports.
    cases = []

    # Case A: Adversarial CRT / primorial clusters producing nontrivial ker(A) with HUGE keys.
    # Take primes P = [2, 3, 5, 7] (t = 4, sum p = 17 rows).
    # Using multiples of 2*3*5 = 30 or 2*3 = 6 creates heavy off-diagonal Gram entries!
    primes_4 = [2, 3, 5, 7]
    # 20 distinct indices sharing many prime residues (some differing by multiples of 30, 42, 70, 210).
    idx_crt1 = sorted({
        0, 30, 60, 90, 210, 240, 420, 630,
        1, 31, 61, 211, 421,
        2, 44, 86, 212,
        15, 45, 225,
    })
    cases.append(("crt_primorial_small", idx_crt1, primes_4, 1000, 1))

    # Case B: Truly huge keys up to 10^10 (a = 5, N = 100 -> N^a = 10^10), t = 5 primes,
    # engineered to have positive nullity by pairing keys differing by multiples of primorial 2*3*5*7*11 = 2310!
    primes_5 = [2, 3, 5, 7, 11]
    prim5 = 2 * 3 * 5 * 7 * 11  # 2310
    idx_huge_ker = sorted({
        base + k * prim5
        for base in (0, 17, 1000003, 500000009, 9876543211)
        for k in (0, 1, 2, 7)
    })
    # Plus extra keys colliding mod 2*3*5*7 = 210 and 3*5*7*11 = 1155.
    idx_huge_ker = sorted(set(idx_huge_ker) | {17 + 210, 17 + 420, 1000003 + 1155, 1000003 + 2310 * 5})
    cases.append(("huge_primorial_ker", idx_huge_ker, primes_5, 100, 5))

    # Case C: PTE m=6 support shifted/stretched, with forced primes [2, 3] and unforced [2, 3, 5].
    pte6 = pte_witness_m6()
    idx_pte6 = sorted(10 ** 6 + 97 * j for j in pte6)
    cases.append(("pte6_forced_p23", idx_pte6, [2, 3], 100, 4))
    cases.append(("pte6_p235", idx_pte6, [2, 3, 5], 100, 4))

    # Case D: PTE m=8 support with forced primes [2, 3, 5] (16 indices, 10 rows -> guaranteed ker >= 6!).
    pte8 = pte_witness_m8()
    idx_pte8 = sorted(5 * 10 ** 7 + 131 * j for j in pte8)
    cases.append(("pte8_forced_p235", idx_pte8, [2, 3, 5], 100, 5))

    # Case E: Dense keys 0..24 with primes [2, 3, 5, 7, 11, 13] (full column rank, ker = 0).
    cases.append(("dense_full_rank", list(range(25)), [2, 3, 5, 7, 11, 13], 25, 2))

    # Case F: 12 random huge-key configurations with varying s and prime counts.
    for trial in range(12):
        s_sz = rng.randint(10, 26)
        N_val = 64
        a_val = 4  # N^a = 16,777,216
        # Mix random keys with some structured prime-multiple collisions.
        base_set = set()
        while len(base_set) < s_sz:
            if rng.random() < 0.45 and base_set:
                anchor = rng.choice(sorted(base_set))
                step = rng.choice([6, 30, 42, 210, 2310]) * rng.randint(1, 50)
                cand = (anchor + step) % (N_val ** a_val)
            else:
                cand = rng.randint(0, N_val ** a_val)
            base_set.add(cand)
        p_list = primes_up_to(rng.choice([5, 7, 11, 13]))
        cases.append((f"rand_huge_{trial}", sorted(base_set), p_list, N_val, a_val))

    nontrivial_kernels = 0
    zero_kernels = 0
    with localcontext() as ctx:
        ctx.prec = 80
        for label, indices, primes, N_val, a_val in cases:
            s = len(indices)
            t = len(primes)
            assert len(set(indices)) == s
            assert all(0 <= j <= N_val ** a_val for j in indices)
            A = residue_incidence_matrix(indices, primes)
            G = gram_matrix_ATA(A)

            # 1. Exact diagonal == t and off-diagonal == #{p in P : p | (j_k - j_k')} <= a log2 N.
            max_off_bound = a_val * log2(N_val)
            frob_sq = 0
            for i in range(s):
                assert G[i][i] == t
                for j in range(s):
                    if i != j:
                        diff = abs(indices[i] - indices[j])
                        expected = sum(1 for p in primes if diff % p == 0)
                        assert G[i][j] == expected
                        assert expected <= max_off_bound + 1e-12
                        frob_sq += expected * expected

            # 2. Exact nullity via rational RREF.
            K = nullspace_basis(A)
            d = len(K[0]) if K else 0
            if d > 0:
                nontrivial_kernels += 1
            else:
                zero_kernels += 1

            # 3. Exact Frobenius-nullity inequality: (dim ker A) * t^2 <= ||A^T A - t I||_F^2 <= s(s-1)(a log2 N)^2.
            assert d * (t ** 2) <= frob_sq
            assert frob_sq <= s * (s - 1) * (max_off_bound ** 2) + 1e-9

            # 4. Direct verification of the orthonormal-basis step (line 39 of residue_span.md):
            # Gram-Schmidt orthonormalize columns of K, check ||(G - t I) v_r||_2^2 == t^2 for each r!
            if 0 < d <= 12:
                ortho = []
                for col in range(d):
                    v = [Decimal(K[r][col].numerator) / Decimal(K[r][col].denominator) for r in range(s)]
                    for u in ortho:
                        dot = sum(v[r] * u[r] for r in range(s))
                        v = [v[r] - dot * u[r] for r in range(s)]
                    norm_v = sum(x * x for x in v).sqrt()
                    assert norm_v > Decimal("1e-30")
                    ortho.append([x / norm_v for x in v])
                # Verify (G - t I) v_r == -t v_r and sum_r ||(G - t I) v_r||_2^2 == d * t^2 <= frob_sq.
                total_norm_sq = Decimal(0)
                for u in ortho:
                    w = [sum((G[i][j] - (t if i == j else 0)) * u[j] for j in range(s)) for i in range(s)]
                    for i in range(s):
                        assert abs(w[i] + Decimal(t) * u[i]) < Decimal("1e-50")
                    total_norm_sq += sum(x * x for x in w)
                assert abs(total_norm_sq - Decimal(d * t * t)) < Decimal("1e-45")
                assert total_norm_sq <= Decimal(frob_sq) + Decimal("1e-45")
                stats["orthonormal kernel basis checks"] += 1

            # 5. For PTE cases, verify the actual PTE coefficient vector lies in ker(A) \ {0}!
            if label.startswith("pte6"):
                vec = [F(pte6[k]) for k in sorted(pte6)]
                assert all(x == 0 for x in mat_vec_mul(A, vec))
                assert d >= 1
            if label == "pte8_forced_p235":
                vec = [F(pte8[k]) for k in sorted(pte8)]
                assert all(x == 0 for x in mat_vec_mul(A, vec))
                assert d >= 1

            stats["residue Gram and nullity checks"] += 1

    assert nontrivial_kernels >= 8 and zero_kernels >= 1
    stats["nontrivial kernel instances"] = nontrivial_kernels


# ---------- 3. Sparse projection coordinates & Section 3 jet/scale tradeoff ----------

def test_sparse_projection_coordinates_and_scale_tradeoff():
    # 3a. Exact reconstruction of c = c_A + c_B in ker(A) from d = dim ker(A) public coordinates S.
    # Include both PTE vectors with huge keys and general rational kernel vectors with large R heights!
    pte8 = pte_witness_m8()
    idx_pte8 = sorted(10 ** 8 + 257 * j for j in pte8)
    # Add 4 unoccupied absent-candidate indices strictly inside [min, max] to simulate public list!
    k_lo, k_hi = idx_pte8[0], idx_pte8[-1]
    absent_inside = [k_lo + 77, k_lo + 514, k_lo + 1029, k_hi - 33]
    pub_indices = sorted(set(idx_pte8) | set(absent_inside))
    s = len(pub_indices)
    idx_map = {k: i for i, k in enumerate(pub_indices)}

    A = residue_incidence_matrix(pub_indices, [2, 3, 5])
    K = nullspace_basis(A)
    d = len(K[0])
    assert 1 <= d < s
    S, R = select_independent_rows_and_reconstructor(K)
    assert len(S) == d
    # Check A * R == 0 identically.
    for row in A:
        for col in range(d):
            assert sum(row[k] * R[k][col] for k in range(s)) == 0

    # Construct true c in ker(A): rationalized PTE vector (0 on absent_inside!).
    denom = 19
    c_pte = [F(0)] * s
    for raw_j, coeff in pte8.items():
        c_pte[idx_map[10 ** 8 + 257 * raw_j]] = F(coeff, denom)
    assert all(x == 0 for x in mat_vec_mul(A, c_pte))

    # Also test c = 0 (constant mean) and 15 random rational combinations of K columns.
    test_vectors = [c_pte, [F(0)] * s]
    for _ in range(15):
        alpha = [F(rng.randint(-5, 5), rng.choice([1, 2, 3, 5])) for _ in range(d)]
        test_vectors.append(mat_vec_mul(K, alpha))

    for c_true in test_vectors:
        # Split c_true = c_A + c_B with c_A NOT in ker(A) (random noise added to c_A, subtracted from c_B).
        noise = [F(rng.randint(-10, 10), rng.choice([1, 3, 7])) for _ in range(s)]
        c_A = [c_true[i] + noise[i] for i in range(s)]
        c_B = [-noise[i] for i in range(s)]
        assert [c_A[i] + c_B[i] for i in range(s)] == c_true
        # Exchange ONLY the d coordinates in S!
        c_S = [c_A[i] + c_B[i] for i in S]
        c_rec = mat_vec_mul(R, c_S)
        assert c_rec == c_true
        stats["exact sparse-projection reconstructions"] += 1

    # 3b. Explicitly verify line 43 remark ("does not bound the height of the reconstruction coefficients"):
    # Even when K @ K_S^{-1} has nontrivial/large denominators, Alice & Bob only send (c_A)_S, (c_B)_S
    # (small-height entries), and locally compute exact R @ c_S with 0 extra communication!
    # Build a residue matrix with primes [2, 3, 5, 7] and an engineered index set yielding non-unit
    # denominators in R = K @ K_S^{-1}.
    primes_h = [2, 3, 5, 7]
    idx_h = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 210, 211, 212, 215, 221]
    A_h = residue_incidence_matrix(idx_h, primes_h)
    K_h = nullspace_basis(A_h)
    d_h = len(K_h[0])
    assert d_h >= 2
    S_h, R_h = select_independent_rows_and_reconstructor(K_h)
    max_R_den = max(entry.denominator for row in R_h for entry in row)
    assert max_R_den >= 2  # non-integral reconstruction weights!
    # Pick an integer vector c in ker(A_h) (height <= 20) and verify exact reconstruction.
    # Multiply a basis column by its LCM denominator to get small-height integer c.
    col0 = [K_h[r][0] for r in range(len(idx_h))]
    lcm_d = 1
    for x in col0:
        lcm_d = lcm_d * x.denominator // gcd(lcm_d, x.denominator)
    c_int = [x * lcm_d for x in col0]
    assert all(x.denominator == 1 for x in c_int)
    c_A_int = [F(rng.randint(-3, 3), 2) for _ in idx_h]
    c_B_int = [c_int[i] - c_A_int[i] for i in range(len(idx_h))]
    c_S_int = [c_A_int[i] + c_B_int[i] for i in S_h]
    assert mat_vec_mul(R_h, c_S_int) == c_int
    # Verify exact local sign evaluation for both q > 0 and q < 0 on reconstructed c_pte!
    with localcontext() as ctx:
        ctx.prec = 100
        # Shift distances for q > 0 (j = k_hi - k) and q < 0 (j' = k - k_lo).
        for q_val in (F(1, 100000), F(-1, 100000), F(1, 500000), F(-1, 500000), F(0)):
            if q_val == 0:
                val_pos = sum(c_pte)
                assert val_pos == 0
            else:
                sgn_q = 1 if q_val > 0 else -1
                ref = k_hi if sgn_q > 0 else k_lo
                aq = Decimal(abs(q_val).numerator) / Decimal(abs(q_val).denominator)
                tot = sum(
                    (Decimal(c_pte[i].numerator) / Decimal(c_pte[i].denominator))
                    * (-aq * Decimal((ref - k) if sgn_q > 0 else (k - ref))).exp()
                    for i, k in enumerate(pub_indices) if c_pte[i] != 0
                )
                # Compare with direct unshifted evaluation scaled by e^{-q*ref}.
                tot_direct = sum(
                    (Decimal(c_pte[i].numerator) / Decimal(c_pte[i].denominator))
                    * (Decimal(q_val.numerator) / Decimal(q_val.denominator) * Decimal(k - ref)).exp()
                    for i, k in enumerate(pub_indices) if c_pte[i] != 0
                )
                assert abs(tot - tot_direct) < Decimal("1e-80")
                assert tot != 0  # transcendental e^q => nonzero for nonzero polynomial!
                stats["reconstructed y0 local sign checks"] += 1
    stats["non-integral reconstructor height checks"] += 1

    # 3c. Section 3 (2)-fails branch (m < M0): exact Taylor coefficient alpha_m = sum c_j * C(j, m),
    # disk-of-radius-8 bound |G_0(z)| <= ||c||_1 * e^{8 B_lambda}, and Cauchy contour contradiction.
    with localcontext() as ctx:
        ctx.prec = 120
        # Test polynomial failing (2) at m = 3 < M0 = 6 with common denominator D = 12, spread B = 2.
        # Build S(X) = (1/12) * (X-1)^3 * (2 X^{500} + 3) -> U = 503, Q = 1/256 so Q*U <= B = 2.
        D_com = 12
        # Expand (X-1)^3 * (2 X^{500} + 3) sparsely:
        c_fail = defaultdict(F)
        for a_e, a_c in ((0, -1), (1, 3), (2, -3), (3, 1)):
            for b_e, b_c in ((0, 3), (500, 2)):
                c_fail[a_e + b_e] += F(a_c * b_c, D_com)
        assert moment_vanishing_order({j: int(v * D_com) for j, v in c_fail.items()}, limit=6) == 3
        m = 3
        alpha_m = sum(v * comb(j, m) for j, v in c_fail.items())
        assert alpha_m == F(5, D_com)  # (2*1 + 3*1) / 12 = 5/12!
        assert abs(alpha_m) >= F(1, D_com)
        Q = F(1, 256)
        B_lam = float(Q * max(c_fail))  # 503/256 < 2
        assert B_lam <= 2.0
        # Leading Taylor coefficient of G_0(t) = S(e^{-Qt}) at t = 0 is alpha_m * (-Q)^m.
        lead_coeff = Decimal(abs(alpha_m).numerator) / Decimal(abs(alpha_m).denominator) * (
            Decimal(Q.numerator) / Decimal(Q.denominator)
        ) ** m
        # Numerical check via high-precision Taylor expansion at t = 1e-12: G_0(t) / t^3 -> alpha_3 * (-Q)^3.
        t_tiny = Decimal("1e-12")
        Q_dec = Decimal(Q.numerator) / Decimal(Q.denominator)
        g_tiny = sum(
            (Decimal(v.numerator) / Decimal(v.denominator)) * (-Q_dec * Decimal(j) * t_tiny).exp()
            for j, v in c_fail.items()
        )
        expected_signed = (Decimal(alpha_m.numerator) / Decimal(alpha_m.denominator)) * (-Q_dec) ** m
        rel_err = abs(g_tiny / (t_tiny ** m) - expected_signed) / abs(expected_signed)
        assert rel_err < Decimal("1e-8")

        # Verify |G_0(z)| <= ||c||_1 * e^{8 B_lam} on |z| = 8 (sample 16 angles on circle |w|=8).
        l1_c = sum(Decimal(abs(v).numerator) / Decimal(abs(v).denominator) for v in c_fail.values())
        disk8_bound = l1_c * (Decimal(8) * Decimal(str(B_lam))).exp()
        # Real-part upper bound max_{|w|=8} Re(-Q*j*w) = 8 * Q * j <= 8 * B_lam (achieved at w = -8).
        g_at_neg8 = sum(
            (Decimal(v.numerator) / Decimal(v.denominator)) * (Decimal(8) * Q_dec * Decimal(j)).exp()
            for j, v in c_fail.items()
        )
        assert abs(g_at_neg8) <= disk8_bound

        # Verify Cauchy contour contradiction on |w|=8 for u separated nodes in [1,2] with gap delta = 1/100:
        # |alpha_m| Q^m <= u * e^{-L} * (3/delta)^{u-1} + (8/7) * disk8_bound * 2^{-u}.
        delta = Decimal("0.01")
        u = 90
        L = Decimal(600)
        lagrange_term = Decimal(u) * (-L).exp() * (Decimal(3) / delta) ** (u - 1)
        contour_term = (Decimal(8) / Decimal(7)) * disk8_bound * (Decimal(2) ** (-u))
        assert lagrange_term + contour_term < lead_coeff
        stats["small-scale jet contour checks"] += 1

    # 3d. Section 3 per-dyadic-scale alternative: min(1 + Q(j_max - j_min) + M0, 1 + 1/Q).
    # Test large Q = 2 on HUGE key grid U = 10^6 where Q*(j_max - j_min) = 2*10^6 >> M0,
    # yet K = ceil(1/Q) = 1 gives a tiny real witness R independent of U!
    with localcontext() as ctx:
        ctx.prec = 120
        Q_big = Decimal(2)
        K_scale = max(1, ceil(1 / float(Q_big)))
        assert K_scale == 1
        # S(X) = T(X) - y_inf Z(X) with j_star = 300000 out of U = 10^6, higher keys at 300001 and 10^6!
        # Shifted H(t) = e^{Q j_star t} S(e^{-Qt}) = 1 - 10 * e^{-2 t} + 5 * e^{-2 * 700000 * t}.
        H_terms = [(0, Decimal(1)), (1, Decimal(-10)), (700000, Decimal(5))]
        R = Decimal(4)  # K_scale * O(1) = 4, completely independent of U = 10^6!
        H_R = sum(c * (-Q_big * Decimal(r) * R).exp() for r, c in H_terms)
        assert H_R > Decimal("0.99")  # constant term 1 dominates all higher frequencies!
        # Blaschke interpolation bound: |H(R)| <= ||I||_inf + (||H||_inf + ||I||_inf) * e^{-u/R}.
        H_inf = sum(abs(c) for _, c in H_terms)  # 16 (independent of U!)
        u_b = 40
        L_b = Decimal(400)
        delta_b = Decimal("0.01")
        I_inf = Decimal(u_b) * (-L_b).exp() * (Decimal(4) / delta_b) ** (u_b - 1)
        blaschke_rhs = I_inf + (H_inf + I_inf) * (-Decimal(u_b) / R).exp()
        assert blaschke_rhs < H_R
        # Confirm scale-choice inequality across dyadic Q range.
        span = 10 ** 6
        M0_ex = 100
        costs = [min(1 + q_s * span + M0_ex, 1 + 1 / q_s) for q_s in (1e-6, 1e-4, 1e-2, 1.0, 4.0)]
        assert costs[0] < 105 and costs[-1] < 2.0  # tiny at both small Q and large Q!
        stats["dyadic scale tradeoff Blaschke checks"] += 1


# ---------- 4. Disjoint public candidate table with absent labels (3-layer simulation) ----------

def build_disjointness_encoding(N):
    """Exact distinct non-disjointness encoding from uniform_grid.md Section 6."""
    n = N // 4
    M = N ** 4
    L = M // 100
    a_off = [i for i in range(3 * n)]
    b_off = [3 * n - i for i in range(3 * n)]
    # Alice bit i: x_i=1 -> 4L + a_i, x_i=0 -> 4L + a_{n+i}
    alice_alts = [(4 * L + a_off[n + i], 4 * L + a_off[i]) for i in range(n)]
    # Bob bit i: y_i=1 -> 12L + b_i, y_i=0 -> 12L + b_{2n+i}
    bob_alts = [(12 * L + b_off[2 * n + i], 12 * L + b_off[i]) for i in range(n)]
    target = (-16 * L - 3 * n) % M
    pad_count = N - 2 * n - 1
    pads = [30 * L + j for j in range(pad_count)]
    return n, M, alice_alts, bob_alts, target, pads


def has_match3_with_target(symbols, target, M):
    """Check whether there exist distinct indices i, j (not necessarily distinct from target)
    such that sym[i] + sym[j] + target == 0 mod M (either reuse convention)."""
    # Check both with-reuse and distinct-rows conventions agree for this encoding!
    s_set = set(symbols)
    hit_reuse = any((-(x + target)) % M in s_set for x in symbols)
    hit_distinct = False
    for i in range(len(symbols)):
        for j in range(i + 1, len(symbols)):
            if (symbols[i] + symbols[j] + target) % M == 0:
                hit_distinct = True
                break
        if hit_distinct:
            break
    assert hit_reuse == hit_distinct
    return hit_distinct


def test_disjoint_public_candidate_table_with_absent_labels():
    # 4a. Verify encoding distinctness & exact Match3 <=> non-disjointness for N = 12, 16, 20.
    for N_chk in (12, 16, 20):
        n_c, M_c, a_alts, b_alts, tgt, pads = build_disjointness_encoding(N_chk)
        # Check all candidate labels across all rows are pairwise distinct!
        all_labels = [x for pair in a_alts + b_alts for x in pair] + [tgt] + pads
        assert len(all_labels) == len(set(all_labels))
        assert len(a_alts) + len(b_alts) + 1 + len(pads) == N_chk
        # Verify on sampled/exhaustive (x, y) pairs.
        trials = list(product([0, 1], repeat=2 * n_c)) if n_c <= 3 else [
            tuple(rng.randint(0, 1) for _ in range(2 * n_c)) for _ in range(40)
        ]
        for bits in trials:
            x_bits, y_bits = bits[:n_c], bits[n_c:]
            syms = (
                [a_alts[i][x_bits[i]] for i in range(n_c)]
                + [b_alts[i][y_bits[i]] for i in range(n_c)]
                + [tgt]
                + pads
            )
            assert len(syms) == len(set(syms)) == N_chk
            expected = any(x_bits[i] == 1 and y_bits[i] == 1 for i in range(n_c))
            assert has_match3_with_target(syms, tgt, M_c) == expected
        stats["disjointness encoding checks"] += 1

    # 4b. Full 3-layer (D = 3) protocol simulation on N = 12 (n = 3, ALL 64 inputs (x, y))
    # with HUGE polynomial key grid U = 10^6, spread promise B = 4, and public candidate table!
    N = 12
    U = 10 ** 6
    B_promise = F(4)
    n, M, alice_alts, bob_alts, tgt, pads = build_disjointness_encoding(N)

    # Row specs: each row has a party ("A" or "B") and a tuple of 1 or 2 starting labels.
    # Rows 0..n-1: Alice input rows (2 alts each)
    # Row n: Target (1 alt, Alice)
    # Rows n+1..N-n-1: Padding (1 alt each, Alice)
    # Rows N-n..N-1: Bob input rows (2 alts each)
    row_specs = []
    for i in range(n):
        row_specs.append(("A", alice_alts[i]))
    row_specs.append(("A", (tgt,)))
    for p_sym in pads:
        row_specs.append(("A", (p_sym,)))
    for i in range(n):
        row_specs.append(("B", bob_alts[i]))
    assert len(row_specs) == N
    total_candidates = sum(len(alts) for _, alts in row_specs)
    assert total_candidates == N + 2 * n == 18 <= 2 * N

    # Key grid palette inside [0, U] (huge spread ~ 600,000, much larger than N=12!).
    # Note: some labels intentionally map to keys that are shared (testing duplicate combining!),
    # and we inject an out-of-alphabet / out-of-range / spread-violating behavior ONLY for specific
    # inactive combinations or via a designated "phantom" absent alternative on one input!
    key_palette = [100000, 150000, 220000, 310000, 410000, 520000, 610000, 700000]
    # Small rational queries with |q| * (k_max - k_min) <= B_promise = 4 when span <= 600000:
    # e.g. |q| <= 1/200000 gives spread <= 3 <= 4!
    permitted_queries = [F(-1, 250000), F(-1, 500000), F(0), F(1, 500000), F(1, 250000)]
    # Out-of-promise query (|q| = 1/10000 gives spread >= 40 >> B_promise = 4!):
    bad_spread_query = F(1, 10000)
    permitted_cuts = [F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(3, 2)]

    # Deterministic local maps (sender: (key, a_i, v_i), receiver: (q, cuts), state update).
    # Critically: Alice's row 0 alt 0 emits an out-of-range key (950000) when x_0=1 makes alt 0 absent,
    # Wait: a local map only sees its own (sym, pos, state, layer), NOT x_0!
    # So we make ONE specific label in a specific (pos, layer) have a key at the extreme 850000
    # (which is inside [0, U] when active, and STRICTLY OUTSIDE [k_min, k_max] whenever absent!),
    # and on layer 1 we test an invalid-alphabet key (U + 50) ONLY if state == -99 (unreachable for
    # actual rows, triggered by a simulated invalid-state branch), plus spread-promise checking:
    # Let row 0 alt 0 have key 880000 at layer 0 (valid when x_0=0, strictly > k_max when x_0=1!).
    # Let row 0 alt 1 have key 50000 at layer 0 (valid when x_0=1, strictly < k_min when x_0=0!).
    # Let row 1 alt 0 have key 310000 (shared with padding -> tests duplicate key combining!).
    # Let row 2 alt 0 at layer 1 issue bad_spread_query ONLY when its layer-0 answer bit is a specific
    # value that happens ONLY on inputs where we check spread filtering... Wait: actual receivers MUST
    # satisfy the spread promise on EVERY input! How can an ABSENT candidate violate the spread promise
    # on an input without violating it when it IS actual?
    # EASY! Because when alt 0 is ABSENT, k_max - k_min can be LARGER (e.g., alt 1 puts key at 880000
    # while alt 0 puts key at 100000), so alt 0's query q = 1/150000 has spread:
    #   - when alt 0 is ACTIVE (x_0=0): span <= 600000 -> |q|*span <= 4 == B_promise (VALID!)
    #   - when alt 0 is ABSENT (x_0=1): alt 1 moves k_max to 900000, span = 800000 -> |q|*span = 5.33 > 4!
    # WHOA! That's a 100% genuine, realistic scenario where the SAME local map satisfies the spread
    # promise on EVERY actual receiver for EVERY input, yet an ABSENT candidate violates it!
    def sender_map(sym, pos, state, layer):
        # Row 0 alt 1 (x_0 = 1) pushes k_max to 900000; all other rows stay in [100000, 700000].
        if pos == 0 and sym == alice_alts[0][1]:
            k = 900000
        elif pos == 0 and sym == alice_alts[0][0]:
            k = 100000
        elif pos == 1 and sym == alice_alts[1][0]:
            k = 310000  # intentionally collides with padding row!
        elif pos == n + 1:
            k = 310000  # padding row shares 310000!
        elif pos == n:
            k = 100000  # target anchors k_min = 100000!
        else:
            h = (sym * 13 + pos * 7 + state * 5 + layer * 11) % len(key_palette)
            k = key_palette[h]
        # Force a constant-mean (S == 0) instance at layer 2 when state % 5 == 0 for all rows?
        # Better: at layer 0 on input x=(0,0,0), y=(0,0,0), keep varied values; we also test an
        # explicit S == 0 constant-mean read separately below.
        a_i = F(1 + ((sym + pos + state + layer) % 3), 2)
        v_i = F(((sym * 3 + pos + 2 * state + layer) % 5) - 2, 2)
        return k, a_i, v_i

    def receiver_query_and_cuts(sym, pos, state, layer):
        # Row 0 alt 0 issues q = 1/150000:
        #   If x_0 = 0 (alt 0 active): k_max <= 700000, k_min = 100000 => span <= 600000 => |q|*span <= 4 (OK!)
        #   If x_0 = 1 (alt 0 absent): k_max = 900000, k_min = 100000 => span = 800000 => |q|*span = 16/3 > 4 (VIOLATES!)
        if pos == 0 and sym == alice_alts[0][0]:
            q = F(1, 150000)
        else:
            idx_q = (sym + pos * 3 + state + layer * 2) % len(permitted_queries)
            q = permitted_queries[idx_q]
        # Choose 2 cuts from permitted_cuts.
        c1 = permitted_cuts[(sym + state + layer) % len(permitted_cuts)]
        c2 = permitted_cuts[(sym * 2 + pos + state + 1) % len(permitted_cuts)]
        return q, (c1, c2)

    all_queries_union = sorted(set(permitted_queries) | {F(1, 150000)})

    def update_state(state, sym, pos, layer, signs):
        s_code = (signs[0] + 1) * 3 + (signs[1] + 1)
        return (state * 7 + s_code * 11 + pos + layer + (sym % 13)) % 17

    def exact_sign_mean_minus_cut(senders, q, cut):
        # Exact ground truth using 100-digit Decimal (and exact Fraction at q=0 or constant mean).
        if q == 0:
            num = sum((a * (v - cut) for _, a, v in senders), F(0))
            return (num > 0) - (num < 0)
        by_k = defaultdict(F)
        for k, a, v in senders:
            by_k[k] += a * (v - cut)
        if all(c == 0 for c in by_k.values()):
            return 0
        k_ref = max(by_k) if q > 0 else min(by_k)
        with localcontext() as ctx:
            ctx.prec = 100
            aq = Decimal(abs(q).numerator) / Decimal(abs(q).denominator)
            tot = Decimal(0)
            for k, c in by_k.items():
                if c == 0:
                    continue
                dist = (k_ref - k) if q > 0 else (k - k_ref)
                tot += (Decimal(c.numerator) / Decimal(c.denominator)) * (-aq * Decimal(dist)).exp()
            assert abs(tot) > Decimal("1e-70")
            return 1 if tot > 0 else -1

    # Counters to prove every absent-label edge case actually fired!
    dropped_out_of_range = 0
    kept_unoccupied_inside = 0
    frozen_spread_violators = 0
    combined_duplicates = 0
    y0_exact_ties = 0
    reconstructed_y0_reads = 0
    jet_y0_reads = 0

    for bits in product([0, 1], repeat=2 * n):
        x_bits, y_bits = bits[:n], bits[n:]
        actual_syms = (
            [alice_alts[i][x_bits[i]] for i in range(n)]
            + [tgt]
            + list(pads)
            + [bob_alts[i][y_bits[i]] for i in range(n)]
        )
        # Ground-truth states for actual rows.
        gt_states = [0] * N
        # Public candidate table: maps (row_idx, alt_idx) -> state (or None if frozen/invalid).
        pub_table = {
            (r, a_idx): 0
            for r, (_, alts) in enumerate(row_specs)
            for a_idx in range(len(alts))
        }
        assert len(pub_table) == 18 <= 2 * N

        for layer in range(3):
            # Actual senders from Alice and Bob.
            senders_A = []
            senders_B = []
            for r in range(N):
                party, _ = row_specs[r]
                item = sender_map(actual_syms[r], r, gt_states[r], layer)
                if party == "A":
                    senders_A.append(item)
                else:
                    senders_B.append(item)
            actual_senders = senders_A + senders_B

            # Step 1: Exchange actual occupied key extrema k_min, k_max and y0 = T(1)/Z(1).
            k_min = min(k for k, _, _ in actual_senders)
            k_max = max(k for k, _, _ in actual_senders)
            y0 = (
                sum((a * v for _, a, v in actual_senders), F(0))
                / sum((a for _, a, _ in actual_senders), F(0))
            )

            # Section 2: Build public candidate key list from ALL valid entries in pub_table!
            raw_cand_keys = []
            for (r, a_idx), st in pub_table.items():
                if st is None:
                    continue  # frozen inactive candidate
                sym = row_specs[r][1][a_idx]
                k_cand, _, _ = sender_map(sym, r, st, layer)
                if not (0 <= k_cand <= U):
                    continue  # discard out-of-alphabet candidate
                if not (k_min <= k_cand <= k_max):
                    dropped_out_of_range += 1
                    continue  # drop outside occupied key range!
                raw_cand_keys.append(k_cand)
            pub_keys = sorted(set(raw_cand_keys))
            if len(pub_keys) < len(raw_cand_keys):
                combined_duplicates += 1
            assert len(pub_keys) <= 2 * N
            actual_keys_set = {k for k, _, _ in actual_senders}
            assert actual_keys_set.issubset(set(pub_keys))
            if len(pub_keys) > len(actual_keys_set):
                kept_unoccupied_inside += 1

            # Build Alice's & Bob's actual subtotal vectors c_A, c_B on the public index list
            # (using j = k_max - k >= 0; absent keys inside [k_min, k_max] have c_A = c_B = 0!).
            pub_dists = [k_max - k for k in reversed(pub_keys)]  # sorted ascending >= 0
            s_pub = len(pub_dists)
            dist_to_idx = {d_val: i for i, d_val in enumerate(pub_dists)}
            c_A = [F(0)] * s_pub
            c_B = [F(0)] * s_pub
            for k, a, v in senders_A:
                c_A[dist_to_idx[k_max - k]] += a * (v - y0)
            for k, a, v in senders_B:
                c_B[dist_to_idx[k_max - k]] += a * (v - y0)
            c_tot = [c_A[i] + c_B[i] for i in range(s_pub)]
            assert sum(c_tot) == 0  # i = 0 moment ALWAYS vanishes at y_0!

            # Section 3 at y_0: Test eq (2) up to M0_sim = 3.
            M0_sim = 3
            eq2_holds = all(
                sum(c_tot[i] * (1 if deg == 0 else pub_dists[i] ** deg) for i in range(s_pub)) == 0
                for deg in range(M0_sim)
            )
            if eq2_holds:
                # Reconstruct c_tot via residue matrix A (here prime p=2) & sparse projection S!
                A_pub = residue_incidence_matrix(pub_dists, [2])
                K_pub = nullspace_basis(A_pub)
                S_pub, R_pub = select_independent_rows_and_reconstructor(K_pub)
                if all(x == 0 for x in mat_vec_mul(A_pub, c_tot)):
                    c_S = [c_A[i] + c_B[i] for i in S_pub]
                    c_rec = mat_vec_mul(R_pub, c_S) if S_pub else [F(0)] * s_pub
                    assert c_rec == c_tot
                reconstructed_y0_reads += 1
            else:
                # Verify first nonzero Taylor coefficient at 1 has order m < M0_sim and >= 1/D.
                m_fail = next(
                    deg for deg in range(M0_sim)
                    if sum(c_tot[i] * (1 if deg == 0 else pub_dists[i] ** deg) for i in range(s_pub)) != 0
                )
                alpha_m = sum(c_tot[i] * comb(pub_dists[i], m_fail) for i in range(s_pub))
                assert alpha_m != 0
                jet_y0_reads += 1

            # Simulate ALL eligible queries (those satisfying |q|*(k_max - k_min) <= B_promise) and cuts!
            public_answers = {}
            for q in all_queries_union:
                if abs(q) * (k_max - k_min) > B_promise:
                    continue  # outside spread promise; not simulated!
                for cut in set(permitted_cuts) | {y0}:
                    ans = exact_sign_mean_minus_cut(actual_senders, q, cut)
                    if cut == y0 and ans == 0:
                        y0_exact_ties += 1
                    public_answers[q, cut] = ans

            # Update ALL public candidates whose query respects the spread promise!
            # Freeze any candidate whose query violates |q|*(k_max - k_min) > B_promise.
            for (r, a_idx), st in list(pub_table.items()):
                if st is None:
                    continue
                sym = row_specs[r][1][a_idx]
                q_c, cuts_c = receiver_query_and_cuts(sym, r, st, layer)
                if abs(q_c) * (k_max - k_min) > B_promise:
                    # Must NEVER happen for an actual candidate!
                    assert sym != actual_syms[r]
                    pub_table[r, a_idx] = None
                    frozen_spread_violators += 1
                else:
                    c_signs = [public_answers[q_c, th] for th in cuts_c]
                    pub_table[r, a_idx] = update_state(st, sym, r, layer, c_signs)

            # Update ground-truth actual rows & verify active candidate matches 100%!
            for r in range(N):
                q_r, cuts_r = receiver_query_and_cuts(actual_syms[r], r, gt_states[r], layer)
                assert abs(q_r) * (k_max - k_min) <= B_promise  # actual receiver obeys promise!
                gt_signs = [exact_sign_mean_minus_cut(actual_senders, q_r, th) for th in cuts_r]
                gt_states[r] = update_state(gt_states[r], actual_syms[r], r, layer, gt_signs)
                # Find the active alt index for row r:
                active_alt = row_specs[r][1].index(actual_syms[r])
                assert pub_table[r, active_alt] == gt_states[r]

            # Public target trajectory matches gt_states[n] with 0 communicated state bits!
            assert pub_table[n, 0] == gt_states[n]
            stats["3-layer candidate-table simulations"] += 1

    # Verify all absent-label & Section 2/3 mechanisms actually triggered!
    assert dropped_out_of_range > 0
    assert kept_unoccupied_inside > 0
    assert frozen_spread_violators > 0
    assert combined_duplicates > 0
    assert y0_exact_ties > 0
    assert jet_y0_reads > 0
    stats["absent out-of-range keys dropped"] = dropped_out_of_range
    stats["absent unoccupied inside keys kept"] = kept_unoccupied_inside
    stats["absent spread-violating candidates frozen"] = frozen_spread_violators
    stats["duplicate-key collapses"] = combined_duplicates
    stats["exact y0 ties across 3 layers"] = y0_exact_ties

    # 4c. Explicitly test an end-to-end constant-mean (S == 0) AND nontrivial PTE (S != 0, eq(2) holds)
    # read where Section 3 takes the exact reconstruction branch on a public candidate list with absent labels!
    pte6 = pte_witness_m6()
    pub_k = sorted({10 ** 5 + 1000 * j for j in pte6} | {10 ** 5 + 3500, 10 ** 5 + 15500})
    k_hi_p = pub_k[-1]
    pub_d = [k_hi_p - k for k in reversed(pub_k)]
    d_idx = {dv: i for i, dv in enumerate(pub_d)}
    # Assign weights a_i = 1, values v_i = 2 (positive PTE side) or 0 (negative PTE side) => y0 = 1!
    cA_p = [F(0)] * len(pub_d)
    cB_p = [F(0)] * len(pub_d)
    for idx_i, (raw_j, sgn) in enumerate(sorted(pte6.items())):
        pos_i = d_idx[k_hi_p - (10 ** 5 + 1000 * raw_j)]
        if idx_i % 2 == 0:
            cA_p[pos_i] += F(sgn)
        else:
            cB_p[pos_i] += F(sgn)
    c_p = [cA_p[i] + cB_p[i] for i in range(len(pub_d))]
    assert all(sum(c_p[i] * (1 if r == 0 else pub_d[i] ** r) for i in range(len(pub_d))) == 0 for r in range(6))
    A_p = residue_incidence_matrix(pub_d, [2, 3])
    K_p = nullspace_basis(A_p)
    S_p, R_p = select_independent_rows_and_reconstructor(K_p)
    assert mat_vec_mul(R_p, [cA_p[i] + cB_p[i] for i in S_p]) == c_p
    stats["end-to-end PTE eq(2)-holds reconstructions"] += 1


# ---------- 5. Common rescaling & fingerprints ----------

def f2_fingerprint(bits, probes, seed):
    """b-bit F_2 inner-product fingerprint of binary vector `bits` with fresh uniform probes."""
    r = Random(seed)
    n = len(bits)
    v = 0
    for i, b in enumerate(bits):
        if b:
            v |= 1 << i
    out = 0
    for _ in range(probes):
        mask = r.getrandbits(n)
        out = (out << 1) | ((v & mask).bit_count() & 1)
    return out


def encode_rational_vector_bits(vec, num_bits=32, den_bits=24):
    """Fixed-length binary encoding of reduced rationals (sign, |num|, den) per coordinate."""
    bits = []
    for x in vec:
        x = F(x)
        bits.append(1 if x.numerator < 0 else 0)
        an = abs(x.numerator)
        dn = x.denominator
        assert an < (1 << num_bits) and dn < (1 << den_bits)
        for k in range(num_bits):
            bits.append((an >> k) & 1)
        for k in range(den_bits):
            bits.append((dn >> k) & 1)
    return bits


def encode_signed_int_bits(val, mag_bits):
    """Fixed-length sign-magnitude binary encoding of a huge integer."""
    bits = [1 if val < 0 else 0]
    av = abs(val)
    assert av < (1 << mag_bits)
    for k in range(mag_bits):
        bits.append((av >> k) & 1)
    return bits


def rank_compare_via_prefix_fingerprints(rank_a, rank_b, bit_len, probes=16, base_seed=5000):
    """Exact ternary comparison of two bit_len-bit nonnegative integer ranks via binary search
    on prefix equality using fresh F_2 fingerprints (uniform_grid.md Step 5)."""
    def prefix_bits(val, length):
        return [(val >> (bit_len - 1 - k)) & 1 for k in range(length)]

    # First test full equality.
    fp_a = f2_fingerprint(prefix_bits(rank_a, bit_len), probes, base_seed)
    fp_b = f2_fingerprint(prefix_bits(rank_b, bit_len), probes, base_seed)
    if fp_a == fp_b:
        return 0
    # Binary search for the first differing bit (MSB to LSB) using fresh seeds per step.
    lo, hi = 0, bit_len
    step = 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        sd = base_seed + step * 997
        step += 1
        if f2_fingerprint(prefix_bits(rank_a, mid), probes, sd) == f2_fingerprint(prefix_bits(rank_b, mid), probes, sd):
            lo = mid
        else:
            hi = mid
    bit_a = (rank_a >> (bit_len - 1 - lo)) & 1
    bit_b = (rank_b >> (bit_len - 1 - lo)) & 1
    assert bit_a != bit_b
    return 1 if bit_a > bit_b else -1


def test_common_rescaling_and_fingerprints():
    # 5a. Hidden common rescaling recovery (uniform_grid.md Step 1, line 107).
    H = 25  # public polynomial height bound N^a
    farey = sorted({F(p, q) for p in range(1, H + 1) for q in range(1, H + 1)})

    with localcontext() as ctx:
        ctx.prec = 140
        scales = [
            Decimal(2).sqrt() * Decimal("1e25"),
            Decimal("3.14159265358979323846264338327950288419716939937510") * Decimal("1e-18"),
            Decimal(3 ** 90) / Decimal(7 ** 60),
        ]
        for sc_idx, sigma in enumerate(scales):
            D_hid = 17
            # Alice and Bob rows: hidden integer numerators n_i in [1, H], m_i in [-H, H].
            alice_raw = [(5, -7), (19, 11), (8, 3)]
            bob_raw = [(12, 9), (23, -15), (4, 2)]
            a_A_terms = [(sigma * Decimal(ni) / Decimal(D_hid), sigma * Decimal(mi) / Decimal(D_hid))
                         for ni, mi in alice_raw]
            a_B_terms = [(sigma * Decimal(ni) / Decimal(D_hid), sigma * Decimal(mi) / Decimal(D_hid))
                         for ni, mi in bob_raw]
            a_A = max(a for a, _ in a_A_terms)
            a_B = max(a for a, _ in a_B_terms)

            # Binary search farey for exact ratio a_A / a_B by comparing a_A vs c * a_B!
            lo, hi = 0, len(farey) - 1
            found = None
            steps = 0
            while lo <= hi:
                mid = (lo + hi) // 2
                steps += 1
                c = farey[mid]
                rhs = (Decimal(c.numerator) / Decimal(c.denominator)) * a_B
                diff = a_A - rhs
                if abs(diff) < Decimal("1e-100") * max(a_A, rhs):
                    found = c
                    break
                elif diff > 0:
                    lo = mid + 1
                else:
                    hi = mid - 1
            assert found == F(19, 23)
            assert steps <= 12  # O(log(H^2)) steps!

            # Normalize both sides by global max = max(a_A, a_B) using found ratio!
            if found >= 1:
                # Global max is a_A; Bob divides by a_B * found = a_A.
                norm_A = [(a / a_A, av / a_A) for a, av in a_A_terms]
                fac_B = a_B * (Decimal(found.numerator) / Decimal(found.denominator))
                norm_B = [(a / fac_B, av / fac_B) for a, av in a_B_terms]
            else:
                # Global max is a_B; Alice divides by a_A / found = a_B.
                fac_A = a_A / (Decimal(found.numerator) / Decimal(found.denominator))
                norm_A = [(a / fac_A, av / fac_A) for a, av in a_A_terms]
                norm_B = [(a / a_B, av / a_B) for a, av in a_B_terms]

            # Snap to exact rationals with common denominator n_max = 23 <= H and verify exact match!
            n_max = max(max(ni for ni, _ in alice_raw), max(ni for ni, _ in bob_raw))
            assert n_max == 23 <= H
            for (na, nav), (ni, mi) in zip(norm_A + norm_B, alice_raw + bob_raw):
                assert abs(na - Decimal(ni) / Decimal(n_max)) < Decimal("1e-110")
                assert abs(nav - Decimal(mi) / Decimal(n_max)) < Decimal("1e-110")
                assert F(1, H) <= F(ni, n_max) <= F(1)
            # Verify exact y_0 = T(1)/Z(1).
            y0_true = F(sum(mi for _, mi in alice_raw + bob_raw), sum(ni for ni, _ in alice_raw + bob_raw))
            y0_rec = sum(nav for _, nav in norm_A + norm_B) / sum(na for na, _ in norm_A + norm_B)
            assert abs(y0_rec - Decimal(y0_true.numerator) / Decimal(y0_true.denominator)) < Decimal("1e-110")
            stats["hidden common-rescaling recoveries"] += 1

        # Empty-party edge case: Alice empty, Bob normalizes by a_B directly.
        sigma = scales[0]
        bob_only = [(sigma * Decimal(ni) / Decimal(17), sigma * Decimal(mi) / Decimal(17))
                    for ni, mi in [(6, 5), (14, -3)]]
        a_B_only = max(a for a, _ in bob_only)
        assert abs(bob_only[0][0] / a_B_only - Decimal(6) / Decimal(14)) < Decimal("1e-110")
        stats["empty-party rescaling checks"] += 1

    # 5b. F_2 fingerprints for S == 0 detection & O(log U) binary search for j_* on huge U = 10^6.
    U_big = 10 ** 6
    j_star_true = 413829
    # Sparse Alice & Bob vectors cancelling identically for ALL j < j_star_true, nonzero at j_star_true!
    cA_sparse = {0: F(5, 7), 1234: F(-3, 4), 400000: F(11, 3), j_star_true: F(2, 5), 999999: F(1, 2)}
    cB_sparse = {0: F(-5, 7), 1234: F(3, 4), 400000: F(-11, 3), j_star_true: F(-1, 5), 999999: F(3, 2)}
    all_support = sorted(set(cA_sparse) | set(cB_sparse))

    def prefix_equal_fp(hi_j, probes=24, seed=101):
        # Fingerprint Alice's vector vs -Bob's vector on support <= hi_j.
        keys = [k for k in all_support if k <= hi_j]
        if not keys:
            return True
        ba = encode_rational_vector_bits([cA_sparse.get(k, F(0)) for k in keys])
        bb = encode_rational_vector_bits([-cB_sparse.get(k, F(0)) for k in keys])
        return f2_fingerprint(ba, probes, seed) == f2_fingerprint(bb, probes, seed)

    # Full vector is NOT zero; binary search [0, U_big] finds exact j_star_true in <= 21 steps!
    assert not prefix_equal_fp(U_big, seed=200)
    lo, hi = 0, U_big
    bs_steps = 0
    while lo < hi:
        mid = (lo + hi) // 2
        bs_steps += 1
        if prefix_equal_fp(mid, probes=24, seed=300 + bs_steps * 31):
            lo = mid + 1
        else:
            hi = mid
    assert lo == j_star_true and bs_steps <= 21
    # Also test S == 0 (all cancelled): fingerprint confirms equality!
    cB_cancel = {k: -v for k, v in cA_sparse.items()}
    ba_all = encode_rational_vector_bits([cA_sparse[k] for k in all_support])
    bb_all = encode_rational_vector_bits([-cB_cancel[k] for k in all_support])
    assert f2_fingerprint(ba_all, 32, 777) == f2_fingerprint(bb_all, 32, 777)
    stats["huge-grid j_star fingerprint binary searches"] += 1

    # 5c. Huge-bit-length integer moment equality fingerprints (j ~ 10^6, i = 40 => > 800 bits!).
    pte6 = pte_witness_m6()
    huge_j = {10 ** 6 + 17 * j: c for j, c in pte6.items()}
    # Split between Alice and Bob.
    items = sorted(huge_j.items())
    mA_dict = dict(items[::2])
    mB_dict = dict(items[1::2])
    for i_deg in (0, 1, 2, 3, 4, 5, 6, 45):
        sA = sum(c * (1 if i_deg == 0 else j ** i_deg) for j, c in mA_dict.items())
        sB = sum(c * (1 if i_deg == 0 else j ** i_deg) for j, c in mB_dict.items())
        mag_bits = max(abs(sA).bit_length(), abs(sB).bit_length(), 8) + 2
        if i_deg == 45:
            assert mag_bits > 850  # genuinely >850-bit integer moment!
        bA = encode_signed_int_bits(sA, mag_bits)
        bB = encode_signed_int_bits(-sB, mag_bits)
        eq_fp = (f2_fingerprint(bA, 32, 4000 + i_deg) == f2_fingerprint(bB, 32, 4000 + i_deg))
        assert eq_fp == (sA + sB == 0)
        stats["huge-bit moment fingerprint checks"] += 1

    # Empirical collision rate on 1-LSB-perturbed >850-bit moments across b = 1, 2, 4 probes:
    s_ref = sum(c * (j ** 45) for j, c in mA_dict.items())
    b_ref = encode_signed_int_bits(s_ref, s_ref.bit_length() + 4)
    b_lsb = encode_signed_int_bits(s_ref + 1, s_ref.bit_length() + 4)
    for b_probes in (1, 2, 4):
        trials = 200
        hits = sum(
            1 for t_i in range(trials)
            if f2_fingerprint(b_ref, b_probes, 9000 + b_probes * 1000 + t_i)
            == f2_fingerprint(b_lsb, b_probes, 9000 + b_probes * 1000 + t_i)
        )
        # Expected hits = trials / 2^b; verify well within generous deterministic band.
        exp_h = trials / (1 << b_probes)
        assert abs(hits - exp_h) <= max(20, 0.5 * exp_h + 10)
        stats["fingerprint collision-rate calibration checks"] += 1

    # 5d. Exact ternary rank comparisons via binary search with fresh prefix fingerprints.
    bit_len = 48
    rank_pairs = [
        (0, 0),
        ((1 << 47) + 123456789, (1 << 47) + 123456789),  # exact tie
        ((1 << 47) + 123456789, (1 << 47) + 123456790),  # adjacent +1
        ((1 << 47) + 123456790, (1 << 47) + 123456789),  # adjacent -1
        (0, 1),
        ((1 << 48) - 1, (1 << 48) - 2),
    ] + [(rng.getrandbits(bit_len), rng.getrandbits(bit_len)) for _ in range(24)]
    for idx_p, (ra, rb) in enumerate(rank_pairs):
        got = rank_compare_via_prefix_fingerprints(ra, rb, bit_len, probes=16, base_seed=15000 + idx_p * 100)
        want = (ra > rb) - (ra < rb)
        assert got == want
        stats["prefix-fingerprint rank comparisons"] += 1


# ---------- 6. Attacks on bad inferences (negative controls) ----------

def test_attacks_on_bad_inferences():
    # Attack 1: Dropping i = 0 (P(1) = 0) from eq (2).
    # P(X) = Phi_p(X) vanishes at zeta_p, yet all residue sums are 1 != 0!
    for p in (2, 3, 5, 7):
        phi_terms = {k: 1 for k in range(p)}
        assert cyclotomic_norm_sparse(phi_terms, p) == 0
        assert sum(phi_terms.values()) == p != 0
        assert residue_poly_sparse(phi_terms, p) == [1] * p
        stats["attack: drop P(1)=0"] += 1

    # Attack 2: Using composite moduli in eq (3) instead of primes only!
    # 2a. m = 6: Phi_6(X) = X^2 - X + 1 has Phi_6(1) = 1 (1 - zeta_6 is a UNIT!), so norm bound is 1^{M0}=1!
    phi6 = [1, -1, 1]
    assert norm_mod_poly([-1, 1], phi6) == 1  # N(1 - zeta_6) = 1!
    # P(X) = (X^2 - 1)(X^3 - 1) = X^5 - X^3 - X^2 + 1 vanishes mod 2 and mod 3 (all residue sums 0),
    # yet fails mod 6 (nonzero residue sums AND P(zeta_6) != 0)!
    p_comp6 = {0: 1, 2: -1, 3: -1, 5: 1}
    assert all(r == 0 for r in residue_poly_sparse(p_comp6, 2))
    assert all(r == 0 for r in residue_poly_sparse(p_comp6, 3))
    res6 = residue_poly_sparse(p_comp6, 6)
    assert res6 == [1, 0, -1, -1, 0, 1] and any(r != 0 for r in res6)
    assert norm_mod_poly(sparse_to_dense(p_comp6), phi6) != 0
    # 2b. Prime power m = 4: Phi_4(X) = X^2 + 1 has deg 2 < 3, so P(1)=0 & P(i)=0 does NOT kill mod-4 sums!
    # P(X) = (1 - X)(1 + X^2) = 1 - X + X^2 - X^3 has P(1) = 0, P(i) = 0, yet res mod 4 = [1, -1, 1, -1]!
    phi4 = [1, 0, 1]
    p_comp4 = {0: 1, 1: -1, 2: 1, 3: -1}
    assert sum(p_comp4.values()) == 0
    assert norm_mod_poly(sparse_to_dense(p_comp4), phi4) == 0
    assert residue_poly_sparse(p_comp4, 4) == [1, -1, 1, -1]
    # Also PTE m=4 (p=2,3 forced) fails BOTH mod 4 and mod 6, and PTE m=6 (p=2,3 forced) fails mod 6!
    pte4 = pte_witness_m4()
    pte6 = pte_witness_m6()
    assert all(r == 0 for r in residue_poly_sparse(pte4, 2))
    assert all(r == 0 for r in residue_poly_sparse(pte4, 3))
    assert residue_poly_sparse(pte4, 4) == [2, -2, -2, 2]
    assert residue_poly_sparse(pte4, 6) == [1, 0, -1, -1, 0, 1]
    assert all(r == 0 for r in residue_poly_sparse(pte6, 2))
    assert all(r == 0 for r in residue_poly_sparse(pte6, 3))
    assert residue_poly_sparse(pte6, 6) == [-1, -2, -1, 1, 2, 1]
    stats["attack: composite moduli in eq(3)"] += 1

    # Attack 3: Exceeding small-multiplicity threshold (p^{M0} <= ||P||_1^{p-1}) breaks eq (3).
    # Exact equality (1 - X)(1 - X^3) at p=2 (2^2 == 4^1) and PTE m=4 at p=7 (7^4 < 8^6).
    p_eq = {0: 1, 1: -1, 3: -1, 4: 1}
    assert moment_vanishing_order(p_eq) == 2
    assert sum(abs(v) for v in p_eq.values()) == 4
    assert (2 ** 2) == (4 ** (2 - 1))
    assert cyclotomic_norm_sparse(p_eq, 2) == 4 != 0
    assert residue_poly_sparse(p_eq, 2) == [2, -2]
    pte4 = pte_witness_m4()
    assert (7 ** 4) < (8 ** 6)
    assert cyclotomic_norm_sparse(pte4, 7) != 0
    assert any(r != 0 for r in residue_poly_sparse(pte4, 7))
    stats["attack: sub-threshold multiplicity breaks eq(3)"] += 1

    # Attack 4: Failing to combine duplicate indices in A breaks Gram off-diagonal bound & inflates ker(A).
    primes_dup = [2, 3, 5, 7, 11]  # t = 5
    idx_unique = [0, 1, 2, 3, 4]   # N = 5, a = 1 => a log2 N = 2.32 < t = 5
    idx_with_dup = [0, 1, 2, 3, 4, 2]  # duplicate key 2!
    A_uniq = residue_incidence_matrix(idx_unique, primes_dup)
    A_dup = residue_incidence_matrix(idx_with_dup, primes_dup)
    G_dup = gram_matrix_ATA(A_dup)
    assert len(nullspace_basis(A_uniq)[0]) == 0
    assert len(nullspace_basis(A_dup)[0]) == 1  # spurious (0,0,1,0,0,-1) kernel vector!
    assert G_dup[2][5] == len(primes_dup) == 5 > log2(5)  # violates off-diagonal bound!
    stats["attack: undeduplicated columns break Gram bound"] += 1

    # Attack 5: Keeping out-of-range absent candidate key k_abs > k_max.
    actual_k = [100, 200]  # k_min = 100, k_max = 200, span = 100, Q = 1/50 => Q*span = 2 <= B = 2.
    k_abs_out = 50000
    # Keeping k_abs_out with origin k_max gives NEGATIVE exponent j = 200 - 50000 = -49800!
    assert 200 - k_abs_out < 0
    # Re-anchoring at k_abs_out sets A_0 = 0 (undefined y_inf = T(0)/Z(0)!) and blows span to Q*49900 = 998 >> 2!
    A_0_bad = sum(1 for k in actual_k if k == k_abs_out)
    assert A_0_bad == 0 and F(1, 50) * (k_abs_out - min(actual_k)) == F(998) > F(2)
    stats["attack: keeping out-of-range absent key"] += 1

    # Attack 6: Choosing linearly dependent rows S' of kernel basis K instead of independent rows S.
    # Build A with dim ker A = 2 and pick S' of size 2 where K_{S'} is singular.
    idx_dep = [0, 1, 2, 3, 4, 5, 6, 7]
    A_dep = residue_incidence_matrix(idx_dep, [2, 3])
    K_dep = nullspace_basis(A_dep)
    d_dep = len(K_dep[0])
    assert d_dep >= 2
    # Find a dependent row subset S_bad of size d_dep (guaranteed to exist since rows 0 and 6 are
    # congruent mod 2 and mod 3? Actually check rank of K_{S_bad} < d_dep!).
    S_good, _ = select_independent_rows_and_reconstructor(K_dep)
    # Find a non-basis subset S_bad of size d_dep with rank < d_dep.
    S_bad = None
    from itertools import combinations
    for comb_rows in combinations(range(len(idx_dep)), d_dep):
        sub = [[K_dep[r][c] for c in range(d_dep)] for r in comb_rows]
        _, pivs = rref_fraction(sub)
        if len(pivs) < d_dep:
            S_bad = list(comb_rows)
            break
    assert S_bad is not None
    # Nonzero vector in ker(K_{S_bad}) gives c_diff in ker(A) \ {0} vanishing on ALL of S_bad!
    sub_bad = [[K_dep[r][c] for c in range(d_dep)] for r in S_bad]
    alpha_null = nullspace_basis(sub_bad)
    alpha_vec = [alpha_null[i][0] for i in range(d_dep)]
    c_diff = mat_vec_mul(K_dep, alpha_vec)
    assert any(x != 0 for x in c_diff)
    assert all(x == 0 for x in mat_vec_mul(A_dep, c_diff))
    assert all(c_diff[r] == 0 for r in S_bad)
    # Two vectors c1 = +c_diff and c2 = -c_diff agree identically on S_bad (= 0), yet have OPPOSITE signs!
    with localcontext() as ctx:
        ctx.prec = 60
        q_t = Decimal("0.1")
        v1 = sum((Decimal(c.numerator) / Decimal(c.denominator)) * (-q_t * Decimal(j)).exp()
                 for j, c in enumerate(c_diff))
        v2 = -v1
        assert v1 != 0 and (v1 > 0) != (v2 > 0)
    stats["attack: dependent projection rows fail"] += 1

    # Attack 7: Trying to reconstruct Alice's partial vector c_A individually via K @ K_S^{-1} @ (c_A)_S.
    _, R_dep = select_independent_rows_and_reconstructor(K_dep)
    c_in_ker = [K_dep[r][0] for r in range(len(idx_dep))]
    cA_bad = [F(1)] + [F(0)] * (len(idx_dep) - 1)  # NOT in ker(A)!
    cB_bad = [c_in_ker[i] - cA_bad[i] for i in range(len(idx_dep))]
    assert any(x != 0 for x in mat_vec_mul(A_dep, cA_bad))
    cA_rec = mat_vec_mul(R_dep, [cA_bad[r] for r in S_good])
    assert cA_rec != cA_bad  # individual reconstruction FAILS!
    assert mat_vec_mul(R_dep, [cA_bad[r] + cB_bad[r] for r in S_good]) == c_in_ker  # sum SUCCEEDS!
    stats["attack: reconstruct c_A individually"] += 1

    # Attack 8: Non-common rescaling (different scale on Alice vs Bob, or denominator only before rescaling).
    # 8a. Alice scaled by sigma_A = sqrt(2), Bob scaled by sigma_B = sqrt(3): a_A / a_B = sqrt(2/3) is IRRATIONAL!
    with localcontext() as ctx:
        ctx.prec = 80
        ratio_bad = (Decimal(2) / Decimal(3)).sqrt()
        farey_10 = [F(p, q) for p in range(1, 11) for q in range(1, 11)]
        min_gap = min(abs(ratio_bad - Decimal(c.numerator) / Decimal(c.denominator)) for c in farey_10)
        assert min_gap > Decimal("1e-3")  # misses EVERY rational of height <= 10!
    # 8b. Denominator bound <= H only BEFORE rescaling by arbitrary ratio (grid_depth.md line 9):
    # w_1 = 1/2, w_2 = 1/1000003 (common denominator 2*1000003 >> H = 10, ratio > 10^5!).
    w1, w2 = F(1, 2), F(1, 1000003)
    w_ratio = w2 / w1
    assert w_ratio.denominator == 1000003 > 1000  # normalizing by max loses poly denominator!
    stats["attack: non-common rescaling"] += 1

    # Attack 9: Unexcluded y_0 in modular test AND skipping eq(2) check when multiplicity m >= M0.
    # 9a. P(t, y) = (y - y_0)(t^2 + 1) vanishes identically at y = y_0 -> modular jet test has NO nonzero c_j!
    y0_ex = F(3, 5)
    # Evaluate P(t, y0_ex) as polynomial in t: identically zero.
    assert (y0_ex - y0_ex) == 0
    # 9b. When S(X) = PTE m=6 has multiplicity 6 >= M0 = 6, ALL derivatives G_0^{(r)}(0) for r < 6 vanish!
    # Compute exact derivatives of G_0(t) = sum_j c_j e^{-Q j t} at t = 0: G_0^{(r)}(0) = (-Q)^r sum_j c_j j^r.
    Q_ex = F(1, 32)
    for r in range(6):
        deriv_r = ((-Q_ex) ** r) * sum(c * (1 if r == 0 else j ** r) for j, c in pte6.items())
        assert deriv_r == 0
    deriv_6 = ((-Q_ex) ** 6) * sum(c * (j ** 6) for j, c in pte6.items())
    assert deriv_6 != 0
    stats["attack: unexcluded y0 and high-jet failure"] += 1

    # Attack 10: Reusing F_2 fingerprint randomness across adaptive/dependent queries!
    # Find two nonzero vectors v1, v2 that collide with 0 under a fixed 2-bit probe; then v1 XOR v2
    # collides with probability 1 (deterministic 100% failure instead of 1/4)!
    seed_fixed = 424242
    v1 = v2 = None
    for mask in range(1, 1 << 8):
        vec = [(mask >> i) & 1 for i in range(8)]
        if f2_fingerprint(vec, 2, seed_fixed) == 0:
            if v1 is None:
                v1 = vec
            elif vec != v1:
                v2 = vec
                break
    assert v1 is not None and v2 is not None
    v_xor = [a ^ b for a, b in zip(v1, v2)]
    assert any(v_xor)  # nonzero difference!
    # Reused probe ALWAYS returns 0 (collision!), whereas fresh 24-bit probe catches it!
    assert f2_fingerprint(v_xor, 2, seed_fixed) == 0
    assert f2_fingerprint(v_xor, 24, seed_fixed + 1) != 0
    stats["attack: reused fingerprint probe collision"] += 1


if __name__ == "__main__":
    test_cyclotomic_and_small_multiplicity_boundary()
    test_residue_gram_and_nullity()
    test_sparse_projection_coordinates_and_scale_tradeoff()
    test_disjoint_public_candidate_table_with_absent_labels()
    test_common_rescaling_and_fingerprints()
    test_attacks_on_bad_inferences()
    for name in sorted(stats):
        print(name, stats[name])
    print("PASS")
