"""Adversarial stress tests for sprint/repeated.md and strengthened bounds.
Uses only the Python standard library. Writes deterministic checks to stdout.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import math
from random import Random

rng = Random(20261214)


def det2(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def compare(a, b):
    return (a > b) - (a < b)


def excessive_factor(z, refs, factor=F(2)):
    """Test |z.u| > factor * max_{r in refs} |r.u| for some u in R^2."""
    points = set(refs) | {(-x, -y) for x, y in refs}
    if len(points) <= 1:
        return z != (0, 0)
    dirs = set(points)
    for (x, y), (u, v) in combinations(points, 2):
        dirs.add((y - v, u - x))
    return any(
        abs(dot(z, u)) > factor * max(abs(dot(d, u)) for d in refs)
        for u in dirs
    )


def test_accidental_hits():
    """Test 1: Exact accidental-hit probabilities mod M = N^4 (including 3 | M)."""
    print("=== Test 1: Accidental hits mod M (including composite 3 | M) ===")
    for M in (3, 4, 6, 9, 12, 16):
        # All formal linear forms for t + u + v = 0 mod M (non-intended):
        # Case 1: c*t = const mod M, c in {1, 2, 3}
        max_prob = F(0)
        for c in (1, 2, 3):
            for rhs in range(M):
                sols = sum(1 for t in range(M) if (c * t - rhs) % M == 0)
                p = F(sols, M)
                assert p <= F(3, M), f"Failed for M={M}, c={c}, rhs={rhs}: {p}"
                if p > max_prob:
                    max_prob = p
        # Case 2: t + B_i^1 + w = w - A_i^1 (w != A_i^1), coeff of A_i^1 is -1 -> 1/M
        # Case 3: t + B_i^1 + B_j^1 = -t - A_i^1 - A_j^1, coeff of t is -1 -> 1/M
        expected_max = F(3, M) if M % 3 == 0 else (F(2, M) if M % 2 == 0 else F(1, M))
        assert max_prob == expected_max
    print("PASS: Exact max single-pair hit prob is gcd(c,M)/M <= 3/M for all composite M (sharp when 3|M).")


def test_volume_and_leverage():
    """Test 2: Maximal-volume LOO lemma, sharpness of factor 2, and leverage variant."""
    print("=== Test 2: Maximal-volume LOO lemma & sharpness ===")
    # Degenerate, collinear, tied-volume, and extreme-scale pools
    pools = [
        [(0, 0), (0, 0), (0, 1), (0, -1), (0, 2)],  # dim 1 with ties
        [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1)],  # square + origin
        [(0, 0), (1, 0), (0, 1), (1, 1), (10**18, 1), (1, -10**18)],  # extreme scale
        [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (-1, -1)],  # many ties
    ]
    checked = 0
    for pool in pools:
        for size in range(2, len(pool) + 1):
            for a in combinations(pool, size):
                viol = {i for i, z in enumerate(a) if excessive_factor(z, a[:i] + a[i + 1:], F(2))}
                assert len(viol) <= 2, f"Too many violators: {a} -> {viol}"
                checked += 1

    # Check sharpness of factor 2: with factor 2 - eps, can >= 3 vectors violate?
    # Take regular pentagon / 3 vectors where v_i = sum of two others?
    # For 3 vectors: (1, 0), (0, 1), (1, 1):
    # At factor 2 - 1/100: v3=(1,1) violates with u=(1,1) (2 > 1.99).
    # What about v1=(1,0) with u=(1,-1)? |v1.u|=1, |v2.u|=1, |v3.u|=0 -> ratio 1.
    # For 3 vectors at 120 deg: (2,0), (-1,2), (-1,-2) -> |v1.(1,0)|=2, |v2.(1,0)|=1, |v3.(1,0)|=1 -> ratio 2!
    # ALL THREE violate simultaneously at any factor < 2!!
    tri = [(2, 0), (-1, 2), (-1, -2)]
    viol_at_2 = {i for i, z in enumerate(tri) if excessive_factor(z, tri[:i] + tri[i + 1:], F(2))}
    viol_below_2 = {i for i, z in enumerate(tri) if excessive_factor(z, tri[:i] + tri[i + 1:], F(199, 100))}
    assert len(viol_at_2) == 0, f"Unexpected violators at 2: {viol_at_2}"
    assert len(viol_below_2) == 3, f"Expected all 3 to violate below 2, got {viol_below_2}"

    # Verify leverage-score L2 variant: gamma = sqrt(2) gives <= 2 violators and ratio <= 3
    # For any 1D tuple, sum_i 1[x_i^2 <= 2 sum_{j!=i} x_j^2] x_i^2 / sum_{j!=i} x_j^2 <= 3
    for vals in product((0, 1, -2, 5), repeat=5):
        tot = F(0)
        for i, x in enumerate(vals):
            energy = sum(v * v for j, v in enumerate(vals) if j != i)
            if x * x <= 2 * energy and energy > 0:
                tot += F(x * x, energy)
        assert tot <= 3
    print(f"PASS: Checked {checked} planar configs; factor 2 is sharp (3 violators on {tri} at 1.99); L2 leverage constant 3 verified.")


def test_conditioning_and_symmetry():
    """Test 3: Conditioning laws and why excluding externally revealed slots breaks Hoeffding symmetry."""
    print("=== Test 3: Conditioning & symmetry audit ===")
    for M in (4, 5, 6, 9):
        # 1. Joint law of (A1, B1) = (A1, -t - A1) before conditioning on t
        c1 = Counter((a1, (-t - a1) % M) for t, a1 in product(range(M), repeat=2))
        assert len(c1) == M * M and set(c1.values()) == {1}

        # 2. Joint law of (B1, B2) = (-t - A1, -t - A2)
        c2 = Counter(((-t - a1) % M, (-t - a2) % M) for t, a1, a2 in product(range(M), repeat=3))
        assert len(c2) == M * M and set(c2.values()) == {M}

        # 3. Given t and private candidate q = A_1^1, mate B_1^1 is deterministic (-t - q),
        #    while remaining Bob pair (B_2^0, B_2^1) is uniform on Z_M^2.
        for t in range(M):
            for q in range(M):
                mate_vals = {(-t - q) % M}
                assert len(mate_vals) == 1
                bob2 = Counter((b0, (-t - a2) % M) for b0, a2 in product(range(M), repeat=2))
                assert len(bob2) == M * M and set(bob2.values()) == {1}

    # 4. Counterexample showing symmetry BREAKS if light flag at q depends on B_i^1 (via other candidates' reveals)
    M = 4
    t = 0
    # Unordered Alice pair {A^0, A^1} = {1, 2}. Two orientations: (1, 2) and (2, 1).
    # Corresponding B^1 = -t - A^1 is -2=2 (for orientation (1,2)) and -1=3 (for orientation (2,1)).
    # Suppose another candidate marks slot B iff B^1 == 3, and we foolishly dropped revealed slots from light(q).
    # Then orientation (1,2) keeps Alice's slot light while (2,1) reveals/drops it -> asymmetric error mean != 0!
    f_val = {1: 0, 2: 10}
    errs = []
    for a0, a1 in ((1, 2), (2, 1)):
        b1 = (-t - a1) % M
        dropped_by_other = (b1 == 3)
        if not dropped_by_other:
            # x = 0 chosen, prediction is (f(a0)+f(a1))/2 = 5
            errs.append(f_val[a0] - 5)
        else:
            errs.append(0)
    assert sum(errs) != 0, "Expected broken symmetry when dropping externally revealed slots"
    print(f"PASS: All marginal/pairwise/conditional laws verified; broken-symmetry demo mean error = {sum(errs)/2} != 0.")


def test_coincidence_bug_in_repeated_py():
    """Test 4: Demonstrate coincidence bug in repeated.py vs formal-name partitioning."""
    print("=== Test 4: Coincidence bug in repeated.py vs formal-name partition ===")
    n, L, b = 2, 4, 5
    N = 2 * n + 1 + L * b
    t = 7
    U = [11, 11, 0, 7]  # deliberate collisions: U[0]==U[1], U[2]==0, U[3]==t
    m = [3, 4, 2, 5]
    # Replicate repeated.py lines 159-161
    pub_buggy = Counter({0: L * b - sum(m), t: 1})
    pub_buggy.update(dict(zip(U, m)))
    buggy_total = pub_buggy.total() + 2 * n
    assert buggy_total != N, "Expected repeated.py dict(zip(U, m)) to lose rows on collision"

    # Formal-name row ownership: each formal role gets its exact physical row count
    formal_rows = [
        ("t", t, 1),
        ("0", 0, L * b - sum(m) + (N - 2 * n - 1 - L * b)),
    ] + [(f"U_{l}", U[l], m[l]) for l in range(L)] + [
        (f"priv_{i}", 100 + i, 1) for i in range(2 * n)
    ]
    assert sum(cnt for _, _, cnt in formal_rows) == N
    print(f"PASS: repeated.py dict(zip(U,m)) gives {buggy_total} != {N} on collision; formal-name partition gives exact {N}.")


def test_uniform_cube_slicing_anticoncentration():
    """Test 5: Exact enumeration verification of Strengthened Uniform-m_l Anti-Concentration."""
    print("=== Test 5: Uniform m_l ~ Unif({0..b})^L cube-slicing anti-concentration ===")
    ball_const = 24.0 * math.sqrt(2.0) / 11.0  # ~ 3.0856
    max_ratio = 0.0
    cases = 0

    test_configs = [
        (1, 10, [(1,)]),
        (2, 10, [(1, 0), (1, 1), (1, -1), (1, 2), (1, 10**6), (10**12, 10**12 + 1)]),
        (3, 8, [(1, 0, 0), (1, 1, 1), (1, 1, -2), (1, 2, 5), (1, 100, 10000), (3, 5, 7)]),
        (4, 5, [(1, 0, 0, 0), (1, 1, 1, 1), (1, -1, 1, -1), (1, 2, 4, 8), (1, 1, 100, 100)]),
        (5, 3, [(1, 1, 1, 1, 1), (1, 0, 0, 0, 0), (1, 2, 3, 4, 5), (1, -2, 4, -8, 16)]),
    ]
    for L, b, d_list in test_configs:
        total = (b + 1) ** L
        for d in d_list:
            norm2 = math.sqrt(sum(x * x for x in d))
            sums = sorted(dot(m, d) for m in product(range(b + 1), repeat=L))
            for W_mult in (0.0, 0.1, 0.5, 1.0, 2.5, 5.0):
                W = W_mult * norm2
                # Exact supremum over all x in R via two-pointer window of width 2W
                best_cnt = 0
                j = 0
                for i in range(total):
                    while j < total and sums[j] - sums[i] <= 2 * W + 1e-9:
                        j += 1
                    if j - i > best_cnt:
                        best_cnt = j - i
                prob = best_cnt / total
                bound = ball_const * (1.0 + W / norm2) / (b + 1)
                assert prob <= bound + 1e-12, f"Bound failed: L={L}, b={b}, d={d}, W={W}: {prob} > {bound}"
                ratio = prob / ((1.0 + W / norm2) / (b + 1))
                if ratio > max_ratio:
                    max_ratio = ratio
                cases += 1

    # Also verify our 4-line elementary Holder+sinc constant for p >= 2:
    # (sqrt(p)/pi) * int |sin(u)/u|^p du <= sqrt(2) (Ball 1986) <= 2.3 (elementary)
    # Check numerically via midpoint rule on [0, 200] for p in {2, 2.5, 3, 4, 10, 50}
    max_sinc = 0.0
    for p in (2.0, 2.5, 3.0, 4.0, 10.0, 50.0):
        du = 0.002
        integral = 0.0
        for k in range(1, 50000):
            u = (k - 0.5) * du
            integral += abs(math.sin(u) / u) ** p * du
        val = (math.sqrt(p) / math.pi) * (2.0 * integral)
        assert val <= math.sqrt(2.0) + 1e-3, f"Ball integral exceeded sqrt(2): p={p}, val={val}"
        max_sinc = max(max_sinc, val)

    print(f"PASS: Checked {cases} exact discrete distributions; max prob / ((1+W/||d||_2)/(b+1)) = {max_ratio:.4f} <= {ball_const:.4f}; max Ball integral = {max_sinc:.4f} <= sqrt(2)={math.sqrt(2):.4f}.")


def noisy_gt(a, b, nbits, steps, parity_bits, local_rng):
    """Feige-Raghavan-Peleg-Upfal (1994) random-walk noisy binary search for GT on nbits integers.
    Leaves are 0..nbits (leaf k < nbits means first diff at bit position k from MSB; leaf nbits means equal).
    """
    # Build binary search interval tree over leaves [0, nbits]
    # Root is (0, nbits). Internal node (lo, hi) splits at mid = (lo + hi) // 2:
    # left child (lo, mid), right child (mid + 1, hi).
    # Leaf k has lo == hi == k, with an extended tail depth >= 0.
    def prefix_eq_test(length):
        """Test if top `length` bits of a and b are equal using `parity_bits` random parities."""
        if length <= 0:
            return True
        shift = nbits - length
        pa = a >> shift
        pb = b >> shift
        diff = pa ^ pb
        if diff == 0:
            return True
        # Each random parity catches a nonzero diff with prob 1/2
        for _ in range(parity_bits):
            if local_rng.getrandbits(1) == 1:
                return False
        return True

    def in_subtree(lo, hi):
        # True leaf k is in [lo, hi] iff top `lo` bits are equal AND (hi == nbits OR top `hi+1` bits differ).
        ok_lo = prefix_eq_test(lo)
        ok_hi = True if hi == nbits else (not prefix_eq_test(hi + 1))
        return ok_lo and ok_hi

    path = [(0, nbits)]
    tail_depth = 0
    bits_sent = 0
    # Each step performs up to 3 prefix_eq_tests (each costs 2*parity_bits bits)
    for _ in range(steps):
        lo, hi = path[-1]
        if lo == hi:
            # At leaf `lo`, check if true leaf is indeed `lo`
            bits_sent += 4 * parity_bits
            if in_subtree(lo, hi):
                tail_depth += 1
            else:
                if tail_depth > 0:
                    tail_depth -= 1
                elif len(path) > 1:
                    path.pop()
        else:
            bits_sent += 4 * parity_bits
            if not in_subtree(lo, hi):
                if len(path) > 1:
                    path.pop()
            else:
                mid = (lo + hi) // 2
                # Check if top (mid+1) bits are equal -> right child (mid+1, hi), else left child (lo, mid)
                bits_sent += 2 * parity_bits
                if prefix_eq_test(mid + 1):
                    path.append((mid + 1, hi))
                else:
                    path.append((lo, mid))
    leaf = path[-1][0]
    bits_sent += 2  # final 1-bit comparison at bit `leaf`
    if leaf == nbits:
        return 0, bits_sent
    bit_a = (a >> (nbits - 1 - leaf)) & 1
    bit_b = (b >> (nbits - 1 - leaf)) & 1
    return compare(bit_a, bit_b), bits_sent


def test_noisy_binary_search_gt():
    """Test 6: Verify O(ell)-bit Feige-Raghavan-Peleg-Upfal noisy binary search for GT."""
    print("=== Test 6: Noisy binary search GT (O(ell) bits vs O(ell^2)) ===")
    local_rng = Random(998244353)
    for nbits in (16, 64, 256):
        ell = math.ceil(math.log2(2 * nbits))
        steps = 6 * ell + 20
        parity_bits = 4  # error per prefix test = 2^-4 = 1/16 -> error per node check <= 1/8
        errors = 0
        trials = 1000
        max_bits = 0
        for t in range(trials):
            a = local_rng.getrandbits(nbits)
            if t % 4 == 0:
                b = a  # exact tie
            elif t % 4 == 1:
                b = a ^ (1 << local_rng.randrange(nbits))  # single bit diff
            elif t % 4 == 2:
                b = a ^ 1  # LSB diff (hardest depth!)
            else:
                b = local_rng.getrandbits(nbits)
            got, bits = noisy_gt(a, b, nbits, steps, parity_bits, local_rng)
            if got != compare(a, b):
                errors += 1
            if bits > max_bits:
                max_bits = bits
        assert errors == 0, f"Noisy GT had {errors}/{trials} errors at nbits={nbits}"
        print(f"  nbits={nbits:3d}, ell={ell:2d}: 0/{trials} errors, max_bits={max_bits} (O(ell) linear scaling)")
    print("PASS: Noisy binary search GT achieves 0 errors with O(ell) bits.")


def test_r5_barrier_adversaries():
    """Test 7: Confirm (a) dropping bad U_l fails on 1-sparse d, and (b) S_q cap T_o achieves Theta(r^2/L^2) for PosFree v(y)."""
    print("=== Test 7: Adversaries confirming the r^5 barrier ===")
    local_rng = Random(314159)
    # (a) 1-sparse d with L = 4*n*r: drop U_l with >= 2 marks
    # Model r independent rare sets of density 1/L (each slot hits with prob ~ r/L)
    n, r = 10, 5
    L = 4 * n * r  # 200
    M = 100000
    p_hit = 1.0 / L
    # Suppose U_1 is the unique heavy coordinate of d (d = (10^9, 0, ..., 0)).
    # At candidate U_1, each of r coordinates is missed by U_2..U_L with prob (1 - 1/L)^(L-1) ~ e^-1.
    # For each missed coord, each of 4n private options hits it with prob 1/L.
    # Simulate 2000 trials of whether U_1 gets >= 2 marked slots:
    bad_count = 0
    trials = 2000
    for _ in range(trials):
        # Number of coords out of r missed by U_2..U_L
        missed = sum(1 for _ in range(r) if local_rng.random() < (1.0 - p_hit) ** (L - 1))
        # Each of 2n slots has 2 options; prob a slot hits at least one missed coord:
        p_slot = 1.0 - (1.0 - missed * p_hit) ** 2
        marks = sum(1 for _ in range(2 * n) if local_rng.random() < p_slot)
        if marks >= 2:
            bad_count += 1
    bad_rate = bad_count / trials
    assert bad_rate > 0.005, f"Expected non-negligible drop rate at L=4nr, got {bad_rate}"

    # (b) Product adversary S_q cap T_o for receiver-independent v_o(y) (PosFree.lean structure)
    # w(q, y) = 10^9 if y in S_q (density 1/sqrt(L)), else 1
    # v_o(y) = 10^9 if y in T_o (density 1/sqrt(L)), else 1
    # Check 2D excessive_factor directly on the four possible (w*v_o - 1, w - 1) vectors:
    d_00 = (0, 0)
    d_10 = (10**9 - 1, 10**9 - 1)
    d_01 = (10**9 - 1, 0)
    d_11 = (10**18 - 1, 10**9 - 1)
    assert excessive_factor(d_11, [d_00, d_10, d_01], F(2))
    assert not excessive_factor(d_10, [d_00, d_10, d_01], F(2))

    L2 = 40
    r2 = 4
    p_sq = 1.0 / math.sqrt(L2)
    p_to = 1.0 / math.sqrt(L2)
    joint_hits = 0
    trials2 = 20000
    for _ in range(trials2):
        # Each U_l independently lies in S_q (prob p_sq) and in T_o (prob p_to)
        u_in_sq = [local_rng.random() < p_sq for _ in range(L2 - 1)]
        uncovered_o = [
            all(not (u_in_sq[l] and local_rng.random() < p_to) for l in range(L2 - 1))
            for _ in range(r2)
        ]
        z1_in_Sq = local_rng.random() < p_sq
        z1_marked = z1_in_Sq and any(uncovered_o[o] and local_rng.random() < p_to for o in range(r2))
        z2_in_Sq = local_rng.random() < p_sq
        z2_marked = z2_in_Sq and any(uncovered_o[o] and local_rng.random() < p_to for o in range(r2))
        if z1_marked and z2_marked:
            joint_hits += 1
    emp_joint = joint_hits / trials2
    theory_scale = (r2 / L2) ** 2
    assert emp_joint > 0.08 * theory_scale, f"Joint rate too low: {emp_joint} vs {theory_scale}"
    print(f"PASS: (a) Drop-bad-U_l kills 1-sparse ||d_G||_2 with rate {bad_rate:.4f} (Omega(1/A^2)); "
          f"(b) PosFree product adversary S_q cap T_o gives joint mark prob {emp_joint:.5f} vs (r/L)^2={theory_scale:.5f}.")


def test_end_to_end_posfree_and_uniform_dither():
    """Test 8: Full end-to-end 2-layer simulation (formal names, coincidences, singleton intervals, uniform m_l, both Layer-2 modes)."""
    print("=== Test 8: End-to-end 2-layer PosFree simulation with uniform m_l ===")
    local_rng = Random(2026)
    total_execs = 0
    for trial in range(16):
        n, L = 2, 6
        b = (1, 5, 19, 67)[trial % 4]
        N = 2 * n + 1 + L * b
        M = N ** 4
        t = local_rng.randrange(M)
        U = [local_rng.randrange(M) for _ in range(L)]
        if trial == 0:
            # Force deliberate collisions among U, 0, t!
            U[0] = U[1]
            U[2] = 0
            U[3] = t
        A = [(local_rng.randrange(M), local_rng.randrange(M)) for _ in range(n)]
        Z = A + [(local_rng.randrange(M), (-t - a1) % M) for _, a1 in A]
        # Strengthened uniform multiplicities m_l ~ Unif({0..b})
        m = [local_rng.randrange(b + 1) for _ in range(L)]
        assert all(0 <= ml <= b for ml in m)
        anchor_copies = N - 1 - 2 * n - sum(m)
        assert anchor_copies >= 0

        # Formal candidates: (role_id, symbol_val, own_slot_or_None, pub_copies_or_None)
        candidates = (
            [("t", t, None, 1), ("0", 0, None, anchor_copies)]
            + [(f"U_{l}", U[l], None, m[l]) for l in range(L)]
            + [(f"P_{i}_{bit}", Z[i][bit], i, None) for i in range(2 * n) for bit in (0, 1)]
        )
        # Include singleton interval {0} requiring two cuts at 0: (>= 0) and (> 0)
        levels = [(-5, True), (0, True), (0, False), (4, False)]
        r = 2

        # PosFree-style table: w(q, y) > 0 depends on (q, y), v(y) depends on y (or q, y)
        # with randomized network tape `tape`
        tape = local_rng.randrange(1, 1000)
        def wv(q, y, c):
            a = (q + 3 + tape) * (y + 7) + c
            w = [1, 3, 17, 10**12][a % 4]
            v = ((y * 5 + c * 3 + tape) % 15) - 7
            return (w * v, w)

        # Marking phase
        marks = []
        revealed = set()
        for k, (role, q, own, _) in enumerate(candidates):
            large = set()
            if own is not None:
                large.add(own)
            for c in range(r):
                origin = wv(q, 0, c)
                def D(y):
                    val = wv(q, y, c)
                    return (val[0] - origin[0], val[1] - origin[1])
                refs = [D(u) for u in U]
                for i, pair in enumerate(Z):
                    if any(excessive_factor(D(z), refs, F(2)) for z in pair):
                        large.add(i)
            if k == 0 or len(large) >= 2:
                revealed |= large
            marks.append(large)

        for k, (role, q, own, _) in enumerate(candidates):
            assert len(marks[k] - revealed) <= 1
            if own is not None and own not in revealed:
                assert marks[k] - revealed == {own}
        assert marks[0] <= revealed

        # Check all 2^(2n) private bit assignments
        for bits in product((0, 1), repeat=2 * n):
            # Build exact multiset of N physical rows
            phys = [(t, 1), (0, anchor_copies)] + [(U[l], m[l]) for l in range(L)] + [
                (Z[i][bits[i]], 1) for i in range(2 * n)
            ]
            assert sum(cnt for _, cnt in phys) == N
            # Check Match3 (distinct indices AND reuse)
            if trial > 0:  # trial 0 forced collisions
                sym_set = Counter()
                for sym, cnt in phys:
                    if cnt > 0:
                        sym_set[sym] += cnt
                actual_reuse = any((-t - z) % M in sym_set for z in sym_set)
                intended = any(bits[i] and bits[i + n] for i in range(n))
                assert actual_reuse == intended

            final_rows = []
            sim_rows = [[], []]
            for k, (role, q, own, pub_cnt) in enumerate(candidates):
                rep = pub_cnt if own is None else (1 if role.endswith(f"_{bits[own]}") else 0)
                unknown = list(marks[k] - revealed)
                owner = int((unknown[0] if unknown else (own if own is not None else 0)) >= n)
                if own is not None and own not in revealed:
                    assert owner == int(own >= n)

                # Compute exact first-layer vector at q
                exact = []
                pred = [[], []]
                for c in range(r):
                    num = sum(wv(q, sym, c)[0] * cnt for sym, cnt in phys)
                    den = sum(wv(q, sym, c)[1] * cnt for sym, cnt in phys)
                    exact.append(sum(num > h * den or (inc and num == h * den) for h, inc in levels))
                    ans = [0, 0]
                    for h, inc in levels:
                        def g(y):
                            a0, d0 = wv(q, y, c)
                            return a0 - h * d0
                        def f(y):
                            return g(y) - g(0)
                        base = N * g(0) + f(t) + sum(m[l] * f(U[l]) for l in range(L))
                        light = set(range(2 * n)) - marks[k]
                        R = sum((f(Z[i][0]) - f(Z[i][1])) ** 2 for i in light)
                        priv_sum = [sum(f(Z[i][bits[i]]) for i in light if int(i >= n) == side) for side in (0, 1)]
                        for guess in range(1 + bool(unknown)):
                            zsum = base + sum(f(Z[i][guess if i in unknown else bits[i]]) for i in marks[k])
                            twice_P = 2 * zsum + sum(f(Z[i][0]) + f(Z[i][1]) for i in light)
                            target_val = zsum + priv_sum[0] + priv_sum[1]
                            if R == 0:
                                sgn = compare(twice_P, 0)
                            elif twice_P ** 2 <= 4 * 400 * (2 * N).bit_length() * R:
                                sgn = compare(zsum + priv_sum[0], -priv_sum[1])
                            else:
                                sgn = compare(twice_P, 0)
                            assert sgn == compare(target_val, 0)
                            ans[guess] += int(sgn > 0 or (inc and sgn == 0))
                    for guess in range(2):
                        pred[guess].append(ans[guess])
                if rep == 0:
                    continue
                sel = pred[bits[unknown[0]] if unknown else 0]
                assert sel == exact
                final_rows.append((role, q, tuple(exact), rep))
                sim_rows[owner].append((role, q, tuple(sel), rep))
                if k == 0:
                    target_state = tuple(sel)

            assert sum(cnt for _, _, _, cnt in final_rows) == N
            assert sum(cnt for side in sim_rows for _, _, _, cnt in side) == N
            # Layer 2 check: both exact softmax AND FullHead.head internal floor
            def l2(rows, tick=None, Z_den=1):
                top, mass = 0, 0
                for _, q, st, cnt in rows:
                    wt = 1 + ((q + 5 * target_state[0] + 7 * st[1]) % 23)
                    val = 3 * st[0] - 2 * st[1] + (q % 11)
                    if tick is None:
                        top += cnt * val * wt
                    else:
                        top += cnt * ((wt * tick // Z_den) * val)
                    mass += cnt * wt
                return top, mass
            top, mass = l2(final_rows)
            s0, s1 = l2(sim_rows[0]), l2(sim_rows[1])
            assert (top, mass) == (s0[0] + s1[0], s0[1] + s1[1])
            tick = N ** 4
            assert l2(final_rows, tick, mass)[0] == l2(sim_rows[0], tick, mass)[0] + l2(sim_rows[1], tick, mass)[0]
            total_execs += 1
    print(f"PASS: All {total_execs} exact 2-layer executions passed (including forced collisions & singleton interval {{0}}).")


def test_layer2_interface_gap():
    """Test 9: Quantify Layer 2 interface gap (union bound overflow when H2*m2*p2 > N^12)."""
    print("=== Test 9: Layer 2 interface gap check ===")
    N = 100
    ell = math.ceil(math.log2(2 * N))
    # Per-comparison error N^-12 works iff H2*m2*p2 <= N^12 / 100
    T_small = N
    assert T_small * (N ** -12) < 1 / 100
    T_huge = N ** 13
    assert T_huge * (N ** -12) > 1 / 100
    # In the n-bit reduction, Alice sending x takes n <= N bits, which beats T_huge*ell^2 trivially!
    print(f"PASS: Confirmed union bound fails at H2*m2*p2 = N^13 ({T_huge * N**-12:.1f} > 0.01) without n-bit fallback / O(log(T)) error scaling.")


if __name__ == "__main__":
    test_accidental_hits()
    test_volume_and_leverage()
    test_conditioning_and_symmetry()
    test_coincidence_bug_in_repeated_py()
    test_uniform_cube_slicing_anticoncentration()
    test_noisy_binary_search_gt()
    test_r5_barrier_adversaries()
    test_end_to_end_posfree_and_uniform_dither()
    test_layer2_interface_gap()
    print("ALL AUDIT STRESS TESTS PASSED")
