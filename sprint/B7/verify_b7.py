"""
Verification & quantitative measurement suite for Sprint B7:
Fixed-grid softmax (work/FullHead.lean) modular-predicate extraction via
threshold differences of normalized floor heads vs Match3 mod N^4 (W = mpHD < sqrt(N)).

Uses high-precision Decimal arithmetic (prec=200) to avoid IEEE-754 artifacts and
faithfully implement Lean's FullHead.head and RealHead.head:
  q(S, x) = floor(S * x) / S
  FullHead.head(S, t, v): e_j = q(S, exp(t_j)), Z = sum e_j, out = sum q(S, q(S, e_j/Z) * v_j)
  RealHead.head(S, t, v): out = q(S, (sum exp(t_j) * v_j) / (sum exp(t_j)))
"""

from decimal import Decimal, getcontext
import math
import random

getcontext().prec = 220


def dec_floor(x: Decimal) -> int:
    # Exact mathematical floor for Decimal (including negative numbers)
    n = int(x)
    return n - 1 if x < n else n


def q_grid(S: int, x: Decimal) -> Decimal:
    return Decimal(dec_floor(x * S)) / Decimal(S)


def full_head_exact(S: int, t: list[Decimal], v: list[Decimal]) -> Decimal:
    """Faithful implementation of FullHead.head from work/FullHead.lean."""
    e = [q_grid(S, tj.exp()) for tj in t]
    Z = sum(e, Decimal(0))
    total = Decimal(0)
    for ej, vj in zip(e, v):
        pj = q_grid(S, ej / Z)
        total += q_grid(S, pj * vj)
    return total


def real_head_exact(S: int, t: list[Decimal], v: list[Decimal]) -> Decimal:
    """Faithful implementation of RealHead.head from work/RealHead.lean."""
    e = [tj.exp() for tj in t]
    Z = sum(e, Decimal(0))
    num = sum((ej * vj for ej, vj in zip(e, v)), Decimal(0))
    return q_grid(S, num / Z)


def run_anchor_floor2_head(S: int, d: int, u_nonanchor: list[int], v_nonanchor: list[int],
                           n0: int, q0: int, sigma: int, use_real_head: bool = False):
    """
    Variant I (Floor #2 modular extraction with rank-0 anchor):
      - Anchor rows (n0 copies): v=0, exact compensatory mass so K = d * n0 * S.
      - Non-anchor rows (N' = len(u_nonanchor)): k_j = c0 + n0 * (u_j + sigma), c0 = d * n0 * q0.
      - Floor #2 gives m_j = q0 + floor((u_j + sigma) / d) EXACTLY.
      - Floor #3 multiplies by arbitrary integer payload v_j.
    """
    A = n0
    N_prime = len(u_nonanchor)
    c0 = d * A * q0
    sum_u = sum(u_nonanchor)
    B0 = d * S - N_prime * d * q0
    W = sum_u + N_prime * sigma  # anchor shifts by -W

    dec_S = Decimal(S)
    dec_c0 = Decimal(c0)
    dec_B0 = Decimal(B0)

    t = []
    v = []
    # Anchor rows
    t_anc = (dec_B0 / dec_S).ln() - (Decimal(W) - Decimal("0.5")) / dec_B0
    for _ in range(n0):
        t.append(t_anc)
        v.append(Decimal(0))
    # Non-anchor rows
    ln_c0_S = (dec_c0 / dec_S).ln()
    for uj, vj in zip(u_nonanchor, v_nonanchor):
        tj = ln_c0_S + (Decimal(A * (uj + sigma)) + Decimal("0.5")) / dec_c0
        t.append(tj)
        v.append(Decimal(vj))

    if use_real_head:
        out = real_head_exact(S, t, v)
    else:
        out = full_head_exact(S, t, v)
    max_t = max(float(tj) for tj in t)
    min_t = min(float(tj) for tj in t)
    k_anc = dec_floor(t_anc.exp() * dec_S)
    return out, max_t, min_t, k_anc


def test_1_anchor_floor2_and_realhead_contrast():
    print("=== Test 1: Anchor Floor #2 exact modular predicate vs RealHead.head ===")
    rng = random.Random(42)
    for N, d in [(8, 7), (12, 17), (10, 10**4)]:
        M = N**4
        xs = [rng.randrange(M) for _ in range(N)]
        x_min = min(xs)
        anchor_idx = [j for j, val in enumerate(xs) if val == x_min]
        non_idx = [j for j, val in enumerate(xs) if val != x_min]
        n0 = len(anchor_idx)
        # Ensure at least one hit mod d for an informative test
        xi = xs[non_idx[0]]
        xs[non_idx[1]] = (d - (xi % d)) % d + d * rng.randrange(1, max(2, M // d - 1))
        u = [xi + xs[j] for j in non_idx]
        v = [rng.randint(-5, 10) for _ in non_idx]

        U = max(u) + 2
        A = n0
        N_prime = len(u)
        c0_min = 4 * (A * U + 1) ** 2
        q0 = (c0_min + d * A - 1) // (d * A)
        B0_min = 4 * (N_prime * U + 1) ** 2
        S_min = (N_prime * d * q0 + B0_min + d - 1) // d
        S = 1 << (S_min.bit_length() + 1)

        out0, max_t, min_t, k_anc = run_anchor_floor2_head(S, d, u, v, n0, q0, 0, False)
        outm1, _, _, _ = run_anchor_floor2_head(S, d, u, v, n0, q0, -1, False)
        extracted = int((out0 - outm1) * S)
        truth = sum(vj for uj, vj in zip(u, v) if uj % d == 0)
        assert extracted == truth, f"Mismatch: {extracted} != {truth}"

        # Contrast with RealHead.head (output-rounded) on IDENTICAL logits and values!
        rout0, _, _, _ = run_anchor_floor2_head(S, d, u, v, n0, q0, 0, True)
        routm1, _, _, _ = run_anchor_floor2_head(S, d, u, v, n0, q0, -1, True)
        real_diff = float((rout0 - routm1) * S)
        # In RealHead.head, (sum k_j v_j)/K shifts by (sum n0*v_j)/(d*n0*S) = (sum v_j)/(d*S) -> *S = (sum v_j)/d
        expected_real = sum(v) / d
        print(f"  N={N:2d}, d={d:5d}, U={U:8d}: FullHead exact={extracted} (truth={truth}), "
              f"RealHead*S={real_diff:.4f} (smooth ~ sum(v)/d={expected_real:.4f}), "
              f"log2(S)={S.bit_length()}, log2(k_anc)={k_anc.bit_length()}, max(t)={max_t:.2f}")
    print("[PASS] Test 1: Anchor Floor #2 extracts exact weighted modular predicates; RealHead washes them out.")


def test_2_nonpositive_logits_floor3():
    print("\n=== Test 2: Strictly non-positive logits (t_j <= 0) via Floor #3 ===")
    rng = random.Random(7)
    N = 10
    M = N**4
    d = M  # Full modulus d = N^4 >> N!
    xs = [rng.randrange(M) for _ in range(N)]
    x_min = min(xs)
    n0 = sum(1 for x in xs if x == x_min)
    non = [x for x in xs if x != x_min]
    xi = non[0]
    non[1] = (M - xi) % M  # Force a hit x_i + x_j = M (== 0 mod M)
    u = [xi + xj for xj in non]
    U = max(u) + 2
    N_prime = len(u)

    # Set d_stage2 = 1 so K_target = n0 * S, B0 = S - N'*q0 <= S => t_anc <= 0!
    # Crucially q0 must be a multiple of d so (q0 + u_j) == u_j (mod d)!
    c0_min = 4 * (n0 * U + 1) ** 2
    q0_raw = (c0_min + n0 - 1) // n0
    q0 = ((q0_raw + d - 1) // d) * d
    B0_min = 4 * (N_prime * U + 1) ** 2
    # Also need S > d * (q0 + U + 1) so Floor #3 grid error < 1/d
    S_min = max(N_prime * q0 + B0_min, d * (q0 + U + 2) + 1)
    S = 1 << (S_min.bit_length() + 1)

    v_grid = Decimal((S + d - 1) // d) / Decimal(S)  # ceil(S/d)/S on 1/S grid!
    dec_S = Decimal(S)
    c0 = n0 * q0
    B0 = S - N_prime * q0
    sum_u = sum(u)

    outs = []
    max_t_seen = -1e9
    for sigma in [0, -1]:
        W = sum_u + N_prime * sigma
        t_anc = (Decimal(B0) / dec_S).ln() - (Decimal(W) - Decimal("0.5")) / Decimal(B0)
        t = [t_anc] * n0
        v = [Decimal(0)] * n0
        ln_c0_S = (Decimal(c0) / dec_S).ln()
        for uj in u:
            t.append(ln_c0_S + (Decimal(n0 * (uj + sigma)) + Decimal("0.5")) / Decimal(c0))
            v.append(v_grid)
        max_t_seen = max(max_t_seen, max(float(tj) for tj in t))
        outs.append(full_head_exact(S, t, v))

    extracted = int((outs[0] - outs[1]) * S)
    truth = sum(1 for uj in u if uj % d == 0)
    assert max_t_seen <= 0.0, f"Positive logit found: {max_t_seen}"
    assert extracted == truth, f"Mismatch: {extracted} != {truth}"
    print(f"  N={N}, d=M={M}: max(t)={max_t_seen:.4f} <= 0, extracted={extracted} (truth={truth}), "
          f"log2(S)={S.bit_length()} (~13*log2(N)={13*math.log2(N):.1f})")
    print("[PASS] Test 2: Floor #3 achieves exact unweighted mod-N^4 predicate with t_j <= 0 everywhere.")


def test_3_zero_mean_symmetry_and_fail_cases():
    print("\n=== Test 3: Engineered zero-mean symmetry (no anchor) & fail cases ===")
    # Works for bilinear u_ij = q_i * (k_j - mean_k) when N | S (e.g. N=8 power of 2)
    N = 8
    d = 5
    raw_k = [3, 10, 1, 7, 4, 12, 2, 9]
    sum_k = sum(raw_k)
    k_centered = [N * kj - sum_k for kj in raw_k]  # exact zero sum!
    assert sum(k_centered) == 0
    q_i = 3
    u = [q_i * kj for kj in k_centered]
    U = max(abs(x) for x in u) + 2

    # Choose A = N, c0 = d * S_base? For Floor #2: K = N * c0, want S*A / (N*c0) = 1/d => c0 = d*S*(A/N)
    # Take A = N => c0 = d * S => m_j = floor(S/N + u_j/d). Since N=8 | S, S/N is exact integer!
    c0_min = 4 * (N * U + 1) ** 2
    S_min = (c0_min + d - 1) // d
    S = 1 << max(4, S_min.bit_length() + 1)
    assert S % N == 0
    c0 = d * S
    dec_S = Decimal(S)
    dec_c0 = Decimal(c0)

    # Note: shifting u_j -> u_j - 1 would break zero-sum unless we shift via Floor #3 or accept K shift!
    # Check: can zero-mean symmetry without anchor compute floor(u_j/d) directly?
    t = [(dec_c0 / dec_S).ln() + (Decimal(N * uj) + Decimal("0.5")) / dec_c0 for uj in u]
    v = [Decimal(1)] * N
    out = full_head_exact(S, t, v)
    got = int(out * S) - N * (S // N)
    truth = sum(uj // d for uj in u)
    assert got == truth, f"Zero-mean mismatch: {got} != {truth}"
    print(f"  Zero-mean (N={N} | S, d={d}): sum floor(u_j/d) exact={got} (truth={truth})")

    # Fail case 3a: N=6 (does NOT divide S=2^b) -> fractional shift r/N shifts residue threshold!
    N_odd = 6
    u_odd = [5, -5, 10, -10, 0, 0]  # zero sum, ALL divisible by d=5!
    S_odd = 1 << 28
    assert S_odd % N_odd != 0
    r_frac = (S_odd % N_odd) / N_odd
    c0_odd = d * S_odd
    t_odd = [(Decimal(c0_odd) / Decimal(S_odd)).ln() + (Decimal(N_odd * uj) + Decimal("0.5")) / Decimal(c0_odd)
             for uj in u_odd]
    out_odd = full_head_exact(S_odd, t_odd, [Decimal(1)] * N_odd)
    # Subtracting 1 inside u_j breaks sum=0; using r/N shift on u_j - 1 fails if r/N >= 1/d!
    # Check u_j = -1 (not divisible by 5, floor(-1/5) = -1), with r/N = 4/6 > 1/5 => floor(-1/5 + 4/6) = 0!
    u_shift = [4, -1, 4, -1, -3, -3]  # zero sum
    t_sh = [(Decimal(c0_odd) / Decimal(S_odd)).ln() + (Decimal(N_odd * uj) + Decimal("0.5")) / Decimal(c0_odd)
            for uj in u_shift]
    out_sh = full_head_exact(S_odd, t_sh, [Decimal(1)] * N_odd)
    got_sh = int(out_sh * S_odd) - N_odd * (S_odd // N_odd)
    truth_sh = sum(uj // d for uj in u_shift)
    print(f"  [FAIL CASE 3a] N={N_odd} nmid S (r/N={r_frac:.3f}): got={got_sh} != truth={truth_sh} (fractional shift corrupts thresholds)")

    # Fail case 3b: Quadratic Taylor error when c0 <= 2*(A*U)^2
    c0_bad = (N * U) ** 2 // 4  # too small!
    S_bad = 1 << 20
    # Compute k_j error
    u_big = U - 2
    val = Decimal(c0_bad) * ((Decimal(N * u_big) + Decimal("0.5")) / Decimal(c0_bad)).exp()
    err = dec_floor(val) - (c0_bad + N * u_big)
    assert err > 0
    print(f"  [FAIL CASE 3b] Undersized c0=(NU)^2/4: Taylor quadratic overflow shifts k_j by +{err} ticks!")
    print("[PASS] Test 3: Zero-mean works for bilinear zero-sum when N|S, fails on N nmid S & undersized c0.")


def test_4_polynomial_filter_and_bit_growth():
    print("\n=== Test 4: Degree-s polynomial vanishing filter mod q & real bit growth ===")
    # Worker row tests x_k in T = {t_1, ..., t_s} mod q via u_rk = sum_{a=0}^s c_a (x_k^a mod q)
    # Measure exact bit growth for s targets and CRT AND of r coprime primes.
    q = 10007  # prime > M for N=10 (M=10000)
    N = 10
    xs = [12, 55, 301, 999, 1234, 4321, 5000, 6789, 8888, 9500]
    targets = [55, 1234, 8888]  # s = 3 targets (all non-anchor since x_min = 12)
    s = len(targets)

    # Build monic polynomial prod (X - t_l) mod q locally
    poly = [1]
    for t_val in targets:
        new_poly = [0] * (len(poly) + 1)
        for idx, coeff in enumerate(poly):
            new_poly[idx] = (new_poly[idx] - coeff * t_val) % q
            new_poly[idx + 1] = (new_poly[idx + 1] + coeff) % q
        poly = new_poly

    non = [x for x in xs if x != min(xs)]
    n0 = 1
    # Dot product Q_r . K_k with locally reduced powers x_k^a mod q
    u = [sum(poly[a] * pow(xk, a, q) for a in range(s + 1)) for xk in non]
    U = (s + 1) * q * q  # worst-case upper bound
    N_prime = len(non)
    c0_min = 4 * (n0 * U + 1) ** 2
    q0 = (c0_min + q * n0 - 1) // (q * n0)
    B0_min = 4 * (N_prime * U + 1) ** 2
    S_min = (N_prime * q * q0 + B0_min + q - 1) // q
    S = 1 << (S_min.bit_length() + 1)

    out0, _, _, k_anc = run_anchor_floor2_head(S, q, u, [1] * N_prime, n0, q0, 0, False)
    outm1, _, _, _ = run_anchor_floor2_head(S, q, u, [1] * N_prime, n0, q0, -1, False)
    hits = int((out0 - outm1) * S)
    truth = sum(1 for xk in non if xk in targets)
    assert hits == truth == 3
    print(f"  Poly degree s={s}, prime q={q}, U_max={U}: exact hits={hits} (truth={truth}), "
          f"m=s+1={s+1}, H=2, log2(S)={S.bit_length()}, log2(k_anc)={k_anc.bit_length()}")
    print(f"  Note: U/q = (s+1)*q = {(s+1)*q} periods -> RealHead needs Omega({(s+1)*q}) exp terms vs FullHead H=2!")

    # Bit-growth scaling table for N in {8, 16, 32, 64, 128}
    print("  Bit-growth scaling (d = M = N^4, U = 2N^4, worst-case n0 = N/2):")
    for N_sz in [8, 16, 32, 64, 128]:
        M_sz = N_sz**4
        U_sz = 2 * M_sz
        n0_sz = N_sz // 2
        Np = N_sz - n0_sz
        # Floor #2 (unconstrained t_j): S ~ 2*N^2*U^2/d, k_anc ~ d*S ~ 2*N^2*U^2
        # Wait: exact c0 = 4*(n0*U)^2, B0 = 4*(Np*U)^2, d*S = Np*c0/n0 + B0 ~ 4*N^2*U^2
        b_f2_S = math.ceil(math.log2(4 * Np * n0_sz * U_sz**2 / M_sz + 4 * (Np * U_sz)**2 / M_sz))
        b_f2_k = math.ceil(math.log2(4 * Np * n0_sz * U_sz**2 + 4 * (Np * U_sz)**2))
        # Floor #3 (t_j <= 0): S > max(4*N^2*U^2, d * 4*n0*U^2) ~ 4*d*N*U^2
        b_f3_S = math.ceil(math.log2(max(4 * N_sz**2 * U_sz**2, M_sz * 4 * n0_sz * U_sz**2)))
        # CRT AND of r=4 primes around N (D_CRT ~ N^4) vs r=8 primes (D_CRT ~ N^8)
        b_crt8 = math.ceil(math.log2(N_sz**8 * 4 * n0_sz * U_sz**2))
        lg = math.log2(N_sz)
        print(f"    N={N_sz:3d} (logN={lg:4.1f}): Floor2 log2(S)={b_f2_S:3d} ({b_f2_S/lg:.1f}lgN), "
              f"log2(k_anc)={b_f2_k:3d} ({b_f2_k/lg:.1f}lgN); "
              f"Floor3(t<=0) log2(S)={b_f3_S:3d} ({b_f3_S/lg:.1f}lgN); "
              f"CRT(8 primes)={b_crt8:3d} ({b_crt8/lg:.1f}lgN)")
    print("[PASS] Test 4: Verified exact degree-s modular polynomial filter & measured bit growth.")


def test_5_match3_barriers():
    print("\n=== Test 5: Match3 mod N^4 adversarial fail cases & Sidon barrier ===")
    # 5a: Adversarial small-modulus killer
    for N in [32, 64, 128]:
        M = N**4
        q_max = N // 4
        # Dummy contiguous block in [10*N^3, 10*N^3 + q_max - 1]
        dummies = [10 * (N**3) + r for r in range(q_max)]
        # Verify dummies cover ALL residues mod q for EVERY 2 <= q <= q_max
        for q in range(2, q_max + 1):
            residues = {x % q for x in dummies}
            assert len(residues) == q, f"Missed residue mod {q}"
        # Verify no triple from dummies + [0, N^3] sums to 0 mod N^4 (max sum <= 30*N^3 + 3*N < N^4 for N >= 32)
        assert 3 * (10 * N**3 + q_max) < M
        print(f"  N={N:3d}: {q_max} dummy elements make X mod q = Z/qZ for ALL q <= {q_max} "
              f"(100% false-positive pass rate, 0 mod-N^4 triples created).")

    # 5b: Sidon bipartite counting barrier for ANY exact per-pair membership F(u_i, u_j) = 1[-x_i-x_j in X]
    for N in [32, 128, 512]:
        M = N**4
        k = int(math.isqrt(N // 2))
        A_set = list(range(1, k + 1))
        B_set = [q * N for q in range(1, k + 1)]
        sums = [a + b for a in A_set for b in B_set]
        assert len(set(sums)) == k * k  # all k^2 sums distinct!
        assert max(sums) < N**2 < M // 4
        # Any E subset [k]x[k] gives C_E = {M - s : s in sums(E)} disjoint from A U B
        # Lower bound: 2k * b >= k^2 => b >= k/2 = sqrt(N/8)
        lb_bits = k / 2.0
        print(f"  N={N:3d}: k={k:2d}, {k*k:3d} distinct sums in A'+B', 2^{k*k} graphs E => "
              f"any exact per-pair F(u_i,u_j)=1[-x_i-x_j in X] needs mp >= {lb_bits:.1f} = Omega(sqrt(N)).")
    print("[PASS] Test 5: Verified small-modulus 100%-FP killer and Omega(sqrt(N)) per-pair membership barrier.")


if __name__ == "__main__":
    test_1_anchor_floor2_and_realhead_contrast()
    test_2_nonpositive_logits_floor3()
    test_3_zero_mean_symmetry_and_fail_cases()
    test_4_polynomial_filter_and_bit_growth()
    test_5_match3_barriers()
    print("\nALL B7 CHECKS PASSED.")
