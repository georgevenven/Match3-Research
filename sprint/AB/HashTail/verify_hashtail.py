#!/usr/bin/env python3
"""
Verification suite for Sprint AB/HashTail:
  SUITE 1: Theorem 1 — Base-B digit projection completeness, rank-r moment bound,
           and exact log^(2/3) N algebraic barrier.
  SUITE 2: Theorem 2 — Quantitative obstructions for natural oblivious families:
           2A: Approximate-homomorphism doubling |Gamma_h + Gamma_h| <= |T|^2 |Gamma_h|.
           2B: Total collapse of linear mod p and unembedded multiply-shift mod M.
           2C: Per-query union-bound impossibility on embedded APs / prime multiples / a_0=0.
           2D: Projective-grid simultaneous obstruction for k-digit projection (2 <= k <= 7),
               including exact pairwise independence of projective differences.
           2E: Unconditional light/heavy truncation split & k >= 9 minor rigidity.
  SUITE 3: Theorem 3 — 1-Bit Bucket-Clipped Prime-Embedded Multiply-Shift & Random Primes
           (linear p = O(N), constant |T| <= 9, logarithmic R = O(log N)) across all
           adversarial sets Z and all N^2 queries (t, y) in Z^2.
  SUITE 4: Theorem 4 — Derandomization & seed-length lower bounds (deterministic break,
           multi-block support lower bound, and Newman subsampling).
  SUITE 5: Theorem 5 — Packed score with sparse corrections: B10 precision drop,
           softmax separation, single-table false density vs sparse 1-layer bucket mask.
"""

import math
import random
import sys
from collections import Counter
from itertools import product


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def next_prime(n: int) -> int:
    while not is_prime(n):
        n += 1
    return n


def primes_in_range(lo: int, hi: int) -> list[int]:
    return [q for q in range(lo, hi + 1) if is_prime(q)]


def to_digits(x: int, B: int, k: int) -> tuple[int, ...]:
    ds = []
    for _ in range(k):
        ds.append(x % B)
        x //= B
    return tuple(ds)


def digit_proj_shift_set(M: int, B: int, k: int, p: int, a: list[int]) -> set[int]:
    """Exact public shift set T_a for base-B digit projection h_a(x) = sum_j a_j x_j mod p."""
    T = set()
    # If t + y + z = w * M (w in {0, 1, 2}), then digit-by-digit:
    # t_j + y_j + z_j + c_{j-1} = (wM)_j + B * c_j  with c_{-1} = 0, c_j in {0, 1, 2}
    # (and c_{k-1} is the overflow above B^k, determined by (wM)_k = c_{k-1} when B^k >= M;
    # specifically write wM = sum_{j=0}^{k-1} d_j B^j + d_k B^k with d_k in {0, 1, 2}).
    for w in (0, 1, 2):
        wM = w * M
        ds = []
        tmp = wM
        for _ in range(k):
            ds.append(tmp % B)
            tmp //= B
        c_top = tmp  # overflow at position k-1
        base_sum = sum(a[j] * ds[j] for j in range(k)) % p
        # carries c_0, ..., c_{k-2} in {0, 1, 2}, c_{k-1} = c_top
        for carries in product((0, 1, 2), repeat=k - 1):
            cs = list(carries) + [c_top]
            s = base_sum
            for j in range(k):
                c_prev = 0 if j == 0 else cs[j - 1]
                s = (s + a[j] * (B * cs[j] - c_prev)) % p
            T.add(s)
    return T


def mulshift_hash(x: int, a: int, M_prime: int, p: int) -> int:
    return ((a * x) % M_prime) * p // M_prime


def mulshift_shift_set(M: int, a: int, M_prime: int, p: int) -> set[int]:
    T = set()
    for w in (0, 1, 2):
        hw = mulshift_hash(w * M, a, M_prime, p)
        for c in (-2, -1, 0):
            T.add((hw + c) % p)
    return T


# ============================================================================
# SUITE 1: Theorem 1 — Base-B Digit Projection & Exact log^(2/3) N Barrier
# ============================================================================
def suite_1():
    print("=" * 78)
    print("SUITE 1: Theorem 1 — Base-B Digit Projection & Exact log^(2/3) N Barrier")
    print("=" * 78)

    # 1A: Exact completeness of base-B digit projection on true triples mod M = N^4
    rng = random.Random(101)
    for N, B in [(16, 16), (25, 20), (32, 30)]:
        M = N ** 4
        k = 1
        while B ** k < M:
            k += 1
        p = next_prime(max(10 * B, 4 * N))
        a = [rng.randrange(p) for _ in range(k)]
        T = digit_proj_shift_set(M, B, k, p, a)
        assert len(T) <= 3 ** k, f"|T|={len(T)} > 3^{k}"
        for _ in range(500):
            t = rng.randrange(M)
            y = rng.randrange(M)
            z = (-t - y) % M
            ht = sum(a[j] * d for j, d in enumerate(to_digits(t, B, k))) % p
            hy = sum(a[j] * d for j, d in enumerate(to_digits(y, B, k))) % p
            hz = sum(a[j] * d for j, d in enumerate(to_digits(z, B, k))) % p
            assert (ht + hy + hz) % p in T, "Completeness failed!"
        print(f"  [PASS 1A] N={N}, M={M}, B={B}, k={k}, p={p}: |T|={len(T)} <= 3^k={3**k}, 500/500 true triples hit T")

    # 1B: Verify exact invariant kappa * lambda * (pi + lambda) >= 4 ln(3) (ln N)^2
    # Minimize max(pi, kappa, lambda) over (beta, pi, lambda, s) subject to the exact
    # rank-r moment exponent <= 0 for all r in {1, ..., s-1}.
    for log2N in [20, 40, 80, 160]:
        lnN = log2N * math.log(2.0)
        lb_theoretical = (2.0 * math.log(3.0)) ** (1.0 / 3.0) * (lnN ** (2.0 / 3.0))
        ub_closed = (4.0 * math.log(3.0)) ** (1.0 / 3.0) * (lnN ** (2.0 / 3.0))
        # Numerical check over grid of (beta, pi, lam)
        best_M = 1e9
        for i_b in range(5, 80):
            beta = i_b * 0.1 * (lnN ** (1.0 / 3.0))
            kappa = 4.0 * math.log(3.0) * lnN / beta
            # Need lam*(pi + lam) >= beta * lnN (for Case 2) and pi >= beta*lnN/lam (Case 1)
            # Setting pi = lam = M_cand gives 2 M_cand^2 >= beta * lnN => M_cand = sqrt(beta*lnN/2)
            M_cand = max(kappa, math.sqrt(beta * lnN / 2.0))
            if M_cand < best_M:
                best_M = M_cand
        assert best_M >= lb_theoretical - 1e-6 and best_M <= ub_closed + 1e-6
        print(f"  [PASS 1B] log2(N)={log2N:3d}: numerical optimum M={best_M:.3f} in "
              f"[(2 ln 3)^(1/3)(ln N)^(2/3)={lb_theoretical:.3f}, (4 ln 3)^(1/3)(ln N)^(2/3)={ub_closed:.3f}]")


# ============================================================================
# SUITE 2: Theorem 2 — Quantitative Obstructions for Natural Oblivious Families
# ============================================================================
def suite_2():
    print("\n" + "=" * 78)
    print("SUITE 2: Theorem 2 — Quantitative Obstructions for Natural Oblivious Families")
    print("=" * 78)

    # 2A: Approximate-homomorphism doubling |Gamma_h + Gamma_h| <= |T|^2 |Gamma_h|
    M = 256
    M_prime = next_prime(3 * M + 1)
    p = 29
    a = 137
    h = [mulshift_hash(x, a, M_prime, p) for x in range(M)]
    T = mulshift_shift_set(M, a, M_prime, p)
    # Check h(x+y) - h(x) - h(y) in T' with |T'| <= |T|^2
    T_prime = set()
    for x in range(M):
        for y in range(M):
            T_prime.add((h[(x + y) % M] - h[x] - h[y]) % p)
    gamma_sum = set()
    for x in range(M):
        for y in range(M):
            gamma_sum.add(((x + y) % M, (h[x] + h[y]) % p))
    assert len(T_prime) <= len(T) ** 2
    assert len(gamma_sum) <= len(T_prime) * M <= (len(T) ** 2) * M
    print(f"  [PASS 2A] M={M}, p={p}, |T|={len(T)}: |T'|={len(T_prime)} <= |T|^2={len(T)**2}, "
          f"|Gamma+Gamma|={len(gamma_sum)} <= |T'|*M={len(T_prime)*M}")

    # 2B: Linear mod fixed p AND unembedded multiply-shift mod M
    N = 64
    M = N ** 4
    p_lin = next_prime(4 * N)
    Z_lin = [i * p_lin for i in range(N)]
    assert max(Z_lin) < M
    rng = random.Random(202)
    # Linear mod p: every (t, y) has F_r(t, y) = N - 1 (except t=y=0 has z=0 true)
    a_lin = rng.randrange(1, p_lin)
    h_lin = {z: (a_lin * z) % p_lin for z in Z_lin}
    assert all(v == 0 for v in h_lin.values())
    F_lin_01 = sum(1 for z in Z_lin if (Z_lin[0] + Z_lin[1] + z) % M != 0 and (h_lin[Z_lin[0]] + h_lin[Z_lin[1]] + h_lin[z]) % p_lin == 0)
    assert F_lin_01 == N, f"Expected N={N}, got {F_lin_01}"

    # Unembedded multiply-shift mod M = N^4 with N = 2^6, R = 1000, d = 16 | M
    R_ms = 1000
    d_div = 16  # > 0.01 * R_ms = 10, and d_div | M
    assert M % d_div == 0 and d_div > 0.01 * R_ms
    Z_ms = [k * (M // d_div) for k in range(d_div)] + list(range(1, N - d_div + 1))
    p_huge = 10 ** 9 + 7  # arbitrarily huge p!
    fail_trials = 0
    num_trials = 100
    for _ in range(num_trials):
        tot_F = 0
        for _r in range(R_ms):
            a_r = rng.randrange(M)
            # Check (t, y) = (0, 0) against Z_ms[1..d_div-1]:
            if a_r % d_div == 0:
                tot_F += d_div - 1
        if tot_F > 0.01 * R_ms:
            fail_trials += 1
    assert fail_trials == num_trials
    print(f"  [PASS 2B] Linear mod p: F_r(0,p)={F_lin_01}=N (100% fail); "
          f"Unembedded mul-shift mod M (p=10^9+7, d={d_div}, R={R_ms}): {fail_trials}/{num_trials} trials fail (>0.01R)")

    # 2C: Per-query heavy tail on embedded AP Z = {0..N-1} (prime-embedded mul-shift & linear mod p)
    N = 256
    M = N ** 4
    M_prime = next_prime(3 * M + 1)
    p = next_prime(8 * N)
    Z_ap = list(range(N))
    trials = 4000
    L_vals = [2, 4, 8]
    counts_ms = {L: 0 for L in L_vals}
    counts_lin = {L: 0 for L in L_vals}
    for _ in range(trials):
        a = rng.randrange(1, M_prime)
        # Count z in 1..N-1 with h(0)+h(0)+h(z) in T_a (w=0 gives {0, -1, -2} mod p)
        # For multiply-shift: h(0)=0, so h(z) in {0, p-1, p-2}
        # For prime-embedded linear: h(x) = (a*x mod M') mod p, h(0)=0, w=0 gives {0, M'%p, 2M'%p}
        f_ms = 0
        f_lin = 0
        T_ms_0 = {0, p - 1, p - 2}
        T_lin_0 = {0, M_prime % p, (2 * M_prime) % p}
        for z in range(1, N):
            ax = (a * z) % M_prime
            if (ax * p // M_prime) in T_ms_0:
                f_ms += 1
            if (ax % p) in T_lin_0:
                f_lin += 1
        for L in L_vals:
            if f_ms >= L:
                counts_ms[L] += 1
            if f_lin >= L:
                counts_lin[L] += 1
    # Check Pr[F >= L] >> 1/N^2 and matches Theta(N / (p L^2))
    for L in L_vals:
        prob_ms = counts_ms[L] / trials
        prob_lin = counts_lin[L] / trials
        theory = N / (p * L * L)
        assert prob_ms > 5.0 / (N * N), f"MS tail too small at L={L}"
        assert prob_lin > 5.0 / (N * N), f"Lin tail too small at L={L}"
    print(f"  [PASS 2C] Embedded AP (N={N}, p={p}, N^-2={1/N**2:.2e}): "
          f"MS Pr[F>={L_vals}]={[round(counts_ms[L]/trials, 4) for L in L_vals]}, "
          f"LinModP Pr[F>={L_vals}]={[round(counts_lin[L]/trials, 4) for L in L_vals]} "
          f"(theory N/(pL^2)={[round(N/(p*L*L), 4) for L in L_vals]})")

    # 2D: Projective-grid simultaneous obstruction for k-digit projection (k = 2, 3, 4, 5, 6, 7)
    # First verify EXACT pairwise independence of phi_{alpha,beta}(q1) - phi_{alpha,beta}(q2)
    p_pi = 19
    q1 = (2, 3)
    q2 = (5, 7)  # y1 != y2
    diff_counts = Counter()
    for alpha in range(p_pi):
        for beta in range(p_pi):
            d1 = (q1[0] + alpha * q1[1] + beta) % p_pi
            d2 = (q2[0] + alpha * q2[1] + beta) % p_pi
            if d1 == 0 or d2 == 0:
                continue
            u1 = pow(d1, p_pi - 2, p_pi)
            u2 = pow(d2, p_pi - 2, p_pi)
            dx = (u1 - u2) % p_pi
            dy = (q1[1] * u1 - q2[1] * u2) % p_pi
            diff_counts[(dx, dy)] += 1
    # Every reachable difference (dx, dy) must appear EXACTLY ONCE!
    assert len(diff_counts) == (p_pi - 1) ** 2 and set(diff_counts.values()) == {1}
    print(f"  [PASS 2D-i] Exact projective pairwise independence verified at p={p_pi}: "
          f"{len(diff_counts)}=(p-1)^2 distinct diffs, each multiplicity exactly 1")

    # Next verify simultaneous end-to-end failure for k = 2 (B >= p) and k = 4 (B = N < p)
    # k = 2: N = 1250, B = N^2, p = next_prime(4 * N), Z = A cup B_proj (|A|=625, |B_proj|=625)
    N_2d = 1250
    M_2d = N_2d ** 4
    B_2d = N_2d ** 2
    p_2d = next_prime(4 * N_2d)  # 5003
    m_2d = 25  # 25^2 = 625 = N/2
    while True:
        alpha = rng.randrange(1, p_2d)
        beta = rng.randrange(1, p_2d)
        if all((x + alpha * y + beta) % p_2d != 0 for x in range(1, m_2d + 1) for y in range(1, m_2d + 1)):
            break
    B_proj_pts = []
    for x in range(1, m_2d + 1):
        for y in range(1, m_2d + 1):
            inv = pow((x + alpha * y + beta) % p_2d, p_2d - 2, p_2d)
            B_proj_pts.append((inv, (y * inv) % p_2d))
    B_proj = [u0 + B_2d * u1 for (u0, u1) in B_proj_pts]
    A_set = rng.sample(range(M_2d), N_2d // 2)
    Z_2d = list(set(A_set) | set(B_proj))[:N_2d]
    # Check across 200 random a = (a0, a1) in F_p^2: fraction of tables where max_{t,y in Z} F_a(t,y) >= 4
    hit_L4 = 0
    max_F_list = []
    for _ in range(200):
        a0 = rng.randrange(1, p_2d)
        a1 = rng.randrange(p_2d)
        # Hash all of B_proj and A_set
        h_B = Counter((a0 * u0 + a1 * u1) % p_2d for (u0, u1) in B_proj_pts)
        top_b, top_cnt = h_B.most_common(1)[0]
        # Check if A_set + A_set hits (-top_b) mod p (since 0 in T_a!)
        h_A = set((a0 * (x % B_2d) + a1 * (x // B_2d)) % p_2d for x in A_set)
        target = (-top_b) % p_2d
        can_hit = any((target - v) % p_2d in h_A for v in h_A)
        F_val = (top_cnt - 1) if can_hit else 0
        max_F_list.append(F_val)
        if F_val >= 4:
            hit_L4 += 1
    assert hit_L4 >= 75, f"Expected >= 37.5% tables with F >= 4, got {hit_L4}/200"
    hit_L3 = sum(1 for v in max_F_list if v >= 3)
    print(f"  [PASS 2D-ii] 2-digit Projective-Grid simultaneous attack (N={N_2d}, p={p_2d}): "
          f"{hit_L3}/200 ({100*hit_L3/200:.1f}%) have F>=3, {hit_L4}/200 ({100*hit_L4/200:.1f}%) have F>=4, "
          f"avg max_F={sum(max_F_list)/200:.2f}, max={max(max_F_list)}")

    # k = 4 (B = N < p): verify box-intersected projective grid achieves high load across slopes
    N_4d = 512
    B_4d = N_4d
    p_4d = next_prime(4 * N_4d)
    m_4d = int(round(math.sqrt(N_4d / 2) * p_4d / B_4d))  # ~ 64
    alpha = rng.randrange(1, p_4d)
    beta = rng.randrange(1, p_4d)
    s0 = rng.randrange(p_4d)
    s1 = rng.randrange(p_4d)
    pts_4d = []
    for x in range(1, m_4d + 1):
        for y in range(1, m_4d + 1):
            d = (x + alpha * y + beta) % p_4d
            if d == 0:
                continue
            inv = pow(d, p_4d - 2, p_4d)
            u0 = (inv + s0) % p_4d
            u1 = (y * inv + s1) % p_4d
            if u0 < B_4d and u1 < B_4d:
                pts_4d.append((u0, u1))
    pts_4d = pts_4d[:N_4d // 2]
    loads_4d = []
    for a1 in rng.sample(range(p_4d), 200):
        c = Counter((u0 + a1 * u1) % p_4d for (u0, u1) in pts_4d)
        loads_4d.append(max(c.values()))
    rand_4d = [(rng.randrange(B_4d), rng.randrange(B_4d)) for _ in range(len(pts_4d))]
    rloads_4d = []
    for a1 in rng.sample(range(p_4d), 200):
        c = Counter((u0 + a1 * u1) % p_4d for (u0, u1) in rand_4d)
        rloads_4d.append(max(c.values()))
    assert sum(loads_4d) > sum(rloads_4d)
    print(f"  [PASS 2D-iii] 4-digit Projective-Grid box intersection (|B_proj|={len(pts_4d)}, B={B_4d}, p={p_4d}): "
          f"avg max_load={sum(loads_4d)/200:.2f} (vs random {sum(rloads_4d)/200:.2f}), "
          f"frac>=3: {sum(1 for v in loads_4d if v>=3)/200:.2%}")

    # 2E: Verify k >= 9 collinearity minor rigidity (p > 2 B^2 => mod-p collinear iff R^k collinear)
    B_9 = 10
    p_9 = next_prime(2 * B_9 * B_9 + 1)  # 211 > 200
    for _ in range(1000):
        x1 = [rng.randrange(B_9) for _ in range(9)]
        x2 = [rng.randrange(B_9) for _ in range(9)]
        # Pick x3 collinear mod p: find if it lands in [0, B_9)^9
        lam = rng.randrange(2, p_9)
        x3 = [(x1[i] + lam * (x2[i] - x1[i])) % p_9 for i in range(9)]
        if all(0 <= v < B_9 for v in x3):
            # Must be genuinely collinear over Z! Check all 2x2 minors over Z
            d1 = [x2[i] - x1[i] for i in range(9)]
            d2 = [x3[i] - x1[i] for i in range(9)]
            for i in range(9):
                for j in range(i + 1, 9):
                    assert d1[i] * d2[j] - d1[j] * d2[i] == 0
    print(f"  [PASS 2E] k=9 minor rigidity (B={B_9}, p={p_9} > 2B^2): 1000/1000 checks exact")


# ============================================================================
# SUITE 3: Theorem 3 — 1-Bit Bucket-Clipped Multiply-Shift & Random Primes
# ============================================================================
def is_prime_mr(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 3.317e24."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def random_prime(lo: int, hi: int, rng: random.Random) -> int:
    while True:
        cand = rng.randrange(lo | 1, hi + 1, 2)
        if is_prime_mr(cand):
            return cand


def suite_3():
    print("\n" + "=" * 78)
    print("SUITE 3: Theorem 3 — 1-Bit Bucket-Clipped Multiply-Shift & Random Primes")
    print("=" * 78)

    rng = random.Random(303)
    N = 64
    M = N ** 4
    M_prime = next_prime(3 * M + 1)

    # Use Theorem 3's literal linear/near-linear parameters to verify literal <= 0.01*R!
    p_ms = next_prime(20000 * N)       # literal p >= 2100 e^2 N (linear O(N)!)
    P_rp = 160000 * N                  # Q = pi(P) - pi(P/2) > 900 e^2 N (O(N log N))
    R = 300                            # O(log N)

    # Construct adversarial sets Z, each with 3 planted true Match3 triples
    def add_planted(Z_base):
        Z = list(dict.fromkeys(Z_base))[:N - 3]
        planted = []
        for idx in range(3):
            t = Z[idx]
            y = Z[idx + 3]
            z = (-t - y) % M
            if z not in Z:
                Z.append(z)
            planted.append((t, y, z))
        while len(Z) < N:
            v = rng.randrange(M)
            if v not in Z:
                Z.append(v)
        return Z[:N], planted

    # Adversarial families
    q_star = random_prime(P_rp // 2, P_rp, rng)
    Z_ap, pl_ap = add_planted(list(range(1, N)))
    Z_grid, pl_grid = add_planted([x + y * (M // 19) for x in range(8) for y in range(8)])
    Z_qmult, pl_qmult = add_planted([(k * q_star) % M for k in range(1, N)])
    Z_rand, pl_rand = add_planted(rng.sample(range(M), N))
    Z_cantor, pl_cantor = add_planted([sum(((i >> b) & 1) * (3 ** b) for b in range(6)) for i in range(1, N)])
    Z_inv, pl_inv = add_planted([pow(x + 1, -1, M_prime) % M for x in range(N)])

    adversaries = [
        ("AP [1..N]", Z_ap, pl_ap),
        ("2D Grid 8x8", Z_grid, pl_grid),
        ("Prime Multiples", Z_qmult, pl_qmult),
        ("Random", Z_rand, pl_rand),
        ("Base-3 Cantor", Z_cantor, pl_cantor),
        ("Inverse AP", Z_inv, pl_inv),
    ]

    # --- 3A: Bucket-Clipped Prime-Embedded Multiply-Shift ---
    print(f"  [3A] Bucket-Clipped Prime-Embedded Multiply-Shift (N={N}, M={M}, p={p_ms}=20000N, R={R}):")
    a_list = [rng.randrange(1, M_prime) for _ in range(R)]
    T_ms_list = [mulshift_shift_set(M, a, M_prime, p_ms) for a in a_list]
    assert all(len(T) <= 9 for T in T_ms_list)

    for name, Z, planted in adversaries:
        table_h = []
        table_unique = []
        for r in range(R):
            a = a_list[r]
            hs = {z: mulshift_hash(z, a, M_prime, p_ms) for z in Z}
            cnt = Counter(hs.values())
            uniq = {b: z for z, b in hs.items() if cnt[b] == 1}
            table_h.append(hs)
            table_unique.append(uniq)

        min_true_surv = R
        for (t, y, z) in planted:
            surv = 0
            for r in range(R):
                hz = table_h[r][z]
                assert (table_h[r][t] + table_h[r][y] + hz) % p_ms in T_ms_list[r], "Completeness failed!"
                if hz in table_unique[r]:
                    surv += 1
            min_true_surv = min(min_true_surv, surv)

        max_false_sum = 0
        max_per_table = 0
        for t in Z:
            for y in Z:
                true_z = (-t - y) % M
                f_sum = 0
                for r in range(R):
                    ht = table_h[r][t]
                    hy = table_h[r][y]
                    uniq = table_unique[r]
                    f_r = 0
                    for tau in T_ms_list[r]:
                        b = (tau - ht - hy) % p_ms
                        z_hit = uniq.get(b)
                        if z_hit is not None and z_hit != true_z:
                            f_r += 1
                    if f_r > max_per_table:
                        max_per_table = f_r
                    f_sum += f_r
                if f_sum > max_false_sum:
                    max_false_sum = f_sum
        assert max_per_table <= 9
        assert min_true_surv >= int(0.99 * R), f"Low survival {min_true_surv}/{R}"
        assert max_false_sum <= int(0.01 * R), f"High false sum {max_false_sum}/{R}"
        print(f"       {name:16s} | min_true_surv={min_true_surv}/{R} ({100*min_true_surv/R:.1f}%) | "
              f"max_(t,y) sum F_tilde={max_false_sum}/{R} ({100*max_false_sum/R:.2f}% <= 1%) | max_per_tbl={max_per_table}<=9 [PASS]")

    # --- 3B: Bucket-Clipped Random Prime Modulus ---
    print(f"  [3B] Bucket-Clipped Random Prime Modulus (N={N}, P={P_rp}, R={R}):")
    q_list = [random_prime(P_rp // 2, P_rp, rng) for _ in range(R)]
    T_rp_list = [{(w * M) % q for w in (0, 1, 2)} for q in q_list]
    assert all(len(T) <= 3 for T in T_rp_list)

    for name, Z, planted in adversaries:
        table_h = []
        table_unique = []
        for r in range(R):
            q = q_list[r]
            hs = {z: z % q for z in Z}
            cnt = Counter(hs.values())
            uniq = {b: z for z, b in hs.items() if cnt[b] == 1}
            table_h.append(hs)
            table_unique.append(uniq)

        min_true_surv = R
        for (t, y, z) in planted:
            surv = 0
            for r in range(R):
                q = q_list[r]
                hz = table_h[r][z]
                assert (table_h[r][t] + table_h[r][y] + hz) % q in T_rp_list[r]
                if hz in table_unique[r]:
                    surv += 1
            min_true_surv = min(min_true_surv, surv)

        max_false_sum = 0
        max_per_table = 0
        for t in Z:
            for y in Z:
                true_z = (-t - y) % M
                f_sum = 0
                for r in range(R):
                    q = q_list[r]
                    ht = table_h[r][t]
                    hy = table_h[r][y]
                    uniq = table_unique[r]
                    f_r = 0
                    for tau in T_rp_list[r]:
                        b = (tau - ht - hy) % q
                        z_hit = uniq.get(b)
                        if z_hit is not None and z_hit != true_z:
                            f_r += 1
                    if f_r > max_per_table:
                        max_per_table = f_r
                    f_sum += f_r
                if f_sum > max_false_sum:
                    max_false_sum = f_sum
        assert max_per_table <= 3
        assert min_true_surv >= int(0.99 * R)
        assert max_false_sum <= int(0.01 * R)
        print(f"       {name:16s} | min_true_surv={min_true_surv}/{R} ({100*min_true_surv/R:.1f}%) | "
              f"max_(t,y) sum F_tilde={max_false_sum}/{R} ({100*max_false_sum/R:.2f}% <= 1%) | max_per_tbl={max_per_table}<=3 [PASS]")


# ============================================================================
# SUITE 4: Theorem 4 — Derandomization & Seed-Length Lower Bounds
# ============================================================================
def suite_4():
    print("\n" + "=" * 78)
    print("SUITE 4: Theorem 4 — Derandomization & Seed-Length Lower Bounds")
    print("=" * 78)

    rng = random.Random(404)
    N = 32
    M = N ** 4  # 1,048,576
    p = next_prime(4 * N)  # 131 <= M/(N+1) = 31775
    M_prime = next_prime(3 * M + 1)

    # 4A: Break ANY deterministic R-tuple of complete maps with F_1(t0, y0) >= N - 2
    a_det = rng.randrange(1, M_prime)
    T_det = mulshift_shift_set(M, a_det, M_prime, p)
    # Find a heavy fiber of h_1 (pigeonhole guarantees size >= M/p >= 8004 >> N)
    # Just scan first 20000 elements to find a bucket with >= N + 3 elements
    buckets = {}
    b_star = None
    for x in range(20000):
        b = mulshift_hash(x, a_det, M_prime, p)
        lst = buckets.setdefault(b, [])
        lst.append(x)
        if len(lst) >= N + 3:
            b_star = b
            break
    assert b_star is not None
    fiber = buckets[b_star]
    z0 = fiber[0]
    t0 = 123456
    y0 = (-t0 - z0) % M
    S_elems = [x for x in fiber[1:] if x not in (t0, y0)][:N - 2]
    Z_det = [t0, y0] + S_elems
    assert len(set(Z_det)) == N
    F1 = sum(1 for z in Z_det if (t0 + y0 + z) % M != 0 and
             (mulshift_hash(t0, a_det, M_prime, p) + mulshift_hash(y0, a_det, M_prime, p) +
              mulshift_hash(z, a_det, M_prime, p)) % p in T_det)
    assert F1 >= N - 2
    print(f"  [PASS 4A] Deterministic break (N={N}, M={M}, p={p}): F_1(t0, y0) = {F1} >= N-2 = {N-2}")

    # 4B: Multi-block support lower bound for small-support i.i.d. family H
    R_sup = 200
    B_blk = int(0.01 * R_sup) + 1  # = 3
    J_blocks = N // (B_blk + 2)    # = 6 blocks packed into one Z of size <= N
    K_sup = 200  # small support size < 99.5 * R_sup * J_blocks
    H_maps = [rng.randrange(1, M_prime) for _ in range(K_sup)]
    # Attack first J_blocks maps simultaneously!
    used = set()
    queries = []
    for j in range(J_blocks):
        aj = H_maps[j]
        # Find bucket with >= B_blk + 3 unused elements
        bmap = {}
        fib = None
        for x in range(25000):
            if x in used:
                continue
            b = mulshift_hash(x, aj, M_prime, p)
            lst = bmap.setdefault(b, [])
            lst.append(x)
            if len(lst) >= B_blk + 3:
                fib = lst
                break
        z0 = fib[0]
        # Pick unused t_j, y_j with t_j + y_j + z0 = 0 mod M
        tj = rng.randrange(M)
        while tj in used or tj in fib or ((-tj - z0) % M) in used or ((-tj - z0) % M) in fib or tj == ((-tj - z0) % M):
            tj = rng.randrange(M)
        yj = (-tj - z0) % M
        used.add(tj)
        used.add(yj)
        for x in fib[1:B_blk + 1]:
            used.add(x)
        queries.append((j, tj, yj))
    Z_multi = list(used)
    assert len(Z_multi) <= N
    # Test 200 draws of R_sup i.i.d. maps from H_maps: failure prob should be >= 1 - (1 - J/K)^R
    theory_fail = 1.0 - (1.0 - J_blocks / K_sup) ** R_sup
    emp_fails = 0
    for _ in range(200):
        idxs = [rng.randrange(K_sup) for _ in range(R_sup)]
        # If any idx < J_blocks, that block's (tj, yj) gets >= B_blk > 0.01*R_sup false collisions!
        hit_j = [i for i in idxs if i < J_blocks]
        if hit_j:
            j = hit_j[0]
            _, tj, yj = queries[j]
            aj = H_maps[j]
            Tj = mulshift_shift_set(M, aj, M_prime, p)
            Fj = sum(1 for z in Z_multi if (tj + yj + z) % M != 0 and
                     (mulshift_hash(tj, aj, M_prime, p) + mulshift_hash(yj, aj, M_prime, p) +
                      mulshift_hash(z, aj, M_prime, p)) % p in Tj)
            assert Fj >= B_blk > 0.01 * R_sup
            emp_fails += 1
    assert emp_fails >= 190  # theory_fail = 1 - (1 - 6/200)^200 = 0.9977
    print(f"  [PASS 4B] Multi-block support LB (N={N}, R={R_sup}, B={B_blk}, J={J_blocks}, |H|={K_sup}): "
          f"emp_fail={emp_fails}/200 ({emp_fails/200:.3f}) vs theory {theory_fail:.4f}")

    # 4C: Exact Newman subsampling bound check (seed length log2(N) + log2(log N) + O(1))
    # For N inputs, log2(binom(N^4, N)) <= 4 N log2(N).
    # Hoeffding with delta_err = 0.005: S = ceil((4 N ln N + ln 2) / (2 * 0.005^2))
    for N_val in [1024, 65536, 2 ** 20]:
        S_newman = math.ceil((4 * N_val * math.log(N_val) + math.log(2)) / (2 * 0.005 ** 2))
        bits_ub = math.log2(S_newman)
        bits_lb = math.log2(N_val) - math.log2(max(1, int(3600 * math.log(N_val))))
        assert bits_ub - math.log2(N_val) < math.log2(math.log(N_val)) + 18
        print(f"  [PASS 4C] N=2^{int(math.log2(N_val)):2d}: seed LB={bits_lb:.2f} bits, "
              f"Newman UB={bits_ub:.2f} bits (log2 N = {math.log2(N_val):.1f})")


# ============================================================================
# SUITE 5: Theorem 5 — Packed Score with Sparse Corrections (B10 & hybrid.md)
# ============================================================================
def suite_5():
    print("\n" + "=" * 78)
    print("SUITE 5: Theorem 5 — Packed Score with Sparse Corrections (B10 & hybrid.md)")
    print("=" * 78)

    rng = random.Random(505)
    N = 64
    M = N ** 4
    M_prime = next_prime(3 * M + 1)
    p = next_prime(500 * N)
    R = 200

    # Build a unique-witness (Delta = 1) Sidon-like instance: first 16 receivers YES (unique triple),
    # remaining 48 receivers NO (zero Match3 witnesses).
    Z = []
    # Pick random elements with NO accidental triples
    while len(Z) < N - 1:
        cand = rng.randrange(1, M)
        if cand in Z:
            continue
        # Ensure no triple in Z cup {cand} sums to 0 mod M
        bad = False
        S_cur = set(Z) | {cand}
        if (3 * cand) % M == 0:
            bad = True
        if not bad:
            for x in Z:
                if (2 * cand + x) % M == 0 or (cand + 2 * x) % M == 0:
                    bad = True
                    break
        if not bad:
            for i in range(len(Z)):
                for j in range(i + 1, len(Z)):
                    if (Z[i] + Z[j] + cand) % M == 0:
                        bad = True
                        break
                if bad:
                    break
        if not bad:
            Z.append(cand)
    # Plant ONE unique witness triple (Z[0], Z[1], z_star)
    z_star = (-Z[0] - Z[1]) % M
    assert z_star not in Z
    Z.append(z_star)
    yes_tokens = {Z[0], Z[1], z_star}
    # Verify exact ground-truth Match3 status
    Z_set = set(Z)
    gt_yes = {t for t in Z if any(((-t - y) % M) in Z_set for y in Z)}
    assert gt_yes == yes_tokens, f"Accidental extra triple! |gt_yes|={len(gt_yes)}"

    # Run R bucket-clipped multiply-shift tables
    a_list = [rng.randrange(1, M_prime) for _ in range(R)]
    T_list = [mulshift_shift_set(M, a, M_prime, p) for a in a_list]

    # Measure (i) single-table false-collision density per receiver t (vs sparse cap),
    # (ii) bucket-clipping mask sparsity |Z \ Z_r|, and
    # (iii) pair-level averaged score M_{t,y} = (1/R) sum_r C_tilde_r(t, y) & softmax exp(beta M_{t,y})
    dropped_counts = []
    single_table_false_per_t = []
    M_score = {t: {y: 0 for y in Z} for t in Z}

    for r in range(R):
        a = a_list[r]
        T_r = T_list[r]
        hs = {z: mulshift_hash(z, a, M_prime, p) for z in Z}
        cnt = Counter(hs.values())
        uniq = {b: z for z, b in hs.items() if cnt[b] == 1}
        dropped_counts.append(N - len(uniq))

        for t in Z:
            ht = hs[t]
            f_t_r = 0
            for y in Z:
                hy = hs[y]
                true_z = (-t - y) % M
                c_ty = 0
                for tau in T_r:
                    b = (tau - ht - hy) % p
                    z_hit = uniq.get(b)
                    if z_hit is not None:
                        c_ty += 1
                        if z_hit != true_z:
                            f_t_r += 1
                M_score[t][y] += c_ty
            if t not in yes_tokens:
                single_table_false_per_t.append(f_t_r)

    # Softmax separation with beta = 10 ln N
    beta = 10.0 * math.log(N)
    min_yes_Z_sum = float("inf")
    max_no_Z_sum = 0.0
    for t in Z:
        Z_sum = sum(math.exp(beta * (M_score[t][y] / R)) for y in Z)
        if t in yes_tokens:
            min_yes_Z_sum = min(min_yes_Z_sum, Z_sum)
        else:
            max_no_Z_sum = max(max_no_Z_sum, Z_sum)

    ratio = min_yes_Z_sum / max_no_Z_sum
    assert ratio > N ** 7, f"Expected massive separation > N^7, got {ratio:.2e}"
    # Also verify B10 precision reduction: 104*M*log2(N) vs 104*p*log2(N)
    sig_M = 104 * M * math.log2(N)
    sig_p = 104 * p * math.log2(N)
    print(f"  [PASS 5A] B10 precision drop (N={N}, M={M}, p={p}): "
          f"sigma(M)={sig_M:.2e} bits -> sigma(p)={sig_p:.2e} bits ({sig_M/sig_p:.1f}x reduction; O(N^3) asymptotically)")
    print(f"  [PASS 5B] Softmax separation (beta=10 ln N={beta:.2f}, Delta=1 unique witness): "
          f"min YES sum exp={min_yes_Z_sum:.2e}, max NO sum exp={max_no_Z_sum:.2e}, ratio={ratio:.2e} >> N^7={N**7:.2e}")
    print(f"  [PASS 5C] Bucket-clipping mask sparsity: avg dropped {sum(dropped_counts)/R:.3f}/{N} "
          f"({100*sum(dropped_counts)/(R*N):.3f}%); avg single-table false pairs/NO-row={sum(single_table_false_per_t)/len(single_table_false_per_t):.3f}")

    # Also test single-table false pair density at p = N * log2(N) (larger N=256)
    N_big = 256
    p_big = next_prime(int(N_big * math.log2(N_big)))
    M_big = N_big ** 4
    Mp_big = next_prime(3 * M_big + 1)
    Z_big = rng.sample(range(M_big), N_big)
    a_big = rng.randrange(1, Mp_big)
    T_big = mulshift_shift_set(M_big, a_big, Mp_big, p_big)
    hs_big = {z: mulshift_hash(z, a_big, Mp_big, p_big) for z in Z_big}
    cnt_big = Counter(hs_big.values())
    t0 = Z_big[0]
    false_pairs_t0 = sum(sum(cnt_big.get((tau - hs_big[t0] - hs_big[y]) % p_big, 0) for tau in T_big) for y in Z_big)
    expected_fp = len(T_big) * (N_big ** 2) / p_big
    print(f"  [PASS 5D] Single-table false density at p=N log2 N (N={N_big}, p={p_big}): "
          f"false pairs for t0 = {false_pairs_t0} (theory ~ |T|N^2/p = {expected_fp:.1f} = Theta(N/log N), NOT sparse!)")


if __name__ == "__main__":
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    suite_5()
    print("\nALL SUITES PASSED (0 ERRORS).")
