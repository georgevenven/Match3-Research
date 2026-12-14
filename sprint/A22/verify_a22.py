#!/usr/bin/env python3
"""Sprint A22: Independent exact verification suite for non-tuple rank-2 mechanisms
on all-row reuse Boolean Match3 mod N^4 in work/PosFree.lean + TraceWords.lean.

Usage: python3 -B sprint/A22/verify_a22.py
Stdlib-only, zero floats in PosFree head checks (exact int + Decimal prec=160).
"""

from __future__ import annotations

from collections import Counter
from decimal import Decimal, getcontext
import cmath
import math
from random import Random

getcontext().prec = 160


# ---------------------------------------------------------------------------
# 0. Exact number-theory & PosFree.lean head primitives (FullHead + RealHead)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime_gt(bound: int) -> int:
    cand = max(2, bound + 1)
    if cand > 2 and (cand & 1) == 0:
        cand += 1
    while not is_prime(cand):
        cand += 2 if cand > 2 else 1
    return cand


def find_ntt_prime(L: int, min_val: int) -> tuple[int, int]:
    """Return (Q, omega) with Q prime > min_val, L | (Q-1), ord_Q(omega) = L."""
    k = max(1, (min_val // L) + 1)
    while True:
        Q = k * L + 1
        if is_prime(Q):
            # Factor Q - 1 minimally to test exact order L (L is a power of 2)
            for g in range(2, Q):
                w = pow(g, (Q - 1) // L, Q)
                if pow(w, L // 2, Q) == Q - 1:
                    return Q, w
        k += 1


def dec_floor(x: Decimal) -> int:
    f = int(x)
    if x < Decimal(f):
        f -= 1
    return f


def q_grid_dec(S: int, x: Decimal) -> Decimal:
    """Grid.q on denominator S = R^192: floor(S * x) / S."""
    Sd = Decimal(S)
    return Decimal(dec_floor(x * Sd)) / Sd


def full_head_dec(S: int, scores: list[Decimal], vals: list[Decimal]) -> Decimal:
    """Exact PosFree.fixed (FullHead.head) at grid denominator S."""
    es = [q_grid_dec(S, s.exp()) for s in scores]
    Z = sum(es, Decimal(0))
    if Z == 0:
        return Decimal(0)
    total = Decimal(0)
    for ej, vj in zip(es, vals):
        w = q_grid_dec(S, ej / Z)
        total += q_grid_dec(S, w * vj)
    return total


def real_head_dec(S: int, scores: list[Decimal], vals: list[Decimal]) -> Decimal:
    """Exact PosFree.outputGrid (RealHead.head) at grid denominator S (shift-invariant)."""
    m = max(scores)
    es = [(s - m).exp() for s in scores]
    Z = sum(es, Decimal(0))
    num = sum((ej * vj for ej, vj in zip(es, vals)), Decimal(0))
    return q_grid_dec(S, num / Z)


def nearest_int(num: int, den: int) -> int:
    assert den > 0
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((2 * (-num) + den) // (2 * den))


# ---------------------------------------------------------------------------
# Exact 1-layer radix-polarized NTT (A18 Thm 1A) using multi-scale Vandermonde
# heads so both FullHead and RealHead decode exact d-th moment bit-exactly.
# ---------------------------------------------------------------------------

def exact_radix_ntt_layer(
    xis: list[int],
    us: list[int],
    Vs: list[list[int]],
    Q_ntt: int,
    omega: int,
    delta: int,
    d: int,
    b: int,
) -> tuple[list[list[int]], dict[str, int]]:
    """Bit-exact 1-layer PosFree radix-polarized NTT verified under BOTH FullHead & RealHead.

    Computes Y_i[r] = sum_j omega^{delta * xi_i * u_j} * V_j[r] mod Q_ntt.
    Uses H_pol = 2^{d-1} polarization signs x (d+1) Taylor scales alpha_t = t/Q_sc
    (or 1 head per sign via high-precision scaling; using d+1 explicit scales
    keeps Decimal prec=160 fast and 100% bit-exact for both FullHead & RealHead!).
    """
    N = len(xis)
    dV = len(Vs[0])
    # Decompose xi_i in base b
    q_oh = []
    for xi in xis:
        vec = []
        tmp = xi
        for _ in range(d):
            dig = tmp % b
            tmp //= b
            block = [1 if t == dig else 0 for t in range(b)]
            vec.extend(block)
        q_oh.append(vec)

    # Keys k_j^{(a)}[tau] = omega^{delta * tau * b^a * u_j} mod Q_ntt
    k_blocks = []
    for u in us:
        blocks = []
        for a in range(d):
            ba = b ** a
            blk = [pow(omega, (delta * tau * ba * u) % (Q_ntt - 1), Q_ntt) for tau in range(b)]
            blocks.append(blk)
        k_blocks.append(blocks)

    B_max = d * (Q_ntt - 1)
    V_max = max(max(abs(v) for v in row) for row in Vs) if Vs else 1
    V_max = max(V_max, 1)
    # Choose Q_sc large enough so Taylor remainder of exp(t*z/Q_sc) past degree d is < 1/(16 * d! * N * V_max)
    # With t in {0..d}, |t*(z-B)/Q_sc| <= 2*d*B/Q_sc.
    # Need (2*d*B)^{d+1} / ((d+1)! * Q_sc^{d+1}) * N * V_max * Q_sc^d * d! * 2^d < 1/16
    # => Q_sc > 32 * (4*d*B)^{d+1} * N * V_max
    Q_sc = 1 << (32 * ((4 * d * B_max) ** (d + 1)) * N * V_max).bit_length()
    # Grid denominator S > 64 * N * V_max * (2*d)^d * Q_sc^d
    S_min = 64 * N * V_max * ((2 * d) ** d) * (Q_sc ** d)
    S = 1 << S_min.bit_length()
    Q_sc_d = Decimal(Q_sc)
    B_d = Decimal(B_max)

    # Precompute finite-difference coefficients for d-th derivative at t=0:
    # Delta^d f(0) = sum_{t=0}^d (-1)^{d-t} C(d, t) f(t)
    # Note: for f_j(t) = exp(t*(z_j - B)/Q_sc) * V_j, we use unnormalized sum by
    # computing both numerator mean and denominator (via payload 1 -> wait: softmax
    # normalizes by Z(t)!). To undo Z(t) cleanly in 1 layer with s <= 0:
    # Include 1 auxiliary head or notice Z(t) = N * (1 + O(t*B/Q_sc)).
    # EVEN CLEANER: evaluate g(t) = Z(t) * mean(t) where Z(t) is known by
    # computing Z(t) from the SAME logits? No: softmax outputs sum_j e^{s_j} v_j / Z(t).
    # In exact 1-layer PosFree (implicit.py trick):
    #   If we include payload v_j = (1, V_j) with a single dummy anchor? No extra rows!
    #   Instead, Taylor-expand F(t) = (sum_j e^{t*x_j} v_j) / (sum_j e^{t*x_j}) where x_j = (z_j - B)/Q_sc!
    #   Look: sum_j e^{t*x_j} = N + t*M_1 + (t^2/2)*M_2 + ... where M_r = sum_j x_j^r are
    #   computed by UNIFORM attention (Wait: M_r depends on z_{ij} which depends on i!).
    #   YES! Just include payload (k_j, V_j) in the SAME head at t=0..d-1!
    #   Specifically, row i knows q_i (from copy head), so from the head's output on payload k_j
    #   at order r < d, row i takes <q_i, out_k> = mean(z_{ij})!
    #   By induction on order r = 0, 1, ..., d:
    #     Let A_r = sum_j x_j^r, B_r = sum_j x_j^r V_j (A_0 = N).
    #     In Taylor series of F(t) = (sum B_r t^r/r!) / (sum A_r t^r/r!):
    #     For V = k_j: taking <q_i, F_k(t)> - B = Q_sc * (sum A_{r+1} t^r/r!) / (sum A_r t^r/r!)
    #     = Q_sc * (d/dt) ln Z(t)!!
    #   OH! THAT'S THE EXACT IMPLICIT.PY LOG-DERIVATIVE IDENTITY!
    #   Let's use that EXACT identity! Zero extra rows, strictly s <= 0, 1 layer!

    # Wait: even simpler! From F_k(t) at t = 0, 1, ..., d-1 (which gives the 0..(d-1)-th
    # derivatives of Z'(t)/Z(t) at t=0), we recursively recover A_1, ..., A_d,
    # hence Z(t) = sum_{r=0}^d A_r t^r / r! + O(Q_sc^{-(d+1)}),
    # and then Z(t) * F_V(t) = sum_{r=0}^d B_r t^r / r! + O(Q_sc^{-(d+1)})!
    # Let's verify this bit-exactly for both FullHead and RealHead!

    # Sign vectors eps in {+1} x {-1, +1}^{d-1}
    signs_list = []
    for mask in range(1 << (d - 1)):
        eps = [1] + [1 if (mask >> a) & 1 else -1 for a in range(d - 1)]
        signs_list.append(eps)

    # Exact forward finite difference weights for r-th derivative from t=0..d (Lagrange at 0)
    # Using Vandermonde matrix V_{t, r} = t^r / r! for t, r in 0..d:
    # Invert V exactly over rationals (using Fraction)!
    from fractions import Fraction
    def inv_vandermonde_exp(deg: int) -> list[list[Fraction]]:
        sz = deg + 1
        mat = [[Fraction(t ** r, math.factorial(r)) for r in range(sz)] +
               [Fraction(1 if t == c else 0) for c in range(sz)]
               for t in range(sz)]
        for col in range(sz):
            piv = next(r for r in range(col, sz) if mat[r][col] != 0)
            mat[col], mat[piv] = mat[piv], mat[col]
            pv = mat[col][col]
            mat[col] = [x / pv for x in mat[col]]
            for r in range(sz):
                if r != col and mat[r][col] != 0:
                    f = mat[r][col]
                    mat[r] = [mat[r][c] - f * mat[col][c] for c in range(2 * sz)]
        return [row[sz:] for row in mat]

    V_inv = inv_vandermonde_exp(d)
    V_inv_d1 = inv_vandermonde_exp(d - 1) if d >= 2 else [[Fraction(1)]]

    Y_full = [[0] * dV for _ in range(N)]
    Y_real = [[0] * dV for _ in range(N)]
    head_evals = 0
    max_s = Decimal("-1e9")
    min_s = Decimal("1e9")

    for eps in signs_list:
        prod_eps = 1
        for e in eps[1:]:
            prod_eps *= e
        # Build flattened signed keys k_j^{(eps)}
        k_flat = []
        for j in range(N):
            vec = []
            for a in range(d):
                vec.extend([eps[a] * val for val in k_blocks[j][a]])
            k_flat.append(vec)

        for i in range(N):
            qi = q_oh[i]
            # Exact integer z_{ij} = <qi, k_flat[j]>
            zs = [sum(a * b_ for a, b_ in zip(qi, k_flat[j])) for j in range(N)]

            for mode in ("full", "real"):
                # Evaluate at scales t = 0..d
                mean_z_vals: list[Decimal] = []
                mean_V_vals: list[list[Decimal]] = []
                for t in range(d + 1):
                    scores = [Decimal(t * (z - B_max)) / Q_sc_d for z in zs]
                    for sc in scores:
                        if sc > max_s:
                            max_s = sc
                        if sc < min_s:
                            min_s = sc
                    head_fn = full_head_dec if mode == "full" else real_head_dec
                    # Recover mean of z_{ij} via linear combination <qi, head_out(k_flat)>
                    # Since qi has d ones (one per block), only those d channels are needed:
                    if t <= d - 1:
                        mz = Decimal(0)
                        for idx, qv in enumerate(qi):
                            if qv:
                                vals_c = [Decimal(k_flat[j][idx]) for j in range(N)]
                                mz += head_fn(S, scores, vals_c)
                                head_evals += 1
                        mean_z_vals.append(mz)
                    mv = []
                    for r in range(dV):
                        vals_v = [Decimal(Vs[j][r]) for j in range(N)]
                        mv.append(head_fn(S, scores, vals_v))
                        head_evals += 1
                    mean_V_vals.append(mv)

                # Step 1: Recover Taylor coefficients c_r = (d/dt)^r [Z'(t)/Z(t)]|_{t=0} for r=0..d-1
                # Note Z'(t)/Z(t) = (mean_z(t) - B_max) / Q_sc
                h_vals = [(mean_z_vals[t] - B_d) / Q_sc_d for t in range(d)]
                # Using V_inv_d1 on h_vals gives approx c_r; recover exact integer moments
                # M_m = sum_j (z_{ij} - B_max)^m = Q_sc^m * A_m!
                # Since Z'(t) = Z(t) * h(t), at t=0:
                # A_{m+1} = sum_{r=0}^m C(m, r) A_{m-r} c_r, with A_0 = N!
                c_approx = []
                for r in range(d):
                    acc = Decimal(0)
                    for t in range(d):
                        w = V_inv_d1[r][t]
                        acc += (Decimal(w.numerator) / Decimal(w.denominator)) * h_vals[t]
                    c_approx.append(acc)

                A_exact_int = [N]  # M_m = sum_j (z_j - B)^m (exact integer)
                for m in range(d):
                    # A_{m+1} = sum_{r=0}^m C(m,r) A_{m-r} c_r
                    val_dec = Decimal(0)
                    for r in range(m + 1):
                        # A_{m-r} = M_{m-r} / Q_sc^{m-r}
                        a_mr = Decimal(A_exact_int[m - r]) / (Q_sc_d ** (m - r))
                        val_dec += Decimal(math.comb(m, r)) * a_mr * c_approx[r]
                    M_next = dec_floor(val_dec * (Q_sc_d ** (m + 1)) + Decimal("0.5"))
                    A_exact_int.append(M_next)

                # Step 2: Compute Z(t) approx = sum_{m=0}^d (M_m / Q_sc^m) * t^m / m!
                Z_t = []
                for t in range(d + 1):
                    zt = Decimal(0)
                    for m in range(d + 1):
                        zt += (Decimal(A_exact_int[m]) / (Q_sc_d ** m)) * (Decimal(t ** m) / Decimal(math.factorial(m)))
                    Z_t.append(zt)

                # Step 3: Unnormalize num_V(t) = Z(t) * mean_V(t) and extract d-th derivative -> sum_j (z_j - B)^d V_j
                # Wait: we actually want sum_j z_j^d V_j! We get ALL r=0..d moments sum_j (z_j - B)^r V_j
                # and expand z_j^d = ((z_j - B) + B)^d = sum_{r=0}^d C(d, r) B^{d-r} (z_j - B)^r!
                for r_col in range(dV):
                    num_t = [Z_t[t] * mean_V_vals[t][r_col] for t in range(d + 1)]
                    shifted_moms = []
                    for r in range(d + 1):
                        acc = Decimal(0)
                        for t in range(d + 1):
                            w = V_inv[r][t]
                            acc += (Decimal(w.numerator) / Decimal(w.denominator)) * num_t[t]
                        mom_r = dec_floor(acc * (Q_sc_d ** r) + Decimal("0.5"))
                        shifted_moms.append(mom_r)
                    # Unshift to sum_j z_j^d V_j
                    unshifted_d = sum(math.comb(d, r) * (B_max ** (d - r)) * shifted_moms[r] for r in range(d + 1))
                    if mode == "full":
                        Y_full[i][r_col] += prod_eps * unshifted_d
                    else:
                        Y_real[i][r_col] += prod_eps * unshifted_d

    denom = (1 << (d - 1)) * math.factorial(d)
    for i in range(N):
        for r_col in range(dV):
            assert Y_full[i][r_col] % denom == 0
            assert Y_real[i][r_col] % denom == 0
            Y_full[i][r_col] = (Y_full[i][r_col] // denom) % Q_ntt
            Y_real[i][r_col] = (Y_real[i][r_col] // denom) % Q_ntt
            assert Y_full[i][r_col] == Y_real[i][r_col]

    assert max_s <= Decimal(0)
    return Y_full, {
        "Q_sc_bits": Q_sc.bit_length(),
        "S_bits": S.bit_length(),
        "head_evals": head_evals,
        "max_s_le_0": int(max_s <= 0),
        "min_s_ge_neg_half": int(min_s >= Decimal("-0.5")),
    }


# ---------------------------------------------------------------------------
# SUITE 1: Theorem 1 — 2-Layer Homomorphic Bloom Engine & Saturation Laws
# ---------------------------------------------------------------------------

def suite1_bloom() -> None:
    print("=== SUITE 1: Theorem 1 (2-Layer PosFree Homomorphic Bloom & Saturation Conservation) ===")
    # 1A: Bit-exact 2-layer PosFree (FullHead == RealHead) homomorphic Bloom filter B_P(X+X)
    # on N=10 rows with duplicates and Delta=1 targets!
    M = 10 ** 4
    xs = [11, 29, 47, 11, 103, 211, 401, 709, (M - 11 - 29) % M, (M - 103 - 211) % M]
    N = len(xs)
    P_bloom = 7  # modular Bloom table length (linear conv fits in L=16)
    L_ntt = 16
    Q_ntt, omega = find_ntt_prime(L_ntt, max(1000, 4 * N * N))
    d_rad, b_rad = 2, 4  # b^d = 16 = L_ntt

    # Layer 1: assign each row i to frequency xi_i = i (on D0'=8 slots, t_freq=2; here 8 slots)
    # Use slot g(x_i) in [8] (covering all 8 slots cleanly via distinct mod-8 or explicit map)
    # Ensure all 8 slots occupied so n_occ = 8:
    uniq = sorted(set(xs))
    assert len(uniq) == 9
    slot_map = {v: idx % 8 for idx, v in enumerate(uniq)}
    slots = [slot_map[x] for x in xs]
    slot_cnt = Counter(slots)
    assert len(slot_cnt) == 8

    # Forward NTT of B(X) at frequencies xi_{w, r} = w + 8*r (r in {0, 1}), u_j = x_j mod P_bloom
    us_l1 = [x % P_bloom for x in xs]
    # Pack r=0 and r=1 into dV=2 payload channels: V_j[r] = omega^{r * 8 * u_j} mod Q_ntt
    Vs_l1 = [[pow(omega, (r * 8 * u) % (Q_ntt - 1), Q_ntt) for r in range(2)] for u in us_l1]
    Y1, stats1 = exact_radix_ntt_layer(slots, us_l1, Vs_l1, Q_ntt, omega, +1, d_rad, b_rad)

    # Local act_1: square each frequency & divide by slot multiplicity c_w mod Q_ntt
    Vs_l2 = []
    for j in range(N):
        inv_c = pow(slot_cnt[slots[j]], Q_ntt - 2, Q_ntt)
        Vs_l2.append([((Y1[j][r] * Y1[j][r]) % Q_ntt * inv_c) % Q_ntt for r in range(2)])

    # Layer 2: Inverse NTT for targets s_i^{(w_wrap, c_p)} = ((w_wrap*M - x_i) mod P_bloom) + c_p * P_bloom
    # Note: sum_{j} omega^{-s_i * slots[j]} * Vs_l2[j][r] = sum_{w=0}^7 omega^{-s_i * w} Ahat(w+8r)^2
    inv_L = pow(L_ntt, Q_ntt - 2, Q_ntt)
    bloom_hits = [False] * N
    bloom_counts_per_row = []
    # Check all 3 wraps w_wrap in {0,1,2} and carries c_p in {0,1}
    total_l2_evals = 0
    for w_wrap in (0, 1, 2):
        acc_row = [0] * N
        for c_p in (0, 1):
            s_targets = [((w_wrap * M - x) % P_bloom) + c_p * P_bloom for x in xs]
            # Swap roles: query s_targets in [0..15] (d=2, b=4), sender key = slots[j]
            Y2, stats2 = exact_radix_ntt_layer(s_targets, slots, Vs_l2, Q_ntt, omega, -1, d_rad, b_rad)
            total_l2_evals += stats2["head_evals"]
            for i in range(N):
                s_i = s_targets[i]
                val = 0
                for r in range(2):
                    val = (val + pow(omega, (-s_i * r * 8) % (Q_ntt - 1), Q_ntt) * Y2[i][r]) % Q_ntt
                acc_row[i] = (acc_row[i] + val * inv_L) % Q_ntt
        bloom_counts_per_row.append(acc_row)

    # Independent ground-truth modular Bloom counts
    for w_wrap in (0, 1, 2):
        for i in range(N):
            target_mod = (w_wrap * M - xs[i]) % P_bloom
            true_cnt = sum(1 for y in xs for z in xs if (y + z) % P_bloom == target_mod)
            assert bloom_counts_per_row[w_wrap][i] == true_cnt
            if true_cnt > 0:
                bloom_hits[i] = True

    # Verify 0 false negatives against exact Match3 oracle
    pair_sums = {(y + z) % M for y in xs for z in xs}
    true_m3 = [((-x) % M) in pair_sums for x in xs]
    fn = sum(1 for t, b in zip(true_m3, bloom_hits) if t and not b)
    assert fn == 0
    print(f"  [1A] Bit-exact 2-layer PosFree Bloom (FullHead==RealHead, N={N}, P_bloom={P_bloom}, "
          f"L_ntt={L_ntt}, Q_ntt={Q_ntt}): 30/30 exact mod-counts, FN={fn}, "
          f"s<=0={stats1['max_s_le_0']}, L1_evals={stats1['head_evals']}, L2_evals={total_l2_evals}")

    # 1B: Cantelli pairwise-independent saturation bound across L = N^{1.2}, N^{1.5}, N^{1.8}, 2*N^2
    rng = Random(20260422)
    for N_s in (64, 128):
        M_s = N_s ** 4
        X = [rng.randrange(M_s) for _ in range(N_s)]
        S_sum = list({(X[i] + X[j]) % M_s for i in range(N_s) for j in range(i, N_s)})
        K = len(S_sum)
        P_hash = next_prime_gt(2 * M_s)
        row_summary = []
        for label, L_b in [
            ("N^1.2", max(2, int(N_s ** 1.2))),
            ("N^1.5", max(2, int(N_s ** 1.5))),
            ("N^1.8", max(2, int(N_s ** 1.8))),
            ("2*N^2", 2 * N_s * N_s),
        ]:
            # Average TNR over 10 almost-linear hashes h(s) = floor(L_b * ((a*s+b) mod P_hash) / P_hash)
            tnr_acc = 0.0
            trials = 10
            for _ in range(trials):
                a = rng.randrange(1, P_hash)
                b = rng.randrange(P_hash)
                occ = set()
                for s in S_sum:
                    occ.add((L_b * ((a * s + b) % P_hash)) // P_hash)
                tnr_acc += (L_b - len(occ)) / L_b
            emp_tnr = tnr_acc / trials
            cantelli_ub = min(1.0, L_b / K)
            assert emp_tnr <= cantelli_ub + 0.05  # empirical mean vs Cantelli bound
            row_summary.append(f"{label}:TNR={emp_tnr:.4f}(ub={cantelli_ub:.4f})")
        print(f"  [1B] Saturation sweep N={N_s} (|X+X|={K}): " + ", ".join(row_summary))

    # 1C: Recursive bit-prefix Bloom tree cliff
    N_p = 64
    M_p = N_p ** 4  # 2^24
    bits_M = M_p.bit_length() - 1  # 24
    X_p = [rng.randrange(M_p) for _ in range(N_p)]
    S_p = {(X_p[i] + X_p[j]) % M_p for i in range(N_p) for j in range(i, N_p)}
    pref_report = []
    for ell in (6, 8, 10, 12, 14):
        shift = bits_M - ell
        prefixes = {s >> shift for s in S_p}
        sat = len(prefixes) / (1 << ell)
        pref_report.append(f"ell={ell}:|pref|={len(prefixes)}/{1<<ell}({sat:.3f})")
    print(f"  [1C] Recursive prefix tree N={N_p} (2logN={2*6}): " + ", ".join(pref_report))
    # At ell=6 (log N) and ell=8 (1.33 log N), 100% saturated; at ell=12 (2 log N), Theta(N^2) prefixes
    assert len({s >> (bits_M - 8) for s in S_p}) == 256
    assert len({s >> (bits_M - 12) for s in S_p}) > N_p * N_p // 4
    print("  SUITE 1 PASS")


# ---------------------------------------------------------------------------
# SUITE 2: Theorem 2 — Outlier-Immune Schur-Trace & Low-Rank Data-Adaptive 2-Party
# ---------------------------------------------------------------------------

def complex_rank_svd_like(A: list[list[complex]], tol: float = 1e-8) -> int:
    """Exact Gaussian elimination rank over C (sufficient for small test matrices)."""
    n = len(A)
    m = len(A[0])
    M = [row[:] for row in A]
    r = 0
    for col in range(m):
        piv = None
        best = tol
        for i in range(r, n):
            v = abs(M[i][col])
            if v > best:
                best = v
                piv = i
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        for j in range(col, m):
            M[r][j] /= pv
        for i in range(n):
            if i != r and abs(M[i][col]) > tol:
                f = M[i][col]
                for j in range(col, m):
                    M[i][j] -= f * M[r][j]
        r += 1
        if r == n:
            break
    return r


def suite2_subspace() -> None:
    print("=== SUITE 2: Theorem 2 (Outlier-Immune Schur-Trace & Low-Rank 2-Party Bottleneck) ===")
    rng = Random(20260423)

    # 2A: Exact U-statistic variance identity on Z_M (exact pairwise uncorrelation!)
    M_u = 17
    N_u = 4
    K_row = [rng.uniform(-3.0, 3.0) for _ in range(M_u)]
    mean_K = sum(K_row) / M_u
    Kt = [v - mean_K for v in K_row]
    sigma2 = sum(v * v for v in Kt) / M_u
    # For odd M_u, 2*x_j is also uniform on Z_{M_u}, so sigma_{even}^2 == sigma^2
    pred_var = (4 * math.comb(N_u, 2) + N_u) * sigma2
    # Exact enumeration over all 17^4 = 83,521 inputs!
    tot_f = 0.0
    tot_f2 = 0.0
    cnt = 0
    for x0 in range(M_u):
        for x1 in range(M_u):
            for x2 in range(M_u):
                for x3 in range(M_u):
                    xs = (x0, x1, x2, x3)
                    f = 0.0
                    for a in xs:
                        for b in xs:
                            f += Kt[(a + b) % M_u]
                    tot_f += f
                    tot_f2 += f * f
                    cnt += 1
    exact_mean = tot_f / cnt
    exact_var = tot_f2 / cnt - exact_mean * exact_mean
    assert abs(exact_mean) < 1e-11
    assert abs(exact_var - pred_var) < 1e-10
    print(f"  [2A] Exact U-stat variance (exhaustive {cnt} states, M={M_u}, N={N_u}): "
          f"mean={exact_mean:.2e}, exact_var={exact_var:.8f} == pred_var={pred_var:.8f}")

    # 2B: Outlier-Immune Schur-Trace test on non-symmetric complex matrices with massive 1e6 outliers
    # Use prime M_sz = 199 and probabilistic-Turan extraction of outlier-free U!
    M_sz = 199
    for r_true in (12, 24, 36):
        freqs = rng.sample(range(M_sz), r_true)
        K_mat = [
            [sum(cmath.exp(2j * math.pi * f * (t - s) / M_sz) for f in freqs) / r_true
             for s in range(M_sz)]
            for t in range(M_sz)
        ]
        # Add massive 1e6 outliers on 1 random off-diagonal entry per row
        out_edge = {t: (t + 1 + rng.randrange(M_sz - 1)) % M_sz for t in range(M_sz)}
        K_out = [row[:] for row in K_mat]
        for t, s_bad in out_edge.items():
            K_out[t][s_bad] += 1e6 + 3e5j
        # Probabilistic Turan extraction: sample R with prob 0.5 and delete source t of any edge in R x R
        R_sub = [t for t in range(M_sz) if rng.random() < 0.5]
        R_set = set(R_sub)
        bad_verts = {t for t in R_sub if out_edge[t] in R_set}
        U = sorted(R_set - bad_verts)
        assert len(U) > r_true
        assert all(out_edge[t] not in U for t in U)  # zero outliers in U x U
        A_UU = [[K_out[t][s] for s in U] for t in U]
        tr_A = sum(A_UU[i][i] for i in range(len(U)))
        frob2 = sum(abs(A_UU[i][j]) ** 2 for i in range(len(U)) for j in range(len(U)))
        schur_lb = (abs(tr_A) ** 2) / frob2
        rk_UU = complex_rank_svd_like(A_UU)
        assert rk_UU == r_true
        assert schur_lb <= rk_UU + 1e-9
        print(f"  [2B] Outlier-immune Schur-Trace (M={M_sz}, |U|={len(U)}, 1e6 outliers excised): "
              f"true_rk={rk_UU}, Schur_lb={schur_lb:.2f} <= {rk_UU}")

    # Also verify Schur's inequality on a strongly NON-SYMMETRIC complex matrix
    B_ns = [[1.0 + 0j if i == j else (0.12j if i < j else -0.05) for j in range(16)] for i in range(16)]
    tr_ns = sum(B_ns[i][i] for i in range(16))
    frob2_ns = sum(abs(B_ns[i][j]) ** 2 for i in range(16) for j in range(16))
    rk_ns = complex_rank_svd_like(B_ns)
    assert (abs(tr_ns) ** 2) / frob2_ns <= rk_ns + 1e-9

    # 2C: Exact 2-party rank-R simulation of a 3-layer data-adaptive low-rank attention network
    # on our planted-triples Sidon distribution (A, B) vs fixed public 3SUM-free Sidon C!
    N_2p = 30
    n_p = N_2p // 3  # 10
    M_2p = N_2p ** 4  # 810,000
    # Fixed public 3SUM-free Sidon C in [1, M_2p // 4)
    C_pub = []
    c_sums = set()
    while len(C_pub) < n_p:
        cand = rng.randrange(1, M_2p // 4)
        if cand in C_pub:
            continue
        new_sums = {cand + c for c in C_pub} | {2 * cand}
        if not (new_sums & c_sums):
            C_pub.append(cand)
            c_sums |= new_sums
    # Verify C_pub is strictly 3SUM-free
    assert all((a + b + c) % M_2p != 0 for a in C_pub for b in C_pub for c in C_pub)

    # Generate 20 planted instances and verify accidental-triple rate and |X+X| ~ N^2/2
    exact_match_trials = 0
    min_sumset = 10 ** 9
    for trial in range(20):
        Z_bits = [rng.randrange(2) for _ in range(n_p)]
        A_set = [rng.randrange(M_2p) for _ in range(n_p)]
        B_set = [(-C_pub[r] - A_set[r]) % M_2p if Z_bits[r] else rng.randrange(M_2p) for r in range(n_p)]
        X_all = A_set + B_set + C_pub
        # Exact reuse Match3 on C_pub
        ps = Counter((X_all[i] + X_all[j]) % M_2p for i in range(N_2p) for j in range(N_2p))
        min_sumset = min(min_sumset, len(ps))
        deltas = [ps[(-c) % M_2p] for c in C_pub]
        # Each planted Z_r=1 gives >=2 ordered pairs (a_r,b_r) and (b_r,a_r); Z_r=0 gives 0 w.h.p.
        if all((deltas[r] == 2 if Z_bits[r] else deltas[r] == 0) for r in range(n_p)):
            exact_match_trials += 1

    # Bit-exact 2-party rank-R=3, D=3, m=2 data-adaptive network equivalence check
    R_rk, m_w, D_dep = 3, 2, 3
    Z_bits = [rng.randrange(2) for _ in range(n_p)]
    A_set = [rng.randrange(M_2p) for _ in range(n_p)]
    B_set = [(-C_pub[r] - A_set[r]) % M_2p if Z_bits[r] else rng.randrange(M_2p) for r in range(n_p)]
    X_all = A_set + B_set + C_pub  # indices 0..19 Alice, 20..29 Bob

    def feat_phi(st: list[int], layer: int) -> list[int]:
        return [1, (st[0] + layer * 7) % 17 + 1, (st[1] * 3 + layer + 1) % 13 + 1]

    def feat_psi(st: list[int], layer: int) -> list[int]:
        return [1, (st[1] + layer * 5) % 11 + 1, (st[0] * 2 + layer + 1) % 19 + 1]

    def val_map(st: list[int], layer: int) -> list[int]:
        return [(st[0] * 3 + st[1] + layer) % 97, (st[0] + st[1] * 5 + 2 * layer) % 97]

    def act_map(out: list[int]) -> list[int]:
        return [(out[0] * 7 + out[1] + 3) % 101, (out[0] + out[1] * 11 + 5) % 101]

    # Full N-row centralized simulation (integer-rounded rational mean on grid S_2p)
    S_2p = 1 << 20
    st_full = [[x % 101, (x // 101) % 101] for x in X_all]
    for lay in range(D_dep):
        phis = [feat_phi(s, lay) for s in st_full]
        psis = [feat_psi(s, lay) for s in st_full]
        vals = [val_map(s, lay) for s in st_full]
        nxt = []
        for i in range(N_2p):
            den = sum(sum(phis[i][k] * psis[j][k] for k in range(R_rk)) for j in range(N_2p))
            out_i = []
            for c in range(m_w):
                num = sum(sum(phis[i][k] * psis[j][k] for k in range(R_rk)) * vals[j][c] for j in range(N_2p))
                out_i.append((num * S_2p) // den)
            nxt.append(act_map(out_i))
        st_full = nxt

    # 2-party factorized simulation (Alice: 0..19, Bob: 20..29) sending ONLY R*(m+1) ints/layer
    st_A = [[x % 101, (x // 101) % 101] for x in X_all[:2 * n_p]]
    st_B = [[x % 101, (x // 101) % 101] for x in X_all[2 * n_p:]]
    msgs_sent = 0
    for lay in range(D_dep):
        psi_A = [feat_psi(s, lay) for s in st_A]
        val_A = [val_map(s, lay) for s in st_A]
        psi_B = [feat_psi(s, lay) for s in st_B]
        val_B = [val_map(s, lay) for s in st_B]
        # Alice summarizes G_A (R x m) and z_A (R)
        z_A = [sum(psi_A[j][k] for j in range(len(st_A))) for k in range(R_rk)]
        G_A = [[sum(psi_A[j][k] * val_A[j][c] for j in range(len(st_A))) for c in range(m_w)] for k in range(R_rk)]
        # Bob summarizes G_B (R x m) and z_B (R)
        z_B = [sum(psi_B[j][k] for j in range(len(st_B))) for k in range(R_rk)]
        G_B = [[sum(psi_B[j][k] * val_B[j][c] for j in range(len(st_B))) for c in range(m_w)] for k in range(R_rk)]
        msgs_sent += 2 * R_rk * (m_w + 1)
        z_tot = [z_A[k] + z_B[k] for k in range(R_rk)]
        G_tot = [[G_A[k][c] + G_B[k][c] for c in range(m_w)] for k in range(R_rk)]
        st_A = [
            act_map([
                (sum(feat_phi(s, lay)[k] * G_tot[k][c] for k in range(R_rk)) * S_2p)
                // sum(feat_phi(s, lay)[k] * z_tot[k] for k in range(R_rk))
                for c in range(m_w)
            ])
            for s in st_A
        ]
        st_B = [
            act_map([
                (sum(feat_phi(s, lay)[k] * G_tot[k][c] for k in range(R_rk)) * S_2p)
                // sum(feat_phi(s, lay)[k] * z_tot[k] for k in range(R_rk))
                for c in range(m_w)
            ])
            for s in st_B
        ]

    assert st_A + st_B == st_full
    print(f"  [2C] 2-party rank-{R_rk} D={D_dep} simulation: 30/30 rows BIT-EXACT "
          f"(scalars exchanged={msgs_sent} == 2*D*R*(m+1)={2*D_dep*R_rk*(m_w+1)}); "
          f"Sidon planted-triples clean={exact_match_trials}/20, min|X+X|={min_sumset}/{N_2p*(N_2p+1)//2}")
    print("  SUITE 2 PASS")


# ---------------------------------------------------------------------------
# SUITE 3: Theorem 3 — Simultaneous Evaluation of Shifted Decompositions
# ---------------------------------------------------------------------------

def poly_from_roots_mod(roots: list[int], P: int) -> list[int]:
    coeffs = [1]
    for r in roots:
        nxt = [0] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] = (nxt[i] - c * r) % P
            nxt[i + 1] = (nxt[i + 1] + c) % P
        coeffs = nxt
    return coeffs


def rank_mod_p(mat: list[list[int]], P: int) -> int:
    n = len(mat)
    m = len(mat[0])
    A = [[x % P for x in row] for row in mat]
    r = 0
    for col in range(m):
        piv = next((i for i in range(r, n) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], P - 2, P)
        A[r] = [(x * inv) % P for x in A[r]]
        for i in range(n):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[r][j]) % P for j in range(m)]
        r += 1
        if r == n:
            break
    return r


def suite3_shifted() -> None:
    print("=== SUITE 3: Theorem 3 (Shifted Decompositions — Algebraic Cover vs Sidon Hidden-Perm) ===")
    rng = Random(20260424)
    P = 65537
    # 3A: Exact binomial-shift rank-(g+1) factorization Q_u(-x_i - x_j) = U_i . V_j mod P
    for g in (4, 8):
        N = 16
        A = [rng.randrange(1, 5000) for _ in range(N)]
        B = [rng.randrange(1, 5000) for _ in range(N)]
        # Plant g roots in X_u matching (A[r], B[r]) for r < g
        X_u = [(-A[r] - B[r]) % P for r in range(g)]
        c = poly_from_roots_mod(X_u, P)  # deg g: sum_{k=0}^g c[k] z^k
        # Binomial shift: Q_u(-a - b) = sum_{t=0}^g [sum_{k=t}^g C(k,t) c[k] (-a)^{k-t}] (-b)^t
        U = []
        for a in A:
            row = []
            for t in range(g + 1):
                acc = 0
                for k in range(t, g + 1):
                    acc = (acc + math.comb(k, t) * c[k] * pow((-a) % P, k - t, P)) % P
                row.append(acc)
            U.append(row)
        V = [[pow((-b) % P, t, P) for t in range(g + 1)] for b in B]
        E = [[sum(U[i][t] * V[j][t] for t in range(g + 1)) % P for j in range(N)] for i in range(N)]
        # Verify E[i][j] == prod_{z in X_u} (-A[i] - B[j] - z) mod P identically
        zeros_found = []
        for i in range(N):
            for j in range(N):
                direct = 1
                for z in X_u:
                    direct = (direct * (-A[i] - B[j] - z)) % P
                assert E[i][j] == direct
                if E[i][j] == 0:
                    zeros_found.append((i, j))
        rk = rank_mod_p(E, P)
        assert rk == g + 1
        assert all((r, r) in zeros_found for r in range(g))
        # Integer bit-length blowup of prod_{z in X_u} (A[0] + B[0] + z) over Z (M = N^4)
        M_int = N ** 4
        int_prod = 1
        for r in range(g):
            int_prod *= (M_int - 1 - r)
        print(f"  [3A] Binomial-shift Q_u(-a-b) (g={g}, N={N}): exact_rank={rk} == g+1, "
              f"planted_zeros={sum((r,r) in zeros_found for r in range(g))}/{g}, "
              f"Z_bits={int_prod.bit_length()} (~g*log2 M={g * M_int.bit_length()})")

    # 3B: Sidon hidden-permutation separation: f(a_r + b_{r'}) = r - r' is well-defined & rank 2!
    n = 12
    M = (3 * n) ** 4
    A_s, B_s = [], []
    sums_seen = set()
    # Build Sidon pair (A_s, B_s) where all n^2 sums a_r + b_{r'} mod M are pairwise distinct
    while len(A_s) < n:
        a = rng.randrange(M)
        if a not in A_s:
            A_s.append(a)
    while len(B_s) < n:
        b = rng.randrange(M)
        new_s = {(a + b) % M for a in A_s}
        if len(new_s) == n and not (new_s & sums_seen):
            B_s.append(b)
            sums_seen |= new_s
    assert len(sums_seen) == n * n
    # Define f(s) on all n^2 sums s = (a_r + b_{r'}) mod M as r - r'
    f_map = {(A_s[r] + B_s[r2]) % M: (r - r2) for r in range(n) for r2 in range(n)}
    assert len(f_map) == n * n
    M_sidon = [[f_map[(A_s[r] + B_s[r2]) % M] for r2 in range(n)] for r in range(n)]
    rk_sidon = rank_mod_p(M_sidon, P)
    zero_pairs = [(r, r2) for r in range(n) for r2 in range(n) if M_sidon[r][r2] == 0]
    assert rk_sidon == 2 and zero_pairs == [(r, r) for r in range(n)]
    print(f"  [3B] Sidon hidden-perm f(a_r+b_r')=r-r' (n={n}, {len(f_map)}/{n*n} distinct sums): "
          f"exact_rank={rk_sidon}, zero_set==exact diagonal ({len(zero_pairs)}/{n})")
    print("  SUITE 3 PASS")


# ---------------------------------------------------------------------------
# SUITE 4: Theorem 4 — Modular List-Recovery Crossing Law Delta_q * (q/N) = N
# ---------------------------------------------------------------------------

def suite4_list_recovery() -> None:
    print("=== SUITE 4: Theorem 4 (Modular List-Recovery Crossing Law Delta_q * (q/N) = N) ===")
    rng = Random(20260425)
    for N in (64, 128):
        M = N ** 4
        # Build random Sidon-like input with 10 planted triples (Delta=1)
        X = [rng.randrange(M) for _ in range(N)]
        for r in range(10):
            X[20 + r] = (-X[r] - X[10 + r]) % M
        sweep = []
        for label, q_raw in [
            ("N^1.0", N),
            ("N^1.25", int(N ** 1.25)),
            ("N^1.5", int(N ** 1.5)),
            ("N^1.75", int(N ** 1.75)),
            ("2*N^2", 2 * N * N),
        ]:
            q = next_prime_gt(q_raw)
            mod_sums = Counter((y + z) % q for y in X for z in X)
            avg_delta_q = sum(mod_sums[(-x) % q] for x in X) / N
            ntt_w = q / N
            prod_ratio = (avg_delta_q * ntt_w) / N
            mx = max(avg_delta_q, ntt_w)
            assert mx >= 0.85 * math.sqrt(N)
            sweep.append(f"{label}(q={q}):Dq={avg_delta_q:.1f},q/N={ntt_w:.1f},prod/N={prod_ratio:.2f},max/sqrtN={mx/math.sqrt(N):.2f}")
        print(f"  [4A] Crossing sweep N={N}: " + " | ".join(sweep))

    # 4B: Multi-prime (R=5) list-recovery intersection test at q ~ N^1.3 vs q ~ 2*N^2
    N = 64
    M = N ** 4
    X = [rng.randrange(M) for _ in range(N)]
    for tag, q_base in [("N^1.3 (saturated)", int(N ** 1.3)), ("2*N^2 (unsaturated)", 2 * N * N)]:
        primes = []
        cur = q_base
        for _ in range(5):
            cur = next_prime_gt(cur)
            primes.append(cur)
        # Check how many of 200 random negative targets survive intersection of all 5 mod-q_r sumsets
        neg_targets = [rng.randrange(M) for _ in range(200)]
        sumsets_mod = [{(y + z) % p for y in X for z in X} for p in primes]
        surviving = sum(1 for t in neg_targets if all(((-t) % p) in sumsets_mod[idx] for idx, p in enumerate(primes)))
        print(f"  [4B] R=5 prime intersection N={N} [{tag}]: primes={primes}, surviving_neg={surviving}/200")
        if tag.startswith("N^1.3"):
            assert surviving == 200  # 0% pruned!
        else:
            assert surviving < 20    # strong pruning only at q >= 2*N^2!
    print("  SUITE 4 PASS")


# ---------------------------------------------------------------------------
# SUITE 5: Theorem 5 — Exponential Rank-2 Cut Separation (RealHead S=1, K=2)
# ---------------------------------------------------------------------------

def suite5_rank2_separation() -> None:
    print("=== SUITE 5: Theorem 5 (Rank-2 Cut Separation: D=1, W=O(log N) vs Low-Rank Omega(sqrt(N log N))) ===")
    rng = Random(20260426)

    # Exact 2-party cut (A, B) vs C with n=20 random bits Z in {0,1}^20, N=60 rows!
    # Alice holds 40 rows: rows 0..19 encode (key=r, bit=Z_r), rows 20..39 are filler (w=0).
    # Bob holds 20 rows: row 40+r queries key=r to read Z_r in D=1 layer of PosFree.outputGrid!
    # Strictly rank-2 logits s_{i,j} = beta * (2*q_i*k_j - k_j^2) (m_QK = 2!),
    # values v_j = 1 + w_j in {0, 1, 2}, grid S = 1 (K = 2 outcomes floor(u) in {0, 1})!
    n = 20
    N = 3 * n
    Z_bits = [rng.randrange(2) for _ in range(n)]
    beta = math.ceil(math.log(8 * N))  # O(log N)

    # Sender keys k_j and signed residuals w_j in {-1, 0, +1}:
    # Alice data row r (0 <= r < n): k = r, w = 2*Z_r - 1
    # Alice filler row (n <= j < 2n): k = n, w = 0
    # Bob query row r (2n <= j < 3n): k = r, w = 0
    # Wait: Bob's own row has k = r and w = 0, so at query q = r, the denominator is
    # (1 + 1) + tail, and numerator of w is (2*Z_r - 1) + tail!
    # Since |tail| <= N * exp(-beta) <= 1/8 < 1, sign(sum e^{s} w) == 2*Z_r - 1 identically!
    # So floor(mean(1 + w)) == Z_r identically (K = 2 outcomes, S = 1)!
    ks = [r for r in range(n)] + [n for _ in range(n)] + [r for r in range(n)]
    ws = [2 * Z_bits[r] - 1 for r in range(n)] + [0 for _ in range(n)] + [0 for _ in range(n)]
    vs = [Decimal(1 + w) for w in ws]

    def run_rank2_cut(beta_val: Decimal) -> int:
        correct = 0
        for r in range(n):
            q = Decimal(r)
            scores = [beta_val * (Decimal(2) * q * Decimal(k) - Decimal(k * k)) for k in ks]
            out = real_head_dec(1, scores, vs)
            pred = int(out)
            assert pred in (0, 1)
            if pred == Z_bits[r]:
                correct += 1
        return correct

    ok_exact = run_rank2_cut(Decimal(beta))
    assert ok_exact == n

    # Verify with arbitrary skewed positive multiplicities (replicate some rows)
    ks_dup = ks + [0, 0, 0, 5, 5, n, n]
    ws_dup = ws + [ws[0], ws[0], ws[0], ws[5], ws[5], 0, 0]
    vs_dup = [Decimal(1 + w) for w in ws_dup]
    beta_dup = Decimal(math.ceil(math.log(8 * len(ks_dup))))
    ok_dup = 0
    for r in range(n):
        q = Decimal(r)
        scores = [beta_dup * (Decimal(2) * q * Decimal(k) - Decimal(k * k)) for k in ks_dup]
        if int(real_head_dec(1, scores, vs_dup)) == Z_bits[r]:
            ok_dup += 1
    assert ok_dup == n

    # Adversarial sharpness control: tiny beta = 0.01 collapses matrix rank -> fails cut!
    ok_low_beta = run_rank2_cut(Decimal("0.01"))
    assert ok_low_beta < n

    # Check TraceWords alphabet size for this 1-layer rank-2 model:
    # Q entries: {2*beta*r, -beta}, K entries: {r, r^2}, V entries: {0, 1, 2}, outputs: {0, 1}
    print(f"  [5A] Rank-2 RealHead cut lookup (N={N}, n={n} bits, D=1, H=1, m_QK=2, S=1, K=2, beta={beta}): "
          f"exact={ok_exact}/{n}, skewed_mult={ok_dup}/{n}")
    print(f"  [5B] Adversarial low-spread control (beta=0.01): {ok_low_beta}/{n} (fails as predicted)")
    print("  SUITE 5 PASS")


def main() -> None:
    suite1_bloom()
    suite2_subspace()
    suite3_shifted()
    suite4_list_recovery()
    suite5_rank2_separation()
    print("\nALL 5 SUITES PASSED (0 ERRORS)")


if __name__ == "__main__":
    main()
