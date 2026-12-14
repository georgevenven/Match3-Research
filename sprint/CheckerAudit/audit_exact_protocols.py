"""
Exact rational & full-enumeration verification of sprint/checkerboard.md equations (1)-(4).
Tests nontrivial multi-round interactive protocols (including leaves with zero base-orientation
mass that require (1,1) intersections, asymmetric adaptive branching, and majority/threshold
protocols).
"""

from fractions import Fraction
import itertools
import math

# Coordinate laws U and V: indexed by (x, y) in {(0,0),(0,1),(1,0),(1,1)}
U_LAW = {
    (0, 0): Fraction(2, 4),
    (0, 1): Fraction(1, 4),
    (1, 0): Fraction(1, 4),
    (1, 1): Fraction(0, 4),
}
V_LAW = {
    (0, 0): Fraction(3, 4),
    (0, 1): Fraction(0, 4),
    (1, 0): Fraction(0, 4),
    (1, 1): Fraction(1, 4),
}


def chi(bit: int) -> int:
    return 2 * bit - 1


def build_interactive_protocol_rects(n: int, mode: str):
    """
    Returns a partition of {0,1}^n x {0,1}^n into combinatorial rectangles (A_list, B_list)
    arising from a genuine multi-round adaptive deterministic protocol of cost <= h bits.
    Each leaf is represented by (A_mask_set, B_mask_set) where elements are bitmasks in 0..2^n-1.
    """
    all_x = list(range(1 << n))
    all_y = list(range(1 << n))

    if mode == "adaptive_3round_with_zero_mass_leaves":
        # Round 1 (Alice, 1 bit): a1 = x_0
        # Round 2 (Bob, 1 bit): if a1==1, b1 = y_0 (creates (1,1) leaf!); else b1 = (popcount(y) >= n//2)
        # Round 3 (Alice, 1 bit):
        #   if (a1,b1)==(1,1): a2 = (x_1 & x_2) if n>=3 else x_1   (ALL leaves here have x_0=y_0=1 -> ZERO base mass!)
        #   if (a1,b1)==(1,0): a2 = (popcount(x) % 2)
        #   if (a1,b1)==(0,1): a2 = (x_1 ^ x_{n-1})
        #   if (a1,b1)==(0,0): a2 = (popcount(x) >= 2)
        # Round 4 (Bob, 1 bit):
        #   if a2==1: b2 = (y_1 & y_{n-1})
        #   else: b2 = (popcount(y) % 2)
        # Total h = 4 bits, 16 leaves, genuine 4-round interactive protocol.
        leaves = {}
        for x in all_x:
            for y in all_y:
                a1 = (x >> 0) & 1
                if a1 == 1:
                    b1 = (y >> 0) & 1
                else:
                    b1 = 1 if bin(y).count("1") >= (n // 2) else 0
                if (a1, b1) == (1, 1):
                    a2 = ((x >> 1) & 1) & ((x >> min(2, n - 1)) & 1)
                elif (a1, b1) == (1, 0):
                    a2 = bin(x).count("1") % 2
                elif (a1, b1) == (0, 1):
                    a2 = ((x >> 1) & 1) ^ ((x >> (n - 1)) & 1)
                else:
                    a2 = 1 if bin(x).count("1") >= 2 else 0
                if a2 == 1:
                    b2 = ((y >> 1) & 1) & ((y >> (n - 1)) & 1)
                else:
                    b2 = bin(y).count("1") % 2
                tr = (a1, b1, a2, b2)
                leaves.setdefault(tr, (set(), set()))
                leaves[tr][0].add(x)
                leaves[tr][1].add(y)
        # Verify it is an exact rectangle partition!
        total = 0
        for tr, (A, B) in leaves.items():
            total += len(A) * len(B)
        assert total == (1 << (2 * n)), "Not a valid rectangle partition!"
        return 4, [(frozenset(A), frozenset(B)) for A, B in leaves.values()]

    elif mode == "disjointness_probe_3bit":
        # Alice sends (x_0, x_1), Bob replies 1 if (x_0&y_0)|(x_1&y_1) else 0. h = 3.
        leaves = {}
        for x in all_x:
            for y in all_y:
                a1 = (x >> 0) & 1
                a2 = (x >> 1) & 1
                b1 = 1 if ((a1 & ((y >> 0) & 1)) | (a2 & ((y >> 1) & 1))) else 0
                tr = (a1, a2, b1)
                leaves.setdefault(tr, (set(), set()))
                leaves[tr][0].add(x)
                leaves[tr][1].add(y)
        total = sum(len(A) * len(B) for A, B in leaves.values())
        assert total == (1 << (2 * n))
        return 3, [(frozenset(A), frozenset(B)) for A, B in leaves.values()]

    elif mode == "threshold_2bit":
        # Alice sends 1[|x| >= ceil(n/4)], Bob sends 1[|y| >= ceil(n/4)]. h = 2.
        thr = (n + 3) // 4
        leaves = {}
        for x in all_x:
            for y in all_y:
                tr = (1 if bin(x).count("1") >= thr else 0,
                      1 if bin(y).count("1") >= thr else 0)
                leaves.setdefault(tr, (set(), set()))
                leaves[tr][0].add(x)
                leaves[tr][1].add(y)
        return 2, [(frozenset(A), frozenset(B)) for A, B in leaves.values()]
    else:
        raise ValueError(mode)


def leaf_stats_for_J_sigma(n: int, rects, J_tuple, sigma_A_mask: int):
    r"""
    Given J (tuple of coord indices) and sigma_A_mask (bitmask over [n]\J of Alice-oriented coords):
    - Alice fair bits: J | sigma_A_mask; Alice 0 bits: rest (sigma_B_mask)
    - Bob fair bits: J | sigma_B_mask; Bob 0 bits: rest (sigma_A_mask)
    Returns exact stats for each leaf:
      a, b, u, v, D_A_J, D_B_J, a_T dict, b_T dict
    """
    J_mask = 0
    for i in J_tuple:
        J_mask |= (1 << i)
    all_mask = (1 << n) - 1
    outside_mask = all_mask ^ J_mask
    sigma_B_mask = outside_mask ^ sigma_A_mask

    # Generate valid x and y supports for Alice (fair on J|sigma_A, 0 on sigma_B)
    # and Bob (fair on J|sigma_B, 0 on sigma_A).
    # Also for every subset T of J: b_T has Bob fair on T | sigma_B, 0 on (J\T) | sigma_A.
    J_list = list(J_tuple)
    r = len(J_list)

    def enum_submasks(fair_mask):
        bits = [i for i in range(n) if (fair_mask >> i) & 1]
        res = []
        for m in range(1 << len(bits)):
            val = 0
            for idx, bpos in enumerate(bits):
                if (m >> idx) & 1:
                    val |= (1 << bpos)
            res.append(val)
        return res

    # Precompute supports for every subset T of J (represented by bitmask t_idx in 0..2^r-1)
    T_masks = []
    for t_idx in range(1 << r):
        tm = 0
        for idx, coord in enumerate(J_list):
            if (t_idx >> idx) & 1:
                tm |= (1 << coord)
        T_masks.append(tm)

    A_fair_full = J_mask | sigma_A_mask
    B_fair_full = J_mask | sigma_B_mask
    A_sup_full = enum_submasks(A_fair_full)
    B_sup_full = enum_submasks(B_fair_full)
    denom_A_full = Fraction(1, len(A_sup_full))
    denom_B_full = Fraction(1, len(B_sup_full))

    A_sups_T = [enum_submasks(tm | sigma_A_mask) for tm in T_masks]
    B_sups_T = [enum_submasks(tm | sigma_B_mask) for tm in T_masks]

    def parity_on_mask(val, mask):
        cnt_zeros = 0
        # chi(1)=1, chi(0)=-1 -> parity = (-1)^(# zeros in mask)
        m = mask
        while m:
            lsb = m & -m
            if not (val & lsb):
                cnt_zeros += 1
            m ^= lsb
        return -1 if (cnt_zeros & 1) else 1

    par_A_J = {x: parity_on_mask(x, J_mask) for x in A_sup_full}
    par_B_J = {y: parity_on_mask(y, J_mask) for y in B_sup_full}

    full_idx = (1 << r) - 1
    out = []
    for A, B in rects:
        a_T = [Fraction(sum(1 for x in A_sups_T[t] if x in A), len(A_sups_T[t])) for t in range(1 << r)]
        b_T = [Fraction(sum(1 for y in B_sups_T[t] if y in B), len(B_sups_T[t])) for t in range(1 << r)]
        a = a_T[full_idx]
        b = b_T[full_idx]
        if a > 0:
            au = sum(par_A_J[x] for x in A_sup_full if x in A) * denom_A_full
            u = au / a
        else:
            u = Fraction(0)
        if b > 0:
            bv = sum(par_B_J[y] for y in B_sup_full if y in B) * denom_B_full
            v = bv / b
        else:
            v = Fraction(0)

        def check_D(masses_T, t_idx):
            s = Fraction(0)
            for idx in range(r):
                if (t_idx >> idx) & 1:
                    s += masses_T[t_idx ^ (1 << idx)]
            return 2 * s <= masses_T[t_idx]

        D_A = [check_D(a_T, t) for t in range(1 << r)]
        D_B = [check_D(b_T, t) for t in range(1 << r)]
        out.append({
            "a": a, "b": b, "u": u, "v": v,
            "a_T": a_T, "b_T": b_T, "D_A": D_A, "D_B": D_B
        })
    return out


def exact_delta_k_L_j(n: int, rects, j: int, k: int):
    """Computes exact ||Delta^k L_j||_1 directly from U and V definitions."""
    # Compute L_m for m = j .. j+k
    L = {}
    all_coords = list(range(n))
    for m in range(j, j + k + 1):
        # Average over all subsets S of size m
        dist = [Fraction(0) for _ in rects]
        subsets = list(itertools.combinations(all_coords, m))
        w_sub = Fraction(1, len(subsets))
        # Direct sum over all (x, y)
        # Faster: for each S, compute prob of each (A, B) by factoring? No, U,V are product across coords!
        # Wait: under fixed S, coordinates are independent, NOT A x B independent!
        # For n <= 5, 2^(2n) <= 1024, direct enumeration is instant.
        for S in subsets:
            S_set = set(S)
            # Compute P_S(x, y) for each (x, y)
            # Map (x, y) to leaf index once
            for leaf_idx, (A, B) in enumerate(rects):
                p_leaf = Fraction(0)
                for x in A:
                    for y in B:
                        p = Fraction(1)
                        for i in range(n):
                            xb = (x >> i) & 1
                            yb = (y >> i) & 1
                            p *= V_LAW[(xb, yb)] if i in S_set else U_LAW[(xb, yb)]
                            if p == 0:
                                break
                        p_leaf += p
                dist[leaf_idx] += w_sub * p_leaf
        L[m] = dist

    # Delta^k L_j = sum_{i=0}^k (-1)^{k-i} C(k,i) L_{j+i}
    diff = [Fraction(0) for _ in rects]
    for i in range(k + 1):
        coeff = ((-1) ** (k - i)) * math.comb(k, i)
        for leaf_idx in range(len(rects)):
            diff[leaf_idx] += coeff * L[j + i][leaf_idx]
    return sum(abs(v) for v in diff)


def audit_protocol(n: int, mode: str):
    h, rects = build_interactive_protocol_rects(n, mode)
    print(f"\n=== Auditing mode={mode}, n={n}, h={h}, leaves={len(rects)} ===")

    # Check zero-base-mass leaves exist
    zero_base = 0
    for A, B in rects:
        has_disj = any((x & y) == 0 for x in A for y in B)
        if not has_disj:
            zero_base += 1
    print(f"  Leaves with ZERO mass under ALL base orientations: {zero_base}")

    S_vals = {0: Fraction(2)}
    max_energy_ratio = Fraction(0)
    max_eq3_ratio = Fraction(0)
    eq2_max_err = Fraction(0)

    # First compute exact S_r for r = 0..min(n, 4) and check (2), (3), energy bound
    max_r = min(n, 4)
    for r in range(1, max_r + 1):
        J_combos = list(itertools.combinations(range(n), r))
        total_S = Fraction(0)
        total_W = Fraction(0)
        count = 0
        for J in J_combos:
            outside = [i for i in range(n) if i not in J]
            for om in range(1 << len(outside)):
                sigma_A_mask = 0
                for idx, coord in enumerate(outside):
                    if (om >> idx) & 1:
                        sigma_A_mask |= (1 << coord)
                stats = leaf_stats_for_J_sigma(n, rects, J, sigma_A_mask)
                count += 1

                # Check Eq (2): sum abuv == 0
                s_abuv = sum(st["a"] * st["b"] * st["u"] * st["v"] for st in stats)
                assert s_abuv == 0, f"Eq (2) FAILED! s_abuv={s_abuv}"
                eq2_max_err = max(eq2_max_err, abs(s_abuv))

                # Check Eq (3) and conditional parity bound >= 1/2 on every leaf
                full_idx = (1 << r) - 1
                for st in stats:
                    if st["D_B"][full_idx] and st["b"] > 0:
                        assert st["v"] >= Fraction(1, 2), f"Parity bound failed: v={st['v']}"
                    if st["D_A"][full_idx] and st["a"] > 0:
                        assert st["u"] >= Fraction(1, 2), f"Parity bound failed: u={st['u']}"

                    rhs_B = Fraction(0)
                    for t_idx in range(1 << r):
                        if st["D_B"][t_idx]:
                            t_sz = bin(t_idx).count("1")
                            rhs_B += (2 ** (r - t_sz)) * math.factorial(r - t_sz) * st["b_T"][t_idx]
                    assert st["b"] <= rhs_B, f"Eq (3) FAILED! b={st['b']} > rhs={rhs_B}"
                    if rhs_B > 0:
                        max_eq3_ratio = max(max_eq3_ratio, st["b"] / rhs_B)

                # Energy and W for this fixed (J, sigma)
                E_loc = sum(st["a"] * st["b"] * (st["u"] ** 2 + st["v"] ** 2) for st in stats)
                W_loc = sum(
                    st["a"] * st["b"] * (
                        (st["u"] ** 2 if not st["D_B"][full_idx] else 0) +
                        (st["v"] ** 2 if not st["D_A"][full_idx] else 0)
                    ) for st in stats
                )
                assert E_loc <= 25 * W_loc, f"Energy bound FAILED! E={E_loc}, W={W_loc}"
                assert E_loc <= 10 * W_loc, f"Sharpened energy bound 10 FAILED! E={E_loc}, W={W_loc}"
                if W_loc > 0:
                    max_energy_ratio = max(max_energy_ratio, E_loc / W_loc)
                total_S += E_loc
                total_W += W_loc

        S_vals[r] = total_S / count
        d_norm = exact_delta_k_L_j(n, rects, 0, r)
        assert d_norm <= S_vals[r] / 2, f"||Delta^k L_0||_1 > S_k/2!"
        print(f"  r={r}: ||Delta^r L_0||_1 = {float(d_norm):.6e}, S_r/2 = {float(S_vals[r]/2):.6e}, "
              f"ratio E/W <= {float(max_energy_ratio):.4f}")

    # Now check EXACT change-of-experiment identity in Section 3 (eq. (4)) and Bonami-Beckner!
    print("  Checking exact change-of-experiment identity & Bonami-Beckner:")
    for r in range(1, max_r + 1):
        for t in range(0, r):
            l = r - t
            # LHS: E_{(T, L, sigma)} sum_leaves a b_T u^2 1_{D_B(T)}
            lhs_sum = Fraction(0)
            lhs_cnt = 0
            for T in itertools.combinations(range(n), t):
                rem_after_T = [i for i in range(n) if i not in T]
                for L in itertools.combinations(rem_after_T, l):
                    J = tuple(sorted(T + L))
                    # index of T inside J
                    t_idx = 0
                    for idx, coord in enumerate(J):
                        if coord in T:
                            t_idx |= (1 << idx)
                    outside = [i for i in range(n) if i not in J]
                    for om in range(1 << len(outside)):
                        sigma_A_mask = 0
                        for idx, coord in enumerate(outside):
                            if (om >> idx) & 1:
                                sigma_A_mask |= (1 << coord)
                        stats = leaf_stats_for_J_sigma(n, rects, J, sigma_A_mask)
                        lhs_cnt += 1
                        for st in stats:
                            if st["D_B"][t_idx]:
                                lhs_sum += st["a"] * st["b_T"][t_idx] * (st["u"] ** 2)
            lhs = lhs_sum / lhs_cnt

            # RHS: (2^l / C(n-t, l)) * E_{(T, tau)} sum_leaves a^{(t)} b^{(t)} 1_{D_B(T)} sum_{L subset O_A(tau), |L|=l} u_{T U L}^2
            rhs_sum = Fraction(0)
            rhs_cnt = 0
            p_val = 2 + h + (r + 2) * math.log2(2 * n)
            max_bb_ratio = 0.0
            for T in itertools.combinations(range(n), t):
                outside_T = [i for i in range(n) if i not in T]
                T_mask = sum(1 << i for i in T)
                for om in range(1 << len(outside_T)):
                    O_A = [coord for idx, coord in enumerate(outside_T) if (om >> idx) & 1]
                    tau_A_mask = sum(1 << i for i in O_A)
                    stats_t = leaf_stats_for_J_sigma(n, rects, T, tau_A_mask)
                    rhs_cnt += 1
                    full_t_idx = (1 << t) - 1

                    # For each leaf, compute sum_{L subset O_A, |L|=l} u_{T U L}^2
                    # Precompute Alice fair support for (T, tau)
                    A_fair = T_mask | tau_A_mask
                    bits_A = [i for i in range(n) if (A_fair >> i) & 1]
                    A_sup = []
                    for m in range(1 << len(bits_A)):
                        val = 0
                        for idx, bpos in enumerate(bits_A):
                            if (m >> idx) & 1:
                                val |= (1 << bpos)
                        A_sup.append(val)
                    denom_A = Fraction(1, len(A_sup))

                    L_masks = [sum(1 << i for i in L) for L in itertools.combinations(O_A, l)]

                    def par(val, mask):
                        c = 0
                        m = mask
                        while m:
                            lsb = m & -m
                            if not (val & lsb):
                                c += 1
                            m ^= lsb
                        return -1 if (c & 1) else 1

                    for leaf_idx, (A, B) in enumerate(rects):
                        st = stats_t[leaf_idx]
                        if st["a"] == 0:
                            continue
                        sum_u2 = Fraction(0)
                        for lm in L_masks:
                            comb_mask = T_mask | lm
                            au = sum(par(x, comb_mask) for x in A_sup if x in A) * denom_A
                            u = au / st["a"]
                            sum_u2 += u * u
                        if float(st["a"]) >= 2 ** (-p_val):
                            bb_bound = (4 * p_val / l) ** l
                            ratio = float(sum_u2) / bb_bound
                            assert ratio <= 1.0 + 1e-12, f"Bonami-Beckner failed! ratio={ratio}"
                            max_bb_ratio = max(max_bb_ratio, ratio)
                        if st["D_B"][full_t_idx]:
                            rhs_sum += st["a"] * st["b"] * sum_u2

            rhs = Fraction(2 ** l, math.comb(n - t, l)) * (rhs_sum / rhs_cnt)
            assert lhs == rhs, f"Change-of-experiment MISMATCH! r={r}, t={t}: lhs={lhs} != rhs={rhs}"

            # Check eq (4) upper bound (only claimed for k <= n/2, check anyway)
            if r <= n // 2:
                eq4_ub = 4 * ((16 * p_val / n) ** l) * float(S_vals[t]) + 2 ** (h - p_val)
                assert float(lhs) <= eq4_ub + 1e-15, f"Eq (4) bound failed!"
    print(f"  ALL exact checks PASSED! (eq2_err={eq2_max_err}, max E/W={float(max_energy_ratio):.4f} <= 10 <= 25, "
          f"max b/rhs_eq3={float(max_eq3_ratio):.4f} <= 1)")


if __name__ == "__main__":
    for mode in ["adaptive_3round_with_zero_mass_leaves", "disjointness_probe_3bit", "threshold_2bit"]:
        audit_protocol(4, mode)
    audit_protocol(5, "adaptive_3round_with_zero_mass_leaves")
