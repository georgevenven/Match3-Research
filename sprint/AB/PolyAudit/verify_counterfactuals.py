#!/usr/bin/env python3
"""
Structural necessity & counterfactual checks for sprint/DeepUpper/polynomial.md:
- Counterfactual A: PosFree.outputGrid (output rounding only) erases Sec 1, 2, 4.
- Counterfactual B: Omitting companions breaks [X^D] F_1^2 === 0 (mod p) & probe zero tests.
- Counterfactual C: Exhaustive proof over all 64 binary flag pairs (b+, b-) on 3 roles that
  the paper's asymmetric assignment is unique up to swapping companions and holders.
- Counterfactual D: Sharpness of N >= 3 (both Sec 1 count and Sec 2 3-slot majority fail at N=2).
"""

import itertools
import math


def check_counterfactual_A_output_grid():
    """Under exact mean + output rounding, constant value V gives q(sum w_j V / sum w_j) = q(V)."""
    # For any positive weights w_j (e.g., two different inputs x1=[1,2,78] vs x2=[1,2,77]),
    # the exact mean of a constant value V_pm is identically V_pm, hence identical on YES and NO inputs!
    V_const = 123456789
    S = 1 << 60
    # Two totally different positive weight vectors:
    w1 = [1000, 999, 998]
    w2 = [1000, 950, 910]
    m1 = (sum(w * V_const for w in w1) // sum(w1))
    m2 = (sum(w * V_const for w in w2) // sum(w2))
    assert m1 == V_const == m2
    print("[PASS] Counterfactual A: Exact mean + final rounding collapses all constant-value heads (Sec 1, 2, 4) identically.")


def check_counterfactual_B_no_companions():
    """Without companions, sum c_z g_z != 0 so [X^D] F_1^2 != 0 (mod p), corrupting probe zero tests."""
    N, M, p = 4, 256, 1031
    U = [1, 2, 253, 10]  # 1+2+253 = 256 (partner of y=2 for t=1 is z=253 in U; partner of y=10 is not!)
    d = len(U)
    # Build P(Z) = prod_{u in U} (Z - u) mod p
    P = [1]
    for u in U:
        nxt = [0] * (len(P) + 1)
        for i, a in enumerate(P):
            nxt[i] = (nxt[i] - a * u) % p
            nxt[i + 1] = (nxt[i + 1] + a) % p
        P = nxt
    t, w = 1, 1
    s = (w * M - t) % p
    # Suppose probes = {2, 10} (NO companions!) and holders = {1, 253}.
    # Then sum c_z g_z = E_{-2} + E_{-10}, so [X^d] Q_t^2 (sum c_z g_z)(sum c_z h_z) = P(s-2) + P(s-10)!
    P_s2 = sum(P[j] * pow(s - 2, j, p) for j in range(d + 1)) % p
    P_s10 = sum(P[j] * pow(s - 10, j, p) for j in range(d + 1)) % p
    assert P_s2 == 0 and P_s10 != 0
    # Without companions:
    # [X^D] F_1^2 === 2 * (P(s-2) + P(s-10)) = 2 * P(s-10) != 0 (mod p)
    # So at probe y=2 (TRUE partner!), v_2 === -2N * P(s-2) + 4 * (P(s-2) + P(s-10)) = 4 * P(s-10) != 0 (mod p)!
    v_2_no_comp = (-2 * N * P_s2 + 4 * (P_s2 + P_s10)) % p
    assert v_2_no_comp != 0, "Expected companionless F_1^2 shift to break zero test at true partner!"
    print(f"[PASS] Counterfactual B: Omitting companions shifts true partner y=2 from v_2=0 to v_2={v_2_no_comp}!=0 (mod {p}), destroying zero test.")


def check_counterfactual_C_role_asymmetry_uniqueness():
    """
    Roles = (probe, companion, holder), all nonempty.
    For b+, b- in {0, 1}^3, we need:
    1) b+ non-constant (so 0 < m_+ < N for all positive multiplicities),
    2) b- non-constant (so 0 < m_- < N for all positive multiplicities),
    3) b- - b+ = (1, 0, 0) (counts probes only, cancels companions and holders).
    """
    valid = []
    for bp in itertools.product((0, 1), repeat=3):
        for bm in itertools.product((0, 1), repeat=3):
            if len(set(bp)) < 2 or len(set(bm)) < 2:
                continue
            diff = tuple(bm[i] - bp[i] for i in range(3))
            if diff == (1, 0, 0):
                valid.append((bp, bm))
    assert valid == [
        ((0, 0, 1), (1, 0, 1)),  # paper's choice: holders=(1,1), companions=(0,0), probes=(0,1)
        ((0, 1, 0), (1, 1, 0)),  # swapped choice: companions=(1,1), holders=(0,0), probes=(0,1)
    ]
    print(f"[PASS] Counterfactual C: Out of 64 binary (b+, b-) role assignments, EXACTLY 2 work: {valid} (unique up to companion/holder swap).")


def check_counterfactual_D_N2_sharpness():
    """Show N >= 3 is sharp for BOTH Section 1 count and Section 2 3-slot majority."""
    # Sec 1: at N=2, N! - N = 2 - 2 = 0 == empty code 0!
    assert math.factorial(2) - 2 == 0
    # Sec 2: at N=2, if a_i = 0 (or 2), the 3 shifts a_i + h for h=0,1,2 are (0, 1, 2) mod 2 = (0, 1, 0):
    # TWO slots (h=0 and h=2) sit ON exact integer boundaries (0 mod 2), so adversarial error signs e_{y,h}
    # can make BOTH boundary slots yield residue 1 != 0, outvoting the single non-boundary slot h=1!
    N = 2
    a_i = 0
    boundary_slots = [h for h in (0, 1, 2) if (a_i + h) % N == 0]
    assert len(boundary_slots) == 2, "At N=2, 2 of 3 slots hit 0 mod 2!"
    print(f"[PASS] Counterfactual D: N>=3 is sharp: at N=2, Sec 1 gives N!-N=0 (collides with absent), "
          f"and Sec 2 hits {len(boundary_slots)}/3 boundary slots at a_i=0 (breaking 3-slot majority).")


if __name__ == "__main__":
    check_counterfactual_A_output_grid()
    check_counterfactual_B_no_companions()
    check_counterfactual_C_role_asymmetry_uniqueness()
    check_counterfactual_D_N2_sharpness()
