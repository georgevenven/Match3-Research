"""Exact finite tests for sprint/one_hit.md:
1) Counterexample to Q(B) <= (3/2) P(B) at N=6, M=12 (ratio 5/3) and at N=6, M=N^4=1296 (ratio > 1.79).
2) Verification of fixed 3-party dyadic floor sign comparison protocol across edge cases (sum in {-3,-2,-1,0,1}, huge signed values).
"""
from fractions import Fraction
import random

def test_qb_counterexample(M):
    # N = 6, n = 2 per part, M divisible by 6
    assert M % 6 == 0
    thresh = Fraction(3, 2 * M)
    s_size = M // 3              # p3(z) = (1/2) / (M/3) = 3/(2M) -> does NOT cross
    w_size = M // 3 - 1          # on (1,0), p2(z) = (1/2) / (M/3 - 1) > 3/(2M) -> crosses!
    # Check thresholds analytically:
    # Step 1 (Party 3): b3=1 iff {y1,y2} has one 0 and one in S (|S|=M/3, 0 not in S).
    #   P(b3=1) = 2 * s_size / M^2.
    #   On b3=1: p3(0) = 1/2 > 3/(2M) (crosses), p3(z in S) = 3/(2M) (does not cross).
    #   On b3=0: max p3(z) = (1/M) / (1 - P(b3=1)) <= 3/(2M) for M >= 12.
    p_b3 = Fraction(2 * s_size, M * M)
    assert Fraction(1, M) / (1 - p_b3) <= thresh
    # Step 2 (Party 1, only if b3=1): same rule.
    # Step 3 (Party 2, only if b3=1 and b1=1): sends c1=(w1 in W), c2=(w2 in W), W subset of -S, |W|=w_size.
    w = Fraction(w_size, M)
    assert Fraction(1, 2 * w_size) > thresh
    assert Fraction(1, 2 * (M - w_size)) <= thresh
    assert Fraction(1, M - w_size) <= thresh
    # Under P given b3=b1=1:
    #   C1: z1=0 (prob 1/2), C3: z3=0 (prob 1/2), C2: z2 in W (prob w, since W always crosses when z2 in W).
    #   P(B | b3=b1=1) = 1/4 + 2 * (1/2) * (1/2) * w = 1/4 + w/2
    P_B_cond = Fraction(1, 4) + w / 2
    # Under Q given b3=b1=1 (note Q(b3=b1=1) = P(b3=b1=1)):
    #   C1 & C3: z1=0, z3=0 => z2=0 (not in W), Q-prob = M * (1/2)*(1/M)*(1/2) = 1/4.
    #   C1 & C2 & ~C3: z1=0, z2 in W => z3=-z2 in S, Q-prob = M * (1/2) * sum_{z2 in W} (1/M) * (3/(2M)) = (3/4) * w.
    #   ~C1 & C2 & C3: symmetric => (3/4) * w.
    Q_B_cond = Fraction(1, 4) + Fraction(3, 2) * w
    # Sum of pair probs under P given b3=b1=1:
    #   P(C1&C3)=1/4, P(C1&C2)=w/2, P(C2&C3)=w/2 => sum = 1/4 + w.
    P_pairs_cond = Fraction(1, 4) + w
    ratio = Q_B_cond / P_B_cond
    print(f"M={M}: Q(B)/P(B) = {ratio} = {float(ratio):.6f}, Q(B)/(sum_pairs) = {float(Q_B_cond/P_pairs_cond):.6f}")
    assert ratio > Fraction(3, 2)
    assert Q_B_cond <= Fraction(3, 2) * P_pairs_cond

test_qb_counterexample(12)
test_qb_counterexample(6**4)  # M = N^4 = 1296!

# Test dyadic floor binary search exact logic
def floor_sign_protocol(A, B, C, J):
    def s(j):
        return (A >> j) + (B >> j) + (C >> j)
    assert -3 <= s(J) <= 0
    if s(J) not in (-2, -1):
        return s(J) >= 0
    if s(0) in (-2, -1):
        return False  # unambiguously negative at j=0
    lo, hi = 0, J
    # Invariant: s(lo) not in {-2, -1}, s(hi) in {-2, -1}
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if s(mid) in (-2, -1):
            hi = mid
        else:
            lo = mid
    assert s(lo) in (-4, -3, 0, 1)
    return s(lo) in (0, 1)

rng = random.Random(42)
J = 60
lim = (1 << J) - 1
edge_cases = [
    (0, 0, 0), (0, 0, -1), (0, -1, -1), (-1, -1, -1), (5, -3, -2),
    (5, -3, -3), (5, -3, -4), (5, -3, -5), (lim, -lim, 0), (lim, -lim, -1),
    (-lim, -lim, -lim), (lim, lim, lim), (1 << 59, -(1 << 59), 0), (1 << 59, -(1 << 59), -1)
]
for A, B, C in edge_cases:
    assert floor_sign_protocol(A, B, C, J) == (A + B + C >= 0), (A, B, C)
for _ in range(5000):
    A = rng.randint(-lim, lim)
    B = rng.randint(-lim, lim)
    C = rng.randint(-lim, lim)
    assert floor_sign_protocol(A, B, C, J) == (A + B + C >= 0)
print("Dyadic floor protocol verified on all edge + 5000 random cases!")
