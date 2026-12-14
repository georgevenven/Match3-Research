"""Exact finite verification of counterexample to Q(B) <= (3/2) P(B) in sprint/one_hit.md."""
from fractions import Fraction

M = 12
n = 2
# Threshold: p(z) > 3 / (2*M) = 1/8
thresh = Fraction(3, 2 * M)

S = {1, 2, 3, 4}          # |S| = 4, 0 not in S
W = {(-z) % M for z in {1, 2, 3}}  # |W| = 3, subset of -S

# Verify Step 1 (Party 3): b3 = 1 iff unordered pair {y1, y2} has one 0 and one in S
pairs = [(a, b) for a in range(M) for b in range(M)]
R3_1 = [(a, b) for a, b in pairs if (a == 0 and b in S) or (b == 0 and a in S)]
R3_0 = [p for p in pairs if p not in R3_1]

def post(R):
    counts = [0] * M
    for a, b in R:
        counts[a] += 1
        counts[b] += 1
    tot = 2 * len(R)
    return [Fraction(c, tot) for c in counts]

p3_1 = post(R3_1)
p3_0 = post(R3_0)
S3_1 = {z for z in range(M) if p3_1[z] > thresh}
S3_0 = {z for z in range(M) if p3_0[z] > thresh}
assert S3_1 == {0}, f"S3_1={S3_1}, p3_1={p3_1}"
assert S3_0 == set(), f"S3_0={S3_0}"

# Step 2 (Party 1, only if b3 == 1): identical rule
R1_1, R1_0 = R3_1, R3_0
S1_1, S1_0 = S3_1, S3_0

# Step 3 (Party 2, only if b3 == 1 and b1 == 1): sends (w1 in W, w2 in W)
# Notice: this is 2 bits sent by Party 2 sequentially (c1 then c2), total h = 4 bits.
R2_by_c1 = {
    0: [(a, b) for a, b in pairs if a not in W],
    1: [(a, b) for a, b in pairs if a in W],
}
S2_c1 = {c1: {z for z in range(M) if post(R)[z] > thresh} for c1, R in R2_by_c1.items()}
R2_by_c1c2 = {
    (c1, c2): [(a, b) for a, b in pairs if (a in W) == bool(c1) and (b in W) == bool(c2)]
    for c1 in (0, 1) for c2 in (0, 1)
}
S2_final = {}
for (c1, c2), R in R2_by_c1c2.items():
    p = post(R)
    S2_final[(c1, c2)] = S2_c1[c1] | {z for z in range(M) if p[z] > thresh}

print("S3_1:", S3_1, "S3_0:", S3_0)
print("S2_c1:", S2_c1)
print("S2_final:", S2_final)
assert S2_final[(0, 0)] == set()
assert S2_final[(1, 0)] == W
assert S2_final[(0, 1)] == W
assert S2_final[(1, 1)] == W

# Exact computation over all (X1, X2, X3) and marks (I1, I2, I3):
# Since B can ONLY occur when b3 == 1 and b1 == 1 (otherwise <= 1 part can ever cross),
# and P(b3=1, b1=1) = Q(b3=1, b1=1), let's still sum over ALL inputs to be 100% certain!
P_B = Fraction(0)
Q_B = Fraction(0)
P_pairs = Fraction(0) # P(C1&C2) + P(C1&C3) + P(C2&C3)

# Distribution of (z1, z2, z3) on leaf (b3, b1, c1, c2):
# On b3=0 or b1=0, protocol stops immediately -> at most 1 part crossed -> B is impossible!
# On b3=1, b1=1:
prob_b3_1 = Fraction(len(R3_1), len(pairs))
prob_b1_1 = Fraction(len(R1_1), len(pairs))
for (c1, c2), R2 in R2_by_c1c2.items():
    prob_leaf = prob_b3_1 * prob_b1_1 * Fraction(len(R2), len(pairs))
    p2 = post(R2)
    s1, s2, s3 = S1_1, S2_final[(c1, c2)], S3_1
    for z1 in range(M):
        if p3_1[z1] == 0: continue
        for z2 in range(M):
            if p2[z2] == 0: continue
            for z3 in range(M):
                if p3_1[z3] == 0: continue
                wP = prob_leaf * p3_1[z1] * p2[z2] * p3_1[z3]
                c_1 = z1 in s1
                c_2 = z2 in s2
                c_3 = z3 in s3
                cnt = int(c_1) + int(c_2) + int(c_3)
                if cnt >= 2:
                    P_B += wP
                    if (z1 + z2 + z3) % M == 0:
                        Q_B += M * wP
                P_pairs += wP * (int(c_1 and c_2) + int(c_1 and c_3) + int(c_2 and c_3))

print(f"P(B) = {P_B} = {float(P_B):.8f}")
print(f"Q(B) = {Q_B} = {float(Q_B):.8f}")
print(f"Q(B) / P(B) = {Q_B / P_B} = {float(Q_B / P_B):.6f}")
print(f"Sum of pair probs = {P_pairs}, 3/2 * sum_pairs = {Fraction(3,2)*P_pairs}")
assert Q_B > Fraction(3, 2) * P_B
assert Q_B <= Fraction(3, 2) * P_pairs
print("CONFIRMED: Q(B) > (3/2) P(B), while Q(B) <= (3/2) * (P(C1&C2)+P(C1&C3)+P(C2&C3))!")
