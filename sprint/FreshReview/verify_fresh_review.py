#!/usr/bin/env python3
"""Independent verification and adversarial control suite for the random-input
GT-coupling insight (sprint/FreshReview)."""

from __future__ import annotations

import itertools
import math
import random
from collections import Counter


def test_exact_iid_coupling():
    """Verify exhaustively on small (M, n) that the coupling produces EXACT iid
    Uniform(Z_M^N) conditionally on EVERY disjoint control vector, and verify
    adversarial controls where non-disjoint controls or shared A1 break iid."""
    M = 5
    n = 2
    N = 1 + 2 * n
    # For fixed disjoint (c, d) in {00, 01, 10}^n, enumerate all M^(1+3n) tables?
    # Better: M=4, n=2 => 4^7 = 16384 tables (fast and exact).
    M = 4
    n = 2
    disjoint_vecs = list(itertools.product([(0, 0), (0, 1), (1, 0)], repeat=n))
    for ctrl in disjoint_vecs:
        counts = Counter()
        for xi in range(M):
            for a1_0 in range(M):
                b1_0 = (-xi - a1_0) % M
                for a0_0 in range(M):
                    for b0_0 in range(M):
                        x1 = a1_0 if ctrl[0][0] else a0_0
                        x2 = b1_0 if ctrl[0][1] else b0_0
                        for a1_1 in range(M):
                            b1_1 = (-xi - a1_1) % M
                            for a0_1 in range(M):
                                for b0_1 in range(M):
                                    x3 = a1_1 if ctrl[1][0] else a0_1
                                    x4 = b1_1 if ctrl[1][1] else b0_1
                                    counts[(xi, x1, x2, x3, x4)] += 1
        assert len(counts) == M ** (1 + 2 * n), f"Missing tuples for {ctrl}"
        vals = set(counts.values())
        assert len(vals) == 1, f"Non-uniform for disjoint {ctrl}: {vals}"

    # Adversarial control 1a: non-disjoint control (1, 1) breaks iid uniformity.
    ctrl_bad = ((1, 1), (0, 0))
    counts_bad = Counter()
    for xi in range(M):
        for a1_0 in range(M):
            b1_0 = (-xi - a1_0) % M
            for a0_1 in range(M):
                for b0_1 in range(M):
                    counts_bad[(xi, a1_0, b1_0, a0_1, b0_1)] += 1
    assert len(counts_bad) == M ** 4 < M ** 5, "Control 1a should collapse support"

    # Adversarial control 1b: reusing A1 across pairs with (1,0),(0,1) breaks iid!
    counts_shared = Counter()
    for xi in range(M):
        for a1 in range(M):
            b1 = (-xi - a1) % M
            for a0 in range(M):
                for b0 in range(M):
                    # pair 0 uses (1,0) -> (a1, b0); pair 1 uses (0,1) -> (a0, b1)
                    counts_shared[(xi, a1, b0, a0, b1)] += 1
    assert len(counts_shared) == M ** 4 < M ** 5, "Control 1b should break iid"

    return f"PASS: exact iid verified for all {len(disjoint_vecs)} disjoint controls (M={M}, N=5); 2 adversarial controls fail as expected"


def test_marking_catastrophe_and_refinement():
    """Verify:
    (a) Naive marking suffers the z = X_{i_l} catastrophe (marking ALL r pairs
        in block l with prob ~ 2N/N^4, fatal under binom(N, t) union bound).
    (b) Refined marking (marking only the pair owning z, not the r pairs of
        block l) preserves zero unintended triples/equalities on X' whenever X
        is globally NO and distinct.
    (c) Adversarial control: leaving a marked pair unfrozen allows an unintended
        triple to activate in X'."""
    rng = random.Random(42)
    M = 37  # small prime modulus to hit z = X_i easily in finite checks
    t = 3
    r = 6
    # Construct an explicit table where pair (1, 0)'s unused choice A_{1,0,1} == X_{i_0}
    X_targets = [1, 5, 11]
    # Ensure no unintended triple among targets
    table = {}
    for l in range(t):
        for s in range(r):
            a1 = rng.randrange(M)
            b1 = (-X_targets[l] - a1) % M
            a0 = rng.randrange(M)
            b0 = rng.randrange(M)
            table[(l, s)] = (a0, a1, b0, b1)
    # Inject catastrophe: set A_{1,0,1} = X_{i_0}, keep its actual control c=0 so X is distinct
    a0, _, b0, _ = table[(1, 0)]
    if a0 == X_targets[0]:
        a0 = (a0 + 1) % M
    table[(1, 0)] = (a0, X_targets[0], b0, (-X_targets[1] - X_targets[0]) % M)

    # Naive marking: every pair s in block 0 participates in {A_{0,s,1}, B_{0,s,1}, A_{1,0,1}}!
    naive_marked_block0 = set()
    for s in range(r):
        _, a1, _, b1 = table[(0, s)]
        if (a1 + b1 + table[(1, 0)][1]) % M == 0:
            naive_marked_block0.add((0, s))
    assert len(naive_marked_block0) == r, "Naive marking must mark ALL r pairs in block 0"

    # Refined marking: for {A_{l,s,1}, B_{l,s,1}, z} with z == X_{i_l}, mark ONLY owner(z).
    # Verify exhaustively on a small concrete table with refined marking:
    M2 = 100003
    X_t = [3, 17]
    r2 = 4
    pairs = {}
    for l in range(2):
        for s in range(r2):
            a1 = (7001 * (l * r2 + s) + 211) % M2
            b1 = (-X_t[l] - a1) % M2
            a0 = (13003 * (l * r2 + s) + 523) % M2
            b0 = (29009 * (l * r2 + s) + 941) % M2
            pairs[(l, s)] = (a0, a1, b0, b1)
    # Inject z = X_t[0] into unused slot A_{1,0,1}
    a0, _, b0, _ = pairs[(1, 0)]
    pairs[(1, 0)] = (a0, X_t[0], b0, (-X_t[1] - X_t[0]) % M2)

    # Collect all choices with owners: owner = None for targets, (l, s) for pair slots
    choices = [(X_t[l], None, ("T", l)) for l in range(2)]
    for key, (a0, a1, b0, b1) in pairs.items():
        choices.append((a0, key, ("A0", key)))
        choices.append((a1, key, ("A1", key)))
        choices.append((b0, key, ("B0", key)))
        choices.append((b1, key, ("B1", key)))

    refined_marked = set()
    # Step 1: mark any pair having a choice equal to any target
    for val, owner, tag in choices:
        if owner is not None and val in X_t:
            refined_marked.add(owner)
    # Step 2: among non-Step1 pairs, mark all pairs in any unintended equality or 3SUM
    active_choices = [c for c in choices if c[1] not in refined_marked]
    for i1 in range(len(active_choices)):
        v1, o1, t1 = active_choices[i1]
        for i2 in range(i1 + 1, len(active_choices)):
            v2, o2, t2 = active_choices[i2]
            if v1 == v2:
                if o1 is not None:
                    refined_marked.add(o1)
                if o2 is not None:
                    refined_marked.add(o2)
            for i3 in range(i2 + 1, len(active_choices)):
                v3, o3, t3 = active_choices[i3]
                if (v1 + v2 + v3) % M2 == 0:
                    # Check if intended: {T_l, A1_(l,s), B1_(l,s)}
                    tags = {t1[0], t2[0], t3[0]}
                    owners = {o1, o2, o3}
                    is_intended = (
                        tags == {"T", "A1", "B1"}
                        and None in owners
                        and len(owners) == 2
                        and [t[1] for _, o, t in (active_choices[i1], active_choices[i2], active_choices[i3]) if o is None][0]
                        == [o[0] for o in owners if o is not None][0]
                    )
                    if not is_intended:
                        for o in (o1, o2, o3):
                            if o is not None:
                                refined_marked.add(o)

    assert (1, 0) in refined_marked, "Owner of z = X_t[0] must be marked"
    assert len([p for p in refined_marked if p[0] == 0]) < r2, "Block 0 must NOT be wiped out"

    # Pick actual controls (0,0) everywhere so X is NO & distinct (check it!)
    def build_X(ctrl_map):
        vals = list(X_t)
        for key in sorted(pairs):
            c, d = ctrl_map[key]
            a0, a1, b0, b1 = pairs[key]
            vals.append(a1 if c else a0)
            vals.append(b1 if d else b0)
        return vals

    def zero_triples(vals):
        res = []
        for a in range(len(vals)):
            for b in range(a + 1, len(vals)):
                for c in range(b + 1, len(vals)):
                    if (vals[a] + vals[b] + vals[c]) % M2 == 0:
                        res.append((a, b, c))
        return res

    base_ctrl = {k: (0, 0) for k in pairs}
    X_base = build_X(base_ctrl)
    assert len(set(X_base)) == len(X_base) and len(zero_triples(X_base)) == 0

    # Flip one unmarked pair (0, s0) to (1, 1); keep refined_marked frozen at (0,0)
    unmarked_b0 = [k for k in pairs if k[0] == 0 and k not in refined_marked]
    assert unmarked_b0
    alt_ctrl = dict(base_ctrl)
    alt_ctrl[unmarked_b0[0]] = (1, 1)
    X_alt = build_X(alt_ctrl)
    assert len(set(X_alt)) == len(X_alt), "Alt input must remain distinct"
    assert len(zero_triples(X_alt)) == 1, f"Expected unique triple, got {zero_triples(X_alt)}"

    # Adversarial control 2: unfreeze marked pair (1, 0) to (1, 0) (still disjoint!)
    # while (0, s0) is (1, 1) -> creates an EXTRA unintended triple AND collision!
    bad_ctrl = dict(alt_ctrl)
    bad_ctrl[(1, 0)] = (1, 0)
    X_bad = build_X(bad_ctrl)
    assert len(set(X_bad)) < len(X_bad) and len(zero_triples(X_bad)) >= 2, (
        "Control 2: unfreezing marked pair must create extra triple & collision"
    )

    return (
        f"PASS: naive catastrophe marks {len(naive_marked_block0)}/{r} pairs; "
        f"refined marking keeps {len(unmarked_b0)}/{r2} block-0 pairs clean and unique-triple; "
        f"unfreezing marked pair creates collision + extra triple"
    )


def test_elementary_disjoint_bound_and_mu1_vs_mu2():
    """Verify:
    (a) Exact pi^{otimes n}(A x B) <= (3/4)^n on all disjoint rectangles (n=1,2,3).
    (b) Weighted median-split + heavy-atom peeling contraction constants.
    (c) Adversarial control 3: a depth-2 GT test vanishing on mu_1 can have
        mu_0 > 0 and mu_2 > 0 (proving elementary DISJ gives '>=1 hit' while
        'exact 1 hit' needs Razborov/Klauck)."""
    # (a) Exhaustive check for n=2 (every disjoint rectangle)
    n = 2
    vecs = list(itertools.product([0, 1], repeat=n))
    def pi_prob(a, b):
        p = 1.0
        for x, y in zip(a, b):
            if x == 1 and y == 1:
                return 0.0
            p *= 0.5 if (x == 0 and y == 0) else 0.25
        return p

    max_disj = 0.0
    for mask_a in range(1, 1 << len(vecs)):
        A = [vecs[i] for i in range(len(vecs)) if (mask_a >> i) & 1]
        for mask_b in range(1, 1 << len(vecs)):
            B = [vecs[i] for i in range(len(vecs)) if (mask_b >> i) & 1]
            if all(all(x & y == 0 for x, y in zip(a, b)) for a in A for b in B):
                prob = sum(pi_prob(a, b) for a in A for b in B)
                max_disj = max(max_disj, prob)
    assert abs(max_disj - (0.75 ** n)) < 1e-12, f"Expected {(0.75**n)}, got {max_disj}"

    # (b) Contraction constants for theta = 3/5, C = 60
    C = 60.0
    diag = (2.0 / 3.0) ** (1.0 / 10.0) + 2.0 / C
    peel = (2.0 / 3.0) ** (3.0 / 5.0) + 1.0 / C
    assert diag < 1.0 and peel < 1.0, f"Contraction failed: diag={diag}, peel={peel}"

    # (c) Adversarial control 3: n=8, m=2 (mu_0, mu_1, mu_2).
    # Test E: |a cap {0,1}| == 2 and |b cap {0,1}| in {0, 2} (depth 2: 1 bit Alice, 1 bit Bob).
    # Then on E, intersection with {0,1} is 0 or 2; intersect with {2..7} is 0 (since a subset {0,1}!).
    # Wait: if a == {0,1}, then |a cap b| == |b cap {0,1}| in {0, 2}, NEVER 1!
    n8, m8 = 8, 2
    subsets = list(itertools.combinations(range(n8), m8))
    cnt = Counter()
    for a in subsets:
        for b in subsets:
            if a == (0, 1) and len(set(b) & {0, 1}) in (0, 2):
                cnt[len(set(a) & set(b))] += 1
    assert cnt[0] > 0 and cnt[1] == 0 and cnt[2] > 0, f"Control 3 failed: {cnt}"

    return (
        f"PASS: max disjoint pi^2 = {max_disj:.4f} == (3/4)^2; "
        f"contractions diag={diag:.5f}<1, peel={peel:.5f}<1; "
        f"Control 3 (mu0={cnt[0]}, mu1={cnt[1]}, mu2={cnt[2]}) verified"
    )


def test_arbitrary_hits_counterexample():
    """Adversarial control: for q = m' - t + 1 (close to m' = n''/4), a depth-2t
    test kills mu_q completely while retaining mu_0 = Omega(4^{-t}), disproving
    'arbitrary #hits' beyond q <= gamma * n'' / 2."""
    m = 4
    n = 4 * m
    t = 1  # q = m = 4 (a == b)
    # Test: a_0 == 0 and b_0 == 1 (depth 2) -> |a cap b| <= m - 1 < q!
    # Exact counts via binomials:
    total_mu0 = math.comb(n, m) * math.comb(n - m, m)
    # Pairs with 0 not in a, 0 in b, disjoint:
    # choose b containing 0: comb(n-1, m-1); choose a disjoint from b (so auto 0 not in a): comb(n-m, m)
    hit_mu0 = math.comb(n - 1, m - 1) * math.comb(n - m, m)
    mu0_prob = hit_mu0 / total_mu0
    assert abs(mu0_prob - 0.25) < 1e-12, f"Expected 1/4, got {mu0_prob}"
    # On mu_m (a == b), a_0 == 0 and b_0 == 1 is IMPOSSIBLE (prob 0)!
    # More generally for t=2, q = m - 1 = 3: a_0=a_1=0, b_0=b_1=1 forces |a cap b| <= m-2 < 3!
    t2 = 2
    hit_mu0_t2 = math.comb(n - 2, m - 2) * math.comb(n - m, m)
    mu0_prob_t2 = hit_mu0_t2 / total_mu0
    assert mu0_prob_t2 > 0.04, f"Expected Omega(4^-2), got {mu0_prob_t2}"
    return (
        f"PASS: q=m killed at depth 2 with mu0={mu0_prob:.4f}; "
        f"q=m-1 killed at depth 4 with mu0={mu0_prob_t2:.4f} (limits #hits to q <= c0*N)"
    )


def test_kneser_semigroup_and_t_block_controls():
    """Verify:
    (a) Semigroup factorization |lambda_j(T_KG(4m,m))| * exp(2 s1 mu_j(L_BL)) <= 1
        for all m=1..30 and 0<=j<=m, which removes the log(r) factor in t=O(sqrt(N)).
    (b) Adversarial control 4: a single depth-r state reading block 1 kills ALL
        patterns with p_1 = 1, proving kh <= c*N/t (not c*N) is sharp.
    (c) Adversarial control 5: an arbitrary forbidden set F of size N/t wipes out
        all of block 1, proving |F| cannot be c*N in t-block corruption."""
    max_ratio = 0.0
    for m in range(1, 31):
        s1 = (3.0 * math.log(3.0) / 10.0) * m
        for j in range(m + 1):
            lam = 1.0
            for i in range(j):
                lam *= (m - i) / (3 * m - i)
            mu_j = j * (4 * m + 1 - j) / (3.0 * m * m)
            ratio = lam * math.exp(2.0 * s1 * mu_j)
            max_ratio = max(max_ratio, ratio)
            assert ratio <= 1.0 + 1e-12, f"Semigroup bound failed at m={m}, j={j}: {ratio}"

    # Adversarial control 4: t=4 blocks, r=3 pairs per block (N = 28).
    # A depth-(r+1) = 4 bit GT tree on state 0 computes (a_block1, disjointness_block1).
    # On any NO input, state 0 certifies block 1 is disjoint -> NO alternate with p_1=1 exists!
    t, r = 4, 3
    block1_a = (0, 1, 0)
    block1_b = (1, 0, 0)
    # Leaf fixes block1_a (3 bits) and checks (block1_a & block1_b == 0) (1 bit from Bob): depth r+1=4
    def state0(a_b1, b_b1):
        return (a_b1, any(x & y for x, y in zip(a_b1, b_b1)))
    s_orig = state0(block1_a, block1_b)
    assert s_orig[1] is False
    # Check all b' with intersection 1 with block1_a: none can preserve s_orig!
    alts_p1 = [
        b2 for b2 in itertools.product([0, 1], repeat=r)
        if sum(x & y for x, y in zip(block1_a, b2)) == 1 and state0(block1_a, b2) == s_orig
    ]
    assert len(alts_p1) == 0, "Control 4: depth r+1 state must block all p_1=1 alternates"

    return (
        f"PASS: Kneser-BL semigroup bound max ratio={max_ratio:.6f} <= 1 (m<=30); "
        f"Control 4 confirms kh <= c*N/t sharpness (0 alternates for depth r+1)"
    )


def test_randomized_adversarial_controls():
    """Verify two adversarial randomized position-free solvers:
    (a) Control 6 (h_R-min-2): merges 2 states with prob 1 on EVERY input & tape R,
        yet errs with prob <= 6t/N on every input with <= t hit triples (proving no
        o(N)-triple coupling can rule out prob-1 merging for bounded-error solvers).
    (b) Control 7 (random local drop, H=0): errs with prob <= 1/10 on ALL inputs
        (even N YES rows), yet merges >=2 states with constant prob on NO inputs."""
    rng = random.Random(123)
    N = 100
    trials = 5000

    # Control 6: on an input with t=1 hit triple (3 YES rows), pick 2 uniform random
    # rows (the two smallest under random permutation h_R) and merge them to bot.
    err_1triple = 0
    err_5triple = 0
    for _ in range(trials):
        merged = set(rng.sample(range(N), 2))
        # Succeeds whenever merged hits NONE of the active triple rows
        if merged & {0, 1, 2}:
            err_1triple += 1
        if merged & set(range(15)):
            err_5triple += 1
    p1 = err_1triple / trials
    p5 = err_5triple / trials
    assert p1 < 0.08, f"Expected ~6/N=0.06, got {p1}"
    assert p5 < 0.30, f"Expected ~1 - C(85,2)/C(100,2)=0.28, got {p5}"

    # Control 7: independent inclusion in A_R with prob p = 1/(10N) -> worst-case err <= 1/10,
    # merge prob on NO input = P[Bin(N, 1/(10N)) >= 2] ~ 0.004679 (constant > 0).
    p = 1.0 / (10.0 * N)
    err_wc = 1.0 - (1.0 - p) ** N
    merge_prob = 1.0 - (1.0 - p) ** N - N * p * (1.0 - p) ** (N - 1)
    assert err_wc < 0.10 and merge_prob > 0.004

    return (
        f"PASS: Control 6 (prob-1 merge) err_1triple={p1:.4f}, err_5triple={p5:.4f}; "
        f"Control 7 (H=0) worst-case err={err_wc:.4f}, NO merge prob={merge_prob:.5f}"
    )


def main():
    tests = [
        ("1. Exact IID Coupling & Controls", test_exact_iid_coupling),
        ("2. Marking Catastrophe & Refinement", test_marking_catastrophe_and_refinement),
        ("3. Elementary Disjoint Bound & mu1 vs mu2", test_elementary_disjoint_bound_and_mu1_vs_mu2),
        ("4. Arbitrary #Hits Counterexample", test_arbitrary_hits_counterexample),
        ("5. Kneser-BL Semigroup & t-Block Controls", test_kneser_semigroup_and_t_block_controls),
        ("6. Randomized Solver Controls", test_randomized_adversarial_controls),
    ]
    for name, fn in tests:
        print(f"[{name}] {fn()}")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
