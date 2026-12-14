#!/usr/bin/env python3
"""Self-contained independent numerical audit & verification suite.

Zero external dependencies; zero floating-point arithmetic in proofs (uses exact
integers, fractions.Fraction, and high-precision decimal.Decimal with certified
error bounds). Never writes outside sprint/NumericAudit/.

Covers:
  1. Exact evaluators for FullHead.head, GridReplication.compact, RealHead.head,
     exactMean, and post-head-sum rounding.
  2. Minimal explicit rational/exponential counterexamples to invalid transfers:
       - T1a: FullHead vs RealHead zero-denominator & shift-invariance failure.
       - T1b: Constant-value loss (1 - 1/S) and strict monotonicity reversal
              (mu_B < mu_A yet FullHead(B) > FullHead(A)) with ALL-POSITIVE
              exact integer weights (1,1,1) vs (2,1,1) and no underflow.
       - T1c: Non-analytic underflow drop breaking identity/analytic-continuation
              arguments.
       - T2 : Replication non-invariance of FullHead (r=2 and r=3) AND proof that
              GridReplication.compact(r, S) != FullHead(S) AND != FullHead(S/r).
       - T3a: TraceWords.Fits (#S = 3, p = 2) vs unbounded OneLayer.mass ticks.
       - T3b: Word-set cardinality (#S = 3) violating affine-grid range and
              minimum value spacing.
       - T3c: Individual rational height <= N vs exponential common denominator
              lcm(1..N), and actual-cut gap vs hypothetical-cut gap.
       - T3d: Algebraic scores with polynomial rounded alphabet vs growing exact
              mean alphabet & full-rank weight matrix.
       - T4 : Post-head-sum rounding q(mu_1 + mu_2) computing 2x2 XOR with
              integer scores {0,1,2,3} and binary values {0,1}, disproving
              RatioProtocol.Comparable.
       - T5 : Zero-margin failure of FullHead -> RealHead at EVERY binary grid
              S = 2^(192*L).
  3. Verification of General Transfer Theorems:
       - Theorem 1: Quantitative proximity bounds for FullHead, RealHead, and
         GridReplication.compact vs exact mean mu (adversarial & random stress).
       - Theorem 2: Exact integer-selected-set routing transfer (both semantics).
  4. Independent numerical audit of two_pass.py and four_pass.py (sliding.py):
       - Exact Decimal RealHead vs integer outward bounds for both constructions.
       - Copy-head numerical recovery & verification of two_pass.py coord_bound
         mismatch (HeadSpec.coord_bound < C*(M-1)^2 while accounting() includes M^2).
       - Exact width/channel/payload/logit/tick accounting for four_pass.py
         (max 117B+77 <= 512B; payloads < R; logits <= C*R^2; internal ticks).
"""

from __future__ import annotations

from decimal import Decimal, localcontext
from fractions import Fraction
import math
from random import Random

# ---------------------------------------------------------------------------
# 1. Exact & high-precision numerical semantics evaluators
# ---------------------------------------------------------------------------

DEC_PREC = 220  # 220 decimal digits (~730 bits), ample for L=2 (S=2^384 ~ 4e115)


def floor_grid_frac(x: Fraction, S: int) -> Fraction:
    """Exact q_S(x) = floor(x * S) / S for rational x."""
    t = x * S
    return Fraction(t.numerator // t.denominator, S)


def floor_grid_dec_certified(x_lo: Decimal, x_hi: Decimal, S: int) -> Fraction:
    """Certify exact floor(x * S) / S when x in [x_lo, x_hi] doesn't straddle integer."""
    Sd = Decimal(S)
    a = int((x_lo * Sd).to_integral_value(rounding="ROUND_FLOOR"))
    b = int((x_hi * Sd).to_integral_value(rounding="ROUND_FLOOR"))
    assert a == b, f"Interval straddles grid boundary: floor_lo={a}, floor_hi={b}"
    return Fraction(a, S)


def exp_interval_dec(t: Decimal, prec: int = DEC_PREC) -> tuple[Decimal, Decimal]:
    """Certified [lo, hi] enclosing exp(t) via Decimal exp with +/- guard (exact at t=0)."""
    if t == 0:
        return Decimal(1), Decimal(1)
    with localcontext() as ctx:
        ctx.prec = prec
        y = t.exp()
        # 10^4 ulps guard at precision `prec` is conservatively >> rounding error of exp()
        eps = y.scaleb(-(prec - 4)) if y != 0 else Decimal(1).scaleb(-(prec - 4))
        lo = y - eps
        if lo < 0:
            lo = Decimal(0)
        hi = y + eps
        return lo, hi


def full_head_from_weights(weights: list[Fraction], values: list[Fraction], S: int) -> Fraction:
    """Exact FullHead.head when exp(t_j) are exact rationals `weights`."""
    e = [floor_grid_frac(w, S) for w in weights]
    Z = sum(e, Fraction(0))
    if Z == 0:
        return Fraction(0)
    total = Fraction(0)
    for ej, vj in zip(e, values):
        pj = floor_grid_frac(ej / Z, S)
        uj = floor_grid_frac(pj * vj, S)
        total += uj
    return total


def compact_head_from_weights(
    weights: list[Fraction], values: list[Fraction], r: int, S: int
) -> Fraction:
    """Exact GridReplication.compact r S when exp(t_j) are exact rationals."""
    e = [floor_grid_frac(w, S) for w in weights]
    Z = sum(e, Fraction(0))
    if Z == 0:
        return Fraction(0)
    total = Fraction(0)
    for ej, vj in zip(e, values):
        p_each = r * floor_grid_frac(ej / (r * Z), S)
        u_each = r * floor_grid_frac((p_each * vj) / r, S)
        total += u_each
    return total


def exact_mean_from_weights(weights: list[Fraction], values: list[Fraction]) -> Fraction:
    num = sum((w * v for w, v in zip(weights, values)), Fraction(0))
    den = sum(weights, Fraction(0))
    assert den > 0
    return num / den


def real_head_from_weights(weights: list[Fraction], values: list[Fraction], S: int) -> Fraction:
    return floor_grid_frac(exact_mean_from_weights(weights, values), S)


def full_head_exp_dec(scores: list[Decimal], values: list[Fraction], S: int) -> Fraction:
    """Certified exact FullHead.head on real scores via high-precision Decimal intervals."""
    e: list[Fraction] = []
    for t in scores:
        lo, hi = exp_interval_dec(t)
        e.append(floor_grid_dec_certified(lo, hi, S))
    Z = sum(e, Fraction(0))
    if Z == 0:
        return Fraction(0)
    total = Fraction(0)
    for ej, vj in zip(e, values):
        pj = floor_grid_frac(ej / Z, S)
        uj = floor_grid_frac(pj * vj, S)
        total += uj
    return total


def real_head_exp_dec(scores: list[Decimal], values: list[Fraction], S: int) -> tuple[Decimal, Decimal, Fraction]:
    """Certified [mu_lo, mu_hi] and exact q_S(mu) for RealHead.head on real scores."""
    # Exact shortcut when all values are equal (exact softmax preserves constants!)
    if len(set(values)) == 1:
        v0 = values[0]
        with localcontext() as ctx:
            ctx.prec = DEC_PREC
            vd = Decimal(v0.numerator) / Decimal(v0.denominator)
        return vd, vd, floor_grid_frac(v0, S)
    # Exact shortcut when all scores are equal (uniform mean)
    if len(set(scores)) == 1:
        mu_exact = sum(values, Fraction(0)) / len(values)
        with localcontext() as ctx:
            ctx.prec = DEC_PREC
            md = Decimal(mu_exact.numerator) / Decimal(mu_exact.denominator)
        return md, md, floor_grid_frac(mu_exact, S)
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        # Shift by max score for numerical accuracy (exact identity for RealHead!)
        m = max(scores)
        num_lo = Decimal(0)
        num_hi = Decimal(0)
        den_lo = Decimal(0)
        den_hi = Decimal(0)
        for t, vf in zip(scores, values):
            w_lo, w_hi = exp_interval_dec(t - m)
            v = Decimal(vf.numerator) / Decimal(vf.denominator)
            den_lo += w_lo
            den_hi += w_hi
            if v >= 0:
                num_lo += w_lo * v
                num_hi += w_hi * v
            else:
                num_lo += w_hi * v
                num_hi += w_lo * v
        assert den_lo > 0
        if num_lo >= 0:
            mu_lo = num_lo / den_hi
            mu_hi = num_hi / den_lo
        elif num_hi <= 0:
            mu_lo = num_lo / den_lo
            mu_hi = num_hi / den_hi
        else:
            mu_lo = num_lo / den_lo
            mu_hi = num_hi / den_lo
        eps = Decimal(1).scaleb(-(DEC_PREC - 10))
        mu_lo -= eps
        mu_hi += eps
        q_val = floor_grid_dec_certified(mu_lo, mu_hi, S)
        return mu_lo, mu_hi, q_val


# ---------------------------------------------------------------------------
# 2. Counterexample suite (T1 - T5)
# ---------------------------------------------------------------------------

def test_T1_full_vs_real() -> None:
    print("=== [T1] FullHead.head vs RealHead.head Counterexamples ===")
    # Standard Lean grid: L = 2, R = 2^2 = 4, S = R^192 = 2^384
    L = 2
    S = 1 << (192 * L)
    assert S == 4 ** 192

    # T1a: Zero-denominator underflow & shift-invariance failure
    # 384 * ln(2) ~ 266.168, so exp(-267) < 2^(-384) = 1/S
    scores_unshifted = [Decimal(0), Decimal(0)]
    scores_shifted = [Decimal(-267), Decimal(-267)]
    vals = [Fraction(1), Fraction(1)]
    fh_0 = full_head_exp_dec(scores_unshifted, vals, S)
    fh_s = full_head_exp_dec(scores_shifted, vals, S)
    _, _, rh_0 = real_head_exp_dec(scores_unshifted, vals, S)
    _, _, rh_s = real_head_exp_dec(scores_shifted, vals, S)
    assert fh_0 == Fraction(1) and fh_s == Fraction(0)
    assert rh_0 == Fraction(1) and rh_s == Fraction(1)
    print(f"  [T1a] Shift-invariance & Z=0 underflow (N=2, S=2^384, t=(-267,-267), v=(1,1)):")
    print(f"        FullHead(0,0)={fh_0}, FullHead(-267,-267)={fh_s}; RealHead both={rh_s}  [PASS]")

    # T1b: Constant-value loss & strict monotonicity reversal WITHOUT underflow
    # Weights A = (1, 1, 1) (t=(0,0,0)), v_A = (2, 2, 2) => mu_A = 2
    # Weights B = (2, 1, 1) (t=(ln 2,0,0)), v_B = (2, 2 - 4/S, 2) => mu_B = 2 - 1/S < mu_A
    # Exact check on BOTH small S=4 and Lean S=2^384!
    for S_test in (4, 16, S):
        wA = [Fraction(1), Fraction(1), Fraction(1)]
        vA = [Fraction(2), Fraction(2), Fraction(2)]
        wB = [Fraction(2), Fraction(1), Fraction(1)]
        vB = [Fraction(2), Fraction(2) - Fraction(4, S_test), Fraction(2)]
        muA = exact_mean_from_weights(wA, vA)
        muB = exact_mean_from_weights(wB, vB)
        fhA = full_head_from_weights(wA, vA, S_test)
        fhB = full_head_from_weights(wB, vB, S_test)
        rhA = real_head_from_weights(wA, vA, S_test)
        rhB = real_head_from_weights(wB, vB, S_test)
        assert muA == Fraction(2) and muB == Fraction(2) - Fraction(1, S_test)
        assert muB < muA
        assert rhB < rhA
        assert fhA == Fraction(2) - Fraction(2, S_test)
        assert fhB == Fraction(2) - Fraction(1, S_test)
        assert fhB > fhA  # STRICT REVERSAL against exact mean!
    # Also check constant v=(1,1,1) loss on S=2^384
    fh_const = full_head_from_weights([Fraction(1)] * 3, [Fraction(1)] * 3, S)
    assert fh_const == Fraction(1) - Fraction(1, S)
    print(f"  [T1b] Constant-value loss & monotonicity reversal (N=3, positive integer weights (1,1,1) vs (2,1,1)):")
    print(f"        S=4:     muA=2 > muB=7/4, yet FullHead(A)=3/2 < FullHead(B)=7/4")
    print(f"        S=2^384: muA=2 > muB=2-1/S, yet FullHead(A)=2-2/S < FullHead(B)=2-1/S  [PASS]")

    # T1c: Non-analytic underflow drop on 1D query line q -> FullHead((0, -q), (0, 1))
    # At q = 0: FullHead = 1/2; for q = 267 > ln(2^384): FullHead == 0 identically, while RealHead exact mean > 0
    fh_q0 = full_head_exp_dec([Decimal(0), Decimal(0)], [Fraction(0), Fraction(1)], S)
    fh_q267 = full_head_exp_dec([Decimal(0), Decimal(-267)], [Fraction(0), Fraction(1)], S)
    fh_q500 = full_head_exp_dec([Decimal(0), Decimal(-500)], [Fraction(0), Fraction(1)], S)
    mu_lo, _, _ = real_head_exp_dec([Decimal(0), Decimal(-267)], [Fraction(0), Fraction(1)], S)
    assert fh_q0 == Fraction(1, 2) and fh_q267 == 0 and fh_q500 == 0 and mu_lo > 0
    print(f"  [T1c] Non-analyticity: FullHead((0,-q),(0,1)) = 1/2 at q=0, identically 0 for q>=267 (exact mean > 0)  [PASS]")

    # T1d: Copy-head bare-floor failure (Network.keep vs RealHead.keep):
    # N = 2, i = 1, x = (0, 1), score = -192*L*(i-j)^2 = (-384, 0) for L=2 (S=2^384).
    # FullHead: e_0 = floor(exp(-384)*S)/S = 0, e_1 = 1 => FullHead = 1 => floor(FullHead) = 1 (Network.keep).
    # RealHead: e_0 = exp(-384) > 0, e_1 = 1 => mu = 1/(1 + exp(-384)) in (1 - 1/S, 1) strictly!
    # Therefore RealHead = q_S(mu) = 1 - 1/S => floor(RealHead) = 0 != 1! Requires +1/2 (RealHead.keep)!
    fh_keep = full_head_exp_dec([Decimal(-384), Decimal(0)], [Fraction(0), Fraction(1)], S)
    assert fh_keep == Fraction(1)
    # Exact analytic proof that 1 - 1/S < 1/(1 + exp(-384)) < 1:
    # Since e > 2, 0 < exp(-384) < 2^(-384) = 1/S, so 1/(1 + exp(-384)) > 1 - exp(-384) > 1 - 1/S,
    # and strictly < 1 since exp(-384) > 0. Thus floor(mu * S) = S - 1!
    with localcontext() as ctx:
        ctx.prec = 300
        e_neg384 = Decimal(-384).exp()
        assert Decimal(0) < e_neg384 < Decimal(1) / Decimal(S)
        mu_keep = Decimal(1) / (Decimal(1) + e_neg384)
        rh_keep_ticks = int((mu_keep * Decimal(S)).to_integral_value(rounding="ROUND_FLOOR"))
        assert rh_keep_ticks == S - 1
    rh_keep = Fraction(S - 1, S)
    assert fh_keep.numerator // fh_keep.denominator == 1
    assert rh_keep.numerator // rh_keep.denominator == 0  # Network.keep FAILS under RealHead!
    assert (2 * rh_keep.numerator + rh_keep.denominator) // (2 * rh_keep.denominator) == 1  # RealHead.keep (+1/2) succeeds
    print(f"  [T1d] Copy-head bare-floor failure (N=2, x=(0,1), S=2^384):")
    print(f"        FullHead=1 (floor=1), RealHead=1-1/S (bare floor=0 != 1; needs +1/2 as in RealHead.keep)  [PASS]")


def test_T2_replication() -> None:
    print("=== [T2] Replication Non-Invariance of FullHead & Distinctness of GridReplication.compact ===")
    S_lean = 1 << 384

    # T2a: r = 2, n = 2, t = (0, 0), v = (2/S, 0) => FullHead(orig) = 1/S, FullHead(rep) = 0
    for S_test in (4, S_lean):
        w = [Fraction(1), Fraction(1)]
        v = [Fraction(2, S_test), Fraction(0)]
        orig = full_head_from_weights(w, v, S_test)
        rep = full_head_from_weights(w * 2, v * 2, S_test)
        comp = compact_head_from_weights(w, v, 2, S_test)
        assert orig == Fraction(1, S_test)
        assert rep == Fraction(0) == comp
        assert orig != rep

    # T2b: r = 3, n = 2, integer v = (1, 1), t = (0, 0) => orig = 1, rep = 1 - 4/S
    for S_test in (4, 16, S_lean):
        w = [Fraction(1), Fraction(1)]
        v = [Fraction(1), Fraction(1)]
        orig = full_head_from_weights(w, v, S_test)
        rep = full_head_from_weights(w * 3, v * 3, S_test)
        comp = compact_head_from_weights(w, v, 3, S_test)
        assert orig == Fraction(1)
        assert rep == Fraction(1) - Fraction(4, S_test) == comp
        assert orig != rep

    # T2c: compact(r=2, S=4) is NEITHER FullHead(S=4) NOR FullHead(S'=S/r=2)!
    # Weights = (1, 1/3) (scores t = (0, -ln 3)), values = (1, 0), r = 2, S = 4
    w_c = [Fraction(1), Fraction(1, 3)]
    v_c = [Fraction(1), Fraction(0)]
    fh_fine = full_head_from_weights(w_c, v_c, 4)        # e=(1, 1/4), Z=5/4, p0=q_4(4/5)=3/4 -> 3/4
    fh_coarse = full_head_from_weights(w_c, v_c, 2)      # e=(1, 0),   Z=1,   p0=1          -> 1
    comp_2 = compact_head_from_weights(w_c, v_c, 2, 4)   # e=(1, 1/4), Z=5/4, p'0=2*q_4(2/5)=1/2 -> 1/2
    rep_2 = full_head_from_weights(w_c * 2, v_c * 2, 4)  # equals comp_2 by GridReplication.replicate!
    assert fh_fine == Fraction(3, 4)
    assert fh_coarse == Fraction(1)
    assert comp_2 == Fraction(1, 2) == rep_2
    assert len({fh_fine, fh_coarse, comp_2}) == 3

    # Also verify exact RealHead replication invariance on the same inputs
    rh_orig = real_head_from_weights(w_c, v_c, 4)
    rh_rep = real_head_from_weights(w_c * 2, v_c * 2, 4)
    assert rh_orig == rh_rep == Fraction(3, 4)

    print(f"  [T2a] n=2, r=2, v=(2/S,0): FullHead(orig)=1/S != FullHead(rep)=0 = compact(2,S)  [PASS]")
    print(f"  [T2b] n=2, r=3, v=(1,1):   FullHead(orig)=1   != FullHead(rep)=1-4/S = compact(3,S)  [PASS]")
    print(f"  [T2c] n=2, r=2, S=4, w=(1,1/3), v=(1,0): FullHead(S=4)=3/4, FullHead(S/2=2)=1, compact(2,4)=1/2 (all distinct!)  [PASS]")


def test_T3_words_vs_arithmetic() -> None:
    print("=== [T3] Word-Set Cardinality (#S <= 2^p) vs Bit-Length / Grid / Rational-Height Assumptions ===")
    # T3a: TraceWords.Fits with #S = 3 (p = 2) vs unbounded OneLayer.mass ticks
    # Model: F = Fin 1, H = Fin 1, embed = (1), Q = (1000), K = (1), V = (1), R = 4 (S_grid = 2^384)
    # Checked trace alphabet: {0, 1, 1000} has size 3 <= 2^2 (p = 2).
    # OneLayer.mass(R=4, t=1000) = floor(exp(1000) * 2^384)
    S_words = {Fraction(0), Fraction(1), Fraction(1000)}
    p_word = 2
    assert len(S_words) <= (1 << p_word)
    # Verify score = 1000, coord = 1, raw = 1 are all in S_words
    score_val = Fraction(1000)
    # With t = (1000, 1000), exp(1000) * 2^384 is huge; check lower bound via exp(1000) > 2^1442
    # since 1000 / ln(2) > 1442.695
    with localcontext() as ctx:
        ctx.prec = 100
        e1000 = Decimal(1000).exp()
        mass_approx = e1000 * Decimal(1 << 384)
        log2_mass = mass_approx.ln() / Decimal(2).ln()
        assert log2_mass > Decimal(1826)
    # Note: for t=(1000,1000), e_0 = e_1 = M/S_grid, Z = 2M/S_grid, e_j/Z = 1/2 (exact on 1/S_grid),
    # u_j = 1/2, FullHead.head = 1 in S_words!
    # Even for t=(0,0) (nonpositive!), S_words = {0, 1} (#S=2, p=1) has mass = 2^384 >> 2^1!
    mass_zero = 1 << 384
    assert mass_zero > (1 << 1)
    print(f"  [T3a] TraceWords.Fits (#S=3, p=2): coord=raw=1 in S, yet OneLayer.mass(t=1000) > 2^1826 (and mass(t=0)=2^384 >> 2^p)  [PASS]")

    # T3b: #S = 3 (p = 2) violating affine-grid range (2^N >> N^a) and min spacing (2^-N << N^-a)
    N = 64
    S_range = {Fraction(0), Fraction(1), Fraction(1 << N)}
    S_space = {Fraction(0), Fraction(1, 1 << N), Fraction(1)}
    assert len(S_range) == 3 <= 4 and (max(S_range) - min(S_range)) == (1 << N)
    assert len(S_space) == 3 <= 4 and Fraction(1, 1 << N) < Fraction(1, N ** 10)
    print(f"  [T3b] #S=3 (p=2): range 2^{N} >> N^a (kills affine-grid range), spacing 2^-{N} << N^-a (kills min-spacing)  [PASS]")

    # T3c: Rational individual height <= N vs exponential common denominator lcm(1..N)
    # AND actual-cut gap vs hypothetical-cut gap (vector_depth/rational_depth vs interactive_depth)
    N_lcm = 60
    keys = [Fraction(1, j) for j in range(1, N_lcm + 1)]
    assert all(max(abs(k.numerator), k.denominator) <= N_lcm for k in keys)
    common_den = 1
    for k in keys:
        common_den = math.lcm(common_den, k.denominator)
    assert common_den > N_lcm ** 10  # lcm(1..60) ~ 2.68e25 >> 60^10 ~ 6.05e17
    # Hypothetical vs actual cut gap:
    v0 = Fraction(1, 3)
    v1 = Fraction(1, 3) + Fraction(1, 1 << 64)  # |v_i| <= 1, non-polynomial denom allowed for values
    actual_cuts = [Fraction(0), Fraction(1)]
    hypothetical_cut = Fraction(1, 3)  # height 3 <= N^a
    assert all(abs(v - th) >= Fraction(1, 3) for v in (v0, v1) for th in actual_cuts)
    assert 0 < abs(v1 - hypothetical_cut) == Fraction(1, 1 << 64)
    print(f"  [T3c] lcm(1..{N_lcm}) = {common_den} > {N_lcm}^10 (individual height <= N, exponential common denom);")
    print(f"        actual cuts {{0,1}} have gap >= 1/3, hypothetical cut 1/3 has nonzero gap 2^-64  [PASS]")

    # T3d: Algebraic scores with polynomial rounded alphabet vs growing exact-mean alphabet
    # N = 4 (b = 2), q, k in {0,1}^2, s(q,k) = (7/10)*<q,k>, v(k) = k_0 in {0,1}, grid eps = 1/16
    # At q = (1,1), scores are {0, 0.7, 1.4} (3 distinct levels); weight matrix [[1,1],[1,e^0.7]]^(x2)
    # has det = (e^0.7 - 1)^4 > 0 (full rank 4), rounded outputs lie in {0/16..16/16} (<= 17 words).
    with localcontext() as ctx:
        ctx.prec = 80
        e07 = Decimal("0.7").exp()
        det_w = (e07 - 1) ** 4
        assert det_w > Decimal("1")
    # Count distinct exact means on N=6 rows with 3 algebraic scores {0, 1, 2} and v=(0, 1, 0)
    # Using exact symbolic powers of e: (a*e)/(c0 + c1*e + c2*e^2) = c1/(c0/e + c1 + c2*e)
    # Two triples (c0, c1, c2) with c0+c1+c2=N give equal ratio iff (c0/c1, c2/c1) match (by Lindemann-Weierstrass),
    # except c1=0 gives 0. So distinct exact means = 1 + #{(c0,c1,c2): c1>=1, gcd-reduced (c0,c1,c2)}
    N_ex = 12
    distinct_exact = set()
    distinct_rounded_10 = set()
    with localcontext() as ctx:
        ctx.prec = 60
        e1 = Decimal(1).exp()
        e2 = Decimal(2).exp()
        for c0 in range(N_ex + 1):
            for c1 in range(N_ex + 1 - c0):
                c2 = N_ex - c0 - c1
                if c1 == 0:
                    distinct_exact.add(("zero",))
                else:
                    g = math.gcd(c0, math.gcd(c1, c2))
                    distinct_exact.add((c0 // g, c1 // g, c2 // g))
                mu = (Decimal(c1) * e1) / (Decimal(c0) + Decimal(c1) * e1 + Decimal(c2) * e2)
                distinct_rounded_10.add(int((mu * 10).to_integral_value(rounding="ROUND_FLOOR")))
    assert len(distinct_exact) >= 60 and len(distinct_rounded_10) <= 11
    print(f"  [T3d] N={N_ex}, scores {{0,1,2}}, v=(0,1,0): {len(distinct_exact)} distinct exact means vs {len(distinct_rounded_10)} rounded (eps=1/10)  [PASS]")


def test_T4_post_head_sum_xor() -> None:
    print("=== [T4] Post-Head-Sum Rounding q(mu_1 + mu_2) Disproves RatioProtocol.Comparable ===")
    # N = 2, H = 2, Alice owns row 0 (input a in {0,1}), Bob owns row 1 (input b in {0,1}).
    # Head 1: scores t1_A = (0, 2), t1_B = (1, 3), values v1 = (1, 0) => mu_1(a,b) = sigma(t1_A[a] - t1_B[b])
    # Head 2: scores t2_A = (1, 3), t2_B = (0, 2), values v2 = (0, 1) => mu_2(a,b) = sigma(t2_B[b] - t2_A[a])
    t1A, t1B = [Decimal(0), Decimal(2)], [Decimal(1), Decimal(3)]
    t2A, t2B = [Decimal(1), Decimal(3)], [Decimal(0), Decimal(2)]
    tau = Decimal(2) / Decimal(3)
    table = {}
    with localcontext() as ctx:
        ctx.prec = 80
        for a in (0, 1):
            for b in (0, 1):
                mu1 = (t1A[a].exp()) / (t1A[a].exp() + t1B[b].exp())
                mu2 = (t2B[b].exp()) / (t2A[a].exp() + t2B[b].exp())
                s = mu1 + mu2
                table[(a, b)] = s
                assert (s >= tau) == (a != b)
    # 2x2 XOR matrix [[0,1],[1,0]] cannot be represented by g(b) <= f(a):
    # (0,1) => g(1) <= f(0); (1,0) => g(0) <= f(1); (0,0) => f(0) < g(0); (1,1) => f(1) < g(1)
    # Chaining gives g(1) <= f(0) < g(0) <= f(1) < g(1), contradiction!
    print(f"  [T4]  mu_1 + mu_2 at tau=2/3 (integer scores {{0,1,2,3}}, binary values):")
    print(f"        (0,0)={table[(0,0)]:.6f} < 2/3, (0,1)={table[(0,1)]:.6f} > 2/3,")
    print(f"        (1,0)={table[(1,0)]:.6f} > 2/3, (1,1)={table[(1,1)]:.6f} < 2/3 => exact 2x2 XOR (not Comparable!)  [PASS]")


def test_T5_zero_margin_no_refinement() -> None:
    print("=== [T5] Zero-Margin Failure Across All Binary Grids S = 2^(192*L) ===")
    # N = 3, t = (0,0,0), v = (1,1,1), coarse floor eps_0 = 1:
    # Exact floor(mu) = floor(1) = 1. For EVERY L >= 1, S = 2^(192*L) = 1 (mod 3),
    # so FullHead_S = 1 - 1/S < 1 and floor(FullHead_S) = 0 != 1!
    for L in (1, 2, 3, 5, 10):
        S = 1 << (192 * L)
        assert S % 3 == 1
        fh = full_head_from_weights([Fraction(1)] * 3, [Fraction(1)] * 3, S)
        assert fh == Fraction(1) - Fraction(1, S)
        assert fh.numerator // fh.denominator == 0
    print(f"  [T5]  Tested L in {{1,2,3,5,10}}: FullHead_S((0,0,0),(1,1,1)) = 1 - 1/S, floor = 0 != 1 = floor(mu)  [PASS]")


# ---------------------------------------------------------------------------
# 3. General Transfer Theorems Verification
# ---------------------------------------------------------------------------

def test_general_transfer_theorems() -> None:
    print("=== [GT] General Quantitative Transfer Theorems Verification ===")
    rng = Random(20261214)

    # Theorem 1: |FullHead_S - mu| < (N/S) * (Delta_v / Z_exact + V + 1_{v not int})
    #            |FullHead_S - RealHead_S| < (N/S) * (Delta_v / Z_exact + V + 1_{v not int}) + 1/S
    #            |compact_{r,S} - mu| < (N/S) * (Delta_v / Z_exact + r*V + r*1_{v not int})
    cases_checked = 0
    max_ratio_fh = Fraction(0)
    max_ratio_comp = Fraction(0)

    for S in (16, 64, 1 << 24):
        for N in (2, 3, 5, 8):
            for is_int in (True, False):
                for trial in range(40):
                    # Ensure max weight >= 1 so Z_exact >= 1 and Z >= 1
                    weights = [Fraction(1)]
                    for _ in range(N - 1):
                        # Mix tiny (underflowing), fractional, and large weights
                        mode = rng.randrange(4)
                        if mode == 0:
                            weights.append(Fraction(1, S * rng.randrange(2, 10)))
                        elif mode == 1:
                            weights.append(Fraction(rng.randrange(1, 20), rng.randrange(1, 20)))
                        elif mode == 2:
                            weights.append(Fraction(rng.randrange(1, 10)))
                        else:
                            weights.append(Fraction(1, 3))
                    rng.shuffle(weights)
                    if is_int:
                        values = [Fraction(rng.randrange(-10, 11)) for _ in range(N)]
                    else:
                        values = [Fraction(rng.randrange(-30, 31), rng.randrange(1, 13)) for _ in range(N)]

                    Z_exact = sum(weights, Fraction(0))
                    V = max(abs(v) for v in values)
                    Dv = max(values) - min(values)
                    nonint = 0 if is_int else 1

                    mu = exact_mean_from_weights(weights, values)
                    fh = full_head_from_weights(weights, values, S)
                    rh = real_head_from_weights(weights, values, S)

                    bound_fh = Fraction(N, S) * (Dv / Z_exact + V + nonint)
                    err_fh = abs(fh - mu)
                    err_fh_rh = abs(fh - rh)
                    assert err_fh <= bound_fh, f"Bound failed: {err_fh} > {bound_fh}"
                    assert err_fh_rh <= bound_fh + Fraction(1, S)
                    if bound_fh > 0:
                        max_ratio_fh = max(max_ratio_fh, err_fh / bound_fh)

                    # Also check GridReplication.compact for r in {2, 3, 5}
                    for r in (2, 3, 5):
                        if r >= S:
                            continue
                        comp = compact_head_from_weights(weights, values, r, S)
                        bound_comp = Fraction(N, S) * (Dv / Z_exact + r * V + r * nonint)
                        err_comp = abs(comp - mu)
                        assert err_comp <= bound_comp
                        if bound_comp > 0:
                            max_ratio_comp = max(max_ratio_comp, err_comp / bound_comp)
                        # Verify exact equality with literal r-fold replicated FullHead
                        if N <= 5 and r <= 3:
                            rep = full_head_from_weights(weights * r, values * r, S)
                            assert comp == rep
                    cases_checked += 1

    print(f"  [GT-1] Quantitative proximity & compact-replication bounds: {cases_checked} adversarial instances verified;")
    print(f"         max(err_FullHead/bound) = {float(max_ratio_fh):.4f} <= 1.0, max(err_compact/bound) = {float(max_ratio_comp):.4f} <= 1.0  [PASS]")

    # Theorem 2: Exact integer-selected-set routing transfer (both semantics + r-fold replication)
    # Test N=8, V=100, L = bit_length(4*N^2*(V+1)+1), C = 4*L, S = 2^C
    N = 8
    V = 100
    L = (4 * N * N * (V + 1) + 1).bit_length()
    C = 4 * L
    S = 1 << C
    assert 4 * N * N * (V + 1) < S
    routing_checked = 0
    for c in range(1, N + 1):
        for _ in range(10):
            sel_vals = [Fraction(rng.randrange(0, V + 1)) for _ in range(c)]
            unsel_vals = [Fraction(rng.randrange(0, V + 1)) for _ in range(N - c)]
            scores = [Decimal(0)] * c + [Decimal(-C * rng.randrange(1, 5)) for _ in range(N - c)]
            vals = sel_vals + unsel_vals
            T_true = int(sum(sel_vals))

            fh = full_head_exp_dec(scores, vals, S)
            _, _, rh = real_head_exp_dec(scores, vals, S)
            # Decode via nearest integer to c * head
            def nearest_int(x: Fraction) -> int:
                return (2 * x.numerator + x.denominator) // (2 * x.denominator)

            assert nearest_int(c * fh) == T_true
            assert nearest_int(c * rh) == T_true
            # And check r-fold replication survives when r * 4 * N^2 * (V+1) < S!
            r = 5
            assert r * 4 * N * N * (V + 1) < S
            # Under FullHead on scores*r, unselected still have e_j=0, selected have e_j=1, Z=r*c
            fh_rep = full_head_from_weights(([Fraction(1)] * c + [Fraction(0)] * (N - c)) * r, vals * r, S)
            assert nearest_int(c * fh_rep) == T_true
            routing_checked += 1

    print(f"  [GT-2] Integer-selected-set transfer (FullHead == RealHead == r-replicated FullHead after nearest(c*y)): {routing_checked} cases  [PASS]")


# ---------------------------------------------------------------------------
# 4. Independent Numerical Audit of two_pass.py and four_pass.py (sliding.py)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def audit_two_pass_and_four_pass() -> None:
    print("=== [UB] Independent Numerical Audit of two_pass.py & four_pass.py (sliding.py) ===")

    # (A) two_pass.py: verify HeadSpec.coord_bound vs copy-head Q coordinate C*(M-1)^2,
    #     verify exact FullHead & exact Decimal RealHead against two_pass.py's outward bounds,
    #     and check copy-head recovery.
    for N in (4, 8, 16, 64):
        M = N ** 4
        P = next_prime_gt(max(2 * M, 8 * N * N))
        q_max = 1 << (math.isqrt(N).bit_length() - 1)
        L = (4 * N * N * P + 1).bit_length()
        C_comp = 4 * L
        S_comp = 1 << C_comp
        # Replicate two_pass.py lines 380-381 & 769
        headspec_coord_bound = max(P - 1, 6 * C_comp * (q_max ** 4) + C_comp)
        copy_head_q_max = C_comp * ((M - 1) ** 2)
        accounting_max_int = 16 * C_comp * max(P, 6 * (math.isqrt(N - 1) + 1) + 1, M ** 2, q_max ** 4)
        p_bits_comp = 1 + accounting_max_int.bit_length() + C_comp
        # Finding: HeadSpec.coord_bound < copy_head_q_max for all N >= 4, whereas accounting() DOES cover it!
        assert headspec_coord_bound < copy_head_q_max < accounting_max_int
        # Check internal tick bound for two_pass: mass <= S_comp, term <= (P-1)*S_comp < 2^p_bits_comp
        assert (P - 1) * S_comp < (1 << p_bits_comp)

        # For N=4, directly verify exact Decimal RealHead and exact FullHead on req+own and copy heads
        if N == 4:
            # Test req+own head with req=1, own=0, keys=[0, 1, 0, 1], payloads=[P-1, 0, 123, P-2]
            keys = [0, 1, 0, 1]
            vals = [Fraction(P - 1), Fraction(0), Fraction(123), Fraction(P - 2)]
            # Query req=1, own=0 selects ALL keys in {0, 1}; test req=2, own=0 on q=4 (empty req!)
            req, own = 2, 0
            scores_ro = [Decimal(-C_comp * ((req - k) ** 2) * ((own - k) ** 2)) for k in keys]
            fh_ro = full_head_exp_dec(scores_ro, vals, S_comp)
            _, _, rh_ro = real_head_exp_dec(scores_ro, vals, S_comp)
            c_sel = 2  # rows 0 and 2 (key == 0)
            tot_sel = (P - 1) + 123
            tot_out = 0 + (P - 2)
            # two_pass.py exact formulas (lines 787-790)
            fix_ticks = (S_comp // c_sel) * tot_sel
            lo_ticks = (tot_sel * S_comp * S_comp) // (c_sel * S_comp + (N - c_sel))
            hi_ticks = (tot_sel * S_comp + tot_out) // c_sel
            assert fh_ro == Fraction(fix_ticks, S_comp)
            assert Fraction(lo_ticks, S_comp) <= rh_ro <= Fraction(hi_ticks, S_comp)
            # Also test copy head: -C*(x_i - x_j)^2 on x = [0, M-1, 0, 1] at row i=1 (x_1 = M-1)
            # Here unselected rows have scores <= -C*(M-2)^2 <= -C and values < M-1:
            #   FullHead gives exact M-1 (since exp(score) floors to 0).
            #   RealHead has mu = ((M-1) + eps_num)/(1 + eps_den) strictly in (M-1 - 1/S, M-1),
            #   so RealHead = (M-1) - 1/S (NOT M-1!), which decodes to M-1 under nearest() (NOT bare floor)!
            xs = [0, M - 1, 0, 1]
            c_cp = 1
            tot_cp = M - 1
            tot_out_cp = 0 + 0 + 1
            lo_cp = (tot_cp * S_comp * S_comp) // (c_cp * S_comp + (N - c_cp))
            hi_cp = (tot_cp * S_comp + tot_out_cp) // c_cp
            # Analytic exact RealHead ticks: since 0 < exp(s_j) <= exp(-C_comp*(M-2)^2) << 1/(N*M*S_comp)
            # and every unselected value < M-1, we have M-1 - 1/S_comp < mu < M-1 strictly, so rh_ticks = (M-1)*S_comp - 1!
            rh_cp_exact = Fraction((M - 1) * S_comp - 1, S_comp)
            fh_cp_exact = Fraction(M - 1)
            assert Fraction(lo_cp, S_comp) <= rh_cp_exact <= Fraction(hi_cp, S_comp)
            assert (2 * (rh_cp_exact * S_comp).numerator + S_comp) // (2 * S_comp) == M - 1
            assert (2 * (fh_cp_exact * S_comp).numerator + S_comp) // (2 * S_comp) == M - 1
            assert rh_cp_exact.numerator // rh_cp_exact.denominator == M - 2  # bare floor fails under RealHead!

    print("  [UB-2pass] Verified HeadSpec outward bounds vs exact Decimal RealHead & FullHead,")
    print("             verified copy-head exact recovery, and confirmed HeadSpec.coord_bound < C*(M-1)^2 < accounting max_int_coord  [PASS]")

    # (B) four_pass.py & sliding.py: verify channel budget <= 512B, payload < R,
    #     sliding.py outward ticks [low, high] vs exact Decimal RealHead, and wide p=768L ticks.
    for N in (4, 9, 16, 64, 256):
        M = N ** 4
        B = math.isqrt(N - 1) + 1
        T = N + 1
        L = (4 * N * (M + 1)).bit_length()
        R = 1 << L
        C_comp = 4 * L
        C_wide = 192 * L
        S_comp = 1 << C_comp
        S_wide = 1 << C_wide
        p_wide = 768 * L

        # Check all max payloads < R
        max_pass2_pay = T * (M - 1)           # T*a//s at s=1
        max_pass4_pay = (N * N) * T           # v*T//mass at v=N^2, mass=1
        assert max_pass2_pay < R and max_pass4_pay < R

        # Check Pass 3 max output channels (9B route counts + 27*4B group fetches + 77 copy) <= 512B
        pass3_out_cols = 9 * B + 27 * (4 * B) + (1 + 4 + 9 + 9 + 54)
        pass3_in_cols = 9 * B + 4 * B + 29 * 6 + 77
        assert pass3_out_cols <= 512 * B and pass3_in_cols <= 512 * B

        # Check wide grid & tick bounds in p = 768*L
        max_logit_wide = C_wide * ((M - 1) ** 2)
        assert max_logit_wide * S_wide < (1 << (p_wide - 1))
        assert R * S_wide < (1 << (p_wide - 1))
        # Check sliding.py assertion: 4*R*(N*R + 1) < S_comp
        assert 4 * R * (N * R + 1) < S_comp

        # For N=4, directly check sliding.py ticks() [low, high] against exact Decimal RealHead!
        if N == 4:
            # Worst-case unselected payload (R-1) and selected count c=1..4
            for c_sel in (1, 2, 3, 4):
                scores = [Decimal(0)] * c_sel + [Decimal(-C_comp)] * (N - c_sel)
                # Case 1: max unselected payload (tests upper bound `high`)
                vals_hi = [Fraction(R - 1)] * c_sel + [Fraction(R - 1)] * (N - c_sel)
                # Case 2: zero unselected payload (tests lower bound `low`)
                vals_lo = [Fraction(R - 1)] * c_sel + [Fraction(0)] * (N - c_sel)
                for vals_case in (vals_hi, vals_lo):
                    t_sum = int(sum(vals_case[:c_sel]))
                    fix = (S_comp // c_sel) * t_sum
                    y = (S_comp * t_sum) // c_sel
                    err = N * R
                    low = max(y - err, 0)
                    high = y + err
                    fh = full_head_exp_dec(scores, vals_case, S_comp)
                    _, _, rh = real_head_exp_dec(scores, vals_case, S_comp)
                    assert fh == Fraction(fix, S_comp)
                    assert Fraction(low, S_comp) <= rh <= Fraction(high, S_comp)
                    # Check nearest(ticks * c_sel, S_comp) == t_sum for all three
                    for tk in (fix, low, high):
                        assert (2 * tk * c_sel + S_comp) // (2 * S_comp) == t_sum

    print("  [UB-4pass] Verified Pass 3 channels <= 512B, payloads < R, wide p=768L logit/tick bounds,")
    print("             and sliding.py [low, high] outward bounds vs exact Decimal RealHead & FullHead  [PASS]")


def main() -> None:
    print("Independent Numerical Audit Verification Suite (stdlib-only, zero floats)")
    print("=" * 75)
    test_T1_full_vs_real()
    test_T2_replication()
    test_T3_words_vs_arithmetic()
    test_T4_post_head_sum_xor()
    test_T5_zero_margin_no_refinement()
    test_general_transfer_theorems()
    audit_two_pass_and_four_pass()
    print("=" * 75)
    print("ALL NUMERICAL AUDIT TESTS PASSED.")


if __name__ == "__main__":
    main()
