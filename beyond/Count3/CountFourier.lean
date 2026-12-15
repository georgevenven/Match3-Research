import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CountFourier: Core Fourier Bin/Twist Recovery, Circular Self-Convolution, and Receiver Sum

This module formalizes the exact algebraic identities in Sections 3 and 4 of
`allprefix.md` over an arbitrary field `K` with a symbolic root `ω : K`
whose `B`-th power `ζ = ω ^ B` is a primitive `R`-th root of unity (in particular, whenever
`ω` is a primitive `(B * R)`-th root of unity):

1. **Primitive-root orthogonality** (`geom_sum_inv_mul_pow`):
   for `IsPrimitiveRoot ζ R` with `0 < R` and `q₁, q₂ < R`,
   `∑ r ∈ range R, (ζ⁻¹) ^ (r * q₁) * ζ ^ (r * q₂) = if q₁ = q₂ then (R : K) else 0`.
2. **Ordinary sum partition** (`sum_filter_mod_eq_sum_quot`, `sum_range_mul_eq_sum_bins`):
   partitioning `s ∈ range (B * R)` into residue bins `y = s % B < B` and quotients
   `k = s / B < R` with `s = y + B * k`.
3. **Bin/twist recovery, identity (2)** (`mul_count_eq_sum_binTwist`,
   `count_eq_inv_mul_sum_binTwist`, `count_add_mul_eq_inv_mul_sum_untwisted`):
   for any finite count sequence `c : ℕ → K` and every `s < B * R` (no aliasing),
   `c s = (R : K)⁻¹ * ∑ r ∈ range R, (ω⁻¹) ^ (r * s) * G_r(s % B)`,
   and in terms of the untwisted bin sums `F_r(y) = (ω⁻¹) ^ (r * y) * G_r(y)`,
   `c (y + B * k) = (R : K)⁻¹ * ∑ r ∈ range R, ((ω ^ B)⁻¹) ^ (r * k) * F_r(y)`.
4. **Circular-square convolution identity** (`circSelfConv_twistedHist_eq_binTwistSum`,
   `pairCount_eq_inv_mul_sum_circSelfConv`):
   for a finite prefix `I` of symbols `x : ι → ℕ` with `x i + x j < B * R`, the length-`B`
   circular self-convolution `H_r *_{Z_B} H_r` of the twisted histogram equals `G_r` for the
   ordinary pair counts `P_a(s)`, yielding identity (2) directly for `P_a(s)`.
5. **Receiver sum formula, identity (3)** (`modEq_iff_eq_candidateIndex`, `receiver_sum_counts`,
   `receiver_sum_pairCount`):
   when `0 < m`, `Nat.Coprime B m`, and `R ≤ m`, the modular sum of counts with
   `s ≡ s₀ (mod m)` equals `(R : K)⁻¹` times the phase sum of
   `∑ y < B, if k(y) < R then F_r(y) * ζ⁻¹ ^ (r * k(y)) else 0`.
-/

namespace CountFourier

open Finset

section PrimitiveRootOrthogonality

variable {K : Type*} [Field K]

/-- If `ω` is a primitive `(B * R)`-th root of unity with `0 < B` and `0 < R`,
then `ω ^ B` is a primitive `R`-th root of unity. -/
lemma isPrimitiveRoot_pow_of_mul {B R : ℕ} {ω : K} (hB : 0 < B) (hR : 0 < R)
    (hω : IsPrimitiveRoot ω (B * R)) : IsPrimitiveRoot (ω ^ B) R :=
  hω.pow (Nat.mul_pos hB hR) rfl

/-- A primitive `R`-th root of unity in a field forces `(R : K) ≠ 0` when `0 < R`. -/
lemma natCast_ne_zero_of_isPrimitiveRoot {R : ℕ} {ζ : K} (hR : 0 < R)
    (hζ : IsPrimitiveRoot ζ R) : (R : K) ≠ 0 := by
  haveI : NeZero R := ⟨hR.ne'⟩
  haveI : NeZero ((R : ℕ) : K) := hζ.neZero'
  exact NeZero.ne (R : K)

/-- Orthogonality of powers of a symbolic primitive `R`-th root of unity `ζ`:
for `q₁, q₂ < R`, the geometric sum of `(ζ⁻¹) ^ (r * q₁) * ζ ^ (r * q₂)` over
`0 ≤ r < R` equals `R` when `q₁ = q₂` and `0` otherwise. -/
theorem geom_sum_inv_mul_pow {R : ℕ} {ζ : K} (hR : 0 < R) (hζ : IsPrimitiveRoot ζ R)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < R) (hq₂ : q₂ < R) :
    ∑ r ∈ Finset.range R, (ζ⁻¹) ^ (r * q₁) * ζ ^ (r * q₂) =
      if q₁ = q₂ then (R : K) else 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hR.ne'
  set u : K := (ζ⁻¹) ^ q₁ * ζ ^ q₂ with hu_def
  have hterm : ∀ r : ℕ, (ζ⁻¹) ^ (r * q₁) * ζ ^ (r * q₂) = u ^ r := by
    intro r
    rw [hu_def, mul_pow, ← pow_mul, ← pow_mul, mul_comm q₁ r, mul_comm q₂ r]
  simp_rw [hterm]
  by_cases hq : q₁ = q₂
  · subst hq
    have hu1 : u = 1 := by
      rw [hu_def, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
    simp [hu1]
  · rw [if_neg hq]
    have huR : u ^ R = 1 := by
      rw [hu_def, mul_pow, ← pow_mul, ← pow_mul, mul_comm q₁ R, mul_comm q₂ R,
        pow_mul, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow, one_pow, one_mul]
    have hu_ne : u ≠ 1 := by
      intro hu1
      have heq : ζ ^ q₁ = ζ ^ q₂ := by
        calc
          ζ ^ q₁ = ζ ^ q₁ * 1 := (mul_one _).symm
          _ = ζ ^ q₁ * ((ζ⁻¹) ^ q₁ * ζ ^ q₂) := by rw [← hu_def, hu1]
          _ = (ζ * ζ⁻¹) ^ q₁ * ζ ^ q₂ := by rw [← mul_assoc, ← mul_pow]
          _ = ζ ^ q₂ := by rw [mul_inv_cancel₀ hζ0, one_pow, one_mul]
      exact hq (hζ.pow_inj hq₁ hq₂ heq)
    have hmul : (∑ r ∈ Finset.range R, u ^ r) * (u - 1) = 0 := by
      rw [geom_sum_mul, huR, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hu_ne)

end PrimitiveRootOrthogonality

section SumPartition

variable {M : Type*} [AddCommMonoid M]

/-- In `range (B * R)`, the residue bin `t % B = y` (for `y < B`) is bijectively indexed
by the quotient `k ∈ range R` via `t = y + B * k`. -/
theorem sum_filter_mod_eq_sum_quot {B R y : ℕ} (hB : 0 < B) (hy : y < B) (f : ℕ → M) :
    ∑ t ∈ (Finset.range (B * R)).filter (fun t => t % B = y), f t =
      ∑ k ∈ Finset.range R, f (y + B * k) := by
  refine Finset.sum_nbij' (fun t => t / B) (fun k => y + B * k) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact (Nat.div_lt_iff_lt_mul hB).2 (by simpa [Nat.mul_comm] using ht.1)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨?_, ?_⟩
    · calc
        y + B * k < B + B * k := Nat.add_lt_add_right hy _
        _ = B * (k + 1) := by ring
        _ ≤ B * R := Nat.mul_le_mul_left B hk
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    dsimp only
    rw [← ht.2, Nat.mod_add_div]
  · intro k _
    dsimp only
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hy, zero_add]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    congr 1
    rw [← ht.2, Nat.mod_add_div]

/-- Ordinary sum partition of `range (B * R)` into residue bins `y < B` and quotients `k < R`. -/
theorem sum_range_mul_eq_sum_bins {B R : ℕ} (hB : 0 < B) (f : ℕ → M) :
    ∑ s ∈ Finset.range (B * R), f s =
      ∑ y ∈ Finset.range B, ∑ k ∈ Finset.range R, f (y + B * k) := by
  have hfib :
      ∑ y ∈ Finset.range B, ∑ t ∈ (Finset.range (B * R)).filter (fun t => t % B = y), f t =
        ∑ s ∈ Finset.range (B * R), f s :=
    Finset.sum_fiberwise_of_maps_to
      (fun s _ => Finset.mem_range.2 (Nat.mod_lt s hB)) f
  rw [← hfib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  exact sum_filter_mod_eq_sum_quot hB (Finset.mem_range.1 hy) f

end SumPartition

section BinTwistRecovery

variable {K : Type*} [Field K]

/-- Twisted bin sum `G_r(y) = ∑_{t < B * R, t % B = y} c(t) * ω ^ (r * t)` for a finite
sequence of counts `c : ℕ → K`. -/
def binTwistSum (B R : ℕ) (ω : K) (c : ℕ → K) (r y : ℕ) : K :=
  ∑ t ∈ (Finset.range (B * R)).filter (fun t => t % B = y), c t * ω ^ (r * t)

/-- Untwisted bin payload `F_r(y) = ω ^ (-r * y) * G_r(y)` stored for receiver reads
in Sections 3–4 of `allprefix.md`. -/
def untwistedBinSum (B R : ℕ) (ω : K) (c : ℕ → K) (r y : ℕ) : K :=
  (ω⁻¹) ^ (r * y) * binTwistSum B R ω c r y

/-- Expressing `F_r(y)` directly as a phase-`r` sum over quotients `k < R` in `ζ = ω ^ B`. -/
theorem untwistedBinSum_eq_sum_quot {B R r y : ℕ} {ω : K} (hB : 0 < B) (hy : y < B)
    (hω : ω ≠ 0) (c : ℕ → K) :
    untwistedBinSum B R ω c r y =
      ∑ k ∈ Finset.range R, c (y + B * k) * (ω ^ B) ^ (r * k) := by
  unfold untwistedBinSum binTwistSum
  rw [sum_filter_mod_eq_sum_quot hB hy, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hexp : r * (y + B * k) = r * y + B * (r * k) := by ring
  rw [hexp, pow_add, show ω ^ (B * (r * k)) = (ω ^ B) ^ (r * k) by rw [pow_mul]]
  have hcancel : (ω⁻¹) ^ (r * y) * ω ^ (r * y) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hω, one_pow]
  calc
    (ω⁻¹) ^ (r * y) * (c (y + B * k) * (ω ^ (r * y) * (ω ^ B) ^ (r * k)))
        = c (y + B * k) * (((ω⁻¹) ^ (r * y) * ω ^ (r * y)) * (ω ^ B) ^ (r * k)) := by ring
    _ = c (y + B * k) * (ω ^ B) ^ (r * k) := by rw [hcancel, one_mul]

/-- Unnormalized recovery of `c (y + B * k)` from the untwisted bin sums `F_r(y)`. -/
theorem mul_count_add_mul_eq_sum_untwisted {B R y k : ℕ} {ω : K} (hB : 0 < B) (hR : 0 < R)
    (hω : ω ≠ 0) (hζ : IsPrimitiveRoot (ω ^ B) R) (hy : y < B) (hk : k < R) (c : ℕ → K) :
    (R : K) * c (y + B * k) =
      ∑ r ∈ Finset.range R, ((ω ^ B)⁻¹) ^ (r * k) * untwistedBinSum B R ω c r y := by
  have hstep :
      ∑ r ∈ Finset.range R, ((ω ^ B)⁻¹) ^ (r * k) * untwistedBinSum B R ω c r y =
        ∑ r ∈ Finset.range R, ∑ k' ∈ Finset.range R,
          c (y + B * k') * (((ω ^ B)⁻¹) ^ (r * k) * (ω ^ B) ^ (r * k')) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [untwistedBinSum_eq_sum_quot hB hy hω c, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k' _
    ring
  rw [hstep, Finset.sum_comm]
  have hinner :
      ∑ k' ∈ Finset.range R, ∑ r ∈ Finset.range R,
        c (y + B * k') * (((ω ^ B)⁻¹) ^ (r * k) * (ω ^ B) ^ (r * k')) =
      ∑ k' ∈ Finset.range R, if k = k' then c (y + B * k') * (R : K) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro k' hk'
    rw [← Finset.mul_sum, geom_sum_inv_mul_pow hR hζ hk (Finset.mem_range.1 hk')]
    split_ifs <;> simp
  rw [hinner, Finset.sum_ite_eq]
  simp [Finset.mem_range.2 hk, mul_comm]

/-- Normalized recovery of `c (y + B * k)` from the untwisted bin sums `F_r(y)`. -/
theorem count_add_mul_eq_inv_mul_sum_untwisted {B R y k : ℕ} {ω : K} (hB : 0 < B) (hR : 0 < R)
    (hω : ω ≠ 0) (hζ : IsPrimitiveRoot (ω ^ B) R) (hy : y < B) (hk : k < R) (c : ℕ → K) :
    c (y + B * k) =
      (R : K)⁻¹ * ∑ r ∈ Finset.range R, ((ω ^ B)⁻¹) ^ (r * k) * untwistedBinSum B R ω c r y := by
  have hR0 : (R : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot hR hζ
  rw [← mul_count_add_mul_eq_sum_untwisted hB hR hω hζ hy hk c, inv_mul_cancel_left₀ hR0]

/-- Unnormalized core Fourier identity (2) for any finite count sequence `c : ℕ → K`
and any `s < B * R` (no aliasing). -/
theorem mul_count_eq_sum_binTwist {B R s : ℕ} {ω : K} (hB : 0 < B) (hR : 0 < R)
    (hω : ω ≠ 0) (hζ : IsPrimitiveRoot (ω ^ B) R) (hs : s < B * R) (c : ℕ → K) :
    (R : K) * c s =
      ∑ r ∈ Finset.range R, (ω⁻¹) ^ (r * s) * binTwistSum B R ω c r (s % B) := by
  have hy : s % B < B := Nat.mod_lt s hB
  have hk : s / B < R := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [Nat.mul_comm] using hs)
  have hdecomp : s % B + B * (s / B) = s := Nat.mod_add_div s B
  have hrec := mul_count_add_mul_eq_sum_untwisted hB hR hω hζ hy hk c
  rw [hdecomp] at hrec
  rw [hrec]
  refine Finset.sum_congr rfl ?_
  intro r _
  unfold untwistedBinSum
  rw [← mul_assoc]
  congr 1
  have hexp : r * s = B * (r * (s / B)) + r * (s % B) := by
    calc
      r * s = r * (s % B + B * (s / B)) := by rw [hdecomp]
      _ = B * (r * (s / B)) + r * (s % B) := by ring
  have hpow : ((ω ^ B)⁻¹) ^ (r * (s / B)) = (ω⁻¹) ^ (B * (r * (s / B))) := by
    rw [← inv_pow, ← pow_mul]
  rw [hpow, ← pow_add, ← hexp]

/-- Core Fourier identity (2) for any finite count sequence `c : ℕ → K` and any `s < B * R`:
`c s = R⁻¹ * ∑_{r=0}^{R-1} ω ^ (-r * s) * G_r(s % B)`. -/
theorem count_eq_inv_mul_sum_binTwist {B R s : ℕ} {ω : K} (hB : 0 < B) (hR : 0 < R)
    (hω : ω ≠ 0) (hζ : IsPrimitiveRoot (ω ^ B) R) (hs : s < B * R) (c : ℕ → K) :
    c s =
      (R : K)⁻¹ * ∑ r ∈ Finset.range R, (ω⁻¹) ^ (r * s) * binTwistSum B R ω c r (s % B) := by
  have hR0 : (R : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot hR hζ
  rw [← mul_count_eq_sum_binTwist hB hR hω hζ hs c, inv_mul_cancel_left₀ hR0]

/-- Corollary of identity (2) directly under `IsPrimitiveRoot ω (B * R)`. -/
theorem count_eq_inv_mul_sum_binTwist_of_primRoot {B R s : ℕ} {ω : K} (hB : 0 < B) (hR : 0 < R)
    (hω : IsPrimitiveRoot ω (B * R)) (hs : s < B * R) (c : ℕ → K) :
    c s =
      (R : K)⁻¹ * ∑ r ∈ Finset.range R, (ω⁻¹) ^ (r * s) * binTwistSum B R ω c r (s % B) :=
  count_eq_inv_mul_sum_binTwist hB hR (hω.ne_zero (Nat.mul_pos hB hR).ne')
    (isPrimitiveRoot_pow_of_mul hB hR hω) hs c

end BinTwistRecovery

section CircularConvolution

variable {K : Type*} [Field K]

/-- Ordinary integer pair count `P_a(s) = #{(i, j) ∈ I × I : x i + x j = s}`. -/
def pairCount {ι : Type*} (I : Finset ι) (x : ι → ℕ) (s : ℕ) : ℕ :=
  ((I ×ˢ I).filter (fun p => x p.1 + x p.2 = s)).card

/-- Twisted residue histogram `H_r(y) = ∑_{i ∈ I, x i % B = y} ω ^ (r * x i)`. -/
def twistedHist {ι : Type*} (B : ℕ) (ω : K) (I : Finset ι) (x : ι → ℕ) (r y : ℕ) : K :=
  ∑ i ∈ I.filter (fun i => x i % B = y), ω ^ (r * x i)

/-- Length-`B` circular self-convolution `(H *_{Z_B} H)(y)`. -/
def circSelfConv (B : ℕ) (H : ℕ → K) (y : ℕ) : K :=
  ∑ u ∈ Finset.range B,
    ∑ v ∈ (Finset.range B).filter (fun v => (u + v) % B = y), H u * H v

/-- Equivalent single-sum form of the length-`B` circular self-convolution for `y < B`. -/
theorem circSelfConv_eq_sum_sub {B y : ℕ} (hB : 0 < B) (hy : y < B) (H : ℕ → K) :
    circSelfConv B H y = ∑ u ∈ Finset.range B, H u * H ((y + B - u) % B) := by
  unfold circSelfConv
  refine Finset.sum_congr rfl ?_
  intro u hu
  have huB : u < B := Finset.mem_range.1 hu
  have hiff : ∀ v ∈ Finset.range B, (u + v) % B = y ↔ v = (y + B - u) % B := by
    intro v hv
    have hvB : v < B := Finset.mem_range.1 hv
    constructor
    · intro hmod
      by_cases hlt : u + v < B
      · have huv : u + v = y := by rwa [Nat.mod_eq_of_lt hlt] at hmod
        have hsub : y + B - u = v + B := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hvB]
      · have hge : B ≤ u + v := Nat.le_of_not_lt hlt
        have hlt2 : u + v - B < B := by omega
        have huv : u + v - B = y := by
          have h1 : u + v = (u + v - B) + B := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hmod
          exact hmod
        have hsub : y + B - u = v := by omega
        rw [hsub, Nat.mod_eq_of_lt hvB]
    · intro hv_eq
      rw [hv_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : u + (y + B - u) = y + B := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  rw [Finset.sum_filter]
  have hcongr :
      ∑ v ∈ Finset.range B, (if (u + v) % B = y then H u * H v else 0) =
        ∑ v ∈ Finset.range B, (if v = (y + B - u) % B then H u * H v else 0) := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    rw [if_congr (hiff v hv) rfl rfl]
  rw [hcongr, Finset.sum_ite_eq']
  simp [Finset.mem_range.2 (Nat.mod_lt _ hB)]

/-- Circular-square convolution identity:
`(H_r *_{Z_B} H_r)(y) = ∑_{s < B * R, s % B = y} P_a(s) * ω ^ (r * s)`
whenever all pair sums `x i + x j` satisfy the no-aliasing bound `< B * R`. -/
theorem circSelfConv_twistedHist_eq_binTwistSum {ι : Type*} {B R r y : ℕ} {ω : K}
    (hB : 0 < B) {I : Finset ι} {x : ι → ℕ}
    (hno : ∀ i ∈ I, ∀ j ∈ I, x i + x j < B * R) :
    circSelfConv B (twistedHist B ω I x r) y =
      binTwistSum B R ω (fun s => (pairCount I x s : K)) r y := by
  let S : Finset (ι × ι) := (I ×ˢ I).filter (fun p => (x p.1 + x p.2) % B = y)
  have hleft :
      circSelfConv B (twistedHist B ω I x r) y =
        ∑ p ∈ S, ω ^ (r * (x p.1 + x p.2)) := by
    let T : Finset (ℕ × ℕ) := (Finset.range B ×ˢ Finset.range B).filter (fun q => (q.1 + q.2) % B = y)
    have hprod_sum :
        circSelfConv B (twistedHist B ω I x r) y =
          ∑ q ∈ T, twistedHist B ω I x r q.1 * twistedHist B ω I x r q.2 := by
      unfold circSelfConv
      rw [show T = (Finset.range B ×ˢ Finset.range B).filter (fun q => (q.1 + q.2) % B = y) from rfl,
        Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [Finset.sum_filter]
    rw [hprod_sum]
    have hfib :
        ∑ q ∈ T, ∑ p ∈ S.filter (fun p => (x p.1 % B, x p.2 % B) = q),
          ω ^ (r * (x p.1 + x p.2)) =
        ∑ p ∈ S, ω ^ (r * (x p.1 + x p.2)) := by
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro p hp
      simp only [S, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      refine ⟨⟨Nat.mod_lt _ hB, Nat.mod_lt _ hB⟩, ?_⟩
      rw [← Nat.add_mod, hp.2]
    rw [← hfib]
    refine Finset.sum_congr rfl ?_
    intro q hq
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    unfold twistedHist
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hset :
        (I.filter (fun i => x i % B = q.1)) ×ˢ (I.filter (fun j => x j % B = q.2)) =
          S.filter (fun p => (x p.1 % B, x p.2 % B) = q) := by
      ext p
      simp only [S, Finset.mem_product, Finset.mem_filter, Prod.ext_iff]
      constructor
      · rintro ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
        refine ⟨⟨⟨hp1, hp2⟩, ?_⟩, h1, h2⟩
        rw [Nat.add_mod, h1, h2, hq.2]
      · rintro ⟨⟨⟨hp1, hp2⟩, _⟩, h1, h2⟩
        exact ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
    rw [hset]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [mul_add, pow_add]
  rw [hleft]
  unfold binTwistSum
  have hfib2 :
      ∑ s ∈ (Finset.range (B * R)).filter (fun s => s % B = y),
        ∑ p ∈ S.filter (fun p => x p.1 + x p.2 = s), ω ^ (r * (x p.1 + x p.2)) =
      ∑ p ∈ S, ω ^ (r * (x p.1 + x p.2)) := by
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨hno p.1 hp.1.1 p.2 hp.1.2, hp.2⟩
  rw [← hfib2]
  refine Finset.sum_congr rfl ?_
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_range] at hs
  have hset2 :
      S.filter (fun p => x p.1 + x p.2 = s) =
        (I ×ˢ I).filter (fun p => x p.1 + x p.2 = s) := by
    ext p
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hsum⟩
      exact ⟨hp, hsum⟩
    · rintro ⟨hp, hsum⟩
      exact ⟨⟨hp, by rw [hsum, hs.2]⟩, hsum⟩
  rw [hset2]
  have hconst :
      ∑ p ∈ (I ×ˢ I).filter (fun p => x p.1 + x p.2 = s), ω ^ (r * (x p.1 + x p.2)) =
        ∑ _p ∈ (I ×ˢ I).filter (fun p => x p.1 + x p.2 = s), ω ^ (r * s) := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [hp.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Full core Fourier identity (2) from `allprefix.md` for ordinary pair counts `P_a(s)`:
`P_a(s) = R⁻¹ * ∑_{r=0}^{R-1} ω ^ (-r * s) * (H_r *_{Z_B} H_r)(s % B)`. -/
theorem pairCount_eq_inv_mul_sum_circSelfConv {ι : Type*} {B R s : ℕ} {ω : K}
    (hB : 0 < B) (hR : 0 < R) (hω : ω ≠ 0) (hζ : IsPrimitiveRoot (ω ^ B) R)
    {I : Finset ι} {x : ι → ℕ} (hno : ∀ i ∈ I, ∀ j ∈ I, x i + x j < B * R)
    (hs : s < B * R) :
    (pairCount I x s : K) =
      (R : K)⁻¹ * ∑ r ∈ Finset.range R,
        (ω⁻¹) ^ (r * s) * circSelfConv B (twistedHist B ω I x r) (s % B) := by
  rw [count_eq_inv_mul_sum_binTwist hB hR hω hζ hs (fun t => (pairCount I x t : K))]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [circSelfConv_twistedHist_eq_binTwistSum hB hno]

/-- Corollary of `pairCount_eq_inv_mul_sum_circSelfConv` directly under
`IsPrimitiveRoot ω (B * R)`. -/
theorem pairCount_eq_inv_mul_sum_circSelfConv_of_primRoot {ι : Type*} {B R s : ℕ} {ω : K}
    (hB : 0 < B) (hR : 0 < R) (hω : IsPrimitiveRoot ω (B * R))
    {I : Finset ι} {x : ι → ℕ} (hno : ∀ i ∈ I, ∀ j ∈ I, x i + x j < B * R)
    (hs : s < B * R) :
    (pairCount I x s : K) =
      (R : K)⁻¹ * ∑ r ∈ Finset.range R,
        (ω⁻¹) ^ (r * s) * circSelfConv B (twistedHist B ω I x r) (s % B) :=
  pairCount_eq_inv_mul_sum_circSelfConv hB hR (hω.ne_zero (Nat.mul_pos hB hR).ne')
    (isPrimitiveRoot_pow_of_mul hB hR hω) hno hs

end CircularConvolution

section ReceiverSum

variable {K : Type*} [Field K]

/-- Candidate quotient index `k(y) = (B⁻¹ * (s₀ - y)) mod m` in `[0, m)` from Section 4
of `allprefix.md`. -/
def candidateIndex (B m s₀ y : ℕ) : ℕ :=
  (((B : ZMod m)⁻¹ * ((s₀ : ZMod m) - (y : ZMod m))).val)

/-- When `0 < m`, `Nat.Coprime B m`, and `R ≤ m`, for each residue `y` there is at most one
quotient `k < R` with `y + B * k ≡ s₀ (mod m)`, namely `k = candidateIndex B m s₀ y`. -/
theorem modEq_iff_eq_candidateIndex {B R m s₀ y k : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime B m) (hRm : R ≤ m) (hk : k < R) :
    (y + B * k) % m = s₀ % m ↔ k = candidateIndex B m s₀ y := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hkm : k < m := lt_of_lt_of_le hk hRm
  have hBinv : (B : ZMod m) * (B : ZMod m)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one B hcop
  have hinvB : (B : ZMod m)⁻¹ * (B : ZMod m) = 1 := by rw [mul_comm, hBinv]
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_mul]
  constructor
  · intro h
    have h1 : (B : ZMod m) * (k : ZMod m) = (s₀ : ZMod m) - (y : ZMod m) :=
      eq_sub_iff_add_eq'.2 h
    have h2 : (k : ZMod m) = (B : ZMod m)⁻¹ * ((s₀ : ZMod m) - (y : ZMod m)) := by
      calc
        (k : ZMod m) = 1 * (k : ZMod m) := (one_mul _).symm
        _ = (B : ZMod m)⁻¹ * (B : ZMod m) * (k : ZMod m) := by rw [hinvB]
        _ = (B : ZMod m)⁻¹ * ((B : ZMod m) * (k : ZMod m)) := mul_assoc _ _ _
        _ = (B : ZMod m)⁻¹ * ((s₀ : ZMod m) - (y : ZMod m)) := by rw [h1]
    unfold candidateIndex
    rw [← h2, ZMod.val_natCast_of_lt hkm]
  · intro h
    have h2 : (k : ZMod m) = (B : ZMod m)⁻¹ * ((s₀ : ZMod m) - (y : ZMod m)) := by
      rw [h]
      unfold candidateIndex
      exact ZMod.natCast_zmod_val _
    calc
      (y : ZMod m) + (B : ZMod m) * (k : ZMod m)
          = (y : ZMod m) + (B : ZMod m) * ((B : ZMod m)⁻¹ * ((s₀ : ZMod m) - (y : ZMod m))) := by
              rw [h2]
      _ = (y : ZMod m) + ((B : ZMod m) * (B : ZMod m)⁻¹) * ((s₀ : ZMod m) - (y : ZMod m)) := by
              rw [mul_assoc]
      _ = (y : ZMod m) + ((s₀ : ZMod m) - (y : ZMod m)) := by rw [hBinv, one_mul]
      _ = (s₀ : ZMod m) := add_sub_cancel _ _

/-- Receiver sum formula (3) for an arbitrary finite count sequence `c : ℕ → K`:
`∑_{s < B * R, s ≡ s₀ (mod m)} c(s) = R⁻¹ * ∑_r ∑_y 1[k(y) < R] * F_r(y) * ζ ^ (-r * k(y))`. -/
theorem receiver_sum_counts {B R m s₀ : ℕ} {ω : K} (hB : 0 < B) (hR : 0 < R) (hm : 0 < m)
    (hcop : Nat.Coprime B m) (hRm : R ≤ m) (hω : ω ≠ 0) (hζ : IsPrimitiveRoot (ω ^ B) R)
    (c : ℕ → K) :
    ∑ s ∈ (Finset.range (B * R)).filter (fun s => s % m = s₀ % m), c s =
      (R : K)⁻¹ * ∑ r ∈ Finset.range R, ∑ y ∈ Finset.range B,
        if candidateIndex B m s₀ y < R then
          untwistedBinSum B R ω c r y * ((ω ^ B)⁻¹) ^ (r * candidateIndex B m s₀ y)
        else 0 := by
  rw [Finset.sum_filter, sum_range_mul_eq_sum_bins hB]
  have hinner :
      ∑ y ∈ Finset.range B, ∑ k ∈ Finset.range R,
        (if (y + B * k) % m = s₀ % m then c (y + B * k) else 0) =
      ∑ y ∈ Finset.range B,
        (R : K)⁻¹ * ∑ r ∈ Finset.range R,
          if candidateIndex B m s₀ y < R then
            untwistedBinSum B R ω c r y * ((ω ^ B)⁻¹) ^ (r * candidateIndex B m s₀ y)
          else 0 := by
    refine Finset.sum_congr rfl ?_
    intro y hy
    have hyB : y < B := Finset.mem_range.1 hy
    have hcongr :
        ∑ k ∈ Finset.range R, (if (y + B * k) % m = s₀ % m then c (y + B * k) else 0) =
          ∑ k ∈ Finset.range R, (if k = candidateIndex B m s₀ y then c (y + B * k) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [if_congr (modEq_iff_eq_candidateIndex hm hcop hRm (Finset.mem_range.1 hk)) rfl rfl]
    rw [hcongr, Finset.sum_ite_eq']
    by_cases hky : candidateIndex B m s₀ y < R
    · simp only [Finset.mem_range.2 hky, ↓reduceIte]
      rw [count_add_mul_eq_inv_mul_sum_untwisted hB hR hω hζ hyB hky c]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro r _
      simp only [hky, ↓reduceIte, mul_comm]
    · simp [Finset.mem_range, hky]
  rw [hinner, ← Finset.mul_sum, Finset.sum_comm]

/-- Full receiver sum identity for the old-prefix modular pair count in (1) and (3) of
`allprefix.md`:
`#{(i, j) ∈ I × I : x i + x j ≡ s₀ (mod m)}`
`= R⁻¹ * ∑_{r=0}^{R-1} ∑_{y=0}^{B-1} 1[k(y) < R] * (ω⁻¹ ^ (r * y) * (H_r *_{Z_B} H_r)(y)) * (ω^B)⁻¹ ^ (r * k(y))`. -/
theorem receiver_sum_pairCount {ι : Type*} {B R m s₀ : ℕ} {ω : K}
    (hB : 0 < B) (hR : 0 < R) (hm : 0 < m) (hcop : Nat.Coprime B m) (hRm : R ≤ m)
    (hω : ω ≠ 0) (hζ : IsPrimitiveRoot (ω ^ B) R) {I : Finset ι} {x : ι → ℕ}
    (hno : ∀ i ∈ I, ∀ j ∈ I, x i + x j < B * R) :
    (((I ×ˢ I).filter (fun p => (x p.1 + x p.2) % m = s₀ % m)).card : K) =
      (R : K)⁻¹ * ∑ r ∈ Finset.range R, ∑ y ∈ Finset.range B,
        if candidateIndex B m s₀ y < R then
          ((ω⁻¹) ^ (r * y) * circSelfConv B (twistedHist B ω I x r) y) *
            ((ω ^ B)⁻¹) ^ (r * candidateIndex B m s₀ y)
        else 0 := by
  let S : Finset (ι × ι) := (I ×ˢ I).filter (fun p => (x p.1 + x p.2) % m = s₀ % m)
  have hcard :
      (S.card : K) =
        ∑ s ∈ (Finset.range (B * R)).filter (fun s => s % m = s₀ % m), (pairCount I x s : K) := by
    have hfib :
        ∑ s ∈ (Finset.range (B * R)).filter (fun s => s % m = s₀ % m),
          ∑ _p ∈ S.filter (fun p => x p.1 + x p.2 = s), (1 : K) =
        ∑ _p ∈ S, (1 : K) := by
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨hno p.1 hp.1.1 p.2 hp.1.2, hp.2⟩
    calc
      (S.card : K) = ∑ _p ∈ S, (1 : K) := by simp
      _ = ∑ s ∈ (Finset.range (B * R)).filter (fun s => s % m = s₀ % m),
            ∑ _p ∈ S.filter (fun p => x p.1 + x p.2 = s), (1 : K) := hfib.symm
      _ = ∑ s ∈ (Finset.range (B * R)).filter (fun s => s % m = s₀ % m), (pairCount I x s : K) := by
          refine Finset.sum_congr rfl ?_
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_range] at hs
          have hset :
              S.filter (fun p => x p.1 + x p.2 = s) =
                (I ×ˢ I).filter (fun p => x p.1 + x p.2 = s) := by
            ext p
            simp only [S, Finset.mem_filter]
            constructor
            · rintro ⟨⟨hp, _⟩, hsum⟩
              exact ⟨hp, hsum⟩
            · rintro ⟨hp, hsum⟩
              exact ⟨⟨hp, by rw [hsum, hs.2]⟩, hsum⟩
          rw [hset]
          simp [pairCount]
  change (S.card : K) = _
  rw [hcard, receiver_sum_counts hB hR hm hcop hRm hω hζ (fun s => (pairCount I x s : K))]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro r _
  refine Finset.sum_congr rfl ?_
  intro y _
  split_ifs
  · unfold untwistedBinSum
    rw [circSelfConv_twistedHist_eq_binTwistSum hB hno]
  · rfl

end ReceiverSum

#print axioms geom_sum_inv_mul_pow
#print axioms sum_range_mul_eq_sum_bins
#print axioms count_eq_inv_mul_sum_binTwist
#print axioms count_eq_inv_mul_sum_binTwist_of_primRoot
#print axioms circSelfConv_twistedHist_eq_binTwistSum
#print axioms pairCount_eq_inv_mul_sum_circSelfConv
#print axioms pairCount_eq_inv_mul_sum_circSelfConv_of_primRoot
#print axioms receiver_sum_counts
#print axioms receiver_sum_pairCount

end CountFourier
