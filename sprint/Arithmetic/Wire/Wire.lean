import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Conditional Wire-Length Lower Bounds for the Unit Equilateral Three-Party Tensor

This module proves exact finite lower bounds, per-copy bounds, an explicit `ε`-threshold
inequality, a formal asymptotic corollary, and strengthened Theorem 8.1 / upper-budget
variants for the unit equilateral three-party shared-index tensor `Y = D_S(2^m)`.

## Scope and non-overclaim
Every lower bound in this file is **conditional** on:
1. the manuscript's two-error inequality (`tmp/atg/main.tex`, Theorem 1.1 / eq. `(1)`, or
   strengthened Theorem 8.1 / `modular:thm:modular-hyper`), and
2. standard price aggregation `P(Z) ≤ W + Δ(S) log₂ s` (also derived below from the
   subadditivity of the multiplicative spectral functional `φ_S` on direct sums).

This file does **not** formalize the existence of modular spectral flats, Theorem 1.1, or
Theorem 8.1.

## Interface note relative to `Robust/Spec.lean` and `Price.lean`
`tmp/atg/main.tex` (Theorem 1.1, Corollary 1.2, Theorem 8.1) states finite quantitative
inequalities for the whole-plane spectral supremum `P = P_2` with Frobenius relative error
`‖L‖_F / ‖Y‖_F`, entry count `D_Y`, and entropy term `Δ(S) log₂ 3` (or ternary Shannon
entropy `Δ(S) h(θ, α, β)`). By contrast, `OAI/NumberTheory/Transcendence/Tensor/Price.lean`
and `Robust/Spec.lean` use an asymptotic synthetic supply predicate `TP` (`ShortSupply` with
log-cardinality budget `r`), an `ℓ¹` error bound `2⁻ⁿ`, linear denominator/divisibility rates
`u, v`, an explicit divisible overhead budget `(w + h) * n`, and the qualitative gap
`u * h < v * g`. Section 5 below includes an exact Theorem 8.1 upper-budget obstruction
matching the `u * h < v * g` regime while keeping the manuscript's spectral interface explicit.
-/

noncomputable section

namespace Arithmetic.Wire

open Filter Topology

/-! ## 1. Unit equilateral three-party parameters -/

/-- Half-perimeter `Δ(S) = (1 + 1 + 1) / 2 = 3 / 2` of a unit equilateral triangle. -/
def equilateralHalfPerim : ℝ := 3 / 2

/-- Diameter `diam(S) = 1` of a unit equilateral triangle. -/
def equilateralDiam : ℝ := 1

lemma logb_two_three_pos : 0 < Real.logb 2 3 :=
  Real.logb_pos (by norm_num) (by norm_num)

lemma logb_two_pow_nat (m : ℕ) : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

lemma equilateralTargetPrice_eq (m : ℕ) :
    equilateralHalfPerim * Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (3 / 2 : ℝ) * (m : ℝ) := by
  rw [equilateralHalfPerim, logb_two_pow_nat]

lemma equilateralLogEntries_eq (m : ℕ) :
    Real.logb 2 ((((2 ^ m) ^ 3 : ℕ)) : ℝ) = 3 * (m : ℝ) := by
  rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-! ## 2. Price aggregation from `φ`-subadditivity (uniform, Kraft, and ShortSupply budgets) -/

/-- Non-uniform (exponential / Kraft) price aggregation from subadditivity of `φ_S` on a sum
of restrictions of wire products. -/
theorem price_aggregation_weighted {ι : Type*} {I : Finset ι} {Δ φZ : ℝ} {φ W : ι → ℝ}
    (hΔ : 0 < Δ) (hφZ : 0 < φZ)
    (hsub : φZ ≤ ∑ i ∈ I, φ i)
    (hW : ∀ i ∈ I, φ i ≤ (2 : ℝ) ^ (W i / Δ)) :
    Δ * Real.logb 2 φZ ≤ Δ * Real.logb 2 (∑ i ∈ I, (2 : ℝ) ^ (W i / Δ)) := by
  have hle : φZ ≤ ∑ i ∈ I, (2 : ℝ) ^ (W i / Δ) :=
    hsub.trans (Finset.sum_le_sum hW)
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) hφZ hle) hΔ.le

/-- Sharp exponential/Kraft upper budget: if `∑ i ∈ I, 2^(W i / Δ) ≤ 2^(B / Δ)` then
`Δ log₂ φ_Z ≤ B`. -/
theorem price_aggregation_kraft_budget {ι : Type*} {I : Finset ι} {Δ φZ B : ℝ} {φ W : ι → ℝ}
    (hΔ : 0 < Δ) (hφZ : 0 < φZ)
    (hsub : φZ ≤ ∑ i ∈ I, φ i)
    (hW : ∀ i ∈ I, φ i ≤ (2 : ℝ) ^ (W i / Δ))
    (hB : ∑ i ∈ I, (2 : ℝ) ^ (W i / Δ) ≤ (2 : ℝ) ^ (B / Δ)) :
    Δ * Real.logb 2 φZ ≤ B := by
  have hle : φZ ≤ (2 : ℝ) ^ (B / Δ) :=
    (hsub.trans (Finset.sum_le_sum hW)).trans hB
  have hlog : Real.logb 2 φZ ≤ B / Δ :=
    (Real.logb_le_iff_le_rpow (by norm_num) hφZ).mpr hle
  have hmul : Δ * Real.logb 2 φZ ≤ Δ * (B / Δ) :=
    mul_le_mul_of_nonneg_left hlog hΔ.le
  rwa [mul_div_cancel₀ _ hΔ.ne'] at hmul

/-- Standard uniform price aggregation: if each of `s = I.card` summands has weighted wire
length at most `Wmax`, then `Δ log₂ φ_Z ≤ Wmax + Δ log₂ s`. -/
theorem price_aggregation_uniform {ι : Type*} {I : Finset ι} {Δ φZ Wmax : ℝ} {φ W : ι → ℝ}
    (hΔ : 0 < Δ) (hφZ : 0 < φZ)
    (hsub : φZ ≤ ∑ i ∈ I, φ i)
    (hW : ∀ i ∈ I, φ i ≤ (2 : ℝ) ^ (W i / Δ))
    (hmax : ∀ i ∈ I, W i ≤ Wmax) :
    Δ * Real.logb 2 φZ ≤ Wmax + Δ * Real.logb 2 (I.card : ℝ) := by
  have hsum : ∑ i ∈ I, (2 : ℝ) ^ (W i / Δ) ≤ (I.card : ℝ) * (2 : ℝ) ^ (Wmax / Δ) := by
    calc
      ∑ i ∈ I, (2 : ℝ) ^ (W i / Δ)
        ≤ ∑ _i ∈ I, (2 : ℝ) ^ (Wmax / Δ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_right (hmax i hi) hΔ.le)
      _ = (I.card : ℝ) * (2 : ℝ) ^ (Wmax / Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle : φZ ≤ (I.card : ℝ) * (2 : ℝ) ^ (Wmax / Δ) :=
    (hsub.trans (Finset.sum_le_sum hW)).trans hsum
  have hpow_pos : 0 < (2 : ℝ) ^ (Wmax / Δ) := Real.rpow_pos_of_pos (by norm_num) _
  have hcard_pos : 0 < (I.card : ℝ) := by
    by_contra h
    push_neg at h
    have h0 : (I.card : ℝ) * (2 : ℝ) ^ (Wmax / Δ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hpow_pos.le
    linarith
  have hlog : Real.logb 2 φZ ≤ Real.logb 2 (I.card : ℝ) + Wmax / Δ := by
    calc
      Real.logb 2 φZ
        ≤ Real.logb 2 ((I.card : ℝ) * (2 : ℝ) ^ (Wmax / Δ)) :=
          Real.logb_le_logb_of_le (by norm_num) hφZ hle
      _ = Real.logb 2 (I.card : ℝ) + Real.logb 2 ((2 : ℝ) ^ (Wmax / Δ)) :=
          Real.logb_mul hcard_pos.ne' hpow_pos.ne'
      _ = Real.logb 2 (I.card : ℝ) + Wmax / Δ := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have hmul : Δ * Real.logb 2 φZ ≤ Δ * (Real.logb 2 (I.card : ℝ) + Wmax / Δ) :=
    mul_le_mul_of_nonneg_left hlog hΔ.le
  have hsimp : Δ * (Real.logb 2 (I.card : ℝ) + Wmax / Δ) =
      Wmax + Δ * Real.logb 2 (I.card : ℝ) := by
    field_simp [hΔ.ne']
    ring
  linarith

/-- `ShortSupply`-style price aggregation: if `I.card ≤ 2 ^ r` and each summand costs at most
`Wmax`, then `Δ log₂ φ_Z ≤ Wmax + Δ * r`. -/
theorem price_aggregation_shortSupply {ι : Type*} {I : Finset ι} {Δ φZ Wmax r : ℝ}
    {φ W : ι → ℝ}
    (hΔ : 0 < Δ) (hφZ : 0 < φZ)
    (hsub : φZ ≤ ∑ i ∈ I, φ i)
    (hW : ∀ i ∈ I, φ i ≤ (2 : ℝ) ^ (W i / Δ))
    (hmax : ∀ i ∈ I, W i ≤ Wmax)
    (hcard : (I.card : ℝ) ≤ (2 : ℝ) ^ r) :
    Δ * Real.logb 2 φZ ≤ Wmax + Δ * r := by
  have hunif := price_aggregation_uniform hΔ hφZ hsub hW hmax
  have hcard_pos : 0 < (I.card : ℝ) := by
    have hsum : φZ ≤ (I.card : ℝ) * (2 : ℝ) ^ (Wmax / Δ) := by
      calc
        φZ ≤ ∑ i ∈ I, (2 : ℝ) ^ (W i / Δ) := hsub.trans (Finset.sum_le_sum hW)
        _ ≤ ∑ _i ∈ I, (2 : ℝ) ^ (Wmax / Δ) :=
          Finset.sum_le_sum fun i hi =>
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (div_le_div_of_nonneg_right (hmax i hi) hΔ.le)
        _ = (I.card : ℝ) * (2 : ℝ) ^ (Wmax / Δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_pos : 0 < (2 : ℝ) ^ (Wmax / Δ) := Real.rpow_pos_of_pos (by norm_num) _
    by_contra h
    push_neg at h
    have h0 : (I.card : ℝ) * (2 : ℝ) ^ (Wmax / Δ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hpow_pos.le
    linarith
  have hlog : Real.logb 2 (I.card : ℝ) ≤ r :=
    (Real.logb_le_iff_le_rpow (by norm_num) hcard_pos).mpr hcard
  nlinarith

/-! ## 3. Exact finite lower bounds conditional on Theorem 1.1 -/

/-- General finite spectral lower bound from the manuscript's two-error inequality
(Theorem 1.1, eq. `(1)`). -/
theorem twoError_price_lower
    {P_Y P_Z diam logD Δ α β : ℝ}
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * (P_Y - P_Z) ≤ (α + β) * diam * logD + Δ * Real.logb 2 3) :
    P_Y - ((α + β) * diam * logD + Δ * Real.logb 2 3) / (1 - α - β) ≤ P_Z := by
  have hpos : 0 < 1 - α - β := by linarith
  have hdiv : P_Y - P_Z ≤ ((α + β) * diam * logD + Δ * Real.logb 2 3) / (1 - α - β) :=
    (le_div_iff₀' hpos).mpr h2
  linarith

/-- General finite wire-length lower bound conditional on Theorem 1.1 and standard price
aggregation `P_Z ≤ W + Δ log₂ s`. -/
theorem twoError_wire_lower
    {P_Y P_Z W diam logD Δ s α β : ℝ}
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * (P_Y - P_Z) ≤ (α + β) * diam * logD + Δ * Real.logb 2 3)
    (hagg : P_Z ≤ W + Δ * Real.logb 2 s) :
    P_Y - Δ * Real.logb 2 s -
      ((α + β) * diam * logD + Δ * Real.logb 2 3) / (1 - α - β) ≤ W := by
  have hPZ := twoError_price_lower hθ h2
  linarith

/-- Exact finite wire-length lower bound for the unit equilateral three-party tensor of size
`2^m` (`P(Y) = 1.5 m`, `log₂ D = 3 m`, `Δ(S) = 1.5`, `diam(S) = 1`). -/
theorem equilateral_wire_lower
    {m P_Z W s α β : ℝ}
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * Real.logb 2 s) :
    (3 / 2 : ℝ) * m - (3 / 2 : ℝ) * Real.logb 2 s -
      (3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β) ≤ W := by
  have h2' : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      (α + β) * equilateralDiam * (3 * m) + equilateralHalfPerim * Real.logb 2 3 := by
    simpa [equilateralDiam, equilateralHalfPerim, mul_comm, mul_left_comm, mul_assoc] using h2
  have h := twoError_wire_lower (diam := equilateralDiam) (logD := 3 * m)
    (Δ := equilateralHalfPerim) hθ h2' hagg
  simpa [equilateralDiam, equilateralHalfPerim, mul_comm, mul_left_comm, mul_assoc] using h

/-- Discrete `m : ℕ` specialization explicitly substituting `P(Y) = (3/2) log₂(2^m)` and
`log₂ D_Y = log₂((2^m)^3)`. -/
theorem equilateral_wire_lower_nat
    {m : ℕ} {P_Z W s α β : ℝ}
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * (equilateralHalfPerim * Real.logb 2 ((2 ^ m : ℕ) : ℝ) - P_Z) ≤
      (α + β) * equilateralDiam * Real.logb 2 ((((2 ^ m) ^ 3 : ℕ)) : ℝ) +
        equilateralHalfPerim * Real.logb 2 3)
    (hagg : P_Z ≤ W + equilateralHalfPerim * Real.logb 2 s) :
    (3 / 2 : ℝ) * (m : ℝ) - (3 / 2 : ℝ) * Real.logb 2 s -
      (3 * (m : ℝ) * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β) ≤ W := by
  rw [equilateralTargetPrice_eq, equilateralLogEntries_eq, equilateralDiam,
    equilateralHalfPerim] at h2
  rw [equilateralHalfPerim] at hagg
  refine equilateral_wire_lower hθ ?_ hagg
  linarith

/-- Leading linear slope in `m` from Theorem 1.1 on the unit equilateral triangle:
`3/2 - 3η / (1 - η) = (3/2) * (1 - 3η) / (1 - η)`, where `η = α + β`. -/
def equilateralSlope (η : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (1 - 3 * η) / (1 - η)

lemma equilateralSlope_eq {η : ℝ} (hη : η ≠ 1) :
    equilateralSlope η = (3 / 2 : ℝ) - 3 * η / (1 - η) := by
  unfold equilateralSlope
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  field_simp [h1]
  ring

/-- For `α + β < 1`, the leading linear slope in `m` is strictly positive if and only if
`α + β < 1 / 3`. -/
theorem equilateralSlope_pos_iff {α β : ℝ} (hθ : α + β < 1) :
    0 < equilateralSlope (α + β) ↔ α + β < 1 / 3 := by
  unfold equilateralSlope
  have hpos : 0 < 1 - (α + β) := by linarith
  rw [div_pos_iff_of_pos_right hpos]
  constructor <;> intro h <;> linarith

/-- Slope-intercept form of `equilateral_wire_lower`, isolating the linear term
`equilateralSlope (α + β) * m`. -/
theorem equilateral_wire_lower_slope
    {m P_Z W s α β : ℝ}
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * Real.logb 2 s) :
    equilateralSlope (α + β) * m - (3 / 2 : ℝ) * Real.logb 2 s -
      ((3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β) ≤ W := by
  have hW := equilateral_wire_lower hθ h2 hagg
  have hne : 1 - α - β ≠ 0 := by linarith
  have hid :
      equilateralSlope (α + β) * m - (3 / 2 : ℝ) * Real.logb 2 s -
        ((3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β) =
      (3 / 2 : ℝ) * m - (3 / 2 : ℝ) * Real.logb 2 s -
        (3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β) := by
    unfold equilateralSlope
    have hne' : 1 - (α + β) ≠ 0 := by linarith
    have hsub : 1 - (α + β) = 1 - α - β := by ring
    rw [hsub]
    field_simp [hne]
    ring
  linarith

/-- Exact finite per-copy spectral lower bound for `m > 0`. -/
theorem equilateral_perCopy_price_lower
    {m P_Z α β : ℝ}
    (hm : 0 < m)
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3) :
    (3 / 2 : ℝ) - 3 * (α + β) / (1 - α - β) -
      ((3 / 2 : ℝ) * Real.logb 2 3) / (m * (1 - α - β)) ≤ P_Z / m := by
  have h2' : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      (α + β) * equilateralDiam * (3 * m) + equilateralHalfPerim * Real.logb 2 3 := by
    simpa [equilateralDiam, equilateralHalfPerim, mul_comm, mul_left_comm, mul_assoc] using h2
  have hPZ := twoError_price_lower hθ h2'
  simp only [equilateralDiam, equilateralHalfPerim, mul_one] at hPZ
  have hdiv : ((3 / 2 : ℝ) * m -
      ((α + β) * (3 * m) + (3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β)) / m ≤ P_Z / m :=
    div_le_div_of_nonneg_right hPZ hm.le
  have hne : 1 - α - β ≠ 0 := by linarith
  have hid :
      ((3 / 2 : ℝ) * m - ((α + β) * (3 * m) + (3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β)) / m =
      (3 / 2 : ℝ) - 3 * (α + β) / (1 - α - β) -
        ((3 / 2 : ℝ) * Real.logb 2 3) / (m * (1 - α - β)) := by
    field_simp [hm.ne', hne]
    ring
  linarith

/-- Exact finite per-copy wire-length lower bound for `m > 0`. -/
theorem equilateral_perCopy_wire_lower
    {m P_Z W s α β : ℝ}
    (hm : 0 < m)
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * Real.logb 2 s) :
    (3 / 2 : ℝ) - (3 / 2 : ℝ) * Real.logb 2 s / m -
      3 * (α + β) / (1 - α - β) -
      ((3 / 2 : ℝ) * Real.logb 2 3) / (m * (1 - α - β)) ≤ W / m := by
  have hPZ := equilateral_perCopy_price_lower hm hθ h2
  have hagg' : P_Z / m ≤ (W + (3 / 2 : ℝ) * Real.logb 2 s) / m :=
    div_le_div_of_nonneg_right hagg hm.le
  rw [add_div] at hagg'
  linarith

/-- Exact finite per-copy wire-length lower bound written in terms of `equilateralSlope`. -/
theorem equilateral_perCopy_wire_lower_slope
    {m P_Z W s α β : ℝ}
    (hm : 0 < m)
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * Real.logb 2 s) :
    equilateralSlope (α + β) - (3 / 2 : ℝ) * Real.logb 2 s / m -
      ((3 / 2 : ℝ) * Real.logb 2 3) / (m * (1 - α - β)) ≤ W / m := by
  have h := equilateral_perCopy_wire_lower hm hθ h2 hagg
  have hslope := equilateralSlope_eq (η := α + β) (by linarith)
  have hsub : 1 - (α + β) = 1 - α - β := by ring
  rw [hsub] at hslope
  linarith

/-! ## 4. Explicit `ε`-inequality and formal asymptotic corollary (Corollary 1.2) -/

/-- Explicit finite `ε`-threshold for the per-copy spectral lower bound `P_Z / m ≥ 3/2 - ε`. -/
theorem equilateral_perCopy_price_eps
    {ε m P_Z α β : ℝ}
    (hε : 0 < ε)
    (hη : α + β ≤ ε / (6 + ε))
    (hm : (6 + ε) * Real.logb 2 3 / (2 * ε) ≤ m)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3) :
    (3 / 2 : ℝ) - ε ≤ P_Z / m := by
  have h6ε : 0 < 6 + ε := by linarith
  have hη_lt : ε / (6 + ε) < 1 := (div_lt_one h6ε).mpr (by linarith)
  have hθ : α + β < 1 := lt_of_le_of_lt hη hη_lt
  have hpos : 0 < 1 - α - β := by linarith
  have hlog3 : 0 < Real.logb 2 3 := logb_two_three_pos
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hlower := equilateral_perCopy_price_lower hm_pos hθ h2
  have hterm1 : 3 * (α + β) / (1 - α - β) ≤ ε / 2 := by
    rw [div_le_iff₀ hpos]
    have hmul : (α + β) * (6 + ε) ≤ ε := (le_div_iff₀ h6ε).mp hη
    linarith
  have h1m : 6 / (6 + ε) ≤ 1 - α - β := by
    have : 1 - ε / (6 + ε) = 6 / (6 + ε) := by field_simp [h6ε.ne']; ring
    linarith
  have hprod : 3 * Real.logb 2 3 / ε ≤ m * (1 - α - β) := by
    have hmul : ((6 + ε) * Real.logb 2 3 / (2 * ε)) * (6 / (6 + ε)) ≤ m * (1 - α - β) :=
      mul_le_mul hm h1m (by positivity) hm_pos.le
    have hid : ((6 + ε) * Real.logb 2 3 / (2 * ε)) * (6 / (6 + ε)) = 3 * Real.logb 2 3 / ε := by
      field_simp [h6ε.ne', hε.ne']
      ring
    linarith
  have hterm2 : ((3 / 2 : ℝ) * Real.logb 2 3) / (m * (1 - α - β)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hm_pos hpos)]
    have hmul : (ε / 2) * (3 * Real.logb 2 3 / ε) ≤ (ε / 2) * (m * (1 - α - β)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    have hid : (ε / 2) * (3 * Real.logb 2 3 / ε) = (3 / 2 : ℝ) * Real.logb 2 3 := by
      field_simp [hε.ne']
    linarith
  linarith

/-- Explicit finite `ε`-threshold for the per-copy wire-length lower bound `W / m ≥ 3/2 - ε`.
No upper bound on `ε` is needed: `α + β ≤ ε / (9 + ε)` automatically implies `α + β < 1`,
and `m ≥ (9 + ε) log₂ 3 / (2 ε)` automatically implies `m > 0`. -/
theorem equilateral_perCopy_wire_eps
    {ε m P_Z W s α β : ℝ}
    (hε : 0 < ε)
    (hη : α + β ≤ ε / (9 + ε))
    (hs : Real.logb 2 s ≤ (2 * ε / 9) * m)
    (hm : (9 + ε) * Real.logb 2 3 / (2 * ε) ≤ m)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * Real.logb 2 s) :
    (3 / 2 : ℝ) - ε ≤ W / m := by
  have h9ε : 0 < 9 + ε := by linarith
  have hη_lt : ε / (9 + ε) < 1 := (div_lt_one h9ε).mpr (by linarith)
  have hθ : α + β < 1 := lt_of_le_of_lt hη hη_lt
  have hpos : 0 < 1 - α - β := by linarith
  have hlog3 : 0 < Real.logb 2 3 := logb_two_three_pos
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hlower := equilateral_perCopy_wire_lower hm_pos hθ h2 hagg
  have hterm1 : (3 / 2 : ℝ) * Real.logb 2 s / m ≤ ε / 3 := by
    rw [div_le_iff₀ hm_pos]
    linarith
  have hterm2 : 3 * (α + β) / (1 - α - β) ≤ ε / 3 := by
    rw [div_le_iff₀ hpos]
    have hmul : (α + β) * (9 + ε) ≤ ε := (le_div_iff₀ h9ε).mp hη
    linarith
  have h1m : 9 / (9 + ε) ≤ 1 - α - β := by
    have : 1 - ε / (9 + ε) = 9 / (9 + ε) := by field_simp [h9ε.ne']; ring
    linarith
  have hprod : 9 * Real.logb 2 3 / (2 * ε) ≤ m * (1 - α - β) := by
    have hmul : ((9 + ε) * Real.logb 2 3 / (2 * ε)) * (9 / (9 + ε)) ≤ m * (1 - α - β) :=
      mul_le_mul hm h1m (by positivity) hm_pos.le
    have hid : ((9 + ε) * Real.logb 2 3 / (2 * ε)) * (9 / (9 + ε)) =
        9 * Real.logb 2 3 / (2 * ε) := by
      field_simp [h9ε.ne', hε.ne']
    linarith
  have hterm3 : ((3 / 2 : ℝ) * Real.logb 2 3) / (m * (1 - α - β)) ≤ ε / 3 := by
    rw [div_le_iff₀ (mul_pos hm_pos hpos)]
    have hmul : (ε / 3) * (9 * Real.logb 2 3 / (2 * ε)) ≤ (ε / 3) * (m * (1 - α - β)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    have hid : (ε / 3) * (9 * Real.logb 2 3 / (2 * ε)) = (3 / 2 : ℝ) * Real.logb 2 3 := by
      field_simp [hε.ne']
      ring
    linarith
  linarith

/-- Total wire-length form of `equilateral_perCopy_wire_eps`: `W ≥ (3/2 - ε) * m`. -/
theorem equilateral_wire_eps
    {ε m P_Z W s α β : ℝ}
    (hε : 0 < ε)
    (hη : α + β ≤ ε / (9 + ε))
    (hs : Real.logb 2 s ≤ (2 * ε / 9) * m)
    (hm : (9 + ε) * Real.logb 2 3 / (2 * ε) ≤ m)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * Real.logb 2 s) :
    ((3 / 2 : ℝ) - ε) * m ≤ W := by
  have hlog3 : 0 < Real.logb 2 3 := logb_two_three_pos
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  exact (le_div_iff₀ hm_pos).mp (equilateral_perCopy_wire_eps hε hη hs hm h2 hagg)

/-- Formal asymptotic spectral lower bound per copy (Corollary 1.2, first assertion):
if `α n → 0` and `β n → 0`, then for every `ε > 0`, eventually `P_Z n / n ≥ 3 / 2 - ε`. -/
theorem equilateral_asymptotic_price_lower
    {P_Z α β : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0))
    (hβ : Tendsto β atTop (𝓝 0))
    (h2 : ∀ᶠ n : ℕ in atTop, α n + β n < 1 →
      (1 - α n - β n) * ((3 / 2 : ℝ) * (n : ℝ) - P_Z n) ≤
        3 * (n : ℝ) * (α n + β n) + (3 / 2 : ℝ) * Real.logb 2 3) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (3 / 2 : ℝ) - ε ≤ P_Z n / (n : ℝ) := by
  intro ε hε
  have hsum : Tendsto (fun n => α n + β n) atTop (𝓝 0) := by
    simpa using hα.add hβ
  have hδ_pos : 0 < ε / (6 + ε) := by positivity
  have hη : ∀ᶠ n : ℕ in atTop, α n + β n ≤ ε / (6 + ε) :=
    (hsum.eventually (Iio_mem_nhds hδ_pos)).mono fun _ hn => hn.le
  have hm : ∀ᶠ n : ℕ in atTop, (6 + ε) * Real.logb 2 3 / (2 * ε) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hη, hm, h2] with n hn_η hn_m hn_2
  have hη_lt : α n + β n < 1 := lt_of_le_of_lt hn_η ((div_lt_one (by linarith)).mpr (by linarith))
  exact equilateral_perCopy_price_eps hε hn_η hn_m (hn_2 hη_lt)

/-- Formal asymptotic wire-length lower bound per copy (Corollary 1.2, second assertion):
if `α n → 0`, `β n → 0`, and `log₂ (s n) = o(n)` (upper-bounded by `δ n` for every `δ > 0`),
then for every `ε > 0`, eventually `W n / n ≥ 3 / 2 - ε` and `W n ≥ (3 / 2 - ε) * n`. -/
theorem equilateral_asymptotic_wire_lower
    {P_Z W s α β : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0))
    (hβ : Tendsto β atTop (𝓝 0))
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Real.logb 2 (s n) ≤ δ * (n : ℝ))
    (h2 : ∀ᶠ n : ℕ in atTop, α n + β n < 1 →
      (1 - α n - β n) * ((3 / 2 : ℝ) * (n : ℝ) - P_Z n) ≤
        3 * (n : ℝ) * (α n + β n) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : ∀ᶠ n : ℕ in atTop, P_Z n ≤ W n + (3 / 2 : ℝ) * Real.logb 2 (s n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (3 / 2 : ℝ) - ε ≤ W n / (n : ℝ) ∧ ((3 / 2 : ℝ) - ε) * (n : ℝ) ≤ W n := by
  intro ε hε
  have hsum : Tendsto (fun n => α n + β n) atTop (𝓝 0) := by
    simpa using hα.add hβ
  have hη : ∀ᶠ n : ℕ in atTop, α n + β n ≤ ε / (9 + ε) :=
    (hsum.eventually (Iio_mem_nhds (by positivity))).mono fun _ hn => hn.le
  have hs' : ∀ᶠ n : ℕ in atTop, Real.logb 2 (s n) ≤ (2 * ε / 9) * (n : ℝ) :=
    hs (2 * ε / 9) (by positivity)
  have hm : ∀ᶠ n : ℕ in atTop, (9 + ε) * Real.logb 2 3 / (2 * ε) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hη, hs', hm, h2, hagg] with n hn_η hn_s hn_m hn_2 hn_agg
  have hη_lt : α n + β n < 1 := lt_of_le_of_lt hn_η ((div_lt_one (by linarith)).mpr (by linarith))
  have h2n := hn_2 hη_lt
  exact ⟨equilateral_perCopy_wire_eps hε hn_η hn_s hn_m h2n hn_agg,
         equilateral_wire_eps hε hn_η hn_s hn_m h2n hn_agg⟩

/-- Manuscript parameter convergence: if `ρ n = ‖L_n‖_F / ‖Y‖_F^n → 0`, then
`α n = log₂(1 + 3 ρ n) → 0`. -/
lemma tendsto_alpha_zero {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => Real.logb 2 (1 + 3 * ρ n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1 + 3 * ρ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hρ)
  have hlog : Tendsto (fun n => Real.log (1 + 3 * ρ n)) atTop (𝓝 0) := by
    simpa [Real.log_one] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
  simpa [Real.logb] using hlog.div_const (Real.log 2)

/-- Manuscript parameter convergence: if `b n / q n → 0` with `q n ≠ 0` eventually, then
`β n = b n / (b n + q n) → 0`. -/
lemma tendsto_beta_zero {b q : ℕ → ℝ}
    (hq : ∀ᶠ n : ℕ in atTop, q n ≠ 0)
    (hbq : Tendsto (fun n => b n / q n) atTop (𝓝 0)) :
    Tendsto (fun n => b n / (b n + q n)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n => b n / q n + 1) atTop (𝓝 1) := by
    simpa using hbq.add tendsto_const_nhds
  have hdiv : Tendsto (fun n => (b n / q n) / (b n / q n + 1)) atTop (𝓝 0) := by
    simpa using hbq.div hden (by norm_num : (1 : ℝ) ≠ 0)
  refine hdiv.congr' ?_
  filter_upwards [hq] with n hqn
  field_simp [hqn]

/-- Corollary 1.2 stated directly in terms of the manuscript's raw parameters `b_n / q_n → 0`,
`ρ_n = ‖L_n‖_F / ‖Y‖_F^n → 0`, and `log₂(s_n) / n → 0`. -/
theorem equilateral_cor12_raw
    {P_Z W s b q ρ : ℕ → ℝ}
    (hq : ∀ᶠ n : ℕ in atTop, q n ≠ 0)
    (hbq : Tendsto (fun n => b n / q n) atTop (𝓝 0))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hs : Tendsto (fun n => Real.logb 2 (s n) / (n : ℝ)) atTop (𝓝 0))
    (h2 : ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (1 + 3 * ρ n) + b n / (b n + q n) < 1 →
      (1 - Real.logb 2 (1 + 3 * ρ n) - b n / (b n + q n)) * ((3 / 2 : ℝ) * (n : ℝ) - P_Z n) ≤
        3 * (n : ℝ) * (Real.logb 2 (1 + 3 * ρ n) + b n / (b n + q n)) +
          (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : ∀ᶠ n : ℕ in atTop, P_Z n ≤ W n + (3 / 2 : ℝ) * Real.logb 2 (s n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (3 / 2 : ℝ) - ε ≤ W n / (n : ℝ) ∧ ((3 / 2 : ℝ) - ε) * (n : ℝ) ≤ W n := by
  have hs' : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Real.logb 2 (s n) ≤ δ * (n : ℝ) := by
    intro δ hδ
    have hlt := hs.eventually (Iio_mem_nhds hδ)
    have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 0)
    filter_upwards [hlt, hpos] with n hlt_n hpos_n
    exact (div_le_iff₀ hpos_n).mp hlt_n.le
  exact equilateral_asymptotic_wire_lower (tendsto_alpha_zero hρ) (tendsto_beta_zero hq hbq)
    hs' h2 hagg

/-! ## 5. Strengthened Theorem 8.1 (`modular:thm:modular-hyper`) & upper-budget variants -/

/-- Ternary Shannon entropy in bits `h(p₁, p₂, p₃) = -∑ pᵢ log₂ pᵢ` (with `0 log₂ 0 = 0`,
matching Mathlib's `Real.log 0 = 0`). -/
def ternaryEntropy (p₁ p₂ p₃ : ℝ) : ℝ :=
  -(p₁ * Real.logb 2 p₁ + p₂ * Real.logb 2 p₂ + p₃ * Real.logb 2 p₃)

@[simp]
lemma ternaryEntropy_one_zero_zero : ternaryEntropy 1 0 0 = 0 := by
  simp [ternaryEntropy]

private lemma neg_mul_log_le_third {p : ℝ} (hp : 0 ≤ p) :
    -(p * Real.log p) ≤ p * Real.log 3 + 1 / 3 - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  · have h1 : Real.log (1 / (3 * p)) ≤ 1 / (3 * p) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (1 / (3 * p)) = -(Real.log 3 + Real.log p) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp'.ne']
    have h3 : p * (-(Real.log 3 + Real.log p)) ≤ p * (1 / (3 * p) - 1) := by
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hp'.le
    have h4 : p * (1 / (3 * p) - 1) = 1 / 3 - p := by
      field_simp [hp'.ne']
    linarith

/-- Elementary upper bound `h(p₁, p₂, p₃) ≤ log₂ 3` on the 2-simplex. -/
theorem ternaryEntropy_le_logb_three {p₁ p₂ p₃ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hsum : p₁ + p₂ + p₃ = 1) :
    ternaryEntropy p₁ p₂ p₃ ≤ Real.logb 2 3 := by
  have h1 := neg_mul_log_le_third hp₁
  have h2 := neg_mul_log_le_third hp₂
  have h3 := neg_mul_log_le_third hp₃
  have hnat : -(p₁ * Real.log p₁ + p₂ * Real.log p₂ + p₃ * Real.log p₃) ≤ Real.log 3 := by
    have : -(p₁ * Real.log p₁ + p₂ * Real.log p₂ + p₃ * Real.log p₃) ≤
        (p₁ + p₂ + p₃) * Real.log 3 + 1 - (p₁ + p₂ + p₃) := by linarith
    rw [hsum] at this
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew : ternaryEntropy p₁ p₂ p₃ =
      (-(p₁ * Real.log p₁ + p₂ * Real.log p₂ + p₃ * Real.log p₃)) / Real.log 2 := by
    unfold ternaryEntropy
    simp only [Real.logb]
    ring
  rw [hrew, Real.logb]
  exact div_le_div_of_nonneg_right hnat hlog2.le

/-- Exact finite wire-length lower bound conditional on strengthened Theorem 8.1
(`modular:thm:modular-hyper`) with separate error excesses `K_L, K_G` and entropy `H_ent`. -/
theorem thm81_wire_lower
    {P_Y P_Z W Δ s α β K_L K_G H_ent : ℝ}
    (hθ : α + β < 1)
    (h81 : (1 - α - β) * (P_Y - P_Z) ≤ α * K_L + β * K_G + Δ * H_ent)
    (hagg : P_Z ≤ W + Δ * Real.logb 2 s) :
    P_Y - Δ * Real.logb 2 s -
      (α * K_L + β * K_G + Δ * H_ent) / (1 - α - β) ≤ W := by
  have hpos : 0 < 1 - α - β := by linarith
  have hdiv : P_Y - P_Z ≤ (α * K_L + β * K_G + Δ * H_ent) / (1 - α - β) :=
    (le_div_iff₀' hpos).mpr h81
  linarith

/-- Theorem 8.1 with `K_L, K_G ≤ diam * logD` and `ternaryEntropy` implies Theorem 1.1. -/
theorem twoError_of_thm81
    {P_Y P_Z diam logD Δ α β K_L K_G : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hθ : α + β < 1) (hΔ : 0 ≤ Δ)
    (hKL : K_L ≤ diam * logD) (hKG : K_G ≤ diam * logD)
    (h81 : (1 - α - β) * (P_Y - P_Z) ≤
      α * K_L + β * K_G + Δ * ternaryEntropy (1 - α - β) α β) :
    (1 - α - β) * (P_Y - P_Z) ≤ (α + β) * diam * logD + Δ * Real.logb 2 3 := by
  have hent : ternaryEntropy (1 - α - β) α β ≤ Real.logb 2 3 :=
    ternaryEntropy_le_logb_three (by linarith) hα hβ (by ring)
  have hL : α * K_L ≤ α * (diam * logD) := mul_le_mul_of_nonneg_left hKL hα
  have hG : β * K_G ≤ β * (diam * logD) := mul_le_mul_of_nonneg_left hKG hβ
  have hE : Δ * ternaryEntropy (1 - α - β) α β ≤ Δ * Real.logb 2 3 :=
    mul_le_mul_of_nonneg_left hent hΔ
  linarith

/-- Leading linear slope in `m` under separate per-copy upper budgets `K_L ≤ cL * m` and
`K_G ≤ cG * m` on the unit equilateral triangle (`w = (3/2) m`). -/
def budgetSlope (cL cG α β : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * (1 - α - β) - (cL * α + cG * β)) / (1 - α - β)

/-- Exact finite lower bound from Theorem 8.1 under linear excess budgets `K_L ≤ cL * m` and
`K_G ≤ cG * m` on the unit equilateral triangle. -/
theorem equilateral_thm81_budget_lower
    {m P_Z W s α β K_L K_G cL cG H_ent : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hθ : α + β < 1)
    (hKL : K_L ≤ cL * m) (hKG : K_G ≤ cG * m)
    (h81 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      α * K_L + β * K_G + (3 / 2 : ℝ) * H_ent)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * Real.logb 2 s) :
    budgetSlope cL cG α β * m - (3 / 2 : ℝ) * Real.logb 2 s -
      ((3 / 2 : ℝ) * H_ent) / (1 - α - β) ≤ W := by
  have h81' : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      α * (cL * m) + β * (cG * m) + (3 / 2 : ℝ) * H_ent := by
    have hL : α * K_L ≤ α * (cL * m) := mul_le_mul_of_nonneg_left hKL hα
    have hG : β * K_G ≤ β * (cG * m) := mul_le_mul_of_nonneg_left hKG hβ
    linarith
  have hW := thm81_wire_lower hθ h81' hagg
  have hne : 1 - α - β ≠ 0 := by linarith
  have hid :
      budgetSlope cL cG α β * m - (3 / 2 : ℝ) * Real.logb 2 s -
        ((3 / 2 : ℝ) * H_ent) / (1 - α - β) =
      (3 / 2 : ℝ) * m - (3 / 2 : ℝ) * Real.logb 2 s -
        (α * (cL * m) + β * (cG * m) + (3 / 2 : ℝ) * H_ent) / (1 - α - β) := by
    unfold budgetSlope
    field_simp [hne]
    ring
  linarith

/-- Positivity characterization for the general Theorem 8.1 upper-budget slope. -/
theorem budgetSlope_pos_iff {cL cG α β : ℝ} (hθ : α + β < 1) :
    0 < budgetSlope cL cG α β ↔ (3 / 2 + cL) * α + (3 / 2 + cG) * β < 3 / 2 := by
  unfold budgetSlope
  have hpos : 0 < 1 - α - β := by linarith
  rw [div_pos_iff_of_pos_right hpos]
  constructor <;> intro h <;> linarith

/-- Positivity characterization for a common per-copy excess budget `K_L, K_G ≤ c * m`. -/
theorem commonBudgetSlope_pos_iff {c α β : ℝ} (hc : -(3 / 2 : ℝ) < c) (hθ : α + β < 1) :
    0 < budgetSlope c c α β ↔ α + β < 3 / (3 + 2 * c) := by
  rw [budgetSlope_pos_iff hθ]
  have hden : 0 < 3 + 2 * c := by linarith
  rw [lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Under Theorem 8.1 with vertex-center geometric excess `K_L, K_G ≤ (1/2) m`
(`∑_{x ∈ S} ‖x - o‖ = 2`), the leading slope is positive iff `α + β < 3 / 4`. -/
theorem equilateral_thm81_vertex_slope_pos_iff {α β : ℝ} (hθ : α + β < 1) :
    0 < budgetSlope (1 / 2) (1 / 2) α β ↔ α + β < 3 / 4 := by
  have h := commonBudgetSlope_pos_iff (c := (1 / 2 : ℝ)) (by norm_num) hθ
  norm_num at h
  exact h

/-- Under Theorem 8.1 with the optimal Fermat/centroid geometric excess
`χ = (√3 - 3/2) m` (`∑_{x ∈ S} ‖x - o‖ = 3 / √3 = √3` on the unit equilateral triangle),
the leading slope is positive iff `α + β < √3 / 2`. -/
theorem equilateral_thm81_fermat_slope_pos_iff {α β : ℝ} (hθ : α + β < 1) :
    0 < budgetSlope (Real.sqrt 3 - 3 / 2) (Real.sqrt 3 - 3 / 2) α β ↔
      α + β < Real.sqrt 3 / 2 := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc : -(3 / 2 : ℝ) < Real.sqrt 3 - 3 / 2 := by linarith
  rw [commonBudgetSlope_pos_iff hc hθ]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have heq : (3 : ℝ) / (3 + 2 * (Real.sqrt 3 - 3 / 2)) = Real.sqrt 3 / 2 := by
    have hden : (3 : ℝ) + 2 * (Real.sqrt 3 - 3 / 2) = 2 * Real.sqrt 3 := by ring
    rw [hden]
    field_simp [hsqrt_pos.ne']
    linarith
  rw [heq]

/-- Zero-error specialization of Theorem 8.1 (`α = β = 0`, e.g. integral congruence mod 2
with `L = 0`): `ternaryEntropy 1 0 0 = 0`, giving exact `P_Z ≥ (3/2) m` with no `log₂ 3` loss. -/
theorem equilateral_thm81_zero_errors
    {m P_Z W s K_L K_G : ℝ}
    (h81 : (1 - (0 : ℝ) - 0) * ((3 / 2 : ℝ) * m - P_Z) ≤
      0 * K_L + 0 * K_G + (3 / 2 : ℝ) * ternaryEntropy (1 - 0 - 0) 0 0)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * Real.logb 2 s) :
    (3 / 2 : ℝ) * m ≤ P_Z ∧ (3 / 2 : ℝ) * m - (3 / 2 : ℝ) * Real.logb 2 s ≤ W := by
  have hPZ : (3 / 2 : ℝ) * m ≤ P_Z := by
    simp only [sub_zero, one_mul, zero_mul, add_zero, ternaryEntropy_one_zero_zero, mul_zero] at h81
    linarith
  exact ⟨hPZ, by linarith⟩

/-- Exact finite lower bound under a `ShortSupply` log-cardinality budget `P_Z ≤ W + (3/2) r`
(for `s ≤ 2^r`). -/
theorem equilateral_shortSupply_lower
    {m P_Z W r α β : ℝ}
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hagg : P_Z ≤ W + (3 / 2 : ℝ) * r) :
    (3 / 2 : ℝ) * m - (3 / 2 : ℝ) * r -
      (3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β) ≤ W := by
  have h2' : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      (α + β) * equilateralDiam * (3 * m) + equilateralHalfPerim * Real.logb 2 3 := by
    simpa [equilateralDiam, equilateralHalfPerim, mul_comm, mul_left_comm, mul_assoc] using h2
  have hPZ := twoError_price_lower hθ h2'
  simp only [equilateralDiam, equilateralHalfPerim, mul_one] at hPZ
  have hcomm : (α + β) * (3 * m) = 3 * m * (α + β) := by ring
  rw [hcomm] at hPZ
  linarith

/-- Exact finite lower bound under an exponential/Kraft upper budget `P_Z ≤ B`
(e.g. from `price_aggregation_kraft_budget` with `∑ i ∈ I, 2^(W i / (3/2)) ≤ 2^(B / (3/2))`). -/
theorem equilateral_kraft_lower
    {m P_Z B α β : ℝ}
    (hθ : α + β < 1)
    (h2 : (1 - α - β) * ((3 / 2 : ℝ) * m - P_Z) ≤
      3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3)
    (hB : P_Z ≤ B) :
    (3 / 2 : ℝ) * m - (3 * m * (α + β) + (3 / 2 : ℝ) * Real.logb 2 3) / (1 - α - β) ≤ B := by
  have h := equilateral_shortSupply_lower (r := 0) hθ h2 (by linarith)
  linarith

/-- Finite obstruction connecting Theorem 8.1 to the `Robust/Spec.lean` upper-budget regime:
with `β = u / (u + v)`, divisible excess budget `K_G ≤ h * n`, norm-error excess budget
`K_L ≤ cL * n`, and gap `u * h < v * g`, no approximation can achieve `P_Z ≤ (w - g) * n`
once `α * (g + cL) + Δ * H_ent / n < (v * g - u * h) / (u + v)`. -/
theorem thm81_spec_gap_finite
    {u v : ℕ} {n P_Z w g h cL Δ α H_ent : ℝ}
    (hv : 0 < v) (hn : 0 < n)
    (hθ : α + (u : ℝ) / ((u : ℝ) + (v : ℝ)) < 1)
    (h81 : (1 - α - (u : ℝ) / ((u : ℝ) + (v : ℝ))) * (w * n - P_Z) ≤
      α * (cL * n) + ((u : ℝ) / ((u : ℝ) + (v : ℝ))) * (h * n) + Δ * H_ent)
    (hsmall : α * (g + cL) + Δ * H_ent / n <
      ((v : ℝ) * g - (u : ℝ) * h) / ((u : ℝ) + (v : ℝ))) :
    ¬ P_Z ≤ (w - g) * n := by
  intro hZ
  have huv : (0 : ℝ) < (u : ℝ) + (v : ℝ) := by positivity
  have hpos : 0 < 1 - α - (u : ℝ) / ((u : ℝ) + (v : ℝ)) := by linarith
  have hdiff : g * n ≤ w * n - P_Z := by linarith
  have hmul : (1 - α - (u : ℝ) / ((u : ℝ) + (v : ℝ))) * (g * n) ≤
      α * (cL * n) + ((u : ℝ) / ((u : ℝ) + (v : ℝ))) * (h * n) + Δ * H_ent :=
    (mul_le_mul_of_nonneg_left hdiff hpos.le).trans h81
  have hdiv : (1 - α - (u : ℝ) / ((u : ℝ) + (v : ℝ))) * g ≤
      α * cL + ((u : ℝ) / ((u : ℝ) + (v : ℝ))) * h + Δ * H_ent / n := by
    have h' := div_le_div_of_nonneg_right hmul hn.le
    have hL : (1 - α - (u : ℝ) / ((u : ℝ) + (v : ℝ))) * (g * n) / n =
        (1 - α - (u : ℝ) / ((u : ℝ) + (v : ℝ))) * g := by
      field_simp [hn.ne']
    have hR : (α * (cL * n) + ((u : ℝ) / ((u : ℝ) + (v : ℝ))) * (h * n) + Δ * H_ent) / n =
        α * cL + ((u : ℝ) / ((u : ℝ) + (v : ℝ))) * h + Δ * H_ent / n := by
      field_simp [hn.ne']
    linarith
  have hgap_eq :
      (1 - (u : ℝ) / ((u : ℝ) + (v : ℝ))) * g - ((u : ℝ) / ((u : ℝ) + (v : ℝ))) * h =
      ((v : ℝ) * g - (u : ℝ) * h) / ((u : ℝ) + (v : ℝ)) := by
    field_simp [huv.ne']
    ring
  linarith

/-- Asymptotic obstruction from Theorem 8.1 under the `Robust/Spec.lean` gap `u * h < v * g`:
if `α n → 0` and `H_ent n ≤ log₂ 3`, then eventually `¬ P_Z n ≤ (w - g) * n`. -/
theorem thm81_spec_gap_asymptotic
    {u v : ℕ} {w g h cL Δ : ℝ} {P_Z α H_ent : ℕ → ℝ}
    (hv : 0 < v) (hΔ : 0 ≤ Δ)
    (hgap : (u : ℝ) * h < (v : ℝ) * g)
    (hα : Tendsto α atTop (𝓝 0))
    (hH : ∀ᶠ n : ℕ in atTop, H_ent n ≤ Real.logb 2 3)
    (h81 : ∀ᶠ n : ℕ in atTop,
      α n + (u : ℝ) / ((u : ℝ) + (v : ℝ)) < 1 →
      (1 - α n - (u : ℝ) / ((u : ℝ) + (v : ℝ))) * (w * (n : ℝ) - P_Z n) ≤
        α n * (cL * (n : ℝ)) + ((u : ℝ) / ((u : ℝ) + (v : ℝ))) * (h * (n : ℝ)) +
          Δ * H_ent n) :
    ∀ᶠ n : ℕ in atTop, ¬ P_Z n ≤ (w - g) * (n : ℝ) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have huv : (0 : ℝ) < (u : ℝ) + (v : ℝ) := by positivity
  let γ : ℝ := ((v : ℝ) * g - (u : ℝ) * h) / ((u : ℝ) + (v : ℝ))
  have hγ : 0 < γ := div_pos (by linarith) huv
  have hβ_lt : (u : ℝ) / ((u : ℝ) + (v : ℝ)) < 1 :=
    (div_lt_one huv).mpr (by linarith)
  have hθ_ev : ∀ᶠ n : ℕ in atTop, α n + (u : ℝ) / ((u : ℝ) + (v : ℝ)) < 1 := by
    have h1 : Tendsto (fun n => α n + (u : ℝ) / ((u : ℝ) + (v : ℝ))) atTop
        (𝓝 ((u : ℝ) / ((u : ℝ) + (v : ℝ)))) := by
      simpa using hα.add tendsto_const_nhds
    exact h1.eventually (Iio_mem_nhds hβ_lt)
  have hterm1 : Tendsto (fun n => α n * (g + cL)) atTop (𝓝 0) := by
    simpa using hα.mul tendsto_const_nhds
  have hterm2 : Tendsto (fun n : ℕ => Δ * Real.logb 2 3 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ => α n * (g + cL) + Δ * Real.logb 2 3 / (n : ℝ)) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      α n * (g + cL) + Δ * Real.logb 2 3 / (n : ℝ) < γ :=
    hsum.eventually (Iio_mem_nhds hγ)
  have hpos_ev : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 0)
  filter_upwards [hθ_ev, hH, h81, hsmall_ev, hpos_ev] with n hθn hHn h81n hsn hpn
  have hHmul : Δ * H_ent n / (n : ℝ) ≤ Δ * Real.logb 2 3 / (n : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHn hΔ) hpn.le
  exact thm81_spec_gap_finite hv hpn hθn (h81n hθn) (by linarith)

end Arithmetic.Wire

/-! ## Axiom audit -/

#print axioms Arithmetic.Wire.price_aggregation_weighted
#print axioms Arithmetic.Wire.price_aggregation_kraft_budget
#print axioms Arithmetic.Wire.price_aggregation_uniform
#print axioms Arithmetic.Wire.price_aggregation_shortSupply
#print axioms Arithmetic.Wire.equilateral_wire_lower
#print axioms Arithmetic.Wire.equilateral_wire_lower_nat
#print axioms Arithmetic.Wire.equilateralSlope_pos_iff
#print axioms Arithmetic.Wire.equilateral_wire_lower_slope
#print axioms Arithmetic.Wire.equilateral_perCopy_price_lower
#print axioms Arithmetic.Wire.equilateral_perCopy_wire_lower
#print axioms Arithmetic.Wire.equilateral_perCopy_wire_lower_slope
#print axioms Arithmetic.Wire.equilateral_perCopy_price_eps
#print axioms Arithmetic.Wire.equilateral_perCopy_wire_eps
#print axioms Arithmetic.Wire.equilateral_wire_eps
#print axioms Arithmetic.Wire.equilateral_asymptotic_price_lower
#print axioms Arithmetic.Wire.equilateral_asymptotic_wire_lower
#print axioms Arithmetic.Wire.equilateral_cor12_raw
#print axioms Arithmetic.Wire.ternaryEntropy_le_logb_three
#print axioms Arithmetic.Wire.thm81_wire_lower
#print axioms Arithmetic.Wire.twoError_of_thm81
#print axioms Arithmetic.Wire.equilateral_thm81_budget_lower
#print axioms Arithmetic.Wire.budgetSlope_pos_iff
#print axioms Arithmetic.Wire.commonBudgetSlope_pos_iff
#print axioms Arithmetic.Wire.equilateral_thm81_vertex_slope_pos_iff
#print axioms Arithmetic.Wire.equilateral_thm81_fermat_slope_pos_iff
#print axioms Arithmetic.Wire.equilateral_thm81_zero_errors
#print axioms Arithmetic.Wire.equilateral_shortSupply_lower
#print axioms Arithmetic.Wire.equilateral_kraft_lower
#print axioms Arithmetic.Wire.thm81_spec_gap_finite
#print axioms Arithmetic.Wire.thm81_spec_gap_asymptotic
