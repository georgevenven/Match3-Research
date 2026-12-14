import Mathlib.NumberTheory.Divisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Integer Graph Bound for Fractional-Linear Relations

Formalizes the integer rigidity and signed-divisor bound in section (6) of
`sprint/curvature.md`:

1. **Signed divisor identity**: if `(γ * j + δ) * w = α * j + β` over `ℤ`, then
   `(γ * j + δ) * (γ * w - α) = γ * β - α * δ`, so `(γ * j + δ).natAbs` divides
   `(γ * β - α * δ).natAbs`.
2. **Finite integer graph bound**: for `γ ≠ 0`, `D = γ * β - α * δ ≠ 0`, any finite
   `S : Finset ℤ`, and `z : ℤ → ℤ` satisfying `(γ * j + δ) * z j = α * j + β` for all
   `j ∈ S`, the sign-and-magnitude map `j ↦ (decide (0 ≤ γ * j + δ), (γ * j + δ).natAbs)`
   injects `S` into `Bool × Nat.divisors D.natAbs`, yielding
   `S.card ≤ 2 * (Nat.divisors D.natAbs).card`.
3. **Nonzero discriminant from three hits**: if `γ ≠ 0` and three hits have pairwise
   distinct abscissas and pairwise distinct ordinates, then `γ * β - α * δ ≠ 0`.
4. **Cramer extraction from the `4 × 4` determinant `[1, j, z, j * z]`**: expanding the
   `4 × 4` determinant along its fourth row extracts integer coefficients `α, β, γ, δ`
   from the signed `3 × 3` minors of three anchor hits, with
   `γ = (j₁ - j₀) * (z₂ - z₀) - (j₂ - j₀) * (z₁ - z₀)` (nonzero iff non-collinear) and
   exact discriminant
   `γ * β - α * δ = -((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) * (z₁ - z₀) * (z₂ - z₀) * (z₂ - z₁))`.
-/

namespace MobiusDivisors

/-! ### Signed divisor identity and finite integer graph bound -/

/-- Signed divisor identity `(6)` of `sprint/curvature.md`:
every integer hit `(j, w)` of `(γ * j + δ) * w = α * j + β` factors the discriminant
`D = γ * β - α * δ` as `(γ * j + δ) * (γ * w - α) = D`. -/
theorem signed_divisor_identity (α β γ δ j w : ℤ)
    (h : (γ * j + δ) * w = α * j + β) :
    (γ * j + δ) * (γ * w - α) = γ * β - α * δ := by
  calc
    (γ * j + δ) * (γ * w - α) = γ * ((γ * j + δ) * w) - α * (γ * j + δ) := by ring
    _ = γ * (α * j + β) - α * (γ * j + δ) := by rw [h]
    _ = γ * β - α * δ := by ring

/-- Divisibility of the discriminant magnitude by `(γ * j + δ).natAbs`. -/
theorem natAbs_dvd_discriminant (α β γ δ j w : ℤ)
    (h : (γ * j + δ) * w = α * j + β) :
    (γ * j + δ).natAbs ∣ (γ * β - α * δ).natAbs := by
  refine ⟨(γ * w - α).natAbs, ?_⟩
  rw [← Int.natAbs_mul, signed_divisor_identity α β γ δ j w h]

/-- Membership of `(γ * j + δ).natAbs` in `Nat.divisors (γ * β - α * δ).natAbs`
whenever `γ * β - α * δ ≠ 0`. -/
theorem natAbs_mem_divisors {α β γ δ j w : ℤ}
    (hD : γ * β - α * δ ≠ 0) (h : (γ * j + δ) * w = α * j + β) :
    (γ * j + δ).natAbs ∈ Nat.divisors (γ * β - α * δ).natAbs :=
  Nat.mem_divisors.mpr ⟨natAbs_dvd_discriminant α β γ δ j w h, Int.natAbs_ne_zero.mpr hD⟩

/-- Sign-and-magnitude encoding of the affine denominator `γ * j + δ`. -/
def signAbs (γ δ j : ℤ) : Bool × ℕ :=
  (decide (0 ≤ γ * j + δ), (γ * j + δ).natAbs)

/-- When `γ ≠ 0`, distinct integers `j` yield distinct signed denominators `γ * j + δ`,
so `signAbs γ δ` is injective. -/
theorem signAbs_injective {γ δ : ℤ} (hγ : γ ≠ 0) :
    Function.Injective (signAbs γ δ) := by
  intro j₁ j₂ h
  have hsign : decide (0 ≤ γ * j₁ + δ) = decide (0 ≤ γ * j₂ + δ) := congrArg Prod.fst h
  have habs : (γ * j₁ + δ).natAbs = (γ * j₂ + δ).natAbs := congrArg Prod.snd h
  have hiff : 0 ≤ γ * j₁ + δ ↔ 0 ≤ γ * j₂ + δ := by
    simpa [decide_eq_decide] using hsign
  have heq : γ * j₁ + δ = γ * j₂ + δ := by
    rcases Int.natAbs_eq_natAbs_iff.mp habs with hpos | hneg
    · exact hpos
    · by_cases h1 : 0 ≤ γ * j₁ + δ
      · have h2 : 0 ≤ γ * j₂ + δ := hiff.mp h1
        linarith
      · have h2 : ¬ (0 ≤ γ * j₂ + δ) := fun h2 => h1 (hiff.mpr h2)
        linarith
  exact mul_left_cancel₀ hγ (by linarith)

/-- Main finite integer graph bound:
if `γ ≠ 0`, `D = γ * β - α * δ ≠ 0`, and every `j ∈ S` satisfies
`(γ * j + δ) * z j = α * j + β`, then `S.card ≤ 2 * (Nat.divisors D.natAbs).card`. -/
theorem card_le_two_mul_divisors {α β γ δ : ℤ} (hγ : γ ≠ 0)
    (hD : γ * β - α * δ ≠ 0) (S : Finset ℤ) (z : ℤ → ℤ)
    (h : ∀ j ∈ S, (γ * j + δ) * z j = α * j + β) :
    S.card ≤ 2 * (Nat.divisors (γ * β - α * δ).natAbs).card := by
  have hsub :
      S.image (signAbs γ δ) ⊆
        (Finset.univ : Finset Bool) ×ˢ Nat.divisors (γ * β - α * δ).natAbs := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hjS, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, natAbs_mem_divisors hD (h j hjS)⟩
  calc
    S.card = (S.image (signAbs γ δ)).card :=
      (Finset.card_image_of_injective S (signAbs_injective hγ)).symm
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ Nat.divisors (γ * β - α * δ).natAbs).card :=
      Finset.card_le_card hsub
    _ = 2 * (Nat.divisors (γ * β - α * δ).natAbs).card := by
      simp [Finset.card_product]

/-! ### Nonzero discriminant from three distinct hits with distinct ordinates -/

/-- If `γ ≠ 0` and three hits `(j₀, z₀), (j₁, z₁), (j₂, z₂)` have pairwise distinct
abscissas and pairwise distinct ordinates, then `γ * β - α * δ ≠ 0`. -/
theorem discriminant_ne_zero_of_three_hits {α β γ δ : ℤ} (hγ : γ ≠ 0)
    {j₀ j₁ j₂ z₀ z₁ z₂ : ℤ}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z₀ ≠ z₁) (hz₀₂ : z₀ ≠ z₂) (hz₁₂ : z₁ ≠ z₂)
    (h₀ : (γ * j₀ + δ) * z₀ = α * j₀ + β)
    (h₁ : (γ * j₁ + δ) * z₁ = α * j₁ + β)
    (h₂ : (γ * j₂ + δ) * z₂ = α * j₂ + β) :
    γ * β - α * δ ≠ 0 := by
  intro hD
  have e₀ : (γ * j₀ + δ) * (γ * z₀ - α) = 0 := by
    rw [signed_divisor_identity α β γ δ j₀ z₀ h₀, hD]
  have e₁ : (γ * j₁ + δ) * (γ * z₁ - α) = 0 := by
    rw [signed_divisor_identity α β γ δ j₁ z₁ h₁, hD]
  have e₂ : (γ * j₂ + δ) * (γ * z₂ - α) = 0 := by
    rw [signed_divisor_identity α β γ δ j₂ z₂ h₂, hD]
  have inj_j : ∀ a b : ℤ, γ * a + δ = 0 → γ * b + δ = 0 → a = b := fun a b ha hb =>
    mul_left_cancel₀ hγ (by linarith)
  have inj_z : ∀ a b : ℤ, γ * a - α = 0 → γ * b - α = 0 → a = b := fun a b ha hb =>
    mul_left_cancel₀ hγ (by linarith)
  rcases mul_eq_zero.mp e₀ with h₀j | h₀z
  · rcases mul_eq_zero.mp e₁ with h₁j | h₁z
    · exact hj₀₁ (inj_j j₀ j₁ h₀j h₁j)
    · rcases mul_eq_zero.mp e₂ with h₂j | h₂z
      · exact hj₀₂ (inj_j j₀ j₂ h₀j h₂j)
      · exact hz₁₂ (inj_z z₁ z₂ h₁z h₂z)
  · rcases mul_eq_zero.mp e₁ with h₁j | h₁z
    · rcases mul_eq_zero.mp e₂ with h₂j | h₂z
      · exact hj₁₂ (inj_j j₁ j₂ h₁j h₂j)
      · exact hz₀₂ (inj_z z₀ z₂ h₀z h₂z)
    · exact hz₀₁ (inj_z z₀ z₁ h₀z h₁z)

/-- Finite integer graph bound when non-degeneracy `γ * β - α * δ ≠ 0` is witnessed
by three distinct hits in `S` with pairwise distinct ordinates. -/
theorem card_le_two_mul_divisors_of_three_hits {α β γ δ : ℤ} (hγ : γ ≠ 0)
    (S : Finset ℤ) (z : ℤ → ℤ)
    (h : ∀ j ∈ S, (γ * j + δ) * z j = α * j + β)
    {j₀ j₁ j₂ : ℤ} (h0 : j₀ ∈ S) (h1 : j₁ ∈ S) (h2 : j₂ ∈ S)
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂) :
    S.card ≤ 2 * (Nat.divisors (γ * β - α * δ).natAbs).card := by
  have hD : γ * β - α * δ ≠ 0 :=
    discriminant_ne_zero_of_three_hits hγ hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂
      (h j₀ h0) (h j₁ h1) (h j₂ h2)
  exact card_le_two_mul_divisors hγ hD S z h

/-! ### Cramer extraction from the `4 × 4` determinant `[1, j, z, j * z]` -/

/-- Row `(1, j, z, j * z)` of the bilinear fractional-linear matrix. -/
def hitRow (j z : ℤ) : Fin 4 → ℤ
  | 0 => 1
  | 1 => j
  | 2 => z
  | 3 => j * z

/-- The `4 × 4` matrix with rows `(1, j r, z r, j r * z r)` for `r : Fin 4`. -/
def hitMatrix (j z : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun r => hitRow (j r) (z r)

/-- The `3 × 4` matrix formed by three anchor hits `(j₀, z₀), (j₁, z₁), (j₂, z₂)`. -/
def threeHitMatrix (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of ![hitRow j₀ z₀, hitRow j₁ z₁, hitRow j₂ z₂]

/-- The `4 × 4` matrix formed by three anchor hits `(j₀, z₀), (j₁, z₁), (j₂, z₂)`
and a fourth hit `(j, w)`. -/
def hitMatrix4 (j₀ z₀ j₁ z₁ j₂ z₂ j w : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![hitRow j₀ z₀, hitRow j₁ z₁, hitRow j₂ z₂, hitRow j w]

theorem hitMatrix4_eq_hitMatrix (j₀ z₀ j₁ z₁ j₂ z₂ j w : ℤ) :
    hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j w = hitMatrix ![j₀, j₁, j₂, j] ![z₀, z₁, z₂, w] := by
  ext r c
  fin_cases r <;> rfl

/-- The `3 × 3` minor of `threeHitMatrix j₀ z₀ j₁ z₁ j₂ z₂` obtained by deleting column `k`. -/
def minor3 (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) (k : Fin 4) : ℤ :=
  ((threeHitMatrix j₀ z₀ j₁ z₁ j₂ z₂).submatrix id k.succAbove).det

/-- Cramer coefficient `γ` (the `3 × 3` minor of columns `1, j, z`). -/
def cramerGamma (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : ℤ := minor3 j₀ z₀ j₁ z₁ j₂ z₂ 3

/-- Cramer coefficient `δ` (negative `3 × 3` minor of columns `1, j, j * z`). -/
def cramerDelta (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : ℤ := -minor3 j₀ z₀ j₁ z₁ j₂ z₂ 2

/-- Cramer coefficient `α` (negative `3 × 3` minor of columns `1, z, j * z`). -/
def cramerAlpha (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : ℤ := -minor3 j₀ z₀ j₁ z₁ j₂ z₂ 1

/-- Cramer coefficient `β` (the `3 × 3` minor of columns `j, z, j * z`). -/
def cramerBeta (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : ℤ := minor3 j₀ z₀ j₁ z₁ j₂ z₂ 0

/-- The coefficient `γ` equals the `2 × 2` collinearity determinant
`(j₁ - j₀) * (z₂ - z₀) - (j₂ - j₀) * (z₁ - z₀)`. -/
theorem cramerGamma_eq (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) :
    cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ = (j₁ - j₀) * (z₂ - z₀) - (j₂ - j₀) * (z₁ - z₀) := by
  simp [cramerGamma, minor3, Matrix.det_fin_three, threeHitMatrix, hitRow, Fin.succAbove]
  ring

/-- Cofactor expansion of `hitMatrix4` along its fourth row yields the exact
fractional-linear relation `(γ * j + δ) * w - (α * j + β)`. -/
theorem hitMatrix4_det_eq (j₀ z₀ j₁ z₁ j₂ z₂ j w : ℤ) :
    (hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j w).det =
      (cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * w -
        (cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) := by
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  have hsub : ∀ k : Fin 4,
      ((hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j w).submatrix (3 : Fin 4).succAbove k.succAbove).det =
        minor3 j₀ z₀ j₁ z₁ j₂ z₂ k := by
    intro k
    congr 1
    ext r c
    fin_cases r <;> rfl
  simp_rw [hsub]
  simp only [hitMatrix4, Matrix.of_apply, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, hitRow, cramerGamma, cramerDelta, cramerAlpha, cramerBeta,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Vanishing of the `4 × 4` determinant `[1, j, z, j * z]` is equivalent to
the fractional-linear equation with the Cramer minor coefficients. -/
theorem hitMatrix4_det_eq_zero_iff (j₀ z₀ j₁ z₁ j₂ z₂ j w : ℤ) :
    (hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j w).det = 0 ↔
      (cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * w =
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ := by
  rw [hitMatrix4_det_eq, sub_eq_zero]

/-- The three anchor hits `(j₀, z₀), (j₁, z₁), (j₂, z₂)` automatically satisfy
the Cramer fractional-linear equation. -/
theorem cramer_anchor_eq (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) :
    ((cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₀ + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₀ =
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₀ + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) ∧
    ((cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₁ + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₁ =
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₁ + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) ∧
    ((cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₂ + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₂ =
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₂ + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hitMatrix4_det_eq_zero_iff]
    exact Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl
  · rw [← hitMatrix4_det_eq_zero_iff]
    exact Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl
  · rw [← hitMatrix4_det_eq_zero_iff]
    exact Matrix.det_zero_of_row_eq (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl

/-- Exact factorization of the Cramer discriminant `γ * β - α * δ`. -/
theorem cramer_discriminant_eq (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) :
    cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ -
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * cramerDelta j₀ z₀ j₁ z₁ j₂ z₂ =
      -((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) * (z₁ - z₀) * (z₂ - z₀) * (z₂ - z₁)) := by
  simp [cramerGamma, cramerDelta, cramerAlpha, cramerBeta, minor3, Matrix.det_fin_three,
    threeHitMatrix, hitRow, Fin.succAbove]
  ring

/-- Non-vanishing of the Cramer discriminant whenever the three anchor hits have
pairwise distinct abscissas and pairwise distinct ordinates. -/
theorem cramer_discriminant_ne_zero {j₀ z₀ j₁ z₁ j₂ z₂ : ℤ}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z₀ ≠ z₁) (hz₀₂ : z₀ ≠ z₂) (hz₁₂ : z₁ ≠ z₂) :
    cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ -
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * cramerDelta j₀ z₀ j₁ z₁ j₂ z₂ ≠ 0 := by
  rw [cramer_discriminant_eq]
  have h1 : j₁ - j₀ ≠ 0 := sub_ne_zero.mpr hj₀₁.symm
  have h2 : j₂ - j₀ ≠ 0 := sub_ne_zero.mpr hj₀₂.symm
  have h3 : j₂ - j₁ ≠ 0 := sub_ne_zero.mpr hj₁₂.symm
  have h4 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz₀₁.symm
  have h5 : z₂ - z₀ ≠ 0 := sub_ne_zero.mpr hz₀₂.symm
  have h6 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz₁₂.symm
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6)

/-- Extracting integer fractional-linear coefficients `(α, β, γ, δ)` with `γ ≠ 0` and
`γ * β - α * δ ≠ 0` from vanishing `[1, j, z, j * z]` determinants against three
non-collinear anchor hits with distinct abscissas and distinct ordinates. -/
theorem cramer_extract (S : Finset ℤ) (z : ℤ → ℤ) {j₀ j₁ j₂ : ℤ}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂)
    (hnc : (j₁ - j₀) * (z j₂ - z j₀) ≠ (j₂ - j₀) * (z j₁ - z j₀))
    (hdet : ∀ j ∈ S, (hitMatrix4 j₀ (z j₀) j₁ (z j₁) j₂ (z j₂) j (z j)).det = 0) :
    ∃ α β γ δ : ℤ,
      γ ≠ 0 ∧
      γ * β - α * δ ≠ 0 ∧
      (γ * β - α * δ).natAbs =
        ((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) *
          (z j₁ - z j₀) * (z j₂ - z j₀) * (z j₂ - z j₁)).natAbs ∧
      ∀ j ∈ S, (γ * j + δ) * z j = α * j + β := by
  refine ⟨cramerAlpha j₀ (z j₀) j₁ (z j₁) j₂ (z j₂),
    cramerBeta j₀ (z j₀) j₁ (z j₁) j₂ (z j₂),
    cramerGamma j₀ (z j₀) j₁ (z j₁) j₂ (z j₂),
    cramerDelta j₀ (z j₀) j₁ (z j₁) j₂ (z j₂), ?_, ?_, ?_, ?_⟩
  · rw [cramerGamma_eq]
    exact sub_ne_zero.mpr hnc
  · exact cramer_discriminant_ne_zero hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂
  · rw [cramer_discriminant_eq, Int.natAbs_neg]
  · intro j hjS
    exact (hitMatrix4_det_eq_zero_iff j₀ (z j₀) j₁ (z j₁) j₂ (z j₂) j (z j)).mp (hdet j hjS)

/-- End-to-end divisor bound directly from vanishing `4 × 4` determinants
`det [1, j, z, j * z] = 0` with three non-collinear anchor hits having distinct
abscissas and distinct ordinates. -/
theorem card_le_two_mul_divisors_of_det_zero (S : Finset ℤ) (z : ℤ → ℤ) {j₀ j₁ j₂ : ℤ}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂)
    (hnc : (j₁ - j₀) * (z j₂ - z j₀) ≠ (j₂ - j₀) * (z j₁ - z j₀))
    (hdet : ∀ j ∈ S, (hitMatrix4 j₀ (z j₀) j₁ (z j₁) j₂ (z j₂) j (z j)).det = 0) :
    S.card ≤ 2 * (Nat.divisors
      ((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) *
        (z j₁ - z j₀) * (z j₂ - z j₀) * (z j₂ - z j₁)).natAbs).card := by
  obtain ⟨α, β, γ, δ, hγ, hD, hnat, hrel⟩ :=
    cramer_extract S z hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂ hnc hdet
  rw [← hnat]
  exact card_le_two_mul_divisors hγ hD S z hrel

/-- Converse: any four integer points on a fractional-linear curve
`(γ * j + δ) * z = α * j + β` with `γ ≠ 0` have vanishing `hitMatrix` determinant. -/
theorem hitMatrix_det_eq_zero_of_mobius {α β γ δ : ℤ} (hγ : γ ≠ 0)
    (j z : Fin 4 → ℤ) (h : ∀ r : Fin 4, (γ * j r + δ) * z r = α * j r + β) :
    (hitMatrix j z).det = 0 := by
  have hmul : γ * (hitMatrix j z).det = 0 := by
    have h0 : γ * (j 0 * z 0) = α * j 0 + β - δ * z 0 := by linarith [h 0]
    have h1 : γ * (j 1 * z 1) = α * j 1 + β - δ * z 1 := by linarith [h 1]
    have h2 : γ * (j 2 * z 2) = α * j 2 + β - δ * z 2 := by linarith [h 2]
    have h3 : γ * (j 3 * z 3) = α * j 3 + β - δ * z 3 := by linarith [h 3]
    have hdet :
        (hitMatrix j z).det =
          (cramerGamma (j 0) (z 0) (j 1) (z 1) (j 2) (z 2) * j 3 +
              cramerDelta (j 0) (z 0) (j 1) (z 1) (j 2) (z 2)) * z 3 -
            (cramerAlpha (j 0) (z 0) (j 1) (z 1) (j 2) (z 2) * j 3 +
              cramerBeta (j 0) (z 0) (j 1) (z 1) (j 2) (z 2)) := by
      have heq : hitMatrix j z = hitMatrix4 (j 0) (z 0) (j 1) (z 1) (j 2) (z 2) (j 3) (z 3) := by
        ext r c
        fin_cases r <;> rfl
      rw [heq, hitMatrix4_det_eq]
    have hexp :
        γ * (hitMatrix j z).det =
          (j 1 * z 2 - j 2 * z 1 - j 0 * z 2 + j 2 * z 0 + j 0 * z 1 - j 1 * z 0) *
              (γ * (j 3 * z 3)) -
            (j 1 * z 3 - j 3 * z 1 - j 0 * z 3 + j 3 * z 0 + j 0 * z 1 - j 1 * z 0) *
              (γ * (j 2 * z 2)) +
            (j 2 * z 3 - j 3 * z 2 - j 0 * z 3 + j 3 * z 0 + j 0 * z 2 - j 2 * z 0) *
              (γ * (j 1 * z 1)) -
            (j 2 * z 3 - j 3 * z 2 - j 1 * z 3 + j 3 * z 1 + j 1 * z 2 - j 2 * z 1) *
              (γ * (j 0 * z 0)) := by
      rw [hdet]
      simp [cramerGamma, cramerDelta, cramerAlpha, cramerBeta, minor3, Matrix.det_fin_three,
        threeHitMatrix, hitRow, Fin.succAbove]
      ring
    rw [hexp, h0, h1, h2, h3]
    ring
  exact (mul_eq_zero.mp hmul).resolve_left hγ

end MobiusDivisors
