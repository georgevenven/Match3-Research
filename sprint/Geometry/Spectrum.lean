import Ternary
import OAI.LinearAlgebra.FiniteFourier.PhaseRegroup
import OAI.LinearAlgebra.FiniteFourier.PhaseValueLaws
import OAI.LinearAlgebra.FiniteFourier.RectanglePoint
import OAI.LinearAlgebra.FiniteFourier.CharacterSaturation

/-!
# Sparse factors and the character-table price

The interface here uses only the planar laws and normalization of one
rectangle, both supplied in the separate all-field specialization.
It does not take any wire bound as an assumption.
-/
noncomputable section
namespace MatchPrice
open Finset
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y]
  {G : Type} [AddCommGroup G] [Fintype G]

structure PlaneData (F : Type) [Field F] where
  P : SpectralPlacementPrices F Plane
  laws : FourierPlaneLaws P
  normal : P.price (Raw.diagonal (Fin 4) F (Fin 2))
    (rectangleSites (2*1) (2*2)) = 2*(2+1)

namespace PlaneData
variable (A : PlaneData F)

def value (M : Matrix X Y F) := rectangleValue (fourierPhasePrice A.P) M 1 2

theorem additive (M N : Matrix X Y F) : A.value (M + N) ≤ A.value M + A.value N := by
  obtain ⟨φ,hφ⟩ := exists_rectangle_point A.P (s := 1) (c := 2)
    (by norm_num) (by norm_num) A.normal
  have he (B : Matrix X Y F) : phasePointValue φ B = A.value B := hφ X Y B
  simpa only [he] using phasePointValue_add_le φ M N

lemma outer_card (u : X → F) (v : Y → F) :
    ∑ x, #{y | Matrix.vecMulVec u v x y ≠ 0} = nz u * nz v := by
  change (∑ x, nz (fun y => u x * v y)) = _
  rw [← nz_prod]
  simp only [nz_eq, Fintype.sum_prod_type]

theorem atom_bound (u : X → F) (v : Y → F) :
    A.value (Matrix.vecMulVec u v) ^ 3 ≤ (nz u : ℝ) * nz v := by
  let M := Matrix.vecMulVec u v
  by_cases hz : M = 0
  · change A.value M ^ 3 ≤ _
    simp [value, rectangleValue, hz]
    positivity
  have hl : Real.logb 2 M.rank = 0 := by
    have hle : M.rank ≤ 1 := Matrix.rank_vecMulVec_le u v
    rcases show M.rank = 0 ∨ M.rank = 1 by omega with h|h <;> simp [h]
  have pp : 0 < nz u * nz v := by
    rw [← outer_card]
    obtain ⟨x,y,hxy⟩ : ∃ x y, M x y ≠ 0 := by
      by_contra! he
      exact hz (Matrix.ext he)
    exact lt_of_lt_of_le (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩)
      (single_le_sum (f := fun x => #{y | M x y ≠ 0}) (fun _ _ => Nat.zero_le _) (mem_univ x))
  have hh := rectanglePrice_subadd (P := fourierPhasePrice A.P) (M := M)
    (A.laws.sublinear (phaseRaw M)).add_le 0 (2*2) (2*1) 0
  rw [zero_add,add_zero,fourierPhasePrice_width_zero A.P M (by norm_num),
    fourierPhasePrice_height_zero A.P M (by norm_num), hl,
    show ∑ x, #{y | M x y ≠ 0} = nz u * nz v from outer_card u v] at hh
  have hp : 0 < (↑(nz u * nz v) : ℝ) := by exact_mod_cast pp
  change A.value M ^ 3 ≤ _
  rw [value, rectangleValue, ite_eq_right hz, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Nat.cast_mul]
  refine le_trans ?_ (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hp).le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ = rectanglePrice (fourierPhasePrice A.P) M (2*1) (2*2) / 2 := by push_cast; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact hh.trans (le_of_eq (by ring))

def price (X Y : Type) [Fintype X] [Fintype Y] : Price F X Y where
  val M := A.value (Matrix.of M)
  nonneg M := by unfold value rectangleValue; split <;> positivity
  zero := by
    change A.value (0 : Matrix X Y F) = 0
    simp [value, rectangleValue]
  add M N := A.additive (Matrix.of M) (Matrix.of N)
  atom u v := A.atom_bound u v

theorem fourier (hG : Admissible G F) :
    (A.price (Character G F) G).val (fun χ x => fourierMatrix G F χ x) ^ 3 =
      (Fintype.card G : ℝ) ^ (1 + Real.sqrt 5) := by
  change A.value (fourierMatrix G F) ^ 3 = _
  have hs : Real.sqrt ((2*1)^2+(2*2)^2) = 2 * Real.sqrt 5 := by
    rw [show (2*1:ℝ)^2 + (2*2)^2 = 2^2 * 5 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [value, rectangleValue, ite_eq_right (fourierMatrix_ne_zero G F),
    fourier_rectanglePrice A.P A.laws hG (by norm_num), hs,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have hp : 0 < (Fintype.card G : ℝ) := by positivity
  rw [show (2*1+2*Real.sqrt 5)*Real.logb 2 (Fintype.card G) / (2*(2+1)) * (↑(3:ℕ):ℝ)
      = Real.logb 2 (Fintype.card G) * (1+Real.sqrt 5) by push_cast; ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp]

end PlaneData

omit [Fintype X] in
/-- Explicit product-of-degrees lower bound for any relation with the gadget. -/
theorem Gadget.degree {p n a b : ℕ} [NeZero p] {E : X → X → Prop}
    (D : Gadget F X p E) (A : PlaneData F) (ha : 0 < a)
    (hG : Admissible (GroupN p n) F)
    (h : Factors (fun x y : Fin n → X => bit F (compatible E x y)) a b) :
    ((p:ℝ)^n) ^ (Real.sqrt 5 - 2) ≤ 4 * ((a:ℝ)*b)^2 := by
  have hh := D.price_bound ha hG h (A.price _ _)
  rw [A.fourier hG, cardN, Nat.cast_pow] at hh
  have hp : 0 < ((p:ℝ)^n) := pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) _
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  have he : ((p:ℝ)^n)^(1+Real.sqrt 5) =
      ((p:ℝ)^n)^(Real.sqrt 5 - 2) * ((p:ℝ)^n)^3 := by
    rw [← Real.rpow_natCast ((p:ℝ)^n) 3, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  rw [← he, show 4 * ((a:ℝ)*b)^2 * ((p:ℝ)^n)^3 =
    4 * ((p:ℝ)^n)^3 * ((a:ℝ)*b)^2 by ring]
  exact hh

end MatchPrice
