import Signed
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Dual

/-! Use OpenAI's finite density bound directly. This file takes a lower
bound on omega as a parameter, discharged in Checked.lean. -/
noncomputable section

namespace Arithmetic.Rank
open OAI.LinearAlgebra.MatrixExponent.Rectangle
open OAI.LinearAlgebra.MatrixExponent

variable {t r : ℕ} {K : Type*} [Field K]

theorem oai_weighted_iff {w : Fin t → Fin t → Fin t → K} :
    Weighted w r ↔ WeightedRankLE w r := Iff.rfl

theorem square_of_omega (K : Type*) [Field K] (ht : 0 < t)
    (hw : omega K = 9/4) : SquareFloor K t := by
  intro w r hn hr
  have h := (oai_weighted_iff.mp hr).full hn ht ht ht
  rw [← ordinary_rank K ht ht ht, ordinary_square K ht, hw] at h
  have h' := pow_le_pow_left₀ (by positivity) h 4
  rw [← Real.rpow_mul_natCast (by positivity),
    show (9 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = (↑(9 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h'
  exact_mod_cast h'

/-- Missing a proportion of legitimate products costs just the same
proportion in the lower bound, provided there are no false positives. -/
theorem partial_support (ht : 0 < t) (hw : omega K = 9/4)
    {w : Fin t → Fin t → Fin t → K} (hr : Weighted w r) :
    (supportSize w : ℝ) * (t : ℝ) ^ (9/4 : ℝ) ≤ (t : ℝ)^3 * r := by
  have h := density_bound K t t t r ht ht ht w (oai_weighted_iff.mp hr)
  rw [←ordinary_rank K ht ht ht,ordinary_square K ht,hw] at h
  simpa only [pow_succ,pow_zero,one_mul] using h

#print axioms oai_weighted_iff
#print axioms square_of_omega
#print axioms partial_support
end Arithmetic.Rank
