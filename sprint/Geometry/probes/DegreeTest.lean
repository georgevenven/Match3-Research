import InterfaceTest
import SpectrumProbe

/- Cross-module audit only. PlaneData is a hypothesis, written out in the
   type. This checks the disjointness step, not a full Transformer model. -/
noncomputable section
namespace GeometryAudit
open MatchPrice Finset
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical
variable {F J S I L : Type} [Field F] [Fintype J] [Fintype S] [Fintype I]
  [LinearOrder L] {U : Finset L} {n k : ℕ}

theorem degree_test
    (P : PlaneData F)
    (A : J → RowRead (Bits n) (Bits n) S I L U)
    (ht : Tables (fun j => (A j).record) k
      (fun x y => bit F (compatible safe x y)))
    (hb : 0 < budget J S I U n)
    (hg : Admissible (GroupN 2 n) F) :
    let a := (budget J S I U n)^k
    ((2:ℝ)^n) ^ (Real.sqrt 5 - 2) ≤ 4 * ((a:ℝ) * a)^2 := by
  have hX : Fintype.card (Bits n) ≤ 2^n := by simp [Bits]
  simpa [budget] using (binary F).degree P (pow_pos hb k) hg (read_cost A hX ht)

/-- Real case. Only the spectral data, row decoder, and nonempty budget
    remain in this test. Characteristic constraints have been discharged. -/
theorem real_test
    (P : PlaneData ℝ)
    (A : J → RowRead (Bits n) (Bits n) S I L U)
    (ht : Tables (fun j => (A j).record) k
      (fun x y => bit ℝ (compatible safe x y)))
    (hb : 0 < budget J S I U n) :
    let a := (budget J S I U n)^k
    ((2:ℝ)^n) ^ (Real.sqrt 5 - 2) ≤ 4 * ((a:ℝ) * a)^2 := by
  have hg : Admissible (GroupN 2 n) ℝ :=
    admissibleN n Nat.prime_two (by norm_num) (IsPrimitiveRoot.neg_one 0 (by decide))
  exact degree_test P A ht hb hg

end GeometryAudit

#print axioms MatchPrice.PlaneData.fourier
#print axioms MatchPrice.Gadget.degree
#print axioms GeometryAudit.degree_test

#print axioms GeometryAudit.real_test
