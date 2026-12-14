import Counts
import Sampling
import Weighted
/-!
All labels here concern ordinary integer input sequences of the same length.
A separate trace-degree assumption is required to recover a tensor bound from
those labels. Replacing this by smoothness alone is invalid.
-/
noncomputable section
namespace MultiTarget
open BatchTags MatchPrice.Tags Counts Sampling
open OAI.MatrixMultiplication.Foundation OAI.LinearAlgebra.SpectralBooks
open scoped Classical
variable {n r d D : ℕ} {J I : Type}

/-- The exact bit is required on the repeated-token tests. No real labels
    between integers are prescribed. -/
def IntegerLabels (r d : ℕ) (strict : Bool) (Y : Outputs n) : Prop :=
  let N := Fintype.card (Seats n r d)
  ∀ (a b z : Edge n) (i j : ℕ), i ≤ r → j ≤ r →
    (Y z).run a b i j =
      if Accept (N^4) strict (copies r d (N^4) a b i j) (goal r d z) then 1 else 0

def TraceDegree (r : ℕ) (Y : Outputs n) : Prop :=
  ∀ a b z, Separate r ((Y z).run a b)

theorem grid_derivative {Y : Outputs n} {strict : Bool} (hn : 3 ≤ n) (hr : 0 < r)
    (labels : IntegerLabels r d strict Y) (degree : TraceDegree r Y) :
    ∀ a b z, (Y z).xy a b = matrixTensor ℝ n n n a b z * H r * H r := by
  intro a b z
  apply response _ a b hr (degree a b z)
  intro i j hi hj
  rw [labels a b z i j hi hj]
  have eq := Counts.quartic (d := d) hn a b z strict hi hj
  dsimp only at eq
  have h₁ : matrixTensor ℝ n n n a b z = if good a b z then (1 : ℝ) else 0 := by
    unfold matrixTensor Tensor.matrixCoefficients good
    congr
  rw [h₁]
  split_ifs <;> tauto

theorem grid_cost [Fintype J] [Fintype I] {strict : Bool} {Y : Outputs n}
    {X : State (Edge n) (Edge n) J I} (hn : 3 ≤ n) (hr : 0 < r)
    (run : Cost X D) (read : ∀ z, LinearRead X (Y z))
    (labels : IntegerLabels r d strict Y) (degree : TraceDegree r Y) :
    tensorRank (matrixTensor ℝ n n n) ≤ D := by
  have hp := H_pos hr
  have he : (fun x y z => (H r * H r)⁻¹ * mixedTensor Y x y z) =
      matrixTensor ℝ n n n := by
    funext x y z
    change _ * (Y z).xy x y = _
    rw [grid_derivative hn hr labels degree x y z, mul_assoc, mul_comm _ (H r * H r),
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have h := (rankAtMost_tensorRank (mixedTensor Y)).scale ((H r * H r)⁻¹)
  rw [he] at h
  exact (tensorRank_le_of_rankAtMost h).trans (rank_from_cost run Y read)

theorem grid_obstruction [Fintype J] [Fintype I] {strict : Bool} {Y : Outputs n}
    {X : State (Edge n) (Edge n) J I} (hn : 3 ≤ n) (hr : 0 < r)
    (run : Run D X) (read : ∀ z, LinearRead X (Y z))
    (labels : IntegerLabels r d strict Y) (degree : TraceDegree r Y) :
    tensorRank (matrixTensor ℝ n n n) ≤ 3 * D * Fintype.card J * Fintype.card I ^ 2 := by
  exact grid_cost hn hr (run_budget run) read labels degree

open Polynomial in
/-- An interpolant one degree higher gives the same samples and zero derivative. -/
def flat (r : ℕ) : ℝ[X] := (1 - miss r) - C (H r) * X * miss r

theorem flat_degree (r : ℕ) : (flat r).natDegree ≤ r+1 := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((miss_degree r).trans (by omega)))
  · apply Polynomial.natDegree_mul_le.trans
    rw [Nat.add_comm r]
    exact Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le)
      (miss_degree r)

theorem flat_correct (i : ℕ) (hi : i ≤ r) :
    (flat r).eval (i:ℝ) = if 0 < i then (1:ℝ) else 0 := by
  rcases i.eq_zero_or_pos with e|hp
  · simp [flat,e]
  · simp [flat,hp,miss_pos hp hi]

theorem flat_derivative (r : ℕ) : HasDerivAt (fun t : ℝ => (flat r).eval t) 0 0 := by
  have hd := (hit_deriv r).fun_sub (((hasDerivAt_id' (0:ℝ)).const_mul (H r)).fun_mul (miss_deriv r))
  unfold hit at hd
  simpa [flat] using hd

end MultiTarget
#print axioms MultiTarget.grid_obstruction
#print axioms MultiTarget.flat_derivative
