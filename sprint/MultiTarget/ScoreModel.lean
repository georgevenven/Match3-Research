import SignedGap

/-!
A discrete communication model. Each column of a left sketch is a sum of
arbitrary features of the active left labels. Right sketches are analogous.
A worker multiplies a pair of numbers, and every target can read every
product with an arbitrary signed coefficient. The final bias is unrestricted.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
open OAI.MatrixMultiplication.Foundation OAI.LinearAlgebra.SpectralBooks
variable {n L d : ℕ} {W : Type} [Fintype W]

structure Sketch (n : ℕ) (W : Type) where
  left : W → Edge n → ℝ
  right : W → Edge n → ℝ
  address : W → Edge n → ℝ

def readSum (f : Edge n → ℝ) (X : ListOf n L) := ∑ i, (X i).elim (0:ℝ) f

def Sketch.compute (S : Sketch n W) (X Y : ListOf n L) (z : Edge n) :=
  ∑ w, readSum (S.left w) X * readSum (S.right w) Y * S.address w z

def Sketch.kernel (S : Sketch n W) : Signals n :=
  fun x y z => ∑ w, S.left w x * S.right w y * S.address w z

theorem Sketch.kernel_rank (S : Sketch n W) :
    tensorRank S.kernel ≤ Fintype.card W :=
  tensorRank_le_of_rankAtMost (Tensor.rankAtMost_sum_rankOne S.left S.right S.address)

lemma Sketch.by_cell (S : Sketch n W) (x y : Option (Edge n)) (z : Edge n) :
    cell S.kernel x y z =
      ∑ w, x.elim 0 (S.left w) * y.elim 0 (S.right w) * S.address w z := by
  cases x <;> cases y <;> simp [cell,kernel]

theorem Sketch.evaluation (S : Sketch n W) (X Y : ListOf n L) (z : Edge n) :
    S.compute X Y z = score S.kernel X Y z := by
  simp only [Sketch.compute,score,readSum,Sketch.by_cell,sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

def Sketch.Decides (S : Sketch n W) (L d : ℕ) (strict : Bool) (θ : Edge n → ℝ) : Prop :=
  ∀ (X Y : ListOf n L) (z : Edge n), θ z < S.compute X Y z ↔ decision d strict X Y z

def Sketch.FitsGrid (S : Sketch n W) (L : ℕ) (steps δ : ℝ) : Prop :=
  0 < δ ∧ ∀ (X Y : ListOf n L) (z : Edge n),
    ∃ t : ℤ, |(t:ℝ)| ≤ steps ∧ S.compute X Y z = (t:ℝ)*δ

theorem Sketch.correct {S : Sketch n W} {θ : Edge n → ℝ} {strict : Bool}
    (h : S.Decides L d strict θ) : Correct L d strict S.kernel θ := by
  intro X Y z
  rw [← evaluation]
  exact h X Y z

theorem Sketch.grid {S : Sketch n W} {steps δ : ℝ} (h : S.FitsGrid L steps δ) :
    Within L S.kernel δ (steps * δ) := by
  intro X Y z
  obtain ⟨t,ht,he⟩ := h.2 X Y z
  rw [← evaluation,he]
  constructor
  · intro nz
    have hn : t ≠ 0 := by intro e; simp [e] at nz
    have h₁ : (1:ℝ) ≤ |(t:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [abs_mul,abs_of_pos h.1]
    exact le_mul_of_one_le_left h.1.le h₁
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ht) h.1.le

theorem Sketch.support {S : Sketch n W} {θ : Edge n → ℝ} {strict : Bool}
    {steps δ : ℝ} (hn : 3 ≤ n) (solve : S.Decides L d strict θ)
    (range : S.FitsGrid L steps δ) (size : steps ≤ dynamicFactor L) :
    Quiet S.kernel ∧ Active S.kernel :=
  (correct solve).grid hn (grid range) (mul_le_mul_of_nonneg_right size range.1.le)

/-- For the convenient choice L = n², a grid with n⁸ unsigned steps
    in either direction is covered. No integrality of the factors is required. -/
theorem step_budget (n : ℕ) : (n:ℝ)^8 ≤ dynamicFactor (n^2) := by
  unfold dynamicFactor
  rw [Nat.cast_pow,show (n:ℝ)^8 = ((n:ℝ)^2)^2 * ((n:ℝ)^2)^2 by ring]
  exact mul_le_mul_of_nonneg_right (by gcongr; linarith) (by positivity)

end MultiTarget.Signed
#print axioms MultiTarget.Signed.Sketch.evaluation
#print axioms MultiTarget.Signed.Sketch.support
#print axioms MultiTarget.Signed.Sketch.kernel_rank
