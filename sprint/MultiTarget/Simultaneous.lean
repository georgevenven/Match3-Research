import BatchTags
import Tower
import OAI.LinearAlgebra.SpectralBooks.Tensor

/-!
An all-target obstruction. Keeping the third tensor index (the output address)
is essential. Every single slice of the target tensor has rank at most n.
-/
noncomputable section
namespace MultiTarget
open OAI.MatrixMultiplication.Foundation OAI.LinearAlgebra.SpectralBooks
open BatchTags MatchPrice.Tags Set
open scoped Classical
variable {A B J I Z : Type} [Fintype J] [Fintype I] {D n d : ℕ}

def mixedTensor (Y : Z → Probe A B) : Tensor ℝ A B Z := fun a b z => (Y z).xy a b

theorem rank_from_cost [Fintype A] [Fintype B] {X : State A B J I} (h : Cost X D)
    (Y : Z → Probe A B) (read : ∀ z, LinearRead X (Y z)) :
    tensorRank (mixedTensor Y) ≤ D := by
  obtain ⟨L,inst,P,hL,hP⟩ := h
  have f : ∀ z, P.Fits (Y z).xy := fun z => read_fits hP (read z)
  unfold Bank.Fits at f
  choose c hc using f
  let w : L → Z → ℝ := fun l z => c z l
  have he : mixedTensor Y = fun a b z => ∑ l, Tensor.rankOne (P.x l) (P.y l) (w l) a b z := by
    funext a b z
    exact hc z a b
  rw [he]
  exact (tensorRank_le_of_rankAtMost (Tensor.rankAtMost_sum_rankOne P.x P.y w)).trans hL

theorem joint_rank [Fintype A] [Fintype B] {X : State A B J I} (h : Run D X)
    (Y : Z → Probe A B) (read : ∀ z, LinearRead X (Y z)) :
    tensorRank (mixedTensor Y) ≤ 3 * D * Fintype.card J * Fintype.card I ^ 2 := by
  exact rank_from_cost (run_budget h) Y read

def single (x : Edge n) : Edge n → Bool := fun i => decide (i = x)

theorem product_single (a b z : Edge n) :
    BatchTags.product (single a) (single b) z ↔ good a b z := by
  simp only [BatchTags.product,single,decide_eq_true_eq,good]
  constructor
  · rintro ⟨k,ha,hb⟩
    rw [← ha,← hb]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hx,hy,hz⟩
    exact ⟨a.2,Prod.ext hz rfl,Prod.ext hx hy.symm⟩

def acceptsAt (d : ℕ) (strict : Bool) (a b z : Edge n) : Prop :=
  let N := Fintype.card (BatchTags.Rows n d)
  Accept (N^4) strict (tokens d (N^4) (single a) (single b)) (target d z)

theorem target_tensor (strict : Bool) (a b z : Edge n) :
    (if acceptsAt d strict a b z then (1:ℝ) else 0) = matrixTensor ℝ n n n a b z := by
  have eq : acceptsAt d strict a b z ↔ good a b z :=
    (quartic_batch (d := d) (single a) (single b) strict z).trans (product_single a b z)
  by_cases h : acceptsAt d strict a b z
  · simp only [ite_eq_left h, matrixTensor, Tensor.matrixCoefficients, ite_eq_left (show
      a.2 = b.1 ∧ b.2 = z.1 ∧ z.2 = a.1 from eq.mp h)]
  · simp only [ite_eq_right h, matrixTensor, Tensor.matrixCoefficients, ite_eq_right (show
      ¬(a.2 = b.1 ∧ b.2 = z.1 ∧ z.2 = a.1) from mt eq.mpr h)]

abbrev Outputs (n : ℕ) := Edge n → Probe (Edge n) (Edge n)

/-- Only two entries vary, with probabilities t,u. The other input entries are absent.
    The label is the expected Boolean answer, equivalently the normalized pair count.
    This calibration is extra information beyond the discrete problem. -/
def Calibrated (d : ℕ) (strict : Bool) (Y : Outputs n) : Prop :=
  ∀ a b z, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε, ∀ u ∈ Icc 0 ε,
    (Y z).run a b t u = (if acceptsAt d strict a b z then (1:ℝ) else 0) * t * u

theorem calibrated_tensor {strict : Bool} {Y : Outputs n} (h : Calibrated d strict Y) :
    mixedTensor Y = matrixTensor ℝ n n n := by
  funext a b z
  obtain ⟨ε,he,hp⟩ := h a b z
  exact ((Y z).calibrated_right a b _ ε he hp).trans (target_tensor strict a b z)

/-- This inequality is finite, simultaneous in all n² outputs, and works for any depth. -/
theorem joint_obstruction {strict : Bool} {Y : Outputs n}
    {X : State (Edge n) (Edge n) J I} (h : Run D X)
    (read : ∀ z, LinearRead X (Y z)) (cal : Calibrated d strict Y) :
    tensorRank (matrixTensor ℝ n n n) ≤ 3 * D * Fintype.card J * Fintype.card I ^ 2 := by
  rw [← calibrated_tensor cal]
  exact joint_rank h Y read

end MultiTarget
#print axioms MultiTarget.joint_rank
#print axioms MultiTarget.target_tensor
#print axioms MultiTarget.joint_obstruction
