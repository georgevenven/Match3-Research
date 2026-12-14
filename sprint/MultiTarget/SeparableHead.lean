import Alphabet

/-!
The score is normalized before being compared with its threshold.
The value at a sender is an arbitrary function of the whole left list
plus a sum of independent contributions from the right list. The logit is
a sum of a sender term depending on the entire left list and an arbitrary
address term. The output alphabet concerns exact scores before thresholding.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Anchors Finset
open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation
variable {n L d : ℕ} {strict : Bool} {W : Type} [Fintype W]

namespace Directed
variable (S : Directed n L W)

/-- Any positive per-output scale and any offset are free. -/
def Represents (P : Response n L) : Prop :=
  ∃ c : ListOf n L → Edge n → ℝ, (∀ X z, 0 < c X z) ∧
    ∀ X z, ∃ b : ℝ, ∀ Y, P X Y z = b + c X z * S.value X Y z

theorem affine {P : Response n L} (h : S.Represents P) :
    ∃ K, AffineRight P K ∧ ∀ X y z, (K X y z = 0 ↔ S.kernel X y z = 0) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨fun X y z => c X z * S.kernel X y z,?_,?_⟩
  · intro X z
    obtain ⟨b,hb⟩ := h X z
    refine ⟨b,fun Y => ?_⟩
    rw [hb,evaluate,addRight,addRight,readSum,readSum,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    cases Y i <;> simp
  · intro X y z
    exact mul_eq_zero.trans (or_iff_right (hc X z).ne')

variable (A : Directed (n+2) L W)
def observed : Signals n := fun x y z => A.kernel (on L x) (lift y) (lift z)

theorem observed_rank : tensorRank A.observed ≤ Fintype.card W :=
  tensorRank_le_of_rankAtMost (Tensor.rankAtMost_sum_rankOne
    (fun w x => A.left w (on L x)) (fun w y => A.right w (lift y))
    (fun w z => A.address w (lift z)))

theorem support {P : Response (n+2) L} {θ : Edge (n+2) → ℝ}
    (hr : A.Represents P) (h : Solves P d strict θ) (hf : Few P)
    (hn : 1 ≤ n) (hL : n+2 ≤ L) : Quiet A.observed ∧ Active A.observed := by
  obtain ⟨K,ha,hk⟩ := A.affine hr
  constructor
  · intro x y z bad
    exact (hk _ _ _).mp (h.vanish ha hf (by omega) (anchor hL x z).1 (mt (hit hL x y z).mp bad))
  · intro i j k
    exact mt (hk (on L (i,k)) (lift (k,j)) (lift (j,i))).mpr
      (h.active ha (by omega) ((hit hL (i,k) (k,j) (j,i)).mpr ⟨rfl,rfl,rfl⟩)).ne'

end Directed

structure Separable (n L : ℕ) (W : Type) where
  sender : W → ListOf n L → ℝ
  address : W → Edge n → ℝ
  base : W → ListOf n L → ℝ
  item : W → Edge n → ℝ

namespace Separable
variable (M : Separable n L W)

def logit (w : W) (X : ListOf n L) (z : Edge n) := M.sender w X + M.address w z

def denominator (X : ListOf n L) (z : Edge n) := ∑ w, Real.exp (M.logit w X z)

def output : Response n L := fun X Y z =>
  ∑ w, (Real.exp (M.logit w X z) / M.denominator X z) *
    (M.base w X + readSum (M.item w) Y)

def sketch : Directed n L W where
  left w X := Real.exp (M.sender w X)
  right := M.item
  address w z := Real.exp (M.address w z)

theorem represents [Nonempty W] : M.sketch.Represents M.output := by
  refine ⟨fun X z => (M.denominator X z)⁻¹,fun X z => inv_pos.mpr
    (sum_pos (fun w _ => Real.exp_pos _) univ_nonempty),?_⟩
  intro X z
  refine ⟨∑ w, Real.exp (M.logit w X z) / M.denominator X z * M.base w X,?_⟩
  intro Y
  unfold output
  simp only [Directed.value,sketch,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [logit,Real.exp_add,div_eq_mul_inv]
  ring

variable (A : Separable (n+2) L W)
theorem cert [Nonempty W] {θ : Edge (n+2) → ℝ} (h : Solves A.output d strict θ)
    (hf : Few A.output) (hn : 1 ≤ n) (hL : n+2 ≤ L) :
    ∃ T : Signals n, Quiet T ∧ Active T ∧ tensorRank T ≤ Fintype.card W := by
  obtain ⟨hq,ha⟩ := A.sketch.support A.represents h hf hn hL
  exact ⟨_,hq,ha,A.sketch.observed_rank⟩

end Separable
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Directed.support
#print axioms MultiTarget.Signed.Separable.represents
#print axioms MultiTarget.Signed.Separable.cert
