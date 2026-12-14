import Density
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
A genuine normalized attention special case on the discrete bags.
Both the positive attention mass and the scalar value are affine in additive
summaries. The logits themselves can be arbitrary logarithms of the masses.
The threshold is applied after normalization. Only the aggregate numerator
is required to fit the grid in the resolution theorem.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
variable {n L d : ℕ} {W I : Type} [Fintype W] [Fintype I]

structure MassHead (n : ℕ) (W I : Type) where
  left : W → I → Edge n → ℝ
  right : W → I → Edge n → ℝ
  vLeft : W → Edge n → ℝ
  vRight : W → Edge n → ℝ
  base : W → Edge n → ℝ
  bias : W → ℝ
  a : W → Edge n → I → ℝ
  b : W → Edge n → I → ℝ

namespace MassHead
variable (M : MassHead n W I)

def leftRead (w : W) (X : ListOf n L) (z : Edge n) :=
  ∑ i, M.a w z i * readSum (M.left w i) X

def rightRead (w : W) (Y : ListOf n L) (z : Edge n) :=
  ∑ i, M.b w z i * readSum (M.right w i) Y

def mass (w : W) (X Y : ListOf n L) (z : Edge n) :=
  M.base w z + M.leftRead w X z + M.rightRead w Y z

def value (w : W) (X Y : ListOf n L) :=
  M.bias w + readSum (M.vLeft w) X + readSum (M.vRight w) Y

def logit (w : W) (X Y : ListOf n L) (z : Edge n) :=
  Real.log (M.mass w X Y z)

def Positive (L : ℕ) :=
  ∀ w (X Y : ListOf n L) z, 0 < M.mass w X Y z

def numerator (X Y : ListOf n L) (z : Edge n) :=
  ∑ w, M.mass w X Y z * M.value w X Y

def part (X Y : ListOf n L) (z : Edge n) :=
  ∑ w, M.mass w X Y z

def output (X Y : ListOf n L) (z : Edge n) :=
  ∑ w, (Real.exp (M.logit w X Y z) /
    ∑ u, Real.exp (M.logit u X Y z)) * M.value w X Y

def raw (θ : Edge n → ℝ) (X Y : ListOf n L) (z : Edge n) :=
  M.numerator X Y z - θ z * M.part X Y z

theorem ratio (hp : M.Positive L) (X Y : ListOf n L) (z : Edge n) :
    M.output X Y z = M.numerator X Y z / M.part X Y z := by
  simp only [output,logit,Real.exp_log (hp _ _ _ _),numerator,part,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,sum_mul]

variable {θ : Edge n → ℝ} {strict : Bool}

theorem signs [Nonempty W] (hp : M.Positive L)
    (h : Solves M.output d strict θ (L := L)) : Solves (M.raw θ) d strict 0 (L := L) := by
  intro X Y z
  have h₁ : 0 < M.part X Y z :=
    sum_pos (fun w _ => hp w X Y z) univ_nonempty
  have eq := h X Y z
  rw [M.ratio hp,lt_div_iff₀ h₁] at eq
  rw [raw,Pi.zero_apply,sub_pos]
  exact eq

abbrev Index (W I : Type) := (W × I) ⊕ (W × I)

def sketch : Sketch n (Index W I) where
  left := Sum.elim (fun p => M.left p.1 p.2) (fun p => M.vLeft p.1)
  right := Sum.elim (fun p => M.vRight p.1) (fun p => M.right p.1 p.2)
  address := Sum.elim (fun p z => M.a p.1 z p.2) (fun p z => M.b p.1 z p.2)

def cross (w : W) (X Y : ListOf n L) (z : Edge n) :=
  M.leftRead w X z * readSum (M.vRight w) Y + M.rightRead w Y z * readSum (M.vLeft w) X

theorem combine (X Y : ListOf n L) (z : Edge n) :
    M.sketch.compute X Y z = ∑ w, M.cross w X Y z := by
  simp only [Sketch.compute,sketch,Index,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Sum.elim_inl,Sum.elim_inr,cross,leftRead,rightRead,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro i _
  ring

theorem mixed_num : Mixed (M.numerator (L := L)) M.sketch.kernel := by
  intro X X' Y Y' z
  simp only [cycle,← Sketch.evaluation,combine,numerator,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold mass value cross
  ring

theorem mixed_raw : Mixed (M.raw (L := L) θ) M.sketch.kernel := by
  intro X X' Y Y' z
  rw [← M.mixed_num]
  simp only [cycle,raw,part,mass,sum_add_distrib]
  ring

theorem rank :
    OAI.LinearAlgebra.SpectralBooks.tensorRank M.sketch.kernel ≤
      2 * Fintype.card W * Fintype.card I := by
  have h := M.sketch.kernel_rank
  simpa only [Index,Fintype.card_sum,Fintype.card_prod,← two_mul,mul_assoc] using h

open OAI.LinearAlgebra.MatrixExponent.Rectangle in
theorem cert [Nonempty W] (hp : M.Positive L) (h : Solves M.output d strict θ (L := L))
    {steps : ℝ} (grid : Grid M.numerator steps (L := L))
    (hn : 4 ≤ n) (budget : 4*steps ≤ dynamicFactor L) :
    Quiet M.sketch.kernel ∧ n^2*(n-1) ≤ supportSize (gains M.sketch.kernel) :=
  (M.signs hp h).density M.mixed_raw M.mixed_num grid hn budget

end MassHead
end MultiTarget.Signed
#print axioms MultiTarget.Signed.MassHead.ratio
#print axioms MultiTarget.Signed.MassHead.rank
#print axioms MultiTarget.Signed.MassHead.cert
