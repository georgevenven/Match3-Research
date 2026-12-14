import Pencil
import Alphabet
/-!
For each fixed left list and output, vary the right list. Both the numerator
and denominator may change. Every sender from the right supplies a pair of
arbitrary real numbers. The baseline terms can use the entire left list.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags FiberCount Finset
open scoped Classical
variable {n L d : ℕ} {strict : Bool} {θ : Edge n → ℝ}
variable {P : Response n L}

/-- A bound on exact attained scalar outputs, not on a subsequent quantizer. -/
def Short (P : Response n L) :=
  ∀ X z, ∃ V : Finset ℝ, 50 * V.card < (L/2+1)^2 ∧ ∀ Y, P X Y z ∈ V

structure Ratio (n L : ℕ) where
  offset : ListOf n L → Edge n → ℝ
  base : ListOf n L → Edge n → ℝ
  paid : Coef n L
  mass : Coef n L

namespace Ratio
variable (M : Ratio n L)

def num : Response n L := fun X Y z => M.offset X z + addRight M.paid X Y z
def den : Response n L := fun X Y z => M.base X z + addRight M.mass X Y z
def result : Response n L := fun X Y z => M.num X Y z / M.den X Y z
def Positive := ∀ X Y z, 0 < M.den X Y z
def raw (θ : Edge n → ℝ) : Response n L := fun X Y z => M.num X Y z - θ z * M.den X Y z
def gain (θ : Edge n → ℝ) : Coef n L := fun X y z => M.paid X y z - θ z * M.mass X y z
def bias (θ : Edge n → ℝ) (X : ListOf n L) (z : Edge n) := M.offset X z - θ z * M.base X z

theorem clear (hp : M.Positive) (h : Solves M.result d strict θ) :
    Solves (M.raw θ) d strict 0 := by
  intro X Y z
  have e := h X Y z
  rw [result,lt_div_iff₀ (hp X Y z)] at e
  rw [raw,Pi.zero_apply,sub_pos]
  exact e

theorem form (θ : Edge n → ℝ) (X Y : ListOf n L) (z : Edge n) :
    M.raw θ X Y z = M.bias θ X z + addRight (M.gain θ) X Y z := by
  unfold raw bias num den addRight readSum gain
  rw [mul_add,add_sub_add_comm,mul_sum,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  cases Y j <;> simp

theorem affine (θ : Edge n → ℝ) : AffineRight (M.raw θ) (M.gain θ) :=
  fun X z => ⟨M.bias θ X z, fun Y => M.form θ X Y z⟩

variable {X : ListOf n L} {a y z : Edge n}

theorem identity (θ : Edge n → ℝ) (hp : M.Positive) (X Y : ListOf n L) (z : Edge n) :
    (M.result X Y z - θ z) * M.den X Y z = M.raw θ X Y z := by
  rw [result,sub_mul,div_mul_cancel₀ _ (hp X Y z).ne',raw]

lemma empty_bound (hp : M.Positive) (h : Solves M.result d strict θ) (hn : 3 ≤ n)
    (X : ListOf n L) (z : Edge n) : M.bias θ X z ≤ 0 ∧ 0 < M.base X z := by
  have h₀ : ¬decision d strict X (repeated L z 0) z := by rw [by_item hn]; simp [repeated]
  have ht := le_of_not_gt (mt (M.clear hp h X _ z).mp h₀)
  have hd := hp X (repeated L z 0) z
  rw [form,addRight,read_empty,add_zero] at ht
  rw [den,addRight,read_empty,add_zero] at hd
  exact ⟨ht,hd⟩

lemma active_bound (hp : M.Positive) (h : Solves M.result d strict θ)
    (hn : 3 ≤ n) (ha : owns X a z) :
    0 < M.bias θ X z + M.gain θ X a z ∧ 0 < M.base X z + M.mass X a z := by
  have ht := (M.clear hp h X (repeated L a 1) z).mpr ((with_one hn X z a).mpr ha)
  have hd := hp X (repeated L a 1) z
  rw [form,addRight,read_one] at ht
  rw [den,addRight,read_one] at hd
  exact ⟨ht,hd⟩

def chart (θ : Edge n → ℝ) (X : ListOf n L) (a y z : Edge n) (p : Box (L/2+1)) :=
  M.result X (mix L a y p.1.val p.2.val) z - θ z

def pencil (hp : M.Positive) (h : Solves M.result d strict θ) (hn : 3 ≤ n)
    (ha : owns X a z) (hy : ¬owns X y z)
    (h₀ : M.gain θ X y z ≠ 0 ∨ M.mass X y z ≠ 0) : Pencil (M.chart θ X a y z) where
  a := M.bias θ X z
  b := M.base X z
  u := M.gain θ X a z
  v := M.gain θ X y z
  r := M.mass X a z
  s := M.mass X y z
  at_zero := (M.empty_bound hp h hn X z).1
  positive := (M.empty_bound hp h hn X z).2
  at_one := (M.active_bound hp h hn ha).1
  denom := (M.active_bound hp h hn ha).2
  separate := by
    have hd := (M.clear hp h).separate (M.affine θ) hn ha hy
    have hm : ((↑(L/2+1):ℝ)-1) ≤ L := by
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact_mod_cast (show L/2 ≤ L by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (abs_nonneg _)) hd
  effect := h₀
  eq p := by
    have hl : p.1.val + p.2.val ≤ L+1 := by omega
    have he := M.identity θ hp X (mix L a y p.1.val p.2.val) z
    rw [form,den,addRight,addRight,read_mix _ _ _ hl,read_mix _ _ _ hl] at he
    unfold chart
    rw [mul_comm (M.mass X a z),mul_comm (M.mass X y z),add_assoc,
        he,add_assoc, mul_comm (M.gain θ X a z),mul_comm (M.gain θ X y z)]

theorem vanish (hp : M.Positive) (h : Solves M.result d strict θ) (hf : Short M.result)
    (hn : 3 ≤ n) (ha : owns X a z) (hy : ¬owns X y z) :
    M.mass X y z = 0 ∧ M.paid X y z = 0 := by
  have h₀ : M.gain θ X y z = 0 ∧ M.mass X y z = 0 := by
    by_contra! hh
    obtain ⟨V,hv,hall⟩ := hf X z
    let U := V.image (fun t => t - θ z)
    have hu : ∀ p, M.chart θ X a y z p ∈ U :=
      fun p => mem_image.mpr ⟨_,hall (mix L a y p.1.val p.2.val),rfl⟩
    have hh' : M.gain θ X y z ≠ 0 ∨ M.mass X y z ≠ 0 := by tauto
    have bound := (M.pencil hp h hn ha hy hh').range_bound U hu
    exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_left 50 card_image_le))) hv
  exact ⟨h₀.2,by simpa [gain,h₀.2] using h₀.1⟩

end Ratio
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Ratio.pencil
#print axioms MultiTarget.Signed.Ratio.vanish
