import Determinant
import Fractional
/-!
At a fixed left list and query, the contribution of any right symbol is a
pair (change in the numerator, change in the denominator). A small alphabet
forces all these pairs to be on a single line through the origin.
-/
noncomputable section
namespace MultiTarget.Signed.Ratio
open BatchTags FiberCount Finset
variable {n L : ℕ} (M : Ratio n L)

def board (X : ListOf n L) (x y z : Edge n) (p : Box (L/2+1)) :=
  M.result X (mix L x y p.1.val p.2.val) z

lemma num_mix (X : ListOf n L) (x y z : Edge n) (p : Box (L/2+1)) :
    M.num X (mix L x y p.1.val p.2.val) z =
    M.offset X z + M.paid X x z*p.1.val + M.paid X y z*p.2.val := by
  rw [num,addRight,read_mix _ _ _ (by omega)]
  ring

lemma den_mix (X : ListOf n L) (x y z : Edge n) (p : Box (L/2+1)) :
    M.den X (mix L x y p.1.val p.2.val) z =
    M.base X z + M.mass X x z*p.1.val + M.mass X y z*p.2.val := by
  rw [den,addRight,read_mix _ _ _ (by omega)]
  ring

def plane (hp : M.Positive) (X : ListOf n L) (x y z : Edge n) :
    Fraction (M.board X x y z) where
  a := M.offset X z
  b := M.base X z
  u := M.paid X x z
  v := M.paid X y z
  r := M.mass X x z
  s := M.mass X y z
  eq p := by
    rw [board,result,← M.num_mix X x y z p,← M.den_mix X x y z p,
      div_mul_cancel₀ _ (hp _ _ _).ne']

def bounded (X : ListOf n L) (z : Edge n) :=
  ∃ V : Finset ℝ, 50 * V.card < (L/2+1)^2 ∧ ∀ Y, M.result X Y z ∈ V

theorem singular (hp : M.Positive) (X : ListOf n L) (x y z : Edge n) (hs : M.bounded X z) :
    M.paid X x z * M.mass X y z - M.paid X y z * M.mass X x z = 0 := by
  obtain ⟨V,hv,he⟩ := hs
  exact (M.plane hp X x y z).singular V hv (fun _ => he _)

theorem shift (hp : M.Positive) (X : ListOf n L) (x y z : Edge n) (hs : M.bounded X z)
    (p q r s : Box (L/2+1)) (he : M.board X x y z p = M.board X x y z q)
    (hx : delta true p q = delta true r s) (hy : delta false p q = delta false r s) :
    M.board X x y z r = M.board X x y z s := by
  apply (M.plane hp X x y z).translate (M.singular hp X x y z hs) _ p q r s he hx hy
  intro w
  change M.base X z + M.mass X x z*w.1.val + M.mass X y z*w.2.val ≠ 0
  rw [← M.den_mix X x y z w]
  exact (hp _ _ _).ne'

def visible (X : ListOf n L) (z x : Edge n) :=
  M.base X z * M.paid X x z - M.offset X z * M.mass X x z ≠ 0

theorem visible_of_ne (hp : M.Positive) (X : ListOf n L) (z x : Edge n)
    (h : M.result X (repeated L x 0) z ≠ M.result X (repeated L x 1) z) :
    M.visible X z x := by
  intro e
  apply h
  apply (div_eq_div_iff (hp X (repeated L x 0) z).ne' (hp X (repeated L x 1) z).ne').mpr
  simp only [num,den,addRight,read_one,read_empty]
  linear_combination -e

theorem silent (hp : M.Positive) (X : ListOf n L) (x y z : Edge n) (hs : M.bounded X z)
    (hx : M.visible X z x) (p q : Box (L/2+1)) (hne : p ≠ q)
    (he : M.board X x y z p = M.board X x y z q) (eq : p.1 = q.1) :
    M.mass X y z = 0 ∧ M.paid X y z = 0 := by
  have det := M.singular hp X x y z hs
  have hor : (delta true p q : ℝ) = 0 := by simp [delta,coord,eq]
  have ver : (delta false p q : ℝ) ≠ 0 := by
    have h₂ : p.2.val ≠ q.2.val := fun h => hne (Prod.ext eq (Fin.ext h))
    simp [delta,coord,sub_eq_zero,Ne.symm h₂]
  have cross := (M.plane hp X x y z).cross det p q
  rw [he,sub_self,zero_mul,hor,mul_zero,zero_add] at cross
  have hide : M.base X z * M.paid X y z - M.offset X z * M.mass X y z = 0 :=
    (mul_eq_zero.mp cross.symm).resolve_right ver
  constructor
  · have h : (M.base X z * M.paid X x z - M.offset X z * M.mass X x z) * M.mass X y z = 0 := by
      linear_combination M.base X z * det + M.mass X x z * hide
    exact (mul_eq_zero.mp h).resolve_left hx
  · have h : (M.base X z * M.paid X x z - M.offset X z * M.mass X x z) * M.paid X y z = 0 := by
      linear_combination M.offset X z * det + M.paid X x z * hide
    exact (mul_eq_zero.mp h).resolve_left hx

end MultiTarget.Signed.Ratio
#print axioms MultiTarget.Signed.Ratio.singular
#print axioms MultiTarget.Signed.Ratio.shift
#print axioms MultiTarget.Signed.Ratio.silent
