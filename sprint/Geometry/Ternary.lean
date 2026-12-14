import Gadget
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! In characteristic two the Walsh signs coincide. Two binary
disjointness coordinates instead contain the three-character route. -/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical
variable {F K : Type} [Field F] [Field K]

def safe3 (x z : Fin 3) := z = 0 ∨ x ≠ z
def encode3 (x : Fin 3) (i : Fin 2) : Bool := decide (x = i.succ)

lemma safe3_iff (x z : Fin 3) : safe3 x z ↔ compatible safe (encode3 x) (encode3 z) := by
  unfold safe3 compatible safe encode3
  revert x z
  decide

lemma compress3 {n a b : ℕ}
    (h : Factors (fun x y : Fin n → Fin 2 → Bool =>
      bit F (compatible (compatible safe) x y)) a b) :
    Factors (fun x y : Fin n → Fin 3 => bit F (compatible safe3 x y)) a b := by
  have ht := h.relabel (fun x : Fin n → Fin 3 => encode3 ∘ x) (fun y : Fin n → Fin 3 => encode3 ∘ y)
  simpa only [compatible, safe3_iff, Function.comp_apply] using ht

lemma roots3 {ω : F} (hw : IsPrimitiveRoot ω 3) :
    ω^2 + ω + 1 = 0 ∧ ω^2 ≠ 1 ∧ ω ≠ ω^2 ∧
    ∀ t : F, t^3 = 1 → t = 1 ∨ t = ω^2 ∨ t = ω := by
  have h1 := hw.ne_one (by decide)
  have h2 := ((IsPrimitiveRoot.iff (by decide : 0 < 3)).mp hw).2 2 (by decide) (by decide)
  have h3 := hw.pow_eq_one
  have h4 : ω^2 + ω + 1 = 0 := by
    refine (mul_eq_zero.mp (show (ω - 1) * (ω^2+ω+1) = 0 by linear_combination h3)).resolve_left
      (sub_ne_zero.mpr h1)
  have h5 : ω ≠ ω^2 := by
    intro he
    exact h2 (by linear_combination h3 + ω * he)
  refine ⟨h4, h2, h5, ?_⟩
  intro t ht
  have he : (t-1)*((t-ω^2)*(t-ω)) = 0 := by
    linear_combination ht - t*(t-1)*h4 + (t-1)*h3
  simpa [mul_eq_zero, sub_eq_zero] using he

def ternary {ω : F} (hw : IsPrimitiveRoot ω 3) (hc : (2:F) = 0) :
    Gadget F (Fin 3) 3 safe3 where
  left t := if t = 1 then 0 else if t = ω^2 then 1 else 2
  right y := ⟨y.val, y.val_lt⟩
  mid z := z
  rowScale t := if t = 1 then 1 else ω^2
  colScale y := if y = 0 then ω^2 else ω
  diag z := if z = 0 then ω else 1
  exact_entry := by
    intro t ht y
    obtain ⟨hw0, hw2, hne, hroots⟩ := roots3 hw
    have hw1 := hw.ne_one (by decide)
    have hw3 := hw.pow_eq_one
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
    have hh : (1:F) + 1 = 0 := by rw [one_add_one_eq_two]; exact hc
    have hx : ω^4 = ω := by rw [show 4 = 3 + 1 by rfl, pow_succ, hw3, one_mul]
    have h5 : ω^5 = ω^2 := by rw [show 5 = 4 + 1 by rfl, pow_succ, hx, sq]
    have h2' : ω^2 + ω = 1 := by linear_combination hw0 - hh
    have h1' : ω + 1 = ω^2 := by linear_combination hw0 - ω^2 * hc
    rcases hroots t ht with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [Fin.sum_univ_three, hw1, hw2, hne, bit, safe3,
        show (1:ZMod 3).val = 1 by decide, show (2:ZMod 3).val = 2 by decide,
        show (2:ZMod 3) ≠ 0 by decide, show (2:Fin 3) ≠ 0 by decide,
        show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 1 by decide] <;>
      ring_nf <;> try simp [hc, hx, h5, hw3, h1', add_comm]
    all_goals exact h2'.symm.trans (add_comm _ _)

/-- Preserving incidence counts when changing fields. -/
theorem Factors.map {X Y : Type} {M : X → Y → F} {a b : ℕ}
    (h : Factors M a b) (f : F →+* K) : Factors (fun x y => f (M x y)) a b := by
  obtain ⟨I, fI, u, v, hu, hv, e⟩ := h
  refine ⟨I, fI, fun x i => f (u x i), fun y i => f (v y i), ?_, ?_, ?_⟩
  · intro x
    refine le_trans ?_ (hu x)
    apply Finset.card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, fun h0 => (mem_filter.mp hj).2 (by simp [h0])⟩
  · intro y
    refine le_trans ?_ (hv y)
    apply Finset.card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, fun h0 => (mem_filter.mp hj).2 (by simp [h0])⟩
  · intro x y
    simp only [e, map_sum, map_mul]

lemma Factors.baseChange {X Y : Type} {E : X → Y → Prop} {a b : ℕ}
    (h : Factors (fun x y => bit F (E x y)) a b) (f : F →+* K) :
    Factors (fun x y => bit K (E x y)) a b := by
  simpa [bit, apply_ite f] using h.map f

end MatchPrice
