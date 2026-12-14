import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite-alphabet message on uniform bits forces few of them to one.
The second moment is evaluated using only finite sums of natural numbers.
-/
noncomputable section
namespace ForcedBits
open Finset
open scoped Classical
variable {I C : Type} [Fintype I]

def reveal (f : (I → Bool) → C) (x : I → Bool) : Finset I :=
  univ.filter fun i => ∀ y, f y = f x → y i = true

theorem iff_reveal (f : (I → Bool) → C) (x : I → Bool) (i : I) :
    i ∈ reveal f x ↔ ∀ y, f y = f x → y i = true := by simp [reveal]

def overwrite (f : (I → Bool) → C)
    (s : Σ x : I → Bool, (↥(reveal f x) → Bool)) : C × (I → Bool) :=
  (f s.1,fun i => if h : i ∈ reveal f s.1 then s.2 ⟨i,h⟩ else s.1 i)

theorem overwrite_inj (f : (I → Bool) → C) : Function.Injective (overwrite f) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  obtain ⟨e,e'⟩ := Prod.mk.inj h
  change f a = f b at e
  have he : a = b := by
    funext i
    by_cases ha : i ∈ reveal f a
    · exact ((iff_reveal _ _ _).mp ha a rfl).trans
        ((iff_reveal _ _ _).mp ha b e.symm).symm
    · have hb : i ∉ reveal f b := by simpa [reveal,e] using ha
      simpa [ha,hb] using congrFun e' i
  subst b
  have huv : u = v := by
    funext i
    simpa only [dite_eq_left i.property,Subtype.coe_eta] using congrFun e' i.val
  rw [huv]

variable [DecidableEq I]

theorem powers [Fintype C] (f : (I → Bool) → C) :
    ∑ x, 2 ^ (reveal f x).card ≤ Fintype.card C * Fintype.card (I → Bool) := by
  simpa only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe] using Fintype.card_le_of_injective _ (overwrite_inj f)

lemma sq_exp (k : ℕ) : k^2 ≤ 2*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _|_|k
    · decide
    · decide
    cases k with
    | zero => decide
    | succ k =>
      have hs : (k+1+1+1+1)^2 ≤ 2 * (k+1+1+1)^2 := by
        exact (Nat.le_add_right _ (k^2+4*k+2)).trans (le_of_eq (by ring))
      exact hs.trans ((Nat.mul_le_mul_left 2 ih).trans (le_of_eq (by ring)))

lemma scale (b t : ℕ) : 2^b * t^2 ≤ 2^b * (2*b^2) + 4*2^t := by
  rcases le_total t b with h|h
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
      (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : b^2 ≤ 2*b^2))
        (Nat.le_add_right _ _))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have ha : (b+k)^2 ≤ 2*b^2 + 2*k^2 := by
    rcases le_total b k with hh|hh
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hh
      nlinarith
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hh
      nlinarith
  have hs : (b+k)^2 ≤ 2*b^2 + 4*2^k := ha.trans (by have := sq_exp k; omega)
  exact (Nat.mul_le_mul_left (2^b) hs).trans (le_of_eq (by ring))

theorem second [Fintype C] (f : (I → Bool) → C) {b : ℕ} (h : Fintype.card C ≤ 2^b) :
    ∑ x, (reveal f x).card^2 ≤ Fintype.card (I → Bool) * (2*b^2+4) := by
  apply Nat.le_of_mul_le_mul_left (c := 2^b) _ (Nat.pow_pos (by decide))
  rw [mul_sum]
  apply le_trans (sum_le_sum (s := univ) (fun x _ => scale b (reveal f x).card))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum]
  have ht := (powers f).trans (Nat.mul_le_mul_right _ h)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ht) _).trans (le_of_eq (by ring))

end ForcedBits
#print axioms ForcedBits.powers
#print axioms ForcedBits.second
