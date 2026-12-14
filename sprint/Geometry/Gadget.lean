import Fiber
import Sandwich
import OAI.LinearAlgebra.FiniteFourier.Transform
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases

/-! Turning sparse factorizations of a relation into a short route
for a Fourier transform. The statement uses the actual Fourier matrix
and character type from OpenAI's formalization. -/
noncomputable section
namespace MatchPrice
open Finset Multiplicative
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical
variable {F X : Type} [Field F] {p n : ℕ} [NeZero p]

abbrev GroupN (p n : ℕ) := Fin n → ZMod p

lemma cardN (p n : ℕ) [NeZero p] : Fintype.card (GroupN p n) = p^n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma admissibleN (n : ℕ) (hp : p.Prime) (h : (p : F) ≠ 0)
    {ζ : F} (hz : IsPrimitiveRoot ζ p) : Admissible (GroupN p n) F := by
  refine ⟨by rw [cardN, Nat.cast_pow]; exact pow_ne_zero _ h, ?_⟩
  have hdiv : AddMonoid.exponent (GroupN p n) ∣ p := by
    apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
    intro g
    funext i
    simp [nsmul_eq_mul]
  rcases (Nat.dvd_prime hp).mp hdiv with he | he
  · rw [he]
    exact ⟨1, IsPrimitiveRoot.one⟩
  · rw [he]
    exact ⟨ζ, hz⟩

def single (p : ℕ) (i : Fin n) : GroupN p n :=
  fun j => if j = i then 1 else 0

def root (χ : Character (GroupN p n) F) (i : Fin n) : F :=
  (Units.coeHom F).comp χ (ofAdd (single p i))

omit [NeZero p] in
lemma root_pow (χ : Character (GroupN p n) F) (i : Fin n) : root χ i ^ p = 1 := by
  have ht : p • single p i = 0 := by
    funext j
    simp [nsmul_eq_mul]
  rw [root, ← map_pow, ← ofAdd_nsmul, ht, ofAdd_zero, map_one]

lemma fourier_entry (χ : Character (GroupN p n) F) (x : GroupN p n) :
    fourierMatrix (GroupN p n) F χ x = ∏ i, root χ i ^ (x i).val := by
  let f := (Units.coeHom F).comp χ
  have h : x = ∑ i, (x i).val • single p i := by
    funext j
    rw [Finset.sum_apply]
    simp [single, nsmul_eq_mul]
  change f (ofAdd x) = _
  conv_lhs => rw [h, ofAdd_sum, map_prod]
  exact prod_congr rfl fun i _ => by rw [ofAdd_nsmul, map_pow]; rfl

/-- A one-coordinate weighted factorization of all p-th characters using E. -/
structure Gadget (F X : Type) [Field F] (p : ℕ) [NeZero p] (E : X → X → Prop) where
  left : F → X
  right : ZMod p → X
  mid : Fin p → X
  rowScale : F → F
  colScale : ZMod p → F
  diag : Fin p → F
  exact_entry : ∀ (t : F), t ^ p = 1 → ∀ y : ZMod p,
    t ^ y.val = ∑ z, diag z *
      ((rowScale t * bit F (E (left t) (mid z))) *
       (colScale y * bit F (E (right y) (mid z))))

lemma bit_prod (F : Type) [Field F] (P : Fin n → Prop) :
    (∏ i, bit F (P i)) = bit F (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · rw [bit_true _ h]
    exact prod_eq_one fun i _ => bit_true _ (h i)
  · have he : bit F (∀ i, P i) = 0 := by simp [bit, h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    rw [he]
    exact prod_eq_zero (mem_univ i) (by simp [bit, hi])

namespace Gadget
variable {E : X → X → Prop} (D : Gadget F X p E)
def A (χ : Character (GroupN p n) F) (z : Fin n → Fin p) :=
  (∏ i, D.rowScale (root χ i)) * bit F (compatible E (D.left ∘ root χ) (D.mid ∘ z))

def B (x : GroupN p n) (z : Fin n → Fin p) :=
  (∏ i, D.colScale (x i)) * bit F (compatible E (D.right ∘ x) (D.mid ∘ z))

lemma entries (χ : Character (GroupN p n) F) (x : GroupN p n) :
    fourierMatrix (GroupN p n) F χ x =
      ∑ z : Fin n → Fin p, (∏ i, D.diag (z i)) * (D.A χ z * D.B x z) := by
  rw [fourier_entry]
  simp_rw [D.exact_entry _ (root_pow _ _)]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  simp only [prod_mul_distrib, A, B, bit_prod, compatible, Function.comp_apply]

include D in
lemma price_bound {a b : ℕ} (ha : 0 < a)
    (hG : Admissible (GroupN p n) F)
    (h : Factors (fun x y : Fin n → X => bit F (compatible E x y)) a b)
    (P : Price F (Character (GroupN p n) F) (GroupN p n)) :
    P.val (fun χ x => fourierMatrix (GroupN p n) F χ x) ^ 3 ≤
      4 * ((p:ℝ)^n)^3 * ((a:ℝ)*b)^2 := by
  have hA : Factors (D.A (n := n)) a b := by
    unfold A
    simpa only [mul_one] using
      (h.relabel (fun χ : Character (GroupN p n) F => D.left ∘ root χ)
        (fun z : Fin n → Fin p => D.mid ∘ z)).scale
        (fun χ => ∏ i, D.rowScale (root χ i)) (fun _ => 1)
  have hB : Factors (D.B (n := n)) a b := by
    unfold B
    simpa only [mul_one] using
      (h.relabel (fun x : GroupN p n => D.right ∘ x)
        (fun z : Fin n → Fin p => D.mid ∘ z)).scale
        (fun x => ∏ i, D.colScale (x i)) (fun _ => 1)
  have hh := P.sandwich hA hB (n := p^n)
    (by rw [card_character _ _ hG, cardN]) (cardN p n).le ha (pow_pos (NeZero.pos p) _)
    (fun z => ∏ i, D.diag (z i))
  simp_rw [D.entries]
  refine hh.trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  exact le_of_eq (by ring)
end Gadget

/-- In odd characteristic the two routes are the usual inclusion-exclusion
formula for the Walsh signs. -/
def safe (x z : Bool) : Prop := x = false ∨ z = false

def binary (F : Type) [Field F] : Gadget F Bool 2 safe where
  left t := decide (t = 1)
  right y := decide (y = 0)
  mid z := decide (z ≠ 0)
  rowScale _ := 1
  colScale _ := 1
  diag z := if z = 0 then 1 else -2
  exact_entry := by
    intro t ht y
    have hy : y = 0 ∨ y = 1 := by revert y; decide
    rcases sq_eq_one_iff.mp ht with h | h
    · rw [h]
      rcases hy with rfl | rfl <;> simp [bit, safe]
    · rw [h]
      rcases hy with rfl | rfl <;> by_cases h' : (-1 : F) = 1 <;>
        simp [Fin.sum_univ_two, bit, safe, h', show (1 : ZMod 2).val = 1 by decide]
      ring

end MatchPrice
