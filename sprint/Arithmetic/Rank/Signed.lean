import Lines
import OffPatch
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The signed bilinear criterion. No bound on the one-party coefficients is needed.
All rank measurements are shared over the t² public outputs of one Match3 instance.
-/
noncomputable section
namespace Arithmetic.Rank

variable {K : Type*} [Field K] [CharZero K] {t r : ℕ}
open Finset

/-- The tensor of the integer mixed coefficients, over the chosen field. -/
def mixed (K : Type*) [Field K] (B : Position t → Form t) : Triple t K :=
  fun x y z => ((B z).A x y : K)

/-- Replace missing hits by 1 and zero out all other coefficients off the matching. -/
def fixSupport (T : Triple t K) : Triple t K := by
  classical
  exact fun x y z => if Edge z x y then (if T x y z = 0 then 1 else T x y z) else 0

omit [CharZero K] in
theorem fixed_support (T : Triple t K) (x y z : Position t) :
    fixSupport T x y z ≠ 0 ↔ Edge z x y := by
  classical
  by_cases he : Edge z x y <;> by_cases ht : T x y z = 0 <;> simp [fixSupport,he,ht]

omit [CharZero K] in
theorem fixed_at (T : Triple t K) (x y z : Position t)
    (h : T x y z ≠ 0 ↔ Edge z x y) : fixSupport T x y z = T x y z := by
  by_cases he : Edge z x y
  · simp [fixSupport,he,h.mpr he]
  · have ht : T x y z = 0 := by
      by_contra hn
      exact he (h.mp hn)
    simp [fixSupport,he,ht]

theorem signed_weighted {B : Position t → Form t} {strict : Bool}
    (ht : 2 ≤ t) (ans : Answers B strict)
    (d : Position t → ℕ) (ha : ∀ z, Anchors (B z) z (d z)) (h : Sep (mixed K B) r) :
    ∃ r' : ℕ, r' ≤ r + ∑ z, (4 * d z + 7) ∧
      ∃ w : Fin t → Fin t → Fin t → K, (∀ i j k, w i j k ≠ 0) ∧ Weighted w r' := by
  classical
  have ex := fun z => exceptional_lines (B z) z (realizes ht ans z) (ha z)
  choose R C hR hg using ex
  have step : Sep (fixSupport (mixed K B)) (r + charge R + charge C) := by
    refine h.patch R C ?_
    intro x y z hx hy
    apply fixed_at
    simpa only [mixed,Ne,Int.cast_eq_zero] using (hg z x y hx hy)
  refine ⟨_,?_, edge_weighted step (fixed_support _)⟩
  rw [Nat.add_assoc,charge,charge,←sum_add_distrib]
  exact Nat.add_le_add_left (Finset.sum_le_sum (fun z _ => hR z)) _

theorem signed_floor {B : Position t → Form t} {strict : Bool}
    (ht : 2 ≤ t) (ans : Answers B strict) (hK : SquareFloor K t)
    (d : Position t → ℕ) (ha : ∀ z, Anchors (B z) z (d z)) (h : Sep (mixed K B) r) :
    t ^ 9 ≤ (r + ∑ z, (4 * d z + 7)) ^ 4 := by
  obtain ⟨r',hr',w,hw,hwr⟩ := signed_weighted ht ans d ha h
  exact (hK w r' hw hwr).trans (Nat.pow_le_pow_left hr' _)

theorem signed_uniform {B : Position t → Form t} {strict : Bool}
    (ht : 2 ≤ t) (ans : Answers B strict) (hK : SquareFloor K t)
    (d : ℕ) (ha : ∀ z, Anchors (B z) z d) (h : Sep (mixed K B) r) :
    t ^ 9 ≤ (r + t^2 * (4*d + 7)) ^ 4 := by
  have h₁ := signed_floor ht ans hK (fun _ => d) ha h
  simpa [Position,pow_two] using h₁

theorem signed_cost {B : Position t → Form t} {strict : Bool}
    (ht : 2 ≤ t) (ans : Answers B strict) (hK : SquareFloor K t)
    (d : ℕ) (ha : ∀ z, Anchors (B z) z d) (h : Sep (mixed K B) r)
    {p : ℕ} (hp : r ≤ Arithmetic.BMM.N t * p) :
    t ≤ (3*p + 4*d + 7)^4 := by
  have hm := signed_uniform ht ans hK d ha h
  have h₁ : r + t^2*(4*d+7) ≤ t^2 * (3*p+4*d+7) := by
    rw [add_assoc, Nat.mul_add (t^2) (3*p), show t^2 * (3*p) = Arithmetic.BMM.N t * p by
      rw [Arithmetic.BMM.N]; ac_rfl]
    exact Nat.add_le_add_right hp _
  have h₂ := hm.trans (Nat.pow_le_pow_left h₁ 4)
  rw [mul_pow,← pow_mul,show t^9 = t^8*t by rw [← pow_succ]] at h₂
  exact Nat.le_of_mul_le_mul_left h₂ (Nat.pow_pos (by omega : 0 < t))

#print axioms fixed_support
#print axioms signed_weighted
#print axioms signed_floor
#print axioms signed_uniform
#print axioms signed_cost
end Arithmetic.Rank
