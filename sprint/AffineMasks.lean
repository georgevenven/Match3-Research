import Mathlib.Analysis.Fourier.ZMod

/-!
Pairwise independence counts for uniform affine lines `u.1 * z + u.2` over `ZMod p`.
-/
noncomputable section
namespace AffineMasks
open Finset
variable {p : ℕ} [Fact p.Prime]

abbrev Draw (p : ℕ) := ZMod p × ZMod p

def hit (B : Finset (ZMod p)) (z : ZMod p) (u : Draw p) : ℕ :=
  if u.1 * z + u.2 ∈ B then 1 else 0

theorem size (p : ℕ) [Fact p.Prime] : Fintype.card (Draw p) = p ^ 2 := by
  simp [Draw, Fintype.card_prod, ZMod.card, pow_two]

private theorem sum_ind (B : Finset (ZMod p)) :
    (∑ c : ZMod p, if c ∈ B then (1 : ℕ) else 0) = #B := by
  simp

theorem mass (B : Finset (ZMod p)) (z : ZMod p) :
    ∑ u : Draw p, hit B z u = p * #B := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : ZMod p, (∑ b : ZMod p, hit B z (a, b)) = #B := fun a => by
    have h := Equiv.sum_comp (Equiv.addLeft (a * z)) (fun c => if c ∈ B then (1 : ℕ) else 0)
    simpa [hit, sum_ind] using h
  simp [hrow, ZMod.card]

theorem joint (B : Finset (ZMod p)) {z y : ZMod p} (h : z ≠ y) :
    ∑ u : Draw p, hit B z u * hit B y u = #B ^ 2 := by
  have hz : z - y ≠ 0 := sub_ne_zero.mpr h
  let e : Draw p ≃ ZMod p × ZMod p :=
    { toFun := fun u => (u.1 * z + u.2, u.1 * y + u.2)
      invFun := fun v => ((v.1 - v.2) * (z - y)⁻¹, v.1 - (v.1 - v.2) * (z - y)⁻¹ * z)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> dsimp <;> field_simp [hz] <;> ring
      right_inv := fun ⟨c, d⟩ => by
        ext <;> dsimp <;> field_simp [hz] <;> ring }
  have hsum := Equiv.sum_comp e
    (fun v : ZMod p × ZMod p => (if v.1 ∈ B then (1 : ℕ) else 0) * (if v.2 ∈ B then 1 else 0))
  calc
    ∑ u : Draw p, hit B z u * hit B y u
        = ∑ v : ZMod p × ZMod p,
            (if v.1 ∈ B then (1 : ℕ) else 0) * (if v.2 ∈ B then 1 else 0) := by
          simpa [hit, e] using hsum
    _ = (∑ c : ZMod p, if c ∈ B then (1 : ℕ) else 0) *
          (∑ d : ZMod p, if d ∈ B then (1 : ℕ) else 0) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
    _ = #B ^ 2 := by
          rw [sum_ind, pow_two]

end AffineMasks
