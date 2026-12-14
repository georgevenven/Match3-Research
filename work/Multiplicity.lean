import Mathlib.Analysis.Fourier.ZMod

noncomputable section
namespace Multiplicity
open Finset

variable {N : ℕ}

def support (x : Fin N → ℕ) := univ.image x

def mult (x : Fin N → ℕ) (a : ℕ) := #(univ.filter (fun j => x j = a))

theorem positive (x : Fin N → ℕ) (a : ℕ) (ha : a ∈ support x) : 0 < mult x a := by
  rcases mem_image.mp ha with ⟨j, _, hj⟩
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩

theorem cancel (x : Fin N → ℕ) (f : ℕ → ℝ) :
    (∑ j, f (x j) / (mult x (x j) : ℝ)) = ∑ a ∈ support x, f a := by
  have hmaps : ∀ j ∈ (univ : Finset (Fin N)), x j ∈ support x := fun j hj =>
    mem_image_of_mem x hj
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun a ha => ?_
  have hinner :
      (∑ j ∈ univ.filter (fun j => x j = a), f (x j) / (mult x (x j) : ℝ)) =
        ∑ _j ∈ univ.filter (fun j => x j = a), f a / (mult x a : ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  rw [hinner, sum_const, nsmul_eq_mul]
  have hne : (mult x a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (positive x a ha).ne'
  exact mul_div_cancel₀ (f a) hne

theorem filter (x : Fin N → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ j, if P (x j) then 1 / (mult x (x j) : ℝ) else 0) =
      (#((support x).filter P) : ℝ) := by
  have hrew :
      (∑ j, if P (x j) then 1 / (mult x (x j) : ℝ) else 0) =
        ∑ j, (if P (x j) then (1 : ℝ) else 0) / (mult x (x j) : ℝ) := by
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hrew, cancel x (fun a => if P a then (1 : ℝ) else 0)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end Multiplicity
