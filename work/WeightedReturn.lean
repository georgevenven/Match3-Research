import IntegerHistogram
import Multiplicity

noncomputable section
namespace WeightedReturn

open Finset Multiplicity

theorem recover {N T : ℕ} (x : Fin N → ℕ) (f : ℕ → ℕ)
    (ht : N * (∑ u ∈ support x, f u) < T) :
    IntegerHistogram.decode T (∑ j, f (x j) * (T / mult x (x j))) = ∑ u ∈ support x, f u := by
  have hmaps : ∀ j ∈ (univ : Finset (Fin N)), x j ∈ support x :=
    fun j hj => mem_image_of_mem x hj
  have hsum :
      (∑ j, f (x j) * (T / mult x (x j))) =
        ∑ u ∈ support x, f u * (mult x u * (T / mult x u)) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun u _ => ?_
    have hinner :
        (∑ j ∈ univ.filter (fun j => x j = u), f (x j) * (T / mult x (x j))) =
          ∑ _j ∈ univ.filter (fun j => x j = u), f u * (T / mult x u) := by
      refine sum_congr rfl fun j hj => ?_
      rw [(mem_filter.mp hj).2]
    rw [hinner, sum_const, smul_eq_mul, mul_left_comm]
    rfl
  set S := ∑ u ∈ support x, f u * (mult x u * (T / mult x u))
  set R := ∑ u ∈ support x, f u * (T % mult x u)
  have hSR : S + R = (∑ u ∈ support x, f u) * T := by
    dsimp only [S, R]
    rw [← sum_add_distrib]
    calc
      (∑ u ∈ support x, (f u * (mult x u * (T / mult x u)) + f u * (T % mult x u)))
          = ∑ u ∈ support x, f u * T := by
            refine sum_congr rfl fun u _ => ?_
            rw [← mul_add, Nat.div_add_mod T (mult x u)]
      _ = (∑ u ∈ support x, f u) * T := by
            rw [sum_mul]
  have hR_le : R ≤ N * (∑ u ∈ support x, f u) := by
    calc
      R ≤ ∑ u ∈ support x, f u * mult x u := by
            refine sum_le_sum fun u hu => ?_
            exact Nat.mul_le_mul_left (f u) (Nat.mod_lt T (positive x u hu)).le
      _ ≤ ∑ u ∈ support x, f u * N := by
            refine sum_le_sum fun u _ => ?_
            refine Nat.mul_le_mul_left (f u) ?_
            calc
              mult x u = #(univ.filter (fun j => x j = u)) := rfl
              _ ≤ #(univ : Finset (Fin N)) := card_filter_le _ _
              _ = N := by simp
      _ = N * (∑ u ∈ support x, f u) := by
            rw [← sum_mul, mul_comm]
  have hR_lt : R < T := lt_of_le_of_lt hR_le ht
  have hT_pos : 0 < T := Nat.pos_of_ne_zero (by omega)
  rw [hsum]
  dsimp only [IntegerHistogram.decode]
  have hrew : S + T - 1 = T * (∑ u ∈ support x, f u) + (T - 1 - R) := by
    rw [mul_comm T]
    omega
  rw [hrew, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt (by omega), add_zero]

end WeightedReturn
