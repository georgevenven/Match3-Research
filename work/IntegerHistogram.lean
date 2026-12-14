import Multiplicity

namespace IntegerHistogram

open Finset Multiplicity

def decode (T z : ℕ) := (z + T - 1) / T

theorem exact_card {N T : ℕ} (ht : N < T) (x : Fin N → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    decode T (∑ j, if P (x j) then T / mult x (x j) else 0) = #((support x).filter P) := by
  have hmaps : ∀ j ∈ (univ : Finset (Fin N)), x j ∈ support x :=
    fun j hj => mem_image_of_mem x hj
  have hsum :
      (∑ j, if P (x j) then T / mult x (x j) else 0) =
        ∑ a ∈ (support x).filter P, mult x a * (T / mult x a) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc
      (∑ a ∈ support x, ∑ j ∈ univ.filter (fun j => x j = a),
          if P (x j) then T / mult x (x j) else 0)
          = ∑ a ∈ support x, if P a then mult x a * (T / mult x a) else 0 := by
            refine sum_congr rfl fun a _ => ?_
            have hinner :
                (∑ j ∈ univ.filter (fun j => x j = a),
                    if P (x j) then T / mult x (x j) else 0) =
                  ∑ _j ∈ univ.filter (fun j => x j = a),
                    if P a then T / mult x a else 0 := by
              refine sum_congr rfl fun j hj => ?_
              rw [(mem_filter.mp hj).2]
            rw [hinner, sum_const, smul_eq_mul]
            split_ifs <;> simp [mult]
      _ = ∑ a ∈ (support x).filter P, mult x a * (T / mult x a) := by
            rw [sum_filter]
  have htotal : (∑ a ∈ support x, mult x a) = N := by
    have h1 := sum_fiberwise_of_maps_to hmaps (fun _ : Fin N => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h1
    exact h1
  set S := ∑ a ∈ (support x).filter P, mult x a * (T / mult x a)
  set R := ∑ a ∈ (support x).filter P, T % mult x a
  have hSR : S + R = #((support x).filter P) * T := by
    dsimp only [S, R]
    rw [← sum_add_distrib]
    calc
      (∑ a ∈ (support x).filter P, (mult x a * (T / mult x a) + T % mult x a))
          = ∑ _a ∈ (support x).filter P, T := by
            refine sum_congr rfl fun a _ => ?_
            exact Nat.div_add_mod T (mult x a)
      _ = #((support x).filter P) * T := by
            rw [sum_const, smul_eq_mul]
  have hR_le : R ≤ N := by
    calc
      R ≤ ∑ a ∈ (support x).filter P, mult x a := by
            refine sum_le_sum fun a ha => ?_
            exact (Nat.mod_lt T (positive x a (mem_filter.mp ha).1)).le
      _ ≤ ∑ a ∈ support x, mult x a :=
            sum_le_sum_of_subset (filter_subset P (support x))
      _ = N := htotal
  have hR_lt : R < T := lt_of_le_of_lt hR_le ht
  have hT_pos : 0 < T := Nat.pos_of_ne_zero (by omega)
  rw [hsum]
  dsimp only [decode]
  have hrew : S + T - 1 = T * #((support x).filter P) + (T - 1 - R) := by
    rw [mul_comm T]
    omega
  rw [hrew, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt (by omega), add_zero]

end IntegerHistogram
