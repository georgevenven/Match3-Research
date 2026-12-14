import Face
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Finite parameters for the face extraction. No estimates with hidden
constants, limits or logarithms are needed. -/
namespace MatchPrice.Face
open Finset
variable {n k d r : ℕ}

lemma double_choose (h : 3 * (k+1) ≤ n) :
    2 * n.choose k ≤ n.choose (k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
  rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma lower_tail (h : 3*k ≤ n) :
    ∑ i ∈ range k, n.choose i < n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hh := double_choose h
    have hi := ih (by omega)
    omega

lemma amplify_choose (h : 3*(k+d) ≤ n) :
    2^d * n.choose k ≤ n.choose (k+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (double_choose h)

lemma admissible (hn : 384*d ≤ n) (hr : r ≤ 2^d) :
    (∑ i ∈ range (128*d-d), n.choose i) * r < n.choose (128*d) := by
  let k := 128*d-d
  have he : k+d = 128*d := by unfold k; omega
  calc
    _ ≤ (∑ i ∈ range k, n.choose i) * 2^d := Nat.mul_le_mul_left _ hr
    _ < n.choose k * 2^d := Nat.mul_lt_mul_of_pos_right
      (lower_tail (by omega)) (by exact Nat.two_pow_pos _)
    _ = 2^d * n.choose k := mul_comm _ _
    _ ≤ n.choose (k+d) := amplify_choose (by omega)
    _ = _ := by rw [he]

lemma weighted_tail {m : ℕ} (h : d ≤ m) :
    128^(m-d) * (∑ i ∈ range (d+1), m.choose i) ≤ 129^m := by
  rw [show (129:ℕ) = 1+128 by decide, add_pow, mul_sum]
  simp only [one_pow,one_mul,Nat.cast_id]
  refine le_trans (b := ∑ i ∈ range (d+1), 128^(m-i) * m.choose i) ?_
    (sum_le_sum_of_subset (range_mono (by omega)))
  apply sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by
    have := mem_range.mp hi
    omega))

set_option exponentiation.threshold 1024 in
/-- A short binomial tail on the selected face. -/
theorem short_tail (d : ℕ) : (∑ i ∈ range (d+1), (128*d).choose i) ≤ 2^(9*d) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 128^(128*d-d) by
    exact Nat.pow_pos (by decide))
  refine (weighted_tail (by omega : d ≤ 128*d)).trans ?_
  have h : (129:ℕ)^128 ≤ 2^898 := by decide
  rw [pow_mul 129 128,show (128:ℕ)^(128*d-d) = (2^7)^(128*d-d) by norm_num,
    ← pow_mul 2 7,← pow_add,
    show 7*(128*d-d)+9*d = 898*d by omega,pow_mul 2 898]
  exact Nat.pow_le_pow_left h _

end MatchPrice.Face
