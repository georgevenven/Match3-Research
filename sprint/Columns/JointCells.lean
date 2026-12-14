import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
Simultaneous selection from two finite partitions. The weights can count
labels, including multiplicities. A cost may include both directions
and any finite set of receiver populations.
-/

namespace JointCells
open Finset
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def cutoff (I : Type*) [Fintype I] : ℝ := 1 / (8 * Fintype.card I : ℝ)
def large (p : I → ℝ) := univ.filter (fun i => cutoff I ≤ p i)

theorem cutoff_pos (I : Type*) [Fintype I] [Nonempty I] : 0 < cutoff I := by
  have hp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos zero_lt_one (mul_pos (by norm_num) hp)

theorem large_mass (p : I → ℝ) (hp : ∑ i, p i = 1) :
    (7 / 8 : ℝ) ≤ ∑ i ∈ large p, p i := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card I).ne'
  have hu : ∑ _ : I, cutoff I = 1 / 8 := by
    rw [sum_const,card_univ,nsmul_eq_mul,cutoff]
    field_simp
  have h : ∑ i, p i ≤ ∑ i, ((if cutoff I ≤ p i then p i else 0) + cutoff I) := by
    refine sum_le_sum (fun i _ => ?_)
    split
    · exact le_add_of_nonneg_right (cutoff_pos I).le
    · rename_i hn
      simpa only [zero_add] using (le_of_not_ge hn)
  rw [hp,sum_add_distrib,hu] at h
  rw [large,sum_filter]
  linarith

theorem large_nonempty (p : I → ℝ) (hp : ∑ i, p i = 1) : (large p).Nonempty := by
  by_contra hn
  have h := large_mass p hp
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
  norm_num at h

theorem select (p : I → ℝ) (q : J → ℝ) (D : I → J → ℝ) (M : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j) (hD : ∀ i j, 0 ≤ D i j)
    (hM : 0 ≤ M) (h : (∑ i, ∑ j, (p i * q j) * D i j) ≤ M) :
    ∃ i j, cutoff I ≤ p i ∧ cutoff J ≤ q j ∧ D i j ≤ 2 * M := by
  by_contra! hn
  have hlt : (∑ i ∈ large p, ∑ j ∈ large q, p i * q j * (2*M)) <
      ∑ i ∈ large p, ∑ j ∈ large q, p i * q j * D i j := by
    refine sum_lt_sum_of_nonempty (large_nonempty p hp) (fun i hi =>
      sum_lt_sum_of_nonempty (large_nonempty q hq) (fun j hj => ?_))
    have hpi := (mem_filter.mp hi).2
    have hqj := (mem_filter.mp hj).2
    exact mul_lt_mul_of_pos_left (hn i j hpi hqj)
      (mul_pos ((cutoff_pos I).trans_le hpi) ((cutoff_pos J).trans_le hqj))
  have hpos (i : I) (j : J) : 0 ≤ p i * q j * D i j :=
    mul_nonneg (mul_nonneg (hp0 i) (hq0 j)) (hD i j)
  have hw : (∑ i ∈ large p, ∑ j ∈ large q, p i * q j * D i j) ≤ M := by
    refine le_trans ?_ h
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (large p))
      (fun i _ _ => sum_nonneg (fun j _ => hpos i j))) ?_
    exact sum_le_sum (fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ (large q))
      (fun j _ _ => hpos i j))
  have hmass : 1 / 2 ≤ (∑ i ∈ large p, p i) * ∑ j ∈ large q, q j := by
    exact le_trans (show (1:ℝ)/2 ≤ 7/8 * (7/8) by norm_num)
      (mul_le_mul (large_mass p hp) (large_mass q hq) (by norm_num)
        (le_trans (by norm_num) (large_mass p hp)))
  have hf := mul_le_mul_of_nonneg_right hmass (show 0 ≤ 2*M by linarith)
  simp only [← sum_mul,← mul_sum] at hlt
  linarith

#print axioms large_mass
#print axioms select

end
end JointCells
