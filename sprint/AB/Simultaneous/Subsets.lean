import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Average a signed estimate over every k-subset of inner indices. -/

namespace Simultaneous
open Finset
noncomputable section
variable {K : Type*} [Fintype K] [DecidableEq K]

def choices (K : Type*) [Fintype K] (k : ℕ) := (univ : Finset K).powersetCard k

lemma sum_missing (k : ℕ) (a : K → ℝ) :
    (∑ L ∈ choices K k, ∑ i ∈ univ \ L, a i) =
      (Nat.choose (Fintype.card K - 1) k : ℝ) * ∑ i, a i := by
  have hU (L : Finset K) : univ \ L = univ.filter (fun i => i ∉ L) := by ext; simp
  have hc (i : K) :
      (choices K k).filter (fun L => i ∉ L) = (univ.erase i).powersetCard k := by
    ext L
    simp only [choices,mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · intro h
      refine ⟨fun j hj => mem_erase.mpr ⟨?_,mem_univ _⟩,h.1⟩
      exact fun hji => h.2 (hji ▸ hj)
    · intro h
      exact ⟨h.2,fun hi => notMem_erase i univ (h.1 hi)⟩
  simp_rw [hU,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_filter,hc,sum_const,nsmul_eq_mul,card_powersetCard,card_erase_of_mem (mem_univ i),
    card_univ]

lemma sum_included (k : ℕ) (a : K → ℝ) :
    (∑ L ∈ choices K k, ∑ i ∈ L, a i) =
      (((choices K k).card : ℝ) - Nat.choose (Fintype.card K - 1) k) * ∑ i, a i := by
  have he (L : Finset K) : ∑ i ∈ L, a i = (∑ i, a i) - ∑ i ∈ univ \ L, a i := by
    exact eq_sub_of_add_eq' (sum_sdiff (subset_univ L))
  rw [sum_congr rfl (fun L _ => he L),sum_sub_distrib,sum_const,nsmul_eq_mul,sum_missing]
  ring

lemma count_missing (K : Type*) [Fintype K] [DecidableEq K] {k : ℕ} (hk : k ≤ Fintype.card K) :
    (Nat.choose (Fintype.card K - 1) k : ℝ) * Fintype.card K =
    ((choices K k).card : ℝ) * ((Fintype.card K : ℝ) - k) := by
  have ht := sum_missing k (fun _ : K => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,card_sdiff_of_subset (subset_univ _)] at ht
  have he : (∑ L ∈ choices K k, ((Fintype.card K - L.card : ℕ) : ℝ)) =
      (∑ _ ∈ choices K k, ((Fintype.card K : ℝ) - k)) := by
    refine sum_congr rfl (fun L hL => ?_)
    rw [(mem_powersetCard.mp hL).2,Nat.cast_sub hk]
  rw [he,sum_const,nsmul_eq_mul] at ht
  exact ht.symm

def anchorFactor (n k : ℕ) : ℝ := (2 * (k : ℝ)) / ((k - (2:ℝ)) * ((n : ℝ) - k))

theorem average_anchors (k : ℕ) (hk : 2 < k) (hn : k < Fintype.card K)
    (a d : K → ℝ)
    (h : ∀ L : Finset K, L.card = k →
      |(k - (2:ℝ)) * ∑ i ∈ univ \ L, a i| ≤ 2 * ∑ i ∈ L, d i) :
    |∑ i, a i| ≤ anchorFactor (Fintype.card K) k * ∑ i, d i := by
  let m : ℝ := (choices K k).card
  let n : ℝ := Fintype.card K
  let r : ℝ := Nat.choose (Fintype.card K - 1) k
  have hm : 0 < m := by
    have hne : (choices K k).Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; exact hn.le)
    exact Nat.cast_pos.mpr (card_pos.mpr hne)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hk' : 0 < (k - (2:ℝ)) := sub_pos.mpr (by exact_mod_cast hk)
  have hnk : 0 < n - k := sub_pos.mpr (by dsimp [n]; exact_mod_cast hn)
  have hn' : 0 < n := by linarith
  have hs := (abs_sum_le_sum_abs (fun L : Finset K => (k - (2:ℝ)) * ∑ i ∈ univ \ L, a i)
    (choices K k)).trans (sum_le_sum (fun L hL => h L (mem_powersetCard.mp hL).2))
  rw [← mul_sum,← mul_sum,sum_missing,sum_included,abs_mul,abs_mul,abs_of_pos hk',
    abs_of_nonneg hr] at hs
  have hc : r * n = m * (n-k) := count_missing K hn.le
  have hc' : (m-r)*n = m*k := by linarith
  have hb := mul_le_mul_of_nonneg_right hs hn'.le
  change (k - (2:ℝ)) * (r * |∑ i, a i|) * n ≤ 2 * ((m-r) * ∑ i, d i) * n at hb
  rw [anchorFactor,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hk' hnk)]
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = (k - (2:ℝ)) * ((r*n) * |∑ i, a i|) := by rw [hc]; dsimp [n]; ring
    _ ≤ 2 * (((m-r)*n) * ∑ i, d i) := by linarith only [hb]
    _ = _ := by rw [hc']; ring

#print axioms sum_missing
#print axioms average_anchors

end
end Simultaneous
