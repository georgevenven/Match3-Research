import Mathlib.Analysis.Fourier.ZMod

namespace MedianSplit
open Finset

theorem split {α : Type} [DecidableEq α] (A : Finset α) (f : α → ℝ) (hA : 2 ≤ #A) :
    ∃ (A₀ A₁ : Finset α) (w : ℝ),
      Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = A ∧
      3 * #A₀ ≤ 2 * #A ∧ 3 * #A₁ ≤ 2 * #A ∧
      (∀ a ∈ A₀, f a ≤ w) ∧ (∀ a ∈ A₁, w ≤ f a) := by
  have hk : #A / 2 ≤ #A := Nat.div_le_self #A 2
  have hne : (A.powersetCard (#A / 2)).Nonempty :=
    powersetCard_nonempty.mpr hk
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ :=
    exists_min_image (A.powersetCard (#A / 2)) (fun s => ∑ x ∈ s, f x) hne
  rw [mem_powersetCard] at hA₀_mem
  obtain ⟨hA₀_sub, hA₀_card⟩ := hA₀_mem
  have hA₀_ne : A₀.Nonempty := card_pos.mp (by omega)
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := exists_max_image A₀ f hA₀_ne
  refine ⟨A₀, A \ A₀, f a₀, disjoint_sdiff, union_sdiff_of_subset hA₀_sub, ?_, ?_, ha₀_max, ?_⟩
  · omega
  · rw [card_sdiff_of_subset hA₀_sub]
    omega
  · intro b hb
    rw [mem_sdiff] at hb
    obtain ⟨hbA, hbA₀⟩ := hb
    have hb_erase : b ∉ A₀.erase a₀ := fun h => hbA₀ (mem_of_mem_erase h)
    have hs_mem : insert b (A₀.erase a₀) ∈ A.powersetCard (#A / 2) := by
      rw [mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hbA
        · exact hA₀_sub (mem_of_mem_erase hx')
      · rw [card_insert_of_notMem hb_erase, card_erase_of_mem ha₀_mem]
        omega
    have hle := hA₀_min (insert b (A₀.erase a₀)) hs_mem
    rw [sum_insert hb_erase] at hle
    have hsum : ∑ x ∈ A₀.erase a₀, f x + f a₀ = ∑ x ∈ A₀, f x :=
      sum_erase_add A₀ f ha₀_mem
    linarith

end MedianSplit
