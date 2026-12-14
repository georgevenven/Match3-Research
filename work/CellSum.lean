import SparseCells

/-!
From ordinal slots back to distinct values. The statement permits
empty slots and any score that vanishes on a zero multiplicity.
-/
noncomputable section
namespace CellSum
open Finset BlockShape BlockIndex Multiplicity SparseRank SparseCells
variable {N L g : ℕ} [NeZero N]

theorem per_slot (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hg : g < groups #(support x)) (t : ℕ)
    (f : ℕ → ℕ → ℕ) (hz : ∀ b, f b 0 = 0) :
    let z := block L (ranked x) g t
    f z.tok z.count = ∑ b ∈ support x,
      if group (support x) b = g ∧ off (support x) b = t then f b (mult x b) else 0 := by
  dsimp only
  by_cases h : 0 < (block L (ranked x) g t).count
  · obtain ⟨j,hg',ht',he⟩ := block_hit hl hn x hg h
    rw [he,sum_eq_single_of_mem (x j) (BlockIndex.mem x j), if_pos ⟨hg',ht'⟩]
    intro a ha hne
    exact if_neg fun h' => hne (slot_unique ha (BlockIndex.mem x j)
      (h'.1.trans hg'.symm) (h'.2.trans ht'.symm))
  · rw [Nat.eq_zero_of_not_pos h,hz]
    symm
    refine sum_eq_zero fun b hb => if_neg ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rintro ⟨rfl,rfl⟩
    rw [block_eq hl hn] at h
    exact h (Multiplicity.positive x (x j) (BlockIndex.mem x j))

theorem expand (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hg : g < groups #(support x))
    (f : ℕ → ℕ → ℕ) (hz : ∀ b, f b 0 = 0) :
    (∑ t ∈ range (width #(support x)),
      let z := block L (ranked x) g t
      f z.tok z.count) = ∑ b ∈ support x,
        if group (support x) b = g then f b (mult x b) else 0 := by
  simp only [per_slot hl hn x hg _ f hz]
  rw [sum_comm]
  apply sum_congr rfl; intro b hb
  rw [sum_eq_single_of_mem (off (support x) b) (mem_range.mpr (in_slot hb))]
  · simp
  intro t _ ht
  exact if_neg fun h => ht h.2.symm

end CellSum
