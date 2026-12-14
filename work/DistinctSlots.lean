import BlockIndex

namespace DistinctSlots
open Finset Multiplicity

def enough (a b c mb mc : ℕ) : Prop :=
  1 + (if b = a then 1 else 0) ≤ mb ∧
    1 + (if c = a then 1 else 0) + (if c = b then 1 else 0) ≤ mc

private lemma card_erase_one {N : ℕ} (x : Fin N → ℕ) (i : Fin N) (v : ℕ) :
    #((univ.filter (fun t => x t = v)).erase i) + (if v = x i then 1 else 0) = mult x v := by
  by_cases h : v = x i
  · rw [if_pos h]
    exact card_erase_add_one (mem_filter.mpr ⟨mem_univ i, h.symm⟩)
  · rw [if_neg h, add_zero, erase_eq_of_notMem]
    · rfl
    · intro hi
      exact h (mem_filter.mp hi).2.symm

private lemma card_erase_two {N : ℕ} (x : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j) (v : ℕ) :
    #(((univ.filter (fun t => x t = v)).erase i).erase j) +
      (if v = x i then 1 else 0) + (if v = x j then 1 else 0) = mult x v := by
  have h1 := card_erase_one x i v
  by_cases h : v = x j
  · rw [if_pos h]
    have hj : j ∈ (univ.filter (fun t => x t = v)).erase i :=
      mem_erase.mpr ⟨hij.symm, mem_filter.mpr ⟨mem_univ j, h.symm⟩⟩
    have h2 := card_erase_add_one hj
    omega
  · rw [if_neg h, add_zero, erase_eq_of_notMem]
    · exact h1
    · intro hj
      exact h (mem_filter.mp (mem_erase.mp hj).2).2.symm

theorem valid {N : ℕ} (x : Fin N → ℕ) (i : Fin N) (b c : ℕ) :
    enough (x i) b c (mult x b) (mult x c) ↔
      ∃ j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x j = b ∧ x k = c := by
  constructor
  · rintro ⟨hb, hc⟩
    have h1 := card_erase_one x i b
    have hpos1 : 0 < #((univ.filter (fun t => x t = b)).erase i) := by omega
    obtain ⟨j, hj⟩ := card_pos.mp hpos1
    obtain ⟨hji, hjf⟩ := mem_erase.mp hj
    have hij : i ≠ j := hji.symm
    have hjb : x j = b := (mem_filter.mp hjf).2
    have h2 := card_erase_two x hij c
    rw [hjb] at h2
    have hpos2 : 0 < #(((univ.filter (fun t => x t = c)).erase i).erase j) := by omega
    obtain ⟨k, hk⟩ := card_pos.mp hpos2
    obtain ⟨hkj, hki'⟩ := mem_erase.mp hk
    obtain ⟨hki, hkf⟩ := mem_erase.mp hki'
    exact ⟨j, k, hij, hki.symm, hkj.symm, hjb, (mem_filter.mp hkf).2⟩
  · rintro ⟨j, k, hij, hik, hjk, hjb, hkc⟩
    have h1 := card_erase_one x i b
    have h2 := card_erase_two x hij c
    rw [hjb] at h2
    have hj : j ∈ (univ.filter (fun t => x t = b)).erase i :=
      mem_erase.mpr ⟨hij.symm, mem_filter.mpr ⟨mem_univ j, hjb⟩⟩
    have hk : k ∈ ((univ.filter (fun t => x t = c)).erase i).erase j :=
      mem_erase.mpr ⟨hjk.symm, mem_erase.mpr ⟨hik.symm, mem_filter.mpr ⟨mem_univ k, hkc⟩⟩⟩
    have hpos1 : 0 < #((univ.filter (fun t => x t = b)).erase i) := card_pos.mpr ⟨j, hj⟩
    have hpos2 : 0 < #(((univ.filter (fun t => x t = c)).erase i).erase j) := card_pos.mpr ⟨k, hk⟩
    exact ⟨by omega, by omega⟩

end DistinctSlots
