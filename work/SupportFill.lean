import Mathlib.Analysis.Fourier.ZMod

/-!
Filling a length-`N` sequence from a support `S` with prescribed initial entry `a ∈ S`
and at least three occurrences of every element of `S` in the remaining positions.
-/
noncomputable section
namespace SupportFill
open Finset

theorem fill {A : Type} {N : ℕ} [NeZero N] (S : Finset A) (a : A) (ha : a ∈ S)
    (hN : 3 * #S + 1 ≤ N) :
    ∃ x : Fin N → A, x 0 = a ∧ (∀ i, x i ∈ S) ∧
      ∀ (i : Fin N) (b c : A), b ∈ S → c ∈ S →
        ∃ j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x j = b ∧ x k = c := by
  classical
  have hcard : Fintype.card (↥S × Fin 3) ≤ Fintype.card (Fin (N - 1)) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let pos : ↥S × Fin 3 → Fin N := fun p => ⟨(e p).val + 1, by omega⟩
  have hpos_inj : Function.Injective pos := by
    intro p q h
    apply e.injective
    apply Fin.ext
    have hval := congrArg Fin.val h
    dsimp [pos] at hval
    omega
  have hpos_ne_zero : ∀ p, pos p ≠ 0 := by
    intro p h
    have hval := congrArg Fin.val h
    simp [pos] at hval
  let x : Fin N → A := fun idx =>
    if h : ∃ p : ↥S × Fin 3, pos p = idx then (Classical.choose h).1.1 else a
  have hx0 : x 0 = a := by
    dsimp [x]
    rw [dif_neg]
    rintro ⟨p, hp⟩
    exact hpos_ne_zero p hp
  have hxS : ∀ i, x i ∈ S := by
    intro i
    dsimp [x]
    split_ifs with h
    · exact (Classical.choose h).1.2
    · exact ha
  have hxpos : ∀ p : ↥S × Fin 3, x (pos p) = p.1.1 := by
    intro p
    dsimp [x]
    have h : ∃ q : ↥S × Fin 3, pos q = pos p := ⟨p, rfl⟩
    rw [dif_pos h]
    have heq : Classical.choose h = p := hpos_inj (Classical.choose_spec h)
    rw [heq]
  refine ⟨x, hx0, hxS, ?_⟩
  intro i b c hb hc
  have hj_ex : ∃ r : Fin 3, i ≠ pos (⟨b, hb⟩, r) := by
    by_contra h
    push_neg at h
    have h01 : pos (⟨b, hb⟩, 0) = pos (⟨b, hb⟩, 1) := (h 0).symm.trans (h 1)
    have : (0 : Fin 3) = 1 := congrArg Prod.snd (hpos_inj h01)
    omega
  obtain ⟨rb, hrb⟩ := hj_ex
  set j := pos (⟨b, hb⟩, rb)
  have hk_ex : ∃ r : Fin 3, i ≠ pos (⟨c, hc⟩, r) ∧ j ≠ pos (⟨c, hc⟩, r) := by
    by_contra h
    push_neg at h
    have hall : ∀ r : Fin 3, pos (⟨c, hc⟩, r) = i ∨ pos (⟨c, hc⟩, r) = j := by
      intro r
      by_cases hi : i = pos (⟨c, hc⟩, r)
      · exact Or.inl hi.symm
      · exact Or.inr (h r hi).symm
    have hneq : ∀ r s : Fin 3, r ≠ s → pos (⟨c, hc⟩, r) ≠ pos (⟨c, hc⟩, s) := by
      intro r s hrs heq
      exact hrs (congrArg Prod.snd (hpos_inj heq))
    rcases hall 0 with h0 | h0 <;> rcases hall 1 with h1 | h1 <;> rcases hall 2 with h2 | h2
    · exact hneq 0 1 (by decide) (h0.trans h1.symm)
    · exact hneq 0 1 (by decide) (h0.trans h1.symm)
    · exact hneq 0 2 (by decide) (h0.trans h2.symm)
    · exact hneq 1 2 (by decide) (h1.trans h2.symm)
    · exact hneq 1 2 (by decide) (h1.trans h2.symm)
    · exact hneq 0 2 (by decide) (h0.trans h2.symm)
    · exact hneq 0 1 (by decide) (h0.trans h1.symm)
    · exact hneq 0 1 (by decide) (h0.trans h1.symm)
  obtain ⟨rc, hrc1, hrc2⟩ := hk_ex
  exact ⟨j, pos (⟨c, hc⟩, rc), hrb, hrc1, hrc2, hxpos _, hxpos _⟩

end SupportFill
