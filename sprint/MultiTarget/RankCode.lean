import Mathlib.Analysis.Fourier.ZMod

namespace RankCode

open Finset

noncomputable section

theorem code {X : Type} [Fintype X] (y : X → ℝ) (q : ℝ → ℝ) (hq : Monotone q) (p : ℕ)
    (hp : #(univ.image (fun x => q (y x))) ≤ 2^p) :
    ∃ (v : X → ℕ) (r : ℕ → ℝ),
      (∀ x, v x < 2^p) ∧
      (∀ x, r (v x) = q (y x)) ∧
      (∀ t : ℕ, ∃ b : ℝ, ∀ x, t ≤ v x ↔ b ≤ y x) := by
  classical
  let S : Finset ℝ := univ.image (fun x => q (y x))
  let v : X → ℕ := fun x => #(S.filter (fun z => z < q (y x)))
  have hmem : ∀ x, q (y x) ∈ S := fun x => mem_image_of_mem _ (mem_univ x)
  have hstrict : ∀ x₁ x₂, q (y x₁) < q (y x₂) → v x₁ < v x₂ := by
    intro x₁ x₂ hlt
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 hlt⟩
    · intro heq
      have h1 : q (y x₁) ∈ S.filter (fun z => z < q (y x₂)) :=
        mem_filter.mpr ⟨hmem x₁, hlt⟩
      rw [← heq, mem_filter] at h1
      exact lt_irrefl _ h1.2
  have hmono : ∀ x₁ x₂, q (y x₁) ≤ q (y x₂) → v x₁ ≤ v x₂ := by
    intro x₁ x₂ hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Nat.le_of_lt (hstrict x₁ x₂ hlt)
    · simp only [v, heq, le_refl]
  have hinj : ∀ x₁ x₂, v x₁ = v x₂ → q (y x₁) = q (y x₂) := by
    intro x₁ x₂ heq
    rcases lt_trichotomy (q (y x₁)) (q (y x₂)) with hlt | h | hgt
    · exact absurd heq (Nat.ne_of_lt (hstrict x₁ x₂ hlt))
    · exact h
    · exact absurd heq.symm (Nat.ne_of_lt (hstrict x₂ x₁ hgt))
  let r : ℕ → ℝ := fun k =>
    if h : ∃ x : X, v x = k then q (y (Classical.choose h)) else 0
  refine ⟨v, r, ?_, ?_, ?_⟩
  · intro x
    have hltS : v x < #S := by
      apply card_lt_card
      rw [ssubset_iff_subset_ne]
      refine ⟨filter_subset _ S, ?_⟩
      intro heq
      have h1 : q (y x) ∈ S := hmem x
      rw [← heq, mem_filter] at h1
      exact lt_irrefl _ h1.2
    exact lt_of_lt_of_le hltS hp
  · intro x
    have hex : ∃ x' : X, v x' = v x := ⟨x, rfl⟩
    simp only [r, dite_eq_left hex]
    exact hinj (Classical.choose hex) x (Classical.choose_spec hex)
  · intro t
    by_cases huniv : (univ : Finset X).Nonempty
    · let T : Finset X := univ.filter (fun x => t ≤ v x)
      by_cases hT : T.Nonempty
      · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := exists_min_image T y hT
        refine ⟨y x₀, fun x => ⟨fun htx => ?_, fun hy => ?_⟩⟩
        · exact hx₀_min x (mem_filter.mpr ⟨mem_univ x, htx⟩)
        · have hx₀t : t ≤ v x₀ := (mem_filter.mp hx₀_mem).2
          exact le_trans hx₀t (hmono x₀ x (hq hy))
      · obtain ⟨x₁, -, hx₁_max⟩ := exists_max_image univ y huniv
        refine ⟨y x₁ + 1, fun x => ⟨fun htx => ?_, fun hy => ?_⟩⟩
        · exfalso
          exact hT ⟨x, mem_filter.mpr ⟨mem_univ x, htx⟩⟩
        · exfalso
          have hle : y x ≤ y x₁ := hx₁_max x (mem_univ x)
          linarith
    · refine ⟨0, fun x => ?_⟩
      exfalso
      exact huniv ⟨x, mem_univ x⟩

end

end RankCode
