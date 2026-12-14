import Mathlib.Analysis.Fourier.ZMod

namespace DisjointCounts

open Finset

variable {n : ℕ}

abbrev Bits (n : ℕ) := Fin n → Bool

def meets (a b : Bits n) : Prop := ∃ i, a i = true ∧ b i = true

noncomputable def disjointPairs (A B : Finset (Bits n)) : Finset (Bits n × Bits n) := by
  classical
  exact (A ×ˢ B).filter (fun z => ¬ meets z.1 z.2)

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

theorem all_count (n : ℕ) : #(disjointPairs (univ : Finset (Bits n)) univ) = 3 ^ n := by
  have hcard : #(disjointPairs (univ : Finset (Bits n)) univ) = #(univ : Finset (Fin n → Fin 3)) := by
    refine Finset.card_nbij'
      (fun z i => if z.1 i then (1 : Fin 3) else if z.2 i then 2 else 0)
      (fun w => (fun i => decide (w i = 1), fun i => decide (w i = 2)))
      ?_ ?_ ?_ ?_
    · intro z _
      exact mem_univ _
    · intro w _
      classical
      simp only [disjointPairs, mem_coe, mem_filter, mem_product, mem_univ, true_and, meets,
        not_exists]
      intro i ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2
      rw [h1] at h2
      omega
    · intro z hz
      classical
      simp only [disjointPairs, mem_coe, mem_filter, mem_product, mem_univ, true_and, meets,
        not_exists] at hz
      rcases z with ⟨a, b⟩
      ext i
      · cases ha : a i <;> cases hb : b i <;> simp [ha, hb]
      · have hnot := hz i
        cases ha : a i <;> cases hb : b i <;> simp_all
    · intro w _
      funext i
      dsimp only
      exact (show ∀ x : Fin 3, (if decide (x = 1) then 1 else if decide (x = 2) then 2 else 0) = x from by decide) (w i)
  rw [hcard, Finset.card_univ]
  simp

theorem rectangle (A B : Finset (Bits n)) (h : ∀ a ∈ A, ∀ b ∈ B, ¬ meets a b) :
    #A * #B ≤ 2 ^ n := by
  let f : Bits n × Bits n → Bits n := fun z i => z.1 i || z.2 i
  have hinj : Set.InjOn f (A ×ˢ B : Finset (Bits n × Bits n)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [mem_coe, mem_product] at hz₁ hz₂
    rcases z₁ with ⟨a₁, b₁⟩
    rcases z₂ with ⟨a₂, b₂⟩
    rcases hz₁ with ⟨ha₁, hb₁⟩
    rcases hz₂ with ⟨ha₂, hb₂⟩
    have h12 : ∀ i, ¬ (a₁ i = true ∧ b₂ i = true) := fun i hi => h a₁ ha₁ b₂ hb₂ ⟨i, hi⟩
    have h21 : ∀ i, ¬ (a₂ i = true ∧ b₁ i = true) := fun i hi => h a₂ ha₂ b₁ hb₁ ⟨i, hi⟩
    ext i
    · have hi := congrFun hEq i
      dsimp [f] at hi
      have h12i := h12 i
      have h21i := h21 i
      cases ha1 : a₁ i <;> cases ha2 : a₂ i <;> cases hb1 : b₁ i <;> cases hb2 : b₂ i <;>
        simp_all
    · have hi := congrFun hEq i
      dsimp [f] at hi
      have h12i := h12 i
      have h21i := h21 i
      cases ha1 : a₁ i <;> cases ha2 : a₂ i <;> cases hb1 : b₁ i <;> cases hb2 : b₂ i <;>
        simp_all
  have h1 : #A * #B = #((A ×ˢ B).image f) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  rw [h1]
  calc
    #((A ×ˢ B).image f) ≤ #(univ : Finset (Bits n)) := Finset.card_le_univ _
    _ = Fintype.card (Bits n) := Finset.card_univ
    _ = 2 ^ n := card_bits n

end DisjointCounts
