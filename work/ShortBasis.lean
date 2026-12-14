import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Combinatorics.Additive.Dissociation

namespace ShortBasis
open Finset

theorem exists_basis (A : Type) [AddCommGroup A] [Fintype A] :
    ∃ (s : Finset A) (ε : A → A → ℤ),
      2 ^ #s ≤ Fintype.card A ∧
      (∀ x a, ε x a = -1 ∨ ε x a = 0 ∨ ε x a = 1) ∧
      ∀ x, ∑ a ∈ s, ε x a • a = x := by
  classical
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  have hdiss : ∀ s' : Finset A, s' ⊆ (univ : Finset A) →
      AddDissociated (s' : Set A) → #s' ≤ Nat.log 2 (Fintype.card A) := by
    intro s' _ hs'
    have hinj : Set.InjOn (fun t : Finset A => ∑ x ∈ t, x) (s'.powerset : Set (Finset A)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : (t₁ : Set A) ⊆ (s' : Set A) := by
        simpa [mem_coe, mem_powerset] using ht₁
      have ht₂' : (t₂ : Set A) ⊆ (s' : Set A) := by
        simpa [mem_coe, mem_powerset] using ht₂
      exact hs' ht₁' ht₂' heq
    have hpow : 2 ^ #s' ≤ Fintype.card A := by
      calc
        2 ^ #s' = #s'.powerset := (card_powerset s').symm
        _ = #(s'.powerset.image (fun t => ∑ x ∈ t, x)) := (card_image_of_injOn hinj).symm
        _ ≤ Fintype.card A := card_le_univ _
    exact Nat.le_log_of_pow_le (by decide) hpow
  obtain ⟨s, -, hcard, hspan⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated (s := (univ : Finset A))
      (d := Nat.log 2 (Fintype.card A)) hdiss
  have h2s : 2 ^ #s ≤ Fintype.card A :=
    (Nat.pow_le_pow_right (by decide) hcard).trans (Nat.pow_log_le_self 2 hpos.ne')
  have hmem : ∀ x : A, ∃ f : A → ℤ,
      (∀ a, f a = -1 ∨ f a = 0 ∨ f a = 1) ∧ ∑ a ∈ s, f a • a = x := fun x =>
    mem_addSpan.mp (hspan (mem_univ x))
  choose ε hε hsum using hmem
  exact ⟨s, ε, h2s, hε, hsum⟩

end ShortBasis
