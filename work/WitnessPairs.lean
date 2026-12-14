import Mathlib.Analysis.Fourier.ZMod

noncomputable section
namespace WitnessPairs
open Finset

def pairs (N : ℕ) := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≤ p.2)

theorem twice (N : ℕ) : 2 * #(pairs N) = N * (N + 1) := by
  let swapped := (pairs N).image Prod.swap
  let diag := (univ : Finset (Fin N)).image (fun x => (x, x))
  have hswap : #swapped = #(pairs N) := card_image_of_injective _ Prod.swap_injective
  have hdiag : #diag = N := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  have hunion : pairs N ∪ swapped = univ := by
    ext ⟨a, b⟩
    simp only [pairs, swapped, mem_union, mem_filter, mem_univ, true_and, mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq, iff_true]
    rcases le_total a b with h | h
    · exact Or.inl h
    · exact Or.inr ⟨b, a, h, rfl, rfl⟩
  have hinter : pairs N ∩ swapped = diag := by
    ext ⟨a, b⟩
    simp only [pairs, swapped, diag, mem_inter, mem_filter, mem_univ, true_and, mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, c, d, h2, rfl, rfl⟩
      exact ⟨c, le_antisymm h2 h1, rfl⟩
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨le_rfl, x, x, le_rfl, rfl, rfl⟩
  have hcard := card_union_add_card_inter (pairs N) swapped
  rw [hunion, hinter, hswap, hdiag] at hcard
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  rw [mul_add, mul_one]
  omega

def strict {N : ℕ} (i : Fin N) :=
  (univ : Finset (Fin N × Fin N)).filter (fun p => i ≠ p.1 ∧ i ≠ p.2 ∧ p.1 < p.2)

theorem twice_strict {N : ℕ} (i : Fin N) : 2 * #(strict i) = (N - 1) * (N - 2) := by
  let S : Finset (Fin N) := univ.erase i
  let swapped := (strict i).image Prod.swap
  let diag := S.image (fun x => (x, x))
  have hS : #S = N - 1 := by
    simp [S]
  have hswap : #swapped = #(strict i) := card_image_of_injective _ Prod.swap_injective
  have hdiag : #diag = N - 1 := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hS]
  have hdisj1 : Disjoint (strict i) swapped := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [strict, swapped, mem_filter, mem_univ, true_and, mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨c, d, ⟨_, _, hlt⟩, rfl, rfl⟩
    exact lt_asymm h1.2.2 hlt
  have hdisj2 : Disjoint (strict i ∪ swapped) diag := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [strict, swapped, diag, mem_union, mem_filter, mem_univ, true_and, mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨x, _, rfl, rfl⟩
    rcases h1 with ⟨_, _, hlt⟩ | ⟨c, d, ⟨_, _, hlt⟩, rfl, heq⟩
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ (heq ▸ hlt)
  have hunion : (strict i ∪ swapped) ∪ diag = S ×ˢ S := by
    ext ⟨a, b⟩
    simp only [strict, swapped, diag, S, mem_union, mem_filter, mem_univ, true_and, mem_image,
      mem_product, mem_erase, and_true, Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ((⟨ha, hb, _⟩ | ⟨c, d, ⟨hc, hd, _⟩, rfl, rfl⟩) | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨ha.symm, hb.symm⟩
      · exact ⟨hd.symm, hc.symm⟩
      · exact ⟨hx, hx⟩
    · rintro ⟨ha, hb⟩
      rcases lt_trichotomy a b with h | rfl | h
      · exact Or.inl (Or.inl ⟨ha.symm, hb.symm, h⟩)
      · exact Or.inr ⟨a, ha, rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨b, a, ⟨hb.symm, ha.symm, h⟩, rfl, rfl⟩)
  have hcard : #(strict i) + #(strict i) + (N - 1) = (N - 1) * (N - 1) := by
    have h1 := card_union_of_disjoint hdisj2
    rw [card_union_of_disjoint hdisj1, hunion, card_product, hswap, hdiag, hS] at h1
    exact h1.symm
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases n with
    | zero =>
      simp only [Nat.add_sub_cancel, zero_mul] at hcard ⊢
      omega
    | succ m =>
      have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      simp only [Nat.add_sub_cancel] at hcard
      have hsub : m + 1 + 1 - 2 = m := by omega
      rw [Nat.add_sub_cancel, hsub]
      omega

end WitnessPairs
