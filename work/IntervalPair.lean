import Mathlib.Analysis.Fourier.ZMod

namespace IntervalPair

theorem force {w d : ℕ} (hw : 0 < w) (u : Fin d → ℕ)
    (hu : ∀ j, u j = 0 ∨ (2 * w < u j ∧ u j < 3 * w) ∨ (3 * w < u j ∧ u j < 4 * w))
    (he : ∑ j, u j = 6 * w) :
    ∃ l r : Fin d, 2 * w < u l ∧ u l < 3 * w ∧ 3 * w < u r ∧ u r < 4 * w ∧ u l + u r = 6 * w := by
  have hgt : ∀ j, u j ≠ 0 → 2 * w < u j ∧ u j < 4 * w := by
    intro j hj
    rcases hu j with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h0 hj
    · omega
    · omega
  have hsum0 : ∑ j ∈ (Finset.univ : Finset (Fin d)), u j ≠ 0 := by
    rw [he]
    omega
  obtain ⟨i, hi, hui⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
  have h1 : ∑ j ∈ Finset.univ.erase i, u j + u i = 6 * w := by
    rw [Finset.sum_erase_add _ _ hi]
    exact he
  have hsum1 : ∑ j ∈ Finset.univ.erase i, u j ≠ 0 := by
    have := hgt i hui
    omega
  obtain ⟨k, hk, huk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum1
  have h2 : ∑ j ∈ (Finset.univ.erase i).erase k, u j + u k + u i = 6 * w := by
    rw [Finset.sum_erase_add _ _ hk]
    exact h1
  have hrem0 : ∑ j ∈ (Finset.univ.erase i).erase k, u j = 0 := by
    by_contra hne
    obtain ⟨m, hm, hum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hmle : u m ≤ ∑ j ∈ (Finset.univ.erase i).erase k, u j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    have hi' := hgt i hui
    have hk' := hgt k huk
    have hm' := hgt m hum
    omega
  have hik : u i + u k = 6 * w := by omega
  rcases hu i with h0 | ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
  · exact absurd h0 hui
  · rcases hu k with h0 | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
    · exact absurd h0 huk
    · omega
    · exact ⟨i, k, hi1, hi2, hk1, hk2, hik⟩
  · rcases hu k with h0 | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
    · exact absurd h0 huk
    · exact ⟨k, i, hk1, hk2, hi1, hi2, by omega⟩
    · omega

end IntervalPair
