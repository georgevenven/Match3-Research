import Packed

/-! Public position split used by both attention layers. -/
noncomputable section
open Finset
namespace Balanced

structure Groups (N : ℕ) extends Packed.Split N where
  left_big : N ≤ 3 * #left
  right_big : N ≤ 3 * #right

variable {N : ℕ}

def halves (hn : 2 ≤ N) : Groups N := by
  let g := Iio (⟨N/2, by omega⟩ : Fin N)
  have hl : #g = N/2 := Fin.card_Iio _
  have hr : #gᶜ = N - N/2 := by rw [card_compl, Fintype.card_fin, hl]
  refine ⟨⟨g, gᶜ, ?_, union_compl g, ?_, ?_⟩, ?_, ?_⟩
  · exact disjoint_compl_right
  · rw [Nat.cast_pos]; omega
  · rw [Nat.cast_pos]; omega
  · change N ≤ 3 * #g
    omega
  · change N ≤ 3 * #gᶜ
    omega

theorem card_pair (g : Groups N) : #g.left + #g.right = N := by
  rw [← card_union_of_disjoint g.disjoint, g.cover, card_fin]

theorem one_le {s : Finset (Fin N)} (h : 0 < (#s : ℝ)) : 1 ≤ (#s : ℝ) := by
  rw [Nat.cast_pos] at h
  exact_mod_cast h

end Balanced
