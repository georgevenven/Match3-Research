import DigitJob
import UniqueRank

/-!
Exact width, head count, and parameter budget for the parallel digit-job
and unique-rank layers.
-/

namespace DigitBudget

abbrev Jobs := Fin 3 × DigitJob.Kind

def width (K L : ℕ) :=
  max
    (Fintype.card (GatherMatrix.Feature (FiveRank.Head L) (FiveWire.Col 2)) +
      Fintype.card (GatherMatrix.Feature Bool (PaletteLayer.Col K)))
    (max (Fintype.card (Jobs × ChannelIdentity.Ch K × WireCount.Feature 3 L))
      (max (Fintype.card (Jobs × WireCount.Inner L))
        (Fintype.card (Jobs × ChannelIdentity.Ch K × WireCount.Out 3 L))))

def heads (L : ℕ) :=
  max (Fintype.card (FiveRank.Head L) + Fintype.card Bool)
    (Fintype.card (Jobs × WireCount.Head 3 L))

def cost (K L : ℕ) := width K L * (768 * L) * heads L * 3

private lemma card_kind : Fintype.card DigitJob.Kind = 3 := by
  decide

theorem dimensions (K L : ℕ) (hL : 2 ≤ L) :
    width K L = 9 * (K + 1) * (864 * L + 21) ∧ heads L = 9 * (288 * L + 7) := by
  have h1 : Fintype.card (GatherMatrix.Feature (FiveRank.Head L) (FiveWire.Col 2)) =
      51 * L + 51 := by
    rw [GatherMatrix.dimension, FiveWire.card]
    simp only [FiveRank.Head, Fintype.card_option, Fintype.card_fin]
    ring
  have h2 : Fintype.card (GatherMatrix.Feature Bool (PaletteLayer.Col K)) = 4 * K + 14 := by
    rw [GatherMatrix.dimension]
    simp only [PaletteLayer.Col, Fintype.card_bool, Fintype.card_option, Fintype.card_fin]
    ring
  have h3 : Fintype.card (Jobs × ChannelIdentity.Ch K × WireCount.Feature 3 L) =
      9 * (K + 1) * (9 * L + 22) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, WireCount.card_feature]
    simp only [ChannelIdentity.Ch, Fintype.card_option, Fintype.card_fin, card_kind]
    ring
  have h4 : Fintype.card (Jobs × WireCount.Inner L) = 9 * (L + 3) := by
    rw [Fintype.card_prod, WireCount.card_inner]
    simp only [Jobs, Fintype.card_prod, Fintype.card_fin, card_kind]
  have h5 : Fintype.card (Jobs × ChannelIdentity.Ch K × WireCount.Out 3 L) =
      9 * (K + 1) * (864 * L + 21) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, WireCount.card_out]
    simp only [ChannelIdentity.Ch, Fintype.card_option, Fintype.card_fin, card_kind]
    ring
  have h6 : Fintype.card (FiveRank.Head L) + Fintype.card Bool = L + 3 := by
    simp only [FiveRank.Head, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  have h7 : Fintype.card (Jobs × WireCount.Head 3 L) = 9 * (288 * L + 7) := by
    rw [Fintype.card_prod, WireCount.card_head]
    simp only [Jobs, Fintype.card_prod, Fintype.card_fin, card_kind]
  constructor
  · unfold width
    rw [h1, h2, h3, h4, h5]
    have ha : 51 * L + 51 + (4 * K + 14) ≤ 9 * (K + 1) * (864 * L + 21) := by nlinarith
    have hb : 9 * (K + 1) * (9 * L + 22) ≤ 9 * (K + 1) * (864 * L + 21) := by nlinarith
    have hc : 9 * (L + 3) ≤ 9 * (K + 1) * (864 * L + 21) := by nlinarith
    rw [max_eq_right hc, max_eq_right hb, max_eq_right ha]
  · unfold heads
    rw [h6, h7]
    exact max_eq_right (by omega)

theorem bound (K L : ℕ) (hL : 2 ≤ L) :
    cost K L ≤ 50000000000 * (K + 1) * L ^ 3 := by
  obtain ⟨hw, hh⟩ := dimensions K L hL
  have h1 : 2 * (864 * L + 21) ≤ 1749 * L := by omega
  have h2 : 2 * (288 * L + 7) ≤ 583 * L := by omega
  calc
    cost K L = 46656 * (K + 1) * L * (2 * (864 * L + 21)) * (2 * (288 * L + 7)) := by
      rw [cost, hw, hh]
      ring
    _ ≤ 46656 * (K + 1) * L * (1749 * L) * (583 * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 47573583552 * (K + 1) * L ^ 3 := by ring
    _ ≤ 50000000000 * (K + 1) * L ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

end DigitBudget
