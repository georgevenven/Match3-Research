import MomentStack
import UniqueRank

/-! Only the value coordinates scale with the support bound. -/
namespace MomentBudget
open DigitJob (Kind)

def width (S L : ℕ) :=
  max (Fintype.card (GatherMatrix.Feature (FiveRank.Head L) (FiveWire.Col 2)))
    (max (Fintype.card (Kind × ChannelIdentity.Ch (2*S) × WireCount.Feature 1 L))
      (max (Fintype.card (Kind × WireCount.Inner L))
        (Fintype.card (Kind × ChannelIdentity.Ch (2*S) × WireCount.Out 1 L))))

def heads (L : ℕ) :=
  max (Fintype.card (FiveRank.Head L))
    (Fintype.card (Kind × WireCount.Head 1 L))

def cost (S L : ℕ) := width S L * (768 * L) * heads L * 3

private lemma card_kind : Fintype.card Kind = 3 := by decide

theorem dimensions (S L : ℕ) (hL : 2 ≤ L) :
    width S L = 3 * (2*S+1) * (288*L+9) ∧ heads L = 3 * (96*L+3) := by
  have h1 : Fintype.card (GatherMatrix.Feature (FiveRank.Head L) (FiveWire.Col 2)) =
      51 * L + 51 := by
    rw [GatherMatrix.dimension, FiveWire.card]
    simp only [FiveRank.Head, Fintype.card_option, Fintype.card_fin]
    ring
  have h2 : Fintype.card (Kind × ChannelIdentity.Ch (2*S) × WireCount.Feature 1 L) =
      3 * (2*S+1) * (3*L+10) := by
    rw [Fintype.card_prod, Fintype.card_prod, WireCount.card_feature]
    simp only [ChannelIdentity.Ch, Fintype.card_option, Fintype.card_fin, card_kind]
    ring
  have h3 : Fintype.card (Kind × WireCount.Inner L) = 3 * (L+3) := by
    rw [Fintype.card_prod, WireCount.card_inner, card_kind]
  have h4 : Fintype.card (Kind × ChannelIdentity.Ch (2*S) × WireCount.Out 1 L) =
      3 * (2*S+1) * (288*L+9) := by
    rw [Fintype.card_prod, Fintype.card_prod, WireCount.card_out]
    simp only [ChannelIdentity.Ch, Fintype.card_option, Fintype.card_fin, card_kind]
    ring
  constructor
  · rw [width,h1,h2,h3,h4]
    have ha : 51 * L + 51 ≤ 3 * (2*S+1) * (288*L+9) := by nlinarith
    have hb : 3 * (2*S+1) * (3*L+10) ≤ 3 * (2*S+1) * (288*L+9) :=
      Nat.mul_le_mul_left _ (by omega)
    have hc : 3 * (L+3) ≤ 3 * (2*S+1) * (288*L+9) := by nlinarith
    rw [max_eq_right hc,max_eq_right hb,max_eq_right ha]
  · rw [heads,Fintype.card_prod,WireCount.card_head,card_kind]
    simp only [FiveRank.Head,Fintype.card_option,Fintype.card_fin]
    omega

theorem bound (S L : ℕ) (hL : 2 ≤ L) :
    cost S L ≤ 1200000000 * (S+1) * L^3 := by
  obtain ⟨hw,hh⟩ := dimensions S L hL
  calc
    cost S L = 5184 * (2*S+1) * L * (2*(288*L+9)) * (2*(96*L+3)) := by
      rw [cost,hw,hh]
      ring
    _ ≤ 5184 * (2*(S+1)) * L * (585*L) * (195*L) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
        (by omega)) (by omega)
    _ = 1182729600 * (S+1) * L^3 := by ring
    _ ≤ _ := by gcongr; norm_num

end MomentBudget
