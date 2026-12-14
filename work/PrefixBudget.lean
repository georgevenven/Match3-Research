import PrefixStack

/-! All truncation levels share the same scores. -/
namespace PrefixBudget
open DigitJob (Kind)
open PrefixNetwork PrefixCheck

def width (S H L : ℕ) :=
  max (Fintype.card (GatherMatrix.Feature (FiveRank.Head L) (FiveWire.Col 2)))
    (max (Fintype.card (Kind × Lane S H × WireCount.Feature 1 L))
      (max (Fintype.card (Kind × WireCount.Inner L))
        (Fintype.card (Kind × Lane S H × WireCount.Out 1 L))))

def cost (S H L : ℕ) := width S H L * (768 * L) * MomentBudget.heads L * 3

theorem dimensions (S H L : ℕ) (hl : 2 ≤ L) :
    width S H L = (H+1) * (3 * (12*S+3) * (288*L+9)) ∧
    MomentBudget.heads L = 3 * (96*L+3) := by
  refine ⟨?_, (MomentBudget.dimensions (cap S) L hl).2⟩
  have h0 : Fintype.card Kind = 3 := by decide
  have h1 : Fintype.card (GatherMatrix.Feature (FiveRank.Head L) (FiveWire.Col 2)) =
      51*L+51 := by
    rw [GatherMatrix.dimension, FiveWire.card]
    simp only [FiveRank.Head,Fintype.card_option,Fintype.card_fin]
    ring
  have hw : Fintype.card (Lane S H) = (H+1)*(12*S+3) := by
    simp only [Lane,ChannelIdentity.Ch,Fintype.card_prod,Fintype.card_option,
      Fintype.card_fin,cap]
    ring
  unfold width
  rw [h1, Fintype.card_prod, Fintype.card_prod, hw, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, h0,hw,WireCount.card_inner,WireCount.card_feature,WireCount.card_out]
  have hu : 1 ≤ (H+1)*(12*S+3) := by exact Nat.succ_le_iff.mpr (by positivity)
  have hf : 3 * ((H+1)*(12*S+3)*(3*1*L+6*1+4)) ≤
      3 * ((H+1)*(12*S+3)*(288*1*L+6*1+3)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hz : 3 * (L+3) ≤ 3 * ((H+1)*(12*S+3)*(288*1*L+6*1+3)) := by
    exact Nat.mul_le_mul_left _ ((show L+3 ≤ 288*1*L+6*1+3 by omega).trans
      (Nat.le_mul_of_pos_left _ hu))
  have ha : 51*L+51 ≤ 3 * ((H+1)*(12*S+3)*(288*1*L+6*1+3)) :=
    (show 51*L+51 ≤ 3*(288*1*L+6*1+3) by omega).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hu))
  rw [max_eq_right hz, max_eq_right hf,max_eq_right ha]
  ring

theorem bound (S H L : ℕ) (hl : 2 ≤ L) :
    cost S H L ≤ 7200000000 * (S+1) * (H+1) * L^3 := by
  have h := (MomentBudget.dimensions (cap S) L hl).1
  calc
    cost S H L = (H+1)*MomentBudget.cost (cap S) L := by
      rw [cost,(dimensions S H L hl).1,MomentBudget.cost,h]
      unfold cap
      ring
    _ ≤ (H+1)*(1200000000 * (cap S + 1) * L^3) :=
      Nat.mul_le_mul_left _ (MomentBudget.bound _ L hl)
    _ ≤ (H+1)*(1200000000 * (6*(S+1)) * L^3) := by
      gcongr
      unfold cap
      omega
    _ = _ := by ring

end PrefixBudget
