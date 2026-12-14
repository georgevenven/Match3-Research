import Network

/-!
Exact cardinalities of the wire and head index types for the two-round
construction, together with uniform width and parameter-count bounds.
-/

namespace WireCount

abbrev Feature (C L : ℕ) :=
  (Fin C × Fin L) ⊕ (Fin C × Bool × Fin L) ⊕ (Fin C × Bool × Fin 3) ⊕ Fin 4

abbrev Inner (L : ℕ) :=
  Fin L ⊕ Fin 3

abbrev Head (C L : ℕ) :=
  Option (Fin C × Bool × Fin (48 * L + 1))

abbrev Out (C L : ℕ) :=
  Head C L × Fin 3

theorem card_feature (C L : ℕ) :
    Fintype.card (Feature C L) = 3 * C * L + 6 * C + 4 := by
  simp only [Feature, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_inner (L : ℕ) :
    Fintype.card (Inner L) = L + 3 := by
  simp only [Inner, Fintype.card_sum, Fintype.card_fin]

theorem card_head (C L : ℕ) :
    Fintype.card (Head C L) = 96 * C * L + 2 * C + 1 := by
  simp only [Head, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_out (C L : ℕ) :
    Fintype.card (Out C L) = 288 * C * L + 6 * C + 3 := by
  simp only [Out, Fintype.card_prod, card_head, Fintype.card_fin]
  ring

theorem card_feature_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    Fintype.card (Feature C L) ≤ 300 * C * L := by
  rw [card_feature]
  nlinarith

theorem card_inner_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    Fintype.card (Inner L) ≤ 300 * C * L := by
  rw [card_inner]
  nlinarith

theorem card_head_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    Fintype.card (Head C L) ≤ 300 * C * L := by
  rw [card_head]
  nlinarith

theorem card_out_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    Fintype.card (Out C L) ≤ 300 * C * L := by
  rw [card_out]
  nlinarith

theorem max_width {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    max (Fintype.card (Feature C L))
      (max (Fintype.card (Inner L))
        (max (Fintype.card (Head C L)) (Fintype.card (Out C L)))) ≤ 300 * C * L := by
  exact max_le (card_feature_le hC hL)
    (max_le (card_inner_le hC hL)
      (max_le (card_head_le hC hL) (card_out_le hC hL)))

theorem two_mul_card_head_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    2 * Fintype.card (Head C L) ≤ 195 * C * L := by
  rw [card_head]
  nlinarith

theorem param_count_le {C L m p H : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L)
    (hm : m ≤ 300 * C * L) (hp : p ≤ 768 * L) (hH : H = Fintype.card (Head C L)) :
    m * p * H * 2 ≤ 50000000 * C ^ 2 * L ^ 3 := by
  have h2H : H * 2 ≤ 195 * C * L := by
    rw [hH, mul_comm]
    exact two_mul_card_head_le hC hL
  calc
    m * p * H * 2 = m * p * (H * 2) := by ring
    _ ≤ (300 * C * L) * (768 * L) * (195 * C * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul hm hp) h2H
    _ = 44928000 * C ^ 2 * L ^ 3 := by ring
    _ ≤ 50000000 * C ^ 2 * L ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

end WireCount
