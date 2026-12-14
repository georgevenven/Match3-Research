import WireCount

/-!
Exact cardinalities and uniform width bound for the shared-bank feature and
inner index types parameterized by an arbitrary finite chart index `J`.
-/

namespace SharedWidth

open WireCount

abbrev Feature (J : Type) (C L : ℕ) :=
  (Fin C × J) ⊕ (Fin C × Bool × J) ⊕ (Fin C × Bool × Fin (48 * L + 1) × Fin 3) ⊕ Fin 4

abbrev Inner (J : Type) :=
  J ⊕ Fin 3

def width (J : Type) [Fintype J] (C L : ℕ) :=
  max (Fintype.card (SharedWidth.Feature J C L))
    (max (Fintype.card (SharedWidth.Inner J))
      (max (Fintype.card (Head C L)) (Fintype.card (Out C L))))

theorem card_feature (J : Type) [Fintype J] (C L : ℕ) :
    Fintype.card (SharedWidth.Feature J C L) =
      3 * C * Fintype.card J + 288 * C * L + 6 * C + 4 := by
  simp only [SharedWidth.Feature, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_inner (J : Type) [Fintype J] :
    Fintype.card (SharedWidth.Inner J) = Fintype.card J + 3 := by
  simp only [SharedWidth.Inner, Fintype.card_sum, Fintype.card_fin]

theorem bound {J : Type} [Fintype J] {C L : ℕ}
    (hj : Fintype.card J ≤ 2 * L) (hc : 1 ≤ C) (hl : 2 ≤ L) :
    width J C L ≤ 300 * C * L := by
  unfold width
  refine max_le ?_ (max_le ?_ (max_le (card_head_le hc hl) (card_out_le hc hl)))
  · rw [card_feature]
    nlinarith
  · rw [card_inner]
    nlinarith

end SharedWidth
