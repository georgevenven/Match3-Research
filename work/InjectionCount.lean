import CountOracle

namespace InjectionCount
open CountOracle Finset
open scoped Classical

theorem lower {N t : ℕ} {r f : Rule N} {i : Fin N} (g : Fin t → Fin N × Fin N)
    (hg : Function.Injective g) (hh : ∀ a, r i (g a).1 (g a).2 ∧ f i (g a).1 (g a).2) :
    t ≤ qty r f i := by
  have hsum :
      ∑ p ∈ univ.image g, (if r i p.1 p.2 ∧ f i p.1 p.2 then 1 else (0 : ℕ)) = t := by
    calc
      ∑ p ∈ univ.image g, (if r i p.1 p.2 ∧ f i p.1 p.2 then 1 else (0 : ℕ))
          = ∑ _p ∈ univ.image g, (1 : ℕ) := by
        refine sum_congr rfl fun p hp => ?_
        rcases mem_image.mp hp with ⟨a, _, rfl⟩
        exact if_pos (hh a)
      _ = (univ.image g).card := by simp
      _ = t := by rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  rw [← hsum]
  calc
    ∑ p ∈ univ.image g, (if r i p.1 p.2 ∧ f i p.1 p.2 then 1 else (0 : ℕ))
        ≤ ∑ p : Fin N × Fin N, (if r i p.1 p.2 ∧ f i p.1 p.2 then 1 else (0 : ℕ)) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = qty r f i := by
      rw [Fintype.sum_prod_type]
      rfl

theorem zero {N : ℕ} {r f : Rule N} {i : Fin N} (h : ∀ j k, ¬ f i j k) :
    qty r f i = 0 := by
  unfold qty
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  exact if_neg fun hrf => h j k hrf.2

end InjectionCount
