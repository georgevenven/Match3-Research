import Transformer

noncomputable section
namespace ProjectionBounds
open SparseLayer WireCount MatrixHeads Grid Balanced

variable {N M C L : ℕ} {R : ℝ}

theorem nonpos (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (x y : Port N M C) (h : Head C L) :
    (∑ t : Inner L, project (embed g L x) (Q M R h t) * project (embed g L y) (K h t)) ≤ 0 := by
  rcases h with _ | ⟨c, s, h⟩
  · rw [score_copy]
    have hL0 : -192 * (L : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact mul_nonpos_of_nonpos_of_nonneg hL0 (sq_nonneg _)
  · rw [score_bank]
    have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
    have hq : q R (FixedScores.slope L M h.val) ≤ 0 :=
      (q_le hr _).trans (FixedScores.slope_nonpos L M h.val)
    refine Finset.sum_nonpos fun t _ => ?_
    refine mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hq (Nat.cast_nonneg _)) ?_
    split_ifs <;> positivity

theorem val_bound (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hn : N ≤ 2^L)
    (x : Port N M C) (ht : x.tok ≤ 2^L) (hv : ∀ c, ‖x.val c‖ ≤ 4*R^2)
    (h : Head C L) (o : Out C L) :
    |project (embed g L x) (route W h o)| ≤ 4*R^2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hR0 : 0 ≤ 4 * R ^ 2 := by positivity
  have h1R : 1 ≤ 4 * R ^ 2 := by nlinarith
  have hRR : R ≤ 4 * R ^ 2 := by nlinarith
  rcases o with ⟨h', k⟩
  by_cases hh : h = h'
  · subst hh
    rcases h with _ | ⟨c, s, h⟩
    · fin_cases k
      · norm_num [route, W, takeFrame, embed, frame, project_select,
          show (1 : Fin 4) ≠ 0 by decide]
        have hpos : (x.pos.val : ℝ) ≤ R := by
          rw [hR]
          exact_mod_cast (x.pos.isLt.le.trans hn)
        exact hpos.trans hRR
      · norm_num [route, W, takeFrame, embed, frame, project_select,
          show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 2 by decide]
        have htok : (x.tok : ℝ) ≤ R := by
          rw [hR]
          exact_mod_cast ht
        exact htok.trans hRR
      · norm_num [route, W, project_zero]
        exact sq_nonneg R
    · simp only [route, ↓reduceIte, W, project_select, embed, value, mul_one]
      split_ifs
      · exact (Complex.abs_re_le_norm (x.val c)).trans (hv c)
      · exact (Complex.abs_im_le_norm (x.val c)).trans (hv c)
      · simpa using hR0
      · simpa using h1R
      · simpa using hR0
  · simp only [route, hh, ↓reduceIte, project_zero, abs_zero]
    exact hR0

end ProjectionBounds
