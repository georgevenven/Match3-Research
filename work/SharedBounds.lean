import SharedMatrix

noncomputable section
namespace SharedBounds
open scoped Classical
open SparseLayer WireCount SharedWidth SharedMatrix Grid Balanced MatrixHeads

def small {J : Type} {N C L : ℕ} (x : SharedMatrix.Port J N C L) : Prop :=
  x.tok ≤ 2^L ∧ ∀ c h, ‖x.val c h‖ ≤ 4*((2:ℝ)^L)^2

theorem nonpos {J : Type} [Fintype J] {N C L : ℕ}
    (g : Balanced.Groups N) (B P : ℕ) (hl : 2 ≤ L)
    (x y : SharedMatrix.Port J N C L) (h : WireCount.Head C L) :
    (∑ t : SharedWidth.Inner J,
      SparseLayer.project (SharedMatrix.embed g x) (SharedMatrix.Q B P ((2:ℝ)^L) h t) *
      SparseLayer.project (SharedMatrix.embed g y) (SharedMatrix.K h t)) ≤ 0 := by
  rcases h with _ | ⟨c, s, h⟩
  · rw [SharedMatrix.score_copy]
    have hL0 : -192 * (L : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact mul_nonpos_of_nonpos_of_nonneg hL0 (sq_nonneg _)
  · rw [SharedMatrix.score_bank]
    split_ifs
    · have hr : 4 ≤ (2 : ℝ) ^ L := HeadError.four_le_two_pow hl
      have hq : q ((2 : ℝ) ^ L) (FixedScores.slope B P h.val) ≤ 0 :=
        (q_le hr _).trans (FixedScores.slope_nonpos B P h.val)
      exact mul_nonpos_of_nonpos_of_nonneg hq (Nat.cast_nonneg _)
    · exact le_rfl

theorem val_bound {J : Type} [Fintype J] {N C L : ℕ}
    (g : Balanced.Groups N) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : SharedMatrix.Port J N C L) (hx : small x)
    (h : WireCount.Head C L) (o : Fin 3) :
    |SparseLayer.project (SharedMatrix.embed g x) (SharedMatrix.W h o)| ≤ 4*((2:ℝ)^L)^2 := by
  have hr : 4 ≤ (2 : ℝ) ^ L := HeadError.four_le_two_pow hl
  have h1R : 1 ≤ 4 * ((2 : ℝ) ^ L) ^ 2 := by nlinarith
  have hRR : (2 : ℝ) ^ L ≤ 4 * ((2 : ℝ) ^ L) ^ 2 := by nlinarith
  rcases h with _ | ⟨c, s, h⟩
  · fin_cases o
    · norm_num [SharedMatrix.W, SharedMatrix.takeFrame, SharedMatrix.embed, SharedMatrix.frame,
        project_select, show (1 : Fin 4) ≠ 0 by decide]
      have hpos : (x.pos.val : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast (x.pos.isLt.le.trans hn)
      exact hpos.trans hRR
    · norm_num [SharedMatrix.W, SharedMatrix.takeFrame, SharedMatrix.embed, SharedMatrix.frame,
        project_select, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide]
      have htok : (x.tok : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast hx.1
      exact htok.trans hRR
    · norm_num [SharedMatrix.W, project_zero]
  · simp only [SharedMatrix.W, project_select, SharedMatrix.embed, value, mul_one]
    split_ifs
    · exact (Complex.abs_re_le_norm (x.val c h)).trans (hx.2 c h)
    · exact (Complex.abs_im_le_norm (x.val c h)).trans (hx.2 c h)
    · simp
    · simpa using h1R
    · simp

end SharedBounds
