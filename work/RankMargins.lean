import AnchorBank

/-! Dimension-free scalar estimates for frequency offsets. -/
noncomputable section
namespace RankMargins
open Finset Grid
variable {R : ℝ}

theorem tick (hr : 4 ≤ R) (z : ℂ) : ‖qc R z - z‖ ≤ 1/R^10 :=
  (qc_err hr _).trans (FixedRow.eps hr (by decide))

theorem unit (hr : 4 ≤ R) {z : ℂ} (hz : ‖z‖ = 1) : ‖qc R z‖ ≤ 2 := by
  have hu := norm_sub_norm_le (qc R z) z
  have hε : 1/R^10 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
  linarith [tick hr z]

theorem forward (hr : 4 ≤ R) {n : ℝ} (hn : n ≤ R) :
    2/R^24+n*(1/R^10*2)+n*(1/R^10) ≤ 1/R^7 := by
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have h : 2/R^24 ≤ 1/R^9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ R) (pow_nonneg hp.le 9)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide))
  refine (add_le_add (add_le_add h (mul_le_mul_of_nonneg_right hn (by positivity)))
    (mul_le_mul_of_nonneg_right hn (by positivity))).trans ?_
  field_simp
  nlinarith

theorem middle (hr : 4 ≤ R) :
    (1/R^7)*(2*R+1/R^7)+1/R^10 ≤ 1/R^5 := by
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have he : 1/R^7 ≤ R := (div_le_self (by norm_num) (one_le_pow₀ h1)).trans h1
  have ht : 1/R^10 ≤ 1/R^6 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ h1 (by decide))
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)) ht).trans ?_
  field_simp
  linarith

theorem backward (hr : 4 ≤ R) {n : ℝ} (hn : n ≤ R) :
    2/R^24+n*(1/R^10*(4*R^2))+n*(1/R^5) ≤ 2/R^4 := by
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have h : 2/R^24 ≤ 2/R^7 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ h1 (by decide))
  refine (add_le_add (add_le_add h (mul_le_mul_of_nonneg_right hn (by positivity)))
    (mul_le_mul_of_nonneg_right hn (by positivity))).trans ?_
  have hh : 4^3 ≤ R^3 := pow_le_pow_left₀ (by norm_num) hr _
  field_simp
  linarith

theorem modulate (hr : 4 ≤ R) {z y w : ℂ} (hy : ‖y‖ ≤ R^3)
    (hz : ‖z-y‖ ≤ 2/R^4) (hw : ‖w‖ = 1) :
    ‖qc R w * z - w*y‖ ≤ 5/R^4 := by
  have hp : 0 < R := by linarith
  rw [show qc R w * z - w*y = qc R w*(z-y) + (qc R w-w)*y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (unit hr hw) hz (norm_nonneg _) (by norm_num))
    (mul_le_mul (tick hr w) hy (norm_nonneg _) (by positivity))).trans ?_
  have h3 : 1 ≤ R^3 := one_le_pow₀ (by linarith)
  field_simp
  linarith

theorem final (hr : 4 ≤ R) {m b : ℝ} (hm : 1 ≤ m) (hb : b ≤ R) (hb' : 0 ≤ b) :
    1/R^10 + b*(5/R^4)/m < 1/2 := by
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have he : 1/R^10 ≤ 1/R^3 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ h1 (by decide))
  refine lt_of_le_of_lt (add_le_add he
    ((div_le_self (by positivity) hm).trans (mul_le_mul_of_nonneg_right hb (by positivity)))) ?_
  have hh : 4^3 ≤ R^3 := pow_le_pow_left₀ (by norm_num) hr _
  field_simp
  linarith

end RankMargins
