import RoundedPower

namespace BlendMargins

variable {R : ℝ}

private lemma one_div_pow_anti (hr : 4 ≤ R) {a b : ℕ} (h : a ≤ b) :
    1 / R ^ b ≤ 1 / R ^ a :=
  one_div_le_one_div_of_le (pow_pos (by linarith) a) (pow_le_pow_right₀ (by linarith) h)

theorem value (hr : 4 ≤ R) : R*(R^130 * R)/R^132 + 1/R^190 ≤ 4*R^2 := by
  have hR : 0 < R := by linarith
  have h1 : R * (R ^ 130 * R) / R ^ 132 = 1 := by field_simp
  have h2 : 1 / R ^ 190 ≤ 1 := RoundedPower.inv_small hr 190
  rw [h1]
  nlinarith

theorem quant (hr : 4 ≤ R) : R^132 * (R^5*(1/R^190)) + R*(2/R^10*R) ≤ 1/R^7 := by
  have hR : 0 < R := by linarith
  have h1 : R ^ 132 * (R ^ 5 * (1 / R ^ 190)) = 1 / R ^ 53 := by field_simp
  have h2 : R * (2 / R ^ 10 * R) = 2 * (1 / R ^ 8) := by field_simp
  have h3 : 1 / R ^ 53 ≤ 1 / R ^ 8 := one_div_pow_anti hr (by decide)
  have h4 : 3 * (1 / R ^ 8) ≤ R * (1 / R ^ 8) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : R * (1 / R ^ 8) = 1 / R ^ 7 := by field_simp
  rw [h1, h2]
  linarith

theorem row (hr : 4 ≤ R) : R^132 * (R^5*(1/R^170)) + R*(1/R^7) ≤ 1/R^5 := by
  have hR : 0 < R := by linarith
  have h1 : R ^ 132 * (R ^ 5 * (1 / R ^ 170)) = 1 / R ^ 33 := by field_simp
  have h2 : R * (1 / R ^ 7) = 1 / R ^ 6 := by field_simp
  have h3 : 1 / R ^ 33 ≤ 1 / R ^ 6 := one_div_pow_anti hr (by decide)
  have h4 : 2 * (1 / R ^ 6) ≤ R * (1 / R ^ 6) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : R * (1 / R ^ 6) = 1 / R ^ 5 := by field_simp
  rw [h1, h2]
  linarith

theorem final (hr : 4 ≤ R) : 1/R^190 + (1/R^5 + R*(1/R^7)) < 1/2 := by
  have hR : 0 < R := by linarith
  have h1 : R * (1 / R ^ 7) = 1 / R ^ 6 := by field_simp
  have h2 : 1 / R ^ 190 ≤ 1 / R ^ 5 := one_div_pow_anti hr (by decide)
  have h3 : 1 / R ^ 6 ≤ 1 / R ^ 5 := one_div_pow_anti hr (by decide)
  have h4 : 1 / R ^ 5 ≤ 1 / (4 : ℝ) ^ 5 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 5)
  rw [h1]
  linarith

end BlendMargins
