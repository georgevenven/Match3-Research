import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Margins

private lemma inv_pow_anti {R : ℝ} (hr : 4 ≤ R) {a b : ℕ} (h : a ≤ b) :
    (R ^ b)⁻¹ ≤ (R ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) a) (pow_le_pow_right₀ (by linarith) h)

private lemma inv_pow_le_four {R : ℝ} (hr : 4 ≤ R) (k : ℕ) :
    (R ^ k)⁻¹ ≤ ((4 : ℝ) ^ k)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hr k)

theorem first {R n : ℝ} (hr : 4 ≤ R) (hn : n ≤ R) :
    2/R^24 + n*(1/R^10) ≤ 1/R^8 := by
  have hR : 0 < R := by linarith
  have h1 : (R ^ 24)⁻¹ ≤ (R ^ 9)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : n * (1 / R ^ 10) ≤ R * (1 / R ^ 10) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  have h3 : R * (1 / R ^ 10) = (R ^ 9)⁻¹ := by field_simp
  have h4 : 3 * (R ^ 9)⁻¹ ≤ (R ^ 8)⁻¹ := by
    have : 3 * (R ^ 9)⁻¹ ≤ R * (R ^ 9)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hEq : R * (R ^ 9)⁻¹ = (R ^ 8)⁻¹ := by field_simp
    linarith
  simp only [div_eq_mul_inv] at h2 h3 ⊢
  linarith

theorem size {R : ℝ} (hr : 4 ≤ R) :
    (R + 1/R^8)^2 + 1/R^8 ≤ 4*R^2 := by
  have h1 : 0 ≤ 1 / R ^ 8 := by positivity
  have h2 : 1 / R ^ 8 ≤ 1 := by
    simpa [div_eq_mul_inv] using inv_pow_anti hr (a := 0) (b := 8) (by norm_num)
  nlinarith

theorem second {R : ℝ} (hr : 4 ≤ R) :
    2/R^23 + (1/R^10)*(4*R^2) ≤ 1/R^5 := by
  have hR : 0 < R := by linarith
  have h1 : (R ^ 23)⁻¹ ≤ (R ^ 8)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : (1 / R ^ 10) * (4 * R ^ 2) = 4 * (R ^ 8)⁻¹ := by field_simp
  have h3 : (6 : ℝ) ≤ R ^ 3 := by nlinarith
  have h4 : 6 * (R ^ 8)⁻¹ ≤ R ^ 3 * (R ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : R ^ 3 * (R ^ 8)⁻¹ = (R ^ 5)⁻¹ := by field_simp
  rw [h2]
  simp only [div_eq_mul_inv]
  linarith

theorem total {R n : ℝ} (hr : 4 ≤ R) (hn : n ≤ R) :
    1/R^5 + (1/R^8 + 1/R^8*(2*n + 1/R^8)) < 1/2 := by
  have hR : 0 < R := by linarith
  have h0 : 1 / R ^ 8 ≤ 1 := by
    simpa [div_eq_mul_inv] using inv_pow_anti hr (a := 0) (b := 8) (by norm_num)
  have h1 : 1 / R ^ 8 * (2 * n + 1 / R ^ 8) ≤ 1 / R ^ 8 * (2 * R + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 1 / R ^ 8 * (2 * R + 1) = 2 * (R ^ 7)⁻¹ + (R ^ 8)⁻¹ := by field_simp
  have h3 : (R ^ 8)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h4 : (R ^ 7)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h5 : (R ^ 5)⁻¹ ≤ ((4 : ℝ) ^ 5)⁻¹ := inv_pow_le_four hr 5
  have h6 : ((4 : ℝ) ^ 5)⁻¹ = 1 / 1024 := by norm_num
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

theorem extra {R : ℝ} (hr : 4 ≤ R) :
    3/R^5 + 2/R^6 + 2/R^192 < 1/2 := by
  have h1 : (R ^ 6)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : (R ^ 192)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h3 : (R ^ 5)⁻¹ ≤ ((4 : ℝ) ^ 5)⁻¹ := inv_pow_le_four hr 5
  have h4 : ((4 : ℝ) ^ 5)⁻¹ = 1 / 1024 := by norm_num
  simp only [div_eq_mul_inv]
  linarith

end Margins
