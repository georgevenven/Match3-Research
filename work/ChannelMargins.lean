import FourierLayer

noncomputable section
namespace ChannelMargins

open Finset

variable {A : Type} [Fintype A] {R n : ℝ}

def form (w : A → A → Bool) (f : A → ℂ) : ℂ :=
  ∑ a, ∑ b, if w a b then f a * f b else 0

def rounded (R : ℝ) (w : A → A → Bool) (f : A → ℂ) : ℂ :=
  Grid.qc R (form w f)

private lemma inv_pow_anti (hr : 4 ≤ R) {a b : ℕ} (h : a ≤ b) :
    (R ^ b)⁻¹ ≤ (R ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) a) (pow_le_pow_right₀ (by linarith) h)

theorem bound (hr : 4 ≤ R) (hn : 1 ≤ n)
    (hk : (Fintype.card A : ℝ) * (n + 1) ≤ R)
    (w : A → A → Bool) (f g : A → ℂ)
    (hg : ∀ a, ‖g a‖ ≤ n) (he : ∀ a, ‖f a - g a‖ ≤ 1 / R ^ 8) :
    ‖rounded R w f‖ ≤ 4 * R ^ 2 ∧ ‖rounded R w f - form w g‖ ≤ 1 / R ^ 4 := by
  have hR : 0 < R := by linarith
  have hR8_le_one : 1 / R ^ 8 ≤ 1 := by
    simpa [div_eq_mul_inv] using inv_pow_anti hr (a := 0) (b := 8) (by norm_num)
  have hf : ∀ a, ‖f a‖ ≤ n + 1 := fun a => by
    calc ‖f a‖ = ‖(f a - g a) + g a‖ := by rw [sub_add_cancel]
      _ ≤ ‖f a - g a‖ + ‖g a‖ := norm_add_le _ _
      _ ≤ 1 / R ^ 8 + n := add_le_add (he a) (hg a)
      _ ≤ n + 1 := by linarith
  have hK0 : (0 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
  have hKn0 : 0 ≤ (Fintype.card A : ℝ) * (n + 1) := mul_nonneg hK0 (by linarith)
  have hKsq : (Fintype.card A : ℝ) ^ 2 * (n + 1) ^ 2 ≤ R ^ 2 := by
    have : ((Fintype.card A : ℝ) * (n + 1)) ^ 2 ≤ R ^ 2 := by nlinarith
    linarith
  have hqc : ‖rounded R w f - form w f‖ ≤ 2 / R ^ 192 := Grid.qc_err hr (form w f)
  have hform_f : ‖form w f‖ ≤ R ^ 2 := by
    calc ‖form w f‖
        ≤ ∑ a, ‖∑ b, if w a b then f a * f b else 0‖ := norm_sum_le _ _
      _ ≤ ∑ a, ∑ b, ‖if w a b then f a * f b else 0‖ :=
          sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ _a : A, ∑ _b : A, (n + 1) ^ 2 := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          split_ifs
          · rw [norm_mul]
            have h1 := hf a
            have h2 := hf b
            have h0a : 0 ≤ ‖f a‖ := norm_nonneg _
            have h0b : 0 ≤ ‖f b‖ := norm_nonneg _
            nlinarith
          · simp only [norm_zero]
            positivity
      _ = (Fintype.card A : ℝ) ^ 2 * (n + 1) ^ 2 := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ R ^ 2 := hKsq
  have hnorm : ‖rounded R w f‖ ≤ 4 * R ^ 2 := by
    have h192 : (R ^ 192)⁻¹ ≤ (1 : ℝ) := by
      simpa using inv_pow_anti hr (a := 0) (b := 192) (by norm_num)
    have h2 : 2 / R ^ 192 ≤ 2 := by
      rw [div_eq_mul_inv]
      linarith
    calc ‖rounded R w f‖
        = ‖(rounded R w f - form w f) + form w f‖ := by rw [sub_add_cancel]
      _ ≤ ‖rounded R w f - form w f‖ + ‖form w f‖ := norm_add_le _ _
      _ ≤ 2 / R ^ 192 + R ^ 2 := add_le_add hqc hform_f
      _ ≤ 4 * R ^ 2 := by nlinarith
  have hdiff_form : ‖form w f - form w g‖ ≤ 1 / R ^ 6 := by
    have hsub : form w f - form w g =
        ∑ a, ∑ b, if w a b then f a * f b - g a * g b else 0 := by
      simp only [form, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [hsub]
    calc ‖∑ a, ∑ b, if w a b then f a * f b - g a * g b else 0‖
        ≤ ∑ a, ‖∑ b, if w a b then f a * f b - g a * g b else 0‖ := norm_sum_le _ _
      _ ≤ ∑ a, ∑ b, ‖if w a b then f a * f b - g a * g b else 0‖ :=
          sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ _a : A, ∑ _b : A, (2 * n + 1) * (1 / R ^ 8) := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          split_ifs
          · have hsplit : f a * f b - g a * g b =
                (f a - g a) * f b + g a * (f b - g b) := by ring
            rw [hsplit]
            calc ‖(f a - g a) * f b + g a * (f b - g b)‖
                ≤ ‖(f a - g a) * f b‖ + ‖g a * (f b - g b)‖ := norm_add_le _ _
              _ = ‖f a - g a‖ * ‖f b‖ + ‖g a‖ * ‖f b - g b‖ := by rw [norm_mul, norm_mul]
              _ ≤ (1 / R ^ 8) * (n + 1) + n * (1 / R ^ 8) := by
                  have h1 := he a
                  have h2 := hf b
                  have h3 := hg a
                  have h4 := he b
                  have h01 : 0 ≤ ‖f a - g a‖ := norm_nonneg _
                  have h02 : 0 ≤ ‖f b‖ := norm_nonneg _
                  have h03 : 0 ≤ ‖g a‖ := norm_nonneg _
                  have h04 : 0 ≤ ‖f b - g b‖ := norm_nonneg _
                  nlinarith
              _ = (2 * n + 1) * (1 / R ^ 8) := by ring
          · simp only [norm_zero]
            have : 0 ≤ 2 * n + 1 := by linarith
            positivity
      _ = (Fintype.card A : ℝ) ^ 2 * (2 * n + 1) * (1 / R ^ 8) := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ (Fintype.card A : ℝ) ^ 2 * (n + 1) ^ 2 * (1 / R ^ 8) := by
          have h2n : 2 * n + 1 ≤ (n + 1) ^ 2 := by nlinarith
          have hmul : (Fintype.card A : ℝ) ^ 2 * (2 * n + 1) ≤
              (Fintype.card A : ℝ) ^ 2 * (n + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left h2n (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
      _ ≤ R ^ 2 * (1 / R ^ 8) :=
          mul_le_mul_of_nonneg_right hKsq (by positivity)
      _ = 1 / R ^ 6 := by field_simp
  have herr : ‖rounded R w f - form w g‖ ≤ 1 / R ^ 4 := by
    have h192 : (R ^ 192)⁻¹ ≤ (R ^ 6)⁻¹ := inv_pow_anti hr (by norm_num)
    have h3 : 3 * (R ^ 6)⁻¹ ≤ R ^ 2 * (R ^ 6)⁻¹ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hEq : R ^ 2 * (R ^ 6)⁻¹ = (R ^ 4)⁻¹ := by field_simp
    have hcomb : 2 / R ^ 192 + 1 / R ^ 6 ≤ 1 / R ^ 4 := by
      simp only [div_eq_mul_inv]
      linarith
    exact (norm_sub_le_norm_sub_add_norm_sub _ (form w f) _).trans
      ((add_le_add hqc hdiff_form).trans hcomb)
  exact ⟨hnorm, herr⟩

theorem half (hr : 4 ≤ R) : 1 / R ^ 5 + 1 / R ^ 4 < 1 / 2 := by
  have h5 : (R ^ 5)⁻¹ ≤ ((4 : ℝ) ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hr 5)
  have h4 : (R ^ 4)⁻¹ ≤ ((4 : ℝ) ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hr 4)
  simp only [div_eq_mul_inv]
  norm_num at h5 h4
  linarith

end ChannelMargins
