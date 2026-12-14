import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Head Combination Error Estimate

Elementary triangle-inequality estimate for approximating a weighted sum
`∑ h ∈ Finset.range (48 * L + 1), w h * u h` by `∑ h ∈ Finset.range (48 * L + 1), w' h * u' h`,
where `R = (2 : ℝ) ^ L` with `2 ≤ L`.
-/

namespace HeadError

open Finset

lemma four_le_two_pow {L : ℕ} (hL : 2 ≤ L) : (4 : ℝ) ≤ (2 : ℝ) ^ L := by
  calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL

lemma card_le_pow_five {L : ℕ} (hL : 2 ≤ L) :
    ((48 * L + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ L) ^ 5 := by
  have h1 : (L : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have h2 : (64 : ℝ) ≤ (2 : ℝ) ^ (3 * L) := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ (3 * L) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : ((48 * L + 1 : ℕ) : ℝ) ≤ 64 * (L : ℝ) := by
    have hL' : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    push_cast
    linarith
  have h4 : (2 : ℝ) ^ (4 * L) ≤ ((2 : ℝ) ^ L) ^ 5 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc ((48 * L + 1 : ℕ) : ℝ)
      ≤ 64 * (L : ℝ) := h3
    _ ≤ (2 : ℝ) ^ (3 * L) * (2 : ℝ) ^ L :=
        mul_le_mul h2 h1 (Nat.cast_nonneg L) (by positivity)
    _ = (2 : ℝ) ^ (4 * L) := by
        rw [← pow_add, show 3 * L + L = 4 * L by omega]
    _ ≤ ((2 : ℝ) ^ L) ^ 5 := h4

lemma mul_sub_mul_norm_le (w w' u u' : ℂ) :
    ‖w' * u' - w * u‖ ≤ ‖w‖ * ‖u' - u‖ + ‖w' - w‖ * ‖u‖ + ‖w' - w‖ * ‖u' - u‖ := by
  have h : w' * u' - w * u = w * (u' - u) + (w' - w) * u + (w' - w) * (u' - u) := by ring
  rw [h]
  calc ‖w * (u' - u) + (w' - w) * u + (w' - w) * (u' - u)‖
      ≤ ‖w * (u' - u) + (w' - w) * u‖ + ‖(w' - w) * (u' - u)‖ := norm_add_le _ _
    _ ≤ ‖w * (u' - u)‖ + ‖(w' - w) * u‖ + ‖(w' - w) * (u' - u)‖ :=
        add_le_add_right (norm_add_le _ _) _
    _ = ‖w‖ * ‖u' - u‖ + ‖w' - w‖ * ‖u‖ + ‖w' - w‖ * ‖u' - u‖ := by simp only [norm_mul]

/-- Stronger error bound `1 / R ^ 41` for the weighted sum approximation. -/
theorem head_error_strong {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ 1 / R ^ 190)
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ 1 / R ^ 170) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 41 := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hcard : ((48 * L + 1 : ℕ) : ℝ) ≤ R ^ 5 := hR.symm ▸ card_le_pow_five hL
  have hsum :
      ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
        (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤
        (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) +
        ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) +
        ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) := by
    rw [← sum_sub_distrib]
    calc ‖∑ h ∈ range (48 * L + 1), (w' h * u' h - w h * u h)‖
        ≤ ∑ h ∈ range (48 * L + 1), ‖w' h * u' h - w h * u h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ range (48 * L + 1),
            (‖w h‖ * (1 / R ^ 170) + (1 / R ^ 190) * R ^ 5 +
              (1 / R ^ 190) * (1 / R ^ 170)) := by
          refine sum_le_sum fun h hh => ?_
          calc ‖w' h * u' h - w h * u h‖
              ≤ ‖w h‖ * ‖u' h - u h‖ + ‖w' h - w h‖ * ‖u h‖ +
                  ‖w' h - w h‖ * ‖u' h - u h‖ := mul_sub_mul_norm_le _ _ _ _
            _ ≤ ‖w h‖ * (1 / R ^ 170) + (1 / R ^ 190) * R ^ 5 +
                  (1 / R ^ 190) * (1 / R ^ 170) := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul_of_nonneg_left (hdu h hh) (norm_nonneg _)
                · exact mul_le_mul (hdw h hh) (hu h hh) (norm_nonneg _) (by positivity)
                · exact mul_le_mul (hdw h hh) (hdu h hh) (norm_nonneg _) (by positivity)
      _ = (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) +
          ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) +
          ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) := by
          simp only [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
          ring
  have ht1 : (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) ≤ 2 / R ^ 42 := by
    have hpow : (2 : ℝ) ^ (128 * L + 1) = 2 * R ^ 128 := by
      rw [hR, pow_succ, ← pow_mul, mul_comm L 128, mul_comm]
    calc (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170)
        ≤ (2 : ℝ) ^ (128 * L + 1) * (1 / R ^ 170) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 2 * R ^ 128 * (1 / R ^ 170) := by rw [hpow]
      _ = 2 / R ^ 42 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
  have ht2 : ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) ≤ 1 / R ^ 42 := by
    calc ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5)
        ≤ R ^ 5 * ((1 / R ^ 190) * R ^ 5) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / R ^ 180 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
      _ ≤ 1 / R ^ 42 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num))
  have ht3 : ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) ≤ 1 / R ^ 42 := by
    calc ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170))
        ≤ R ^ 5 * ((1 / R ^ 190) * (1 / R ^ 170)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / R ^ 355 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
      _ ≤ 1 / R ^ 42 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num))
  calc ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
        (∑ h ∈ range (48 * L + 1), w h * u h)‖
      ≤ 2 / R ^ 42 + 1 / R ^ 42 + 1 / R ^ 42 :=
        hsum.trans (add_le_add (add_le_add ht1 ht2) ht3)
    _ = 4 / R ^ 42 := by ring
    _ ≤ R / R ^ 42 := div_le_div_of_nonneg_right hR4 (by positivity)
    _ = 1 / R ^ 41 := by
        have : R ≠ 0 := hRpos.ne'
        field_simp

/-- Main total error bound `1 / R ^ 24` for the weighted sum over `0 .. 48 * L`. -/
theorem head_error {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ 1 / R ^ 190)
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ 1 / R ^ 170) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 24 := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  exact (head_error_strong hL hR w w' u u' hw hu hdw hdu).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num)))

/-- Equivalent formulation using negative integer powers `R ^ (-190 : ℤ)` and `R ^ (-170 : ℤ)`. -/
theorem head_error_zpow {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ R ^ (-190 : ℤ))
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ R ^ (-170 : ℤ)) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 24 := by
  refine head_error hL hR w w' u u' hw hu (fun h hh => ?_) (fun h hh => ?_)
  · have h := hdw h hh
    rwa [show (-190 : ℤ) = -((190 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_one_div] at h
  · have h := hdu h hh
    rwa [show (-170 : ℤ) = -((170 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_one_div] at h

end HeadError
