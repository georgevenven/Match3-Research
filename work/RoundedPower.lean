import FixedRow

/-!
Powering uses one fixed grid throughout. Every multiplication is
rounded immediately. In particular no register needs d copies of the
fractional-bit budget even when d grows with the input length.
-/
noncomputable section
namespace RoundedPower
open Grid

variable {R B : ℝ} {a z : ℂ}

def power (R : ℝ) (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => qc R (power R a j * a)

theorem inv_small (hr : 4 ≤ R) (k : ℕ) : 1 / R^k ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by linarith))

theorem propagate (hr : 4 ≤ R) (hz : ‖z‖ ≤ B) (ha : ‖a-z‖ ≤ 1/R^8) (d : ℕ) :
    ‖power R a d - z^d‖ ≤ (B+3)^d * (1/R^8) := by
  have hB := (norm_nonneg _).trans hz
  have hn : ‖a‖ ≤ B+1 := by linarith [norm_sub_norm_le a z, inv_small hr 8]
  induction d with
  | zero => rw [power, pow_zero, sub_self, norm_zero]; positivity
  | succ j ih =>
    have hj : 1 ≤ (B+3)^j := one_le_pow₀ (by linarith)
    have hj' : ‖z^j‖ ≤ (B+3)^j := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    have hq : ‖qc R (power R a j * a) - power R a j * a‖ ≤ 1/R^8 :=
      (qc_err hr _).trans (FixedRow.eps hr (by decide))
    have he : ‖power R a j * a - z^j * a‖ ≤ (B+3)^j * (1/R^8) * (B+1) := by
      rw [← sub_mul, norm_mul]
      exact mul_le_mul ih hn (norm_nonneg _) (by positivity)
    have hf : ‖z^j*a - z^j*z‖ ≤ (B+3)^j * (1/R^8) := by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul hj' ha (norm_nonneg _) (by positivity)
    rw [power, pow_succ z, pow_succ (B+3)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (power R a j * a) _).trans ?_
    refine (add_le_add hq ((norm_sub_le_norm_sub_add_norm_sub _ (z^j*a) _).trans
      (add_le_add he hf))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ 1/R^8 by positivity)]

theorem stable (hr : 4 ≤ R) (hz : ‖z‖ ≤ B) (ha : ‖a-z‖ ≤ 1/R^8)
    {d : ℕ} (hd : (B+3)^d ≤ R) :
    ‖power R a d - z^d‖ ≤ 1/R^7 ∧ ‖power R a d‖ ≤ 2*R := by
  have hR : 0 < R := by linarith
  have he : ‖power R a d - z^d‖ ≤ 1/R^7 := by
    refine (propagate hr hz ha d).trans ?_
    refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ 1/R^8 by positivity)).trans_eq ?_
    field_simp
  have hpow : ‖z^d‖ ≤ R := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖z‖ ≤ B+3) d).trans hd
  exact ⟨he, by linarith [norm_sub_norm_le (power R a d) (z^d), inv_small hr 7]⟩

theorem intermediate (hr : 4 ≤ R) (hz : ‖z‖ ≤ B) (ha : ‖a-z‖ ≤ 1/R^8)
    {d : ℕ} (hd : (B+3)^d ≤ R) {j : ℕ} (hj : j ≤ d) :
    ‖power R a j‖ ≤ 2*R := by
  have hB := (norm_nonneg _).trans hz
  exact (stable hr hz ha ((pow_le_pow_right₀ (by linarith : 1 ≤ B+3) hj).trans hd)).2

theorem close (hr : 4 ≤ R) : 1/R^5 + 1/R^7 < 1/2 := by
  have hl : 1/R^7 ≤ 1/R^5 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith) (by decide))
  have hs : 1/R^5 ≤ 1/(4:ℝ)^5 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_left₀ (by norm_num) hr _)
  linarith

end RoundedPower
