import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fixed-Point Grid Lemmas

Elementary truncation error and indicator lemmas for the `R^(-192)` fixed-point grid.
-/

namespace Grid

/-- Fixed-point truncation on the `R ^ (-192)` grid. -/
noncomputable def q (R t : ℝ) : ℝ := (⌊t * R ^ 192⌋ : ℝ) / R ^ 192

/-- Componentwise complex fixed-point truncation on the `R ^ (-192)` grid. -/
noncomputable def qc (R : ℝ) (z : ℂ) : ℂ :=
  (q R z.re : ℂ) + (q R z.im : ℂ) * Complex.I

theorem q_le {R : ℝ} (h : 4 ≤ R) (t : ℝ) : q R t ≤ t := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  unfold q
  rw [div_le_iff₀ hR192]
  exact Int.floor_le (t * R ^ 192)

theorem q_nonneg {R t : ℝ} (h : 4 ≤ R) (ht : 0 ≤ t) : 0 ≤ q R t := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  unfold q
  apply div_nonneg _ hR192.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg ht hR192.le)

theorem q_err {R : ℝ} (h : 4 ≤ R) (t : ℝ) : |q R t - t| ≤ 1 / R ^ 192 := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  have hle : q R t - t ≤ 0 := sub_nonpos.mpr (q_le h t)
  have hlow : t * R ^ 192 - 1 < (⌊t * R ^ 192⌋ : ℝ) := Int.sub_one_lt_floor (t * R ^ 192)
  have hlower : -(1 / R ^ 192) ≤ q R t - t := by
    unfold q
    have hdiv : (t * R ^ 192 - 1) / R ^ 192 < (⌊t * R ^ 192⌋ : ℝ) / R ^ 192 :=
      div_lt_div_of_pos_right hlow hR192
    have hsimp : (t * R ^ 192 - 1) / R ^ 192 = t - 1 / R ^ 192 := by
      field_simp [hR192.ne']
    linarith
  have hupper : q R t - t ≤ 1 / R ^ 192 := by
    have hpos : (0 : ℝ) ≤ 1 / R ^ 192 := by positivity
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

theorem qc_err {R : ℝ} (h : 4 ≤ R) (z : ℂ) : ‖qc R z - z‖ ≤ 2 / R ^ 192 := by
  have hdecomp :
      qc R z - z =
        ((q R z.re - z.re : ℝ) : ℂ) + ((q R z.im - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [qc]
  rw [hdecomp]
  have hre : |q R z.re - z.re| ≤ 1 / R ^ 192 := q_err h z.re
  have him : |q R z.im - z.im| ≤ 1 / R ^ 192 := q_err h z.im
  calc ‖((q R z.re - z.re : ℝ) : ℂ) + ((q R z.im - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((q R z.re - z.re : ℝ) : ℂ)‖ + ‖((q R z.im - z.im : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |q R z.re - z.re| + |q R z.im - z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 / R ^ 192 + 1 / R ^ 192 := add_le_add hre him
    _ = 2 / R ^ 192 := by ring

theorem q_exp_indicator {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L) (x y : ℕ) :
    q R (Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2)) = if x = y then 1 else 0 := by
  subst hR
  have hR192_pos : (0 : ℝ) < ((2 : ℝ) ^ L) ^ 192 := by positivity
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.exp_zero, one_mul, q]
    have hint : ((2 : ℝ) ^ L) ^ 192 = (((2 ^ L) ^ 192 : ℕ) : ℝ) := by push_cast; rfl
    rw [hint, Int.floor_natCast, Int.cast_natCast]
    exact div_self (by positivity)
  · simp only [hxy, ↓reduceIte, q]
    have hdiff : (1 : ℝ) ≤ ((x : ℝ) - (y : ℝ)) ^ 2 := by
      have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
      have habs : (1 : ℤ) ≤ |(x : ℤ) - (y : ℤ)| := Int.one_le_abs hne
      have hsq : (1 : ℤ) ≤ ((x : ℤ) - (y : ℤ)) ^ 2 := by nlinarith [sq_abs ((x : ℤ) - (y : ℤ))]
      exact_mod_cast hsq
    have harg : -192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 ≤ -(192 * (L : ℝ)) := by
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith
    have hexp_le :
        Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) ≤ Real.exp (-(192 * (L : ℝ))) :=
      Real.exp_le_exp.mpr harg
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hpow_lt : ((2 : ℝ) ^ L) ^ 192 < Real.exp (192 * (L : ℝ)) := by
      have hn : 0 < 192 * L := by omega
      have h1 : (2 : ℝ) ^ (192 * L) < (Real.exp 1) ^ (192 * L) :=
        pow_lt_pow_left₀ h2lt (by norm_num) hn.ne'
      have h2 : ((2 : ℝ) ^ L) ^ 192 = (2 : ℝ) ^ (192 * L) := by
        rw [← pow_mul, Nat.mul_comm]
      have h3 : (Real.exp 1) ^ (192 * L) = Real.exp (192 * (L : ℝ)) := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf
      linarith
    have hprod_lt :
        Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192 < 1 := by
      calc Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192
          ≤ Real.exp (-(192 * (L : ℝ))) * ((2 : ℝ) ^ L) ^ 192 :=
            mul_le_mul_of_nonneg_right hexp_le hR192_pos.le
        _ < Real.exp (-(192 * (L : ℝ))) * Real.exp (192 * (L : ℝ)) :=
            mul_lt_mul_of_pos_left hpow_lt (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod_nonneg :
        0 ≤ Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192 :=
      mul_nonneg (Real.exp_pos _).le hR192_pos.le
    have hfl :
        ⌊Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨hprod_nonneg, hprod_lt⟩
    rw [hfl]
    simp

end Grid
