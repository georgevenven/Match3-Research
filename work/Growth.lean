import Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Growth

open Filter Asymptotics

private lemma bits_le_log (N : ℕ) (hN : 4 ≤ N) :
    (FixedMatch.bits N : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
  have hclog_gt : 1 < Nat.clog 2 (2 * N) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have hbits : FixedMatch.bits N = Nat.clog 2 (2 * N) := by
    unfold FixedMatch.bits
    omega
  have hlt : 2 ^ (Nat.clog 2 (2 * N)).pred < 2 * N :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have hpow : 2 ^ FixedMatch.bits N < 4 * N := by
    have hs : (Nat.clog 2 (2 * N)).pred + 1 = FixedMatch.bits N := by
      rw [Nat.pred_eq_sub_one, hbits]
      omega
    rw [← hs, pow_succ]
    omega
  have hpowR : ((2 : ℝ) ^ FixedMatch.bits N) < (4 : ℝ) * (N : ℝ) := by
    exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ FixedMatch.bits N) < Real.log ((4 : ℝ) * (N : ℝ)) :=
    Real.log_lt_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
  have hlog4 : Real.log (4 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

theorem subpower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, (200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3 < (N : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 200000000 * (2 / Real.log 2) ^ 3
  have hC : 0 < C := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hδ).bound (by positivity : 0 < (2 * C)⁻¹)
  have hnat : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ) ^ (3 : ℝ)‖ ≤ (2 * C)⁻¹ * ‖(N : ℝ) ^ δ‖ :=
    tendsto_natCast_atTop_atTop.eventually ho
  filter_upwards [hnat, eventually_ge_atTop 4] with N hN h4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hrpow_pos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
      Real.norm_of_nonneg hrpow_pos.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hN
  have hb := bits_le_log N h4
  have hb3 : (FixedMatch.bits N : ℝ) ^ 3 ≤ ((2 / Real.log 2) * Real.log (N : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hb 3
  have hstep : (200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3 ≤ C * Real.log (N : ℝ) ^ 3 := by
    calc (200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3
        ≤ 200000000 * ((2 / Real.log 2) * Real.log (N : ℝ)) ^ 3 := by gcongr
      _ = C * Real.log (N : ℝ) ^ 3 := by simp only [C]; ring
  have hstep2 : C * Real.log (N : ℝ) ^ 3 ≤ (1 / 2) * (N : ℝ) ^ δ := by
    have hmul := mul_le_mul_of_nonneg_left hN hC.le
    calc C * Real.log (N : ℝ) ^ 3
        ≤ C * ((2 * C)⁻¹ * (N : ℝ) ^ δ) := hmul
      _ = (1 / 2) * (N : ℝ) ^ δ := by field_simp
  linarith

end Growth
