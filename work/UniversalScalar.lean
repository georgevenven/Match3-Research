import Mathlib.Analysis.Fourier.ZMod

noncomputable section
namespace UniversalScalar

theorem bound {N : ℕ} (h : 32 ≤ N) :
    ((N : ℝ) ^ 4) ^ N * ((N : ℝ) * ((5 : ℝ) / N) ^ (10 * N)) < 1 := by
  have hN : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hpair : ((5 : ℝ) / N) ^ 2 ≤ 1 / (N : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
    nlinarith
  have hpow : ((5 : ℝ) / N) ^ (10 * N) ≤ (1 / (N : ℝ)) ^ (5 * N) := by
    have h10 : 10 * N = 2 * (5 * N) := by omega
    rw [h10, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hpair (5 * N)
  have hmul :
      ((N : ℝ) ^ 4) ^ N * ((N : ℝ) * ((5 : ℝ) / N) ^ (10 * N)) ≤
        ((N : ℝ) ^ 4) ^ N * ((N : ℝ) * (1 / (N : ℝ)) ^ (5 * N)) := by
    gcongr
  have hcancel :
      ((N : ℝ) ^ 4) ^ N * ((N : ℝ) * (1 / (N : ℝ)) ^ (5 * N)) = (N : ℝ) / (N : ℝ) ^ N := by
    rw [← pow_mul, one_div_pow, show 5 * N = 4 * N + N by omega, pow_add]
    field_simp [hNne]
  have hlt : (N : ℝ) / (N : ℝ) ^ N < 1 := by
    rw [div_lt_one (pow_pos hNpos N)]
    have hpow_lt : (N : ℝ) ^ 1 < (N : ℝ) ^ N :=
      pow_lt_pow_right₀ (by linarith) (by omega)
    simpa using hpow_lt
  exact lt_of_le_of_lt (hmul.trans_eq hcancel) hlt

end UniversalScalar
