import Growth
import BlockBudget

namespace CountGrowth
open SparseAlgorithm Filter

def budget (N M : ℕ) := 25090560 * (3 * limit N + 45) * bits N M

theorem gap : ∀ᶠ N : ℕ in Filter.atTop, ∀ M : ℕ, M ≤ N^4 → 8192 * budget N M < N := by
  filter_upwards [Growth.subpower ((1 : ℝ) / 4) (by norm_num),
    eventually_ge_atTop (20000 ^ 4)] with N hsub hN
  intro M hM
  have h2 : 2 ≤ N := by omega
  have hlog : bits N M ≤ 4 * Nat.clog 2 N := BlockBudget.log_bound h2 hM
  have hfb : Nat.clog 2 N ≤ FixedMatch.bits N :=
    (Nat.clog_mono_right 2 (by omega : N ≤ 2 * N)).trans (le_max_right 2 _)
  have hbits : bits N M ≤ 4 * FixedMatch.bits N := hlog.trans (Nat.mul_le_mul_left 4 hfb)
  have h51 : 51 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hlim : 3 * limit N + 45 ≤ 4 * Nat.sqrt N := by
    unfold limit
    omega
  have hnat : 8192 * budget N M ≤ 20000 * 200000000 * Nat.sqrt N * FixedMatch.bits N := by
    calc 8192 * budget N M
        = 8192 * (25090560 * (3 * limit N + 45) * bits N M) := rfl
      _ ≤ 8192 * (25090560 * (4 * Nat.sqrt N) * (4 * FixedMatch.bits N)) := by gcongr
      _ = 3288669880320 * Nat.sqrt N * FixedMatch.bits N := by ring
      _ ≤ 20000 * 200000000 * Nat.sqrt N * FixedMatch.bits N := by gcongr; norm_num
  have hfb1 : (1 : ℝ) ≤ (FixedMatch.bits N : ℝ) := by
    exact_mod_cast (show 1 ≤ FixedMatch.bits N from (by decide : 1 ≤ 2).trans (le_max_left 2 _))
  have hfb3 : (FixedMatch.bits N : ℝ) ≤ (FixedMatch.bits N : ℝ) ^ 3 := by
    have hsq : (1 : ℝ) ≤ (FixedMatch.bits N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsqrt_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by exact_mod_cast (by omega : 0 < Nat.sqrt N)
  have hreal : (8192 * budget N M : ℝ) < 20000 * (Nat.sqrt N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hc : (8192 * budget N M : ℝ) ≤
        20000 * (Nat.sqrt N : ℝ) * (200000000 * (FixedMatch.bits N : ℝ)) := by
      have hcast : ((8192 * budget N M : ℕ) : ℝ) ≤
          ((20000 * 200000000 * Nat.sqrt N * FixedMatch.bits N : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hstep : 200000000 * (FixedMatch.bits N : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := by
      linarith
    have hmul : 20000 * (Nat.sqrt N : ℝ) * (200000000 * (FixedMatch.bits N : ℝ)) <
        20000 * (Nat.sqrt N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_lt_mul_of_pos_left hstep (by positivity)
    exact lt_of_le_of_lt hc hmul
  have hpow4 : ((8192 * budget N M : ℝ)) ^ 4 < (N : ℝ) ^ 4 := by
    have h1 := pow_lt_pow_left₀ hreal (by positivity) (by decide : 4 ≠ 0)
    have hrpow : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
      exact_mod_cast (show Nat.sqrt N ^ 2 ≤ N by rw [sq]; exact Nat.sqrt_le N)
    have hNbig : (20000 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN
    have h2 : (20000 * (Nat.sqrt N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ (N : ℝ) ^ 4 := by
      calc (20000 * (Nat.sqrt N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4
          = (20000 : ℝ) ^ 4 * ((Nat.sqrt N : ℝ) ^ 2) ^ 2 * ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by ring
        _ = (20000 : ℝ) ^ 4 * ((Nat.sqrt N : ℝ) ^ 2) ^ 2 * (N : ℝ) := by rw [hrpow]
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 * (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ 4 := by ring
    exact lt_of_lt_of_le h1 h2
  have hltR : (8192 * budget N M : ℝ) < (N : ℝ) :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
  exact_mod_cast hltR

end CountGrowth
