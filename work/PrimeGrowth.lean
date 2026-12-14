import PrimeBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PrimeGrowth

open Filter

def scale (N : ℕ) : ℕ :=
  Nat.findGreatest (fun a => 2 ^ (a ^ 3) ≤ N) N

theorem sandwich {N : ℕ} (hn : 2 ^ 27 ≤ N) :
    3 ≤ scale N ∧ 2 ^ (scale N ^ 3) ≤ N ∧ N < 2 ^ ((scale N + 1) ^ 3) := by
  have h3N : 3 ≤ N := le_trans (by decide : 3 ≤ 2 ^ 27) hn
  have hP3 : 2 ^ (3 ^ 3) ≤ N := by simpa using hn
  have h3 : 3 ≤ scale N := Nat.le_findGreatest h3N hP3
  have hle : 2 ^ (scale N ^ 3) ≤ N :=
    Nat.findGreatest_spec (P := fun a => 2 ^ (a ^ 3) ≤ N) h3N hP3
  have ha_le_cube : scale N ≤ scale N ^ 3 := Nat.le_self_pow (by decide) _
  have ha1_le_pow : scale N + 1 ≤ 2 ^ scale N := Nat.lt_two_pow_self
  have ha1_le_N : scale N + 1 ≤ N :=
    le_trans ha1_le_pow (le_trans (Nat.pow_le_pow_right (by decide) ha_le_cube) hle)
  have hnot : ¬ (2 ^ ((scale N + 1) ^ 3) ≤ N) :=
    Nat.findGreatest_is_greatest (P := fun a => 2 ^ (a ^ 3) ≤ N)
      (Nat.lt_succ_self (scale N)) ha1_le_N
  exact ⟨h3, hle, Nat.lt_of_not_ge hnot⟩

theorem subpower (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((2 : ℝ) ^ (210 * scale N ^ 2)) < (N : ℝ) ^ δ := by
  let c : ℕ := max 3 (Nat.floor (210 / δ) + 1)
  have hc3 : 3 ≤ c := le_max_left _ _
  have hc_gt : 210 / δ < (c : ℝ) := by
    have hfl : 210 / δ < (Nat.floor (210 / δ) : ℝ) + 1 := Nat.lt_floor_add_one (210 / δ)
    have hle : (Nat.floor (210 / δ) + 1 : ℕ) ≤ c := le_max_right _ _
    have hleR : (Nat.floor (210 / δ) : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hle
    exact lt_of_lt_of_le hfl hleR
  filter_upwards [eventually_ge_atTop (2 ^ (c ^ 3))] with N hN
  have h27 : 2 ^ 27 ≤ N := by
    have hcube : 27 ≤ c ^ 3 := Nat.pow_le_pow_left hc3 3
    exact le_trans (Nat.pow_le_pow_right (by decide) hcube) hN
  obtain ⟨h3, hle, hlt⟩ := sandwich h27
  have hc_le : c ≤ scale N := by
    by_contra h
    push_neg at h
    have h1 : scale N + 1 ≤ c := h
    have h2 : (scale N + 1) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left h1 3
    have h3' : 2 ^ ((scale N + 1) ^ 3) ≤ 2 ^ (c ^ 3) := Nat.pow_le_pow_right (by decide) h2
    omega
  have ha_gt : 210 / δ < (scale N : ℝ) := lt_of_lt_of_le hc_gt (by exact_mod_cast hc_le)
  have ha_mul : (210 : ℝ) < (scale N : ℝ) * δ := (div_lt_iff₀ hd).mp ha_gt
  have ha_pos : (0 : ℝ) < (scale N : ℝ) := by exact_mod_cast (by omega : 0 < scale N)
  have hexp : ((210 * scale N ^ 2 : ℕ) : ℝ) < ((scale N ^ 3 : ℕ) : ℝ) * δ := by
    push_cast
    nlinarith [sq_pos_of_pos ha_pos]
  have hleR : ((2 : ℝ) ^ (scale N ^ 3)) ≤ (N : ℝ) := by exact_mod_cast hle
  calc
    ((2 : ℝ) ^ (210 * scale N ^ 2))
        = (2 : ℝ) ^ ((210 * scale N ^ 2 : ℕ) : ℝ) := (Real.rpow_natCast (2 : ℝ) _).symm
    _ < (2 : ℝ) ^ (((scale N ^ 3 : ℕ) : ℝ) * δ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
    _ = ((2 : ℝ) ^ ((scale N ^ 3 : ℕ) : ℝ)) ^ δ := Real.rpow_mul (by norm_num) _ _
    _ = ((2 : ℝ) ^ (scale N ^ 3)) ^ δ := by rw [Real.rpow_natCast]
    _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hleR hd.le

end PrimeGrowth
