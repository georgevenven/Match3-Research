import PrimeGrowth

namespace PrimeCalls

open PrimeBudget Filter

def calls (a : ℕ) := steps a * (9*(R a+1)) + 90*(Q a+1)^3

theorem bound {a : ℕ} (ha : 3 ≤ a) : calls a ≤ 2^(210*a^2) := by
  have ha_pow : a ≤ 2 ^ a := le_of_lt Nat.lt_two_pow_self
  have hsteps : steps a ≤ 2 ^ (a + 2) := by
    calc
      steps a = 3 * a := rfl
      _ ≤ 4 * 2 ^ a := Nat.mul_le_mul (by decide) ha_pow
      _ = 2 ^ (a + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_comm]
  have hR1 : R a + 1 ≤ 2 ^ (a ^ 2 + 1) := by
    have hRpos : 1 ≤ R a := Nat.one_le_pow _ _ (by decide)
    have hRle : R a ≤ 2 ^ (a ^ 2) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    calc
      R a + 1 ≤ 2 * R a := by omega
      _ ≤ 2 * 2 ^ (a ^ 2) := Nat.mul_le_mul_left 2 hRle
      _ = 2 ^ (a ^ 2 + 1) := by ring
  have hterm1 : steps a * (9 * (R a + 1)) ≤ 2 ^ (209 * a ^ 2) := by
    have hexp1 : a + 2 + 4 + (a ^ 2 + 1) ≤ 209 * a ^ 2 := by nlinarith
    calc
      steps a * (9 * (R a + 1))
          ≤ 2 ^ (a + 2) * (2 ^ 4 * 2 ^ (a ^ 2 + 1)) :=
            Nat.mul_le_mul hsteps (Nat.mul_le_mul (by decide) hR1)
      _ = 2 ^ (a + 2 + 4 + (a ^ 2 + 1)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
      _ ≤ 2 ^ (209 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp1
  have hQ1 : Q a + 1 ≤ 2 ^ (64 * a ^ 2 + 1) := by
    have hQpos : 1 ≤ Q a := Nat.one_le_pow _ _ (by decide)
    calc
      Q a + 1 ≤ 2 * Q a := by omega
      _ = 2 * 2 ^ (64 * a ^ 2) := rfl
      _ = 2 ^ (64 * a ^ 2 + 1) := by ring
  have hterm2 : 90 * (Q a + 1) ^ 3 ≤ 2 ^ (209 * a ^ 2) := by
    have hexp2 : 7 + (64 * a ^ 2 + 1) * 3 ≤ 209 * a ^ 2 := by nlinarith
    calc
      90 * (Q a + 1) ^ 3
          ≤ 2 ^ 7 * (2 ^ (64 * a ^ 2 + 1)) ^ 3 :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hQ1 3)
      _ = 2 ^ (7 + (64 * a ^ 2 + 1) * 3) := by
            rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (209 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp2
  have hexp3 : 209 * a ^ 2 + 1 ≤ 210 * a ^ 2 := by nlinarith
  calc
    calls a = steps a * (9 * (R a + 1)) + 90 * (Q a + 1) ^ 3 := rfl
    _ ≤ 2 ^ (209 * a ^ 2) + 2 ^ (209 * a ^ 2) := Nat.add_le_add hterm1 hterm2
    _ = 2 ^ (209 * a ^ 2 + 1) := by ring
    _ ≤ 2 ^ (210 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp3

theorem subpower (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (calls (PrimeGrowth.scale N) : ℝ) < (N : ℝ) ^ δ := by
  filter_upwards [eventually_ge_atTop (2 ^ 27), PrimeGrowth.subpower δ hd] with N hN hsub
  have h3 : 3 ≤ PrimeGrowth.scale N := (PrimeGrowth.sandwich hN).1
  have hbdR : (calls (PrimeGrowth.scale N) : ℝ) ≤ (2 : ℝ) ^ (210 * PrimeGrowth.scale N ^ 2) := by
    exact_mod_cast bound h3
  exact lt_of_le_of_lt hbdR hsub

end PrimeCalls
