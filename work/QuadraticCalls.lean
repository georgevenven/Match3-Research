import Quadratic
import PrimeCalls

namespace QuadraticCalls

open PrimeBudget PrimeGrowth QuadraticBudget Filter

def calls (a : ℕ) := retries a * (digits a * (9 * (R a + 1)) + 90 * (Q a ^ 2 + 1) ^ 3)

theorem bound {a : ℕ} (ha : 4 ≤ a) : calls a ≤ 2 ^ (420 * a ^ 2) := by
  have ha1_pow : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have ha_pow : a ≤ 2 ^ a := le_of_lt Nat.lt_two_pow_self
  have hret : retries a ≤ 2 ^ (2 * a + 1) := by
    calc
      retries a = 2 * (a + 1) ^ 2 := rfl
      _ ≤ 2 * (2 ^ a) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ha1_pow 2)
      _ = 2 ^ (2 * a + 1) := by
        rw [← pow_mul]
        have h : 2 * 2 ^ (a * 2) = 2 ^ (a * 2 + 1) := by ring
        rw [h]
        congr 1
        ring
  have hdig : digits a ≤ 2 ^ (a + 1) := by
    calc
      digits a = 2 * a := rfl
      _ ≤ 2 * 2 ^ a := Nat.mul_le_mul_left 2 ha_pow
      _ = 2 ^ (a + 1) := by ring
  have hR1 : R a + 1 ≤ 2 ^ (a ^ 2 + 1) := by
    have hRpos : 1 ≤ R a := Nat.one_le_pow _ _ (by decide)
    have hRle : R a ≤ 2 ^ (a ^ 2) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    calc
      R a + 1 ≤ 2 * R a := by omega
      _ ≤ 2 * 2 ^ (a ^ 2) := Nat.mul_le_mul_left 2 hRle
      _ = 2 ^ (a ^ 2 + 1) := by ring
  have hterm1 : digits a * (9 * (R a + 1)) ≤ 2 ^ (395 * a ^ 2) := by
    have hexp1 : a + 1 + 4 + (a ^ 2 + 1) ≤ 395 * a ^ 2 := by nlinarith
    calc
      digits a * (9 * (R a + 1))
          ≤ 2 ^ (a + 1) * (2 ^ 4 * 2 ^ (a ^ 2 + 1)) :=
            Nat.mul_le_mul hdig (Nat.mul_le_mul (by decide) hR1)
      _ = 2 ^ (a + 1 + 4 + (a ^ 2 + 1)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
      _ ≤ 2 ^ (395 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp1
  have hQ2 : Q a ^ 2 + 1 ≤ 2 ^ (128 * a ^ 2 + 1) := by
    have hQpos : 1 ≤ Q a ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
    calc
      Q a ^ 2 + 1 ≤ 2 * Q a ^ 2 := by omega
      _ = 2 * (2 ^ (64 * a ^ 2)) ^ 2 := rfl
      _ = 2 ^ (128 * a ^ 2 + 1) := by
        rw [← pow_mul]
        have h : 2 * 2 ^ (64 * a ^ 2 * 2) = 2 ^ (64 * a ^ 2 * 2 + 1) := by ring
        rw [h]
        congr 1
        ring
  have hterm2 : 90 * (Q a ^ 2 + 1) ^ 3 ≤ 2 ^ (395 * a ^ 2) := by
    have hexp2 : 7 + (128 * a ^ 2 + 1) * 3 ≤ 395 * a ^ 2 := by nlinarith
    calc
      90 * (Q a ^ 2 + 1) ^ 3
          ≤ 2 ^ 7 * (2 ^ (128 * a ^ 2 + 1)) ^ 3 :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hQ2 3)
      _ = 2 ^ (7 + (128 * a ^ 2 + 1) * 3) := by
            rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (395 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp2
  have hexp3 : 2 * a + 1 + (395 * a ^ 2 + 1) ≤ 420 * a ^ 2 := by nlinarith
  calc
    calls a = retries a * (digits a * (9 * (R a + 1)) + 90 * (Q a ^ 2 + 1) ^ 3) := rfl
    _ ≤ 2 ^ (2 * a + 1) * (2 ^ (395 * a ^ 2) + 2 ^ (395 * a ^ 2)) :=
          Nat.mul_le_mul hret (Nat.add_le_add hterm1 hterm2)
    _ = 2 ^ (2 * a + 1) * 2 ^ (395 * a ^ 2 + 1) := by ring
    _ = 2 ^ (2 * a + 1 + (395 * a ^ 2 + 1)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (420 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp3

theorem subpower (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (calls (scale N) : ℝ) < (N : ℝ) ^ δ := by
  filter_upwards [eventually_ge_atTop (2 ^ 64), PrimeGrowth.subpower (δ / 2) (half_pos hd)] with
    N hN hsub
  have h4 : 4 ≤ scale N := Quadratic.high hN
  have hbdR : (calls (scale N) : ℝ) ≤ (2 : ℝ) ^ (420 * scale N ^ 2) := by
    exact_mod_cast bound h4
  have hpow : (2 : ℝ) ^ (420 * scale N ^ 2) = ((2 : ℝ) ^ (210 * scale N ^ 2)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  have hsq : ((2 : ℝ) ^ (210 * scale N ^ 2)) ^ 2 < ((N : ℝ) ^ (δ / 2)) ^ 2 :=
    pow_lt_pow_left₀ hsub (by positivity) (by decide)
  have hrhs : ((N : ℝ) ^ (δ / 2)) ^ 2 = (N : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    push_cast
    ring
  calc
    (calls (scale N) : ℝ) ≤ (2 : ℝ) ^ (420 * scale N ^ 2) := hbdR
    _ = ((2 : ℝ) ^ (210 * scale N ^ 2)) ^ 2 := hpow
    _ < ((N : ℝ) ^ (δ / 2)) ^ 2 := hsq
    _ = (N : ℝ) ^ δ := hrhs

end QuadraticCalls
