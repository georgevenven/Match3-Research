import StarRoles
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp

/-!
A normalized read with binary values. A zero-penalty sender anchors each
denominator. The two finite precision conventions are exact softmax followed
by one floor, and floors at the exponential and normalized probabilities.
All readouts use the same strict threshold.
-/
noncomputable section
namespace StarMasks.Grid
open Finset
variable {b N d : ℕ} {x : ℝ}

inductive Mode
| real | output | inside
deriving DecidableEq

def scale (b : ℕ) : ℝ := ((2^(8*b) : ℕ) : ℝ)
def round (b : ℕ) (x : ℝ) : ℝ := (⌊x * scale b⌋₊ : ℝ) / scale b
def trunc (onGrid : Bool) (b : ℕ) (x : ℝ) := if onGrid then round b x else x

theorem pos (b : ℕ) : 0 < scale b := by unfold scale; positivity
theorem one (q : Bool) (b : ℕ) : trunc q b 1 = 1 := by
  cases q
  · rfl
  · unfold trunc round
    simp only [ite_true,one_mul]
    have h : ⌊scale b⌋₊ = (2:ℕ)^(8*b) := Nat.floor_natCast _
    rw [h]
    exact div_self (pos b).ne'

theorem below (q : Bool) (b : ℕ) (hx : 0 ≤ x) : trunc q b x ≤ x := by
  cases q
  · exact le_rfl
  · exact (div_le_iff₀ (pos b)).mpr (Nat.floor_le (mul_nonneg hx (pos b).le))

theorem nonneg (q : Bool) (b : ℕ) (hx : 0 ≤ x) : 0 ≤ trunc q b x := by
  cases q
  · exact hx
  · exact div_nonneg (Nat.cast_nonneg _) (pos b).le

theorem lost (q : Bool) (b : ℕ) (x : ℝ) : x - 1 / scale b < trunc q b x := by
  cases q
  · exact sub_lt_self _ (one_div_pos.mpr (pos b))
  · change x - 1 / scale b < (⌊x * scale b⌋₊ : ℝ) / scale b
    rw [lt_div_iff₀ (pos b),sub_mul,div_mul_cancel₀ _ (pos b).ne']
    linarith only [Nat.lt_floor_add_one (x * scale b)]

def temperature (b : ℕ) : ℝ := 16 * b
def expMass (b d : ℕ) := Real.exp (-(temperature b) * d)
def mass (m : Mode) (b d : ℕ) := trunc (m == .inside) b (expMass b d)

theorem exp_small (hd : d ≠ 0) : expMass b d ≤ 1 / scale b := by
  have he : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]
  have hw : scale b ≤ Real.exp (temperature b * d) := by
    unfold scale temperature
    push_cast
    calc
      (2:ℝ)^(8*b) ≤ (Real.exp 1)^(8*b) := pow_le_pow_left₀ (by norm_num) he.le _
      _ = Real.exp ((8*b:ℕ) : ℝ) := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) b]
  rw [expMass,neg_mul,Real.exp_neg,one_div]
  exact inv_anti₀ (pos _) hw

theorem mass_nonneg (m : Mode) (b d : ℕ) : 0 ≤ mass m b d :=
  nonneg _ _ (Real.exp_pos _).le

theorem mass_le (m : Mode) (b d : ℕ) : mass m b d ≤ 1 := by
  apply le_trans (below _ _ (Real.exp_pos _).le)
  apply Real.exp_le_one_iff.mpr
  rw [neg_mul]
  exact neg_nonpos.mpr (by unfold temperature; positivity)

theorem mass_zero (m : Mode) (b : ℕ) : mass m b 0 = 1 := by
  simp only [mass,expMass,Nat.cast_zero,mul_zero,Real.exp_zero,one]

theorem grid_large (hb : 1 ≤ b) (hN : N < 2^b) : 4 * (N:ℝ)^2 < scale b := by
  unfold scale
  have he : 4*N^2 < 2^(8*b) := by
    have h₁ := Nat.pow_lt_pow_left hN (by decide : 2 ≠ 0)
    have h₂ : 4*(2^b)^2 ≤ 2^(8*b) := by
      rw [show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁ (by decide)) h₂
  exact_mod_cast he

end StarMasks.Grid
#print axioms StarMasks.Grid.lost
#print axioms StarMasks.Grid.mass_zero
#print axioms StarMasks.Grid.grid_large
