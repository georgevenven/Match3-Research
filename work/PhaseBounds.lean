import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coefficient Estimates for the Fourier Kernel Argument

Defines the generalized binomial series coefficients `coeff w k`, bounds their norms by
`Nat.choose (A + k) k ≤ 2 ^ (A + k)` whenever `‖w‖ ≤ A`, expands
`∑ k ∈ Finset.range (K + 1), coeff w k * (1 - y) ^ k` into monomials `monomial w K h * y ^ h`,
and bounds `∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤ 2 ^ (A + 2 * K + 1)`.
-/

namespace PhaseBounds

open Finset

/-- Generalized binomial coefficients `(w)(w+1)⋯(w+k-1) / k!`. -/
noncomputable def coeff (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => coeff w k * ((k : ℂ) + w) / ((k : ℂ) + 1)

/-- Explicit coefficient of `y ^ h` in `∑ k ∈ range (K + 1), coeff w k * (1 - y) ^ k`. -/
noncomputable def monomial (w : ℂ) (K h : ℕ) : ℂ :=
  (-1 : ℂ) ^ h * ∑ k ∈ Finset.range (K + 1), coeff w k * (Nat.choose k h : ℂ)

private lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k < n + 1
  · calc
      Nat.choose n k ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i :=
        Finset.single_le_sum (f := fun i => Nat.choose n i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hk)
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Binomial upper bound `‖coeff w k‖ ≤ choose (A + k) k` when `‖w‖ ≤ A`. -/
theorem coeff_norm_le_choose (w : ℂ) (A : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) (k : ℕ) :
    ‖coeff w k‖ ≤ (Nat.choose (A + k) k : ℝ) := by
  induction k with
  | zero =>
    simp [coeff]
  | succ k ih =>
    rw [coeff, norm_div, norm_mul]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnorm_den : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast
      ring
    rw [hnorm_den, div_le_iff₀ hk1_pos]
    have hnorm_num : ‖(k : ℂ) + w‖ ≤ (A + k + 1 : ℝ) := by
      calc
        ‖(k : ℂ) + w‖ ≤ ‖(k : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ = (k : ℝ) + ‖w‖ := by rw [Complex.norm_natCast]
        _ ≤ (k : ℝ) + (A : ℝ) := by linarith
        _ ≤ (A + k + 1 : ℝ) := by linarith
    have hmul :
        ‖coeff w k‖ * ‖(k : ℂ) + w‖ ≤ (Nat.choose (A + k) k : ℝ) * (A + k + 1 : ℝ) :=
      mul_le_mul ih hnorm_num (norm_nonneg _) (Nat.cast_nonneg _)
    have hchoose_nat :
        Nat.choose (A + k) k * (A + k + 1) = Nat.choose (A + (k + 1)) (k + 1) * (k + 1) := by
      have h := Nat.succ_mul_choose_eq (A + k) k
      have h' : A + (k + 1) = A + k + 1 := by omega
      rw [h']
      linarith
    have hchoose :
        (Nat.choose (A + k) k : ℝ) * (A + k + 1 : ℝ) =
          (Nat.choose (A + (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hchoose_nat
    linarith

/-- Exponential upper bound `‖coeff w k‖ ≤ 2 ^ (A + k)` when `‖w‖ ≤ A`. -/
theorem coeff_bound (w : ℂ) (A : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) (k : ℕ) :
    ‖coeff w k‖ ≤ (2 : ℝ) ^ (A + k) := by
  calc
    ‖coeff w k‖ ≤ (Nat.choose (A + k) k : ℝ) := coeff_norm_le_choose w A hw k
    _ ≤ ((2 ^ (A + k) : ℕ) : ℝ) := by exact_mod_cast choose_le_two_pow (A + k) k
    _ = (2 : ℝ) ^ (A + k) := by push_cast; rfl

/-- Polynomial expansion of `∑ k ≤ K, coeff w k * (1 - y) ^ k` into monomials in `y`. -/
theorem poly_expansion (w y : ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), coeff w k * (1 - y) ^ k =
      ∑ h ∈ Finset.range (K + 1), monomial w K h * y ^ h := by
  have hterm : ∀ k ∈ Finset.range (K + 1),
      coeff w k * (1 - y) ^ k =
        ∑ h ∈ Finset.range (K + 1),
          coeff w k * (Nat.choose k h : ℂ) * (-1 : ℂ) ^ h * y ^ h := by
    intro k hk
    have hk_le : k + 1 ≤ K + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hpow :
        (1 - y) ^ k =
          ∑ h ∈ Finset.range (k + 1), (Nat.choose k h : ℂ) * (-1 : ℂ) ^ h * y ^ h := by
      rw [show (1 - y : ℂ) = (-y) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [one_pow, mul_one, show (-y : ℂ) = (-1 : ℂ) * y by ring, mul_pow]
      ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_subset (Finset.range_mono hk_le) ?_ |>.trans ?_
    · intro h _ hnot
      have hlt : k < h := by
        have := Finset.mem_range.not.mp hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · refine Finset.sum_congr rfl fun h _ => ?_
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [monomial, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma sum_two_pow_mul_two_pow_le (A K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ (A + k) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by
  induction K with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, add_zero, pow_zero, mul_one, mul_zero]
    rw [pow_succ]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
    linarith
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by positivity
    have hterm : (2 : ℝ) ^ (A + (K + 1)) * (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ (A + 2 * K + 1) := by
      rw [← pow_add, show A + (K + 1) + (K + 1) = (A + 2 * K + 1) + 1 by omega, pow_succ]
      ring
    have hrhs : (2 : ℝ) ^ (A + 2 * (K + 1) + 1) = 4 * (2 : ℝ) ^ (A + 2 * K + 1) := by
      rw [show A + 2 * (K + 1) + 1 = (A + 2 * K + 1) + 2 by omega, pow_add]
      norm_num
      ring
    linarith

/-- Sum of norms of the monomial coefficients is bounded by `2 ^ (A + 2 * K + 1)`. -/
theorem monomial_norm_sum_le (w : ℂ) (A K : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) :
    ∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by
  have h1 :
      ∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤
        ∑ h ∈ Finset.range (K + 1),
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) := by
    refine Finset.sum_le_sum fun h _ => ?_
    rw [monomial, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖∑ k ∈ Finset.range (K + 1), coeff w k * (Nat.choose k h : ℂ)‖ ≤
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k * (Nat.choose k h : ℂ)‖ :=
        norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_natCast]
  have h2 :
      ∑ h ∈ Finset.range (K + 1),
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) =
        ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (2 : ℝ) ^ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hk_le : k + 1 ≤ K + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hsum_nat : ∑ h ∈ Finset.range (K + 1), Nat.choose k h = 2 ^ k := by
      rw [← Nat.sum_range_choose k]
      symm
      refine Finset.sum_subset (Finset.range_mono hk_le) ?_
      intro h _ hnot
      have hlt : k < h := by
        have := Finset.mem_range.not.mp hnot
        omega
      exact Nat.choose_eq_zero_of_lt hlt
    exact_mod_cast hsum_nat
  have h3 :
      ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (2 : ℝ) ^ k ≤
        ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ (A + k) * (2 : ℝ) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (coeff_bound w A hw k) (by positivity)
  exact le_trans h1 (h2 ▸ le_trans h3 (sum_two_pow_mul_two_pow_le A K))

end PhaseBounds
