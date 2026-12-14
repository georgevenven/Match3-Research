import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Exact Match3 counting by two character transforms. Every modulus is allowed,
including composite ones. Indices are ordered and may be reused.
The robustness lemma takes as hypotheses absolute error bounds for the two
transforms. It does not assume a particular implementation of softmax.
-/
noncomputable section
open Finset AddChar ZMod
namespace Match3
variable {N M : ℕ} [NeZero M]

def count (x : Fin N → ZMod M) (i : Fin N) : ℕ :=
  ∑ j, ∑ k, if x i + x j + x k = 0 then 1 else 0

def spectrum (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  ∑ j, stdAddChar (x j * r)

def readout (b : ZMod M → ℂ) (a : ZMod M) : ℂ :=
  (∑ r, stdAddChar (a * r) * b r) / (M : ℂ)

omit [NeZero M] in
theorem count_pos (x : Fin N → ZMod M) (i : Fin N) :
    0 < count x i ↔ ∃ j k, x i + x j + x k = 0 := by
  simp only [count, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ,
    true_and]
  simp [Nat.pos_iff_ne_zero]

theorem character_sum (a : ZMod M) :
    ∑ r, stdAddChar (a * r) = if a = 0 then (M : ℂ) else 0 := by
  by_cases h : a = 0
  · simp [h, map_zero_eq_one, ZMod.card]
  · rw [if_neg h]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M h)

theorem character_norm (a : ZMod M) : ‖stdAddChar a‖ = 1 :=
  Circle.norm_coe (toCircle a)

/-- The positive sign in both transforms selects the negative pair sum. -/
theorem exact_count (x : Fin N → ZMod M) (i : Fin N) :
    readout (fun r => (spectrum x r)^2) (x i) = (count x i : ℂ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [readout, div_eq_iff hm]
  unfold spectrum count
  push_cast
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [← map_add_eq_mul, ← add_mul, ← add_assoc, character_sum]
  rw [add_right_comm (x i) (x k) (x j)]
  split <;> simp

theorem spectrum_bound (x : Fin N → ZMod M) (r : ZMod M) :
    ‖spectrum x r‖ ≤ (N : ℝ) := by
  unfold spectrum
  simpa only [character_norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] using norm_sum_le univ (fun j => stdAddChar (x j * r))

theorem readout_stable {b c : ZMod M → ℂ} (a : ZMod M) (δ : ℝ)
    (h : ∀ r, ‖b r - c r‖ ≤ δ) : ‖readout b a - readout c a‖ ≤ δ := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  unfold readout
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod M, δ := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul, character_norm, one_mul]
      exact h r
    _ = _ := by simp [ZMod.card]

theorem square_stable {a b : ℂ} {B ε : ℝ} (hb : ‖b‖ ≤ B)
    (he : ‖a - b‖ ≤ ε) : ‖a^2 - b^2‖ ≤ ε * (2 * B + ε) := by
  rw [sq_sub_sq, norm_mul]
  have hv : ‖a + b‖ ≤ 2 * B + ε := by
    linarith [norm_sub_norm_le a b, norm_add_le a b]
  rw [mul_comm ε]
  exact mul_le_mul hv he (norm_nonneg _) (le_trans (norm_nonneg _) hv)

/-- A single simultaneous error budget for all input lists of length N.
A is the first transform's approximate output. B includes any local squaring
error. Y is the approximate second transform at one original input. -/
theorem total_error (x : Fin N → ZMod M) (i : Fin N)
    (A B : ZMod M → ℂ) (Y : ℂ) (ε δ η : ℝ)
    (h₁ : ∀ r, ‖A r - spectrum x r‖ ≤ ε)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ δ)
    (h₃ : ‖Y - readout B (x i)‖ ≤ η) :
    ‖Y - (count x i : ℂ)‖ ≤ η + (δ + ε * (2 * N + ε)) := by
  rw [← exact_count]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (readout B (x i)) _).trans
    (add_le_add h₃ (readout_stable _ _ ?_))
  intro r
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((A r)^2) _).trans
    (add_le_add (h₂ r) (square_stable (spectrum_bound x r) (h₁ r)))

omit [NeZero M] in
theorem threshold (x : Fin N → ZMod M) (i : Fin N) (Y : ℂ)
    (h : ‖Y - (count x i : ℂ)‖ < (1 : ℝ) / 2) :
    1 / 2 < Y.re ↔ ∃ j k, x i + x j + x k = 0 := by
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re, Complex.natCast_re] at hr
  rw [← count_pos x i]
  constructor
  · intro hY
    by_contra! ha
    have h0 : count x i = 0 := by omega
    rw [h0, Nat.cast_zero] at hr
    linarith
  · intro hpos
    have h1 : (1 : ℝ) ≤ (count x i : ℝ) := by exact_mod_cast hpos
    linarith

end Match3
