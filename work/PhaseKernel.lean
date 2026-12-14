import PhaseApprox

/-!
Uniform approximation of a modular character by O(L) real exponentials.
Each score uses a dot product of L binary digits and L reduced residues.
-/
noncomputable section
open Finset Complex PhaseBounds PhaseApprox BinaryPhase
namespace PhaseKernel

def rate (L : ℕ) : ℂ := (8 : ℂ) * Real.pi * L * I

def angle (L M a b : ℕ) : ℝ :=
  (binaryPhaseSum L M a b : ℝ) / (4 * L * M)

def weight (L h : ℕ) : ℂ := monomial (rate L) (48 * L) h

def kernel (L M a b : ℕ) : ℂ :=
  ∑ h ∈ range (48 * L + 1), weight L h * (Real.exp (-h * angle L M a b) : ℂ)

lemma rate_re (L : ℕ) : (rate L).re = 0 := by simp [rate]

lemma rate_bound (L : ℕ) : ‖rate L‖ ≤ ((32*L : ℕ) : ℝ) := by
  simp only [rate, norm_mul, norm_I, mul_one, norm_natCast, norm_real,
    Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α:=ℝ) L)]

theorem weight_budget (L : ℕ) :
    ∑ h ∈ range (48 * L + 1), ‖weight L h‖ ≤ (2:ℝ)^(128 * L + 1) := by
  have hh := monomial_norm_sum_le (rate L) (32*L) (48*L) (rate_bound L)
  rwa [show 32*L + 2*(48*L) + 1 = 128*L+1 by omega] at hh

lemma angle_range {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (a b : ℕ) :
    0 ≤ angle L M a b ∧ angle L M a b ≤ 1/4 := by
  unfold angle
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (binaryPhaseSum L M a b : ℝ) ≤ (L:ℝ)*M := by
    exact_mod_cast (binaryPhaseSum_le (L:=L) (a:=a) (b:=b) hM)
  linarith

theorem kernel_eq (L M a b : ℕ) :
    kernel L M a b = partialSum (rate L) (48*L) (angle L M a b) := by
  unfold kernel partialSum weight
  rw [poly_expansion]
  refine sum_congr rfl fun h _ => ?_
  rw [ofReal_exp, ← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul, mul_neg]

theorem phase_eq {L M a b : ℕ} [NeZero M] (hL : 0 < L) (ha : a < 2^L) :
    cexp (rate L * angle L M a b) =
      ZMod.stdAddChar ((a : ZMod M) * (b : ZMod M)) := by
  rw [← stdAddChar_binaryPhaseSum ha, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold rate angle
  push_cast
  congr 1
  field_simp
  ring

lemma bound_arithmetic {L : ℕ} (hL : 0 < L) :
    (((48*L:ℕ):ℝ) + ((32*L:ℕ):ℝ)) * 2^(32*L+48*L) *
        (1/4:ℝ)^(48*L) * (1/4) ≤ 1 / (2:ℝ)^(10*L) := by
  have hp : (L:ℝ) ≤ 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hp' : (20:ℝ) * L ≤ 2^(6*L) := by
    have hh : (20:ℝ) ≤ 2^(5*L) := calc
      (20:ℝ) ≤ 2^5 := by norm_num
      _ ≤ 2^(5*L) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show 6*L = 5*L + L by omega, pow_add]
    exact mul_le_mul hh hp (by positivity) (by positivity)
  rw [div_pow, one_pow, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  push_cast
  field_simp
  rw [show 2*(48*L) = 6*L + (32*L+48*L) + 10*L by omega]
  have hmul := mul_le_mul_of_nonneg_right hp' (show (0:ℝ) ≤ 2^(32*L+48*L) * 2^(10*L) by positivity)
  simp only [pow_add] at hmul ⊢
  linarith

/-- Uniform bound, with no primality or power-of-two assumption on M. -/
theorem kernel_error {L M a b : ℕ} [NeZero M] (hL : 0 < L) (ha : a < 2^L) :
    ‖kernel L M a b - ZMod.stdAddChar ((a : ZMod M) * (b : ZMod M))‖ ≤
      1 / (2:ℝ)^(10*L) := by
  rw [kernel_eq, ← phase_eq hL ha]
  have hh := angle_range hL (NeZero.pos M) a b
  exact (approximation _ (32*L) (48*L) (rate_re L) (rate_bound L) hh.1 hh.2).trans
    (bound_arithmetic hL)

end PhaseKernel
