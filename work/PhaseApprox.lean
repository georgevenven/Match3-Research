import PhaseBounds
import BinaryPhase

/-!
A real exponential sum approximates the complex phase on a dot product
whose two arguments have L bits. Only real scores are used in attention.
The proof uses a finite polynomial and a derivative estimate on [0, 1/4].
-/
noncomputable section
open Finset Complex PhaseBounds
namespace PhaseApprox

def partialSum (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ range (K+1), coeff w k * (1 - cexp (-(s:ℂ)))^k

def residual (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  cexp (-w * s) * partialSum w K s

def remainder (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  -cexp (-w * s) * ((K:ℂ) + w) * coeff w K * (1 - cexp (-(s:ℂ)))^K

lemma coeff_step (w : ℂ) (k : ℕ) :
    coeff w (k+1) * ((k:ℂ)+1) = coeff w k * ((k:ℂ)+w) := by
  have h : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [coeff, div_mul_cancel₀ _ h]

/-- Multiplication by exp(-ws) makes all but the last terms telescope. -/
theorem residual_derivative (w : ℂ) (K : ℕ) (s : ℝ) :
    HasDerivAt (residual w K) (remainder w K s) s := by
  have hi : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) s := by
    simpa using (hasDerivAt_id' s).ofReal_comp
  have he := (hi.const_mul (-w)).cexp
  have hy := (hi.neg.cexp).const_sub (1:ℂ)
  induction K with
  | zero =>
    unfold residual
    simpa [residual, partialSum, remainder, coeff, mul_neg] using he
  | succ k ih =>
    have ht := he.mul (((hy.pow (k+1)).const_mul (coeff w (k+1))))
    have hh := ih.add ht
    have hf : residual w (k+1) =
        residual w k + (fun x : ℝ => cexp (-w * x)) *
        (fun x : ℝ => coeff w (k+1) * (1 - cexp (-(x:ℂ)))^(k+1)) := by
      funext t
      simp only [residual, partialSum, sum_range_succ _ (k+1), mul_add,
        Pi.add_apply, Pi.mul_apply]
    rw [hf]
    convert hh using 1
    simp only [remainder, Pi.pow_apply, Pi.neg_apply, Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    linear_combination
      -(cexp (-w * s) * (1 - cexp (-(s:ℂ)))^k) * (coeff_step w k)

lemma at_zero (w : ℂ) (K : ℕ) : residual w K 0 = 1 := by
  induction K with
  | zero => simp [residual, partialSum, coeff]
  | succ K ih =>
    simpa [residual, partialSum, sum_range_succ _ (K+1)] using ih

lemma exp_norm (w : ℂ) (hw : w.re = 0) (s : ℝ) :
    ‖cexp (-w * s)‖ = 1 := by simp [Complex.norm_exp, hw]

lemma step_norm {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖1 - cexp (-(s:ℂ))‖ ≤ (1:ℝ)/4 := by
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.add_one_le_exp (-s)]

theorem remainder_bound (w : ℂ) (A K : ℕ) (hw : w.re = 0) (ha : ‖w‖ ≤ (A:ℝ))
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖remainder w K s‖ ≤ ((K:ℝ) + A) * 2^(A+K) * (1/4:ℝ)^K := by
  simp only [remainder, norm_mul, norm_neg, exp_norm w hw, one_mul, norm_pow]
  have hk : ‖(K:ℂ) + w‖ ≤ (K:ℝ)+A := by
    simpa using (norm_add_le (K:ℂ) w).trans (add_le_add le_rfl ha)
  gcongr
  · exact coeff_bound w A ha K
  · exact step_norm hs ht

theorem approximation (w : ℂ) (A K : ℕ) (hw : w.re = 0) (ha : ‖w‖ ≤ (A:ℝ))
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖partialSum w K s - cexp (w*s)‖ ≤
      ((K:ℝ) + A) * 2^(A+K) * (1/4:ℝ)^K * (1/4) := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := residual w K) (f' := remainder w K)
    (fun x _ => (residual_derivative w K x).hasDerivWithinAt)
    (fun x hx => remainder_bound w A K hw ha hx.1 hx.2)
    (convex_Icc (0:ℝ) (1/4)) (Set.left_mem_Icc.mpr (by norm_num)) (show s ∈ Set.Icc _ _ from ⟨hs,ht⟩)
  rw [at_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs] at hb
  have he : residual w K s - 1 = cexp (-w * s) * (partialSum w K s - cexp (w*s)) := by
    rw [residual, mul_sub, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [he, norm_mul, exp_norm w hw, one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end PhaseApprox
