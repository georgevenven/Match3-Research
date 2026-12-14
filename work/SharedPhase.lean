import FourierLayer

/-!
One family of real exponential features approximates all harmonics up
to a prescribed order. B controls the length of the integer representation.
L, generally larger, controls precision and the polynomial degree.
-/
noncomputable section
namespace SharedPhase
open Finset Complex PhaseKernel PhaseBounds PhaseApprox Grid

variable {B P L t T : ℕ} {R : ℝ}

def angle (B P T : ℕ) : ℝ := (T:ℝ) / (4 * B * P)
def logit (B P T h : ℕ) : ℝ := -(h:ℝ) * angle B P T
def logitQ (R : ℝ) (B P T h : ℕ) : ℝ := q R (FixedScores.slope B P h) * T
def w (L B t h : ℕ) : ℂ := monomial (rate (t*B)) (48*L) h
def wq (R : ℝ) (L B t h : ℕ) : ℂ := qc R (w L B t h)
def core (L B P t T : ℕ) : ℂ :=
  ∑ h ∈ range (48*L+1), w L B t h * (Real.exp (logit B P T h) : ℂ)
def gridCore (R : ℝ) (L B P t T : ℕ) : ℂ :=
  ∑ h ∈ range (48*L+1), wq R L B t h * (Real.exp (logit B P T h) : ℂ)

theorem angle_bounds [NeZero P] (hb : 0 < B) (ht : T ≤ B*P) :
    0 ≤ angle B P T ∧ angle B P T ≤ 1/4 := by
  unfold angle
  refine ⟨by positivity, ?_⟩
  have hp := NeZero.pos P
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (T : ℝ) ≤ (B:ℝ)*P := by exact_mod_cast ht
  linarith

theorem nonpos (B P T h : ℕ) : logit B P T h ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by simp) (by unfold angle; positivity)

theorem bound_rate (ht : t*B ≤ L) : ‖rate (t*B)‖ ≤ ((32*L:ℕ) : ℝ) :=
  (rate_bound _).trans (by exact_mod_cast Nat.mul_le_mul_left 32 ht)

theorem weights (ht : t*B ≤ L) :
    ∑ h ∈ range (48*L+1), ‖w L B t h‖ ≤ (2:ℝ)^(128*L+1) := by
  have hh := monomial_norm_sum_le _ (32*L) (48*L) (bound_rate ht)
  rwa [show 32*L + 2*(48*L) + 1 = 128*L+1 by omega] at hh

theorem phase [NeZero P] (hb : 0 < B) (t T : ℕ) :
    cexp (rate (t*B) * angle B P T) = ZMod.stdAddChar (T : ZMod P) ^ t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← Complex.exp_nat_mul]
  have h₁ : (B : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h₂ : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  unfold rate angle
  push_cast
  congr 1
  field_simp
  ring

theorem core_eq (L B P t T : ℕ) :
    core L B P t T = partialSum (rate (t*B)) (48*L) (angle B P T) := by
  unfold core w logit partialSum
  rw [poly_expansion]
  refine sum_congr rfl fun h _ => ?_
  rw [ofReal_exp, ← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul, mul_neg]

theorem error [NeZero P] (hL : 0 < L) (hb : 0 < B) (ht : t*B ≤ L) (hT : T ≤ B*P) :
    ‖core L B P t T - ZMod.stdAddChar (T : ZMod P)^t‖ ≤ 1 / ((2:ℝ)^L)^10 := by
  rw [core_eq, ← phase hb, ← pow_mul, mul_comm L]
  have hh := angle_bounds hb hT
  exact (approximation _ (32*L) (48*L) (rate_re _) (bound_rate ht) hh.1 hh.2).trans
    (bound_arithmetic hL)

theorem wq_bound (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (ht : t*B ≤ L)
    {h : ℕ} (hh : h ∈ range (48*L+1)) : ‖wq R L B t h‖ ≤ R^130 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hq := (qc_err hr (w L B t h)).trans (FixedRow.eps hr (show 0 ≤ 190 by decide))
  have hw := (single_le_sum (f:=fun h => ‖w L B t h‖) (fun _ _ => norm_nonneg _) hh).trans (weights ht)
  rw [show (2:ℝ)^(128*L+1) = 2 * R^128 by rw [hR,pow_succ,← pow_mul,mul_comm L,mul_comm]] at hw
  have hm : 4 * R^128 ≤ R^130 := by
    rw [show 130 = 2+128 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h1 : 1 ≤ R^128 := one_le_pow₀ (by linarith)
  unfold wq
  rw [pow_zero, div_one] at hq
  linarith [norm_sub_norm_le (qc R (w L B t h)) (w L B t h)]

theorem grid_error [NeZero P] (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hb : 0 < B) (ht : t*B ≤ L) (hT : T ≤ B*P) :
    ‖gridCore R L B P t T - ZMod.stdAddChar (T : ZMod P)^t‖ ≤ 2/R^10 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hk := error (by omega : 0 < L) hb ht hT
  rw [← hR] at hk
  let u := fun h => (Real.exp (logit B P T h) : ℂ)
  have hu : ∀ h ∈ range (48*L+1), ‖u h‖ ≤ R^5 := by
    intro h _
    have hh := Real.exp_le_one_iff.mpr (nonpos B P T h)
    simpa [u] using hh.trans (one_le_pow₀ (by linarith : 1 ≤ R) (n:=5))
  have he : ‖gridCore R L B P t T - core L B P t T‖ ≤ 1/R^41 :=
    HeadError.head_error_strong hL hR (w L B t) (wq R L B t) u u (weights ht) hu
      (fun h _ => (qc_err hr _).trans (FixedRow.eps hr le_rfl))
      (fun _ _ => by rw [sub_self,norm_zero]; positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (core L B P t T) _).trans ?_
  have hi : 1/R^41 ≤ 1/R^10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  refine (add_le_add (he.trans hi) hk).trans_eq ?_
  ring

end SharedPhase
