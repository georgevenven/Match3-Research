import SharedPhase
import GenericHead

/-!
One moment bank on N real input rows. The harmonic multiplier t is a
parameter of the local postprocessing, absent from every logit.
-/
noncomputable section
namespace SharedBank
open Finset Balanced Grid SharedPhase FourierLayer
variable {B P L N t : ℕ} {R : ℝ}

def sample (mode : Mode) (g : Groups N) (R : ℝ) (B P : ℕ)
    (T : Fin N → ℕ) (v : Fin N → ℂ) (h : ℕ) : ℂ :=
  GenericHead.moment mode g R (fun j => logitQ R B P (T j) h) v

def ideal (B P : ℕ) (T : Fin N → ℕ) (v : Fin N → ℂ) (h : ℕ) : ℂ :=
  ∑ j, (Real.exp (logit B P (T j) h) : ℂ) * v j

def combine (R : ℝ) (L B t : ℕ) (u : ℕ → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), wq R L B t h * u h)

theorem exp_error (mode : Mode) (hr : 4 ≤ R) (hb : (B:ℝ) ≤ R) (hp : (P:ℝ) ≤ R)
    {T : ℕ} (hT : T ≤ B*P) (h : ℕ) :
    |GenericHead.expVal mode R (logitQ R B P T h) - Real.exp (logit B P T h)| ≤ R^3/R^192 := by
  have hR : 0 < R := by linarith
  have ht : (T:ℝ) ≤ R^2 := by
    rw [pow_two]
    exact (show (T:ℝ) ≤ (B:ℝ)*P by exact_mod_cast hT).trans
      (mul_le_mul hb hp (Nat.cast_nonneg _) hR.le)
  have hs := (q_le hr (FixedScores.slope B P h)).trans (FixedScores.slope_nonpos _ _ _)
  have hu : logitQ R B P T h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (Nat.cast_nonneg _)
  have he : logit B P T h = FixedScores.slope B P h * T := by
    unfold logit angle FixedScores.slope
    ring
  have hd : |logitQ R B P T h - logit B P T h| ≤ 1/R^192 * R^2 := by
    rw [he, logitQ, ← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) T)]
    exact mul_le_mul (q_err hr _) ht (Nat.cast_nonneg _) (by positivity)
  have hq : |GenericHead.expVal mode R (logitQ R B P T h) - Real.exp (logitQ R B P T h)| ≤
      1/R^192 := by
    cases mode with
    | fixed => exact q_err hr _
    | boundary => rw [GenericHead.expVal, sub_self, abs_zero]; positivity
  have hx := (ExpGrid.exp_lipschitz_nonpos hu (nonpos _ _ _ _)).trans hd
  refine (abs_sub_le _ (Real.exp (logitQ R B P T h)) _).trans ((add_le_add hq hx).trans ?_)
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ R - 4 by linarith) (sq_nonneg R)]

theorem sample_error (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hn : (N:ℝ) ≤ R)
    (hb : (B:ℝ) ≤ R) (hp : (P:ℝ) ≤ R) (T : Fin N → ℕ) (hT : ∀ j, T j ≤ B*P)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*R^2) (h : ℕ) :
    ‖sample mode g R B P T v h - ideal B P T v h‖ ≤ 1/R^170 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have ho : q R 1 = 1 := hR.symm ▸ FullHead.grid_one L
  exact GenericHead.error mode g hr ho hn _ _ v (fun j => nonpos B P (T j) h)
    hv (fun j => exp_error mode hr hb hp (hT j) h)

theorem exp_le (B P T h : ℕ) : ‖(Real.exp (logit B P T h) : ℂ)‖ ≤ 1 := by
  simpa using Real.exp_le_one_iff.mpr (nonpos B P T h)

theorem ideal_le (B P : ℕ) (T : Fin N → ℕ) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) (h : ℕ) :
    ‖ideal B P T v h‖ ≤ (N:ℝ) := by
  refine (norm_sum_le_of_le _ (n:=fun _ => (1:ℝ)) ?_).trans ?_
  · intro j _
    rw [norm_mul]
    exact mul_le_one₀ (exp_le _ _ _ _) (norm_nonneg _) (hv j)
  · simp

theorem exchange (B P L t : ℕ) (T : Fin N → ℕ) (v : Fin N → ℂ) :
    (∑ h ∈ range (48*L+1), w L B t h * ideal B P T v h) =
      ∑ j, core L B P t (T j) * v j := by
  simp only [ideal, core, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- One shared array sample(...,h), used for all t with t*B ≤ L. -/
theorem analyze [NeZero P] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hn : (N:ℝ) ≤ R)
    (hB : 0 < B) (hb : (B:ℝ) ≤ R) (hp : (P:ℝ) ≤ R) (ht : t*B ≤ L)
    (T : Fin N → ℕ) (hT : ∀ j, T j ≤ B*P) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖combine R L B t (sample mode g R B P T v) -
        ∑ j, ZMod.stdAddChar (T j : ZMod P)^t * v j‖ ≤ 1/R^8 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hw : ∀ j, ‖v j‖ ≤ 4*R^2 := fun j => (hv j).trans (by nlinarith)
  have hu : ∀ h ∈ range (48*L+1), ‖ideal B P T v h‖ ≤ R^5 := fun h _ =>
    (ideal_le B P T v hv h).trans (hn.trans (le_self_pow₀ (by linarith) (by decide)))
  have he := HeadError.head_error hL hR (w L B t) (wq R L B t) (ideal B P T v)
    (sample mode g R B P T v) (weights ht) hu (fun h _ => FixedRow.weight_err hr _)
    (fun h _ => sample_error mode g hL hR hn hb hp T hT v hw h)
  rw [exchange] at he
  have ha : ‖(∑ j, core L B P t (T j) * v j) -
      ∑ j, ZMod.stdAddChar (T j : ZMod P)^t * v j‖ ≤ (N:ℝ)*(1/R^10) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n:=fun _ => 1/R^10) ?_).trans ?_
    · intro j _
      rw [← sub_mul,norm_mul]
      have hh := SharedPhase.error (by omega : 0 < L) hB ht (hT j)
      rw [← hR] at hh
      exact (mul_le_mul hh (hv j) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    · simp
  unfold combine
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j, core L B P t (T j) * v j) _).trans ?_
  refine (add_le_add ?_ ha).trans (Margins.first hr hn)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ h ∈ range (48*L+1), wq R L B t h * sample mode g R B P T v h) _).trans ?_
  exact (add_le_add ((qc_err hr _).trans (FixedRow.eps hr (show 24 ≤ 190 by decide))) he).trans_eq
    (by ring)

end SharedBank
