import Match3
import PhaseKernel
import HeadError
import SoftmaxSums

/-!
An entire row of an approximate character transform. Complex values stand for
two signed real coordinates. The lemmata cover both rounds of the construction.
-/
noncomputable section
open Finset PhaseKernel Match3 SoftmaxSums
namespace Transforms
variable {J : Type*} [Fintype J] {M L : ℕ}

def logit (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  -h * angle L M a.val b.val

def moment (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (h : ℕ) : ℂ :=
  ∑ j, (Real.exp (logit L a (b j) h) : ℂ) * v j

def transform (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) : ℂ :=
  ∑ h ∈ range (48*L+1), weight L h * moment L a b v h

def exact [NeZero M] (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) : ℂ :=
  ∑ j, ZMod.stdAddChar (a * b j) * v j

theorem score_nonpos (a b : ZMod M) (L h : ℕ) : logit L a b h ≤ 0 := by
  unfold logit angle
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

theorem expanded (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) :
    transform L a b v = ∑ j, kernel L M a.val (b j).val * v j := by
  simp only [transform, moment, mul_sum, kernel, sum_mul, logit, mul_assoc]
  rw [sum_comm]

theorem transform_error [NeZero M] (hL : 0 < L) (hM : M ≤ 2^L)
    (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (V : ℝ) (hv : ∀ j, ‖v j‖ ≤ V) :
    ‖transform L a b v - exact a b v‖ ≤
      (Fintype.card J : ℝ) * ((1 / ((2:ℝ)^L)^10) * V) := by
  rw [expanded, exact, ← sum_sub_distrib]
  have hh : ∀ j, ‖kernel L M a.val (b j).val - ZMod.stdAddChar (a * b j)‖ ≤
        1 / ((2:ℝ)^L)^10 := by
    intro j
    have hp := kernel_error (b := (b j).val) (M:=M) hL ((ZMod.val_lt a).trans_le hM)
    simpa only [ZMod.natCast_zmod_val, ← pow_mul, Nat.mul_comm L 10] using hp
  calc
    _ ≤ ∑ _ : J, (1 / ((2:ℝ)^L)^10) * V := by
      apply norm_sum_le_of_le
      intro j _
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hh j) (hv j) (norm_nonneg _) (by positivity)
    _ = _ := by simp

theorem moment_bound (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (V : ℝ)
    (hv : ∀ j, ‖v j‖ ≤ V) (h : ℕ) :
    ‖moment L a b v h‖ ≤ (Fintype.card J : ℝ) * V := by
  unfold moment
  calc
    _ ≤ ∑ _ : J, V := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (score_nonpos _ _ _ _))).trans (hv j)
    _ = _ := by simp

/-- Recombining split reference heads on any finite disjoint cover yields
the same unnormalized moment as a single conceptual sum. -/
def recovered (g : Finset J) (t : J → ℝ) (v : J → ℂ) (b : ℝ) : ℂ :=
  let a := softmaxRef g t b
  let realPart := b * softmaxValue g t (fun j => (v j).re) b / a
  let imagPart := b * softmaxValue g t (fun j => (v j).im) b / a
  (realPart : ℂ) + (imagPart : ℂ) * Complex.I

omit [Fintype J] in
lemma recovered_eq (g : Finset J) (t : J → ℝ) (v : J → ℂ) {b : ℝ} (hb : 0 < b) :
    recovered g t v b = ∑ j ∈ g, (Real.exp (t j) : ℂ) * v j := by
  unfold recovered
  dsimp only
  rw [recover_unnormSum hb, recover_unnormSum hb]
  unfold unnormSum
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← mul_add, Complex.re_add_im]

theorem head_pair [DecidableEq J] (g₀ g₁ : Finset J) (hg : Disjoint g₀ g₁)
    (cover : g₀ ∪ g₁ = univ) (hb₀ : 0 < (#g₀ : ℝ)) (hb₁ : 0 < (#g₁ : ℝ))
    (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (h : ℕ) :
    recovered g₀ (fun j => logit L a (b j) h) v (#g₁) +
    recovered g₁ (fun j => logit L a (b j) h) v (#g₀) = moment L a b v h := by
  rw [recovered_eq _ _ _ hb₁, recovered_eq _ _ _ hb₀, ← sum_union hg, cover]
  rfl

/-- Recovered moments and coefficients at finite accuracy. The hypotheses
bound errors after the division and the final local products respectively. -/
theorem row_roundoff {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (a : ZMod M) (b : J → ZMod M) (v : J → ℂ)
    (w' u' : ℕ → ℂ) (y : ℂ)
    (hu : ∀ h ∈ range (48*L+1), ‖moment L a b v h‖ ≤ R^5)
    (hw' : ∀ h ∈ range (48*L+1), ‖w' h - weight L h‖ ≤ 1/R^190)
    (hu' : ∀ h ∈ range (48*L+1), ‖u' h - moment L a b v h‖ ≤ 1/R^170)
    (hy : ‖y - ∑ h ∈ range (48*L+1), w' h * u' h‖ ≤ 1/R^24) :
    ‖y - transform L a b v‖ ≤ 2/R^24 := by
  have hz := HeadError.head_error hL hR _ w' _ u' (weight_budget L) hu hw' hu'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ h ∈ range (48*L+1), w' h * u' h) _).trans ?_
  exact (add_le_add hy hz).trans_eq (by ring)

end Transforms
