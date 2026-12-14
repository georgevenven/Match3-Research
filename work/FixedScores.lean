import Grid
import ExpGrid
import Transforms

/-!
Quantized real exponentials for a sequence of length N with alphabet size M.
A score is the dot product of a bit query multiplied by the quantized slope
and an integer key vector of reduced doubles. Hence that dot product already
lies on the fixed-point grid. The final scalar exponential is truncated.
-/
noncomputable section
open BinaryPhase Transforms PhaseKernel Grid Finset
namespace FixedScores
variable {M L : ℕ}

def slope (L M h : ℕ) : ℝ := -(h:ℝ) / (4 * L * M)

def score (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  q R (slope L M h) * binaryPhaseSum L M a.val b.val

def mass (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  q R (Real.exp (score R L a b h))

theorem dot (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) :
    score R L a b h = ∑ k ∈ range L,
      (q R (slope L M h) * (bit a.val k : ℝ)) * (((2^k * b.val) % M : ℕ) : ℝ) := by
  unfold score binaryPhaseSum
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, mul_assoc]

theorem slope_nonpos (L M h : ℕ) : slope L M h ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

theorem mass_nonneg {R : ℝ} (hr : 4 ≤ R) (a b : ZMod M) (h : ℕ) :
    0 ≤ mass R L a b h :=
  q_nonneg hr (Real.exp_pos _).le

theorem mass_error [NeZero M] {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hM : M ≤ 2^L) (a b : ZMod M) (h : ℕ) :
    |mass R L a b h - Real.exp (logit L a b h)| ≤ R^3 / R^192 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hp : 0 < R := by linarith
  have hs := (q_le hr (slope L M h)).trans (slope_nonpos _ _ _)
  have hs' : score R L a b h ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hs (by positivity)
  have hb : (binaryPhaseSum L M a.val b.val : ℝ) ≤ R^2 := by
    rw [hR]
    have hnat := (binaryPhaseSum_le (a:=a.val) (b:=b.val) (L:=L) (NeZero.pos M)).trans
      (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=L)).le hM)
    rw [pow_two]
    exact_mod_cast hnat
  have ht : logit L a b h = slope L M h * (binaryPhaseSum L M a.val b.val:ℝ) := by
    unfold logit slope angle
    ring
  have hd : |score R L a b h - logit L a b h| ≤ 1/R^192 * R^2 := by
    rw [ht, score, ← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (binaryPhaseSum L M a.val b.val))]
    exact mul_le_mul (q_err hr _) hb (Nat.cast_nonneg _) (by positivity)
  have h1 := q_err hr (Real.exp (score R L a b h))
  have h2 := (ExpGrid.exp_lipschitz_nonpos hs' (score_nonpos a b L h)).trans hd
  refine (abs_sub_le _ (Real.exp (score R L a b h)) _).trans ((add_le_add h1 h2).trans ?_)
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ R - 4 by linarith) (sq_nonneg R)]

end FixedScores
