import AnchorHead

/-! A full cyclic character transform with no split and no positions.
Every phase-zero source may contribute to both data and reference. -/
noncomputable section
namespace AnchorBank
open Finset Grid FixedScores BinaryPhase Transforms PhaseKernel FourierLayer
variable {N M L : ℕ} {R : ℝ}

structure Reference (b : Fin N → ZMod M) (a : Fin N → ℝ) : Prop where
  sum : ∑ j, a j = 1
  small : ∀ j, |a j| ≤ 1
  source : ∀ j, a j ≠ 0 → b j = 0

def sample (mode : Mode) (R : ℝ) (L : ℕ) (u : ZMod M)
    (b : Fin N → ZMod M) (a : Fin N → ℝ) (v : Fin N → ℂ) (h : ℕ) :=
  AnchorHead.moment mode R (fun j => score R L u (b j) h) a v

def run (mode : Mode) (R : ℝ) (L : ℕ) (u : ZMod M)
    (b : Fin N → ZMod M) (a : Fin N → ℝ) (v : Fin N → ℂ) :=
  qc R (∑ h ∈ range (48*L+1), qc R (weight L h) * sample mode R L u b a v h)

theorem marker (R : ℝ) (L : ℕ) (u : ZMod M)
    {b : Fin N → ZMod M} {a : Fin N → ℝ} (ha : Reference b a) (h : ℕ) :
    AnchorRaw.Marker (fun j => score R L u (b j) h) a := by
  refine ⟨ha.sum,ha.small,fun j hj => ?_⟩
  simp [score,ha.source j hj,binaryPhaseSum]

variable [NeZero M] [NeZero N]

theorem roundoff (mode : Mode) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (u : ZMod M)
    {b : Fin N → ZMod M} {a : Fin N → ℝ} (ha : Reference b a)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*R^2) :
    ‖run mode R L u b a v - transform L u b v‖ ≤ 2/R^24 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have hm' : (M:ℝ) ≤ R := by rw [hR]; exact_mod_cast hm
  have hl' : (L:ℝ) ≤ R := by rw [hR]; exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have ho : q R 1 = 1 := hR.symm ▸ FullHead.grid_one L
  refine row_roundoff hL hR u b v (fun h => qc R (weight L h))
    (sample mode R L u b a v) _ ?_ (fun _ _ => FixedRow.weight_err hr _) ?_
    ((qc_err hr _).trans (FixedRow.eps hr (by decide)))
  · intro h _
    have hu := moment_bound (L:=L) u b v _ hv h
    rw [Fintype.card_fin] at hu
    refine hu.trans ((mul_le_mul_of_nonneg_right hn' (show 0 ≤ 4*R^2 by positivity)).trans ?_)
    calc
      _ = 4 * R^3 := by ring
      _ ≤ R^2 * R^3 := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by linarith) 3)
      _ = R^5 := by ring
  · intro h _
    refine AnchorHead.error mode hr ho hn' _ _ _ v ?_ (fun j => score_nonpos _ _ _ _)
      (marker R L u ha h) ?_ hv
    · intro j
      exact mul_nonpos_of_nonpos_of_nonneg ((q_le hr _).trans (slope_nonpos _ _ _))
        (Nat.cast_nonneg _)
    · intro j
      exact SharedBank.exp_error mode hr hl' hm'
        (binaryPhaseSum_le (a:=u.val) (b:=(b j).val) (NeZero.pos M)) h

theorem error (mode : Mode) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (u : ZMod M)
    {b : Fin N → ZMod M} {a : Fin N → ℝ} (ha : Reference b a)
    (v : Fin N → ℂ) (V : ℝ) (hv : ∀ j, ‖v j‖ ≤ V) (hV : V ≤ 4*R^2) :
    ‖run mode R L u b a v - Transforms.exact u b v‖ ≤ 2/R^24 + N*(1/R^10 * V) := by
  have he := transform_error (by omega : 0 < L) hm u b v V hv
  rw [Fintype.card_fin,← hR] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (transform L u b v) _).trans
    (add_le_add (roundoff mode hL hR hn hm u ha v (fun j => (hv j).trans hV)) he)

end AnchorBank
