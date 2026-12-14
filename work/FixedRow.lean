import FixedHeads

/-! A complete fixed-point transform row, prior to the pointwise square. -/
noncomputable section
open Finset Grid PhaseKernel Transforms Balanced FixedHeads
namespace FixedRow
variable {R : ℝ} {L N M : ℕ}

def run (g : Groups N) (R : ℝ) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), qc R (weight L h) * approxMoment g R L a b v h)

lemma eps {d : ℕ} (hr : 4 ≤ R) (hd : d ≤ 190) :
    2/R^192 ≤ 1/R^d := by
  have h1 : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  calc
    _ ≤ R/R^192 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 1/R^191 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega))

lemma weight_err (hr : 4 ≤ R) (z : ℂ) :
    ‖qc R z - z‖ ≤ 1/R^190 := (qc_err hr z).trans (eps hr le_rfl)

theorem error [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*R^2) :
    ‖run g R L a b v - transform L a b v‖ ≤ 2/R^24 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have hmom : ∀ h, ‖moment L a b v h‖ ≤ R^5 := by
    intro h
    have hb := moment_bound (L:=L) a b v _ hv h
    rw [Fintype.card_fin] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_right hn' (show 0 ≤ 4*R^2 by positivity)).trans ?_)
    calc
      _ = 4 * R^3 := by ring
      _ ≤ R^2 * R^3 := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by linarith) 3)
      _ = R^5 := by ring
  exact row_roundoff hL hR a b v (fun h => qc R (weight L h))
    (approxMoment g R L a b v) _ (fun h _ => hmom h) (fun _ _ => weight_err hr _)
    (fun h _ => moment_err g hL hR hn hm a b v hv h) ((qc_err hr _).trans (eps hr (by decide)))

end FixedRow
