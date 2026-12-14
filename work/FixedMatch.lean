import FixedRow

/-!
Main correctness result for the fully specified dyadic formulas.
N token rows with positions, two layers, C channels. Each channel has
two groups of 48*L+1 heads. The sole local access to the input value
in layer two can be implemented by the copy operation below.
-/
noncomputable section
open Finset Grid Balanced FixedRow Packed Match3
namespace FixedMatch
variable {N M L C : ℕ} {R : ℝ}

def stageOne (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  run g R L r x (fun _ => 1)

def square (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  qc R ((stageOne g R L x r)^2)

def stageTwo (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (i : Fin N)
    (c : Fin C) : ℂ :=
  run g R L (x i) (fun p => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then square g R L x (indexOf p c : ZMod M) else 0)

def result (g : Groups N) (R : ℝ) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  qc R ((∑ c : Fin C, stageTwo g R L x i c) / (M:ℂ))

theorem first_stage [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖stageOne g R L x r - TwoRound.first L x r‖ ≤ 2/R^24 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  exact FixedRow.error g hL hR hn hm r x _ (fun _ => by rw [norm_one]; nlinarith)

theorem square_size [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖square g R L x r‖ ≤ 4*R^2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have he := TwoRound.first_error (by omega : 0 < L) hm x r
  rw [← hR] at he
  have hA := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (first_stage g hL hR hn hm x r) he).trans (Margins.first hr hn'))
  have hnorm : ‖stageOne g R L x r‖ ≤ R + 1/R^8 := by
    linarith [spectrum_bound x r, norm_sub_norm_le (stageOne g R L x r) (Match3.spectrum x r)]
  have hq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hd := (norm_sub_norm_le (square g R L x r) ((stageOne g R L x r)^2)).trans
    ((qc_err hr _).trans (eps hr (show 8 ≤ 190 by decide)))
  rw [norm_pow] at hd
  linarith [Margins.size hr]

theorem second_stage [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (i : Fin N) (c : Fin C) :
    ‖stageTwo g R L x i c - channel (N:=N) L (x i) (square g R L x) c‖ ≤ 2/R^24 := by
  unfold stageTwo channel
  apply FixedRow.error g hL hR hn hm
  intro j
  split
  · exact square_size g hL hR hn hm x _
  · rw [norm_zero]; positivity

/-- All positions are within half a unit of the exact ordered pair count. -/
theorem count_error [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖result g R L C x i - (count x i : ℂ)‖ < 1/2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  apply TwoRound.robust_count hL hR hn hm x i (stageOne g R L x) (square g R L x)
  · exact first_stage g hL hR hn hm x
  · intro r
    exact (qc_err hr _).trans (eps hr (by decide))
  · exact merge hr hc hc' x i _ _ _ (second_stage g hL hR hn hm x i)
      ((qc_err hr _).trans ((eps hr (show 24 ≤ 190 by decide)).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))))

/-- The finite-precision formula for arbitrary allowed channel counts. -/
theorem decision [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (result g R L C x i).re ↔ ∃ j k, x i + x j + x k = 0 :=
  threshold x i _ (count_error g hL hR hn hm hc hc' x i)

/-- Public N determines everything. No unspecified approximation hypotheses. -/
def bits (N : ℕ) := max 2 (Nat.clog 2 (2*N))

theorem two_slots [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (result (halves hn) ((2:ℝ)^bits N) (bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  have hL : 2 ≤ bits N := le_max_left _ _
  have hM : 2*N ≤ 2 ^ bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact decision (halves hn) hL rfl (by omega) hM le_rfl (by omega) x i

/-- An additional head with score -192 L (i-j)^2 has exactly the identity
mass matrix after truncation, so its normalized weights also equal identity. -/
theorem copy (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (i : Fin N)
    (v : Fin N → ℝ) :
    let a := fun j : Fin N => q R (Real.exp (-192 * (L : ℝ) * ((i.val : ℝ) - (j.val : ℝ))^2))
    (∑ j, a j * v j) / (∑ j, a j) = v i := by
  dsimp only
  simp only [q_exp_indicator hL hR, Fin.val_inj]
  simp

end FixedMatch
