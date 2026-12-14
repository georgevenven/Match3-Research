import Transforms
import Margins

/-!
Two character transforms joined by pointwise squaring. All arithmetic errors
are measured against the *finite sums of real exponentials*, not against an
oracle for a Fourier transform. Thus the phase approximation is included.
-/
noncomputable section
open Finset PhaseKernel Match3 Transforms
namespace TwoRound
variable {N M L : ℕ} [NeZero M]

def first (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  transform L r x (fun _ => 1)

def last (L : ℕ) (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) : ℂ :=
  transform L (x i) id B / (M:ℂ)

theorem first_error (hL : 0 < L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (r : ZMod M) :
    ‖first L x r - spectrum x r‖ ≤ (N:ℝ) * (1 / ((2:ℝ)^L)^10) := by
  have ht := transform_error hL hM r x (fun _ => 1) 1 (fun _ => by simp)
  simpa only [first, Transforms.exact, Match3.spectrum, mul_one, Fintype.card_fin, mul_comm r] using ht

theorem last_error (hL : 0 < L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) (V : ℝ) (hv : ∀ r, ‖B r‖ ≤ V) :
    ‖last L x i B - readout B (x i)‖ ≤ (1 / ((2:ℝ)^L)^10) * V := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have ht := transform_error hL hM (x i) id B V hv
  rw [last, readout, ← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
  simpa only [ZMod.card, Transforms.exact, id_eq] using ht

/-- One statement for both the mathematical map and all sufficiently accurate
implementations. The three error hypotheses are the two complete row maps
(excluding their analytic errors) and the intervening complex square. -/
theorem robust_count {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (A B : ZMod M → ℂ) (Y : ℂ)
    (h₁ : ∀ r, ‖A r - first L x r‖ ≤ 2/R^24)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ 1/R^8)
    (h₃ : ‖Y - last L x i B‖ ≤ 2/R^23) :
    ‖Y - (count x i : ℂ)‖ < 1/2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hN
  have hl : 0 < L := by omega
  have hA : ∀ r, ‖A r - spectrum x r‖ ≤ 1/R^8 := by
    intro r
    have hf := first_error hl hM x r
    rw [← hR] at hf
    exact (norm_sub_le_norm_sub_add_norm_sub _ (first L x r) _).trans
      ((add_le_add (h₁ r) hf).trans (Margins.first hr hn))
  have hB : ∀ r, ‖B r‖ ≤ 4*R^2 := by
    intro r
    have hs : ‖A r‖ ≤ R + 1/R^8 := by
      linarith [spectrum_bound x r, norm_sub_norm_le (A r) (spectrum x r), hA r]
    have hq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have hd := (norm_sub_norm_le (B r) ((A r)^2)).trans (h₂ r)
    rw [norm_pow] at hd
    linarith [Margins.size hr]
  have hlast := last_error hl hM x i B _ hB
  rw [← hR] at hlast
  have hY := (norm_sub_le_norm_sub_add_norm_sub Y (last L x i B) _).trans
    ((add_le_add h₃ hlast).trans (Margins.second hr))
  exact (total_error x i A B Y _ _ _ hA h₂ hY).trans_lt (Margins.total hr hn)

theorem robust_decision {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (A B : ZMod M → ℂ) (Y : ℂ)
    (h₁ : ∀ r, ‖A r - first L x r‖ ≤ 2/R^24)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ 1/R^8)
    (h₃ : ‖Y - last L x i B‖ ≤ 2/R^23) :
    1 / 2 < Y.re ↔ ∃ j k, x i + x j + x k = 0 :=
  threshold x i Y (robust_count hL hR hN hM x i A B Y h₁ h₂ h₃)

/-- No numerical hypotheses. These are the finite real-exponential sums
above, with real arithmetic. See the robust version for perturbations. -/
theorem decision (hL : 2 ≤ L) (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) :
    1 / 2 < (last L x i (fun r => (first L x r)^2)).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  apply robust_decision hL rfl hN hM x i (first L x) (fun r => (first L x r)^2)
  all_goals simp only [sub_self, norm_zero]
  all_goals first | positivity | intro; positivity

end TwoRound
