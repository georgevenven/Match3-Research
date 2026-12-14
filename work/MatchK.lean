import KIdentity
import Spectral
import RoundedPower
import OrderBudget

/-!
Full sequence-to-sequence matching of order k = d+1. Indices are ordered
and reusable. The two calls to attention are the actual sparse matrix
layers in Spectral.apply. There is no oracle for a Fourier transform.
-/
noncomputable section
namespace MatchK
open Finset Balanced FourierLayer RoundedPower KIdentity

variable {N M L C d : ℕ}

def φ (M L d : ℕ) : ZMod M → ℂ → ℂ := fun _ z => power ((2:ℝ)^L) z d

def result [NeZero N] (mode : Mode) (g : Groups N) (L C d : ℕ)
    (x : Fin N → ZMod M) : Fin N → ℂ :=
  Spectral.apply mode g L C (φ M L d) x x (fun _ => 1)

def solves [NeZero N] (mode : Mode) (g : Groups N) (L C d : ℕ)
    (x : Fin N → ZMod M) (i : Fin N) : Prop :=
  1/2 < (result mode g L C d x i).re

theorem spectrum [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖bank mode g L r x (fun _ => 1) - Match3.spectrum x r‖ ≤ 1/((2:ℝ)^L)^8 := by
  simpa only [Transforms.exact, Match3.spectrum, mul_one, mul_comm r] using
    FourierLayer.unit mode g hL hn hm r x (fun _ => 1) (fun _ => by simp)

theorem mapped_error [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L)
    (x : Fin N → ZMod M) (r : ZMod M) :
    ‖Spectral.mapped mode g L (φ M L d) x (fun _ => 1) r - (Match3.spectrum x r)^d‖
      ≤ 1/((2:ℝ)^L)^7 ∧
    ‖Spectral.mapped mode g L (φ M L d) x (fun _ => 1) r‖ ≤ 4*((2:ℝ)^L)^2 := by
  have hr := HeadError.four_le_two_pow hL
  have he := stable hr (Match3.spectrum_bound x r) (spectrum mode g hL hn hm x r)
    (d:=d) (by exact_mod_cast hd)
  exact ⟨he.1,he.2.trans (by nlinarith)⟩

/-- All power registers, including those used transiently, are bounded. -/
theorem registers [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L)
    (x : Fin N → ZMod M) (r : ZMod M) {j : ℕ} (hj : j ≤ d) :
    ‖power ((2:ℝ)^L) (bank mode g L r x (fun _ => 1)) j‖ ≤ 2*((2:ℝ)^L) :=
  intermediate (HeadError.four_le_two_pow hL) (Match3.spectrum_bound x r)
    (spectrum mode g hL hn hm x r) (by exact_mod_cast hd) hj

theorem ones (hL : 2 ≤ L) : ∀ _ : Fin N, ‖(1:ℂ)‖ ≤ 4*((2:ℝ)^L)^2 := by
  intro _
  rw [norm_one]
  nlinarith [HeadError.four_le_two_pow hL]

theorem count_error [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖result mode g L C d x i - (count x d i : ℂ)‖ < 1/2 := by
  rw [← KIdentity.exact_count]
  have hb := mapped_error mode g hL hn hm hd x
  exact (Spectral.transfer mode g hL hn hm hc hc' (φ M L d) x x (fun _ => 1)
    (ones hL) (fun r => (hb r).2) _ _ (fun r => (hb r).1) i).trans_lt
      (close (HeadError.four_le_two_pow hL))

theorem threshold (Y : ℂ) (c : ℕ) (h : ‖Y - (c:ℂ)‖ < (1:ℝ)/2) :
    1/2 < Y.re ↔ 0 < c := by
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re, Complex.natCast_re] at hr
  constructor
  · intro hY
    by_contra! ha
    have h0 : c = 0 := by omega
    rw [h0, Nat.cast_zero] at hr
    linarith
  · intro hpos
    have h1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hpos
    linarith

theorem nearest (Y : ℂ) (c : ℕ) (h : ‖Y - (c:ℂ)‖ < (1:ℝ)/2) :
    ⌊Y.re+1/2⌋₊ = c := by
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re, Complex.natCast_re] at hr
  exact Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) c]) |>.mpr
    ⟨by linarith, by linarith⟩

/-- Exact counts and decisions for both arithmetic conventions, every
order, every input, every output position and every allowed packing. -/
theorem two_layers [NeZero N] [NeZero M] (mode : Mode) (hN : 2 ≤ N)
    (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) (x : Fin N → ZMod M) (i : Fin N) :
    let L := OrderBudget.bits N M d
    ⌊(result mode (halves hN) L C d x i).re + 1/2⌋₊ = count x d i ∧
    (solves mode (halves hN) L C d x i ↔
      ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0) := by
  obtain ⟨hL,hn,hm,hd⟩ := OrderBudget.bounds N M d
  have h := count_error mode (halves hN) hL hn hm hd hc hc' x i
  exact ⟨nearest _ _ h, (threshold _ _ h).trans (count_pos x d i)⟩

theorem two_slots [NeZero N] (mode : Mode) (hN : 2 ≤ N)
    (d : ℕ) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    solves mode (halves hN) (OrderBudget.bits N (2*N) d) 2 d x i ↔
      ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0 :=
  (two_layers mode hN le_rfl (by omega) d x i).2

end MatchK
