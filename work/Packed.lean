import TwoRound
import Packing

/-!
The physical summation indices in each attention layer range over Fin N.
All C slots are parallel features. The only condition on C is C*N ≥ M.
This file treats the analytic (real-valued) score and the input value retained
at its own position. The perturbation theorem covers implementation error.
-/
noncomputable section
open Finset PhaseKernel Transforms
namespace Packed
variable {N M C L : ℕ}

structure Split (N : ℕ) where
  left : Finset (Fin N)
  right : Finset (Fin N)
  disjoint : Disjoint left right
  cover : left ∪ right = univ
  leftpos : 0 < (#left : ℝ)
  rightpos : 0 < (#right : ℝ)

def heads (g : Split N) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  ∑ h ∈ range (48*L + 1), weight L h *
    (recovered g.left (fun j => logit L a (b j) h) v (#g.right) +
     recovered g.right (fun j => logit L a (b j) h) v (#g.left))

theorem heads_eq (g : Split N) (L : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    heads g L a b v = transform L a b v := by
  unfold heads transform
  refine sum_congr rfl fun h _ => ?_
  rw [head_pair _ _ g.disjoint g.cover g.leftpos g.rightpos]

def indexOf (p : Fin N) (c : Fin C) : ℕ := p.val + c.val * N

def channel {N : ℕ} (L : ℕ) (a : ZMod M) (v : ZMod M → ℂ) (c : Fin C) : ℂ :=
  transform L a (fun p : Fin N => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then v (indexOf p c : ZMod M) else 0)

theorem channels_eq [NeZero M] (hc : M ≤ C * N) (L : ℕ) (a : ZMod M) (v : ZMod M → ℂ) :
    ∑ c : Fin C, channel (N:=N) L a v c = transform L a id v := by
  simp only [channel, expanded, id_eq]
  rw [Packing.sum_zmod_packed hc (fun j => kernel L M a.val (ZMod.val j) * v j), sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun c _ => ?_
  unfold indexOf
  split <;> simp

def raw (g : Split N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  (∑ c : Fin C, heads g L (x i) (fun p => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then
       (heads g L (indexOf p c : ZMod M) x (fun _ => 1))^2 else 0)) / (M:ℂ)

theorem raw_eq [NeZero M] (g : Split N) (hc : M ≤ C*N) (L : ℕ)
    (x : Fin N → ZMod M) (i : Fin N) :
    raw g L C x i = TwoRound.last L x i (fun r => (TwoRound.first L x r)^2) := by
  simp only [raw, heads_eq, TwoRound.last, TwoRound.first]
  rw [← channels_eq hc]
  rfl

/-- Exact decisions from two rounds of packed, normalized real-score heads. -/
theorem decision [NeZero M] (g : Split N) (hL : 2 ≤ L) (hN : N ≤ 2^L)
    (hM : M ≤ 2^L) (hc : M ≤ C*N) (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (raw g L C x i).re ↔ ∃ j k, x i + x j + x k = 0 := by
  rw [raw_eq g hc]
  exact TwoRound.decision hL hN hM x i

/-- Add the C channel errors, divide by M, and account for the final rounding.
The last hypothesis is a bound on local rounding after adding exact-grid words. -/
theorem merge [NeZero M] {R : ℝ} (hr : 4 ≤ R) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) (out : Fin C → ℂ) (y : ℂ)
    (h : ∀ c, ‖out c - channel (N:=N) L (x i) B c‖ ≤ 2/R^24)
    (hy : ‖y - (∑ c, out c) / (M:ℂ)‖ ≤ 2/R^24) :
    ‖y - TwoRound.last L x i B‖ ≤ 2/R^23 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp : 0 < R := by linarith
  have hs : ‖(∑ c, out c)/(M:ℂ) - TwoRound.last L x i B‖ ≤ 2/R^24 := by
    rw [TwoRound.last, ← channels_eq hc, ← sub_div, ← sum_sub_distrib, norm_div,
      Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
    calc
      _ ≤ ∑ _ : Fin C, (2:ℝ)/R^24 := norm_sum_le_of_le _ (fun c _ => h c)
      _ = (C:ℝ) * (2/R^24) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ c, out c) / (M:ℂ)) _).trans
    ((add_le_add hy hs).trans ?_)
  field_simp
  linarith

end Packed
