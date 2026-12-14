import OrderCertificate
import ExactMatch3
import KLower

/-!
The exact-softmax depth gap holds simultaneously over all N<M≤2N and
all orders from three through the logarithmic address budget for every
sufficiently large N.
-/
noncomputable section
namespace DepthGap
open Finset OrderBudget Balanced

def envelope (N d : ℕ) := 200000000 * (bits N (2*N) d)^3

theorem little : ∀ᶠ N : ℕ in Filter.atTop, ∀ d : ℕ, d+1 ≤ FixedMatch.bits N →
    (envelope N d)^2 < N := by
  filter_upwards [OrderBudget.subpower (δ:=(1:ℝ)/2) (by norm_num)] with N h
  intro d hd
  have hs := pow_lt_pow_left₀ (h d hd) (by positivity) (show (2:ℕ) ≠ 0 by decide)
  have he : ((N:ℝ)^((1:ℝ)/2))^2 = N := by
    rw [← Real.rpow_natCast ((N:ℝ)^((1:ℝ)/2)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [he] at hs
  unfold envelope
  exact_mod_cast hs

theorem dominates (N d : ℕ) : 1024*d*d ≤ envelope N d := by
  have hd : d ≤ bits N (2*N) d := by
    exact (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ (show 0 < base N (2*N) from
      lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)))
  have hL := (bounds N (2*N) d).1
  rw [mul_assoc, ← sq]
  exact Nat.mul_le_mul (by decide) ((Nat.pow_le_pow_left hd 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem budget {N M : ℕ} (hm : M ≤ 2*N) (d : ℕ) :
    OrderCertificate.cost 2 (bits N M d) ≤ envelope N d := by
  have hb := OrderCertificate.budget (C:=2) (by decide) (bounds N M d).1
  have hle : bits N M d ≤ bits N (2*N) d := by
    unfold bits base
    exact Nat.mul_le_mul_left _ (max_le_max_left _ (Nat.clog_mono_right _ (max_le_max hm le_rfl)))
  norm_num at hb
  exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))

theorem impossible {N M H m p d : ℕ} [NeZero N] (hm : N < M) (hd : 2 ≤ d)
    (hl : (envelope N d)^2 < N) (hc : H*m*p ≤ envelope N d)
    (L : Visible.Layer N M H m) (hb : L.bits p) : ¬ KLower.Solves L d := by
  intro hs
  have hdom := dominates N d
  have hN : 4*d*d ≤ N := by
    have ht : 4*d*d ≤ 1024*d*d := by nlinarith
    exact ht.trans (hdom.trans (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) hl.le))
  have h := KLower.linear hd hN hm L hb hs
  rw [sq] at hl
  exact (Nat.not_le_of_lt hl) (h.trans (Nat.mul_le_mul hdom hc))

theorem separation :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ [NeZero N] (M d : ℕ) [NeZero M],
    ∀ (hN : 2 ≤ N), N < M → M ≤ 2*N → 2 ≤ d → d+1 ≤ FixedMatch.bits N →
    OrderCertificate.cost 2 (bits N M d) ≤ envelope N d ∧
    (∀ (x : Fin N → ZMod M) (i : Fin N),
      MatchK.solves .boundary (halves hN) (bits N M d) 2 d x i ↔
        ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0) ∧
    (∀ (H m p : ℕ), H*m*p ≤ envelope N d → ∀ L : Visible.Layer N M H m,
      L.bits p → ¬ KLower.Solves L d) := by
  filter_upwards [little] with N h
  intro _ M d _ hN hm hc hd hlog
  exact ⟨budget hc d, fun x i => (MatchK.two_layers .boundary hN hc (by omega) d x i).2,
    fun _ _ _ hp => impossible hm hd (h d hlog) hp⟩

end DepthGap
