import FiniteGroups
import DepthGap
import DistinctLower

/-!
A uniform depth gap simultaneously for both counting conventions.
The comparison is between the explicit two-pass matrices and any
one-pass exact-softmax layer with monotone quantization of each
head coordinate before readout. The latter can use arbitrary scores.
-/
noncomputable section
namespace BothGap
open Finset OrderBudget FiniteGroups SharedCertificate DepthGap

theorem impossible {N M H m p d : ℕ} [NeZero N] (hm : N < M) (hd : 2 ≤ d)
    (hl : (envelope N d)^2 < N) (hc : H*m*p ≤ envelope N d)
    (L : Visible.Layer N M H m) (hb : L.bits p) :
    ¬ KLower.Solves L d ∧ ¬ DistinctLower.Solves L d := by
  refine ⟨DepthGap.impossible hm hd hl hc L hb,?_⟩
  intro hs
  have hdom := dominates N d
  have hN : 4*d*d ≤ N :=
    (show 4*d*d ≤ 1024*d*d by nlinarith).trans
      (hdom.trans (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) hl.le))
  have h := DistinctLower.linear hd hN hm L hb hs
  rw [sq] at hl
  exact (Nat.not_le_of_lt hl) (h.trans (Nat.mul_le_mul hdom hc))

theorem budget {N M : ℕ} (hm : M ≤ 2*N) (d : ℕ) :
    50000000 * 2^2 * (bits N M d)^3 ≤ envelope N d := by
  have hb : bits N M d ≤ bits N (2*N) d := by
    unfold bits base
    exact Nat.mul_le_mul_left _ (max_le_max_left _ (Nat.clog_mono_right _ (max_le_max hm le_rfl)))
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hb _)

theorem separation :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ [NeZero N] (M d : ℕ) [NeZero M],
    2 ≤ N → N < M → M ≤ 2*N → 2 ≤ d → d+1 ≤ FixedMatch.bits N →
    Good (N:=N) (CyclicChart.chart M _ (base_le N M)) 2 d (Equiv.refl _) ∧
    cost (Fin (base N M)) 2 (bits N M d) ≤ envelope N d ∧
    (∀ (H m p : ℕ), H*m*p ≤ envelope N d → ∀ L : Visible.Layer N M H m,
      L.bits p → ¬ KLower.Solves L d ∧ ¬ DistinctLower.Solves L d) := by
  filter_upwards [little] with N h
  intro _ M d _ hn hm hc hd hlog
  have hg := cyclic hc (by omega) d
  exact ⟨hg,hg.2.1.trans (budget hc d),fun _ _ _ hp => impossible hm hd (h d hlog) hp⟩

end BothGap
