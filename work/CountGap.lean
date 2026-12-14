import CountSafe
import FiveGap
import CoverBarrier
import QuadraticBridge

/-!
The unconditional counting construction has a sublinear budget.
The reduction to a quadratic counting oracle is separate and does
not improve the unconditional bound.
-/
noncomputable section
namespace CountGap
open CountOracle FourierLayer SparseAlgorithm Filter Finset
variable {N M : ℕ} [NeZero N]

omit [NeZero N] in
theorem threshold (d : Bool) (x : Fin N → ℕ) (i : Fin N) :
    0 < spec (policy d) M x i ↔ SparseCheck.matchAt d M x i := by
  unfold spec qty
  simp only [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,true_and]
  simp [SparseCheck.matchAt,policy,CountOracle.add]
  exact exists_congr fun _ => exists_congr fun _ => by split <;> simp_all

theorem separation :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M : ℕ, ∀ [NeZero M],
      N < M → M ≤ N^4 →
      CountSafe.certified N M 8 ∧
      ∀ (d : Bool) (H m p : ℕ) (A : Anchored.Family N M H m),
        Anchored.bits A p → FiveGap.solves d A → CountDimensions.cost N M 8 < H*m*p := by
  filter_upwards [CountGrowth.gap,eventually_ge_atTop 48] with n hg hn
  intro _ M _ hm hu
  refine ⟨CountSafe.polynomial (e:=4) (by decide) (by decide) hu,?_⟩
  intro d h m p A hb hs
  have ht := (hg M hu).trans_le (FiveGap.lower hn hm d A hb hs)
  rw [CountDimensions.resource n M (by decide : 8 ≤ 32)]
  change CountGrowth.budget n M < h*m*p
  omega

theorem instantiate (hn : 2^64 ≤ N) (hm : M ≤ N^4) (mode : Mode) (d : Bool) :
    implements (N:=N) (policy d) M (QuadraticBridge.reduce M
      (CountStage.run mode d (N^2) (CountStage.bitsFor N (N^2)) (radix N) 4)) :=
  QuadraticBridge.correct hn hm _ _ (CountStage.quadratic mode d)

end CountGap
