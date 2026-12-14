import FiveSafe
import TripleEquiv
import IntervalLower

/-!
For the *same* triple predicate, the specialized position-free network
beats all exact-softmax single-target solvers with monotone quantization
of individual head coordinates. Even the weaker single-target task is
enough for the lower bound. The five-layer upper bound is sublinear,
and still polynomial in the worst case.
-/
noncomputable section
namespace FiveGap
open SparseCheck Filter
variable {N M H m p : ℕ} [NeZero N] [NeZero M]

def solves (d : Bool) (A : Anchored.Family N M H m) : Prop :=
  ∀ x : Fin N → ZMod M,
    Anchored.answers A x ↔ matchAt d M (fun j => (x j).val) 0

theorem lower (hn : 48 ≤ N) (hm : N < M) (d : Bool)
    (A : Anchored.Family N M H m) (hb : Anchored.bits A p) (hs : solves d A) :
    N ≤ 8192 * (H*m*p) := by
  have he : IntervalLower.ordered A 2 ∨ IntervalLower.distinct A 2 := by
    cases d
    · exact Or.inl fun x => (hs x).trans (TripleEquiv.ordered x 0)
    · exact Or.inr fun x => (hs x).trans (TripleEquiv.distinct x 0)
  exact IntervalLower.linear (d:=2) le_rfl hn hm A hb he

theorem separation :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M : ℕ, ∀ [NeZero M],
      N < M → M ≤ N^4 →
      FiveSafe.certified N M 8 ∧
      ∀ (d : Bool) (H m p : ℕ) (A : Anchored.Family N M H m),
        Anchored.bits A p → solves d A → FiveMatrix.cost N M 8 < H*m*p := by
  filter_upwards [FiveGrowth.gap,eventually_ge_atTop 48] with n hg hn
  intro _ M _ hm hu
  refine ⟨FiveSafe.polynomial (e:=4) (by decide) (by decide) hu,?_⟩
  intro d h m p A hb hs
  have ht := (hg M hu).trans_le (lower hn hm d A hb hs)
  rw [FiveMatrix.resource n M (by decide : 8 ≤ 27)]
  change FiveGrowth.budget n M < h*m*p
  omega

end FiveGap
