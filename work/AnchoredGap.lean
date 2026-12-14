import BothGap
import IntervalLower

/-! Direct quantitative separation with target-dependent families. Every
input symbol at position zero is allowed its own score functions, values,
monotone scalar quantizers, alphabets and decoder. -/
noncomputable section
namespace AnchoredGap
open OrderBudget FiniteGroups SharedCertificate DepthGap IntervalLower

theorem room (N d : ℕ) (hd : 2 ≤ d) :
    8*d*(d+1) ≤ envelope N d ∧ 4096*d ≤ envelope N d := by
  have h : d ≤ bits N (2*N) d :=
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ (show 0 < base N (2*N) from
      lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)))
  refine ⟨le_trans ?_ (dominates N d),?_⟩
  · nlinarith
  · exact Nat.mul_le_mul (by decide) (h.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))

theorem separation :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ [NeZero N] (M d : ℕ) [NeZero M],
    2 ≤ N → N < M → M ≤ 2*N → 2 ≤ d → d+1 ≤ FixedMatch.bits N →
    Good (N:=N) (CyclicChart.chart M _ (base_le N M)) 2 d (Equiv.refl _) ∧
    cost (Fin (base N M)) 2 (bits N M d) ≤ envelope N d ∧
    (∀ (H m p : ℕ) (A : Anchored.Family N M H m), Anchored.bits A p →
      (ordered A d ∨ distinct A d) → N ≤ 4096*d*(H*m*p) ∧ envelope N d < H*m*p) := by
  filter_upwards [little,BothGap.separation] with N hl hg
  intro _ M d _ hn hm hc hd hlog
  obtain ⟨good,budget,_⟩ := hg M d hn hm hc hd hlog
  obtain ⟨hr,hlin⟩ := room N d hd
  have h := hl d hlog
  have hN := hr.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h.le)
  refine ⟨good,budget,?_⟩
  intro H m p A hA hs
  have hb := IntervalLower.linear hd hN hm A hA hs
  refine ⟨hb,lt_of_not_ge ?_⟩
  intro hic
  rw [sq] at h
  exact (Nat.not_le_of_gt h) (hb.trans (Nat.mul_le_mul hlin hic))

end AnchoredGap
