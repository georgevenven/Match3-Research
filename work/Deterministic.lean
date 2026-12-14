import PrimeCalls
import PrimeRound

/-!
Deterministic exact transfer for any fixed rule. The input and output
have N rows, and all query symbols are in the same cubic alphabet.
The late table has one column for each possible pair of residues, label
sum and carry, including unused coordinates. The oracle is not assumed
to accept weights, colors, multiple lists or a variable modulus.
-/
noncomputable section
namespace Deterministic
open CountOracle PrimeRound PrimeBudget PrimeGrowth Filter

def reduce {N : ℕ} (M : ℕ) (O : Oracle N) : Oracle N :=
  let a := scale N
  algorithm O (N^3) M (R a) (Q a) (steps a)

def queries (N : ℕ) :=
  let a := scale N
  steps a * Fintype.card (Early (R a)) + Fintype.card (Late (Q a))

theorem correct {N M : ℕ} (hn : 2^27 ≤ N) (hm : M ≤ N^4)
    (r : Rule N) (O : Oracle N) (ho : implements r (N^3) O) :
    implements r M (reduce M O) := by
  have h : 2 ≤ Q (scale N) := by
    have h₁ := (sandwich hn).1
    have h₂ : 1 ≤ 64*(scale N)^2 := by nlinarith
    exact (show 2^1 ≤ _ from Nat.pow_le_pow_right (by decide) h₂)
  have hq : (PrimePool.pool (Q (scale N))).Nonempty :=
    ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩⟩
  unfold reduce
  rw [algorithm_eq _ _ _ _ _ _ hq]
  exact PrimeBridge.reduction hn hm ho

theorem quartic {N : ℕ} (hn : 2^27 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^3) O) :
    implements (policy d) (N^4) (reduce (N^4) O) :=
  correct hn le_rfl _ _ ho

theorem count (N : ℕ) : queries N = PrimeCalls.calls (scale N) :=
  PrimeRound.count _ _ _

theorem subpower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (queries N:ℝ) < (N:ℝ)^δ := by
  simpa only [count] using PrimeCalls.subpower δ hδ

theorem transfer (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (queries N:ℝ) < (N:ℝ)^δ ∧
      (∀ M : ℕ, ∀ a : Stage, ∀ x : ℕ,
        (∀ q : Early (R (scale N)), early (N^3) M a q x < N^3) ∧
        (∀ q : Late (Q (scale N)), late (N^3) M a q x < N^3)) ∧
      ∀ M ≤ N^4, ∀ (r : Rule N) (O : Oracle N), implements r (N^3) O → implements r M (reduce M O) := by
  filter_upwards [subpower δ hδ,eventually_ge_atTop (2^27)] with N hs hn
  have hN : 0 < N := by omega
  exact ⟨hs,fun M a x => ⟨(valid (R:=R _) (by exact pow_pos hN 3) M a x).1,
    (valid (R:=Q _) (by exact pow_pos hN 3) M a x).2⟩,fun _ hm => correct hn hm⟩

end Deterministic
