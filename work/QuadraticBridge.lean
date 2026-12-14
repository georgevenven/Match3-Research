import RetryWire

/-!
An explicit same-length reduction with quadratic oracle alphabet.
All symbols are computed row by row. The circumscribed query boxes
include padding coordinates, so their cardinality is an upper bound
even if the unused coordinates are skipped.
-/
noncomputable section
namespace QuadraticBridge
open CountOracle PrimeRound PrimeBudget PrimeGrowth QuadraticBudget Filter
variable {N M : ℕ}

def reduce (M : ℕ) (O : Oracle N) : Oracle N :=
  let a := scale N
  RetryWire.algorithm O (N^2) M (R a) (Q a) (digits a) (retries a)

def queries (N : ℕ) :=
  let a := scale N
  retries a * (digits a * Fintype.card (Early (R a)) + Fintype.card (Late (Q a^2)))

def batches (N : ℕ) :=
  let a := scale N
  retries a * (digits a + 1)

theorem correct (hn : 2^64 ≤ N) (hm : M ≤ N^4) (r : Rule N)
    (O : Oracle N) (ho : implements r (N^2) O) :
    implements r M (reduce M O) := by
  obtain ⟨_,hl,hh⟩ := sandwich ((show 2^27 ≤ (2:ℕ)^64 by decide).trans hn)
  have he := (Quadratic.ready (Quadratic.high hn) hl hh).enough
  have hq : (PrimePool.pool (Q (scale N))).Nonempty :=
    Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) he)
  unfold reduce
  rw [RetryWire.algorithm_eq _ _ _ _ _ _ _ hq]
  exact Quadratic.correct hn hm _ _ ho

theorem cubic (hn : 2^64 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^2) O) :
    implements (policy d) (N^3) (reduce (N^3) O) :=
  correct hn (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)) _ O ho

theorem quartic (hn : 2^64 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^2) O) :
    implements (policy d) (N^4) (reduce (N^4) O) :=
  correct hn le_rfl _ O ho

theorem count (N : ℕ) : queries N = QuadraticCalls.calls (scale N) := by
  exact congrArg (fun n => retries (scale N) * n)
    (PrimeRound.count (R (scale N)) (Q (scale N)^2) (digits (scale N)))

theorem subpower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (queries N:ℝ) < (N:ℝ)^δ := by
  simpa only [count] using QuadraticCalls.subpower δ hδ

theorem depth (hn : 2^64 ≤ N) : batches N ≤ 8 * Nat.log 2 N :=
  QuadraticBudget.depth (Quadratic.high hn)
    (sandwich ((show 2^27 ≤ (2:ℕ)^64 by decide).trans hn)).2.1

theorem transfer (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (queries N:ℝ) < (N:ℝ)^δ ∧ batches N ≤ 8 * Nat.log 2 N ∧
      (∀ M : ℕ, ∀ a : Stage, ∀ x : ℕ,
        (∀ q : Early (R (scale N)), early (N^2) M a q x < N^2) ∧
        (∀ q : Late (Q (scale N)^2), late (N^2) M a q x < N^2)) ∧
      ∀ M ≤ N^4, ∀ (r : Rule N) (O : Oracle N), implements r (N^2) O → implements r M (reduce M O) := by
  filter_upwards [subpower δ hδ,eventually_ge_atTop (2^64)] with N hs hn
  have hN : 0 < N := by omega
  exact ⟨hs,depth hn,fun M a x => ⟨(valid (R:=R _) (by exact pow_pos hN 2) M a x).1,
    (valid (R:=Q _^2) (by exact pow_pos hN 2) M a x).2⟩,fun _ hm => correct hn hm⟩

end QuadraticBridge
