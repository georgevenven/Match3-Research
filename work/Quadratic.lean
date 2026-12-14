import Retry
import PrimeRound

/-!
For N ≥ 2^64 the explicit conservative schedule fits the quadratic
alphabet. Only a counting oracle is assumed. The number of adaptive
batches is logarithmic. Query indices are made explicit in RetryWire.
-/
noncomputable section
namespace Quadratic
open Finset PrimeBudget QuadraticBudget PrimeGrowth PrimePool CountOracle
variable {N M a : ℕ}

theorem high (hn : 2^64 ≤ N) : 4 ≤ scale N := by
  obtain ⟨_,_,h₂⟩ := sandwich ((show 2^27 ≤ (2:ℕ)^64 by decide).trans hn)
  by_contra! h
  have h₃ : (scale N+1)^3 ≤ 64 := Nat.pow_le_pow_left (show scale N+1 ≤ 4 by omega) 3
  exact (not_lt_of_ge hn) (h₂.trans_le (Nat.pow_le_pow_right (by decide) h₃))

theorem ready (ha : 4 ≤ a) (hl : 2^(a^3) ≤ N) (hh : N < 2^((a+1)^3)) :
    Retry.Ready (N^2) N (bits a) (R a) (digits a) (2^a) (pool (R a)) (pool (Q a)) := by
  have hR : 2 ≤ R a := by
    have h : 1 ≤ a^2 - 1 := by
      have : 2 ≤ a^2 := by nlinarith
      omega
    exact (show 2^1 ≤ _ from Nat.pow_le_pow_right (by decide) h)
  have hP : (pool (R a)).Nonempty :=
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have hq (k p : ℕ) (h : p ∈ pool k) := (mem_filter.mp h).2
  have hw := QuadraticBudget.room ha hl
  have hd := QuadraticBudget.enough ha hl hh
  refine ⟨hP,hq _,hq _,?_,fun _ h => PrimeRound.index h,by omega,by positivity,hw,hd.le⟩
  have hp : #(pool (R a)) ≤ R a := by
    have hsub : pool (R a) ⊆ Icc 1 (R a) := fun p h =>
      mem_Icc.mpr ⟨(hq _ _ h).pos, PrimeRound.index h⟩
    simpa using card_le_card hsub
  have hr : #(pool (R a))^digits a ≤ N^2 :=
    (Nat.pow_le_pow_left hp _).trans (by omega)
  have hb : bits a ≤ bits a ^ (digits a+1) :=
    Nat.le_self_pow (by omega) _
  have hu : N^2 ≤ 2^a*N^2 := Nat.le_mul_of_pos_left _ (by positivity)
  by_contra! hf
  apply not_le_of_gt hd
  rw [mul_comm #(pool (Q a))]
  exact Nat.mul_le_mul (hr.trans hu) (hf.trans hb)

theorem magnitude (h : N < 2^((a+1)^3)) (hm : M ≤ N^4) : 3*M < 2^bits a := by
  have hn := Nat.pow_lt_pow_left h (show 4 ≠ 0 by decide)
  unfold bits
  rw [pow_add,mul_comm 4 ((a+1)^3),pow_mul]
  omega

def reduce (M : ℕ) (O : Oracle N) : Oracle N :=
  let a := scale N
  Retry.transfer O (N^2) M (pool (R a)) (pool (Q a)) (digits a) (retries a)

theorem correct (hn : 2^64 ≤ N) (hm : M ≤ N^4) (r : Rule N)
    (O : Oracle N) (ho : implements r (N^2) O) : implements r M (reduce M O) := by
  obtain ⟨_,hl,hh⟩ := sandwich ((show 2^27 ≤ (2:ℕ)^64 by decide).trans hn)
  exact Retry.correct (ready (high hn) hl hh) ho (magnitude hh hm) (gone (high hn) hh)

theorem cubic (hn : 2^64 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^2) O) :
    implements (policy d) (N^3) (reduce (N^3) O) :=
  correct hn (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)) _ O ho

theorem quartic (hn : 2^64 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^2) O) :
    implements (policy d) (N^4) (reduce (N^4) O) :=
  correct hn le_rfl _ O ho

end Quadratic
