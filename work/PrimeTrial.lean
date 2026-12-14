import ActiveRows
import PrimeCertify

/-!
A reported value is certified by comparing the selected count with
each of its refinements. A row with no certificate costs at least one
false triple for every prime in the final pool.
-/
noncomputable section
namespace PrimeTrial
open Finset CountOracle TaggedOracle PrimeLoss CountGreedy ActiveRows
open scoped Classical
variable {N C L b t : ℕ} {r : Rule N} {O : Oracle N} {Q : Finset ℕ}

def decideRow (Q : Finset ℕ) (y : ℕ → ℕ) : Option ℕ :=
  let p := pick Q y
  if ∀ q ∈ Q, y (p*q) = y p then some (y p) else none

def report (Q : Finset ℕ) (O : Oracle N) (C b t : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  decideRow Q (fun p => refineCount O C b t p x i)

def unresolved (S : Finset (Fin N)) (e : Fin N → Option ℕ) :=
  S.filter (fun i => e i = none)

theorem outcome (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) (i : Fin N) :
    let e := report Q O C b t x i
    e = some (exactAt r x t i) ∨
      (e = none ∧ ∀ p ∈ Q, exactAt r x t i < both r x t b p i) := by
  let f := fun p => refineCount O C b t p x i
  let p := pick Q f
  have hm := best (card_pos.mp (by omega : 0 < #Q)) f
  have hp : 0 < p := (hq p hm.1).pos
  have he (a : ℕ) (ha : 0 < a) : f a = both r x t b a i :=
    congrFun (refine_eq ho hb hc t a ha x) i
  have hh : (∀ q ∈ Q, f (p*q) = f p) ↔ f p = exactAt r x t i := by
    rw [he p hp,← PrimeCertify.iff_exact hq hQ r x hx t b p ht i]
    exact forall_congr' fun q => forall_congr' fun h => by rw [he _ (Nat.mul_pos hp (hq q h).pos)]
  have hlo : exactAt r x t i ≤ f p := (exact_le _ _ _ _ _ i).trans_eq (he _ hp).symm
  let e : Option ℕ := if ∀ q ∈ Q, f (p*q) = f p then some (f p) else none
  change e = some _ ∨ e = none ∧ _
  by_cases h : f p = exactAt r x t i
  · exact Or.inl ((if_pos (hh.mpr h)).trans (congrArg some h))
  · refine Or.inr ⟨if_neg (mt hh.mp h),?_⟩
    intro q hq'
    exact ((lt_of_le_of_ne hlo (Ne.symm h)).trans_le (hm.2 q hq')).trans_eq (he q (hq q hq').pos)

theorem active_qty {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) (r f : Rule N) :
    qty (active S r) f i = qty r f i := by
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  have h : active S r i j k ∧ f i j k ↔ r i j k ∧ f i j k := by simp [active,hi]
  exact if_congr h rfl rfl

theorem charge (S T : Finset (Fin N)) (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ)
    (h : ∀ i ∈ T, i ∈ S ∧ exactAt r x t i < both r x t b p i) :
    #T ≤ extra (active S r) x t b p := by
  have hh (i : Fin N) :
      exactAt (active S r) x t i + (if i ∈ T then 1 else 0) ≤ both (active S r) x t b p i := by
    by_cases hi : i ∈ T
    · obtain ⟨hm,ht⟩ := h i hi
      rw [if_pos hi,exactAt,active_qty hm,both,active_qty hm]
      exact ht
    · rw [if_neg hi,add_zero]
      exact exact_le _ _ _ _ _ _
  have hc := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_add_distrib,total_both] at hc
  have ht := Nat.le_of_add_le_add_left hc
  simpa using ht

theorem residual (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) (S : Finset (Fin N)) :
    #(unresolved S (report Q O C b t x)) * #Q ≤ bad (active S r) x t b * L := by
  let T := unresolved S (report Q O C b t x)
  have he (p) (hp : p ∈ Q) : #T ≤ extra (active S r) x t b p := by
    apply charge
    intro i hi
    obtain ⟨hs,hf⟩ := mem_filter.mp hi
    refine ⟨hs,?_⟩
    rcases outcome ho hb hc hq hQ x hx ht i with h|h
    · exact (by rw [hf] at h; contradiction)
    · exact h.2 _ hp
  have hr := (sum_le_sum he).trans (shrink (active S r) x t b Q hq hx ht)
  rw [mul_comm]
  simpa only [sum_const,smul_eq_mul] using hr

end PrimeTrial
