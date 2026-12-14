import CountOracle
import PrimePool

noncomputable section
namespace PrimeLoss
open Finset CountOracle
open scoped Classical
variable {N L : ℕ}

def bad (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) :=
  ∑ i, qty r (fun i j k => CountOracle.add x i j k % b = t % b ∧ CountOracle.add x i j k ≠ t) i

def extra (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :=
  ∑ i, qty r (fun i j k =>
    CountOracle.add x i j k % b = t % b ∧
    CountOracle.add x i j k ≠ t ∧
    CountOracle.add x i j k % p = t % p) i

theorem shrink (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hx : ∀ i j k, CountOracle.add x i j k < 2 ^ L)
    (ht : t < 2 ^ L) :
    ∑ p ∈ P, extra r x t b p ≤ bad r x t b * L := by
  unfold extra bad qty
  dsimp only
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  set a := CountOracle.add x i j k
  by_cases h : r i j k ∧ (a % b = t % b ∧ a ≠ t)
  · rw [if_pos h, one_mul]
    set D := max a t - min a t
    have hd : 0 < D := by
      have hne : a ≠ t := h.2.2
      omega
    have hL : D < 2 ^ L := by
      have ha : a < 2 ^ L := hx i j k
      omega
    refine le_trans ?_ (PrimePool.few hd hL P hp)
    rw [card_filter]
    refine sum_le_sum fun p _ => ?_
    by_cases hp' : a % p = t % p
    · have hdvd : p ∣ D := by
        have hmod : a ≡ t [MOD p] := hp'
        by_cases hle : a ≤ t
        · have hD : D = t - a := by omega
          rw [hD]
          exact (Nat.modEq_iff_dvd' hle).mp hmod
        · have hle' : t ≤ a := by omega
          have hD : D = a - t := by omega
          rw [hD]
          exact (Nat.modEq_iff_dvd' hle').mp hmod.symm
      simp [h.1, h.2.1, h.2.2, hp', hdvd]
    · simp [hp']
  · rw [if_neg h, zero_mul]
    refine Nat.le_of_eq (sum_eq_zero fun p _ => ?_)
    exact if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩

theorem weak (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :
    bad r x t (b * p) ≤ extra r x t b p := by
  unfold bad extra
  refine sum_le_sum fun i _ => mono ?_ i
  intro i' j k h
  refine ⟨?_, h.2, ?_⟩
  · have h1 := congrArg (· % b) h.1
    simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right b p)] using h1
  · have h2 := congrArg (· % p) h.1
    simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left p b)] using h2

end PrimeLoss
