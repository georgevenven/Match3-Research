import PrimePool
import Mathlib.Analysis.Fourier.ZMod

namespace RandomBudget

open Finset PrimePool

def top (N : ℕ) := 2 * (N^2 / 180)

def small (k : ℕ) := 2^20 * k^4

theorem schedule {N k : ℕ} (hn : 16 ≤ N) (hk : 4 ≤ k) (hu : N ≤ 2^k) :
    90 * top N ≤ N^2 ∧ 0 < #(pool (top N)) ∧ 4*k+2 < #(pool (small k)) ∧
      2 * N^2 * (4*k+2)^2 ≤ #(pool (top N)) * #(pool (small k)) := by
  have h1 : 90 * top N ≤ N^2 := by
    rw [top]
    omega
  have hm_pos : 1 ≤ N^2 / 180 := by
    have hN2 : 180 ≤ N^2 := by nlinarith
    omega
  have hN2_le : N^2 ≤ 360 * (N^2 / 180) := by omega
  have htop_le : 2 * (N^2 / 180) ≤ 2^(2 * k) := by
    calc
      2 * (N^2 / 180) ≤ 90 * top N := by rw [top]; omega
      _ ≤ N^2 := h1
      _ ≤ (2^k)^2 := Nat.pow_le_pow_left hu 2
      _ = 2^(2 * k) := by rw [← pow_mul, mul_comm]
  have hP_sup : N^2 / 180 ≤ (2 * k) * #(pool (top N)) := by
    simpa [top] using PrimePool.supply hm_pos htop_le
  have hP_pos : 0 < #(pool (top N)) := by
    by_contra h0
    have hz : #(pool (top N)) = 0 := by omega
    rw [hz, mul_zero] at hP_sup
    omega
  have hN2_P : N^2 ≤ 720 * k * #(pool (top N)) := by
    calc
      N^2 ≤ 360 * (N^2 / 180) := hN2_le
      _ ≤ 360 * ((2 * k) * #(pool (top N))) := Nat.mul_le_mul_left 360 hP_sup
      _ = 720 * k * #(pool (top N)) := by ring
  have hr_pos : 1 ≤ 2^19 * k^4 := by
    have hk4 : 1 ≤ k^4 := Nat.one_le_pow 4 k (by omega)
    nlinarith
  have hsmall_eq : small k = 2 * (2^19 * k^4) := by
    rw [small]
    ring
  have hsmall_le : 2 * (2^19 * k^4) ≤ 2^(9 * k) := by
    have hk_le : k ≤ 2^k := Nat.lt_two_pow_self.le
    calc
      2 * (2^19 * k^4) = 2^20 * k^4 := by ring
      _ ≤ 2^(5 * k) * (2^k)^4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_left hk_le 4)
      _ = 2^(5 * k) * 2^(4 * k) := by rw [← pow_mul, mul_comm k 4]
      _ = 2^(9 * k) := by rw [← pow_add]; congr 1; omega
  have hQ_sup : 2^19 * k^4 ≤ (9 * k) * #(pool (small k)) := by
    rw [hsmall_eq]
    exact PrimePool.supply hr_pos hsmall_le
  have hQ_lb : 36000 * k^3 ≤ #(pool (small k)) := by
    have hmul : (9 * k) * (36000 * k^3) ≤ (9 * k) * #(pool (small k)) := by
      calc
        (9 * k) * (36000 * k^3) = 324000 * k^4 := by ring
        _ ≤ 2^19 * k^4 := Nat.mul_le_mul_right (k^4) (by norm_num)
        _ ≤ (9 * k) * #(pool (small k)) := hQ_sup
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have h4k_le : 4 * k + 2 ≤ 5 * k := by omega
  have hQ_gt : 4 * k + 2 < #(pool (small k)) := by
    have hk3 : k ≤ k^3 := by
      calc
        k = k * 1 * 1 := by ring
        _ ≤ k * k * k := by nlinarith
        _ = k^3 := by ring
    omega
  have hprod : 2 * N^2 * (4*k+2)^2 ≤ #(pool (top N)) * #(pool (small k)) := by
    have hsq : (4 * k + 2)^2 ≤ (5 * k)^2 := Nat.pow_le_pow_left h4k_le 2
    calc
      2 * N^2 * (4 * k + 2)^2
          ≤ 2 * (720 * k * #(pool (top N))) * (5 * k)^2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN2_P) hsq
      _ = #(pool (top N)) * (36000 * k^3) := by ring
      _ ≤ #(pool (top N)) * #(pool (small k)) := Nat.mul_le_mul_left _ hQ_lb
  exact ⟨h1, hP_pos, hQ_gt, hprod⟩

end RandomBudget
