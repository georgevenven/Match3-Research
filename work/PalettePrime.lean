import PrimePool

namespace PalettePrime

open Finset PrimePool

theorem choose {B : ℕ} (hB : 2 ≤ B) : ∃ p : ℕ, p.Prime ∧ 2 ^ B < p ∧ p ≤ 2 ^ (6 * B) := by
  have h2n : 2 * 2 ^ (6 * B - 1) = 2 ^ (6 * B) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsup : 2 ^ (6 * B - 1) ≤ (6 * B) * #(pool (2 ^ (6 * B))) := by
    have h := PrimePool.supply (n := 2 ^ (6 * B - 1)) (k := 6 * B)
      Nat.one_le_two_pow (le_of_eq h2n)
    rwa [h2n] at h
  have hB_le : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
  have hlt : (6 * B) * (2 ^ B + 1) < 2 ^ (6 * B - 1) := by
    have h6 : 6 * B < 2 ^ (B + 3) := by
      have h8 : 2 ^ (B + 3) = 8 * 2 ^ B := by rw [pow_add]; ring
      have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
      omega
    have h1 : 2 ^ B + 1 ≤ 2 ^ (B + 1) := by
      have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
      have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      omega
    calc
      (6 * B) * (2 ^ B + 1) ≤ (6 * B) * 2 ^ (B + 1) := Nat.mul_le_mul_left _ h1
      _ < 2 ^ (B + 3) * 2 ^ (B + 1) :=
        Nat.mul_lt_mul_of_pos_right h6 (Nat.two_pow_pos _)
      _ = 2 ^ (2 * B + 4) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (6 * B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcard : #(range (2 ^ B + 1)) < #(pool (2 ^ (6 * B))) := by
    rw [card_range]
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hsup)
  obtain ⟨p, hp_mem, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [pool, mem_filter, mem_range] at hp_mem
  rw [mem_range] at hp_not
  exact ⟨p, hp_mem.2, by omega, by omega⟩

theorem bounds {N Q K B : ℕ} (hb : 2 ≤ B) (hn : N ≤ 2 ^ B) (hq : Q ≤ 2 ^ B) (hk : K ≤ 2 ^ B) :
    3 * N ≤ 2 ^ (6 * B) ∧ N * Q ≤ 2 ^ (6 * B) ∧ (K + 1) * (N + 1) ≤ 2 ^ (6 * B) := by
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · calc
      3 * N ≤ 3 * 2 ^ B := Nat.mul_le_mul_left 3 hn
      _ ≤ 2 ^ 2 * 2 ^ B := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (2 + B) := (pow_add 2 2 B).symm
      _ ≤ 2 ^ (6 * B) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      N * Q ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hn hq
      _ = 2 ^ (B + B) := (pow_add 2 B B).symm
      _ ≤ 2 ^ (6 * B) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hK1 : K + 1 ≤ 2 ^ (B + 1) := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
      omega
    have hN1 : N + 1 ≤ 2 ^ (B + 1) := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
      omega
    calc
      (K + 1) * (N + 1) ≤ 2 ^ (B + 1) * 2 ^ (B + 1) := Nat.mul_le_mul hK1 hN1
      _ = 2 ^ ((B + 1) + (B + 1)) := (pow_add 2 (B + 1) (B + 1)).symm
      _ ≤ 2 ^ (6 * B) := Nat.pow_le_pow_right (by decide) (by omega)

end PalettePrime
