import PrimePool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PrimeBudget

open PrimePool Finset

def R (a : ℕ) := 2 ^ (a ^ 2 - 1)
def Q (a : ℕ) := 2 ^ (64 * a ^ 2)
def steps (a : ℕ) := 3 * a
def bits (a : ℕ) := 4 * (a + 1) ^ 3 + 2

private theorem add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    calc
      n + 1 + 1 ≤ 2 * (n + 1) := by linarith
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

private theorem pow_le_mul_pool {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k ≤ (2 * k) * #(pool (2 ^ k)) := by
  have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk]
    ring
  have hsup : 2 ^ (k - 1) ≤ k * #(pool (2 * 2 ^ (k - 1))) :=
    supply (Nat.one_le_pow _ _ (by decide)) (le_of_eq h2)
  rw [h2] at hsup
  calc
    2 ^ k = 2 * 2 ^ (k - 1) := h2.symm
    _ ≤ 2 * (k * #(pool (2 ^ k))) := Nat.mul_le_mul_left 2 hsup
    _ = (2 * k) * #(pool (2 ^ k)) := by ring

theorem room {a N : ℕ} (ha : 3 ≤ a) (hN : 2 ^ (a ^ 3) ≤ N) :
    90 * R a ^ steps a ≤ N ^ 3 := by
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel ha2
  have hexp : 7 + (a ^ 2 - 1) * (3 * a) ≤ 3 * a ^ 3 := by nlinarith
  calc
    90 * R a ^ steps a
      = 90 * (2 ^ (a ^ 2 - 1)) ^ (3 * a) := rfl
    _ ≤ 2 ^ 7 * (2 ^ (a ^ 2 - 1)) ^ (3 * a) :=
      Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (7 + (a ^ 2 - 1) * (3 * a)) := by
      rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (3 * a ^ 3) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2 ^ (a ^ 3)) ^ 3 := by rw [← pow_mul]; ring_nf
    _ ≤ N ^ 3 := Nat.pow_le_pow_left hN 3

theorem final {a N : ℕ} (ha : 3 ≤ a) (hN : N < 2 ^ ((a + 1) ^ 3)) :
    N ^ 3 * bits a ^ (steps a + 1) < #(pool (Q a)) * #(pool (R a)) ^ steps a := by
  have ha_pow : a + 1 ≤ 2 ^ a := add_one_le_two_pow a
  have ha_le : a ≤ 2 ^ a := le_trans (Nat.le_succ a) ha_pow
  have hbits : bits a ≤ 2 ^ (3 * a + 3) := by
    have hpos : 1 ≤ (a + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos a)
    have h1 : 4 * (a + 1) ^ 3 + 2 ≤ 8 * (a + 1) ^ 3 := by linarith
    calc
      bits a = 4 * (a + 1) ^ 3 + 2 := rfl
      _ ≤ 8 * (a + 1) ^ 3 := h1
      _ ≤ 8 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left ha_pow 3)
      _ = 2 ^ (3 * a + 3) := by
        rw [← pow_mul]
        have : 8 = 2 ^ 3 := by decide
        rw [this, ← pow_add]
        congr 1
        ring
  have hQ_coef : 2 * (64 * a ^ 2) ≤ 2 ^ (7 + 2 * a) := by
    calc
      2 * (64 * a ^ 2) = 2 ^ 7 * a ^ 2 := by ring
      _ ≤ 2 ^ 7 * (2 ^ a) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha_le 2)
      _ = 2 ^ (7 + 2 * a) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
  have hR_coef : 2 * (a ^ 2 - 1) ≤ 2 ^ (2 * a + 1) := by
    calc
      2 * (a ^ 2 - 1) ≤ 2 * a ^ 2 := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
      _ ≤ 2 * (2 ^ a) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ha_le 2)
      _ = 2 ^ (2 * a + 1) := by
        rw [← pow_mul, show 2 * a + 1 = a * 2 + 1 by ring, pow_succ']
  have hQ_sup : Q a ≤ 2 ^ (7 + 2 * a) * #(pool (Q a)) := by
    have h1 : 1 ≤ 64 * a ^ 2 := by nlinarith
    exact le_trans (pow_le_mul_pool h1) (Nat.mul_le_mul_right _ hQ_coef)
  have hR_sup : R a ≤ 2 ^ (2 * a + 1) * #(pool (R a)) := by
    have h1 : 1 ≤ a ^ 2 - 1 := by
      have : 2 ≤ a ^ 2 := by nlinarith
      omega
    exact le_trans (pow_le_mul_pool h1) (Nat.mul_le_mul_right _ hR_coef)
  have hR_pow : R a ^ steps a ≤ (2 ^ (2 * a + 1)) ^ steps a * #(pool (R a)) ^ steps a := by
    calc
      R a ^ steps a ≤ (2 ^ (2 * a + 1) * #(pool (R a))) ^ steps a :=
        Nat.pow_le_pow_left hR_sup _
      _ = (2 ^ (2 * a + 1)) ^ steps a * #(pool (R a)) ^ steps a := mul_pow _ _ _
  let M := 2 ^ (7 + 2 * a) * (2 ^ (2 * a + 1)) ^ steps a
  have hM_pos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hN3 : N ^ 3 < (2 ^ ((a + 1) ^ 3)) ^ 3 := Nat.pow_lt_pow_left hN (by decide)
  have hbits_pow : bits a ^ (steps a + 1) ≤ (2 ^ (3 * a + 3)) ^ (steps a + 1) :=
    Nat.pow_le_pow_left hbits _
  have hlhs_lt : N ^ 3 * bits a ^ (steps a + 1) <
      (2 ^ ((a + 1) ^ 3)) ^ 3 * (2 ^ (3 * a + 3)) ^ (steps a + 1) := by
    calc
      N ^ 3 * bits a ^ (steps a + 1)
        ≤ N ^ 3 * (2 ^ (3 * a + 3)) ^ (steps a + 1) := Nat.mul_le_mul_left _ hbits_pow
      _ < (2 ^ ((a + 1) ^ 3)) ^ 3 * (2 ^ (3 * a + 3)) ^ (steps a + 1) :=
        Nat.mul_lt_mul_of_pos_right hN3 (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel (by nlinarith)
  have hexp :
      7 + 2 * a + (2 * a + 1) * (3 * a) + ((a + 1) ^ 3 * 3 + (3 * a + 3) * (3 * a + 1)) ≤
        64 * a ^ 2 + (a ^ 2 - 1) * (3 * a) := by
    nlinarith
  have hchain :
      M * (N ^ 3 * bits a ^ (steps a + 1)) < M * (#(pool (Q a)) * #(pool (R a)) ^ steps a) := by
    calc
      M * (N ^ 3 * bits a ^ (steps a + 1))
        < M * ((2 ^ ((a + 1) ^ 3)) ^ 3 * (2 ^ (3 * a + 3)) ^ (steps a + 1)) :=
          Nat.mul_lt_mul_of_pos_left hlhs_lt hM_pos
      _ = 2 ^ (7 + 2 * a + (2 * a + 1) * (3 * a) + ((a + 1) ^ 3 * 3 + (3 * a + 3) * (3 * a + 1))) := by
        dsimp only [M, steps]
        simp only [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (64 * a ^ 2 + (a ^ 2 - 1) * (3 * a)) :=
        Nat.pow_le_pow_right (by decide) hexp
      _ = Q a * R a ^ steps a := by
        dsimp only [Q, R, steps]
        rw [← pow_mul, ← pow_add]
      _ ≤ (2 ^ (7 + 2 * a) * #(pool (Q a))) *
            ((2 ^ (2 * a + 1)) ^ steps a * #(pool (R a)) ^ steps a) :=
          Nat.mul_le_mul hQ_sup hR_pow
      _ = M * (#(pool (Q a)) * #(pool (R a)) ^ steps a) := by
        dsimp only [M]
        ring
  exact Nat.lt_of_mul_lt_mul_left hchain

end PrimeBudget
