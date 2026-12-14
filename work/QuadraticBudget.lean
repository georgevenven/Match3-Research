import PrimeGrowth

namespace QuadraticBudget

open PrimeBudget PrimePool Finset

def digits (a : ℕ) := 2 * a
def retries (a : ℕ) := 2 * (a + 1) ^ 2

variable {N a : ℕ}

theorem room (ha : 4 ≤ a) (hn : 2 ^ (a ^ 3) ≤ N) :
    90 * R a ^ digits a ≤ N ^ 2 := by
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel ha2
  have hexp : 7 + (a ^ 2 - 1) * (2 * a) ≤ 2 * a ^ 3 := by nlinarith
  calc
    90 * R a ^ digits a
      = 90 * (2 ^ (a ^ 2 - 1)) ^ (2 * a) := rfl
    _ ≤ 2 ^ 7 * (2 ^ (a ^ 2 - 1)) ^ (2 * a) :=
      Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (7 + (a ^ 2 - 1) * (2 * a)) := by
      rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (2 * a ^ 3) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2 ^ (a ^ 3)) ^ 2 := by rw [← pow_mul]; ring_nf
    _ ≤ N ^ 2 := Nat.pow_le_pow_left hn 2

theorem enough (ha : 4 ≤ a) (hl : 2 ^ (a ^ 3) ≤ N) (hh : N < 2 ^ ((a + 1) ^ 3)) :
    2 ^ a * N ^ 2 * bits a ^ (digits a + 1) < #(pool (Q a)) * #(pool (R a)) ^ digits a := by
  have hpool_le : #(pool (R a)) ≤ R a := by
    have hsub : pool (R a) ⊆ Icc 1 (R a) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hr, hprime⟩
      exact mem_Icc.mpr ⟨hprime.one_lt.le, Nat.lt_succ_iff.mp (mem_range.mp hr)⟩
    calc
      #(pool (R a)) ≤ #(Icc 1 (R a)) := card_le_card hsub
      _ = R a := by simp
  have hpow_le : 2 ^ a * #(pool (R a)) ^ a ≤ N := by
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel ha2
    have hexp : a + (a ^ 2 - 1) * a = a ^ 3 := by nlinarith
    calc
      2 ^ a * #(pool (R a)) ^ a
        ≤ 2 ^ a * R a ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpool_le a)
      _ = 2 ^ a * (2 ^ (a ^ 2 - 1)) ^ a := rfl
      _ = 2 ^ (a + (a ^ 2 - 1) * a) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (a ^ 3) := by rw [hexp]
      _ ≤ N := hl
  have hsteps : steps a = digits a + a := by
    dsimp [steps, digits]
    ring
  have hbits_le : bits a ^ (digits a + 1) ≤ bits a ^ (steps a + 1) := by
    apply Nat.pow_le_pow_right
    · dsimp [bits]; omega
    · omega
  have hfin : N ^ 3 * bits a ^ (steps a + 1) < #(pool (Q a)) * #(pool (R a)) ^ steps a :=
    PrimeBudget.final (by omega : 3 ≤ a) hh
  have hmul :
      (2 ^ a * N ^ 2 * bits a ^ (digits a + 1)) * #(pool (R a)) ^ a <
        (#(pool (Q a)) * #(pool (R a)) ^ digits a) * #(pool (R a)) ^ a := by
    calc
      (2 ^ a * N ^ 2 * bits a ^ (digits a + 1)) * #(pool (R a)) ^ a
        = (2 ^ a * #(pool (R a)) ^ a) * N ^ 2 * bits a ^ (digits a + 1) := by ring
      _ ≤ N * N ^ 2 * bits a ^ (digits a + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le)
      _ = N ^ 3 * bits a ^ (digits a + 1) := by ring
      _ ≤ N ^ 3 * bits a ^ (steps a + 1) := Nat.mul_le_mul_left _ hbits_le
      _ < #(pool (Q a)) * #(pool (R a)) ^ steps a := hfin
      _ = #(pool (Q a)) * (#(pool (R a)) ^ digits a * #(pool (R a)) ^ a) := by
        rw [hsteps, pow_add]
      _ = (#(pool (Q a)) * #(pool (R a)) ^ digits a) * #(pool (R a)) ^ a := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem gone (ha : 4 ≤ a) (hh : N < 2 ^ ((a + 1) ^ 3)) :
    N < (2 ^ a) ^ retries a := by
  have hexp : (a + 1) ^ 3 ≤ a * retries a := by
    dsimp [retries]
    nlinarith
  calc
    N < 2 ^ ((a + 1) ^ 3) := hh
    _ ≤ 2 ^ (a * retries a) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2 ^ a) ^ retries a := pow_mul 2 a (retries a)

theorem depth (ha : 4 ≤ a) (hl : 2 ^ (a ^ 3) ≤ N) :
    retries a * (digits a + 1) ≤ 8 * Nat.log 2 N := by
  have hlog : a ^ 3 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hl
  have h1 : 4 * a ≤ a ^ 2 := by nlinarith
  have h2 : 4 * a ^ 2 ≤ a ^ 3 := by nlinarith
  have hpoly : retries a * (digits a + 1) ≤ 8 * a ^ 3 := by
    dsimp [retries, digits]
    nlinarith
  exact le_trans hpoly (Nat.mul_le_mul_left 8 hlog)

end QuadraticBudget
