import PrimePool
import Mathlib.Analysis.Fourier.ZMod

/-! A public family of tests whose cost depends on a prescribed sumset budget.
The parameter L is an upper bound on the bit length of the ordinary sums. -/
namespace SumsetPool
open Finset PrimePool

def top (N B L : ℕ) := 32*N*B*L^2
def check (L : ℕ) := 32*L^2
def colors (B L : ℕ) := 92160*B*L^4

theorem room (N B L : ℕ) : 90*(top N B L * check L) = N*colors B L := by
  unfold top check colors
  ring

theorem pool_lower {N B L : ℕ} (hn : 0 < N) (hb : 0 < B) (hl : 2 ≤ L)
    (hN : N ≤ 2^L) (hB : B ≤ 2^L) : 2*(N*B)*L ≤ #(pool (top N B L)) := by
  let n := 16*N*B*L^2
  have he : top N B L = 2*n := by unfold top n; ring
  have htwo : 2*n ≤ 2^(8*L) := by
    have hh : L ≤ 2^L := Nat.lt_two_pow_self.le
    calc
      _ = 2^5 * N * B * L^2 := by unfold n; ring
      _ ≤ 2^5 * 2^L * 2^L * (2^L)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hB)
          (Nat.pow_le_pow_left hh _)
      _ = 2^(5+L+L+L*2) := by rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8*L)
  calc
    _ = n := by unfold n; ring
    _ ≤ _ := supply (by unfold n; exact Nat.succ_le_iff.mpr (by positivity)) htwo

theorem check_lower {L : ℕ} (hl : 2 ≤ L) : L < #(pool (check L)) := by
  have h := pool_lower (N:=1) (B:=1) (by decide) (by decide) hl
    Nat.one_le_two_pow Nat.one_le_two_pow
  simp only [top,Nat.mul_one,check] at h ⊢
  omega

theorem colors_le {B L : ℕ} (hl : 2 ≤ L) (hB : B ≤ 2^L) : colors B L ≤ 2^(14*L) := by
  have hh : L ≤ 2^L := Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^17 * 2^L * (2^L)^4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hB) (Nat.pow_le_pow_left hh _)
    _ = 2^(17+L+L*4) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end SumsetPool
