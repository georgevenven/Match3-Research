import SparseAlgorithm
import GatherMatrix

namespace BlockBudget
open SparseAlgorithm GatherMatrix

theorem dimensions {n m h o : ℕ} (hh : h ≤ 28) (ho : o ≤ bits n m + 2 * limit n + 14) :
    Fintype.card (Feature (Fin h) (Fin o)) ≤ 28 * (bits n m + 2 * limit n + 20) := by
  rw [GatherMatrix.dimension, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul hh (by omega)

theorem budget {n m h o : ℕ} (hh : h ≤ 28) (ho : o ≤ bits n m + 2 * limit n + 14) :
    Fintype.card (Feature (Fin h) (Fin o)) * (768 * bits n m) * h * 5 ≤
      3010560 * (bits n m + 2 * limit n + 20) * bits n m := by
  have hd := dimensions hh ho
  calc
    Fintype.card (Feature (Fin h) (Fin o)) * (768 * bits n m) * h * 5
        = Fintype.card (Feature (Fin h) (Fin o)) * h * (3840 * bits n m) := by ring
    _ ≤ (28 * (bits n m + 2 * limit n + 20)) * 28 * (3840 * bits n m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hh)
    _ = 3010560 * (bits n m + 2 * limit n + 20) * bits n m := by ring

theorem log_bound {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n^4) :
    bits n m ≤ 4 * Nat.clog 2 n := by
  unfold bits
  refine max_le ?_ ?_
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    omega
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hn1 : n + 1 ≤ n ^ 4 := by
      have h2 : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
      calc
        n + 1 ≤ 8 * n := by omega
        _ = 2 ^ 3 * n := by norm_num
        _ ≤ n ^ 3 * n := Nat.mul_le_mul_right n h2
        _ = n ^ 4 := by ring
    have hmax : max (n + 1) m ≤ n ^ 4 := max_le hn1 hm
    have hpow : n ^ 4 ≤ 2 ^ (4 * Nat.clog 2 n) := by
      calc
        n ^ 4 ≤ (2 ^ Nat.clog 2 n) ^ 4 :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) 4
        _ = 2 ^ (4 * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
    exact hmax.trans hpow

theorem sharp {D : ℕ} (h : 0 < D) :
    Nat.sqrt D ≤ BlockShape.width D ∧ BlockShape.width D ≤ Nat.sqrt D + 2 :=
  ⟨(BlockShape.bounds h).2.2.2.1, (BlockShape.bounds h).2.2.2.2.1⟩

end BlockBudget
