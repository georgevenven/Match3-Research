import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith

namespace IntervalBudget

theorem choose {N d : ℕ} (hd : 2 ≤ d) (hN : 8*d*(d+1) ≤ N) :
    ∃ t w n : ℕ, w = (d+1)*t ∧ 1 ≤ n ∧ n < w ∧ 4*d*w ≤ N ∧ 2*n+d ≤ N+1 ∧ N ≤ 16*d*n := by
  let M : ℕ := 4 * d * (d + 1)
  let t : ℕ := N / M
  let w : ℕ := (d + 1) * t
  let n : ℕ := w - 1
  have hMpos : 0 < M := by
    dsimp [M]
    nlinarith
  have ht2 : 2 ≤ t := by
    have h2M : 2 * M ≤ N := by
      dsimp [M]
      linarith
    exact (Nat.le_div_iff_mul_le hMpos).2 h2M
  have hw2 : 2 ≤ w := by
    dsimp [w]
    nlinarith
  have hnw : n + 1 = w := Nat.sub_add_cancel (by omega)
  have hMt : M * t ≤ N := Nat.mul_div_le N M
  have h4dw_eq : 4 * d * w = M * t := by
    dsimp [w, M]
    ring
  have h4dw : 4 * d * w ≤ N := h4dw_eq.le.trans hMt
  refine ⟨t, w, n, rfl, ?_, ?_, h4dw, ?_, ?_⟩
  · omega
  · omega
  · nlinarith
  · have hNle : N ≤ M * (t + 1) := by
      have hdiv : M * t + N % M = N := Nat.div_add_mod N M
      have hmod : N % M < M := Nat.mod_lt N hMpos
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have ht_le : t + 1 ≤ 2 * t := by omega
    have hw_le : w ≤ 2 * n := by omega
    calc N ≤ M * (t + 1) := hNle
      _ ≤ M * (2 * t) := Nat.mul_le_mul_left M ht_le
      _ = 2 * (M * t) := by ring
      _ = 2 * (4 * d * w) := by rw [← h4dw_eq]
      _ = 8 * d * w := by ring
      _ ≤ 8 * d * (2 * n) := Nat.mul_le_mul_left (8 * d) hw_le
      _ = 16 * d * n := by ring

end IntervalBudget
