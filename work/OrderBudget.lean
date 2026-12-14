import Growth
import WireCount

namespace OrderBudget

def base (N M : ℕ) := max 2 (Nat.clog 2 (max M (N+3)))

def bits (N M d : ℕ) := (d+1) * base N M

theorem bounds (N M d : ℕ) :
    2 ≤ bits N M d ∧ N ≤ 2^bits N M d ∧ M ≤ 2^bits N M d ∧ (N+3)^d ≤ 2^bits N M d := by
  have hb2 : 2 ≤ base N M := le_max_left _ _
  have hble : base N M ≤ bits N M d := by
    unfold bits
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  have hmax : max M (N+3) ≤ 2^base N M :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hpow : 2^base N M ≤ 2^bits N M d := Nat.pow_le_pow_right (by decide) hble
  refine ⟨hb2.trans hble, ?_, ?_, ?_⟩
  · exact ((Nat.le_add_right N 3).trans (le_max_right M (N+3))).trans (hmax.trans hpow)
  · exact (le_max_left M (N+3)).trans (hmax.trans hpow)
  · calc (N+3)^d ≤ (2^base N M)^d :=
          Nat.pow_le_pow_left ((le_max_right M (N+3)).trans hmax) d
      _ = 2^(base N M * d) := (pow_mul 2 (base N M) d).symm
      _ ≤ 2^bits N M d := by
          apply Nat.pow_le_pow_right (by decide)
          unfold bits
          nlinarith

theorem subpower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ d : ℕ, d+1 ≤ FixedMatch.bits N →
      (200000000 : ℝ) * (bits N (2*N) d : ℝ)^3 < (N : ℝ)^δ := by
  filter_upwards [Growth.subpower (δ / 2) (by linarith), Filter.eventually_ge_atTop 3] with N hN h3
  intro d hd
  have hbase : base N (2*N) = FixedMatch.bits N := by
    unfold base FixedMatch.bits
    rw [show max (2*N) (N+3) = 2*N by omega]
  have hbits_nat : bits N (2*N) d ≤ FixedMatch.bits N ^ 2 := by
    unfold bits
    rw [hbase, sq]
    exact Nat.mul_le_mul_right _ hd
  have hbits : (bits N (2*N) d : ℝ) ≤ (FixedMatch.bits N : ℝ) ^ 2 := by
    exact_mod_cast hbits_nat
  have hbits3 : (bits N (2*N) d : ℝ) ^ 3 ≤ (FixedMatch.bits N : ℝ) ^ 6 := by
    calc (bits N (2*N) d : ℝ) ^ 3
        ≤ ((FixedMatch.bits N : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hbits 3
      _ = (FixedMatch.bits N : ℝ) ^ 6 := by ring
  have hsq : ((200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3) ^ 2 < ((N : ℝ) ^ (δ / 2)) ^ 2 :=
    pow_lt_pow_left₀ hN (by positivity) (by decide)
  have hpow : ((N : ℝ) ^ (δ / 2)) ^ 2 = (N : ℝ) ^ δ := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (δ / 2)) 2, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hpow] at hsq
  have hle : (200000000 : ℝ) * (bits N (2*N) d : ℝ) ^ 3 ≤
      ((200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3) ^ 2 := by
    have hcoeff : (200000000 : ℝ) ≤ (200000000 : ℝ) ^ 2 := by norm_num
    calc (200000000 : ℝ) * (bits N (2*N) d : ℝ) ^ 3
        ≤ (200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 6 := by gcongr
      _ ≤ (200000000 : ℝ) ^ 2 * (FixedMatch.bits N : ℝ) ^ 6 := by gcongr
      _ = ((200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3) ^ 2 := by ring
  exact lt_of_le_of_lt hle hsq

end OrderBudget
