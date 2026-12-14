import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ResizeCost
open Filter

def Subpower (w : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (w n : ℝ) < (n : ℝ) ^ δ

theorem resize {w g : ℕ → ℕ} {k : ℕ} (hw : Subpower w) (hk : 1 ≤ k)
    (hg : ∀ᶠ n : ℕ in atTop, n ≤ g n ∧ g n ≤ n ^ k) :
    Subpower (fun n => 9 * w (g n)) := by
  intro δ hδ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ε : ℝ := δ / (2 * (k : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hw ε hε)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hg
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((9 : ℝ) ^ (2 / δ))
  refine eventually_atTop.mpr ⟨max (max M N₁) (max 1 N₂), fun n hn => ?_⟩
  have hMn : M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hN₁n : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h1n : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hN₂n : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have ⟨hgn_lo, hgn_hi⟩ := hN₁ n hN₁n
  have hw_lt : (w (g n) : ℝ) < (g n : ℝ) ^ ε := hM (g n) (hMn.trans hgn_lo)
  have hgn_le : (g n : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hgn_hi
  have hpow_le : (g n : ℝ) ^ ε ≤ (n : ℝ) ^ (δ / 2) := by
    calc
      (g n : ℝ) ^ ε ≤ ((n : ℝ) ^ k) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hgn_le hε.le
      _ = ((n : ℝ) ^ (k : ℝ)) ^ ε := by rw [Real.rpow_natCast]
      _ = (n : ℝ) ^ ((k : ℝ) * ε) := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      _ = (n : ℝ) ^ (δ / 2) := by
        congr 1
        simp only [ε]
        field_simp
  have h9_le : (9 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    have h9n : (9 : ℝ) ^ (2 / δ) ≤ (n : ℝ) :=
      le_trans hN₂.le (by exact_mod_cast hN₂n)
    calc
      (9 : ℝ) = (9 : ℝ) ^ ((2 / δ) * (δ / 2)) := by
        have h1 : (2 / δ) * (δ / 2) = 1 := by field_simp
        rw [h1, Real.rpow_one]
      _ = ((9 : ℝ) ^ (2 / δ)) ^ (δ / 2) := by
        rw [Real.rpow_mul (by norm_num)]
      _ ≤ (n : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow (by positivity) h9n (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw_bound : (w (g n) : ℝ) < (n : ℝ) ^ (δ / 2) := hw_lt.trans_le hpow_le
  push_cast
  calc
    (9 : ℝ) * (w (g n) : ℝ) < (9 : ℝ) * (n : ℝ) ^ (δ / 2) :=
      mul_lt_mul_of_pos_left hw_bound (by norm_num)
    _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right h9_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (δ / 2 + δ / 2) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ δ := by rw [add_halves]

theorem quartic {w : ℕ → ℕ} (hw : Subpower w) :
    Subpower (fun n => 9 * w (n * (9 * n ^ 3))) := by
  refine resize hw (k := 5) (by decide) ?_
  refine eventually_atTop.mpr ⟨9, fun n hn => ⟨?_, ?_⟩⟩
  · have h1 : 1 ≤ 9 * n ^ 3 := by
      have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
      omega
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * (9 * n ^ 3) := Nat.mul_le_mul_left n h1
  · calc
      n * (9 * n ^ 3) = 9 * n ^ 4 := by ring
      _ ≤ n * n ^ 4 := Nat.mul_le_mul_right (n ^ 4) hn
      _ = n ^ 5 := by ring

end ResizeCost
