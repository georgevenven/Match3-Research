import ExactGather

/-!
An ordinary grid-softmax head over unmasked integer values approximates the mean
of selected rows to within `1 / (4 * 2^L)`.
-/
noncomputable section
namespace FixedMean
open Finset Grid ExactGather

theorem error {N L : ℕ} (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ) (k : Fin N → ℕ)
    (active : Fin N → Bool) (ha : valid a k active) (v : Fin N → ℕ)
    (hv : ∀ j, v j ≤ 2^L) :
    let c := #(selected a k active)
    let y := FullHead.head ((2:ℝ)^L) (logits L a k active) (fun j => (v j:ℝ))
    |y - (∑ j ∈ selected a k active, (v j:ℝ)) / (c:ℝ)| < 1 / (4 * (2:ℝ)^L) := by
  intro c y
  let R : ℝ := (2:ℝ)^L
  let S := selected a k active
  let V : ℝ := ∑ j ∈ S, (v j : ℝ)
  have hR4 : (4:ℝ) ≤ R := by
    have h4 : 2^2 ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hl
    change (4:ℝ) ≤ (2:ℝ)^L
    exact_mod_cast h4
  have hRpos : 0 < R := by linarith
  have hc_pos : (0:ℝ) < (c:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hy : y = weight L c * V := by
    change ExactGather.read L a k active (fun j => (v j : ℝ)) = weight L c * V
    rw [ExactGather.head hl]
    calc ∑ j ∈ S, q R (weight L c * (v j : ℝ))
        = ∑ j ∈ S, weight L c * (v j : ℝ) :=
            sum_congr rfl fun j _ => grid_mul hRpos (1 / (c : ℝ)) (v j)
      _ = weight L c * V := by rw [← mul_sum]
  have hdiff : y - V / (c:ℝ) = (weight L c - 1 / (c:ℝ)) * V := by
    rw [hy]
    field_simp [hc_pos.ne']
  have hV_nonneg : 0 ≤ V := sum_nonneg fun j _ => Nat.cast_nonneg _
  have hV_le : V ≤ R ^ 2 := by
    have hcard : (c : ℝ) ≤ R := by
      have h1 : c ≤ N := (card_le_univ S).trans_eq (Fintype.card_fin N)
      have h2 : c ≤ 2 ^ L := h1.trans hn
      dsimp only [R]
      exact_mod_cast h2
    calc V = ∑ j ∈ S, (v j : ℝ) := rfl
      _ ≤ ∑ _j ∈ S, R := sum_le_sum fun j _ => by dsimp only [R]; exact_mod_cast hv j
      _ = (c : ℝ) * R := by rw [sum_const, nsmul_eq_mul]
      _ ≤ R * R := mul_le_mul_of_nonneg_right hcard hRpos.le
      _ = R ^ 2 := by ring
  have herr : |weight L c - 1 / (c:ℝ)| ≤ 1 / R ^ 192 := q_err hR4 (1 / (c:ℝ))
  have habs : |y - V / (c:ℝ)| ≤ R ^ 2 / R ^ 192 := by
    rw [hdiff, abs_mul, abs_of_nonneg hV_nonneg]
    calc |weight L c - 1 / (c:ℝ)| * V
        ≤ (1 / R ^ 192) * R ^ 2 := mul_le_mul herr hV_le hV_nonneg (by positivity)
      _ = R ^ 2 / R ^ 192 := by ring
  have hlt : R ^ 2 / R ^ 192 < 1 / (4 * R) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : R ^ 2 * (4 * R) ≤ R ^ 4 := by
      have hR3 : 0 ≤ R ^ 3 := by positivity
      have : 4 * R ^ 3 ≤ R * R ^ 3 := mul_le_mul_of_nonneg_right hR4 hR3
      linarith
    have h2 : R ^ 4 < R ^ 192 := pow_lt_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans_lt h2
  exact habs.trans_lt hlt

end FixedMean
