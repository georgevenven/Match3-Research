import RealHead
import ExactGather

noncomputable section
namespace MeanBound
open Finset Grid ExactGather

theorem error {N L : ℕ} (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ) (k : Fin N → ℕ)
    (active : Fin N → Bool) (ha : valid a k active) (v : Fin N → ℕ)
    (hv : ∀ j, v j ≤ 2^L) :
    let c := #(selected a k active);
    let y := RealHead.head ((2:ℝ)^L) (logits L a k active) (fun j => (v j:ℝ));
    |y - (∑ j ∈ selected a k active, (v j:ℝ)) / (c:ℝ)| < 1 / (4 * (2:ℝ)^L) := by
  let R : ℝ := (2 : ℝ) ^ L
  let S : Finset (Fin N) := selected a k active
  let c : ℕ := #S
  let e : Fin N → ℝ := fun j => Real.exp (logits L a k active j)
  let Z : ℝ := ∑ j : Fin N, e j
  let u : ℝ := (∑ j : Fin N, e j * (v j : ℝ)) / Z
  let μ : ℝ := (∑ j ∈ S, (v j : ℝ)) / (c : ℝ)
  change |q R u - μ| < 1 / (4 * R)
  have hR4 : (4 : ℝ) ≤ R := by
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hl
    norm_num at hpow
    exact hpow
  have hRpos : (0 : ℝ) < R := by linarith
  have hR192_pos : (0 : ℝ) < R ^ 192 := pow_pos hRpos 192
  have hc_pos : 0 < c := card_pos.mpr ha
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hc_rpos : (0 : ℝ) < (c : ℝ) := by linarith
  have he_nonneg : ∀ j : Fin N, 0 ≤ e j := fun j => (Real.exp_pos _).le
  have he_sel : ∀ j ∈ S, e j = 1 := by
    intro j hj
    have hmem : active j = false ∨ a = k j := (mem_filter.mp hj).2
    dsimp only [e, logits]
    rw [ExactGather.dot]
    rcases hmem with hact | hak
    · simp [hact]
    · cases hact : active j <;> simp [score, hak]
  have he_off : ∀ j, j ∉ S → e j ≤ 1 / R ^ 192 := by
    intro j hj
    have hnot : ¬ (active j = false ∨ a = k j) := by
      intro h
      exact hj (mem_filter.mpr ⟨mem_univ j, h⟩)
    push_neg at hnot
    have hact : active j = true := by
      cases h : active j
      · exact absurd h hnot.1
      · rfl
    have hne : a ≠ k j := hnot.2
    have hq0 : q R (e j) = 0 := by
      dsimp only [e, logits]
      rw [ExactGather.dot, hact]
      simpa [score, hne] using q_exp_indicator hl (rfl : R = (2 : ℝ) ^ L) a (k j)
    have herr := q_err hR4 (e j)
    rw [hq0, zero_sub, abs_neg, abs_of_nonneg (he_nonneg j)] at herr
    exact herr
  have hZ_ge : (1 : ℝ) ≤ Z := by
    have hsum_sel : ∑ j ∈ S, e j = (c : ℝ) := by
      calc ∑ j ∈ S, e j = ∑ _j ∈ S, (1 : ℝ) := sum_congr rfl fun j hj => he_sel j hj
        _ = (c : ℝ) := by simp [c]
    have hle : ∑ j ∈ S, e j ≤ Z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => he_nonneg j)
    linarith
  have hZpos : (0 : ℝ) < Z := by linarith
  have hμ_nonneg : 0 ≤ μ := by
    apply div_nonneg
    · exact sum_nonneg (fun j _ => Nat.cast_nonneg (v j))
    · exact hc_rpos.le
  have hμ_le : μ ≤ R := by
    dsimp only [μ]
    rw [div_le_iff₀ hc_rpos]
    calc ∑ j ∈ S, (v j : ℝ)
        ≤ ∑ _j ∈ S, R := sum_le_sum (fun j _ => by dsimp only [R]; exact_mod_cast hv j)
      _ = (c : ℝ) * R := by simp [c]
      _ = R * (c : ℝ) := mul_comm _ _
  have hsel_zero : ∑ j ∈ S, e j * ((v j : ℝ) - μ) = 0 := by
    calc ∑ j ∈ S, e j * ((v j : ℝ) - μ)
        = ∑ j ∈ S, ((v j : ℝ) - μ) := sum_congr rfl fun j hj => by rw [he_sel j hj, one_mul]
      _ = (∑ j ∈ S, (v j : ℝ)) - ∑ _j ∈ S, μ := by rw [sum_sub_distrib]
      _ = (∑ j ∈ S, (v j : ℝ)) - (c : ℝ) * μ := by simp [c]
      _ = 0 := by
          dsimp only [μ]
          rw [mul_div_cancel₀ _ hc_rpos.ne', sub_self]
  have hsum_eq :
      ∑ j : Fin N, e j * ((v j : ℝ) - μ) = ∑ j ∈ Sᶜ, e j * ((v j : ℝ) - μ) := by
    have hsplit := (sum_add_sum_compl S (fun j : Fin N => e j * ((v j : ℝ) - μ))).symm
    rw [hsel_zero, zero_add] at hsplit
    exact hsplit
  have hterm : ∀ j ∈ Sᶜ, |e j * ((v j : ℝ) - μ)| ≤ (1 / R ^ 192) * R := by
    intro j hj
    have hnot : j ∉ S := mem_compl.mp hj
    have hvj : (v j : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast hv j
    have hdiff : |(v j : ℝ) - μ| ≤ R := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (v j)]
    rw [abs_mul, abs_of_nonneg (he_nonneg j)]
    exact mul_le_mul (he_off j hnot) hdiff (abs_nonneg _) (by positivity)
  have hsum_bound : |∑ j : Fin N, e j * ((v j : ℝ) - μ)| ≤ R ^ 2 / R ^ 192 := by
    have hN : (N : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast hn
    rw [hsum_eq]
    calc |∑ j ∈ Sᶜ, e j * ((v j : ℝ) - μ)|
        ≤ ∑ j ∈ Sᶜ, |e j * ((v j : ℝ) - μ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Sᶜ, (1 / R ^ 192) * R := sum_le_sum hterm
      _ ≤ ∑ _j : Fin N, (1 / R ^ 192) * R :=
          sum_le_sum_of_subset_of_nonneg (subset_univ Sᶜ) (fun _ _ _ => by positivity)
      _ = (N : ℝ) * ((1 / R ^ 192) * R) := by simp
      _ ≤ R * ((1 / R ^ 192) * R) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = R ^ 2 / R ^ 192 := by ring
  have hu_diff : u - μ = (∑ j : Fin N, e j * ((v j : ℝ) - μ)) / Z := by
    have hsub :
        (∑ j : Fin N, e j * (v j : ℝ)) - Z * μ =
          ∑ j : Fin N, e j * ((v j : ℝ) - μ) := by
      simp only [Z, sum_mul, ← sum_sub_distrib, mul_sub]
    dsimp only [u]
    rw [div_sub' hZpos.ne', hsub]
  have hu_err : |u - μ| ≤ R ^ 2 / R ^ 192 := by
    rw [hu_diff, abs_div, abs_of_pos hZpos]
    calc |∑ j : Fin N, e j * ((v j : ℝ) - μ)| / Z
        ≤ |∑ j : Fin N, e j * ((v j : ℝ) - μ)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hZ_ge
      _ = |∑ j : Fin N, e j * ((v j : ℝ) - μ)| := div_one _
      _ ≤ R ^ 2 / R ^ 192 := hsum_bound
  have htri : |q R u - μ| ≤ |q R u - u| + |u - μ| := by
    have : q R u - μ = (q R u - u) + (u - μ) := by ring
    rw [this]
    exact abs_add_le _ _
  have hqerr : |q R u - u| ≤ 1 / R ^ 192 := q_err hR4 u
  have hR5_le : R ^ 5 ≤ R ^ 192 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4R_pos : (0 : ℝ) < 4 * R := by linarith
  have hsmall : (1 + R ^ 2) / R ^ 192 < 1 / (4 * R) := by
    rw [div_lt_div_iff₀ hR192_pos h4R_pos]
    have hR2 : (16 : ℝ) ≤ R ^ 2 := by nlinarith
    have hR3 : (64 : ℝ) ≤ R ^ 3 := by nlinarith
    have hR4' : (256 : ℝ) ≤ R ^ 4 := by nlinarith
    have h1 : 4 * R ≤ R ^ 2 := by nlinarith
    have h2 : 4 * R ^ 3 ≤ R ^ 4 := by nlinarith
    have h3 : 4 * R ^ 4 ≤ R ^ 5 := by nlinarith
    nlinarith
  have hadd : 1 / R ^ 192 + R ^ 2 / R ^ 192 = (1 + R ^ 2) / R ^ 192 := by ring
  linarith

end MeanBound
