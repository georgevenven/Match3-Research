import SoftmaxSums

/-!
# Real-Coordinate Perturbation Bound for Softmax Unnormalized Sum Recovery

Elementary perturbation estimate for recovering `SoftmaxSums.unnormSum g t v`
from rounded exponentials `e`, rounded normalized probabilities `p`, rounded
reference weight `a`, rounded value readout `r`, and reconstructed coordinate `y`.
-/

namespace Coord

open Finset

private lemma pow_le_pow_of_ge_one {R : ℝ} (hR1 : 1 ≤ R) {m n : ℕ} (h : m ≤ n) :
    R ^ m ≤ R ^ n :=
  pow_le_pow_right₀ hR1 h

private lemma poly_p {R : ℝ} (hR : 4 ≤ R) : 1 + R ^ 3 + R ^ 4 ≤ R ^ 5 := by
  have hR1 : 1 ≤ R := by linarith
  have h1 : (1 : ℝ) ≤ R ^ 4 := by
    simpa using pow_le_pow_of_ge_one hR1 (show 0 ≤ 4 by omega)
  have h3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_of_ge_one hR1 (show 3 ≤ 4 by omega)
  have h45 : 3 * R ^ 4 ≤ R ^ 5 := by
    calc
      3 * R ^ 4 ≤ R * R ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = R ^ 5 := by ring
  linarith

private lemma poly_a {R : ℝ} (hR : 4 ≤ R) : R + R ^ 5 ≤ R ^ 6 := by
  have hR1 : 1 ≤ R := by linarith
  have h15 : R ≤ R ^ 5 := by
    simpa using pow_le_pow_of_ge_one hR1 (show 1 ≤ 5 by omega)
  have h56 : 2 * R ^ 5 ≤ R ^ 6 := by
    calc
      2 * R ^ 5 ≤ R * R ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = R ^ 6 := by ring
  linarith

private lemma poly_r {R : ℝ} (hR : 4 ≤ R) : R + 4 * R ^ 8 ≤ R ^ 10 := by
  have hR1 : 1 ≤ R := by linarith
  have h18 : R ≤ R ^ 8 := by
    simpa using pow_le_pow_of_ge_one hR1 (show 1 ≤ 8 by omega)
  have h5 : (5 : ℝ) ≤ R ^ 2 := by nlinarith
  have h810 : 5 * R ^ 8 ≤ R ^ 10 := by
    calc
      5 * R ^ 8 ≤ R ^ 2 * R ^ 8 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = R ^ 10 := by ring
  linarith

private lemma poly_eps {R : ℝ} (hR : 4 ≤ R) : R ^ 6 * (1 / R ^ 192) ≤ (1 : ℝ) / 6 := by
  have hRpos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  rw [mul_one_div, div_le_div_iff₀ (pow_pos hRpos 192) (by norm_num : (0 : ℝ) < 6)]
  have h6 : (6 : ℝ) ≤ R ^ 2 := by nlinarith
  have h8 : R ^ 8 ≤ R ^ 192 := pow_le_pow_of_ge_one hR1 (show 8 ≤ 192 by omega)
  calc
    R ^ 6 * 6 ≤ R ^ 6 * R ^ 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = R ^ 8 := by ring
    _ ≤ R ^ 192 := h8
    _ = 1 * R ^ 192 := (one_mul _).symm

private lemma poly_final {R : ℝ} (hR : 4 ≤ R) : 1 + 6 * R ^ 11 + 24 * R ^ 9 ≤ R ^ 13 := by
  have hR1 : 1 ≤ R := by linarith
  have h1 : (1 : ℝ) ≤ R ^ 11 := by
    simpa using pow_le_pow_of_ge_one hR1 (show 0 ≤ 11 by omega)
  have h24' : (24 : ℝ) ≤ 2 * R ^ 2 := by nlinarith
  have h24 : 24 * R ^ 9 ≤ 2 * R ^ 11 := by
    calc
      24 * R ^ 9 ≤ (2 * R ^ 2) * R ^ 9 := mul_le_mul_of_nonneg_right h24' (by positivity)
      _ = 2 * R ^ 11 := by ring
  have h9' : (9 : ℝ) ≤ R ^ 2 := by nlinarith
  have h9 : 9 * R ^ 11 ≤ R ^ 13 := by
    calc
      9 * R ^ 11 ≤ R ^ 2 * R ^ 11 := mul_le_mul_of_nonneg_right h9' (by positivity)
      _ = R ^ 13 := by ring
  linarith

/-- Real scalar error bound for reconstructing `SoftmaxSums.unnormSum g t v`
from approximate exponentials `e`, normalized probabilities `p`, reference weight `a`,
weighted sum `r`, and ratio `y ≈ b * r / a`. -/
theorem bound {ι : Type*} {g : Finset ι} {R b : ℝ}
    {t v e p : ι → ℝ} {a r y : ℝ}
    (hR : 4 ≤ R)
    (hb : 1 ≤ b)
    (hN : (g.card : ℝ) + b ≤ R)
    (hfrac : ((g.card : ℝ) + b) / 3 ≤ b)
    (ht : ∀ j ∈ g, t j ≤ 0)
    (hv : ∀ j ∈ g, |v j| ≤ 4 * R ^ 2)
    (he0 : ∀ j ∈ g, 0 ≤ e j)
    (he : ∀ j ∈ g, |e j - Real.exp (t j)| ≤ R ^ 3 / R ^ 192)
    (hp : ∀ j ∈ g, |p j - e j / (b + ∑ j ∈ g, e j)| ≤ 1 / R ^ 192)
    (ha : |a - b / (b + ∑ j ∈ g, e j)| ≤ b / R ^ 192)
    (hr : |r - ∑ j ∈ g, p j * v j| ≤ (g.card : ℝ) / R ^ 192)
    (hy : |y - b * r / a| ≤ 1 / R ^ 192) :
    |y - SoftmaxSums.unnormSum g t v| ≤ R ^ 13 / R ^ 192 := by
  set u : ℝ := 1 / R ^ 192
  set D : ℝ := b + ∑ j ∈ g, e j
  set Z : ℝ := SoftmaxSums.partitionFn g t b
  have hRpos : 0 < R := by linarith only [hR]
  have hu_nonneg : 0 ≤ u := by positivity
  have hb_pos : 0 < b := by linarith only [hb]
  have hg_nonneg : (0 : ℝ) ≤ (g.card : ℝ) := Nat.cast_nonneg _
  have hb_le : b ≤ R := by linarith only [hN, hg_nonneg]
  have hg_le : (g.card : ℝ) ≤ R := by linarith only [hN, hb]
  have hD_ge : 1 ≤ D := by
    have hsum_nonneg : 0 ≤ ∑ j ∈ g, e j := Finset.sum_nonneg he0
    dsimp [D]
    linarith only [hb, hsum_nonneg]
  have hD_pos : 0 < D := by linarith only [hD_ge]
  have hZ_ge : 1 ≤ Z := le_trans hb (SoftmaxSums.partitionFn_ge_ref g t b)
  have hZ_pos : 0 < Z := by linarith only [hZ_ge]
  have hDZ_ge : 1 ≤ D * Z := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ D * Z := mul_le_mul hD_ge hZ_ge (by norm_num) (le_of_lt hD_pos)
  have hDZ_pos : 0 < D * Z := mul_pos hD_pos hZ_pos
  -- Step 1: |D - Z| ≤ R ^ 4 * u
  have hDZ : |D - Z| ≤ R ^ 4 * u := by
    have hsub : D - Z = ∑ j ∈ g, (e j - Real.exp (t j)) := by
      dsimp [D, Z]
      unfold SoftmaxSums.partitionFn SoftmaxSums.activeWeight
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsub]
    calc
      |∑ j ∈ g, (e j - Real.exp (t j))|
          ≤ ∑ j ∈ g, |e j - Real.exp (t j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ g, (R ^ 3 * u) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simpa [u, div_eq_mul_inv] using he j hj
      _ = (g.card : ℝ) * (R ^ 3 * u) := by simp
      _ ≤ R * (R ^ 3 * u) := mul_le_mul_of_nonneg_right hg_le (by positivity)
      _ = R ^ 4 * u := by ring
  -- Step 2: |p j - exp (t j) / Z| ≤ R ^ 5 * u for j ∈ g
  have hpZ : ∀ j ∈ g, |p j - Real.exp (t j) / Z| ≤ R ^ 5 * u := by
    intro j hj
    have hexp_pos : 0 < Real.exp (t j) := Real.exp_pos (t j)
    have hexp_le : Real.exp (t j) ≤ 1 := Real.exp_le_one_iff.mpr (ht j hj)
    have hdiff :
        e j / D - Real.exp (t j) / Z =
          (e j - Real.exp (t j)) / D + Real.exp (t j) * (Z - D) / (D * Z) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hZ_pos]
      ring
    have hterm1 : |(e j - Real.exp (t j)) / D| ≤ R ^ 3 * u := by
      rw [abs_div, abs_of_pos hD_pos]
      calc
        |e j - Real.exp (t j)| / D
            ≤ |e j - Real.exp (t j)| := div_le_self (abs_nonneg _) hD_ge
        _ ≤ R ^ 3 * u := by simpa [u, div_eq_mul_inv] using he j hj
    have hterm2 : |Real.exp (t j) * (Z - D) / (D * Z)| ≤ R ^ 4 * u := by
      rw [abs_div, abs_mul, abs_of_pos hexp_pos, abs_of_pos hDZ_pos, abs_sub_comm]
      calc
        Real.exp (t j) * |D - Z| / (D * Z)
            ≤ Real.exp (t j) * |D - Z| := div_le_self (by positivity) hDZ_ge
        _ ≤ 1 * |D - Z| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = |D - Z| := one_mul _
        _ ≤ R ^ 4 * u := hDZ
    calc
      |p j - Real.exp (t j) / Z|
          ≤ |p j - e j / D| + |e j / D - Real.exp (t j) / Z| := abs_sub_le _ _ _
      _ ≤ u + (|(e j - Real.exp (t j)) / D| + |Real.exp (t j) * (Z - D) / (D * Z)|) := by
          refine add_le_add (hp j hj) ?_
          rw [hdiff]
          exact abs_add_le _ _
      _ ≤ u + (R ^ 3 * u + R ^ 4 * u) := add_le_add_left (add_le_add hterm1 hterm2) u
      _ = (1 + R ^ 3 + R ^ 4) * u := by ring
      _ ≤ R ^ 5 * u := mul_le_mul_of_nonneg_right (poly_p hR) hu_nonneg
  -- Step 3: |a - b / Z| ≤ R ^ 6 * u
  have haZ : |a - SoftmaxSums.softmaxRef g t b| ≤ R ^ 6 * u := by
    have href : SoftmaxSums.softmaxRef g t b = b / Z := rfl
    rw [href]
    have hdiff : b / D - b / Z = b * (Z - D) / (D * Z) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hZ_pos]
    have hterm1 : |a - b / D| ≤ R * u := by
      calc
        |a - b / D| ≤ b * u := by simpa [u, div_eq_mul_inv] using ha
        _ ≤ R * u := mul_le_mul_of_nonneg_right hb_le hu_nonneg
    have hterm2 : |b / D - b / Z| ≤ R ^ 5 * u := by
      rw [hdiff, abs_div, abs_mul, abs_of_pos hb_pos, abs_of_pos hDZ_pos, abs_sub_comm]
      calc
        b * |D - Z| / (D * Z)
            ≤ b * |D - Z| := div_le_self (by positivity) hDZ_ge
        _ ≤ R * (R ^ 4 * u) := mul_le_mul hb_le hDZ (abs_nonneg _) (le_of_lt hRpos)
        _ = R ^ 5 * u := by ring
    calc
      |a - b / Z|
          ≤ |a - b / D| + |b / D - b / Z| := abs_sub_le _ _ _
      _ ≤ R * u + R ^ 5 * u := add_le_add hterm1 hterm2
      _ = (R + R ^ 5) * u := by ring
      _ ≤ R ^ 6 * u := mul_le_mul_of_nonneg_right (poly_a hR) hu_nonneg
  -- Step 4: |r - unnormSum / Z| ≤ R ^ 10 * u
  have hrZ : |r - SoftmaxSums.softmaxValue g t v b| ≤ R ^ 10 * u := by
    have hval : SoftmaxSums.softmaxValue g t v b = ∑ j ∈ g, (Real.exp (t j) / Z) * v j := by
      unfold SoftmaxSums.softmaxValue SoftmaxSums.unnormSum
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hval]
    have hterm1 : |r - ∑ j ∈ g, p j * v j| ≤ R * u := by
      calc
        |r - ∑ j ∈ g, p j * v j|
            ≤ (g.card : ℝ) * u := by simpa [u, div_eq_mul_inv] using hr
        _ ≤ R * u := mul_le_mul_of_nonneg_right hg_le hu_nonneg
    have hterm2 :
        |(∑ j ∈ g, p j * v j) - ∑ j ∈ g, (Real.exp (t j) / Z) * v j| ≤ 4 * R ^ 8 * u := by
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ j ∈ g, (p j * v j - (Real.exp (t j) / Z) * v j)|
            ≤ ∑ j ∈ g, |p j * v j - (Real.exp (t j) / Z) * v j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ g, (R ^ 5 * u) * (4 * R ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [← sub_mul, abs_mul]
            exact mul_le_mul (hpZ j hj) (hv j hj) (abs_nonneg _) (by positivity)
        _ = (g.card : ℝ) * ((R ^ 5 * u) * (4 * R ^ 2)) := by simp
        _ ≤ R * ((R ^ 5 * u) * (4 * R ^ 2)) :=
            mul_le_mul_of_nonneg_right hg_le (by positivity)
        _ = 4 * R ^ 8 * u := by ring
    calc
      |r - ∑ j ∈ g, (Real.exp (t j) / Z) * v j|
          ≤ |r - ∑ j ∈ g, p j * v j| +
            |(∑ j ∈ g, p j * v j) - ∑ j ∈ g, (Real.exp (t j) / Z) * v j| := abs_sub_le _ _ _
      _ ≤ R * u + 4 * R ^ 8 * u := add_le_add hterm1 hterm2
      _ = (R + 4 * R ^ 8) * u := by ring
      _ ≤ R ^ 10 * u := mul_le_mul_of_nonneg_right (poly_r hR) hu_nonneg
  -- Step 5: Bound |unnormSum g t v| and apply SoftmaxSums.ratio_stability_six
  have hunnorm_le : |SoftmaxSums.unnormSum g t v| ≤ 4 * R ^ 3 := by
    unfold SoftmaxSums.unnormSum
    calc
      |∑ j ∈ g, Real.exp (t j) * v j|
          ≤ ∑ j ∈ g, |Real.exp (t j) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ g, (4 * R ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos (t j))]
          have hexp_le : Real.exp (t j) ≤ 1 := Real.exp_le_one_iff.mpr (ht j hj)
          calc
            Real.exp (t j) * |v j|
                ≤ 1 * (4 * R ^ 2) :=
                  mul_le_mul hexp_le (hv j hj) (abs_nonneg _) (by positivity)
            _ = 4 * R ^ 2 := one_mul _
      _ = (g.card : ℝ) * (4 * R ^ 2) := by simp
      _ ≤ R * (4 * R ^ 2) := mul_le_mul_of_nonneg_right hg_le (by positivity)
      _ = 4 * R ^ 3 := by ring
  have h_ref_lb : (1 : ℝ) / 3 ≤ SoftmaxSums.softmaxRef g t b :=
    SoftmaxSums.one_third_le_softmaxRef hb_pos ht rfl hfrac
  have hrec :
      b * SoftmaxSums.softmaxValue g t v b / SoftmaxSums.softmaxRef g t b =
        SoftmaxSums.unnormSum g t v :=
    SoftmaxSums.recover_unnormSum hb_pos
  have hstab :
      |b * r / a - SoftmaxSums.unnormSum g t v| ≤
        6 * (b * (R ^ 10 * u) + |SoftmaxSums.unnormSum g t v| * (R ^ 6 * u)) := by
    simpa [hrec] using
      SoftmaxSums.ratio_stability_six (le_of_lt hb_pos) h_ref_lb hrZ haZ (poly_eps hR)
  have hratio : |b * r / a - SoftmaxSums.unnormSum g t v| ≤ (6 * R ^ 11 + 24 * R ^ 9) * u := by
    have h1 : b * (R ^ 10 * u) ≤ R ^ 11 * u := by
      calc
        b * (R ^ 10 * u) ≤ R * (R ^ 10 * u) := mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ = R ^ 11 * u := by ring
    have h2 : |SoftmaxSums.unnormSum g t v| * (R ^ 6 * u) ≤ 4 * R ^ 9 * u := by
      calc
        |SoftmaxSums.unnormSum g t v| * (R ^ 6 * u)
            ≤ (4 * R ^ 3) * (R ^ 6 * u) := mul_le_mul_of_nonneg_right hunnorm_le (by positivity)
        _ = 4 * R ^ 9 * u := by ring
    linarith only [hstab, h1, h2]
  -- Step 6: Combine with |y - b * r / a| ≤ u
  calc
    |y - SoftmaxSums.unnormSum g t v|
        ≤ |y - b * r / a| + |b * r / a - SoftmaxSums.unnormSum g t v| := abs_sub_le _ _ _
    _ ≤ u + (6 * R ^ 11 + 24 * R ^ 9) * u := add_le_add hy hratio
    _ = (1 + 6 * R ^ 11 + 24 * R ^ 9) * u := by ring
    _ ≤ R ^ 13 * u := mul_le_mul_of_nonneg_right (poly_final hR) hu_nonneg
    _ = R ^ 13 / R ^ 192 := by dsimp [u]; ring

end Coord
