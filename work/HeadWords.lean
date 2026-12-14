import OneLayer

/-!
Integer word-size bounds for the individual exponential masses, weighted summands,
and scaled head output of `OneLayer` / `FullHead.head`.
-/

noncomputable section
open Finset Grid
namespace HeadWords

variable {N L : ℕ} {R : ℝ}

private lemma abs_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.sub_one_lt_floor x
  have h3 := neg_abs_le x
  have h4 := le_abs_self x
  rw [abs_le]
  constructor <;> linarith

private lemma pow_384_eq (hR : R = (2:ℝ)^L) : R^384 = (((2:ℤ)^(384*L) : ℤ) : ℝ) := by
  rw [hR, ← pow_mul, mul_comm L 384]
  push_cast
  rfl

private lemma term_abs_le (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (t v : Fin N → ℝ) (hv : ∀ j, |v j| ≤ 4*R^2) (j : Fin N) :
    |(OneLayer.term R (t j) (v j) (∑ k, OneLayer.mass R (t k)) : ℝ)| ≤ R^196 := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  let e : Fin N → ℝ := fun k => q R (Real.exp (t k))
  have he_nonneg : ∀ k, 0 ≤ e k := fun k => q_nonneg hR4 (Real.exp_pos (t k)).le
  have hden : (((∑ k, OneLayer.mass R (t k) : ℤ) : ℝ) / R^192) = ∑ k, e k := by
    simp only [OneLayer.mass, Int.cast_sum, sum_div, e, q]
  have hsum_nonneg : 0 ≤ ∑ k, e k := sum_nonneg fun k _ => he_nonneg k
  have hle_sum : e j ≤ ∑ k, e k := single_le_sum (fun k _ => he_nonneg k) (mem_univ j)
  have hratio_nonneg : 0 ≤ e j / ∑ k, e k := div_nonneg (he_nonneg j) hsum_nonneg
  have hratio_le_one : e j / ∑ k, e k ≤ 1 := div_le_one_of_le₀ hle_sum hsum_nonneg
  have hq_nonneg : 0 ≤ q R (e j / ∑ k, e k) := q_nonneg hR4 hratio_nonneg
  have hq_le_one : q R (e j / ∑ k, e k) ≤ 1 := (q_le hR4 _).trans hratio_le_one
  have harg : |q R (e j / ∑ k, e k) * v j * R^192| ≤ 4 * R^194 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq_nonneg, abs_of_nonneg (by positivity : (0:ℝ) ≤ R^192)]
    calc q R (e j / ∑ k, e k) * |v j| * R^192
        ≤ 1 * (4 * R^2) * R^192 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hq_le_one (hv j) (abs_nonneg _) zero_le_one) (by positivity)
      _ = 4 * R^194 := by ring
  have hR194 : (1 : ℝ) ≤ R^194 := one_le_pow₀ hR1
  have hRsq : (16 : ℝ) ≤ R^2 := by nlinarith
  have hbound : 4 * R^194 + 1 ≤ R^196 := by
    calc 4 * R^194 + 1 ≤ 5 * R^194 := by linarith
      _ ≤ R^2 * R^194 := by nlinarith
      _ = R^196 := by ring
  unfold OneLayer.term
  rw [hden]
  exact (abs_floor_le _).trans ((add_le_add_right harg 1).trans hbound)

theorem mass (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) {t : ℝ} (ht : t ≤ 0) :
    |OneLayer.mass R t| ≤ (2:ℤ)^(384*L) := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR192_nonneg : (0 : ℝ) ≤ R^192 := by positivity
  have hexp_nonneg : 0 ≤ Real.exp t := (Real.exp_pos t).le
  have hexp_le : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
  have hm_nonneg : 0 ≤ OneLayer.mass R t :=
    Int.floor_nonneg.mpr (mul_nonneg hexp_nonneg hR192_nonneg)
  rw [abs_of_nonneg hm_nonneg]
  rw [← Int.cast_le (R := ℝ)]
  calc (OneLayer.mass R t : ℝ)
      ≤ Real.exp t * R^192 := Int.floor_le _
    _ ≤ 1 * R^192 := mul_le_mul_of_nonneg_right hexp_le hR192_nonneg
    _ = R^192 := one_mul _
    _ ≤ R^384 := pow_le_pow_right₀ hR1 (by norm_num)
    _ = (((2:ℤ)^(384*L) : ℤ) : ℝ) := pow_384_eq hR

theorem term (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (t v : Fin N → ℝ)
    (hv : ∀ j, |v j| ≤ 4*R^2) (j : Fin N) :
    |OneLayer.term R (t j) (v j) (∑ k, OneLayer.mass R (t k))| ≤ (2:ℤ)^(384*L) := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  rw [← Int.cast_le (R := ℝ), Int.cast_abs]
  exact (term_abs_le hL hR t v hv j).trans
    ((pow_le_pow_right₀ hR1 (by norm_num : 196 ≤ 384)).trans_eq (pow_384_eq hR))

theorem output (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hn : N ≤ 2^L)
    (t v : Fin N → ℝ) (hv : ∀ j, |v j| ≤ 4*R^2) :
    ∃ z : ℤ, |z| ≤ (2:ℤ)^(384*L) ∧ FullHead.head R t v = (z:ℝ)/R^192 := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  refine ⟨∑ j, OneLayer.term R (t j) (v j) (∑ k, OneLayer.mass R (t k)), ?_,
    OneLayer.head_eq R t v⟩
  rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_sum]
  have hN : (N : ℝ) ≤ R := by
    rw [hR]
    exact_mod_cast hn
  calc |∑ j : Fin N, (OneLayer.term R (t j) (v j) (∑ k, OneLayer.mass R (t k)) : ℝ)|
      ≤ ∑ j : Fin N, |(OneLayer.term R (t j) (v j) (∑ k, OneLayer.mass R (t k)) : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, R^196 := sum_le_sum fun j _ => term_abs_le hL hR t v hv j
    _ = (N : ℝ) * R^196 := by simp
    _ ≤ R * R^196 := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = R^197 := by ring
    _ ≤ R^384 := pow_le_pow_right₀ hR1 (by norm_num)
    _ = (((2:ℤ)^(384*L) : ℤ) : ℝ) := pow_384_eq hR

end HeadWords
