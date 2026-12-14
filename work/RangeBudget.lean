import Network

/-!
Finite-range and bit-width budget bounds for the quantized weight sum,
arbitrary partial sums, and wide fixed-point scaled numerators.
-/
noncomputable section
open Finset Grid FixedHeads PhaseKernel
namespace RangeBudget

/-- Total `ℓ¹` budget for the quantized kernel weights on `0 .. 48 * L`. -/
theorem qc_weight_budget {L : ℕ} {R : ℝ} (hL : 2 ≤ L) (hR : R = (2 : ℝ) ^ L) :
    ∑ h ∈ range (48 * L + 1), ‖qc R (weight L h)‖ ≤ R ^ 130 := by
  have hr : (4 : ℝ) ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hcard : ((48 * L + 1 : ℕ) : ℝ) ≤ R ^ 5 := hR.symm ▸ HeadError.card_le_pow_five hL
  have hpow : (2 : ℝ) ^ (128 * L + 1) = 2 * R ^ 128 := by
    rw [hR, pow_succ, ← pow_mul, mul_comm L 128, mul_comm]
  have hsum :
      ∑ h ∈ range (48 * L + 1), ‖qc R (weight L h)‖ ≤
        (∑ h ∈ range (48 * L + 1), ‖weight L h‖) + ((48 * L + 1 : ℕ) : ℝ) * (2 / R ^ 192) := by
    calc ∑ h ∈ range (48 * L + 1), ‖qc R (weight L h)‖
        ≤ ∑ h ∈ range (48 * L + 1), (‖weight L h‖ + 2 / R ^ 192) := by
          refine sum_le_sum fun h _ => ?_
          have htri : ‖qc R (weight L h)‖ ≤ ‖weight L h‖ + ‖qc R (weight L h) - weight L h‖ := by
            simpa [add_sub_cancel] using norm_add_le (weight L h) (qc R (weight L h) - weight L h)
          exact htri.trans (add_le_add_left (qc_err hr _) _)
      _ = (∑ h ∈ range (48 * L + 1), ‖weight L h‖) + ((48 * L + 1 : ℕ) : ℝ) * (2 / R ^ 192) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h1 : ∑ h ∈ range (48 * L + 1), ‖weight L h‖ ≤ 2 * R ^ 128 := by
    rw [← hpow]
    exact weight_budget L
  have h2 : ((48 * L + 1 : ℕ) : ℝ) * (2 / R ^ 192) ≤ 2 * R ^ 128 := by
    have hR187 : (1 : ℝ) ≤ R ^ 187 := one_le_pow₀ hR1
    have hR128 : (1 : ℝ) ≤ R ^ 128 := one_le_pow₀ hR1
    calc ((48 * L + 1 : ℕ) : ℝ) * (2 / R ^ 192)
        ≤ R ^ 5 * (2 / R ^ 192) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 / R ^ 187 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR187
      _ = 2 := by norm_num
      _ ≤ 2 * R ^ 128 := by linarith
  have hR2 : (4 : ℝ) ≤ R ^ 2 := by nlinarith
  calc ∑ h ∈ range (48 * L + 1), ‖qc R (weight L h)‖
      ≤ 2 * R ^ 128 + 2 * R ^ 128 := hsum.trans (add_le_add h1 h2)
    _ = 4 * R ^ 128 := by ring
    _ ≤ R ^ 2 * R ^ 128 := mul_le_mul_of_nonneg_right hR2 (by positivity)
    _ = R ^ 130 := by ring

/-- Any partial sum of `qc R (weight L h) * u h` over a subset of `range (48 * L + 1)`
is bounded by `R ^ 136` whenever `‖u h‖ ≤ R ^ 6` on the range. -/
theorem partial_sum_bound {L : ℕ} {R : ℝ} (hL : 2 ≤ L) (hR : R = (2 : ℝ) ^ L)
    (u : ℕ → ℂ) (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 6)
    (s : Finset ℕ) (hs : s ⊆ range (48 * L + 1)) :
    ‖∑ h ∈ s, qc R (weight L h) * u h‖ ≤ R ^ 136 := by
  have hRpos : (0 : ℝ) < R := by
    have := hR.symm ▸ HeadError.four_le_two_pow hL
    linarith
  calc ‖∑ h ∈ s, qc R (weight L h) * u h‖
      ≤ ∑ h ∈ s, ‖qc R (weight L h) * u h‖ := norm_sum_le _ _
    _ = ∑ h ∈ s, ‖qc R (weight L h)‖ * ‖u h‖ := by simp only [norm_mul]
    _ ≤ ∑ h ∈ s, ‖qc R (weight L h)‖ * R ^ 6 :=
        sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hu h (hs hh)) (norm_nonneg _)
    _ = (∑ h ∈ s, ‖qc R (weight L h)‖) * R ^ 6 := (sum_mul _ _ _).symm
    _ ≤ (∑ h ∈ range (48 * L + 1), ‖qc R (weight L h)‖) * R ^ 6 :=
        mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => norm_nonneg _) (by positivity)
    _ ≤ R ^ 130 * R ^ 6 :=
        mul_le_mul_of_nonneg_right (qc_weight_budget hL hR) (by positivity)
    _ = R ^ 136 := by ring

/-- Wide intermediate fixed-point scaled numerators (products of two `R ^ (-192)` grid values
and their partial sums) fit strictly within `R ^ 600 = 2 ^ (600 * L)`. -/
theorem scaled_numerator_lt {L : ℕ} {R : ℝ} (hL : 2 ≤ L) (hR : R = (2 : ℝ) ^ L) :
    (R ^ 136) * (R ^ 192) ^ 2 < R ^ 600 := by
  have hR1 : (1 : ℝ) < R := by
    have := hR.symm ▸ HeadError.four_le_two_pow hL
    linarith
  calc (R ^ 136) * (R ^ 192) ^ 2
      = R ^ 520 := by ring
    _ < R ^ 600 := pow_lt_pow_right₀ hR1 (by norm_num)

/-- Every approximate moment produced by `FixedHeads.approxMoment` meets the `R ^ 6` bound. -/
theorem approxMoment_bound {N M L : ℕ} {R : ℝ} [NeZero M] (g : Balanced.Groups N)
    (hL : 2 ≤ L) (hR : R = (2 : ℝ) ^ L) (hn : N ≤ 2 ^ L) (hm : M ≤ 2 ^ L)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4 * R ^ 2) (h : ℕ) :
    ‖approxMoment g R L a b v h‖ ≤ R ^ 6 := by
  have hr : (4 : ℝ) ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hn' : (N : ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have hmom : ‖Transforms.moment L a b v h‖ ≤ R ^ 5 := by
    have hb := Transforms.moment_bound (L := L) a b v (4 * R ^ 2) hv h
    rw [Fintype.card_fin] at hb
    calc ‖Transforms.moment L a b v h‖
        ≤ (N : ℝ) * (4 * R ^ 2) := hb
      _ ≤ R * (4 * R ^ 2) := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = 4 * R ^ 3 := by ring
      _ ≤ R ^ 2 * R ^ 3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = R ^ 5 := by ring
  have herr := moment_err g hL hR hn hm a b v hv h
  have htri : ‖approxMoment g R L a b v h‖ ≤
      ‖approxMoment g R L a b v h - Transforms.moment L a b v h‖ +
      ‖Transforms.moment L a b v h‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (approxMoment g R L a b v h - Transforms.moment L a b v h)
        (Transforms.moment L a b v h)
  have hinv : 1 / R ^ 170 ≤ R ^ 5 := by
    have hR170 : (1 : ℝ) ≤ R ^ 170 := one_le_pow₀ hR1
    have hR5 : (1 : ℝ) ≤ R ^ 5 := one_le_pow₀ hR1
    calc 1 / R ^ 170
        ≤ 1 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR170
      _ = 1 := by norm_num
      _ ≤ R ^ 5 := hR5
  calc ‖approxMoment g R L a b v h‖
      ≤ 1 / R ^ 170 + R ^ 5 := htri.trans (add_le_add herr hmom)
    _ ≤ R ^ 5 + R ^ 5 := add_le_add_right hinv _
    _ = 2 * R ^ 5 := by ring
    _ ≤ R * R ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = R ^ 6 := by ring

/-- Partial-sum bound directly for the quantized bank sum of `approxMoment`. -/
theorem approxMoment_partial_sum_bound {N M L : ℕ} {R : ℝ} [NeZero M] (g : Balanced.Groups N)
    (hL : 2 ≤ L) (hR : R = (2 : ℝ) ^ L) (hn : N ≤ 2 ^ L) (hm : M ≤ 2 ^ L)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4 * R ^ 2) (s : Finset ℕ) (hs : s ⊆ range (48 * L + 1)) :
    ‖∑ h ∈ s, qc R (weight L h) * approxMoment g R L a b v h‖ ≤ R ^ 136 :=
  partial_sum_bound hL hR (approxMoment g R L a b v)
    (fun h _ => approxMoment_bound g hL hR hn hm a b v hv h) s hs

/-- Scaled-numerator bound directly for any partial sum of the quantized bank sum. -/
theorem approxMoment_scaled_numerator_lt {N M L : ℕ} {R : ℝ} [NeZero M] (g : Balanced.Groups N)
    (hL : 2 ≤ L) (hR : R = (2 : ℝ) ^ L) (hn : N ≤ 2 ^ L) (hm : M ≤ 2 ^ L)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4 * R ^ 2) (s : Finset ℕ) (hs : s ⊆ range (48 * L + 1)) :
    ‖∑ h ∈ s, qc R (weight L h) * approxMoment g R L a b v h‖ * (R ^ 192) ^ 2 < R ^ 600 := by
  have hsum := approxMoment_partial_sum_bound g hL hR hn hm a b v hv s hs
  have hlt := scaled_numerator_lt hL hR
  exact (mul_le_mul_of_nonneg_right hsum (sq_nonneg _)).trans_lt hlt

end RangeBudget
