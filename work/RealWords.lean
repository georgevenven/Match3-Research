import RealHead
import HeadWords

/-!
Finite output alphabet bound for `RealHead.head` with arbitrary real logits
and bounded values.
-/

noncomputable section
open Finset

namespace RealWords

private lemma mean_abs_le {N : ℕ} [NeZero N] {M : ℝ}
    (t v : Fin N → ℝ) (hv : ∀ j, |v j| ≤ M) :
    |(∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)| ≤ M := by
  have hZ : 0 < ∑ j : Fin N, Real.exp (t j) :=
    sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∑ j : Fin N, Real.exp (t j) * v j|
      ≤ ∑ j : Fin N, |Real.exp (t j) * v j| := abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, Real.exp (t j) * |v j| := by
        refine sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ ∑ j : Fin N, Real.exp (t j) * M :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (Real.exp_pos _).le
    _ = M * ∑ j : Fin N, Real.exp (t j) := by
        rw [← sum_mul, mul_comm]

private lemma abs_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.sub_one_lt_floor x
  have h3 := neg_abs_le x
  have h4 := le_abs_self x
  rw [abs_le]
  constructor <;> linarith

private lemma tick_abs_le {N L : ℕ} [NeZero N] (hL : 2 ≤ L)
    (t v : Fin N → ℝ) (hv : ∀ j, |v j| ≤ 4 * ((2 : ℝ) ^ L) ^ 2) :
    |⌊((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)) * ((2 : ℝ) ^ L) ^ 192⌋| ≤
      (2 : ℤ) ^ (384 * L) := by
  let R : ℝ := (2 : ℝ) ^ L
  have hR4 : (4 : ℝ) ≤ R := HeadError.four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hmean : |(∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)| ≤ 4 * R ^ 2 :=
    mean_abs_le t v hv
  have hR194 : (1 : ℝ) ≤ R ^ 194 := one_le_pow₀ hR1
  have hRsq : (16 : ℝ) ≤ R ^ 2 := by nlinarith
  have hpow : R ^ 384 = (((2 : ℤ) ^ (384 * L) : ℤ) : ℝ) := by
    dsimp [R]
    rw [← pow_mul, mul_comm L 384]
    push_cast
    rfl
  rw [← Int.cast_le (R := ℝ), Int.cast_abs]
  calc |(⌊((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)) * R ^ 192⌋ : ℝ)|
      ≤ |((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)) * R ^ 192| + 1 :=
        abs_floor_le _
    _ = |(∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)| * R ^ 192 + 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ R ^ 192)]
    _ ≤ (4 * R ^ 2) * R ^ 192 + 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_right hmean (by positivity)) 1
    _ = 4 * R ^ 194 + 1 := by ring
    _ ≤ 5 * R ^ 194 := by linarith
    _ ≤ R ^ 2 * R ^ 194 := by nlinarith
    _ = R ^ 196 := by ring
    _ ≤ R ^ 384 := pow_le_pow_right₀ hR1 (by norm_num)
    _ = (((2 : ℤ) ^ (384 * L) : ℤ) : ℝ) := hpow

theorem alphabet {N L : ℕ} [NeZero N] (hL : 2 ≤ L) :
    ∃ s : Finset ℝ, #s ≤ 2 ^ (384 * L + 2) ∧
      ∀ t v : Fin N → ℝ, (∀ j, |v j| ≤ 4 * ((2 : ℝ) ^ L) ^ 2) →
        RealHead.head ((2 : ℝ) ^ L) t v ∈ s := by
  classical
  let B : ℤ := (2 : ℤ) ^ (384 * L)
  refine ⟨(Icc (-B) B).image (fun z : ℤ => (z : ℝ) / ((2 : ℝ) ^ L) ^ 192), ?_, ?_⟩
  · have hcard : #(Icc (-B) B) = 2 * 2 ^ (384 * L) + 1 := by
      rw [Int.card_Icc]
      have hcast : B + 1 - -B = ((2 * 2 ^ (384 * L) + 1 : ℕ) : ℤ) := by
        dsimp [B]
        push_cast
        ring
      rw [hcast, Int.toNat_natCast]
    have hpow : 1 ≤ 2 ^ (384 * L) := Nat.one_le_two_pow
    have hle : 2 * 2 ^ (384 * L) + 1 ≤ 2 ^ (384 * L + 2) := by
      have hmul : 2 ^ (384 * L + 2) = 4 * 2 ^ (384 * L) := by
        rw [pow_add]
        ring
      omega
    exact card_image_le.trans (hcard.trans_le hle)
  · intro t v hv
    refine mem_image.mpr ⟨⌊((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)) *
        ((2 : ℝ) ^ L) ^ 192⌋, ?_, rfl⟩
    exact mem_Icc.mpr (abs_le.mp (tick_abs_le hL t v hv))

end RealWords
