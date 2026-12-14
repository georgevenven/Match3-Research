import Network

noncomputable section
open Finset Grid

namespace RealHead

def head {N : ℕ} (R : ℝ) (t v : Fin N → ℝ) : ℝ :=
  q R ((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j))

def keep {N : ℕ} (L : ℕ) (i : Fin N) (x : Fin N → ℕ) : ℕ :=
  ⌊head ((2:ℝ)^L) (fun j : Fin N => -192 * (L:ℝ) * ((i.val:ℝ) - j.val)^2)
      (fun j => (x j:ℝ)) + 1/2⌋₊

theorem keep_eq {N L : ℕ} (hL : 2 ≤ L) (hn : N ≤ 2^L) (i : Fin N) (x : Fin N → ℕ)
    (hx : ∀ j, x j ≤ 2^L) : keep L i x = x i := by
  let R : ℝ := (2 : ℝ) ^ L
  let t : Fin N → ℝ := fun j => -192 * (L : ℝ) * ((i.val : ℝ) - j.val) ^ 2
  let e : Fin N → ℝ := fun j => Real.exp (t j)
  let Z : ℝ := ∑ j : Fin N, e j
  let u : ℝ := (∑ j : Fin N, e j * (x j : ℝ)) / Z
  have hR4 : (4 : ℝ) ≤ R := by
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
    norm_num at hpow
    exact hpow
  have hRpos : (0 : ℝ) < R := by linarith
  have hR192_pos : (0 : ℝ) < R ^ 192 := pow_pos hRpos 192
  have hei : e i = 1 := by
    simp [e, t]
  have he_nonneg : ∀ j : Fin N, 0 ≤ e j := fun j => (Real.exp_pos _).le
  have hZ1 : (1 : ℝ) ≤ Z := by
    have hle : e i ≤ ∑ j ∈ (univ : Finset (Fin N)), e j :=
      single_le_sum (fun j _ => he_nonneg j) (mem_univ i)
    simpa [Z, hei] using hle
  have hZpos : (0 : ℝ) < Z := by linarith
  have he_off : ∀ j : Fin N, j ≠ i → e j ≤ 1 / R ^ 192 := by
    intro j hji
    have hval : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    have hq0 : q R (e j) = 0 := by
      simpa [e, t, hval] using q_exp_indicator hL (rfl : R = (2 : ℝ) ^ L) i.val j.val
    have herr := q_err hR4 (e j)
    rw [hq0, zero_sub, abs_neg, abs_of_nonneg (he_nonneg j)] at herr
    exact herr
  have hterm : ∀ j : Fin N, |e j * ((x j : ℝ) - (x i : ℝ))| ≤ (1 / R ^ 192) * R := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [sub_self, mul_zero, abs_zero]
      positivity
    · have hxj : (x j : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hx j
      have hxi : (x i : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hx i
      have hdiff : |(x j : ℝ) - (x i : ℝ)| ≤ R := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x j), Nat.cast_nonneg (α := ℝ) (x i)]
      rw [abs_mul, abs_of_nonneg (he_nonneg j)]
      exact mul_le_mul (he_off j hji) hdiff (abs_nonneg _) (by positivity)
  have hsum_bound : |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))| ≤ R ^ 2 / R ^ 192 := by
    have hN : (N : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hn
    calc |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))|
        ≤ ∑ j : Fin N, |e j * ((x j : ℝ) - (x i : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (1 / R ^ 192) * R := sum_le_sum (fun j _ => hterm j)
      _ = (N : ℝ) * ((1 / R ^ 192) * R) := by simp
      _ ≤ R * ((1 / R ^ 192) * R) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = R ^ 2 / R ^ 192 := by ring
  have hu_diff : u - (x i : ℝ) = (∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))) / Z := by
    have hsub :
        (∑ j : Fin N, e j * (x j : ℝ)) - Z * (x i : ℝ) =
          ∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ)) := by
      simp only [Z, sum_mul, ← sum_sub_distrib, mul_sub]
    dsimp [u]
    rw [div_sub' hZpos.ne', hsub]
  have hu_err : |u - (x i : ℝ)| ≤ R ^ 2 / R ^ 192 := by
    rw [hu_diff, abs_div, abs_of_pos hZpos]
    calc |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))| / Z
        ≤ |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hZ1
      _ = |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))| := div_one _
      _ ≤ R ^ 2 / R ^ 192 := hsum_bound
  have htotal : |q R u - (x i : ℝ)| < 1 / 2 := by
    have htri : |q R u - (x i : ℝ)| ≤ |q R u - u| + |u - (x i : ℝ)| := by
      have : q R u - (x i : ℝ) = (q R u - u) + (u - (x i : ℝ)) := by ring
      rw [this]
      exact abs_add_le _ _
    have hqerr : |q R u - u| ≤ 1 / R ^ 192 := q_err hR4 u
    have hR3_le : R ^ 3 ≤ R ^ 192 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hsmall : (1 + R ^ 2) / R ^ 192 < 1 / 2 := by
      rw [div_lt_div_iff₀ hR192_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hadd : 1 / R ^ 192 + R ^ 2 / R ^ 192 = (1 + R ^ 2) / R ^ 192 := by ring
    linarith
  have habs := abs_lt.mp htotal
  change ⌊q R u + 1 / 2⌋₊ = x i
  rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) (x i)])]
  constructor <;> linarith

end RealHead
