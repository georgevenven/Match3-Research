import DiversityModel

/-! Everything outside the slot count costs a subpower uniformly
over every polynomial range of moduli. -/
noncomputable section
namespace DiversityGrowth
open Filter Asymptotics CountStage Diversity DiversityModel DiversityScale
variable {M N D B : ℕ}

theorem log_bound (e : ℕ) (hn : 2 ≤ N) (hm : M ≤ N^e) :
    bitsFor N M ≤ 6*(e+1)*FixedMatch.bits N := by
  have ht : N+1 ≤ 2^(FixedMatch.bits N) := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (2*N)
    exact (show N+1 ≤ 2*N by omega).trans (this.trans (Nat.pow_le_pow_right
      (by decide) (le_max_right ..)))
  have hpow : max (N+1) M ≤ 2^((e+1)*FixedMatch.bits N) := by
    rw [mul_comm, pow_mul]
    refine max_le (ht.trans (le_self_pow₀ Nat.one_le_two_pow (by omega))) ?_
    exact hm.trans ((Nat.pow_le_pow_left (by omega : N ≤ 2^FixedMatch.bits N) e).trans
      (Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)))
  rw [bitsFor,mul_assoc]
  apply Nat.mul_le_mul_left
  refine max_le ?_ ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow)
  exact (show 2 ≤ FixedMatch.bits N from le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem estimate (e : ℕ) (hn : 2 ≤ N) (hm : M ≤ N^e) :
    8192 * price N M B ≤
      (B+1) * (8192 * 10000000000 * (6*(e+1))^4 * (FixedMatch.bits N)^4) := by
  have hl := log_bound e hn hm
  have hh := (CountStage.parameters N M).1
  have hx : B + bitsFor N M ≤ (B+1)*bitsFor N M := by nlinarith
  refine (Nat.mul_le_mul_left 8192 (price_le N M B)).trans ?_
  unfold CubeModel.bound
  calc
    _ ≤ 8192 * (10000000000 * ((B+1)*bitsFor N M) * (bitsFor N M)^3) := by gcongr
    _ = (B+1) * (8192 * 10000000000 * (bitsFor N M)^4) := by ring
    _ ≤ (B+1) * (8192 * 10000000000 * (6*(e+1)*FixedMatch.bits N)^4) := by gcongr
    _ = _ := by ring

theorem overhead (e : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ M B : ℕ, M ≤ N^e →
      ((8192 * price N M B : ℕ):ℝ) * 3 < (B+1:ℝ) * (N:ℝ)^δ := by
  let c : ℕ := 8192 * 10000000000 * (6*(e+1))^4
  filter_upwards [Growth.subpower (δ/3) (by positivity),eventually_ge_atTop 2,
    eventually_ge_atTop (⌈((c:ℝ)*3)^(3/δ)⌉₊)] with n hg hn hlarge
  intro m b hm
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : (c:ℝ)*3 ≤ (n:ℝ)^(δ/3) := by
    have he := Real.rpow_le_rpow (by positivity) (Nat.ceil_le.mp hlarge)
      (by positivity : (0:ℝ) ≤ δ/3)
    rwa [← Real.rpow_mul (by positivity),show (3:ℝ)/δ*(δ/3) = 1 by field_simp,Real.rpow_one] at he
  have ht : (FixedMatch.bits n:ℝ)^4 ≤ (200000000 * (FixedMatch.bits n:ℝ)^3)^2 := by
    have hb : 1 ≤ (FixedMatch.bits n:ℝ) := by
      exact_mod_cast (show 1 ≤ FixedMatch.bits n from (by decide : 1 ≤ 2).trans (le_max_left _ _))
    rw [mul_pow,← pow_mul]
    exact (pow_le_pow_right₀ hb (show 4 ≤ 3*2 by decide)).trans (le_mul_of_one_le_left
      (by positivity) (by norm_num))
  have hb := ht.trans_lt (pow_lt_pow_left₀ hg (by positivity) (by decide : (2:ℕ) ≠ 0))
  have aux : (c:ℝ)*(FixedMatch.bits n:ℝ)^4 * 3 < (n:ℝ)^δ := by
    rw [mul_right_comm]
    refine (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 hb (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_succ',← Real.rpow_mul_natCast hp.le]
    norm_num
  have he : ((8192*price n m b:ℕ):ℝ) ≤ (b+1:ℝ)*((c:ℝ)*(FixedMatch.bits n:ℝ)^4) :=
    by exact_mod_cast estimate (B:=b) e hn hm
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 3)).trans_lt (by
    rw [mul_assoc]; exact mul_lt_mul_of_pos_left aux (by positivity))

end DiversityGrowth
