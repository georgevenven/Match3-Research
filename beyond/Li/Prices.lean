import Lemmas.Assembly

/-!
# Extracting a numerical inequality

When q witnesses use b coordinates each, the degree in the trace
inequality is at least the usual degree on q² b coordinates.
We can therefore reuse the numerical estimate with that parameter.
-/

namespace SpreadProduct

theorem virtualDegree (b q : ℕ) (hb : 1 ≤ b) (hq : 1 ≤ q) :
    sbDegree (q^2 * b) ≤ q * sbDegree b := by
  have hl : (b-1)/16 < (sbDegree b)^2 := Nat.sqrt_lt'.mp (by simp [sbDegree])
  have hb' : b ≤ 16 * (sbDegree b)^2 := by omega
  have htop : q^2 * b ≤ 16 * (q * sbDegree b)^2 := by
    calc
      _ ≤ q^2 * (16 * (sbDegree b)^2) := Nat.mul_le_mul_left _ hb'
      _ = _ := by ring
  have hpos : 0 < q^2 * b := by positivity
  have hh : Nat.sqrt ((q^2 * b - 1)/16) < q * sbDegree b :=
    Nat.sqrt_lt'.mpr (by omega)
  exact hh

theorem roundDown {m q : ℕ} (hq : 1 ≤ q) (hmq : q ≤ m) :
    1 ≤ m/q ∧ q*(m/q) ≤ m ∧ m ≤ 2*q*(m/q) := by
  have h : 1 ≤ m/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa)
  have hm := Nat.mod_lt m hq
  have hsum := Nat.mod_add_div m q
  have hsize : q ≤ q*(m/q) := by simpa using Nat.mul_le_mul_left q h
  rw [mul_assoc]
  omega

/-- One inequality for every real spread ratio, including the unit endpoint. -/
theorem price {m p d k : ℕ} {R : ℝ}
    (hd : 1 ≤ d) (hR : 1 ≤ R) (hfit : p+1 ≤ m)
    (hlo : Real.sqrt R * (((p+2*(p+1):ℕ):ℝ)+1) ≤ (k:ℝ))
    (hhi : (k:ℝ) ≤ 2 * (Real.sqrt R * (((p+2*(p+1):ℕ):ℝ)+1)))
    (hgap : (3:ℝ)^((p+1)*sbDegree (m/(p+1))) ≤
      (2:ℝ)^p * ((d+1+2*k).choose (2*k):ℝ) * ((36:ℝ)^k)^2) :
    (m:ℝ) ≤ 460800 * R * (p+1:ℝ) *
      Real.log (2 + d / (3 * Real.sqrt R * (p+1:ℝ))) ^ 2 := by
  let q := p+1
  let b := m/q
  have hq : 1 ≤ q := by omega
  have hb : 1 ≤ b := (roundDown hq hfit).1
  have hr := Real.one_le_sqrt.mpr hR
  have hgap' : (3:ℝ)^(sbDegree (q^2*b)) ≤
      (2:ℝ)^p * ((d+1+2*k).choose (2*k):ℝ) * ((36:ℝ)^k)^2 :=
    (pow_le_pow_right₀ (by norm_num) (virtualDegree b q hb hq)).trans hgap
  have hp : (p:ℝ)+1 ≤ Real.sqrt R * (((p+2*(p+1):ℕ):ℝ)+1) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hr)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) p]
  have h := sb_final_constants (m := q^2*b) (Nat.succ_le_of_lt (by positivity)) hd hp hlo hhi hgap'
  have hX : Real.sqrt R * (((p+2*(p+1):ℕ):ℝ)+1) = 3 * Real.sqrt R * (q:ℝ) := by
    dsimp [q]
    push_cast
    ring
  rw [hX] at h
  let L := Real.log (2 + d / (3 * Real.sqrt R * (q:ℝ)))
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by linarith : 0 ≤ R)] at hs
  push_cast at hs
  have hbound : (b:ℝ) ≤ 230400 * R * L^2 := by
    apply le_of_mul_le_mul_left (a := (q:ℝ)^2) _ (by positivity)
    dsimp [L]
    linarith only [hs]
  have hm : (m:ℝ) ≤ 2 * (q:ℝ) * b := by exact_mod_cast (roundDown hq hfit).2.2
  calc
    _ ≤ 2 * (q:ℝ) * b := hm
    _ ≤ 2 * (q:ℝ) * (230400 * R * L^2) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by dsimp [L, q]; push_cast; ring

theorem overfull {m p d : ℕ} {R : ℝ} (hR : 1 ≤ R) (hfit : m ≤ p+1) :
    (m:ℝ) ≤ 460800 * R * (p+1:ℝ) *
      Real.log (2 + d / (3 * Real.sqrt R * (p+1:ℝ))) ^ 2 := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hln : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2^2)).mpr
      (by norm_num; exact he : Real.exp 1 < (2:ℝ)^2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have h2 : (1:ℝ)/2 ≤ Real.log (2 + d / (3 * Real.sqrt R * (p+1:ℝ))) :=
    hln.trans (Real.log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity)))
  have h3 := pow_le_pow_left₀ (by norm_num) h2 2
  have h4 := mul_le_mul hR h3 (by positivity) (by linarith)
  have hm : (m:ℝ) ≤ p+1 := by exact_mod_cast hfit
  linarith only [hm, Nat.cast_nonneg (α:=ℝ) p,
    mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ p+1 by positivity)]

end SpreadProduct
