import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Fixed-Point Exponential Grid Error Bound

Elementary error bound for evaluating `exp ((D : ℝ) * s)` by iterated fixed-point
multiplication `u (k + 1) ≈ u k * a` where `a ≈ exp sHat` and `sHat ≈ s ≤ 0`.
-/

namespace ExpGrid

/-- `Real.exp` is 1-Lipschitz on `(-∞, 0]`. -/
lemma exp_lipschitz_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  have hle : ∀ {u v : ℝ}, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := by
    intro u v huv hv
    have hexp_le_one : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
    have hpos : 0 ≤ 1 - Real.exp (u - v) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h1 : 1 - Real.exp (u - v) ≤ v - u := by
      linarith [Real.add_one_le_exp (u - v)]
    have hfac : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hfac]
    calc Real.exp v * (1 - Real.exp (u - v))
        ≤ 1 * (1 - Real.exp (u - v)) := mul_le_mul_of_nonneg_right hexp_le_one hpos
      _ = 1 - Real.exp (u - v) := one_mul _
      _ ≤ v - u := h1
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (Real.exp x) (Real.exp y),
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle hxy hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle hyx hx

/-- Inductive error accumulation over `k ≤ D` steps of fixed-point multiplication. -/
lemma iter_bound {D : ℕ} {s a ε : ℝ} (hs : s ≤ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ha : |a - Real.exp s| ≤ 2 * ε)
    {u : ℕ → ℝ} (hu0 : u 0 = 1)
    (hstep : ∀ k < D, |u (k + 1) - u k * a| ≤ ε) :
    ∀ k ≤ D, |u k - Real.exp ((k : ℝ) * s)| ≤ 3 * (k : ℝ) * ε := by
  intro k hk
  induction k with
  | zero =>
    simp [hu0]
  | succ k ih =>
    have hkD : k < D := Nat.lt_of_succ_le hk
    have ihk := ih (Nat.le_of_lt hkD)
    have hdecomp :
        u (k + 1) - Real.exp (((k + 1 : ℕ) : ℝ) * s) =
          (u (k + 1) - u k * a) +
          (u k - Real.exp ((k : ℝ) * s)) * a +
          Real.exp ((k : ℝ) * s) * (a - Real.exp s) := by
      have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * s) = Real.exp ((k : ℝ) * s) * Real.exp s := by
        rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add]
      rw [hexp]
      ring
    have h1 : |u (k + 1) - u k * a| ≤ ε := hstep k hkD
    have h2 : |(u k - Real.exp ((k : ℝ) * s)) * a| ≤ 3 * (k : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg ha0]
      calc |u k - Real.exp ((k : ℝ) * s)| * a
          ≤ |u k - Real.exp ((k : ℝ) * s)| * 1 :=
            mul_le_mul_of_nonneg_left ha1 (abs_nonneg _)
        _ = |u k - Real.exp ((k : ℝ) * s)| := mul_one _
        _ ≤ 3 * (k : ℝ) * ε := ihk
    have h3 : |Real.exp ((k : ℝ) * s) * (a - Real.exp s)| ≤ 2 * ε := by
      have hks : (k : ℝ) * s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hs
      have hexp_le : Real.exp ((k : ℝ) * s) ≤ 1 := Real.exp_le_one_iff.mpr hks
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp ((k : ℝ) * s) * |a - Real.exp s|
          ≤ 1 * |a - Real.exp s| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = |a - Real.exp s| := one_mul _
        _ ≤ 2 * ε := ha
    rw [hdecomp]
    calc |(u (k + 1) - u k * a) + (u k - Real.exp ((k : ℝ) * s)) * a +
            Real.exp ((k : ℝ) * s) * (a - Real.exp s)|
        ≤ |(u (k + 1) - u k * a) + (u k - Real.exp ((k : ℝ) * s)) * a| +
          |Real.exp ((k : ℝ) * s) * (a - Real.exp s)| := abs_add_le _ _
      _ ≤ |u (k + 1) - u k * a| + |(u k - Real.exp ((k : ℝ) * s)) * a| +
          |Real.exp ((k : ℝ) * s) * (a - Real.exp s)| :=
            add_le_add_right (abs_add_le _ _) _
      _ ≤ 3 * (((k + 1 : ℕ) : ℝ)) * ε := by
            push_cast
            linarith

/-- Error bound for fixed-point evaluation of `Real.exp ((D : ℝ) * s)` after `D` steps. -/
theorem bound {R s sHat a : ℝ} {D : ℕ} {u : ℕ → ℝ}
    (hR : (4 : ℝ) ≤ R)
    (hD : (D : ℝ) ≤ R ^ 2)
    (hs : s ≤ 0)
    (hsHat : sHat ≤ 0)
    (hdiff : |sHat - s| ≤ 1 / R ^ 192)
    (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (ha : |a - Real.exp sHat| ≤ 1 / R ^ 192)
    (hu0 : u 0 = 1)
    (hstep : ∀ k < D, |u (k + 1) - u k * a| ≤ 1 / R ^ 192) :
    |u D - Real.exp ((D : ℝ) * s)| ≤ R ^ 3 / R ^ 192 := by
  have hRpos : (0 : ℝ) < R := by linarith
  have hε : 0 ≤ 1 / R ^ 192 := by positivity
  have ha_exp : |a - Real.exp s| ≤ 2 * (1 / R ^ 192) := by
    have hlip : |Real.exp sHat - Real.exp s| ≤ |sHat - s| :=
      exp_lipschitz_nonpos hsHat hs
    have htri : |a - Real.exp s| ≤ |a - Real.exp sHat| + |Real.exp sHat - Real.exp s| := by
      have : a - Real.exp s = (a - Real.exp sHat) + (Real.exp sHat - Real.exp s) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have hiter : |u D - Real.exp ((D : ℝ) * s)| ≤ 3 * (D : ℝ) * (1 / R ^ 192) :=
    iter_bound hs ha0 ha1 ha_exp hu0 hstep D le_rfl
  have h3D : 3 * (D : ℝ) ≤ R ^ 3 := by
    have hR2 : 0 ≤ R ^ 2 := by positivity
    calc 3 * (D : ℝ)
        ≤ 3 * R ^ 2 := by linarith
      _ ≤ R * R ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hR2
      _ = R ^ 3 := by ring
  calc |u D - Real.exp ((D : ℝ) * s)|
      ≤ 3 * (D : ℝ) * (1 / R ^ 192) := hiter
    _ ≤ R ^ 3 * (1 / R ^ 192) := mul_le_mul_of_nonneg_right h3D hε
    _ = R ^ 3 / R ^ 192 := by ring

end ExpGrid
