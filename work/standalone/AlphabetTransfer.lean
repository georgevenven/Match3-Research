import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Removing the alphabet restriction for position-free Match3

Standalone edition for Lean and mathlib v4.24.0.
This is an equivalence of existence statements, not an algorithmic
upper bound. Start with AlphabetTransfer.equivalence and .upward.
Inspect AlphabetTransfer.feasible, PosFree.Block and TraceWords.Uses for
the model. The output may be the reuse decision or the ordered count
under either index rule. The head quantizer follows the exact mean.
GridReplication provides a different formula for internal grid rounding.
See LengthBridge.linear for a concrete transfer at constant-factor cost.
-/

-- ===== Grid.lean =====
section UnitGrid
/-!
# Fixed-Point Grid Lemmas

Elementary truncation error and indicator lemmas for the `R^(-192)` fixed-point grid.
-/

namespace Grid

/-- Fixed-point truncation on the `R ^ (-192)` grid. -/
noncomputable def q (R t : ℝ) : ℝ := (⌊t * R ^ 192⌋ : ℝ) / R ^ 192

/-- Componentwise complex fixed-point truncation on the `R ^ (-192)` grid. -/
noncomputable def qc (R : ℝ) (z : ℂ) : ℂ :=
  (q R z.re : ℂ) + (q R z.im : ℂ) * Complex.I

theorem q_le {R : ℝ} (h : 4 ≤ R) (t : ℝ) : q R t ≤ t := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  unfold q
  rw [div_le_iff₀ hR192]
  exact Int.floor_le (t * R ^ 192)

theorem q_nonneg {R t : ℝ} (h : 4 ≤ R) (ht : 0 ≤ t) : 0 ≤ q R t := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  unfold q
  apply div_nonneg _ hR192.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg ht hR192.le)

theorem q_err {R : ℝ} (h : 4 ≤ R) (t : ℝ) : |q R t - t| ≤ 1 / R ^ 192 := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  have hle : q R t - t ≤ 0 := sub_nonpos.mpr (q_le h t)
  have hlow : t * R ^ 192 - 1 < (⌊t * R ^ 192⌋ : ℝ) := Int.sub_one_lt_floor (t * R ^ 192)
  have hlower : -(1 / R ^ 192) ≤ q R t - t := by
    unfold q
    have hdiv : (t * R ^ 192 - 1) / R ^ 192 < (⌊t * R ^ 192⌋ : ℝ) / R ^ 192 :=
      div_lt_div_of_pos_right hlow hR192
    have hsimp : (t * R ^ 192 - 1) / R ^ 192 = t - 1 / R ^ 192 := by
      field_simp [hR192.ne']
    linarith
  have hupper : q R t - t ≤ 1 / R ^ 192 := by
    have hpos : (0 : ℝ) ≤ 1 / R ^ 192 := by positivity
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

theorem qc_err {R : ℝ} (h : 4 ≤ R) (z : ℂ) : ‖qc R z - z‖ ≤ 2 / R ^ 192 := by
  have hdecomp :
      qc R z - z =
        ((q R z.re - z.re : ℝ) : ℂ) + ((q R z.im - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [qc]
  rw [hdecomp]
  have hre : |q R z.re - z.re| ≤ 1 / R ^ 192 := q_err h z.re
  have him : |q R z.im - z.im| ≤ 1 / R ^ 192 := q_err h z.im
  calc ‖((q R z.re - z.re : ℝ) : ℂ) + ((q R z.im - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((q R z.re - z.re : ℝ) : ℂ)‖ + ‖((q R z.im - z.im : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |q R z.re - z.re| + |q R z.im - z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 / R ^ 192 + 1 / R ^ 192 := add_le_add hre him
    _ = 2 / R ^ 192 := by ring

theorem q_exp_indicator {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L) (x y : ℕ) :
    q R (Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2)) = if x = y then 1 else 0 := by
  subst hR
  have hR192_pos : (0 : ℝ) < ((2 : ℝ) ^ L) ^ 192 := by positivity
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.exp_zero, one_mul, q]
    have hint : ((2 : ℝ) ^ L) ^ 192 = (((2 ^ L) ^ 192 : ℕ) : ℝ) := by push_cast; rfl
    rw [hint, Int.floor_natCast, Int.cast_natCast]
    exact div_self (by positivity)
  · simp only [hxy, ↓reduceIte, q]
    have hdiff : (1 : ℝ) ≤ ((x : ℝ) - (y : ℝ)) ^ 2 := by
      have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
      have habs : (1 : ℤ) ≤ |(x : ℤ) - (y : ℤ)| := Int.one_le_abs hne
      have hsq : (1 : ℤ) ≤ ((x : ℤ) - (y : ℤ)) ^ 2 := by nlinarith [sq_abs ((x : ℤ) - (y : ℤ))]
      exact_mod_cast hsq
    have harg : -192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 ≤ -(192 * (L : ℝ)) := by
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith
    have hexp_le :
        Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) ≤ Real.exp (-(192 * (L : ℝ))) :=
      Real.exp_le_exp.mpr harg
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hpow_lt : ((2 : ℝ) ^ L) ^ 192 < Real.exp (192 * (L : ℝ)) := by
      have hn : 0 < 192 * L := by omega
      have h1 : (2 : ℝ) ^ (192 * L) < (Real.exp 1) ^ (192 * L) :=
        pow_lt_pow_left₀ h2lt (by norm_num) hn.ne'
      have h2 : ((2 : ℝ) ^ L) ^ 192 = (2 : ℝ) ^ (192 * L) := by
        rw [← pow_mul, Nat.mul_comm]
      have h3 : (Real.exp 1) ^ (192 * L) = Real.exp (192 * (L : ℝ)) := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf
      linarith
    have hprod_lt :
        Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192 < 1 := by
      calc Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192
          ≤ Real.exp (-(192 * (L : ℝ))) * ((2 : ℝ) ^ L) ^ 192 :=
            mul_le_mul_of_nonneg_right hexp_le hR192_pos.le
        _ < Real.exp (-(192 * (L : ℝ))) * Real.exp (192 * (L : ℝ)) :=
            mul_lt_mul_of_pos_left hpow_lt (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod_nonneg :
        0 ≤ Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192 :=
      mul_nonneg (Real.exp_pos _).le hR192_pos.le
    have hfl :
        ⌊Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨hprod_nonneg, hprod_lt⟩
    rw [hfl]
    simp

end Grid

end UnitGrid

-- ===== ExpGrid.lean =====
section UnitExpGrid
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

end UnitExpGrid

-- ===== Match3.lean =====
/-!
Exact Match3 counting by two character transforms. Every modulus is allowed,
including composite ones. Indices are ordered and may be reused.
The robustness lemma takes as hypotheses absolute error bounds for the two
transforms. It does not assume a particular implementation of softmax.
-/
noncomputable section UnitMatch3
open Finset AddChar ZMod
namespace Match3
variable {N M : ℕ} [NeZero M]

def count (x : Fin N → ZMod M) (i : Fin N) : ℕ :=
  ∑ j, ∑ k, if x i + x j + x k = 0 then 1 else 0

def spectrum (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  ∑ j, stdAddChar (x j * r)

def readout (b : ZMod M → ℂ) (a : ZMod M) : ℂ :=
  (∑ r, stdAddChar (a * r) * b r) / (M : ℂ)

omit [NeZero M] in
theorem count_pos (x : Fin N → ZMod M) (i : Fin N) :
    0 < count x i ↔ ∃ j k, x i + x j + x k = 0 := by
  simp only [count, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ,
    true_and]
  simp [Nat.pos_iff_ne_zero]

theorem character_sum (a : ZMod M) :
    ∑ r, stdAddChar (a * r) = if a = 0 then (M : ℂ) else 0 := by
  by_cases h : a = 0
  · simp [h, map_zero_eq_one, ZMod.card]
  · rw [if_neg h]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M h)

theorem character_norm (a : ZMod M) : ‖stdAddChar a‖ = 1 :=
  Circle.norm_coe (toCircle a)

/-- The positive sign in both transforms selects the negative pair sum. -/
theorem exact_count (x : Fin N → ZMod M) (i : Fin N) :
    readout (fun r => (spectrum x r)^2) (x i) = (count x i : ℂ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [readout, div_eq_iff hm]
  unfold spectrum count
  push_cast
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [← map_add_eq_mul, ← add_mul, ← add_assoc, character_sum]
  rw [add_right_comm (x i) (x k) (x j)]
  split <;> simp

theorem spectrum_bound (x : Fin N → ZMod M) (r : ZMod M) :
    ‖spectrum x r‖ ≤ (N : ℝ) := by
  unfold spectrum
  simpa only [character_norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] using norm_sum_le univ (fun j => stdAddChar (x j * r))

theorem readout_stable {b c : ZMod M → ℂ} (a : ZMod M) (δ : ℝ)
    (h : ∀ r, ‖b r - c r‖ ≤ δ) : ‖readout b a - readout c a‖ ≤ δ := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  unfold readout
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod M, δ := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul, character_norm, one_mul]
      exact h r
    _ = _ := by simp [ZMod.card]

theorem square_stable {a b : ℂ} {B ε : ℝ} (hb : ‖b‖ ≤ B)
    (he : ‖a - b‖ ≤ ε) : ‖a^2 - b^2‖ ≤ ε * (2 * B + ε) := by
  rw [sq_sub_sq, norm_mul]
  have hv : ‖a + b‖ ≤ 2 * B + ε := by
    linarith [norm_sub_norm_le a b, norm_add_le a b]
  rw [mul_comm ε]
  exact mul_le_mul hv he (norm_nonneg _) (le_trans (norm_nonneg _) hv)

/-- A single simultaneous error budget for all input lists of length N.
A is the first transform's approximate output. B includes any local squaring
error. Y is the approximate second transform at one original input. -/
theorem total_error (x : Fin N → ZMod M) (i : Fin N)
    (A B : ZMod M → ℂ) (Y : ℂ) (ε δ η : ℝ)
    (h₁ : ∀ r, ‖A r - spectrum x r‖ ≤ ε)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ δ)
    (h₃ : ‖Y - readout B (x i)‖ ≤ η) :
    ‖Y - (count x i : ℂ)‖ ≤ η + (δ + ε * (2 * N + ε)) := by
  rw [← exact_count]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (readout B (x i)) _).trans
    (add_le_add h₃ (readout_stable _ _ ?_))
  intro r
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((A r)^2) _).trans
    (add_le_add (h₂ r) (square_stable (spectrum_bound x r) (h₁ r)))

omit [NeZero M] in
theorem threshold (x : Fin N → ZMod M) (i : Fin N) (Y : ℂ)
    (h : ‖Y - (count x i : ℂ)‖ < (1 : ℝ) / 2) :
    1 / 2 < Y.re ↔ ∃ j k, x i + x j + x k = 0 := by
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re, Complex.natCast_re] at hr
  rw [← count_pos x i]
  constructor
  · intro hY
    by_contra! ha
    have h0 : count x i = 0 := by omega
    rw [h0, Nat.cast_zero] at hr
    linarith
  · intro hpos
    have h1 : (1 : ℝ) ≤ (count x i : ℝ) := by exact_mod_cast hpos
    linarith

end Match3

end UnitMatch3

-- ===== PhaseBounds.lean =====
section UnitPhaseBounds
/-!
# Coefficient Estimates for the Fourier Kernel Argument

Defines the generalized binomial series coefficients `coeff w k`, bounds their norms by
`Nat.choose (A + k) k ≤ 2 ^ (A + k)` whenever `‖w‖ ≤ A`, expands
`∑ k ∈ Finset.range (K + 1), coeff w k * (1 - y) ^ k` into monomials `monomial w K h * y ^ h`,
and bounds `∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤ 2 ^ (A + 2 * K + 1)`.
-/

namespace PhaseBounds

open Finset

/-- Generalized binomial coefficients `(w)(w+1)⋯(w+k-1) / k!`. -/
noncomputable def coeff (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => coeff w k * ((k : ℂ) + w) / ((k : ℂ) + 1)

/-- Explicit coefficient of `y ^ h` in `∑ k ∈ range (K + 1), coeff w k * (1 - y) ^ k`. -/
noncomputable def monomial (w : ℂ) (K h : ℕ) : ℂ :=
  (-1 : ℂ) ^ h * ∑ k ∈ Finset.range (K + 1), coeff w k * (Nat.choose k h : ℂ)

private lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k < n + 1
  · calc
      Nat.choose n k ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i :=
        Finset.single_le_sum (f := fun i => Nat.choose n i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hk)
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Binomial upper bound `‖coeff w k‖ ≤ choose (A + k) k` when `‖w‖ ≤ A`. -/
theorem coeff_norm_le_choose (w : ℂ) (A : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) (k : ℕ) :
    ‖coeff w k‖ ≤ (Nat.choose (A + k) k : ℝ) := by
  induction k with
  | zero =>
    simp [coeff]
  | succ k ih =>
    rw [coeff, norm_div, norm_mul]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnorm_den : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast
      ring
    rw [hnorm_den, div_le_iff₀ hk1_pos]
    have hnorm_num : ‖(k : ℂ) + w‖ ≤ (A + k + 1 : ℝ) := by
      calc
        ‖(k : ℂ) + w‖ ≤ ‖(k : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ = (k : ℝ) + ‖w‖ := by rw [Complex.norm_natCast]
        _ ≤ (k : ℝ) + (A : ℝ) := by linarith
        _ ≤ (A + k + 1 : ℝ) := by linarith
    have hmul :
        ‖coeff w k‖ * ‖(k : ℂ) + w‖ ≤ (Nat.choose (A + k) k : ℝ) * (A + k + 1 : ℝ) :=
      mul_le_mul ih hnorm_num (norm_nonneg _) (Nat.cast_nonneg _)
    have hchoose_nat :
        Nat.choose (A + k) k * (A + k + 1) = Nat.choose (A + (k + 1)) (k + 1) * (k + 1) := by
      have h := Nat.succ_mul_choose_eq (A + k) k
      have h' : A + (k + 1) = A + k + 1 := by omega
      rw [h']
      linarith
    have hchoose :
        (Nat.choose (A + k) k : ℝ) * (A + k + 1 : ℝ) =
          (Nat.choose (A + (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hchoose_nat
    linarith

/-- Exponential upper bound `‖coeff w k‖ ≤ 2 ^ (A + k)` when `‖w‖ ≤ A`. -/
theorem coeff_bound (w : ℂ) (A : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) (k : ℕ) :
    ‖coeff w k‖ ≤ (2 : ℝ) ^ (A + k) := by
  calc
    ‖coeff w k‖ ≤ (Nat.choose (A + k) k : ℝ) := coeff_norm_le_choose w A hw k
    _ ≤ ((2 ^ (A + k) : ℕ) : ℝ) := by exact_mod_cast choose_le_two_pow (A + k) k
    _ = (2 : ℝ) ^ (A + k) := by push_cast; rfl

/-- Polynomial expansion of `∑ k ≤ K, coeff w k * (1 - y) ^ k` into monomials in `y`. -/
theorem poly_expansion (w y : ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), coeff w k * (1 - y) ^ k =
      ∑ h ∈ Finset.range (K + 1), monomial w K h * y ^ h := by
  have hterm : ∀ k ∈ Finset.range (K + 1),
      coeff w k * (1 - y) ^ k =
        ∑ h ∈ Finset.range (K + 1),
          coeff w k * (Nat.choose k h : ℂ) * (-1 : ℂ) ^ h * y ^ h := by
    intro k hk
    have hk_le : k + 1 ≤ K + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hpow :
        (1 - y) ^ k =
          ∑ h ∈ Finset.range (k + 1), (Nat.choose k h : ℂ) * (-1 : ℂ) ^ h * y ^ h := by
      rw [show (1 - y : ℂ) = (-y) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [one_pow, mul_one, show (-y : ℂ) = (-1 : ℂ) * y by ring, mul_pow]
      ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_subset (Finset.range_mono hk_le) ?_ |>.trans ?_
    · intro h _ hnot
      have hlt : k < h := by
        have := Finset.mem_range.not.mp hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · refine Finset.sum_congr rfl fun h _ => ?_
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [monomial, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma sum_two_pow_mul_two_pow_le (A K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ (A + k) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by
  induction K with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, add_zero, pow_zero, mul_one, mul_zero]
    rw [pow_succ]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
    linarith
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by positivity
    have hterm : (2 : ℝ) ^ (A + (K + 1)) * (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ (A + 2 * K + 1) := by
      rw [← pow_add, show A + (K + 1) + (K + 1) = (A + 2 * K + 1) + 1 by omega, pow_succ]
      ring
    have hrhs : (2 : ℝ) ^ (A + 2 * (K + 1) + 1) = 4 * (2 : ℝ) ^ (A + 2 * K + 1) := by
      rw [show A + 2 * (K + 1) + 1 = (A + 2 * K + 1) + 2 by omega, pow_add]
      norm_num
      ring
    linarith

/-- Sum of norms of the monomial coefficients is bounded by `2 ^ (A + 2 * K + 1)`. -/
theorem monomial_norm_sum_le (w : ℂ) (A K : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) :
    ∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by
  have h1 :
      ∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤
        ∑ h ∈ Finset.range (K + 1),
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) := by
    refine Finset.sum_le_sum fun h _ => ?_
    rw [monomial, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖∑ k ∈ Finset.range (K + 1), coeff w k * (Nat.choose k h : ℂ)‖ ≤
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k * (Nat.choose k h : ℂ)‖ :=
        norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_natCast]
  have h2 :
      ∑ h ∈ Finset.range (K + 1),
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) =
        ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (2 : ℝ) ^ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hk_le : k + 1 ≤ K + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hsum_nat : ∑ h ∈ Finset.range (K + 1), Nat.choose k h = 2 ^ k := by
      rw [← Nat.sum_range_choose k]
      symm
      refine Finset.sum_subset (Finset.range_mono hk_le) ?_
      intro h _ hnot
      have hlt : k < h := by
        have := Finset.mem_range.not.mp hnot
        omega
      exact Nat.choose_eq_zero_of_lt hlt
    exact_mod_cast hsum_nat
  have h3 :
      ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (2 : ℝ) ^ k ≤
        ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ (A + k) * (2 : ℝ) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (coeff_bound w A hw k) (by positivity)
  exact le_trans h1 (h2 ▸ le_trans h3 (sum_two_pow_mul_two_pow_le A K))

end PhaseBounds

end UnitPhaseBounds

-- ===== BinaryPhase.lean =====
section UnitBinaryPhase
/-!
# Elementary Binary Phase Lemma

For natural numbers `L, M, a, b` with `0 < M` and `a < 2 ^ L`, the binary phase sum
`∑ t ∈ Finset.range L, bit a t * ((2 ^ t * b) % M)`
is:
1. equal to the least-significant-digit recursive form `binaryPhaseRec L M a b`,
2. congruent to `a * b` modulo `M`,
3. bounded above by `L * (M - 1) ≤ L * M` (and strictly `< L * M` when `0 < L`), and
4. yields the corresponding identity under the standard additive character `ZMod.stdAddChar`.
-/

namespace BinaryPhase

/-- The `t`-th binary digit (`0` or `1`) of a natural number `a`. -/
def bit (a t : ℕ) : ℕ :=
  (a / 2 ^ t) % 2

/-- Sum of reduced binary phase terms `bit a t * ((2 ^ t * b) % M)` for `t < L`. -/
def binaryPhaseSum (L M a b : ℕ) : ℕ :=
  ∑ t ∈ Finset.range L, bit a t * ((2 ^ t * b) % M)

/-- Equivalent least-significant-digit recursive form using `a % 2`, `a / 2`, and `2 * b`. -/
def binaryPhaseRec : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | L + 1, M, a, b => (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b)

lemma bit_zero (a : ℕ) : bit a 0 = a % 2 := by
  simp [bit]

lemma bit_succ (a t : ℕ) : bit a (t + 1) = bit (a / 2) t := by
  simp [bit, pow_succ', Nat.div_div_eq_div_mul]

lemma bit_le_one (a t : ℕ) : bit a t ≤ 1 := by
  have h : bit a t < 2 := Nat.mod_lt _ (by decide)
  omega

/-- The `Finset.range` binary phase sum agrees with the least-significant-digit recursion. -/
theorem binaryPhaseSum_eq_rec (L M a b : ℕ) :
    binaryPhaseSum L M a b = binaryPhaseRec L M a b := by
  induction L generalizing a b with
  | zero =>
    simp [binaryPhaseSum, binaryPhaseRec]
  | succ L ih =>
    rw [binaryPhaseSum, Finset.sum_range_succ', binaryPhaseRec]
    have hsum :
        (∑ t ∈ Finset.range L, bit a (t + 1) * ((2 ^ (t + 1) * b) % M)) =
          binaryPhaseSum L M (a / 2) (2 * b) := by
      unfold binaryPhaseSum
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [bit_succ]
      have hpow : 2 ^ (t + 1) * b = 2 ^ t * (2 * b) := by ring
      rw [hpow]
    rw [hsum, bit_zero, pow_zero, one_mul, add_comm, ih]

/-- Modular congruence for the recursive binary phase sum. -/
theorem binaryPhaseRec_modEq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseRec L M a b ≡ a * b [MOD M] := by
  induction L generalizing a b with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp [binaryPhaseRec, Nat.ModEq]
  | succ L ih =>
    have ha' : a / 2 < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using ha
    have hrec : binaryPhaseRec L M (a / 2) (2 * b) ≡ (a / 2) * (2 * b) [MOD M] :=
      ih ha'
    have hlsb : (a % 2) * (b % M) ≡ (a % 2) * b [MOD M] :=
      Nat.ModEq.mul_left (a % 2) (Nat.mod_modEq b M)
    have hadd :
        (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b) ≡
          (a % 2) * b + (a / 2) * (2 * b) [MOD M] :=
      hlsb.add hrec
    have hab : (a % 2) * b + (a / 2) * (2 * b) = a * b := by
      have hdiv : a % 2 + 2 * (a / 2) = a := Nat.mod_add_div a 2
      calc
        (a % 2) * b + (a / 2) * (2 * b) = (a % 2 + 2 * (a / 2)) * b := by ring
        _ = a * b := by rw [hdiv]
    simpa [binaryPhaseRec, hab] using hadd

/-- Modular congruence for the `Finset.range` binary phase sum. -/
theorem binaryPhaseSum_modEq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] := by
  rw [binaryPhaseSum_eq_rec]
  exact binaryPhaseRec_modEq ha

/-- Explicit remainder form of the modular congruence. -/
theorem binaryPhaseSum_mod_eq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b % M = (a * b) % M :=
  binaryPhaseSum_modEq ha

/-- Sharp upper bound `≤ L * (M - 1)` for the recursive binary phase sum when `0 < M`. -/
theorem binaryPhaseRec_le_mul_sub_one {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseRec L M a b ≤ L * (M - 1) := by
  induction L generalizing a b with
  | zero =>
    simp [binaryPhaseRec]
  | succ L ih =>
    have hbit : a % 2 ≤ 1 := by
      have h : a % 2 < 2 := Nat.mod_lt a (by decide)
      omega
    have hmod : b % M ≤ M - 1 := by
      have h : b % M < M := Nat.mod_lt b hM
      omega
    have hterm : (a % 2) * (b % M) ≤ M - 1 := by
      calc
        (a % 2) * (b % M) ≤ 1 * (M - 1) := Nat.mul_le_mul hbit hmod
        _ = M - 1 := one_mul _
    have hrec : binaryPhaseRec L M (a / 2) (2 * b) ≤ L * (M - 1) := ih
    calc
      binaryPhaseRec (L + 1) M a b
          = (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b) := rfl
      _ ≤ (M - 1) + L * (M - 1) := Nat.add_le_add hterm hrec
      _ = (L + 1) * (M - 1) := by ring

/-- Sharp upper bound `≤ L * (M - 1)` for the `Finset.range` binary phase sum when `0 < M`. -/
theorem binaryPhaseSum_le_mul_sub_one {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseSum L M a b ≤ L * (M - 1) := by
  rw [binaryPhaseSum_eq_rec]
  exact binaryPhaseRec_le_mul_sub_one hM

/-- Weak upper bound `≤ L * M` for all `L` when `0 < M`. -/
theorem binaryPhaseSum_le {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseSum L M a b ≤ L * M := by
  calc
    binaryPhaseSum L M a b ≤ L * (M - 1) := binaryPhaseSum_le_mul_sub_one hM
    _ ≤ L * M := Nat.mul_le_mul_left L (Nat.sub_le M 1)

/-- Strict upper bound `< L * M` whenever `0 < L` and `0 < M`. -/
theorem binaryPhaseSum_lt {L M a b : ℕ} (hL : 0 < L) (hM : 0 < M) :
    binaryPhaseSum L M a b < L * M := by
  have h1 : binaryPhaseSum L M a b ≤ L * (M - 1) := binaryPhaseSum_le_mul_sub_one hM
  have h2 : M - 1 < M := Nat.sub_lt hM (by decide)
  have h3 : L * (M - 1) < L * M := Nat.mul_lt_mul_of_pos_left h2 hL
  exact lt_of_le_of_lt h1 h3

/-- Combined binary phase lemma (weak bound `≤ L * M`, valid for all `L ≥ 0`). -/
theorem binaryPhaseSum_spec {L M a b : ℕ} (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] ∧ binaryPhaseSum L M a b ≤ L * M :=
  ⟨binaryPhaseSum_modEq ha, binaryPhaseSum_le hM⟩

/-- Combined binary phase lemma (strict bound `< L * M`, for `0 < L`). -/
theorem binaryPhaseSum_spec_strict {L M a b : ℕ} (hL : 0 < L) (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] ∧ binaryPhaseSum L M a b < L * M :=
  ⟨binaryPhaseSum_modEq ha, binaryPhaseSum_lt hL hM⟩

/-- Combined binary phase lemma in recursive least-significant-digit form. -/
theorem binaryPhaseRec_spec {L M a b : ℕ} (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseRec L M a b ≡ a * b [MOD M] ∧ binaryPhaseRec L M a b ≤ L * M := by
  rw [← binaryPhaseSum_eq_rec]
  exact binaryPhaseSum_spec hM ha

/-- Equality in `ZMod M` induced by the binary phase congruence. -/
theorem binaryPhaseSum_natCast_zmod {L M a b : ℕ} (ha : a < 2 ^ L) :
    (binaryPhaseSum L M a b : ZMod M) = (a : ZMod M) * (b : ZMod M) := by
  have hmod : binaryPhaseSum L M a b ≡ a * b [MOD M] := binaryPhaseSum_modEq ha
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ M).2 hmod

/-- The binary phase sum evaluates to the same `ZMod.stdAddChar` phase as `a * b`. -/
theorem stdAddChar_binaryPhaseSum {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    ZMod.stdAddChar (N := M) (binaryPhaseSum L M a b : ZMod M) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [binaryPhaseSum_natCast_zmod ha]

private lemma addChar_map_sum_range {A R : Type*} [AddCommMonoid A] [CommMonoid R]
    (ψ : AddChar A R) (n : ℕ) (f : ℕ → A) :
    ψ (∑ t ∈ Finset.range n, f t) = ∏ t ∈ Finset.range n, ψ (f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, AddChar.map_add_eq_mul, ih]

/-- Product-of-characters form of the binary phase decomposition on `ZMod M`. -/
theorem prod_stdAddChar_binaryPhase {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    (∏ t ∈ Finset.range L,
        ZMod.stdAddChar (N := M) ((bit a t * ((2 ^ t * b) % M) : ℕ) : ZMod M)) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [← addChar_map_sum_range]
  have hcast :
      (∑ t ∈ Finset.range L, ((bit a t * ((2 ^ t * b) % M) : ℕ) : ZMod M)) =
        (binaryPhaseSum L M a b : ZMod M) := by
    simp [binaryPhaseSum]
  rw [hcast, stdAddChar_binaryPhaseSum ha]

/-- Bit-exponentiated product form of the binary phase decomposition on `ZMod M`. -/
theorem prod_stdAddChar_pow_bit {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    (∏ t ∈ Finset.range L,
        (ZMod.stdAddChar (N := M) (((2 ^ t * b) % M : ℕ) : ZMod M)) ^ (bit a t)) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [← prod_stdAddChar_binaryPhase ha]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]

end BinaryPhase

end UnitBinaryPhase

-- ===== PhaseApprox.lean =====
/-!
A real exponential sum approximates the complex phase on a dot product
whose two arguments have L bits. Only real scores are used in attention.
The proof uses a finite polynomial and a derivative estimate on [0, 1/4].
-/
noncomputable section UnitPhaseApprox
open Finset Complex PhaseBounds
namespace PhaseApprox

def partialSum (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ range (K+1), coeff w k * (1 - cexp (-(s:ℂ)))^k

def residual (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  cexp (-w * s) * partialSum w K s

def remainder (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  -cexp (-w * s) * ((K:ℂ) + w) * coeff w K * (1 - cexp (-(s:ℂ)))^K

lemma coeff_step (w : ℂ) (k : ℕ) :
    coeff w (k+1) * ((k:ℂ)+1) = coeff w k * ((k:ℂ)+w) := by
  have h : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [coeff, div_mul_cancel₀ _ h]

/-- Multiplication by exp(-ws) makes all but the last terms telescope. -/
theorem residual_derivative (w : ℂ) (K : ℕ) (s : ℝ) :
    HasDerivAt (residual w K) (remainder w K s) s := by
  have hi : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) s := by
    simpa using (hasDerivAt_id' s).ofReal_comp
  have he := (hi.const_mul (-w)).cexp
  have hy := (hi.neg.cexp).const_sub (1:ℂ)
  induction K with
  | zero =>
    unfold residual
    simpa [residual, partialSum, remainder, coeff, mul_neg] using he
  | succ k ih =>
    have ht := he.mul (((hy.pow (k+1)).const_mul (coeff w (k+1))))
    have hh := ih.add ht
    have hf : residual w (k+1) =
        residual w k + (fun x : ℝ => cexp (-w * x)) *
        (fun x : ℝ => coeff w (k+1) * (1 - cexp (-(x:ℂ)))^(k+1)) := by
      funext t
      simp only [residual, partialSum, sum_range_succ _ (k+1), mul_add,
        Pi.add_apply, Pi.mul_apply]
    rw [hf]
    convert hh using 1
    simp only [remainder, Pi.pow_apply, Pi.neg_apply, Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    linear_combination
      -(cexp (-w * s) * (1 - cexp (-(s:ℂ)))^k) * (coeff_step w k)

lemma at_zero (w : ℂ) (K : ℕ) : residual w K 0 = 1 := by
  induction K with
  | zero => simp [residual, partialSum, coeff]
  | succ K ih =>
    simpa [residual, partialSum, sum_range_succ _ (K+1)] using ih

lemma exp_norm (w : ℂ) (hw : w.re = 0) (s : ℝ) :
    ‖cexp (-w * s)‖ = 1 := by simp [Complex.norm_exp, hw]

lemma step_norm {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖1 - cexp (-(s:ℂ))‖ ≤ (1:ℝ)/4 := by
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.add_one_le_exp (-s)]

theorem remainder_bound (w : ℂ) (A K : ℕ) (hw : w.re = 0) (ha : ‖w‖ ≤ (A:ℝ))
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖remainder w K s‖ ≤ ((K:ℝ) + A) * 2^(A+K) * (1/4:ℝ)^K := by
  simp only [remainder, norm_mul, norm_neg, exp_norm w hw, one_mul, norm_pow]
  have hk : ‖(K:ℂ) + w‖ ≤ (K:ℝ)+A := by
    simpa using (norm_add_le (K:ℂ) w).trans (add_le_add le_rfl ha)
  gcongr
  · exact coeff_bound w A ha K
  · exact step_norm hs ht

theorem approximation (w : ℂ) (A K : ℕ) (hw : w.re = 0) (ha : ‖w‖ ≤ (A:ℝ))
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖partialSum w K s - cexp (w*s)‖ ≤
      ((K:ℝ) + A) * 2^(A+K) * (1/4:ℝ)^K * (1/4) := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := residual w K) (f' := remainder w K)
    (fun x _ => (residual_derivative w K x).hasDerivWithinAt)
    (fun x hx => remainder_bound w A K hw ha hx.1 hx.2)
    (convex_Icc (0:ℝ) (1/4)) (Set.left_mem_Icc.mpr (by norm_num)) (show s ∈ Set.Icc _ _ from ⟨hs,ht⟩)
  rw [at_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs] at hb
  have he : residual w K s - 1 = cexp (-w * s) * (partialSum w K s - cexp (w*s)) := by
    rw [residual, mul_sub, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [he, norm_mul, exp_norm w hw, one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end PhaseApprox

end UnitPhaseApprox

-- ===== PhaseKernel.lean =====
/-!
Uniform approximation of a modular character by O(L) real exponentials.
Each score uses a dot product of L binary digits and L reduced residues.
-/
noncomputable section UnitPhaseKernel
open Finset Complex PhaseBounds PhaseApprox BinaryPhase
namespace PhaseKernel

def rate (L : ℕ) : ℂ := (8 : ℂ) * Real.pi * L * I

def angle (L M a b : ℕ) : ℝ :=
  (binaryPhaseSum L M a b : ℝ) / (4 * L * M)

def weight (L h : ℕ) : ℂ := monomial (rate L) (48 * L) h

def kernel (L M a b : ℕ) : ℂ :=
  ∑ h ∈ range (48 * L + 1), weight L h * (Real.exp (-h * angle L M a b) : ℂ)

lemma rate_re (L : ℕ) : (rate L).re = 0 := by simp [rate]

lemma rate_bound (L : ℕ) : ‖rate L‖ ≤ ((32*L : ℕ) : ℝ) := by
  simp only [rate, norm_mul, norm_I, mul_one, norm_natCast, norm_real,
    Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α:=ℝ) L)]

theorem weight_budget (L : ℕ) :
    ∑ h ∈ range (48 * L + 1), ‖weight L h‖ ≤ (2:ℝ)^(128 * L + 1) := by
  have hh := monomial_norm_sum_le (rate L) (32*L) (48*L) (rate_bound L)
  rwa [show 32*L + 2*(48*L) + 1 = 128*L+1 by omega] at hh

lemma angle_range {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (a b : ℕ) :
    0 ≤ angle L M a b ∧ angle L M a b ≤ 1/4 := by
  unfold angle
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (binaryPhaseSum L M a b : ℝ) ≤ (L:ℝ)*M := by
    exact_mod_cast (binaryPhaseSum_le (L:=L) (a:=a) (b:=b) hM)
  linarith

theorem kernel_eq (L M a b : ℕ) :
    kernel L M a b = partialSum (rate L) (48*L) (angle L M a b) := by
  unfold kernel partialSum weight
  rw [poly_expansion]
  refine sum_congr rfl fun h _ => ?_
  rw [ofReal_exp, ← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul, mul_neg]

theorem phase_eq {L M a b : ℕ} [NeZero M] (hL : 0 < L) (ha : a < 2^L) :
    cexp (rate L * angle L M a b) =
      ZMod.stdAddChar ((a : ZMod M) * (b : ZMod M)) := by
  rw [← stdAddChar_binaryPhaseSum ha, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold rate angle
  push_cast
  congr 1
  field_simp
  ring

lemma bound_arithmetic {L : ℕ} (hL : 0 < L) :
    (((48*L:ℕ):ℝ) + ((32*L:ℕ):ℝ)) * 2^(32*L+48*L) *
        (1/4:ℝ)^(48*L) * (1/4) ≤ 1 / (2:ℝ)^(10*L) := by
  have hp : (L:ℝ) ≤ 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hp' : (20:ℝ) * L ≤ 2^(6*L) := by
    have hh : (20:ℝ) ≤ 2^(5*L) := calc
      (20:ℝ) ≤ 2^5 := by norm_num
      _ ≤ 2^(5*L) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show 6*L = 5*L + L by omega, pow_add]
    exact mul_le_mul hh hp (by positivity) (by positivity)
  rw [div_pow, one_pow, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  push_cast
  field_simp
  rw [show 2*(48*L) = 6*L + (32*L+48*L) + 10*L by omega]
  have hmul := mul_le_mul_of_nonneg_right hp' (show (0:ℝ) ≤ 2^(32*L+48*L) * 2^(10*L) by positivity)
  simp only [pow_add] at hmul ⊢
  linarith

/-- Uniform bound, with no primality or power-of-two assumption on M. -/
theorem kernel_error {L M a b : ℕ} [NeZero M] (hL : 0 < L) (ha : a < 2^L) :
    ‖kernel L M a b - ZMod.stdAddChar ((a : ZMod M) * (b : ZMod M))‖ ≤
      1 / (2:ℝ)^(10*L) := by
  rw [kernel_eq, ← phase_eq hL ha]
  have hh := angle_range hL (NeZero.pos M) a b
  exact (approximation _ (32*L) (48*L) (rate_re L) (rate_bound L) hh.1 hh.2).trans
    (bound_arithmetic hL)

end PhaseKernel

end UnitPhaseKernel

-- ===== HeadError.lean =====
section UnitHeadError
/-!
# Head Combination Error Estimate

Elementary triangle-inequality estimate for approximating a weighted sum
`∑ h ∈ Finset.range (48 * L + 1), w h * u h` by `∑ h ∈ Finset.range (48 * L + 1), w' h * u' h`,
where `R = (2 : ℝ) ^ L` with `2 ≤ L`.
-/

namespace HeadError

open Finset

lemma four_le_two_pow {L : ℕ} (hL : 2 ≤ L) : (4 : ℝ) ≤ (2 : ℝ) ^ L := by
  calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL

lemma card_le_pow_five {L : ℕ} (hL : 2 ≤ L) :
    ((48 * L + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ L) ^ 5 := by
  have h1 : (L : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have h2 : (64 : ℝ) ≤ (2 : ℝ) ^ (3 * L) := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ (3 * L) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : ((48 * L + 1 : ℕ) : ℝ) ≤ 64 * (L : ℝ) := by
    have hL' : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    push_cast
    linarith
  have h4 : (2 : ℝ) ^ (4 * L) ≤ ((2 : ℝ) ^ L) ^ 5 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc ((48 * L + 1 : ℕ) : ℝ)
      ≤ 64 * (L : ℝ) := h3
    _ ≤ (2 : ℝ) ^ (3 * L) * (2 : ℝ) ^ L :=
        mul_le_mul h2 h1 (Nat.cast_nonneg L) (by positivity)
    _ = (2 : ℝ) ^ (4 * L) := by
        rw [← pow_add, show 3 * L + L = 4 * L by omega]
    _ ≤ ((2 : ℝ) ^ L) ^ 5 := h4

lemma mul_sub_mul_norm_le (w w' u u' : ℂ) :
    ‖w' * u' - w * u‖ ≤ ‖w‖ * ‖u' - u‖ + ‖w' - w‖ * ‖u‖ + ‖w' - w‖ * ‖u' - u‖ := by
  have h : w' * u' - w * u = w * (u' - u) + (w' - w) * u + (w' - w) * (u' - u) := by ring
  rw [h]
  calc ‖w * (u' - u) + (w' - w) * u + (w' - w) * (u' - u)‖
      ≤ ‖w * (u' - u) + (w' - w) * u‖ + ‖(w' - w) * (u' - u)‖ := norm_add_le _ _
    _ ≤ ‖w * (u' - u)‖ + ‖(w' - w) * u‖ + ‖(w' - w) * (u' - u)‖ :=
        add_le_add_right (norm_add_le _ _) _
    _ = ‖w‖ * ‖u' - u‖ + ‖w' - w‖ * ‖u‖ + ‖w' - w‖ * ‖u' - u‖ := by simp only [norm_mul]

/-- Stronger error bound `1 / R ^ 41` for the weighted sum approximation. -/
theorem head_error_strong {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ 1 / R ^ 190)
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ 1 / R ^ 170) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 41 := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hcard : ((48 * L + 1 : ℕ) : ℝ) ≤ R ^ 5 := hR.symm ▸ card_le_pow_five hL
  have hsum :
      ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
        (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤
        (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) +
        ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) +
        ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) := by
    rw [← sum_sub_distrib]
    calc ‖∑ h ∈ range (48 * L + 1), (w' h * u' h - w h * u h)‖
        ≤ ∑ h ∈ range (48 * L + 1), ‖w' h * u' h - w h * u h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ range (48 * L + 1),
            (‖w h‖ * (1 / R ^ 170) + (1 / R ^ 190) * R ^ 5 +
              (1 / R ^ 190) * (1 / R ^ 170)) := by
          refine sum_le_sum fun h hh => ?_
          calc ‖w' h * u' h - w h * u h‖
              ≤ ‖w h‖ * ‖u' h - u h‖ + ‖w' h - w h‖ * ‖u h‖ +
                  ‖w' h - w h‖ * ‖u' h - u h‖ := mul_sub_mul_norm_le _ _ _ _
            _ ≤ ‖w h‖ * (1 / R ^ 170) + (1 / R ^ 190) * R ^ 5 +
                  (1 / R ^ 190) * (1 / R ^ 170) := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul_of_nonneg_left (hdu h hh) (norm_nonneg _)
                · exact mul_le_mul (hdw h hh) (hu h hh) (norm_nonneg _) (by positivity)
                · exact mul_le_mul (hdw h hh) (hdu h hh) (norm_nonneg _) (by positivity)
      _ = (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) +
          ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) +
          ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) := by
          simp only [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
          ring
  have ht1 : (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) ≤ 2 / R ^ 42 := by
    have hpow : (2 : ℝ) ^ (128 * L + 1) = 2 * R ^ 128 := by
      rw [hR, pow_succ, ← pow_mul, mul_comm L 128, mul_comm]
    calc (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170)
        ≤ (2 : ℝ) ^ (128 * L + 1) * (1 / R ^ 170) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 2 * R ^ 128 * (1 / R ^ 170) := by rw [hpow]
      _ = 2 / R ^ 42 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
  have ht2 : ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) ≤ 1 / R ^ 42 := by
    calc ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5)
        ≤ R ^ 5 * ((1 / R ^ 190) * R ^ 5) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / R ^ 180 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
      _ ≤ 1 / R ^ 42 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num))
  have ht3 : ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) ≤ 1 / R ^ 42 := by
    calc ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170))
        ≤ R ^ 5 * ((1 / R ^ 190) * (1 / R ^ 170)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / R ^ 355 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
      _ ≤ 1 / R ^ 42 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num))
  calc ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
        (∑ h ∈ range (48 * L + 1), w h * u h)‖
      ≤ 2 / R ^ 42 + 1 / R ^ 42 + 1 / R ^ 42 :=
        hsum.trans (add_le_add (add_le_add ht1 ht2) ht3)
    _ = 4 / R ^ 42 := by ring
    _ ≤ R / R ^ 42 := div_le_div_of_nonneg_right hR4 (by positivity)
    _ = 1 / R ^ 41 := by
        have : R ≠ 0 := hRpos.ne'
        field_simp

/-- Main total error bound `1 / R ^ 24` for the weighted sum over `0 .. 48 * L`. -/
theorem head_error {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ 1 / R ^ 190)
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ 1 / R ^ 170) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 24 := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  exact (head_error_strong hL hR w w' u u' hw hu hdw hdu).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num)))

/-- Equivalent formulation using negative integer powers `R ^ (-190 : ℤ)` and `R ^ (-170 : ℤ)`. -/
theorem head_error_zpow {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ R ^ (-190 : ℤ))
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ R ^ (-170 : ℤ)) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 24 := by
  refine head_error hL hR w w' u u' hw hu (fun h hh => ?_) (fun h hh => ?_)
  · have h := hdw h hh
    rwa [show (-190 : ℤ) = -((190 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_one_div] at h
  · have h := hdu h hh
    rwa [show (-170 : ℤ) = -((170 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_one_div] at h

end HeadError

end UnitHeadError

-- ===== SoftmaxSums.lean =====
section UnitSoftmaxSums
/-!
# Softmax Unnormalized Sum Recovery via Reference Positions

Consider `N` positions split into:
* active positions `j ∈ active` with logit `t j ≤ 0` and value `v j`, and
* `b > 0` reference positions with logit `0`, value `0`, and reference indicator `1`,
  satisfying `b ≥ N / 3`.

The softmax partition function is `Z = b + ∑ j ∈ active, exp (t j)`. A softmax head returning
the value coordinate `u = (∑ j ∈ active, exp (t j) * v j) / Z` and the reference-indicator
coordinate `a = b / Z` satisfies:
1. `b * u / a = ∑ j ∈ active, exp (t j) * v j` (exact unnormalized sum recovery),
2. `1 / 3 ≤ a ≤ 1`, and
3. a perturbation stability bound on `b * u' / a' - b * u / a` for perturbed `(u', a')`.
-/

namespace SoftmaxSums

section Definitions

variable {ι : Type*}

/-- The desired unnormalized weighted sum over active positions: `∑ j ∈ active, exp (t j) * v j`. -/
noncomputable def unnormSum (active : Finset ι) (t v : ι → ℝ) : ℝ :=
  ∑ j ∈ active, Real.exp (t j) * v j

/-- The total softmax weight of active positions: `∑ j ∈ active, exp (t j)`. -/
noncomputable def activeWeight (active : Finset ι) (t : ι → ℝ) : ℝ :=
  ∑ j ∈ active, Real.exp (t j)

/-- The softmax partition function `Z = b + ∑ j ∈ active, exp (t j)`. -/
noncomputable def partitionFn (active : Finset ι) (t : ι → ℝ) (b : ℝ) : ℝ :=
  b + activeWeight active t

/-- The softmax value coordinate `u = (∑ j ∈ active, exp (t j) * v j) / Z`. -/
noncomputable def softmaxValue (active : Finset ι) (t v : ι → ℝ) (b : ℝ) : ℝ :=
  unnormSum active t v / partitionFn active t b

/-- The softmax reference-indicator coordinate `a = b / Z`. -/
noncomputable def softmaxRef (active : Finset ι) (t : ι → ℝ) (b : ℝ) : ℝ :=
  b / partitionFn active t b

end Definitions

section BasicBounds

variable {ι : Type*}

lemma activeWeight_nonneg (active : Finset ι) (t : ι → ℝ) :
    0 ≤ activeWeight active t :=
  Finset.sum_nonneg fun j _ => le_of_lt (Real.exp_pos (t j))

lemma activeWeight_le_card {active : Finset ι} {t : ι → ℝ}
    (ht : ∀ j ∈ active, t j ≤ 0) :
    activeWeight active t ≤ (active.card : ℝ) := by
  calc
    activeWeight active t = ∑ j ∈ active, Real.exp (t j) := rfl
    _ ≤ ∑ _j ∈ active, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact Real.exp_le_one_iff.mpr (ht j hj)
    _ = (active.card : ℝ) := by simp

lemma partitionFn_ge_ref (active : Finset ι) (t : ι → ℝ) (b : ℝ) :
    b ≤ partitionFn active t b := by
  unfold partitionFn
  linarith [activeWeight_nonneg active t]

lemma partitionFn_pos {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    0 < partitionFn active t b :=
  lt_of_lt_of_le hb (partitionFn_ge_ref active t b)

lemma partitionFn_ne_zero {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    partitionFn active t b ≠ 0 :=
  ne_of_gt (partitionFn_pos hb)

lemma partitionFn_le_add_card {active : Finset ι} {t : ι → ℝ} {b : ℝ}
    (ht : ∀ j ∈ active, t j ≤ 0) :
    partitionFn active t b ≤ b + (active.card : ℝ) := by
  unfold partitionFn
  linarith [activeWeight_le_card ht]

lemma softmaxRef_pos {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    0 < softmaxRef active t b :=
  div_pos hb (partitionFn_pos hb)

lemma softmaxRef_le_one {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    softmaxRef active t b ≤ 1 := by
  unfold softmaxRef
  exact (div_le_one (partitionFn_pos hb)).2 (partitionFn_ge_ref active t b)

/-- Lower bound `1 / 3 ≤ a` when `t j ≤ 0` on active positions and `b ≥ N / 3`
where `N = active.card + b`. -/
lemma one_third_le_softmaxRef {active : Finset ι} {t : ι → ℝ} {b N : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b) :
    (1 : ℝ) / 3 ≤ softmaxRef active t b := by
  unfold softmaxRef
  have hZpos : 0 < partitionFn active t b := partitionFn_pos hb
  have hZle : partitionFn active t b ≤ 3 * b := by
    have h1 : partitionFn active t b ≤ b + (active.card : ℝ) := partitionFn_le_add_card ht
    linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hZpos]
  linarith

/-- Combined bounds `1 / 3 ≤ a ≤ 1`. -/
theorem softmaxRef_bounds {active : Finset ι} {t : ι → ℝ} {b N : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b) :
    (1 : ℝ) / 3 ≤ softmaxRef active t b ∧ softmaxRef active t b ≤ 1 :=
  ⟨one_third_le_softmaxRef hb ht hN hfrac, softmaxRef_le_one hb⟩

/-- Exact recovery of the unnormalized sum: `b * u / a = ∑ j ∈ active, exp (t j) * v j`. -/
theorem recover_unnormSum {active : Finset ι} {t v : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    b * softmaxValue active t v b / softmaxRef active t b = unnormSum active t v := by
  unfold softmaxValue softmaxRef
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hZ0 : partitionFn active t b ≠ 0 := partitionFn_ne_zero hb
  field_simp [hb0, hZ0]

end BasicBounds

section PartitionForm

variable {ι : Type*} [DecidableEq ι]

/-- Partition function over the disjoint union `active ∪ ref` when active positions have
logits `t j` and reference positions have logit `0`. -/
lemma partitionFn_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t : ι → ℝ) :
    (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      partitionFn active t (ref.card : ℝ) := by
  rw [Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active, Real.exp (if j ∈ active then t j else 0)) = activeWeight active t := by
    unfold activeWeight
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  have href :
      (∑ j ∈ ref, Real.exp (if j ∈ active then t j else 0)) = (ref.card : ℝ) := by
    have hmem : ∀ j ∈ ref, j ∉ active := fun j hj =>
      Finset.disjoint_right.mp hdisj hj
    calc
      (∑ j ∈ ref, Real.exp (if j ∈ active then t j else 0))
          = ∑ _j ∈ ref, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [hmem j hj]
      _ = (ref.card : ℝ) := by simp
  rw [hact, href, partitionFn, add_comm]

/-- Softmax value coordinate over the disjoint union `active ∪ ref` when reference positions
carry value `0`. -/
lemma softmaxValue_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t v : ι → ℝ) :
    (∑ j ∈ active ∪ ref,
        Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) /
      (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      softmaxValue active t v (ref.card : ℝ) := by
  rw [partitionFn_eq_union_sum hdisj t, Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) =
        unnormSum active t v := by
    unfold unnormSum
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  have href :
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : j ∉ active := Finset.disjoint_right.mp hdisj hj
    simp [hnot]
  rw [hact, href, add_zero, softmaxValue]

/-- Softmax reference-indicator coordinate over the disjoint union `active ∪ ref`. -/
lemma softmaxRef_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t : ι → ℝ) :
    (∑ j ∈ active ∪ ref,
        Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) /
      (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      softmaxRef active t (ref.card : ℝ) := by
  rw [partitionFn_eq_union_sum hdisj t, Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : j ∉ ref := Finset.disjoint_left.mp hdisj hj
    simp [hnot]
  have href :
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) =
        (ref.card : ℝ) := by
    calc
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0))
          = ∑ _j ∈ ref, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hnot : j ∉ active := Finset.disjoint_right.mp hdisj hj
            simp [hj, hnot]
      _ = (ref.card : ℝ) := by simp
  rw [hact, href, zero_add, softmaxRef]

/-- Full split-position theorem: for a disjoint split `active ∪ ref` of `N` positions with
`b = ref.card > 0`, `b ≥ N / 3`, and `t j ≤ 0` on active positions, the softmax head outputs
`u` and `a` satisfy `b * u / a = ∑ j ∈ active, exp (t j) * v j` and `1 / 3 ≤ a ≤ 1`. -/
theorem split_softmax_recovery {active ref : Finset ι} {N : ℕ} {t v : ι → ℝ}
    (hdisj : Disjoint active ref)
    (hcard : (active ∪ ref).card = N)
    (hb : 0 < ref.card)
    (hfrac : (N : ℝ) / 3 ≤ (ref.card : ℝ))
    (ht : ∀ j ∈ active, t j ≤ 0) :
    let b : ℝ := (ref.card : ℝ)
    let Z : ℝ := ∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)
    let u : ℝ :=
      (∑ j ∈ active ∪ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) / Z
    let a : ℝ :=
      (∑ j ∈ active ∪ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) / Z
    b * u / a = unnormSum active t v ∧ (1 : ℝ) / 3 ≤ a ∧ a ≤ 1 := by
  intro b Z u a
  have hb_real : (0 : ℝ) < b := by
    dsimp [b]
    exact_mod_cast hb
  have hu : u = softmaxValue active t v b := softmaxValue_eq_union_sum hdisj t v
  have ha : a = softmaxRef active t b := softmaxRef_eq_union_sum hdisj t
  have hN : (active.card : ℝ) + b = (N : ℝ) := by
    have hsum : active.card + ref.card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, hcard]
    dsimp [b]
    exact_mod_cast hsum
  rw [hu, ha]
  refine ⟨recover_unnormSum hb_real, ?_⟩
  exact softmaxRef_bounds hb_real ht hN hfrac

end PartitionForm

section Stability

/-- Exact perturbation identity for the ratio `b * u / a`. -/
lemma ratio_sub_identity {b u a u' a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    b * u' / a' - b * u / a =
      (b * (u' - u) - (b * u / a) * (a' - a)) / a' := by
  field_simp [ha, ha']
  ring

/-- General stability bound for the ratio `b * u' / a'` when `0 ≤ b` and `0 < a'`. -/
theorem ratio_stability {b u a u' a' : ℝ}
    (hb : 0 ≤ b) (ha : a ≠ 0) (ha' : 0 < a') :
    |b * u' / a' - b * u / a| ≤
      (b * |u' - u| + |b * u / a| * |a' - a|) / a' := by
  rw [ratio_sub_identity ha (ne_of_gt ha'), abs_div, abs_of_pos ha']
  refine div_le_div_of_nonneg_right ?_ (le_of_lt ha')
  calc
    |b * (u' - u) - (b * u / a) * (a' - a)|
        ≤ |b * (u' - u)| + |(b * u / a) * (a' - a)| := abs_sub _ _
    _ = b * |u' - u| + |b * u / a| * |a' - a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb]

/-- Stability bound when `1 / 3 ≤ a` and `|a' - a| ≤ ε_a < 1 / 3`. -/
theorem ratio_stability_of_lower_bound {b u a u' a' ε_u ε_a : ℝ}
    (hb : 0 ≤ b)
    (ha : (1 : ℝ) / 3 ≤ a)
    (hu' : |u' - u| ≤ ε_u)
    (ha' : |a' - a| ≤ ε_a)
    (hε : ε_a < (1 : ℝ) / 3) :
    |b * u' / a' - b * u / a| ≤
      (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) := by
  have ha_pos : 0 < a := by linarith
  have hlow_pos : 0 < (1 : ℝ) / 3 - ε_a := by linarith
  have ha'_ge : (1 : ℝ) / 3 - ε_a ≤ a' := by
    have h1 : -(a' - a) ≤ |a' - a| := neg_le_abs (a' - a)
    linarith
  have ha'_pos : 0 < a' := lt_of_lt_of_le hlow_pos ha'_ge
  have hmain := ratio_stability (u := u) (u' := u') hb (ne_of_gt ha_pos) ha'_pos
  have hnum_nonneg : 0 ≤ b * |u' - u| + |b * u / a| * |a' - a| := by
    positivity
  have hnum_le :
      b * |u' - u| + |b * u / a| * |a' - a| ≤ b * ε_u + |b * u / a| * ε_a := by
    have h1 : b * |u' - u| ≤ b * ε_u := mul_le_mul_of_nonneg_left hu' hb
    have h2 : |b * u / a| * |a' - a| ≤ |b * u / a| * ε_a :=
      mul_le_mul_of_nonneg_left ha' (abs_nonneg _)
    linarith
  calc
    |b * u' / a' - b * u / a|
        ≤ (b * |u' - u| + |b * u / a| * |a' - a|) / a' := hmain
    _ ≤ (b * |u' - u| + |b * u / a| * |a' - a|) / ((1 : ℝ) / 3 - ε_a) :=
      div_le_div_of_nonneg_left hnum_nonneg hlow_pos ha'_ge
    _ ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hlow_pos)

/-- Explicit factor-`6` stability corollary when `1 / 3 ≤ a` and `|a' - a| ≤ 1 / 6`. -/
theorem ratio_stability_six {b u a u' a' ε_u ε_a : ℝ}
    (hb : 0 ≤ b)
    (ha : (1 : ℝ) / 3 ≤ a)
    (hu' : |u' - u| ≤ ε_u)
    (ha' : |a' - a| ≤ ε_a)
    (hε : ε_a ≤ (1 : ℝ) / 6) :
    |b * u' / a' - b * u / a| ≤ 6 * (b * ε_u + |b * u / a| * ε_a) := by
  have hε_lt : ε_a < (1 : ℝ) / 3 := by linarith
  have h := ratio_stability_of_lower_bound hb ha hu' ha' hε_lt
  have hnum_nonneg : 0 ≤ b * ε_u + |b * u / a| * ε_a := by
    have hεu : 0 ≤ ε_u := le_trans (abs_nonneg _) hu'
    have hεa : 0 ≤ ε_a := le_trans (abs_nonneg _) ha'
    positivity
  have hdenom : (1 : ℝ) / 6 ≤ (1 : ℝ) / 3 - ε_a := by linarith
  calc
    |b * u' / a' - b * u / a|
        ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) := h
    _ ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 6) :=
      div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hdenom
    _ = 6 * (b * ε_u + |b * u / a| * ε_a) := by ring

/-- Applied stability bound for the recovered unnormalized sum under perturbed softmax outputs. -/
theorem recover_unnormSum_stability {ι : Type*} {active : Finset ι} {t v : ι → ℝ}
    {b N u' a' ε_u ε_a : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b)
    (hu' : |u' - softmaxValue active t v b| ≤ ε_u)
    (ha' : |a' - softmaxRef active t b| ≤ ε_a)
    (hε : ε_a < (1 : ℝ) / 3) :
    |b * u' / a' - unnormSum active t v| ≤
      (b * ε_u + |unnormSum active t v| * ε_a) / ((1 : ℝ) / 3 - ε_a) := by
  have hrec := recover_unnormSum (active := active) (t := t) (v := v) hb
  have ha := one_third_le_softmaxRef hb ht hN hfrac
  have hstab :=
    ratio_stability_of_lower_bound (le_of_lt hb) ha hu' ha' hε
  simpa [hrec] using hstab

end Stability

end SoftmaxSums

end UnitSoftmaxSums

-- ===== Transforms.lean =====
/-!
An entire row of an approximate character transform. Complex values stand for
two signed real coordinates. The lemmata cover both rounds of the construction.
-/
noncomputable section UnitTransforms
open Finset PhaseKernel Match3 SoftmaxSums
namespace Transforms
variable {J : Type*} [Fintype J] {M L : ℕ}

def logit (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  -h * angle L M a.val b.val

def moment (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (h : ℕ) : ℂ :=
  ∑ j, (Real.exp (logit L a (b j) h) : ℂ) * v j

def transform (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) : ℂ :=
  ∑ h ∈ range (48*L+1), weight L h * moment L a b v h

def exact [NeZero M] (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) : ℂ :=
  ∑ j, ZMod.stdAddChar (a * b j) * v j

theorem score_nonpos (a b : ZMod M) (L h : ℕ) : logit L a b h ≤ 0 := by
  unfold logit angle
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

theorem expanded (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) :
    transform L a b v = ∑ j, kernel L M a.val (b j).val * v j := by
  simp only [transform, moment, mul_sum, kernel, sum_mul, logit, mul_assoc]
  rw [sum_comm]

theorem transform_error [NeZero M] (hL : 0 < L) (hM : M ≤ 2^L)
    (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (V : ℝ) (hv : ∀ j, ‖v j‖ ≤ V) :
    ‖transform L a b v - exact a b v‖ ≤
      (Fintype.card J : ℝ) * ((1 / ((2:ℝ)^L)^10) * V) := by
  rw [expanded, exact, ← sum_sub_distrib]
  have hh : ∀ j, ‖kernel L M a.val (b j).val - ZMod.stdAddChar (a * b j)‖ ≤
        1 / ((2:ℝ)^L)^10 := by
    intro j
    have hp := kernel_error (b := (b j).val) (M:=M) hL ((ZMod.val_lt a).trans_le hM)
    simpa only [ZMod.natCast_zmod_val, ← pow_mul, Nat.mul_comm L 10] using hp
  calc
    _ ≤ ∑ _ : J, (1 / ((2:ℝ)^L)^10) * V := by
      apply norm_sum_le_of_le
      intro j _
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hh j) (hv j) (norm_nonneg _) (by positivity)
    _ = _ := by simp

theorem moment_bound (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (V : ℝ)
    (hv : ∀ j, ‖v j‖ ≤ V) (h : ℕ) :
    ‖moment L a b v h‖ ≤ (Fintype.card J : ℝ) * V := by
  unfold moment
  calc
    _ ≤ ∑ _ : J, V := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (score_nonpos _ _ _ _))).trans (hv j)
    _ = _ := by simp

/-- Recombining split reference heads on any finite disjoint cover yields
the same unnormalized moment as a single conceptual sum. -/
def recovered (g : Finset J) (t : J → ℝ) (v : J → ℂ) (b : ℝ) : ℂ :=
  let a := softmaxRef g t b
  let realPart := b * softmaxValue g t (fun j => (v j).re) b / a
  let imagPart := b * softmaxValue g t (fun j => (v j).im) b / a
  (realPart : ℂ) + (imagPart : ℂ) * Complex.I

omit [Fintype J] in
lemma recovered_eq (g : Finset J) (t : J → ℝ) (v : J → ℂ) {b : ℝ} (hb : 0 < b) :
    recovered g t v b = ∑ j ∈ g, (Real.exp (t j) : ℂ) * v j := by
  unfold recovered
  dsimp only
  rw [recover_unnormSum hb, recover_unnormSum hb]
  unfold unnormSum
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← mul_add, Complex.re_add_im]

theorem head_pair [DecidableEq J] (g₀ g₁ : Finset J) (hg : Disjoint g₀ g₁)
    (cover : g₀ ∪ g₁ = univ) (hb₀ : 0 < (#g₀ : ℝ)) (hb₁ : 0 < (#g₁ : ℝ))
    (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (h : ℕ) :
    recovered g₀ (fun j => logit L a (b j) h) v (#g₁) +
    recovered g₁ (fun j => logit L a (b j) h) v (#g₀) = moment L a b v h := by
  rw [recovered_eq _ _ _ hb₁, recovered_eq _ _ _ hb₀, ← sum_union hg, cover]
  rfl

/-- Recovered moments and coefficients at finite accuracy. The hypotheses
bound errors after the division and the final local products respectively. -/
theorem row_roundoff {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (a : ZMod M) (b : J → ZMod M) (v : J → ℂ)
    (w' u' : ℕ → ℂ) (y : ℂ)
    (hu : ∀ h ∈ range (48*L+1), ‖moment L a b v h‖ ≤ R^5)
    (hw' : ∀ h ∈ range (48*L+1), ‖w' h - weight L h‖ ≤ 1/R^190)
    (hu' : ∀ h ∈ range (48*L+1), ‖u' h - moment L a b v h‖ ≤ 1/R^170)
    (hy : ‖y - ∑ h ∈ range (48*L+1), w' h * u' h‖ ≤ 1/R^24) :
    ‖y - transform L a b v‖ ≤ 2/R^24 := by
  have hz := HeadError.head_error hL hR _ w' _ u' (weight_budget L) hu hw' hu'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ h ∈ range (48*L+1), w' h * u' h) _).trans ?_
  exact (add_le_add hy hz).trans_eq (by ring)

end Transforms

end UnitTransforms

-- ===== FixedScores.lean =====
/-!
Quantized real exponentials for a sequence of length N with alphabet size M.
A score is the dot product of a bit query multiplied by the quantized slope
and an integer key vector of reduced doubles. Hence that dot product already
lies on the fixed-point grid. The final scalar exponential is truncated.
-/
noncomputable section UnitFixedScores
open BinaryPhase Transforms PhaseKernel Grid Finset
namespace FixedScores
variable {M L : ℕ}

def slope (L M h : ℕ) : ℝ := -(h:ℝ) / (4 * L * M)

def score (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  q R (slope L M h) * binaryPhaseSum L M a.val b.val

def mass (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  q R (Real.exp (score R L a b h))

theorem dot (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) :
    score R L a b h = ∑ k ∈ range L,
      (q R (slope L M h) * (bit a.val k : ℝ)) * (((2^k * b.val) % M : ℕ) : ℝ) := by
  unfold score binaryPhaseSum
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, mul_assoc]

theorem slope_nonpos (L M h : ℕ) : slope L M h ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

theorem mass_nonneg {R : ℝ} (hr : 4 ≤ R) (a b : ZMod M) (h : ℕ) :
    0 ≤ mass R L a b h :=
  q_nonneg hr (Real.exp_pos _).le

theorem mass_error [NeZero M] {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hM : M ≤ 2^L) (a b : ZMod M) (h : ℕ) :
    |mass R L a b h - Real.exp (logit L a b h)| ≤ R^3 / R^192 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hp : 0 < R := by linarith
  have hs := (q_le hr (slope L M h)).trans (slope_nonpos _ _ _)
  have hs' : score R L a b h ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hs (by positivity)
  have hb : (binaryPhaseSum L M a.val b.val : ℝ) ≤ R^2 := by
    rw [hR]
    have hnat := (binaryPhaseSum_le (a:=a.val) (b:=b.val) (L:=L) (NeZero.pos M)).trans
      (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=L)).le hM)
    rw [pow_two]
    exact_mod_cast hnat
  have ht : logit L a b h = slope L M h * (binaryPhaseSum L M a.val b.val:ℝ) := by
    unfold logit slope angle
    ring
  have hd : |score R L a b h - logit L a b h| ≤ 1/R^192 * R^2 := by
    rw [ht, score, ← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (binaryPhaseSum L M a.val b.val))]
    exact mul_le_mul (q_err hr _) hb (Nat.cast_nonneg _) (by positivity)
  have h1 := q_err hr (Real.exp (score R L a b h))
  have h2 := (ExpGrid.exp_lipschitz_nonpos hs' (score_nonpos a b L h)).trans hd
  refine (abs_sub_le _ (Real.exp (score R L a b h)) _).trans ((add_le_add h1 h2).trans ?_)
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ R - 4 by linarith) (sq_nonneg R)]

end FixedScores

end UnitFixedScores

-- ===== Coord.lean =====
section UnitCoord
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

end UnitCoord

-- ===== Margins.lean =====
section UnitMargins
namespace Margins

private lemma inv_pow_anti {R : ℝ} (hr : 4 ≤ R) {a b : ℕ} (h : a ≤ b) :
    (R ^ b)⁻¹ ≤ (R ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) a) (pow_le_pow_right₀ (by linarith) h)

private lemma inv_pow_le_four {R : ℝ} (hr : 4 ≤ R) (k : ℕ) :
    (R ^ k)⁻¹ ≤ ((4 : ℝ) ^ k)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hr k)

theorem first {R n : ℝ} (hr : 4 ≤ R) (hn : n ≤ R) :
    2/R^24 + n*(1/R^10) ≤ 1/R^8 := by
  have hR : 0 < R := by linarith
  have h1 : (R ^ 24)⁻¹ ≤ (R ^ 9)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : n * (1 / R ^ 10) ≤ R * (1 / R ^ 10) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  have h3 : R * (1 / R ^ 10) = (R ^ 9)⁻¹ := by field_simp
  have h4 : 3 * (R ^ 9)⁻¹ ≤ (R ^ 8)⁻¹ := by
    have : 3 * (R ^ 9)⁻¹ ≤ R * (R ^ 9)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hEq : R * (R ^ 9)⁻¹ = (R ^ 8)⁻¹ := by field_simp
    linarith
  simp only [div_eq_mul_inv] at h2 h3 ⊢
  linarith

theorem size {R : ℝ} (hr : 4 ≤ R) :
    (R + 1/R^8)^2 + 1/R^8 ≤ 4*R^2 := by
  have h1 : 0 ≤ 1 / R ^ 8 := by positivity
  have h2 : 1 / R ^ 8 ≤ 1 := by
    simpa [div_eq_mul_inv] using inv_pow_anti hr (a := 0) (b := 8) (by norm_num)
  nlinarith

theorem second {R : ℝ} (hr : 4 ≤ R) :
    2/R^23 + (1/R^10)*(4*R^2) ≤ 1/R^5 := by
  have hR : 0 < R := by linarith
  have h1 : (R ^ 23)⁻¹ ≤ (R ^ 8)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : (1 / R ^ 10) * (4 * R ^ 2) = 4 * (R ^ 8)⁻¹ := by field_simp
  have h3 : (6 : ℝ) ≤ R ^ 3 := by nlinarith
  have h4 : 6 * (R ^ 8)⁻¹ ≤ R ^ 3 * (R ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : R ^ 3 * (R ^ 8)⁻¹ = (R ^ 5)⁻¹ := by field_simp
  rw [h2]
  simp only [div_eq_mul_inv]
  linarith

theorem total {R n : ℝ} (hr : 4 ≤ R) (hn : n ≤ R) :
    1/R^5 + (1/R^8 + 1/R^8*(2*n + 1/R^8)) < 1/2 := by
  have hR : 0 < R := by linarith
  have h0 : 1 / R ^ 8 ≤ 1 := by
    simpa [div_eq_mul_inv] using inv_pow_anti hr (a := 0) (b := 8) (by norm_num)
  have h1 : 1 / R ^ 8 * (2 * n + 1 / R ^ 8) ≤ 1 / R ^ 8 * (2 * R + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 1 / R ^ 8 * (2 * R + 1) = 2 * (R ^ 7)⁻¹ + (R ^ 8)⁻¹ := by field_simp
  have h3 : (R ^ 8)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h4 : (R ^ 7)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h5 : (R ^ 5)⁻¹ ≤ ((4 : ℝ) ^ 5)⁻¹ := inv_pow_le_four hr 5
  have h6 : ((4 : ℝ) ^ 5)⁻¹ = 1 / 1024 := by norm_num
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

theorem extra {R : ℝ} (hr : 4 ≤ R) :
    3/R^5 + 2/R^6 + 2/R^192 < 1/2 := by
  have h1 : (R ^ 6)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : (R ^ 192)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h3 : (R ^ 5)⁻¹ ≤ ((4 : ℝ) ^ 5)⁻¹ := inv_pow_le_four hr 5
  have h4 : ((4 : ℝ) ^ 5)⁻¹ = 1 / 1024 := by norm_num
  simp only [div_eq_mul_inv]
  linarith

end Margins

end UnitMargins

-- ===== TwoRound.lean =====
/-!
Two character transforms joined by pointwise squaring. All arithmetic errors
are measured against the *finite sums of real exponentials*, not against an
oracle for a Fourier transform. Thus the phase approximation is included.
-/
noncomputable section UnitTwoRound
open Finset PhaseKernel Match3 Transforms
namespace TwoRound
variable {N M L : ℕ} [NeZero M]

def first (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  transform L r x (fun _ => 1)

def last (L : ℕ) (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) : ℂ :=
  transform L (x i) id B / (M:ℂ)

theorem first_error (hL : 0 < L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (r : ZMod M) :
    ‖first L x r - spectrum x r‖ ≤ (N:ℝ) * (1 / ((2:ℝ)^L)^10) := by
  have ht := transform_error hL hM r x (fun _ => 1) 1 (fun _ => by simp)
  simpa only [first, Transforms.exact, Match3.spectrum, mul_one, Fintype.card_fin, mul_comm r] using ht

theorem last_error (hL : 0 < L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) (V : ℝ) (hv : ∀ r, ‖B r‖ ≤ V) :
    ‖last L x i B - readout B (x i)‖ ≤ (1 / ((2:ℝ)^L)^10) * V := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have ht := transform_error hL hM (x i) id B V hv
  rw [last, readout, ← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
  simpa only [ZMod.card, Transforms.exact, id_eq] using ht

/-- One statement for both the mathematical map and all sufficiently accurate
implementations. The three error hypotheses are the two complete row maps
(excluding their analytic errors) and the intervening complex square. -/
theorem robust_count {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (A B : ZMod M → ℂ) (Y : ℂ)
    (h₁ : ∀ r, ‖A r - first L x r‖ ≤ 2/R^24)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ 1/R^8)
    (h₃ : ‖Y - last L x i B‖ ≤ 2/R^23) :
    ‖Y - (count x i : ℂ)‖ < 1/2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hN
  have hl : 0 < L := by omega
  have hA : ∀ r, ‖A r - spectrum x r‖ ≤ 1/R^8 := by
    intro r
    have hf := first_error hl hM x r
    rw [← hR] at hf
    exact (norm_sub_le_norm_sub_add_norm_sub _ (first L x r) _).trans
      ((add_le_add (h₁ r) hf).trans (Margins.first hr hn))
  have hB : ∀ r, ‖B r‖ ≤ 4*R^2 := by
    intro r
    have hs : ‖A r‖ ≤ R + 1/R^8 := by
      linarith [spectrum_bound x r, norm_sub_norm_le (A r) (spectrum x r), hA r]
    have hq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have hd := (norm_sub_norm_le (B r) ((A r)^2)).trans (h₂ r)
    rw [norm_pow] at hd
    linarith [Margins.size hr]
  have hlast := last_error hl hM x i B _ hB
  rw [← hR] at hlast
  have hY := (norm_sub_le_norm_sub_add_norm_sub Y (last L x i B) _).trans
    ((add_le_add h₃ hlast).trans (Margins.second hr))
  exact (total_error x i A B Y _ _ _ hA h₂ hY).trans_lt (Margins.total hr hn)

theorem robust_decision {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (A B : ZMod M → ℂ) (Y : ℂ)
    (h₁ : ∀ r, ‖A r - first L x r‖ ≤ 2/R^24)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ 1/R^8)
    (h₃ : ‖Y - last L x i B‖ ≤ 2/R^23) :
    1 / 2 < Y.re ↔ ∃ j k, x i + x j + x k = 0 :=
  threshold x i Y (robust_count hL hR hN hM x i A B Y h₁ h₂ h₃)

/-- No numerical hypotheses. These are the finite real-exponential sums
above, with real arithmetic. See the robust version for perturbations. -/
theorem decision (hL : 2 ≤ L) (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) :
    1 / 2 < (last L x i (fun r => (first L x r)^2)).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  apply robust_decision hL rfl hN hM x i (first L x) (fun r => (first L x r)^2)
  all_goals simp only [sub_self, norm_zero]
  all_goals first | positivity | intro; positivity

end TwoRound

end UnitTwoRound

-- ===== Packing.lean =====
/-!
Packing residues of `ZMod` across `N` token positions.
-/

noncomputable section UnitPacking
open Finset
namespace Packing

/-- Summing over `ZMod M` equals summing over `range M` via `Nat` casts. -/
lemma sum_zmod_eq_sum_range {M : ℕ} [NeZero M] (g : ZMod M → ℂ) :
    ∑ x : ZMod M, g x = ∑ k ∈ range M, g (k : ZMod M) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (k : ZMod M))]
  refine Fintype.sum_equiv
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun k => (k.val : ZMod M)
      left_inv := fun x => ZMod.natCast_zmod_val x
      right_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
    g (fun k => g (k.val : ZMod M)) (fun x => ?_)
  simp

/-- Summing a function over `ZMod (2 * N)` equals summing pairs `g(p)` and `g(N + p)`
over the `N` positions `p : Fin N`. -/
theorem sum_zmod_two_mul {N : ℕ} [NeZero N] (g : ZMod (2 * N) → ℂ) :
    ∑ x : ZMod (2 * N), g x =
      ∑ p : Fin N, (g ((p : ℕ) : ZMod (2 * N)) + g ((N + p : ℕ) : ZMod (2 * N))) := by
  rw [sum_zmod_eq_sum_range, show range (2 * N) = range (N + N) by rw [two_mul],
    sum_range_add, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range]

private lemma sum_range_mul_eq (f : ℕ → ℂ) (C N : ℕ) :
    ∑ k ∈ range (C * N), f k =
      ∑ c ∈ range C, ∑ p ∈ range N, f (p + c * N) := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.add_comm]

/-- General packing of `ZMod M` into `N` positions with `C` channels (`C * N ≥ M`),
placing `0` when `p + c * N ≥ M`. -/
theorem sum_zmod_packed {M C N : ℕ} [NeZero M] (hM : M ≤ C * N) (g : ZMod M → ℂ) :
    ∑ x : ZMod M, g x =
      ∑ p : Fin N, ∑ c : Fin C,
        if (p : ℕ) + (c : ℕ) * N < M then g (((p : ℕ) + (c : ℕ) * N : ℕ) : ZMod M) else 0 := by
  have h1 :
      ∑ k ∈ range (C * N), (if k < M then g (k : ZMod M) else 0) =
        ∑ k ∈ range M, g (k : ZMod M) := by
    have hsplit : C * N = M + (C * N - M) := (Nat.add_sub_of_le hM).symm
    rw [hsplit, sum_range_add]
    have hfirst :
        ∑ k ∈ range M, (if k < M then g (k : ZMod M) else 0) =
          ∑ k ∈ range M, g (k : ZMod M) :=
      sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
    have hsecond :
        ∑ k ∈ range (C * N - M), (if M + k < M then g ((M + k : ℕ) : ZMod M) else 0) = 0 :=
      sum_eq_zero fun k _ => if_neg (by linarith)
    rw [hfirst, hsecond, add_zero]
  rw [sum_zmod_eq_sum_range, ← h1, sum_range_mul_eq, sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]

end Packing

end UnitPacking

-- ===== Packed.lean =====
/-!
The physical summation indices in each attention layer range over Fin N.
All C slots are parallel features. The only condition on C is C*N ≥ M.
This file treats the analytic (real-valued) score and the input value retained
at its own position. The perturbation theorem covers implementation error.
-/
noncomputable section UnitPacked
open Finset PhaseKernel Transforms
namespace Packed
variable {N M C L : ℕ}

structure Split (N : ℕ) where
  left : Finset (Fin N)
  right : Finset (Fin N)
  disjoint : Disjoint left right
  cover : left ∪ right = univ
  leftpos : 0 < (#left : ℝ)
  rightpos : 0 < (#right : ℝ)

def heads (g : Split N) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  ∑ h ∈ range (48*L + 1), weight L h *
    (recovered g.left (fun j => logit L a (b j) h) v (#g.right) +
     recovered g.right (fun j => logit L a (b j) h) v (#g.left))

theorem heads_eq (g : Split N) (L : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    heads g L a b v = transform L a b v := by
  unfold heads transform
  refine sum_congr rfl fun h _ => ?_
  rw [head_pair _ _ g.disjoint g.cover g.leftpos g.rightpos]

def indexOf (p : Fin N) (c : Fin C) : ℕ := p.val + c.val * N

def channel {N : ℕ} (L : ℕ) (a : ZMod M) (v : ZMod M → ℂ) (c : Fin C) : ℂ :=
  transform L a (fun p : Fin N => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then v (indexOf p c : ZMod M) else 0)

theorem channels_eq [NeZero M] (hc : M ≤ C * N) (L : ℕ) (a : ZMod M) (v : ZMod M → ℂ) :
    ∑ c : Fin C, channel (N:=N) L a v c = transform L a id v := by
  simp only [channel, expanded, id_eq]
  rw [Packing.sum_zmod_packed hc (fun j => kernel L M a.val (ZMod.val j) * v j), sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun c _ => ?_
  unfold indexOf
  split <;> simp

def raw (g : Split N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  (∑ c : Fin C, heads g L (x i) (fun p => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then
       (heads g L (indexOf p c : ZMod M) x (fun _ => 1))^2 else 0)) / (M:ℂ)

theorem raw_eq [NeZero M] (g : Split N) (hc : M ≤ C*N) (L : ℕ)
    (x : Fin N → ZMod M) (i : Fin N) :
    raw g L C x i = TwoRound.last L x i (fun r => (TwoRound.first L x r)^2) := by
  simp only [raw, heads_eq, TwoRound.last, TwoRound.first]
  rw [← channels_eq hc]
  rfl

/-- Exact decisions from two rounds of packed, normalized real-score heads. -/
theorem decision [NeZero M] (g : Split N) (hL : 2 ≤ L) (hN : N ≤ 2^L)
    (hM : M ≤ 2^L) (hc : M ≤ C*N) (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (raw g L C x i).re ↔ ∃ j k, x i + x j + x k = 0 := by
  rw [raw_eq g hc]
  exact TwoRound.decision hL hN hM x i

/-- Add the C channel errors, divide by M, and account for the final rounding.
The last hypothesis is a bound on local rounding after adding exact-grid words. -/
theorem merge [NeZero M] {R : ℝ} (hr : 4 ≤ R) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) (out : Fin C → ℂ) (y : ℂ)
    (h : ∀ c, ‖out c - channel (N:=N) L (x i) B c‖ ≤ 2/R^24)
    (hy : ‖y - (∑ c, out c) / (M:ℂ)‖ ≤ 2/R^24) :
    ‖y - TwoRound.last L x i B‖ ≤ 2/R^23 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp : 0 < R := by linarith
  have hs : ‖(∑ c, out c)/(M:ℂ) - TwoRound.last L x i B‖ ≤ 2/R^24 := by
    rw [TwoRound.last, ← channels_eq hc, ← sub_div, ← sum_sub_distrib, norm_div,
      Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
    calc
      _ ≤ ∑ _ : Fin C, (2:ℝ)/R^24 := norm_sum_le_of_le _ (fun c _ => h c)
      _ = (C:ℝ) * (2/R^24) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ c, out c) / (M:ℂ)) _).trans
    ((add_le_add hy hs).trans ?_)
  field_simp
  linarith

end Packed

end UnitPacked

-- ===== Balanced.lean =====
/-! Public position split used by both attention layers. -/
noncomputable section UnitBalanced
open Finset
namespace Balanced

structure Groups (N : ℕ) extends Packed.Split N where
  left_big : N ≤ 3 * #left
  right_big : N ≤ 3 * #right

variable {N : ℕ}

def halves (hn : 2 ≤ N) : Groups N := by
  let g := Iio (⟨N/2, by omega⟩ : Fin N)
  have hl : #g = N/2 := Fin.card_Iio _
  have hr : #gᶜ = N - N/2 := by rw [card_compl, Fintype.card_fin, hl]
  refine ⟨⟨g, gᶜ, ?_, union_compl g, ?_, ?_⟩, ?_, ?_⟩
  · exact disjoint_compl_right
  · rw [Nat.cast_pos]; omega
  · rw [Nat.cast_pos]; omega
  · change N ≤ 3 * #g
    omega
  · change N ≤ 3 * #gᶜ
    omega

theorem card_pair (g : Groups N) : #g.left + #g.right = N := by
  rw [← card_union_of_disjoint g.disjoint, g.cover, card_fin]

theorem one_le {s : Finset (Fin N)} (h : 0 < (#s : ℝ)) : 1 ≤ (#s : ℝ) := by
  rw [Nat.cast_pos] at h
  exact_mod_cast h

end Balanced

end UnitBalanced

-- ===== FixedHeads.lean =====
/-!
All-rounding version of a pair of softmax heads, including the two signed
value coordinates and the reference flag. Products inside the local map can
be computed exactly on twice as many fractional bits and then truncated.
-/
noncomputable section UnitFixedHeads
open Finset Grid Transforms FixedScores Balanced PhaseKernel
namespace FixedHeads
variable {N M L : ℕ} {R : ℝ}

def coord (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e v : Fin N → ℝ) : ℝ :=
  let D := b + ∑ j ∈ s, e j
  let p := fun j => q R (e j / D)
  let a := b * q R (1 / D)
  let u := ∑ j ∈ s, q R (p j * v j)
  q R (b * u / a)

theorem coord_err (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ}
    (hb : 1 ≤ b) (hn : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b)
    {t v e : Fin N → ℝ}
    (ht : ∀ j, t j ≤ 0) (hv : ∀ j, |v j| ≤ 4*R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    |coord R s b e v - SoftmaxSums.unnormSum s t v| ≤ R^13/R^192 := by
  let D := b + ∑ j ∈ s, e j
  let p := fun j => q R (e j / D)
  let a := b * q R (1 / D)
  let u := ∑ j ∈ s, q R (p j * v j)
  refine Coord.bound (p:=p) (a:=a) (r:=u) (e:=e) hr hb hn hf (fun j _ => ht j)
    (fun j _ => hv j) (fun j _ => he0 j) (fun j _ => he j)
    (fun j _ => q_err hr _) ?_ ?_ (q_err hr _)
  · change |b * q R (1 / D) - b / D| ≤ b / R^192
    rw [show b / D = b * (1 / D) by ring, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ b by linarith)]
    exact (mul_le_mul_of_nonneg_left (q_err hr _) (by linarith : 0 ≤ b)).trans_eq (by ring)
  · unfold u
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, (1:ℝ) / R^192 := sum_le_sum fun _ _ => q_err hr _
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

def side (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e : Fin N → ℝ)
    (v : Fin N → ℂ) : ℂ :=
  (coord R s b e (fun j => (v j).re) : ℂ) +
  (coord R s b e (fun j => (v j).im) : ℂ) * Complex.I

theorem side_err (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ}
    (hb : 1 ≤ b) (hn : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b)
    {t e : Fin N → ℝ} {v : Fin N → ℂ}
    (ht : ∀ j, t j ≤ 0) (hv : ∀ j, ‖v j‖ ≤ 4*R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    ‖side R s b e v - recovered s t v b‖ ≤ R^13/R^192 + R^13/R^192 := by
  have hu := coord_err hr hb hn hf ht (v:=fun j => (v j).re)
    (fun j => (Complex.abs_re_le_norm _).trans (hv j)) he0 he
  have hw := coord_err hr hb hn hf ht (v:=fun j => (v j).im)
    (fun j => (Complex.abs_im_le_norm _).trans (hv j)) he0 he
  have bp : 0 < b := by linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa [side, recovered, SoftmaxSums.recover_unnormSum bp] using add_le_add hu hw

def approxMoment (g : Groups N) (R : ℝ) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (h : ℕ) : ℂ :=
  let e := fun j => mass R L a (b j) h
  side R g.left (#g.right) e v + side R g.right (#g.left) e v

theorem moment_err [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4 * R^2) (h : ℕ) :
    ‖approxMoment g R L a b v h - moment L a b v h‖ ≤ 1/R^170 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hp : 0 < R := by linarith
  have hc : (#g.left:ℝ) + #g.right = (N:ℝ) := by exact_mod_cast card_pair g
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have hl : (N:ℝ) ≤ 3 * (#g.left:ℝ) := by exact_mod_cast g.left_big
  have hr' : (N:ℝ) ≤ 3 * (#g.right:ℝ) := by exact_mod_cast g.right_big
  have hu := side_err (s:=g.left) hr (one_le g.rightpos) (by linarith) (by linarith)
    (fun j => score_nonpos a (b j) L h) hv
    (fun j => mass_nonneg hr a (b j) h) (fun j => mass_error hL hR hm a (b j) h)
  have hw := side_err (s:=g.right) hr (one_le g.leftpos) (by linarith) (by linarith)
    (fun j => score_nonpos a (b j) L h) hv
    (fun j => mass_nonneg hr a (b j) h) (fun j => mass_error hL hR hm a (b j) h)
  rw [← head_pair g.left g.right g.disjoint g.cover g.leftpos g.rightpos]
  unfold approxMoment
  dsimp only
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hu hw).trans ?_)
  have h9 : 4 ≤ R^9 := hr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by decide))
  field_simp
  linarith

end FixedHeads

end UnitFixedHeads

-- ===== FixedRow.lean =====
/-! A complete fixed-point transform row, prior to the pointwise square. -/
noncomputable section UnitFixedRow
open Finset Grid PhaseKernel Transforms Balanced FixedHeads
namespace FixedRow
variable {R : ℝ} {L N M : ℕ}

def run (g : Groups N) (R : ℝ) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), qc R (weight L h) * approxMoment g R L a b v h)

lemma eps {d : ℕ} (hr : 4 ≤ R) (hd : d ≤ 190) :
    2/R^192 ≤ 1/R^d := by
  have h1 : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  calc
    _ ≤ R/R^192 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 1/R^191 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega))

lemma weight_err (hr : 4 ≤ R) (z : ℂ) :
    ‖qc R z - z‖ ≤ 1/R^190 := (qc_err hr z).trans (eps hr le_rfl)

theorem error [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*R^2) :
    ‖run g R L a b v - transform L a b v‖ ≤ 2/R^24 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have hmom : ∀ h, ‖moment L a b v h‖ ≤ R^5 := by
    intro h
    have hb := moment_bound (L:=L) a b v _ hv h
    rw [Fintype.card_fin] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_right hn' (show 0 ≤ 4*R^2 by positivity)).trans ?_)
    calc
      _ = 4 * R^3 := by ring
      _ ≤ R^2 * R^3 := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by linarith) 3)
      _ = R^5 := by ring
  exact row_roundoff hL hR a b v (fun h => qc R (weight L h))
    (approxMoment g R L a b v) _ (fun h _ => hmom h) (fun _ _ => weight_err hr _)
    (fun h _ => moment_err g hL hR hn hm a b v hv h) ((qc_err hr _).trans (eps hr (by decide)))

end FixedRow

end UnitFixedRow

-- ===== FixedMatch.lean =====
/-!
Main correctness result for the fully specified dyadic formulas.
N token rows with positions, two layers, C channels. Each channel has
two groups of 48*L+1 heads. The sole local access to the input value
in layer two can be implemented by the copy operation below.
-/
noncomputable section UnitFixedMatch
open Finset Grid Balanced FixedRow Packed Match3
namespace FixedMatch
variable {N M L C : ℕ} {R : ℝ}

def stageOne (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  run g R L r x (fun _ => 1)

def square (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  qc R ((stageOne g R L x r)^2)

def stageTwo (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (i : Fin N)
    (c : Fin C) : ℂ :=
  run g R L (x i) (fun p => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then square g R L x (indexOf p c : ZMod M) else 0)

def result (g : Groups N) (R : ℝ) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  qc R ((∑ c : Fin C, stageTwo g R L x i c) / (M:ℂ))

theorem first_stage [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖stageOne g R L x r - TwoRound.first L x r‖ ≤ 2/R^24 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  exact FixedRow.error g hL hR hn hm r x _ (fun _ => by rw [norm_one]; nlinarith)

theorem square_size [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖square g R L x r‖ ≤ 4*R^2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have he := TwoRound.first_error (by omega : 0 < L) hm x r
  rw [← hR] at he
  have hA := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (first_stage g hL hR hn hm x r) he).trans (Margins.first hr hn'))
  have hnorm : ‖stageOne g R L x r‖ ≤ R + 1/R^8 := by
    linarith [spectrum_bound x r, norm_sub_norm_le (stageOne g R L x r) (Match3.spectrum x r)]
  have hq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hd := (norm_sub_norm_le (square g R L x r) ((stageOne g R L x r)^2)).trans
    ((qc_err hr _).trans (eps hr (show 8 ≤ 190 by decide)))
  rw [norm_pow] at hd
  linarith [Margins.size hr]

theorem second_stage [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (i : Fin N) (c : Fin C) :
    ‖stageTwo g R L x i c - channel (N:=N) L (x i) (square g R L x) c‖ ≤ 2/R^24 := by
  unfold stageTwo channel
  apply FixedRow.error g hL hR hn hm
  intro j
  split
  · exact square_size g hL hR hn hm x _
  · rw [norm_zero]; positivity

/-- All positions are within half a unit of the exact ordered pair count. -/
theorem count_error [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖result g R L C x i - (count x i : ℂ)‖ < 1/2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  apply TwoRound.robust_count hL hR hn hm x i (stageOne g R L x) (square g R L x)
  · exact first_stage g hL hR hn hm x
  · intro r
    exact (qc_err hr _).trans (eps hr (by decide))
  · exact merge hr hc hc' x i _ _ _ (second_stage g hL hR hn hm x i)
      ((qc_err hr _).trans ((eps hr (show 24 ≤ 190 by decide)).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))))

/-- The finite-precision formula for arbitrary allowed channel counts. -/
theorem decision [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (result g R L C x i).re ↔ ∃ j k, x i + x j + x k = 0 :=
  threshold x i _ (count_error g hL hR hn hm hc hc' x i)

/-- Public N determines everything. No unspecified approximation hypotheses. -/
def bits (N : ℕ) := max 2 (Nat.clog 2 (2*N))

theorem two_slots [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (result (halves hn) ((2:ℝ)^bits N) (bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  have hL : 2 ≤ bits N := le_max_left _ _
  have hM : 2*N ≤ 2 ^ bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact decision (halves hn) hL rfl (by omega) hM le_rfl (by omega) x i

/-- An additional head with score -192 L (i-j)^2 has exactly the identity
mass matrix after truncation, so its normalized weights also equal identity. -/
theorem copy (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (i : Fin N)
    (v : Fin N → ℝ) :
    let a := fun j : Fin N => q R (Real.exp (-192 * (L : ℝ) * ((i.val : ℝ) - (j.val : ℝ))^2))
    (∑ j, a j * v j) / (∑ j, a j) = v i := by
  dsimp only
  simp only [q_exp_indicator hL hR, Fin.val_inj]
  simp

end FixedMatch

end UnitFixedMatch

-- ===== FullHead.lean =====
/-!
Finite-precision softmax attention head over all `N` token positions, and its
exact equivalence under a disjoint partition `(g, r)` of `univ` to the masked
coordinate formula `FixedHeads.coord`.
-/

noncomputable section UnitFullHead
open Grid Finset FixedHeads

namespace FullHead

def head {N : ℕ} (R : ℝ) (t v : Fin N → ℝ) : ℝ :=
  let e := fun j => q R (Real.exp (t j))
  let Z := ∑ j, e j
  ∑ j, q R (q R (e j / Z) * v j)

private theorem q_zero (R : ℝ) : q R 0 = 0 := by
  simp [q]

private theorem q_idem {R : ℝ} (h : q R 1 = 1) (x : ℝ) : q R (q R x) = q R x := by
  have hR : R ^ 192 ≠ 0 := by
    intro h0
    simp [q, h0] at h
  unfold q
  rw [div_mul_cancel₀ _ hR, Int.floor_intCast]

theorem grid_one (L : ℕ) : q ((2:ℝ)^L) 1 = 1 := by
  unfold q
  rw [one_mul]
  have hint : ((2 : ℝ) ^ L) ^ 192 = (((2 ^ L) ^ 192 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hint, Int.floor_natCast, Int.cast_natCast]
  exact div_self (by positivity)

theorem masked {N : ℕ} (R : ℝ) (h : q R 1 = 1) (g r : Finset (Fin N))
    (hd : Disjoint g r) (hc : g ∪ r = univ) (t v : Fin N → ℝ) :
    let s := fun j => if j ∈ g then t j else 0
    let b : ℝ := (r.card : ℝ)
    q R (b * head R s (fun j => if j ∈ g then v j else 0) /
      head R s (fun j => if j ∈ g then 0 else 1)) =
    FixedHeads.coord R g b (fun j => q R (Real.exp (t j))) v := by
  intro s b
  let e : Fin N → ℝ := fun j => q R (Real.exp (t j))
  let es : Fin N → ℝ := fun j => q R (Real.exp (s j))
  let D : ℝ := b + ∑ j ∈ g, e j
  have hes_g : ∀ j ∈ g, es j = e j := by
    intro j hj
    simp [es, e, s, hj]
  have hes_r : ∀ j ∈ r, es j = 1 := by
    intro j hj
    have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
    simp [es, s, hjg, h]
  have hZ : ∑ j : Fin N, es j = D := by
    rw [← hc, sum_union hd, sum_congr rfl hes_g, sum_congr rfl hes_r, sum_const,
      nsmul_eq_mul, mul_one, add_comm]
  have hnum : head R s (fun j => if j ∈ g then v j else 0) =
      ∑ j ∈ g, q R (q R (e j / D) * v j) := by
    unfold head
    change ∑ j : Fin N, q R (q R (es j / ∑ k : Fin N, es k) * (if j ∈ g then v j else 0)) = _
    rw [hZ, ← hc, sum_union hd]
    have hg : ∑ j ∈ g, q R (q R (es j / D) * (if j ∈ g then v j else 0)) =
        ∑ j ∈ g, q R (q R (e j / D) * v j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hes_g j hj, if_pos hj]
    have hr : ∑ j ∈ r, q R (q R (es j / D) * (if j ∈ g then v j else 0)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
      rw [if_neg hjg, mul_zero, q_zero]
    rw [hg, hr, add_zero]
  have hden : head R s (fun j => if j ∈ g then 0 else 1) = b * q R (1 / D) := by
    unfold head
    change ∑ j : Fin N, q R (q R (es j / ∑ k : Fin N, es k) * (if j ∈ g then 0 else 1)) = _
    rw [hZ, ← hc, sum_union hd]
    have hg : ∑ j ∈ g, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [if_pos hj, mul_zero, q_zero]
    have hr : ∑ j ∈ r, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = b * q R (1 / D) := by
      have hterm : ∀ j ∈ r, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = q R (1 / D) := by
        intro j hj
        have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
        rw [hes_r j hj, if_neg hjg, mul_one, q_idem h]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    rw [hg, hr, zero_add]
  rw [hnum, hden]
  rfl

end FullHead

end UnitFullHead

-- ===== Network.lean =====
/-!
End-to-end formula for the two rounds. All communication is via FullHead.head,
which takes an N-vector of dot-product scores and an N-vector of values.
Real heads with identical scores are coordinates of one vector-valued head.
The stored position may equivalently be copied along with the original token.

Fixed-point grid truncation is exact in this formalization. The conversion
to matrices, allocation of coordinates, and integer range count are described
in the accompanying note.
-/
noncomputable section UnitNetwork
open Finset Grid FullHead FixedScores BinaryPhase Balanced Packed
namespace Network
variable {N M C L : ℕ} {R : ℝ}

def logits (g : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (j : Fin N) : ℝ :=
  ∑ t ∈ range L,
    (q R (slope L M h) * (bit a.val t : ℝ)) *
    (if j ∈ g then (((2^t * (b j).val) % M : ℕ) : ℝ) else 0)

theorem logits_eq (g : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) :
    logits g R L h a b = fun j => if j ∈ g then score R L a (b j) h else 0 := by
  funext j
  by_cases hj : j ∈ g <;> simp [logits, hj, FixedScores.dot]

/-- A coordinate of one normalized head followed by row-local recovery. -/
def component (g r : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℝ) : ℝ :=
  let t := logits g R L h a b
  let z := head R t (fun j => if j ∈ g then 0 else 1)
  let y := head R t (fun j => if j ∈ g then v j else 0)
  q R ((#r:ℝ) * y / z)

def pair (g r : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  (component g r R L h a b (fun j => (v j).re) : ℂ) +
  (component g r R L h a b (fun j => (v j).im) : ℂ) * Complex.I

theorem pair_eq (g r : Finset (Fin N)) (hd : Disjoint g r) (hc : g ∪ r = univ)
    (ho : q R 1 = 1) (L h : ℕ) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    pair g r R L h a b v = FixedHeads.side R g (#r)
      (fun j => mass R L a (b j) h) v := by
  have he : ∀ u : Fin N → ℝ, component g r R L h a b u = FixedHeads.coord R g (#r)
      (fun j => mass R L a (b j) h) u := by
    intro u
    unfold component
    rw [logits_eq]
    exact masked R ho g r hd hc (fun j => score R L a (b j) h) u
  simp only [pair, he, FixedHeads.side]

def bank (g : Groups N) (R : ℝ) (L : ℕ)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), qc R (PhaseKernel.weight L h) *
    (pair g.left g.right R L h a b v + pair g.right g.left R L h a b v))

theorem bank_eq (g : Groups N) (ho : q R 1 = 1) (L : ℕ)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    bank g R L a b v = FixedRow.run g R L a b v := by
  have hswap : g.right ∪ g.left = univ := by rw [union_comm, g.cover]
  simp only [bank, pair_eq _ _ g.disjoint g.cover ho,
    pair_eq _ _ g.disjoint.symm hswap ho, FixedRow.run, FixedHeads.approxMoment]

def keep (L : ℕ) (i : Fin N) (x : Fin N → ℕ) : ℕ :=
  ⌊head ((2:ℝ)^L) (fun j : Fin N => -192 * (L:ℝ) * ((i.val:ℝ) - j.val)^2)
      (fun j => (x j:ℝ))⌋₊

theorem truncate_nat (L a : ℕ) : q ((2:ℝ)^L) a = a := by
  unfold q
  have he : ((2:ℝ)^L)^192 = (((2^L)^192 : ℕ) : ℝ) := by push_cast; rfl
  rw [he, ← Nat.cast_mul, Int.floor_natCast, Int.cast_natCast, Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)]

theorem keep_eq (hL : 2 ≤ L) (i : Fin N) (x : Fin N → ℕ) : keep L i x = x i := by
  simp only [keep, head, q_exp_indicator hL rfl, Fin.val_inj]
  have hz : q ((2:ℝ)^L) 0 = 0 := by simp [q]
  simp only [sum_ite_eq, mem_univ, if_true, div_one]
  rw [sum_eq_single i]
  · simp [grid_one, truncate_nat]
  · intro j _ h
    simp [Ne.symm h, hz]
  · simp

/-- A real-data row with C frequency slots. The square is local. -/
def middle (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (p : Fin N) (c : Fin C) : ℂ :=
  let R := (2:ℝ)^L
  let r := keep L p Fin.val + c.val * N
  if r < M then qc R ((bank g R L (indexOf p c : ZMod M) x (fun _ => 1))^2) else 0

/-- The 2nd bank uses only locally retained data and first-layer results. -/
def compute (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  let R := (2:ℝ)^L
  let a : ZMod M := (keep L i (fun j => (x j).val) : ZMod M)
  qc R ((∑ c : Fin C, bank g R L a
    (fun p => ((keep L p Fin.val + c.val * N : ℕ) : ZMod M))
    (fun p => middle g L x p c)) / (M:ℂ))

theorem compute_eq [NeZero M] (g : Groups N) (hL : 2 ≤ L)
    (x : Fin N → ZMod M) (i : Fin N) :
    compute g L C x i = FixedMatch.result g ((2:ℝ)^L) L C x i := by
  simp only [compute, middle, keep_eq hL, ZMod.natCast_zmod_val, bank_eq g (grid_one L),
    FixedMatch.result, FixedMatch.stageTwo, FixedMatch.square, FixedMatch.stageOne, indexOf]

theorem all_moduli [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L) (hn' : N ≤ 2^L)
    (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M) (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (compute (halves hn) L C x i).re ↔ ∃ j k, x i + x j + x k = 0 := by
  rw [compute_eq _ hL]
  exact FixedMatch.decision _ hL rfl hn' hm hc hc' x i

/-- Main theorem. Two frequency slots at every position suffice for modulus 2N. -/
theorem match3 [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (compute (halves hn) (FixedMatch.bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  rw [compute_eq _ (show 2 ≤ FixedMatch.bits N from le_max_left _ _)]
  exact FixedMatch.two_slots hn x i

end Network

end UnitNetwork

-- ===== SparseLayer.lean =====
noncomputable section UnitSparseLayer
namespace SparseLayer
open Finset

def select {I : Type} [DecidableEq I] (i : I) (c : ℝ) : I → ℝ :=
  fun k => if k = i then c else 0

def project {I : Type} [Fintype I] (x a : I → ℝ) : ℝ :=
  ∑ i, x i * a i

@[simp] theorem project_select {I : Type} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (i : I) (c : ℝ) :
    project x (select i c) = x i * c := by
  simp [project, select]

@[simp] theorem project_zero {I : Type} [Fintype I] (x : I → ℝ) :
    project x (fun _ => 0) = 0 := by
  simp [project]

def layer {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H]
    (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (o : O) : ℝ :=
  ∑ h, FullHead.head R
    (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
    (fun j => project (X j) (V h o))

def route {I H O : Type} [DecidableEq H] (W : H → O → I → ℝ) (h : H) (o : H × O) : I → ℝ :=
  if h = o.1 then W h o.2 else fun _ => 0

theorem layer_route {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    (R : ℝ) (Q K : H → J → I → ℝ) (W : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (h : H) (o : O) :
    layer R Q K (route W) X i (h, o) =
      FullHead.head R
        (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
        (fun j => project (X j) (W h o)) := by
  unfold layer
  rw [Finset.sum_eq_single h]
  · simp [route]
  · intro h' _ hh'
    simp [route, hh', FullHead.head, Grid.q]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

end SparseLayer

end UnitSparseLayer

-- ===== RealHead.lean =====
noncomputable section UnitRealHead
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

end UnitRealHead

-- ===== PosFree.lean =====
/-!
Position-free matrix attention. All maps operate on one row, with no
index argument. The scalar primitive specifies where rounding occurs.
Matrices are square, and heads are summed before the next local map.
-/
noncomputable section UnitPosFree
namespace PosFree
open Finset SparseLayer

structure Primitive where
  eval : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  zero : ∀ {n : ℕ} (t : Fin n → ℝ), eval t (fun _ => 0) = 0

def exactMean (q : ℝ → ℝ) (hq : q 0 = 0) : Primitive where
  eval t v := q ((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j))
  zero t := by simp [hq]

def outputGrid (R : ℝ) := exactMean (Grid.q R) (by simp [Grid.q])

def fixed (R : ℝ) : Primitive where
  eval t v := FullHead.head R t v
  zero t := by simp [FullHead.head,Grid.q]

abbrev Row (F : Type) := F → ℝ

structure Block (F H : Type) where
  Q : H → F → Row F
  K : H → F → Row F
  V : H → F → Row F
  act : Row F → Row F

structure Model (F H : Type) where
  embed : ℕ → Row F
  blocks : List (Block F H)
  read : Row F → ℕ

variable {F H : Type} [Fintype F] [Fintype H] {n : ℕ}

def score (A : Block F H) (h : H) (u v : Row F) : ℝ :=
  ∑ a, project u (A.Q h a) * project v (A.K h a)

def coord (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (h : H) (o : F) :=
  P.eval (fun j => score A h (X i) (X j)) (fun j => project (X j) (A.V h o))

def raw (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :=
  ∑ h, coord P A X i h o

def step (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) :=
  A.act (raw P A X i)

def run (P : Primitive) : List (Block F H) → (Fin n → Row F) → Fin n → Row F
  | [], X => X
  | A::rest, X => run P rest (step P A X)

def output (P : Primitive) (T : Model F H) (x : Fin n → ℕ) (i : Fin n) :=
  T.read (run P T.blocks (T.embed ∘ x) i)

def cost (T : Model F H) (p : ℕ) :=
  Fintype.card F * p * Fintype.card H * T.blocks.length

theorem grid_eq (R : ℝ) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :
    raw (fixed R) A X i o = SparseLayer.layer R A.Q A.K A.V X i o := rfl

theorem boundary_eq (R : ℝ) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :
    raw (outputGrid R) A X i o =
      ∑ h, RealHead.head R (fun j => score A h (X i) (X j)) (fun j => project (X j) (A.V h o)) := rfl

end PosFree

end UnitPosFree

-- ===== TileBlocks.lean =====
/-!
Three independent copies of the same model executed in parallel.
The ordinary sum over heads is retained. Block-diagonal projections
ensure every coordinate receives only the heads for its own branch.
-/
noncomputable section UnitTileBlocks
namespace TileBlocks
open PosFree SparseLayer Finset
variable {F H : Type} {n : ℕ}

abbrev Lane := Fin 3
abbrev Wide (F : Type) := Lane × F

def part (x : Row (Wide F)) (b : Lane) : Row F := fun o => x (b,o)
def branch (X : Fin n → Row (Wide F)) (b : Lane) := fun i => part (X i) b

def mat (W : H → F → Row F) (h : Wide H) (o : Wide F) : Row (Wide F) :=
  fun u => if o.1 = h.1 ∧ u.1 = h.1 then W h.2 o.2 u.2 else 0

def tile (A : Block F H) : Block (Wide F) (Wide H) where
  Q := mat A.Q
  K := mat A.K
  V := mat A.V
  act x u := A.act (part x u.1) u.2

def parallel (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) :
    Model (Wide F) (Wide H) where
  embed x u := T.embed (e u.1 x) u.2
  blocks := T.blocks.map tile
  read x := f (fun w => T.read (part x w))

variable [Fintype F] [Fintype H]

omit [Fintype H] in
theorem projection (W : H → F → Row F) (x : Row (Wide F)) (h : Wide H) (o : Wide F) :
    project x (mat W h o) =
    if o.1 = h.1 then project (part x h.1) (W h.2 o.2) else 0 := by
  by_cases he : o.1 = h.1
  · simp only [project,mat,he,true_and,if_true,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem h.1 (mem_univ _)]
    · simp [part]
    · intro b _ hb; simp [hb]
  · simp [project,mat,he]

omit [Fintype H] in
theorem score_eq (A : Block F H) (h : Wide H) (x y : Row (Wide F)) :
    score (tile A) h x y = score A h.2 (part x h.1) (part y h.1) := by
  unfold score
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem h.1 (mem_univ _)]
  · simp only [tile,projection,if_true]
  · intro b _ hb
    simp [tile,projection,hb]

theorem raw_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide F)) (i : Fin n)
    (b : Lane) : part (raw P (tile A) X i) b = raw P A (branch X b) i := by
  funext o
  unfold part raw
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem b (mem_univ _)]
  · apply sum_congr rfl
    intro h _
    unfold coord
    simp only [score_eq,show (tile A).V = mat A.V by rfl,projection,if_true]
    rfl
  · intro a _ ha
    apply sum_eq_zero
    intro h _
    unfold coord
    simp only [show (tile A).V = mat A.V by rfl,projection,Ne.symm ha,if_false]
    exact P.zero _

theorem step_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide F)) (b : Lane) :
    branch (step P (tile A) X) b = step P A (branch X b) := by
  funext i
  change A.act (part (raw P (tile A) X i) b) = _
  rw [raw_eq]
  rfl

theorem run_eq (P : Primitive) (As : List (Block F H)) (X : Fin n → Row (Wide F)) (b : Lane) :
    branch (run P (As.map tile) X) b = run P As (branch X b) := by
  induction As generalizing X with
  | nil => rfl
  | cons A As ih => rw [List.map_cons, run, run, ih, step_eq]

theorem output_eq (P : Primitive) (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ)
    (x : Fin n → ℕ) (i : Fin n) :
    output P (parallel T e f) x i = f (fun w => output P T (e w ∘ x) i) := by
  let X := (parallel T e f).embed ∘ x
  apply congrArg f
  funext w
  change T.read (branch (run P (T.blocks.map tile) X) w i) = _
  rw [run_eq]
  rfl

theorem resources (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) (p : ℕ) :
    (parallel T e f).blocks.length = T.blocks.length ∧
      cost (parallel T e f) p = 9 * cost T p := by
  simp only [parallel,List.length_map,cost,Wide,Lane,Fintype.card_prod,Fintype.card_fin]
  exact ⟨trivial,by ring⟩

end TileBlocks

end UnitTileBlocks

-- ===== CountOracle.lean =====
/-!
The reduction only changes input symbols, never the number or identity of
rows. Its oracle gives exact counts for ordered pairs and a fixed policy
on indices. The two standard policies permit repetition or require three
different indices. No oracle observation of a particular witness is needed.
-/
noncomputable section UnitCountOracle
namespace CountOracle
open Finset
open scoped Classical
variable {N C : ℕ}

abbrev Rule (N : ℕ) := Fin N → Fin N → Fin N → Prop
abbrev Oracle (N : ℕ) := (Fin N → ℕ) → Fin N → ℕ

def policy (d : Bool) : Rule N := fun i j k => d = true → i ≠ j ∧ i ≠ k ∧ j ≠ k

def qty (r f : Rule N) (i : Fin N) := ∑ j, ∑ k, if r i j k ∧ f i j k then 1 else (0:ℕ)
def add (x : Fin N → ℕ) (i j k : Fin N) := x i + x j + x k

def spec (r : Rule N) (M : ℕ) (x : Fin N → ℕ) :=
  qty r (fun i j k => add x i j k % M = 0)

def implements (r : Rule N) (C : ℕ) (O : Oracle N) :=
  ∀ x : Fin N → ℕ, (∀ i, x i < C) → O x = spec r C x

def exactAt (r : Rule N) (x : Fin N → ℕ) (t : ℕ) :=
  qty r (fun i j k => add x i j k = t)

def hits (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) :=
  qty r (fun i j k => add x i j k % b = t % b)

def both (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :=
  qty r (fun i j k => add x i j k % b = t % b ∧ add x i j k % p = t % p)

theorem qty_union {I : Type} (U : Finset I) (r : Rule N) (f : I → Rule N) (g : Rule N)
    (i : Fin N) (he : ∀ j k, g i j k ↔ ∃! a, a ∈ U ∧ f a i j k) 
    (hf : ∀ a ∈ U, ∀ j k, f a i j k → g i j k) :
    ∑ a ∈ U, qty r (f a) i = qty r g i := by
  unfold qty
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  by_cases hr : r i j k
  · by_cases hg : g i j k
    · obtain ⟨a,⟨ha,ha'⟩,hu⟩ := (he j k).mp hg
      rw [sum_eq_single_of_mem a ha]
      · simp [hg,hr,ha']
      intro a' ha' he'
      exact if_neg fun h => he' (hu a' ⟨ha',h.2⟩)
    · rw [if_neg (fun h => hg h.2)]
      exact sum_eq_zero fun a ha => if_neg fun h => hg (hf a ha j k h.2)
  · simp [hr]

theorem mono {r f g : Rule N} (h : ∀ i j k, f i j k → g i j k)
    (i : Fin N) : qty r f i ≤ qty r g i := by
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro k _
  by_cases hf : r i j k ∧ f i j k
  · rw [if_pos hf,if_pos ⟨hf.1,h i j k hf.2⟩]
  · rw [if_neg hf]; exact Nat.zero_le _

theorem exact_le (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) (i : Fin N) :
    exactAt r x t i ≤ both r x t b p i :=
  mono (fun _ _ _ h => by simp only [h,and_self]) i

theorem wraps {M : ℕ} (r : Rule N) (x : Fin N → ℕ) (hx : ∀ j, x j < M)
    (i : Fin N) : ∑ w : Fin 3, exactAt r x (w.val*M) i = spec r M x i := by
  refine qty_union univ r (fun w : Fin 3 => fun i j k => add x i j k = w.val*M)
    (fun i j k => add x i j k % M = 0) i ?_ ?_
  · intro j k
    have hp : 0 < M := (Nat.zero_le _).trans_lt (hx i)
    have hv : add x i j k < 3*M := by unfold add; have := hx i; have := hx j; have := hx k; omega
    constructor
    · intro h
      have ha := Nat.div_add_mod (add x i j k) M
      rw [h,add_zero,mul_comm] at ha
      refine ⟨⟨add x i j k/M, (Nat.div_lt_iff_lt_mul hp).mpr hv⟩,⟨mem_univ _,ha.symm⟩,?_⟩
      intro b hb
      exact Fin.ext (mul_right_cancel₀ hp.ne' (hb.2.symm.trans ha.symm))
    · rintro ⟨a,⟨_,he⟩,_⟩
      simp [he]
  · intro w _ j k hw; simp [hw]

end CountOracle

end UnitCountOracle

-- ===== ReplicateCounts.lean =====
/-!
Replicating each of `n` rows `r` times projects `Fin (n * r)` onto `Fin n` with
uniform fibers of size `r`. Reindexing along `finProdFinEquiv` scales finite
sums by `r` and scales ordered modulo-`M` triple counts under the unrestricted
policy `policy false` by `r ^ 2`.
-/
noncomputable section UnitReplicateCounts
namespace ReplicateCounts
open Finset CountOracle
variable {n r : ℕ}

def proj (n r : ℕ) (a : Fin (n*r)) : Fin n := (finProdFinEquiv.symm a).1

theorem onto (hr : 0 < r) : Function.Surjective (proj n r) := by
  intro i
  refine ⟨finProdFinEquiv (i, ⟨0, hr⟩), ?_⟩
  simp [proj]

theorem sum {A : Type} [CommSemiring A] (f : Fin n → A) :
    (∑ a : Fin (n*r), f (proj n r a)) = (r:A) * ∑ i, f i := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [proj, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

theorem ordered (M : ℕ) (x : Fin n → ℕ) (a : Fin (n*r)) :
    spec (policy false) M (x ∘ proj n r) a = r^2 * spec (policy false) M x (proj n r a) := by
  simp only [spec, qty, policy, add, Function.comp_apply, Bool.false_eq_true,
    IsEmpty.forall_iff, true_and]
  have hinner : ∀ b : Fin (n*r),
      (∑ c : Fin (n*r), if (x (proj n r a) + x (proj n r b) + x (proj n r c)) % M = 0 then 1 else (0:ℕ)) =
      r * ∑ k : Fin n, if (x (proj n r a) + x (proj n r b) + x k) % M = 0 then 1 else (0:ℕ) := by
    intro b
    simpa only [Nat.cast_id] using
      (sum (r := r) (A := ℕ) (fun k : Fin n =>
        if (x (proj n r a) + x (proj n r b) + x k) % M = 0 then 1 else (0:ℕ)))
  simp_rw [hinner]
  have houter :=
    sum (r := r) (A := ℕ) (fun j : Fin n =>
      r * ∑ k : Fin n, if (x (proj n r a) + x j + x k) % M = 0 then 1 else (0:ℕ))
  simp only [Nat.cast_id] at houter
  rw [houter, ← mul_sum, ← mul_assoc, ← sq]

end ReplicateCounts

end UnitReplicateCounts

-- ===== GridReplication.lean =====
/-!
Replicating every token position `r` times in `FullHead.head` does NOT leave the
head output invariant on the unchanged `R^(-192)` grid. Instead, while the
exponentiated scores `q R (Real.exp (t j))` stay on the `R^(-192)` grid, both
the normalized attention weights and the weighted value terms are rounded with
`each r R`, which truncates to the coarser grid of step `r / R^192`
(scale `R^192 / r`).
-/

noncomputable section UnitGridReplication
open Grid Finset

namespace GridReplication

variable {n r : ℕ}

def each (r : ℕ) (R x : ℝ) : ℝ :=
  r * q R (x / r)

def compact (r : ℕ) (R : ℝ) (t v : Fin n → ℝ) : ℝ :=
  let e := fun j => q R (Real.exp (t j))
  let Z := ∑ j, e j
  ∑ j, each r R (each r R (e j / Z) * v j)

theorem replicate (hr : 0 < r) (R : ℝ) (t v : Fin n → ℝ)
    (π : Fin (n * r) → Fin n)
    (hπ : ∀ f : Fin n → ℝ, (∑ a, f (π a)) = (r : ℝ) * ∑ i, f i) :
    FullHead.head R (t ∘ π) (v ∘ π) = compact r R t v := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold FullHead.head compact
  dsimp only [Function.comp_apply]
  let e : Fin n → ℝ := fun j => q R (Real.exp (t j))
  let Z : ℝ := ∑ j, e j
  have hZ : (∑ a : Fin (n * r), q R (Real.exp (t (π a)))) = (r : ℝ) * Z := hπ e
  rw [hZ]
  have hsum :
      (∑ a : Fin (n * r), q R (q R (q R (Real.exp (t (π a))) / ((r : ℝ) * Z)) * v (π a))) =
        (r : ℝ) * ∑ j : Fin n, q R (q R (e j / ((r : ℝ) * Z)) * v j) :=
    hπ (fun j => q R (q R (e j / ((r : ℝ) * Z)) * v j))
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (r : ℝ) * q R (q R (e j / ((r : ℝ) * Z)) * v j) =
    each r R (each r R (e j / Z) * v j)
  unfold each
  have h1 : e j / Z / (r : ℝ) = e j / ((r : ℝ) * Z) := by
    rw [div_div, mul_comm]
  have h2 : (r : ℝ) * q R (e j / Z / (r : ℝ)) * v j / (r : ℝ) =
      q R (e j / ((r : ℝ) * Z)) * v j := by
    rw [h1, mul_assoc, mul_div_cancel_left₀ _ hr0]
  rw [h2]

theorem scale (hr : 0 < r) (R x : ℝ) :
    each r R x = (⌊x * (R ^ 192 / r)⌋ : ℝ) / (R ^ 192 / r) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold each q
  have harg : x / (r : ℝ) * R ^ 192 = x * (R ^ 192 / (r : ℝ)) := by ring
  rw [harg]
  by_cases hR : R ^ 192 = 0
  · simp [hR]
  · field_simp [hr0, hR]

end GridReplication

end UnitGridReplication

-- ===== ReplicateLayers.lean =====
/-!
A layer-by-layer simulation between models differing only in the
number of token copies. Exact normalized heads use the identical
arithmetic rule. Fixed grids require a change in two rounding steps.
-/
noncomputable section UnitReplicateLayers
namespace ReplicateLayers
open PosFree ReplicateCounts Finset
variable {F H : Type} {n r : ℕ} {P P' : Primitive}

def Mirrors (P P' : Primitive) (n r : ℕ) :=
  ∀ t v : Fin n → ℝ, P.eval (t ∘ proj n r) (v ∘ proj n r) = P'.eval t v

theorem boundary (q : ℝ → ℝ) (hq : q 0 = 0) (hr : 0 < r) :
    Mirrors (exactMean q hq) (exactMean q hq) n r := by
  intro t v
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have h₁ := ReplicateCounts.sum (r:=r) (fun i => Real.exp (t i) * v i)
  have h₂ := ReplicateCounts.sum (r:=r) (fun i => Real.exp (t i))
  simp only [exactMean,Function.comp_apply,h₁,h₂,mul_div_mul_left _ _ hr']

def compact (r : ℕ) (R : ℝ) : Primitive where
  eval t v := GridReplication.compact r R t v
  zero t := by simp [GridReplication.compact,GridReplication.each,Grid.q]

theorem grid (R : ℝ) (hr : 0 < r) :
    Mirrors (fixed R) (compact r R) n r := by
  intro t v
  exact GridReplication.replicate hr R t v _ (ReplicateCounts.sum (r:=r))

variable [Fintype F] [Fintype H]

omit [Fintype H] in
theorem coord_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F)
    (a : Fin (n*r)) (h : H) (o : F) :
    coord P A (X ∘ proj n r) a h o = coord P' A X (proj n r a) h o :=
  hp (fun j => score A h (X (proj n r a)) (X j)) (fun j => SparseLayer.project (X j) (A.V h o))

theorem raw_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F)
    (a : Fin (n*r)) :
    raw P A (X ∘ proj n r) a = raw P' A X (proj n r a) := by
  funext o
  exact sum_congr rfl (fun h _ => coord_eq hp A X a h o)

theorem step_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F) :
    step P A (X ∘ proj n r) = step P' A X ∘ proj n r := by
  funext a
  exact congrArg A.act (raw_eq hp A X a)

theorem run_eq (hp : Mirrors P P' n r) (As : List (Block F H)) (X : Fin n → Row F) :
    run P As (X ∘ proj n r) = run P' As X ∘ proj n r := by
  induction As generalizing X with
  | nil => rfl
  | cons A As ih => rw [run,run,step_eq hp,ih]

theorem output_eq (hp : Mirrors P P' n r) (T : Model F H) (x : Fin n → ℕ)
    (a : Fin (n*r)) : output P T (x ∘ proj n r) a = output P' T x (proj n r a) := by
  change T.read (run P T.blocks ((T.embed ∘ x) ∘ proj n r) a) = _
  rw [run_eq hp]
  rfl

end ReplicateLayers

end UnitReplicateLayers

-- ===== TraceWords.lean =====
/-!
Bookkeeping for the stored alphabet. It covers the Q/K/V matrices,
each embedded row, all projections, logits, returned coordinates and
sums across heads. The internal calculation of a primitive or a local
row map is outside this definition.
-/
noncomputable section UnitTraceWords
namespace TraceWords
open PosFree ReplicateCounts ReplicateLayers SparseLayer
variable {F H : Type} [Fintype F] [Fintype H] {n r : ℕ}
    {P P' : Primitive} {S : Finset ℝ}

def MatrixOK (S : Finset ℝ) (A : H → F → Row F) (X : Fin n → Row F) :=
  (∀ h o u, A h o u ∈ S) ∧ ∀ i h o, project (X i) (A h o) ∈ S

structure BlockOK (S : Finset ℝ) (P : Primitive) (A : Block F H) (X : Fin n → Row F) : Prop where
  q : MatrixOK S A.Q X
  k : MatrixOK S A.K X
  v : MatrixOK S A.V X
  logits : ∀ h i j, score A h (X i) (X j) ∈ S
  head : ∀ i h o, coord P A X i h o ∈ S
  sum : ∀ i o, raw P A X i o ∈ S

def Uses (S : Finset ℝ) (P : Primitive) : List (Block F H) → (Fin n → Row F) → Prop
  | [], X => ∀ i o, X i o ∈ S
  | A::rest, X => (∀ i o, X i o ∈ S) ∧ BlockOK S P A X ∧ Uses S P rest (step P A X)

def Fits (S : Finset ℝ) (P : Primitive) (T : Model F H) (n B : ℕ) :=
  ∀ x : Fin n → ℕ, (∀ i, x i < B) → Uses S P T.blocks (T.embed ∘ x)

omit [Fintype H] in
theorem matrix (hr : 0 < r) {W : H → F → Row F} {X : Fin n → Row F}
    (h : MatrixOK S W (X ∘ proj n r)) : MatrixOK S W X := by
  refine ⟨h.1,?_⟩
  intro i k o
  obtain ⟨a,rfl⟩ := onto hr i
  exact h.2 a k o

theorem block (hr : 0 < r) (hp : Mirrors P P' n r) {A : Block F H} {X : Fin n → Row F}
    (h : BlockOK S P A (X ∘ proj n r)) : BlockOK S P' A X := by
  refine ⟨matrix hr h.q,matrix hr h.k,matrix hr h.v,?_,?_,?_⟩
  · intro k i j
    obtain ⟨a,rfl⟩ := onto hr i
    obtain ⟨b,rfl⟩ := onto hr j
    exact h.logits k a b
  · intro i k o
    obtain ⟨a,rfl⟩ := onto hr i
    rw [← coord_eq hp A X a k o]
    exact h.head a k o
  · intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    rw [← raw_eq hp A X a]
    exact h.sum a o

theorem uses (hr : 0 < r) (hp : Mirrors P P' n r) (As : List (Block F H)) (X : Fin n → Row F)
    (h : Uses S P As (X ∘ proj n r)) : Uses S P' As X := by
  induction As generalizing X with
  | nil =>
    intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    exact h a o
  | cons A As ih =>
    rw [Uses,step_eq hp] at h
    rw [Uses]
    refine ⟨?_,block hr hp h.2.1,ih _ h.2.2⟩
    intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    exact h.1 a o

theorem fits (hr : 0 < r) (hp : Mirrors P P' n r) {T : Model F H} {B : ℕ}
    (h : Fits S P T (n*r) B) : Fits S P' T n B := by
  intro x hx
  exact uses hr hp _ _ (h (x ∘ proj n r) (fun j => hx _))

end TraceWords

end UnitTraceWords

-- ===== TileWords.lean =====
/-!
Bookkeeping for the stored alphabet under three-lane parallel tiling.
Every matrix entry, projection, logit, head coordinate, and head sum
matches one of the three branches or vanishes.
-/
noncomputable section UnitTileWords
namespace TileWords
open PosFree TraceWords TileBlocks
variable {F H : Type} [Fintype F] [Fintype H] {n B : ℕ} {P : Primitive} {S : Finset ℝ}

omit [Fintype H] in
theorem matrix (hz : (0 : ℝ) ∈ S) {W : H → F → Row F} {X : Fin n → Row (Wide F)}
    (h : ∀ b : Lane, MatrixOK S W (branch X b)) : MatrixOK S (mat W) X := by
  refine ⟨?_, ?_⟩
  · intro k o u
    unfold mat
    split_ifs
    · exact (h k.1).1 k.2 o.2 u.2
    · exact hz
  · intro i k o
    rw [TileBlocks.projection]
    split_ifs
    · exact (h k.1).2 i k.2 o.2
    · exact hz

theorem block (hz : (0 : ℝ) ∈ S) {A : Block F H} {X : Fin n → Row (Wide F)}
    (h : ∀ b : Lane, BlockOK S P A (branch X b)) : BlockOK S P (tile A) X := by
  refine ⟨matrix hz (fun b => (h b).q), matrix hz (fun b => (h b).k),
    matrix hz (fun b => (h b).v), ?_, ?_, ?_⟩
  · intro k i j
    rw [score_eq]
    exact (h k.1).logits k.2 i j
  · intro i k o
    unfold coord
    by_cases ho : o.1 = k.1
    · simp only [score_eq, show (tile A).V = mat A.V by rfl, TileBlocks.projection, ho, if_true]
      exact (h k.1).head i k.2 o.2
    · simp only [show (tile A).V = mat A.V by rfl, TileBlocks.projection, ho, if_false]
      rw [P.zero]
      exact hz
  · intro i o
    change part (raw P (tile A) X i) o.1 o.2 ∈ S
    rw [raw_eq]
    exact (h o.1).sum i o.2

theorem uses (hz : (0 : ℝ) ∈ S) (As : List (Block F H)) (X : Fin n → Row (Wide F))
    (h : ∀ b : Lane, Uses S P As (branch X b)) : Uses S P (As.map tile) X := by
  induction As generalizing X with
  | nil =>
    intro i o
    exact h o.1 i o.2
  | cons A As ih =>
    rw [List.map_cons, Uses]
    refine ⟨fun i o => (h o.1).1 i o.2, block hz (fun b => (h b).2.1), ih _ (fun b => ?_)⟩
    rw [step_eq]
    exact (h b).2.2

theorem fits (hz : (0 : ℝ) ∈ S) {T : Model F H} (h : Fits S P T n B)
    (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) {M : ℕ}
    (he : ∀ w x, x < M → e w x < B) :
    Fits S P (parallel T e f) n M := by
  intro x hx
  exact uses hz T.blocks _ (fun b => h (e b ∘ x) (fun i => he b (x i) (hx i)))

end TileWords

end UnitTileWords

-- ===== ReplicateDiagonal.lean =====
section UnitReplicateDiagonal
/-!
Splitting the distinct-index count `spec (policy true)` from the unrestricted
count `spec (policy false)` isolates the diagonal triples where at least two
indices coincide. Under `r`-fold replication via `proj`, the diagonal sum
scales linearly by `r`.
-/
namespace ReplicateDiagonal
noncomputable section
open CountOracle ReplicateCounts Finset
variable {n r : ℕ}

def diag (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :=
  (∑ j, if (x i + x i + x j) % M = 0 then 1 else (0:ℕ)) * 2 +
    ∑ j, if (x i + x j + x j) % M = 0 then 1 else (0:ℕ)

def selfHit (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :=
  if (x i + x i + x i) % M = 0 then 1 else (0:ℕ)

theorem split (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :
    spec (policy true) M x i + diag M x i =
      spec (policy false) M x i + 2 * selfHit M x i := by
  have hb1 : (∑ j : Fin n, ∑ k : Fin n,
      if i = j ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) =
      ∑ k : Fin n, if (x i + x i + x k) % M = 0 then 1 else (0:ℕ) := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      exact sum_eq_zero fun k _ => if_neg fun h => hji h.1.symm
    · intro hi; exact absurd (mem_univ i) hi
  have hb2 : (∑ j : Fin n, ∑ k : Fin n,
      if i = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) =
      ∑ j : Fin n, if (x i + x i + x j) % M = 0 then 1 else (0:ℕ) := by
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single i]
    · have hadd : x i + x j + x i = x i + x i + x j := by omega
      simp [hadd]
    · intro k _ hki
      exact if_neg fun h => hki h.1.symm
    · intro hi; exact absurd (mem_univ i) hi
  have hb3 : (∑ j : Fin n, ∑ k : Fin n,
      if j = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) =
      ∑ j : Fin n, if (x i + x j + x j) % M = 0 then 1 else (0:ℕ) := by
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j]
    · simp
    · intro k _ hkj
      exact if_neg fun h => hkj h.1.symm
    · intro hj; exact absurd (mem_univ j) hj
  have hd : (∑ j : Fin n, ∑ k : Fin n,
      if i = j ∧ i = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) =
      selfHit M x i := by
    rw [sum_eq_single i]
    · rw [sum_eq_single i]
      · simp [selfHit]
      · intro k _ hki
        exact if_neg fun h => hki h.2.1.symm
      · intro hi; exact absurd (mem_univ i) hi
    · intro j _ hji
      exact sum_eq_zero fun k _ => if_neg fun h => hji h.1.symm
    · intro hi; exact absurd (mem_univ i) hi
  have hdiag : diag M x i =
      (∑ j : Fin n, ∑ k : Fin n,
        if i = j ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) +
      (∑ j : Fin n, ∑ k : Fin n,
        if i = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) +
      (∑ j : Fin n, ∑ k : Fin n,
        if j = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) := by
    rw [hb1, hb2, hb3, diag, mul_two]
  simp only [spec, qty, policy, add, true_implies, Bool.false_eq_true,
    IsEmpty.forall_iff, true_and]
  rw [hdiag, ← hd]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hp : (x i + x j + x k) % M = 0
  · by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp [hp]
      · simp [hp, hik]
    · by_cases hik : i = k
      · subst hik; simp [hp, hij, Ne.symm hij]
      · by_cases hjk : j = k
        · subst hjk; simp [hp, hij]
        · simp [hp, hij, hik, hjk]
  · simp [hp]

theorem copies (M : ℕ) (x : Fin n → ℕ) (a : Fin (n*r)) :
    diag M (x ∘ proj n r) a = r * diag M x (proj n r a) := by
  simp only [diag, Function.comp_apply]
  have h1 := ReplicateCounts.sum (r := r) (A := ℕ) (fun j : Fin n =>
    if (x (proj n r a) + x (proj n r a) + x j) % M = 0 then 1 else (0:ℕ))
  have h2 := ReplicateCounts.sum (r := r) (A := ℕ) (fun j : Fin n =>
    if (x (proj n r a) + x j + x j) % M = 0 then 1 else (0:ℕ))
  simp only [Nat.cast_id] at h1 h2
  rw [h1, h2]
  ring

end
end ReplicateDiagonal

end UnitReplicateDiagonal

-- ===== TargetShift.lean =====
section UnitTargetShift
/-!
Shifting each input by a target multiple of `M` reduces exact sum-to-target
matching into divisibility modulo a larger modulus `B ≥ 9*M`. Summing the
resulting oracle counts over the three possible wrap multiples recovers the
exact modulo-`M` count.
-/
namespace TargetShift
open CountOracle

def shift (B t x : ℕ) := (3*x+B-t)%B

theorem iff_target {M B : ℕ} (hB : 9*M ≤ B) (w : Fin 3) {x y z : ℕ}
    (hx : x < M) (hy : y < M) (hz : z < M) :
    (shift B (w.val*M) x + shift B (w.val*M) y + shift B (w.val*M) z) % B = 0 ↔
      x+y+z = w.val*M := by
  have hw : w.val ≤ 2 := Nat.le_of_lt_succ w.isLt
  have ht : w.val * M ≤ 2 * M := Nat.mul_le_mul_right M hw
  have hmod :
      (shift B (w.val*M) x + shift B (w.val*M) y + shift B (w.val*M) z) % B =
        (3*(x+y+z) + 3*B - 3*(w.val*M)) % B := by
    unfold shift
    have h1 :
        ((3*x + B - w.val*M) % B + (3*y + B - w.val*M) % B + (3*z + B - w.val*M) % B) % B =
          ((3*x + B - w.val*M) + (3*y + B - w.val*M) + (3*z + B - w.val*M)) % B := by
      simp [Nat.add_mod]
    rw [h1]
    congr 1
    omega
  rw [hmod]
  have hlo : 2*B < 3*(x+y+z) + 3*B - 3*(w.val*M) := by omega
  have hhi : 3*(x+y+z) + 3*B - 3*(w.val*M) < 4*B := by omega
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have hk3 : k = 3 := by
      rcases Nat.lt_or_ge k 3 with hklt | hkge
      · have : B * k ≤ B * 2 := Nat.mul_le_mul_left B (by omega)
        omega
      · rcases Nat.lt_or_ge k 4 with hkl4 | hk4
        · omega
        · have : B * 4 ≤ B * k := Nat.mul_le_mul_left B hk4
          omega
    subst hk3
    omega
  · intro h
    have heq : 3*(x+y+z) + 3*B - 3*(w.val*M) = 3*B := by omega
    rw [heq, Nat.mul_mod_left]

theorem transfer {N M B : ℕ} (hB : 9*M ≤ B) (r : Rule N) (x : Fin N → ℕ)
    (hx : ∀ i, x i < M) (i : Fin N) :
    (∑ w : Fin 3, spec r B (fun j => shift B (w.val*M) (x j)) i) = spec r M x i := by
  rw [← wraps r x hx i]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold spec exactAt qty add
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hiff := iff_target hB w (hx i) (hx j) (hx k)
  by_cases h : r i j k ∧ x i + x j + x k = w.val * M
  · rw [if_pos ⟨h.1, hiff.mpr h.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, hiff.mp h'.2⟩), if_neg h]

end TargetShift

end UnitTargetShift

-- ===== CountRemainder.lean =====
/-!
At r replicas, both ordered counts are congruent to their original
values modulo r−1. This includes the distinct-index policy, where a
copied index can otherwise act as a new witness.
-/
noncomputable section UnitCountRemainder
namespace CountRemainder
open CountOracle ReplicateCounts ReplicateDiagonal Finset
variable {n r B M : ℕ}

theorem reduce (hr : 0 < r) (d : Bool) (M : ℕ) (x : Fin n → ℕ) (a : Fin (n*r)) :
    spec (policy d) M (x ∘ proj n r) a ≡ spec (policy d) M x (proj n r a) [MOD r-1] := by
  have h : r ≡ 1 [MOD r-1] := ((Nat.modEq_iff_dvd' hr).mpr (dvd_refl _)).symm
  have hu : spec (policy false) M (x ∘ proj n r) a ≡
      spec (policy false) M x (proj n r a) [MOD r-1] := by
    rw [ordered]
    simpa using (h.pow 2).mul_right (spec (policy false) M x (proj n r a))
  cases d
  · exact hu
  · have hd : diag M (x ∘ proj n r) a ≡ diag M x (proj n r a) [MOD r-1] := by
      rw [copies]
      simpa using h.mul_right (diag M x (proj n r a))
    apply Nat.ModEq.add_right_cancel hd
    rw [ReplicateDiagonal.split,ReplicateDiagonal.split]
    exact hu.add (Nat.ModEq.refl _)

theorem le (d : Bool) (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :
    spec (policy d) M x i ≤ n^2 := by
  rw [show n^2 = ∑ _ : Fin n, ∑ _ : Fin n, (1:ℕ) by simp [sq]]
  unfold spec qty
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  split <;> decide

def input (M B : ℕ) (w : Fin 3) (x : Fin n → ℕ) (j : Fin n) :=
  TargetShift.shift B (w.val*M) (x j)

private theorem sum_mod (u v : Fin 3 → ℕ) (t : ℕ) (h : ∀ w, u w ≡ v w [MOD t]) :
    (∑ w, u w) % t = (∑ w, v w) % t := by
  rw [sum_nat_mod univ t u, sum_nat_mod univ t v]
  exact congrArg (· % t) (sum_congr rfl fun w _ => h w)

theorem restore (hr : n^2 < r-1) (hb : 9*M ≤ B) (d : Bool) (x : Fin n → ℕ)
    (hx : ∀ j, x j < M) (a : Fin (n*r)) :
    (∑ w : Fin 3, spec (policy d) B (input M B w x ∘ proj n r) a) % (r-1) =
      spec (policy d) M x (proj n r a) := by
  have h : 0 < r := by omega
  calc
    _ = (∑ w : Fin 3, spec (policy d) B (input M B w x) (proj n r a)) % (r-1) := by
      apply sum_mod
      intro w
      exact reduce h d B (input M B w x) a
    _ = _ := by
      unfold input
      rw [TargetShift.transfer hb _ _ hx, Nat.mod_eq_of_lt ((le _ _ _ _).trans_lt hr)]

def bit (s : ℕ) : ℕ := if 0 < s then 1 else 0

theorem bit_pos (s : ℕ) : 0 < bit s ↔ 0 < s := by unfold bit; split <;> omega

theorem any (hr : 0 < r) (hb : 9*M ≤ B) (x : Fin n → ℕ)
    (hx : ∀ j, x j < M) (a : Fin (n*r)) :
    bit (∑ w : Fin 3, bit (spec (policy false) B (input M B w x ∘ proj n r) a)) =
      bit (spec (policy false) M x (proj n r a)) := by
  have h : (0 < ∑ w : Fin 3, bit (spec (policy false) B (input M B w x ∘ proj n r) a)) ↔
      0 < spec (policy false) M x (proj n r a) := by
    conv_rhs => rw [← TargetShift.transfer hb _ x hx]
    rw [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
        sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [bit_pos,ordered,Nat.mul_pos_iff_of_pos_left (pow_pos hr 2)]
    rfl
  exact if_congr h rfl rfl

end CountRemainder

end UnitCountRemainder

-- ===== ResizeCost.lean =====
section UnitResizeCost
namespace ResizeCost
open Filter

def Subpower (w : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (w n : ℝ) < (n : ℝ) ^ δ

theorem resize {w g : ℕ → ℕ} {k : ℕ} (hw : Subpower w) (hk : 1 ≤ k)
    (hg : ∀ᶠ n : ℕ in atTop, n ≤ g n ∧ g n ≤ n ^ k) :
    Subpower (fun n => 9 * w (g n)) := by
  intro δ hδ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ε : ℝ := δ / (2 * (k : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hw ε hε)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hg
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((9 : ℝ) ^ (2 / δ))
  refine eventually_atTop.mpr ⟨max (max M N₁) (max 1 N₂), fun n hn => ?_⟩
  have hMn : M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hN₁n : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h1n : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hN₂n : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have ⟨hgn_lo, hgn_hi⟩ := hN₁ n hN₁n
  have hw_lt : (w (g n) : ℝ) < (g n : ℝ) ^ ε := hM (g n) (hMn.trans hgn_lo)
  have hgn_le : (g n : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hgn_hi
  have hpow_le : (g n : ℝ) ^ ε ≤ (n : ℝ) ^ (δ / 2) := by
    calc
      (g n : ℝ) ^ ε ≤ ((n : ℝ) ^ k) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hgn_le hε.le
      _ = ((n : ℝ) ^ (k : ℝ)) ^ ε := by rw [Real.rpow_natCast]
      _ = (n : ℝ) ^ ((k : ℝ) * ε) := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      _ = (n : ℝ) ^ (δ / 2) := by
        congr 1
        simp only [ε]
        field_simp
  have h9_le : (9 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    have h9n : (9 : ℝ) ^ (2 / δ) ≤ (n : ℝ) :=
      le_trans hN₂.le (by exact_mod_cast hN₂n)
    calc
      (9 : ℝ) = (9 : ℝ) ^ ((2 / δ) * (δ / 2)) := by
        have h1 : (2 / δ) * (δ / 2) = 1 := by field_simp
        rw [h1, Real.rpow_one]
      _ = ((9 : ℝ) ^ (2 / δ)) ^ (δ / 2) := by
        rw [Real.rpow_mul (by norm_num)]
      _ ≤ (n : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow (by positivity) h9n (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw_bound : (w (g n) : ℝ) < (n : ℝ) ^ (δ / 2) := hw_lt.trans_le hpow_le
  push_cast
  calc
    (9 : ℝ) * (w (g n) : ℝ) < (9 : ℝ) * (n : ℝ) ^ (δ / 2) :=
      mul_lt_mul_of_pos_left hw_bound (by norm_num)
    _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right h9_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (δ / 2 + δ / 2) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ δ := by rw [add_halves]

theorem quartic {w : ℕ → ℕ} (hw : Subpower w) :
    Subpower (fun n => 9 * w (n * (9 * n ^ 3))) := by
  refine resize hw (k := 5) (by decide) ?_
  refine eventually_atTop.mpr ⟨9, fun n hn => ⟨?_, ?_⟩⟩
  · have h1 : 1 ≤ 9 * n ^ 3 := by
      have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
      omega
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * (9 * n ^ 3) := Nat.mul_le_mul_left n h1
  · calc
      n * (9 * n ^ 3) = 9 * n ^ 4 := by ring
      _ ≤ n * n ^ 4 := Nat.mul_le_mul_right (n ^ 4) hn
      _ = n ^ 5 := by ring

end ResizeCost

end UnitResizeCost

-- ===== LengthBridge.lean =====
/-!
The model at a larger length is executed at the original length,
without allocating any replicas. The replicas enter the proof only.
Three branches now use the same small-alphabet solver on shifted data.
-/
noncomputable section UnitLengthBridge
namespace LengthBridge
open PosFree TileBlocks CountOracle CountRemainder ReplicateCounts ReplicateLayers
open Finset TraceWords
variable {F H : Type} [Fintype F] [Fintype H]
    {n r B M p : ℕ} {P P' : Primitive} {S : Finset ℝ}

inductive Task where
  | decide
  | count (distinct : Bool)

def target (task : Task) (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :=
  match task with
  | .decide => bit (spec (policy false) M x i)
  | .count d => spec (policy d) M x i

def merge (task : Task) (r : ℕ) (v : Lane → ℕ) :=
  match task with
  | .decide => bit (∑ w, v w)
  | .count _ => (∑ w, v w) % (r - 1)

def solve (P : Primitive) (T : Model F H) (task : Task) (n M : ℕ) :=
  ∀ x : Fin n → ℕ, (∀ i, x i < M) → ∀ i, output P T x i = target task M x i

def compile (T : Model F H) (task : Task) (r B M : ℕ) : Model (Wide F) (Wide H) :=
  parallel T (fun w => TargetShift.shift B (w.val*M)) (merge task r)

def adequate (task : Task) (n r : ℕ) :=
  match task with
  | .decide => 0 < r
  | .count _ => n^2 < r-1

theorem positive {task : Task} (hr : adequate task n r) : 0 < r := by
  cases task <;> simp only [adequate] at hr <;> omega

theorem pointwise {task : Task} (hr : adequate task n r) (hb : 9*M ≤ B)
    (x : Fin n → ℕ) (hx : ∀ i, x i < M) (a : Fin (n*r)) :
    merge task r (fun w => target task B (input M B w x ∘ proj n r) a) =
    target task M x (proj n r a) := by
  cases task with
  | decide => exact CountRemainder.any hr hb x hx a
  | count d => exact CountRemainder.restore hr hb d x hx a

theorem correct {T : Model F H} {task : Task} (hr : adequate task n r)
    (hB : 0 < B) (hb : 9*M ≤ B) (hp : Mirrors P P' n r)
    (h : solve P T task (n*r) B) :
    solve P' (compile T task r B M) task n M := by
  intro x hx i
  obtain ⟨a,rfl⟩ := onto (positive hr) i
  rw [compile,TileBlocks.output_eq,← pointwise hr hb x hx a]
  apply congrArg (merge task r)
  funext w
  change output P' T (input M B w x) _ = _
  rw [← ReplicateLayers.output_eq hp]
  exact h _ (fun _ => Nat.mod_lt _ hB) _

theorem stored {T : Model F H} (task : Task) (hr : 0 < r) (hB : 0 < B)
    (hp : Mirrors P P' n r) (hz : (0:ℝ) ∈ S) (hf : Fits S P T (n*r) B) :
    Fits S P' (compile T task r B M) n M :=
  TileWords.fits hz (TraceWords.fits hr hp hf) _ _ (fun _ _ _ => Nat.mod_lt _ hB)

theorem resources (T : Model F H) (task : Task) (r B M p : ℕ) :
    (compile T task r B M).blocks.length = T.blocks.length ∧
    cost (compile T task r B M) p = 9 * cost T p :=
  TileBlocks.resources _ _ _ _

def copies (n : ℕ) := 9*n^3
def size (n : ℕ) := n * copies n

theorem dimensions (hn : 1 ≤ n) (hm : M ≤ n^4) (task : Task) :
    adequate task n (copies n) ∧ 9*M ≤ size n+1 := by
  have he : size n = 9*n^4 := by unfold size copies; ring
  have h₀ : 1 ≤ n^2 := Nat.one_le_pow _ n hn
  have h₁ : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  refine ⟨?_,by omega⟩
  cases task <;> unfold adequate copies <;> omega

theorem linear {task : Task} {T : Model F H} (hn : 1 ≤ n) (hm : M ≤ n^4)
    (hp : Mirrors P P' n (copies n)) (hz : (0:ℝ) ∈ S)
    (hf : Fits S P T (size n) (size n+1)) (h : solve P T task (size n) (size n+1)) (p : ℕ) :
    let T' := compile T task (copies n) (size n+1) M
    solve P' T' task n M ∧ Fits S P' T' n M ∧
    T'.blocks.length = T.blocks.length ∧ cost T' p = 9 * cost T p := by
  obtain ⟨hr,hb⟩ := dimensions hn hm task
  exact ⟨correct hr (by omega) hb hp h,stored task (positive hr) (by omega) hp hz hf,
    resources _ _ _ _ _ _⟩

end LengthBridge

end UnitLengthBridge

-- ===== AlphabetTransfer.lean =====
/-!
For a position-free family, polynomial changes of the length let us
transfer the small-alphabet hypothesis to any polynomial alphabet.
The admissible set of output quantizers can be restricted arbitrarily.
There is no pointwise claim about an isolated length.
-/
noncomputable section UnitAlphabetTransfer
namespace AlphabetTransfer
open PosFree LengthBridge TraceWords ReplicateLayers ResizeCost Filter Finset
variable {n r M B w k : ℕ} {task : Task}

abbrev Allowed := (ℝ → ℝ) → Prop

def feasible (A : Allowed) (task : Task) (n M w : ℕ) : Prop :=
  ∃ (F H : Type) (f : Fintype F) (h : Fintype H),
    let _ := f
    let _ := h
    ∃ (T : Model F H) (p : ℕ) (S : Finset ℝ) (q : ℝ → ℝ) (hq : q 0 = 0),
      A q ∧ 0 < p ∧ (0:ℝ) ∈ S ∧ #S ≤ 2^p ∧
      cost T p ≤ w ∧ Fits S (exactMean q hq) T n M ∧ solve (exactMean q hq) T task n M

def easy (A : Allowed) (task : Task) (U : ℕ → ℕ) : Prop :=
  ∃ w : ℕ → ℕ, Subpower w ∧ ∀ᶠ n : ℕ in atTop, feasible A task n (U n) (w n)

def allPoly (A : Allowed) (task : Task) : Prop :=
  ∀ k : ℕ, ∃ w : ℕ → ℕ, Subpower w ∧
    ∀ᶠ n : ℕ in atTop, ∀ M ≤ n^k, feasible A task n M (w n)

variable {A : Allowed} {U : ℕ → ℕ}

theorem resize (hr : adequate task n r) (hB : 0 < B) (hb : 9*M ≤ B)
    (h : feasible A task (n*r) B w) :
    feasible A task n M (9*w) := by
  obtain ⟨F,H,f,g,T,p,S,q,hq,ha,hp,hz,hs,hc,hf,ht⟩ := h
  letI := f
  letI := g
  have hsim := boundary (n:=n) q hq (positive hr)
  refine ⟨TileBlocks.Wide F,TileBlocks.Wide H,inferInstance,inferInstance,
    compile T task r B M,p,S,q,hq,ha,hp,hz,hs,?_,
    stored task (positive hr) hB hsim hz hf, correct hr hB hb hsim ht⟩
  rw [(resources T task r B M p).2]
  exact Nat.mul_le_mul_left _ hc

def mult (k n : ℕ) := 9 * n^(max k 3 - 1)
def large (k n : ℕ) := n * mult k n

theorem shape (k : ℕ) (hn : 9 ≤ n) :
    n ≤ large k n ∧ large k n ≤ n^(max k 3 + 1) ∧
    n^2 < mult k n - 1 ∧ 9*n^k ≤ large k n := by
  have hk : 1 ≤ n := by omega
  have h₁ : n^2 ≤ n^(max k 3 - 1) := Nat.pow_le_pow_right hk (by omega)
  have h₂ : 1 ≤ n^2 := Nat.one_le_pow _ n hk
  have h₃ : n^k ≤ n^max k 3 := Nat.pow_le_pow_right hk (by omega)
  have he : large k n = 9 * n^max k 3 := by
    unfold large mult
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ max k 3)]
  refine ⟨?_,?_,?_,by omega⟩
  · exact Nat.le_mul_of_pos_right _ (by unfold mult; omega)
  · rw [he,pow_succ']
    exact Nat.mul_le_mul_right _ hn
  · unfold mult; omega

theorem upward (hu : ∀ᶠ n : ℕ in atTop, n ≤ U n) (he : easy A task U) :
    allPoly A task := by
  obtain ⟨w,hw,hh⟩ := he
  intro k
  have hg : ∀ᶠ n : ℕ in atTop, n ≤ large k n ∧ large k n ≤ n^(max k 3 + 1) := by
    filter_upwards [eventually_ge_atTop 9] with n hn
    exact ⟨(shape k hn).1,(shape k hn).2.1⟩
  refine ⟨fun n => 9*w (large k n),ResizeCost.resize hw (by omega) hg,?_⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hu.and hh)
  filter_upwards [eventually_ge_atTop 9,eventually_ge_atTop b] with n hn hn'
  intro M hm
  obtain ⟨h₁,_,h₃,h₄⟩ := shape k hn
  obtain ⟨hl,hf⟩ := hb _ (hn'.trans h₁)
  exact resize (r:=mult k n) (by cases task <;> unfold adequate <;> omega)
    (by omega : 0 < U (large k n)) ((Nat.mul_le_mul_left _ hm).trans (h₄.trans hl)) hf

theorem specialize (h : allPoly A task) (hk : ∀ᶠ n : ℕ in atTop, U n ≤ n^k) :
    easy A task U := by
  obtain ⟨w,hw,hh⟩ := h k
  exact ⟨w,hw,(hh.and hk).mono (fun _ h' => h'.1 _ h'.2)⟩

theorem iff_all (hu : ∀ᶠ n : ℕ in atTop, n ≤ U n) (hk : ∀ᶠ n : ℕ in atTop, U n ≤ n^k) :
    easy A task U ↔ allPoly A task := ⟨upward hu,fun h => specialize h hk⟩

theorem linear (A : Allowed) (task : Task) :
    easy A task (fun n => n+1) ↔ allPoly A task := by
  apply iff_all (k:=2)
  · exact Eventually.of_forall (by intro; omega)
  filter_upwards [eventually_ge_atTop 2] with n hn
  nlinarith

theorem power (A : Allowed) (task : Task) (hk : 1 ≤ k) :
    easy A task (fun n => n^k) ↔ allPoly A task := by
  exact iff_all (k:=k) (Eventually.of_forall (fun n => Nat.le_self_pow (by omega) _))
    (Eventually.of_forall (fun _ => le_rfl))

theorem equivalence (A : Allowed) (task : Task) :
    (easy A task (fun n => n+1) ↔ easy A task (fun n => n^3)) ∧
    (easy A task (fun n => n^3) ↔ easy A task (fun n => n^4)) := by
  rw [linear,power A task (show 1 ≤ 3 by decide),power A task (show 1 ≤ 4 by decide)]
  exact ⟨Iff.rfl,Iff.rfl⟩

end AlphabetTransfer

end UnitAlphabetTransfer

-- ===== Verify.lean =====
section UnitVerify
#check AlphabetTransfer.equivalence
#check AlphabetTransfer.upward
#check LengthBridge.linear
#print axioms TargetShift.iff_target
#print axioms TargetShift.transfer
#print axioms ReplicateCounts.onto
#print axioms ReplicateCounts.sum
#print axioms ReplicateCounts.ordered
#print axioms ReplicateDiagonal.split
#print axioms ReplicateDiagonal.copies
#print axioms GridReplication.replicate
#print axioms GridReplication.scale
#print axioms PosFree.grid_eq
#print axioms PosFree.boundary_eq
#print axioms TileBlocks.projection
#print axioms TileBlocks.score_eq
#print axioms TileBlocks.raw_eq
#print axioms TileBlocks.step_eq
#print axioms TileBlocks.run_eq
#print axioms TileBlocks.output_eq
#print axioms TileBlocks.resources
#print axioms ReplicateLayers.boundary
#print axioms ReplicateLayers.grid
#print axioms ReplicateLayers.coord_eq
#print axioms ReplicateLayers.raw_eq
#print axioms ReplicateLayers.step_eq
#print axioms ReplicateLayers.run_eq
#print axioms ReplicateLayers.output_eq
#print axioms TraceWords.matrix
#print axioms TraceWords.block
#print axioms TraceWords.uses
#print axioms TraceWords.fits
#print axioms TileWords.matrix
#print axioms TileWords.block
#print axioms TileWords.uses
#print axioms TileWords.fits
#print axioms CountRemainder.reduce
#print axioms CountRemainder.le
#print axioms CountRemainder.restore
#print axioms CountRemainder.bit_pos
#print axioms CountRemainder.any
#print axioms LengthBridge.positive
#print axioms LengthBridge.pointwise
#print axioms LengthBridge.correct
#print axioms LengthBridge.stored
#print axioms LengthBridge.resources
#print axioms LengthBridge.dimensions
#print axioms LengthBridge.linear
#print axioms ResizeCost.resize
#print axioms ResizeCost.quartic
#print axioms AlphabetTransfer.resize
#print axioms AlphabetTransfer.shape
#print axioms AlphabetTransfer.upward
#print axioms AlphabetTransfer.specialize
#print axioms AlphabetTransfer.iff_all
#print axioms AlphabetTransfer.linear
#print axioms AlphabetTransfer.power
#print axioms AlphabetTransfer.equivalence

end UnitVerify
