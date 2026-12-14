import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positional Boolean Match3 for all linearly bounded moduli above N

Standalone Lean 4.24.0 file, using mathlib v4.24.0. Check with
`lake env lean LinearModuli.lean` in that mathlib project.
The final section states the two corollaries LinearModuli.linear_range
and LinearModuli.subpower. Public row indices enter SharedNetwork.first.
The cost counts m p H times depth two. It excludes row-local circuit size.

All preceding modules are copied directly from the audited Volume I–V
standalone file AdditiveMatching.lean with SHA-256
884fb7b45e9b2822d772221237d19292ec33e876236434b1cdeee69c4c08a895.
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

-- ===== Overlap.lean =====
section UnitOverlap
/-!
Elementary combinatorial overlap lemma for a DISJ embedding into Match3 mod `2 * N`.

For `N ≥ 3`, every token value lies in `{1} ∪ [2, (N+1)/2] ∪ {2*N - 1 - t | t ∈ [2, (N+1)/2]}`.
At a target position with value `1`, a pair `(j, k)` (possibly with `j = k`) satisfies
`(1 + x j + x k) % (2 * N) = 0` if and only if some tag `t ∈ [2, (N+1)/2]` occurs together
with its complement `2 * N - 1 - t`. In particular, repeated indices (`j = k`) and the
sentinel `1` produce no spurious matches.
-/

namespace Overlap

/-- The tag interval `[2, (N + 1) / 2]`. -/
def InRange (N t : ℕ) : Prop :=
  2 ≤ t ∧ t ≤ (N + 1) / 2

/-- Admissible token values for modulus `M = 2 * N`: the sentinel `1`, a low tag `t`,
or its complementary high tag `2 * N - 1 - t` for `t ∈ [2, (N + 1) / 2]`. -/
def Valid (N v : ℕ) : Prop :=
  v = 1 ∨ (∃ t, InRange N t ∧ v = t) ∨ (∃ t, InRange N t ∧ v = 2 * N - 1 - t)

/-- A positive integer strictly below `2 * M` is divisible by `M` iff it equals `M`. -/
theorem mod_eq_zero_iff_eq {M s : ℕ} (hpos : 0 < s) (hlt : s < 2 * M) :
    s % M = 0 ↔ s = M := by
  constructor
  · intro hmod
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hdiv⟩
    have hq_ne_zero : q ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hdiv
      omega
    have hq_lt_two : q < 2 := by
      by_contra hge
      have h2 : 2 ≤ q := by omega
      have hmul : M * 2 ≤ M * q := Nat.mul_le_mul_left M h2
      omega
    have hq_eq_one : q = 1 := by omega
    rw [hq_eq_one, mul_one] at hdiv
    exact hdiv
  · intro heq
    rw [heq, Nat.mod_self]

/-- Every admissible value lies in `[1, 2 * N - 3]`. -/
theorem valid_bounds {N v : ℕ} (hN : 3 ≤ N) (hv : Valid N v) :
    1 ≤ v ∧ v ≤ 2 * N - 3 := by
  rcases hv with rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩ <;> omega

/-- Low tags and high tags are strictly separated, hence disjoint. -/
theorem low_lt_high {N t₁ t₂ : ℕ} (h₁ : InRange N t₁) (h₂ : InRange N t₂) :
    t₁ < 2 * N - 1 - t₂ := by
  rcases h₁ with ⟨_, _⟩
  rcases h₂ with ⟨_, _⟩
  omega

/-- Exact pair classification: for valid `a, b`, `(1 + a + b) % (2 * N) = 0` iff
`{a, b} = {t, 2 * N - 1 - t}` for some `t ∈ [2, (N + 1) / 2]`. -/
theorem pair_sum_mod_eq_zero_iff {N a b : ℕ} (hN : 3 ≤ N) (ha : Valid N a) (hb : Valid N b) :
    (1 + a + b) % (2 * N) = 0 ↔
      ∃ t, InRange N t ∧ ((a = t ∧ b = 2 * N - 1 - t) ∨ (a = 2 * N - 1 - t ∧ b = t)) := by
  have ⟨ha1, ha2⟩ := valid_bounds hN ha
  have ⟨hb1, hb2⟩ := valid_bounds hN hb
  rw [mod_eq_zero_iff_eq (by omega) (by omega)]
  constructor
  · intro hsum
    rcases ha with ha0 | ⟨t₁, ⟨h1a, h1b⟩, ha0⟩ | ⟨t₁, ⟨h1a, h1b⟩, ha0⟩ <;>
    rcases hb with hb0 | ⟨t₂, ⟨h2a, h2b⟩, hb0⟩ | ⟨t₂, ⟨h2a, h2b⟩, hb0⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨t₁, ⟨h1a, h1b⟩, Or.inl ⟨ha0, by omega⟩⟩
    · omega
    · exact ⟨t₁, ⟨h1a, h1b⟩, Or.inr ⟨ha0, by omega⟩⟩
    · omega
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega

/-- No valid value matches itself (ruling out spurious matches from repeated indices). -/
theorem pair_sum_self_ne_zero {N a : ℕ} (hN : 3 ≤ N) (ha : Valid N a) :
    (1 + a + a) % (2 * N) ≠ 0 := by
  intro h
  rcases (pair_sum_mod_eq_zero_iff hN ha ha).mp h with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hlt := low_lt_high ht ht
    omega
  · have hlt := low_lt_high ht ht
    omega

/-- Main combinatorial equivalence: there exists a pair `j, k : Fin N` (possibly equal)
with `(1 + x j + x k) % (2 * N) = 0` iff some `t ∈ [2, (N + 1) / 2]` has both `t`
and `2 * N - 1 - t` occurring in `x`. -/
theorem exists_pair_mod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) :
    (∃ j k : Fin N, (1 + x j + x k) % (2 * N) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  constructor
  · rintro ⟨j, k, hjk⟩
    rcases (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mp hjk with
      ⟨t, ht, ⟨hj, hk⟩ | ⟨hj, hk⟩⟩
    · exact ⟨t, ht, ⟨j, hj⟩, ⟨k, hk⟩⟩
    · exact ⟨t, ht, ⟨k, hk⟩, ⟨j, hj⟩⟩
  · rintro ⟨t, ht, ⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨j, k, (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mpr ?_⟩
    exact ⟨t, ht, Or.inl ⟨hj, hk⟩⟩

/-- Target-position form: assuming `x i = 1`, `(x i + x j + x k) % (2 * N) = 0`
characterizes overlap of low and complementary high tags. -/
theorem exists_target_mod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i : Fin N) (hi : x i = 1) :
    (∃ j k : Fin N, (x i + x j + x k) % (2 * N) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  simpa only [hi] using exists_pair_mod_eq_zero_iff hN x hx

/-- `ZMod (2 * N)` form for direct use with `Match3`. -/
theorem exists_target_zmod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i : Fin N) (hi : x i = 1) :
    (∃ j k : Fin N,
        (x i : ZMod (2 * N)) + (x j : ZMod (2 * N)) + (x k : ZMod (2 * N)) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  rw [← exists_target_mod_eq_zero_iff hN x hx i hi]
  constructor <;> rintro ⟨j, k, h⟩ <;> refine ⟨j, k, ?_⟩
  · have hcast : ((x i + x j + x k : ℕ) : ZMod (2 * N)) = 0 := by
      push_cast
      exact h
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  · have hcast : ((x i + x j + x k : ℕ) : ZMod (2 * N)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
    simpa [Nat.cast_add] using hcast

/-- Any matching pair `(j, k)` at a target position `i` with `x i = 1` automatically
has pairwise distinct indices `j ≠ k`, `j ≠ i`, and `k ≠ i`. -/
theorem match_indices_ne {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i j k : Fin N) (hi : x i = 1)
    (h : (x i + x j + x k) % (2 * N) = 0) :
    j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  rw [hi] at h
  rcases (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mp h with
    ⟨t, ht, ⟨hj, hk⟩ | ⟨hj, hk⟩⟩
  · have hlt := low_lt_high ht ht
    rcases ht with ⟨_, _⟩
    refine ⟨fun heq => by rw [heq] at hj; omega,
            fun heq => by rw [heq, hi] at hj; omega,
            fun heq => by rw [heq, hi] at hk; omega⟩
  · have hlt := low_lt_high ht ht
    rcases ht with ⟨_, _⟩
    refine ⟨fun heq => by rw [heq] at hj; omega,
            fun heq => by rw [heq, hi] at hj; omega,
            fun heq => by rw [heq, hi] at hk; omega⟩

end Overlap

end UnitOverlap

-- ===== Encoding.lean =====
section UnitEncoding
/-!
Reduction from length-`k` bitstring intersection (DISJ) to Match3 modulo `2 * N`
at target index `0`, where `k = (N - 1) / 2`.

Positions `0..half N` depend only on `a` (index `0` is the target sentinel `1`,
and indices `1..half N` encode `a` with low tags `t = i + 2` or padding `1`).
Positions `half N + 1..N - 1` depend only on `b` (indices `half N + 1..2 * half N`
encode `b` with complementary high tags `2 * N - 1 - (i + 2)` or padding `1`,
and any leftover slot when `N` is even has padding `1`).
-/

namespace Encoding

/-- Number of bitstring positions encoded on each side for sequence length `N`. -/
def half (N : ℕ) := (N - 1) / 2

/-- Left-half encoding (target `1` at `0`, low tags `i + 2` for `a i = true`, else `1`). -/
def left (N : ℕ) (a : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if h : 0 < j.val ∧ j.val - 1 < half N then
    if a ⟨j.val - 1, h.2⟩ then j.val + 1 else 1
  else
    1

/-- Right-half encoding (high tags `2 * N - 1 - (i + 2)` for `b i = true`, else `1`). -/
def right (N : ℕ) (b : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if h : half N < j.val ∧ j.val - (half N + 1) < half N then
    if b ⟨j.val - (half N + 1), h.2⟩ then 2 * N - 1 - (j.val - (half N + 1) + 2) else 1
  else
    1

/-- Combined Match3 instance formed from left bitstring `a` and right bitstring `b`. -/
def encode (N : ℕ) (a b : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if j.val ≤ half N then left N a j else right N b j

/-- Target index `0` always carries sentinel value `1`. -/
theorem target {N : ℕ} [NeZero N] (a b : Fin (half N) → Bool) :
    encode N a b 0 = 1 := by
  simp [encode, left]

/-- Every encoded entry is an admissible `Overlap.Valid` token value. -/
theorem encode_valid {N : ℕ} (hN : 3 ≤ N) (a b : Fin (half N) → Bool) (j : Fin N) :
    Overlap.Valid N (encode N a b j) := by
  unfold encode
  split_ifs with hj
  · unfold left
    split_ifs with h1 h2
    · exact Or.inr (Or.inl ⟨j.val + 1, ⟨by omega, by unfold half at h1; omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
  · unfold right
    split_ifs with h1 h2
    · exact Or.inr (Or.inr ⟨j.val - (half N + 1) + 2,
        ⟨by omega, by unfold half at h1 ⊢; omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- Reduction correctness: `encode N a b` has a Match3 match at target index `0`
modulo `2 * N` iff `a` and `b` share a `true` coordinate. -/
theorem correct {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a b : Fin (half N) → Bool) :
    (∃ j k : Fin N,
      (encode N a b 0 : ZMod (2 * N)) +
      (encode N a b j : ZMod (2 * N)) +
      (encode N a b k : ZMod (2 * N)) = 0) ↔
    ∃ i, a i = true ∧ b i = true := by
  rw [Overlap.exists_target_zmod_eq_zero_iff hN (encode N a b) (encode_valid hN a b) 0 (target a b)]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    have hi : t - 2 < half N := by
      unfold half
      omega
    refine ⟨⟨t - 2, hi⟩, ?_, ?_⟩
    · unfold encode at hj
      split_ifs at hj with hle
      · unfold left at hj
        split_ifs at hj with h1 h2
        · have heq : (⟨j.val - 1, h1.2⟩ : Fin (half N)) = ⟨t - 2, hi⟩ := by
            apply Fin.ext
            dsimp
            omega
          rwa [← heq]
        · omega
        · omega
      · unfold right at hj
        split_ifs at hj with h1 h2
        · unfold half at h1 hj
          omega
        · omega
        · omega
    · unfold encode at hk
      split_ifs at hk with hle
      · unfold left at hk
        split_ifs at hk with h1 h2
        · unfold half at h1
          omega
        · omega
        · omega
      · unfold right at hk
        split_ifs at hk with h1 h2
        · have heq : (⟨k.val - (half N + 1), h1.2⟩ : Fin (half N)) = ⟨t - 2, hi⟩ := by
            apply Fin.ext
            dsimp
            unfold half at h1 hk ⊢
            omega
          rwa [← heq]
        · omega
        · omega
  · rintro ⟨i, ha, hb⟩
    have hi := i.isLt
    have hj_lt : i.val + 1 < N := by
      unfold half at hi
      omega
    have hk_lt : half N + 1 + i.val < N := by
      unfold half at hi ⊢
      omega
    refine ⟨i.val + 2, ⟨by omega, by unfold half at hi; omega⟩,
      ⟨⟨i.val + 1, hj_lt⟩, ?_⟩, ⟨⟨half N + 1 + i.val, hk_lt⟩, ?_⟩⟩
    · have hle : i.val + 1 ≤ half N := by omega
      have hcond : 0 < i.val + 1 ∧ i.val + 1 - 1 < half N := by omega
      simp [encode, left, hle, hcond, ha]
    · have hgt : ¬ (half N + 1 + i.val ≤ half N) := by omega
      have hcond : half N < half N + 1 + i.val ∧ half N + 1 + i.val - (half N + 1) < half N := by
        omega
      have hsub : half N + 1 + i.val - (half N + 1) = i.val := by omega
      simp [encode, right, hgt, hcond, hsub, hb]

end Encoding

end UnitEncoding

-- ===== Transcript.lean =====
section UnitTranscript
/-!
Two-round 4-message transcript lower bound for disjointness (`DISJ`) on `k`-bit strings.
-/

namespace Transcript

/-- Two Boolean vectors of length `k` intersect if they share a `true` coordinate. -/
def intersects {k : ℕ} (a b : Fin k → Bool) : Prop :=
  ∃ i, a i = true ∧ b i = true

/-- Two-round communication lower bound for `intersects` (DISJ):
any protocol with first-round messages in `D` and second-round messages in `V`
satisfies `2 ^ k ≤ |D| ^ 2 * |V| ^ 2`. -/
theorem bound {k : ℕ} {D V : Type} [Fintype D] [Fintype V]
    (left right : (Fin k → Bool) → D)
    (ls rs : (Fin k → Bool) → D → D → V)
    (ans : D → D → V → V → Prop)
    (h : ∀ a b,
      ans (left a) (right b) (ls a (left a) (right b)) (rs b (left a) (right b)) ↔
        intersects a b) :
    2 ^ k ≤ (Fintype.card D) ^ 2 * (Fintype.card V) ^ 2 := by
  let comp : (Fin k → Bool) → (Fin k → Bool) := fun a i => !(a i)
  let tr : (Fin k → Bool) → D × D × V × V := fun a =>
    (left a, right (comp a), ls a (left a) (right (comp a)), rs (comp a) (left a) (right (comp a)))
  have hcomp : ∀ a, ¬ intersects a (comp a) := by
    intro a ⟨i, ha, hna⟩
    simp [comp, ha] at hna
  have hcross : ∀ a b, tr a = tr b → ¬ intersects a (comp b) := by
    intro a b hab
    have hl : left a = left b := congrArg Prod.fst hab
    have hr : right (comp a) = right (comp b) := congrArg (fun x => x.2.1) hab
    have hrs : rs (comp a) (left a) (right (comp a)) = rs (comp b) (left b) (right (comp b)) :=
      congrArg (fun x => x.2.2.2) hab
    have hna : ¬ ans (left a) (right (comp a))
        (ls a (left a) (right (comp a)))
        (rs (comp a) (left a) (right (comp a))) := by
      rw [h a (comp a)]
      exact hcomp a
    have hmsg : rs (comp b) (left a) (right (comp b)) = rs (comp a) (left a) (right (comp a)) :=
      calc rs (comp b) (left a) (right (comp b))
          = rs (comp b) (left b) (right (comp b)) := by rw [hl]
        _ = rs (comp a) (left a) (right (comp a)) := hrs.symm
    rw [← h a (comp b), hmsg, ← hr]
    exact hna
  have hinj : Function.Injective tr := by
    intro a b hab
    have h1 := hcross a b hab
    have h2 := hcross b a hab.symm
    funext i
    cases ha : a i <;> cases hb : b i
    · rfl
    · exfalso
      exact h2 ⟨i, hb, by simp [comp, ha]⟩
    · exfalso
      exact h1 ⟨i, ha, by simp [comp, hb]⟩
    · rfl
  have hcard := Fintype.card_le_of_injective tr hinj
  simpa [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    pow_two, mul_assoc, mul_left_comm, mul_comm] using hcard

/-- Bit-complexity specialization of `bound` to `D = Fin (2 ^ d)` and `V = Fin (2 ^ v)`. -/
theorem bits {k d v : ℕ}
    (left right : (Fin k → Bool) → Fin (2 ^ d))
    (ls rs : (Fin k → Bool) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ v))
    (ans : Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ v) → Fin (2 ^ v) → Prop)
    (h : ∀ a b,
      ans (left a) (right b) (ls a (left a) (right b)) (rs b (left a) (right b)) ↔
        intersects a b) :
    k ≤ 2 * (d + v) := by
  have hb := bound left right ls rs ans h
  have hpow : 2 ^ k ≤ 2 ^ (2 * (d + v)) := by
    have heq : (Fintype.card (Fin (2 ^ d))) ^ 2 * (Fintype.card (Fin (2 ^ v))) ^ 2 =
        2 ^ (2 * (d + v)) := by
      rw [Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    exact heq ▸ hb
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

end Transcript

end UnitTranscript

-- ===== Message.lean =====
section UnitMessage
/-!
Elementary finite signed-grid encoding bounding the bit cost of an integer sum.
An integer `x` with `|x| ≤ N * 2^p` is shifted by `2^(p + Nat.clog 2 N + 1)`
into `Fin (2^(p + Nat.clog 2 N + 2))` and recovered exactly by `unpack`.
-/

namespace Message

/-- Offset shifting signed values in `[-N * 2^p, N * 2^p]` into the non-negative range. -/
def offset (N p : ℕ) : ℕ :=
  2 ^ (p + Nat.clog 2 N + 1)

/-- Encode an integer into `p + Nat.clog 2 N + 2` bits via offset and modular reduction. -/
def pack (N p : ℕ) (x : ℤ) : Fin (2 ^ (p + Nat.clog 2 N + 2)) :=
  ⟨(x + (offset N p : ℤ)).toNat % 2 ^ (p + Nat.clog 2 N + 2),
    Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩

/-- Decode a packed `p + Nat.clog 2 N + 2`-bit codeword back to `ℤ`. -/
def unpack (N p : ℕ) (x : Fin (2 ^ (p + Nat.clog 2 N + 2))) : ℤ :=
  (x.val : ℤ) - (offset N p : ℤ)

theorem unpack_small {N p : ℕ} (x : ℤ) (hx : |x| ≤ (N : ℤ) * 2 ^ p) :
    unpack N p (pack N p x) = x := by
  have hN : (N : ℤ) ≤ (2 : ℤ) ^ Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have hpow : (N : ℤ) * (2 : ℤ) ^ p ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    calc
      (N : ℤ) * (2 : ℤ) ^ p ≤ (2 : ℤ) ^ Nat.clog 2 N * (2 : ℤ) ^ p :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (2 : ℤ) ^ (p + Nat.clog 2 N) := by
        rw [mul_comm, pow_add]
  have habs : |x| ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) := hx.trans hpow
  have hle : -(2 : ℤ) ^ (p + Nat.clog 2 N) ≤ x ∧ x ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) :=
    abs_le.mp habs
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (p + Nat.clog 2 N) := by positivity
  have hoff : (offset N p : ℤ) = 2 * (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    unfold offset
    push_cast
    rw [pow_succ, mul_comm]
  have hbound : ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ) = 4 * (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    push_cast
    rw [show p + Nat.clog 2 N + 2 = (p + Nat.clog 2 N) + 2 by omega, pow_add]
    ring
  have hnn : 0 ≤ x + (offset N p : ℤ) := by linarith
  have hlt_int : x + (offset N p : ℤ) < ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ) := by
    linarith
  have hlt : (x + (offset N p : ℤ)).toNat < 2 ^ (p + Nat.clog 2 N + 2) := by
    exact_mod_cast (by rwa [Int.toNat_of_nonneg hnn] :
      ((x + (offset N p : ℤ)).toNat : ℤ) < ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ))
  unfold unpack pack
  simp only [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  ring

theorem unpack_sum {N p : ℕ} (s : Finset (Fin N)) (f : Fin N → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ (2 : ℤ) ^ p) :
    unpack N p (pack N p (∑ i ∈ s, f i)) = ∑ i ∈ s, f i := by
  apply unpack_small
  have hcard : (s.card : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin N))
  calc
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, (2 : ℤ) ^ p := Finset.sum_le_sum hf
    _ = (s.card : ℤ) * (2 : ℤ) ^ p := by
      simp [Finset.sum_const]
    _ ≤ (N : ℤ) * (2 : ℤ) ^ p :=
      mul_le_mul_of_nonneg_right hcard (by positivity)

end Message

end UnitMessage

-- ===== OneLayer.lean =====
/-!
Separation for the exact same grid-rounded heads used by the construction.
The target address and token are fixed, so its score and each value can be
arbitrary functions of a source address and token. Even allowing the decoder
to see every head separately, an exact single-layer solver needs a long
transcript. The bounded words are the scaled, individual exponential
masses and weighted summands. Accumulation itself need not be rounded.
-/
noncomputable section UnitOneLayer
namespace OneLayer
open Finset Encoding Message Grid

abbrev Word (N p : ℕ) := Fin (2^(p + Nat.clog 2 N + 2))
abbrev Arg (N : ℕ) := Fin (half N) → Bool
abbrev Token (N : ℕ) := ZMod (2*N)
abbrev Local (N : ℕ) := Fin N → Token N → ℤ

variable {N p H m : ℕ}

def xs (N : ℕ) (a b : Arg N) (j : Fin N) : Token N := encode N a b j

def sendL (p : ℕ) (a : Arg N) (f : Local N) : Word N p :=
  pack N p (∑ j : Fin N with j.val ≤ half N, f j (left N a j))

def sendR (p : ℕ) (b : Arg N) (f : Local N) : Word N p :=
  pack N p (∑ j : Fin N with ¬ j.val ≤ half N, f j (right N b j))

def join (l r : Word N p) : ℤ := unpack N p l + unpack N p r

theorem split (a b : Arg N) (f : Local N) (hb : ∀ j, |f j (xs N a b j)| ≤ (2:ℤ)^p) :
    join (N:=N) (p:=p) (sendL p a f) (sendR p b f) = ∑ j, f j (xs N a b j) := by
  unfold join sendL sendR
  rw [unpack_sum, unpack_sum]
  · rw [← sum_filter_add_sum_filter_not univ (fun j : Fin N => j.val ≤ half N)
        (fun j => f j (xs N a b j))]
    congr 1
    · exact sum_congr rfl (fun j hj => by simp [xs, encode, (mem_filter.mp hj).2])
    · exact sum_congr rfl (fun j hj => by simp [xs, encode, (mem_filter.mp hj).2])
  · intro j hj
    simpa [xs, encode, (mem_filter.mp hj).2] using hb j
  · intro j hj
    simpa [xs, encode, (mem_filter.mp hj).2] using hb j

/-- An integer exponential weight measured in grid units. -/
def mass (R t : ℝ) : ℤ := ⌊Real.exp t * R^192⌋

/-- One contribution to the output, given the total mass in grid units. -/
def term (R t v : ℝ) (d : ℤ) : ℤ :=
  ⌊q R (q R (Real.exp t) / ((d:ℝ) / R^192)) * v * R^192⌋

theorem head_eq (R : ℝ) (t v : Fin N → ℝ) :
    FullHead.head R t v =
      ((∑ j, term R (t j) (v j) (∑ k, mass R (t k)) : ℤ) : ℝ) / R^192 := by
  unfold FullHead.head term mass
  simp only [Int.cast_sum, sum_div, q]

abbrev Scores (N H : ℕ) := Fin H → Fin N → Token N → ℝ
abbrev Values (N H m : ℕ) := Fin H → Fin m → Fin N → Token N → ℝ

def E (R : ℝ) (t : Scores N H) (h : Fin H) : Local N :=
  fun j a => mass R (t h j a)

def U (R : ℝ) (t : Scores N H) (v : Values N H m) (h : Fin H) (k : Fin m)
    (d : ℤ) : Local N := fun j a => term R (t h j a) (v h k j a) d

def denom (R : ℝ) (t : Scores N H) (x : Fin N → Token N) (h : Fin H) : ℤ :=
  ∑ j, E R t h j (x j)

def result (R : ℝ) (t : Scores N H) (v : Values N H m) (x : Fin N → Token N)
    (h : Fin H) (k : Fin m) : ℝ :=
  FullHead.head R (fun j => t h j (x j)) (fun j => v h k j (x j))

/-- A word bound must hold only on true inputs with the given target.
The value functions and score functions may depend on position. -/
theorem lower [NeZero N] (hN : 3 ≤ N) (R : ℝ) (t : Scores N H) (v : Values N H m)
    (out : (Fin H → Fin m → ℝ) → Prop)
    (massBound : ∀ x : Fin N → Token N, x 0 = 1 → ∀ h j,
      |E R t h j (x j)| ≤ (2:ℤ)^p)
    (termBound : ∀ x : Fin N → Token N, x 0 = 1 → ∀ h k j,
      |U R t v h k (denom R t x h) j (x j)| ≤ (2:ℤ)^p)
    (solves : ∀ x : Fin N → Token N, x 0 = 1 →
      (out (result R t v x) ↔ ∃ j k, x 0 + x j + x k = 0)) :
    half N ≤ 2 * H * (m+1) * (p + Nat.clog 2 N + 2) := by
  let dl := fun (a : Arg N) h => sendL p a (E R t h)
  let dr := fun (b : Arg N) h => sendR p b (E R t h)
  let sl := fun (a : Arg N) (l r : Fin H → Word N p) (h : Fin H) (k : Fin m) =>
    sendL p a (U R t v h k (join (N:=N) (p:=p) (l h) (r h)))
  let sr := fun (b : Arg N) (l r : Fin H → Word N p) (h : Fin H) (k : Fin m) =>
    sendR p b (U R t v h k (join (N:=N) (p:=p) (l h) (r h)))
  let read := fun (l r : Fin H → Fin m → Word N p) h k =>
    ((join (N:=N) (p:=p) (l h k) (r h k) : ℤ) : ℝ) / R^192
  let ans := fun (_ _ : Fin H → Word N p) l r => out (read l r)
  have sim (a b : Arg N) :
      ans (dl a) (dr b) (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) ↔
      Transcript.intersects a b := by
    have ht : xs N a b 0 = 1 := by simp [xs, target]
    have d (h : Fin H) : join (N:=N) (p:=p) (dl a h) (dr b h) = denom R t (xs N a b) h :=
      split a b (E R t h) (massBound _ ht h)
    have recovers : read (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) =
        result R t v (xs N a b) := by
      funext h k
      simp only [read, sl, sr, d]
      rw [split a b _ (termBound _ ht h k)]
      exact (head_eq R _ _).symm
    change out (read _ _) ↔ _
    rw [recovers, solves _ ht]
    exact Encoding.correct hN a b
  have hcard := Transcript.bound dl dr sl sr ans sim
  simp only [Fintype.card_fun, Word, Fintype.card_fin] at hcard
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  refine hcard.trans_eq ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

end OneLayer

end UnitOneLayer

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

-- ===== RealCoord.lean =====
noncomputable section UnitRealCoord
namespace RealCoord
open Finset Grid

def coord {N : ℕ} (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e v : Fin N → ℝ) : ℝ :=
  let D := b + ∑ j ∈ s, e j
  q R (b * q R ((∑ j ∈ s, e j * v j) / D) / q R (b / D))

theorem coord_err {N : ℕ} {R : ℝ} (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ}
    (hb : 1 ≤ b) (hN : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b) (hpos : 0 < (#s:ℝ))
    {t e v : Fin N → ℝ} (ht : ∀ j, t j ≤ 0) (hv : ∀ j, |v j| ≤ 4 * R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    |coord R s b e v - SoftmaxSums.unnormSum s t v| ≤ R^13/R^192 := by
  let D := b + ∑ j ∈ s, e j
  let p := fun j => e j / D
  let a := q R (b / D)
  let r := q R ((∑ j ∈ s, e j * v j) / D)
  have hRpos : 0 < R := by linarith
  have h1s : (1 : ℝ) ≤ (#s : ℝ) := by
    have hs : 0 < #s := Nat.cast_pos.mp hpos
    exact_mod_cast Nat.succ_le_of_lt hs
  refine Coord.bound (p := p) (a := a) (r := r) (e := e) hr hb hN hf
    (fun j _ => ht j) (fun j _ => hv j) (fun j _ => he0 j) (fun j _ => he j)
    ?_ ?_ ?_ (q_err hr _)
  · intro j _
    simp only [p, D, sub_self, abs_zero]
    positivity
  · exact (q_err hr (b / D)).trans (div_le_div_of_nonneg_right hb (by positivity))
  · have hsum : ∑ j ∈ s, p j * v j = (∑ j ∈ s, e j * v j) / D := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      dsimp [p]
      ring
    rw [hsum]
    exact (q_err hr _).trans (div_le_div_of_nonneg_right h1s (by positivity))

end RealCoord

end UnitRealCoord

-- ===== BoundaryBank.lean =====
/-!
An alternative upper bound when the entire real softmax weighted average
is rounded just once, at the output of each coordinate. This file bounds
the per-row error under that convention, using the same rounded slopes.
-/
noncomputable section UnitBoundaryBank
namespace BoundaryBank
open Finset Grid FixedScores Transforms Balanced PhaseKernel BinaryPhase
open RealCoord
variable {N M L : ℕ} {R : ℝ}

theorem exp_error [NeZero M] {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hM : M ≤ 2^L) (a b : ZMod M) (h : ℕ) :
    |Real.exp (score R L a b h) - Real.exp (logit L a b h)| ≤ R^3 / R^192 := by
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
    unfold logit FixedScores.slope angle
    ring
  have hd : |score R L a b h - logit L a b h| ≤ 1/R^192 * R^2 := by
    rw [ht, score, ← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (binaryPhaseSum L M a.val b.val))]
    exact mul_le_mul (q_err hr _) hb (Nat.cast_nonneg _) (by positivity)
  refine ((ExpGrid.exp_lipschitz_nonpos hs' (score_nonpos a b L h)).trans hd).trans ?_
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ R - 4 by linarith) (sq_nonneg R)]

def halfMoment (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e : Fin N → ℝ)
    (v : Fin N → ℂ) : ℂ :=
  (coord R s b e (fun j => (v j).re) : ℂ) +
  (coord R s b e (fun j => (v j).im) : ℂ) * Complex.I

theorem halfMoment_err (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ} (hpos : 0 < (#s:ℝ))
    (hb : 1 ≤ b) (hn : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b)
    {t e : Fin N → ℝ} {v : Fin N → ℂ}
    (ht : ∀ j, t j ≤ 0) (hv : ∀ j, ‖v j‖ ≤ 4*R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    ‖halfMoment R s b e v - recovered s t v b‖ ≤ R^13/R^192 + R^13/R^192 := by
  have hu := coord_err hr hb hn hf hpos ht (v:=fun j => (v j).re)
    (fun j => (Complex.abs_re_le_norm _).trans (hv j)) he0 he
  have hw := coord_err hr hb hn hf hpos ht (v:=fun j => (v j).im)
    (fun j => (Complex.abs_im_le_norm _).trans (hv j)) he0 he
  have bp : 0 < b := by linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa [halfMoment, recovered, SoftmaxSums.recover_unnormSum bp] using add_le_add hu hw

def approxMoment (g : Groups N) (R : ℝ) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (h : ℕ) : ℂ :=
  let e := fun j => Real.exp (score R L a (b j) h)
  halfMoment R g.left (#g.right) e v + halfMoment R g.right (#g.left) e v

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
  have hu := halfMoment_err (s:=g.left) hr g.leftpos (one_le g.rightpos) (by linarith) (by linarith)
    (fun j => score_nonpos a (b j) L h) hv
    (fun j => (Real.exp_pos _).le) (fun j => exp_error hL hR hm a (b j) h)
  have hw := halfMoment_err (s:=g.right) hr g.rightpos (one_le g.leftpos) (by linarith) (by linarith)
    (fun j => score_nonpos a (b j) L h) hv
    (fun j => (Real.exp_pos _).le) (fun j => exp_error hL hR hm a (b j) h)
  rw [← head_pair g.left g.right g.disjoint g.cover g.leftpos g.rightpos]
  unfold approxMoment
  dsimp only
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hu hw).trans ?_)
  have h9 : 4 ≤ R^9 := hr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by decide))
  field_simp
  linarith

def bank (g : Groups N) (R : ℝ) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), qc R (weight L h) * approxMoment g R L a b v h)

theorem error [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*R^2) :
    ‖bank g R L a b v - transform L a b v‖ ≤ 2/R^24 := by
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
    (approxMoment g R L a b v) _ (fun h _ => hmom h) (fun _ _ => FixedRow.weight_err hr _)
    (fun h _ => moment_err g hL hR hn hm a b v hv h) ((qc_err hr _).trans (FixedRow.eps hr (by decide)))

end BoundaryBank

end UnitBoundaryBank

-- ===== WireCount.lean =====
section UnitWireCount
/-!
Exact cardinalities of the wire and head index types for the two-round
construction, together with uniform width and parameter-count bounds.
-/

namespace WireCount

abbrev Feature (C L : ℕ) :=
  (Fin C × Fin L) ⊕ (Fin C × Bool × Fin L) ⊕ (Fin C × Bool × Fin 3) ⊕ Fin 4

abbrev Inner (L : ℕ) :=
  Fin L ⊕ Fin 3

abbrev Head (C L : ℕ) :=
  Option (Fin C × Bool × Fin (48 * L + 1))

abbrev Out (C L : ℕ) :=
  Head C L × Fin 3

theorem card_feature (C L : ℕ) :
    Fintype.card (Feature C L) = 3 * C * L + 6 * C + 4 := by
  simp only [Feature, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_inner (L : ℕ) :
    Fintype.card (Inner L) = L + 3 := by
  simp only [Inner, Fintype.card_sum, Fintype.card_fin]

theorem card_head (C L : ℕ) :
    Fintype.card (Head C L) = 96 * C * L + 2 * C + 1 := by
  simp only [Head, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_out (C L : ℕ) :
    Fintype.card (Out C L) = 288 * C * L + 6 * C + 3 := by
  simp only [Out, Fintype.card_prod, card_head, Fintype.card_fin]
  ring

theorem card_feature_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    Fintype.card (Feature C L) ≤ 300 * C * L := by
  rw [card_feature]
  nlinarith

theorem card_inner_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    Fintype.card (Inner L) ≤ 300 * C * L := by
  rw [card_inner]
  nlinarith

theorem card_head_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    Fintype.card (Head C L) ≤ 300 * C * L := by
  rw [card_head]
  nlinarith

theorem card_out_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    Fintype.card (Out C L) ≤ 300 * C * L := by
  rw [card_out]
  nlinarith

theorem max_width {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    max (Fintype.card (Feature C L))
      (max (Fintype.card (Inner L))
        (max (Fintype.card (Head C L)) (Fintype.card (Out C L)))) ≤ 300 * C * L := by
  exact max_le (card_feature_le hC hL)
    (max_le (card_inner_le hC hL)
      (max_le (card_head_le hC hL) (card_out_le hC hL)))

theorem two_mul_card_head_le {C L : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L) :
    2 * Fintype.card (Head C L) ≤ 195 * C * L := by
  rw [card_head]
  nlinarith

theorem param_count_le {C L m p H : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L)
    (hm : m ≤ 300 * C * L) (hp : p ≤ 768 * L) (hH : H = Fintype.card (Head C L)) :
    m * p * H * 2 ≤ 50000000 * C ^ 2 * L ^ 3 := by
  have h2H : H * 2 ≤ 195 * C * L := by
    rw [hH, mul_comm]
    exact two_mul_card_head_le hC hL
  calc
    m * p * H * 2 = m * p * (H * 2) := by ring
    _ ≤ (300 * C * L) * (768 * L) * (195 * C * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul hm hp) h2H
    _ = 44928000 * C ^ 2 * L ^ 3 := by ring
    _ ≤ 50000000 * C ^ 2 * L ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

end WireCount

end UnitWireCount

-- ===== MatrixHeads.lean =====
/-!
Explicit shared row encoder and three sparse real projections for one
multi-head layer. The copy head and the moment heads share the same
input vector. Each head writes to three dedicated output coordinates.
-/
noncomputable section UnitMatrixHeads
namespace MatrixHeads
open scoped Classical
open SparseLayer WireCount Finset Grid FixedScores BinaryPhase Balanced

variable {N M C L : ℕ}

structure Port (N M C : ℕ) where
  pos : Fin N
  tok : ℕ
  query : Fin C → ZMod M
  source : Fin C → ZMod M
  val : Fin C → ℂ

def side (g : Groups N) (s : Bool) : Finset (Fin N) := if s then g.right else g.left

def value (z : ℂ) (active : Prop) [Decidable active] (k : Fin 3) : ℝ :=
  if active then (if k = 0 then z.re else if k = 1 then z.im else 0)
  else (if k = 2 then 1 else 0)

def frame (z : Port N M C) (t : Fin 4) : ℝ :=
  if t = 0 then 1 else if t = 1 then z.pos.val else
    if t = 2 then (z.pos.val:ℝ)^2 else z.tok

def embed (g : Groups N) (L : ℕ) (z : Port N M C) : Feature C L → ℝ
  | .inl (c,t) => bit (z.query c).val t.val
  | .inr (.inl (c,s,t)) =>
    if z.pos ∈ side g s then (((2^t.val * (z.source c).val) % M : ℕ) : ℝ) else 0
  | .inr (.inr (.inl (c,s,k))) => value (z.val c) (z.pos ∈ side g s) k
  | .inr (.inr (.inr t)) => frame z t

def takeFrame (k : Fin 4) (a : ℝ) : Feature C L → ℝ :=
  select (.inr (.inr (.inr k))) a

def Q (M : ℕ) (R : ℝ) : Head C L → Inner L → Feature C L → ℝ
  | some (c,_,h), .inl t => select (.inl (c,t)) (q R (slope L M h.val))
  | none, .inr t =>
    if t = 0 then takeFrame 2 (-192 * L) else if t = 1 then takeFrame 1 (384 * L)
    else takeFrame 0 (-192 * L)
  | _, _ => fun _ => 0

def K : Head C L → Inner L → Feature C L → ℝ
  | some (c,s,_), .inl t => select (.inr (.inl (c,s,t))) 1
  | none, .inr t =>
    if t = 0 then takeFrame 0 1 else if t = 1 then takeFrame 1 1 else takeFrame 2 1
  | _, _ => fun _ => 0

def W : Head C L → Fin 3 → Feature C L → ℝ
  | some (c,s,_), k => select (.inr (.inr (.inl (c,s,k)))) 1
  | none, k => if k = 0 then takeFrame 1 1 else if k = 1 then takeFrame 3 1 else fun _ => 0

/-- Two uses of this same attention layer will suffice. -/
def run (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) : Fin N → Out C L → ℝ :=
  let R := (2:ℝ)^L
  layer R (Q M R) K (route W) (fun i => embed g L (x i))

theorem score_bank (g : Groups N) (R : ℝ) (x y : Port N M C)
    (c : Fin C) (s : Bool) (h : Fin (48 * L + 1)) :
    (∑ t : Inner L, project (embed g L x) (Q M R (some (c,s,h)) t) *
      project (embed g L y) (K (some (c,s,h)) t)) =
    ∑ t ∈ range L, (q R (slope L M h.val) * (bit (x.query c).val t : ℝ)) *
      (if y.pos ∈ side g s then (((2^t * (y.source c).val) % M : ℕ) : ℝ) else 0) := by
  rw [Fintype.sum_sum_type, ← Fin.sum_univ_eq_sum_range]
  simp only [Q, K, project_select, project_zero, embed, mul_one, mul_zero, sum_const_zero,
    add_zero]
  exact sum_congr rfl (fun t _ => by rw [mul_comm _ (q R _) ])

theorem score_copy (g : Groups N) (R : ℝ) (x y : Port N M C) (L : ℕ) :
    (∑ t : Inner L, project (embed g L x) (Q M R none t) *
      project (embed g L y) (K none t)) =
    -192 * (L:ℝ) * ((x.pos.val:ℝ) - y.pos.val)^2 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  norm_num [Q, K, takeFrame, embed, frame, show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide]
  ring

theorem bank_out (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) (k : Fin 3) :
    run g L x i (some (c,s,h), k) =
    FullHead.head ((2:ℝ)^L)
      (Network.logits (side g s) ((2:ℝ)^L) L h.val ((x i).query c) (fun j => (x j).source c))
      (fun j => value ((x j).val c) (j ∈ side g s) k) := by
  unfold run
  rw [layer_route]
  simp only [score_bank, W, project_select, embed, hp, mul_one]
  rfl

theorem copy_pos (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (L : ℕ) : ⌊run g L x i (none,0)⌋₊ = Network.keep L i Fin.val := by
  unfold run
  rw [layer_route]
  simp only [score_copy, hp]
  norm_num [W, takeFrame, embed, frame, hp, Network.keep,
    show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide]

theorem copy_tok (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (L : ℕ) : ⌊run g L x i (none,1)⌋₊ = Network.keep L i (fun j => (x j).tok) := by
  unfold run
  rw [layer_route]
  simp only [score_copy, hp]
  norm_num [W, takeFrame, embed, frame, hp, Network.keep,
    show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide]

end MatrixHeads

end UnitMatrixHeads

-- ===== Transformer.lean =====
/-!
The construction as a composition of two matrix attention layers and three
shared per-row functions. At the input each row receives only its own
public address and token. No side channel passes through either layer.
-/
noncomputable section UnitTransformer
namespace Transformer
open MatrixHeads WireCount Finset Grid Balanced PhaseKernel

variable {N M C L : ℕ}

def decodeSide (g : Groups N) (z : Out C L → ℝ)
    (c : Fin C) (s : Bool) (h : Fin (48*L+1)) : ℂ :=
  let o := fun k => z (some (c,s,h),k)
  let read := fun k => q ((2:ℝ)^L) ((#(side g (!s)):ℝ) * o k / o 2)
  (read 0 : ℂ) + (read 1 : ℂ) * Complex.I

def decodeBank (g : Groups N) (z : Out C L → ℝ) (c : Fin C) : ℂ :=
  let R := (2:ℝ)^L
  qc R (∑ h : Fin (48*L+1), qc R (weight L h.val) *
    (decodeSide g z c false h + decodeSide g z c true h))

theorem decodeSide_run (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) :
    decodeSide g (run g L x i) c s h =
    Network.pair (side g s) (side g (!s)) ((2:ℝ)^L) L h.val ((x i).query c)
      (fun j => (x j).source c) (fun j => (x j).val c) := by
  simp only [decodeSide, bank_out g x hp, Network.pair, Network.component]
  simp [value, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide]

theorem decodeBank_run (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) :
    decodeBank g (run g L x i) c =
    Network.bank g ((2:ℝ)^L) L ((x i).query c)
      (fun j => (x j).source c) (fun j => (x j).val c) := by
  simp only [decodeBank, Network.bank, decodeSide_run g x hp]
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

/-- Local pre-attention map. -/
def first (C : ℕ) (i : Fin N) (x : ZMod M) : Port N M C where
  pos := i
  tok := x.val
  query := fun c => (Packed.indexOf i c : ZMod M)
  source := fun _ => x
  val := fun _ => 1

def address [NeZero N] (n : ℕ) : Fin N := ⟨n % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem address_val [NeZero N] (i : Fin N) : address i.val = i := by
  ext
  exact Nat.mod_eq_of_lt i.isLt

/-- Local map between layers. It sees only one output row. -/
def second [NeZero N] (M : ℕ) (g : Groups N) (z : Out C L → ℝ) : Port N M C where
  pos := address ⌊z (none,0)⌋₊
  tok := ⌊z (none,1)⌋₊
  query := fun _ => (⌊z (none,1)⌋₊ : ZMod M)
  source := fun c => ((⌊z (none,0)⌋₊ + c.val * N : ℕ) : ZMod M)
  val := fun c => if ⌊z (none,0)⌋₊ + c.val * N < M then
                   qc ((2:ℝ)^L) ((decodeBank g z c)^2)
                 else 0

/-- Local readout, followed by a real-part threshold in the decision theorem. -/
def last (M : ℕ) (g : Groups N) (z : Out C L → ℝ) : ℂ :=
  qc ((2:ℝ)^L) ((∑ c : Fin C, decodeBank g z c) / (M:ℂ))

def mid [NeZero N] (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : Port N M C :=
  second M g (run g L (fun j => first C j (x j)) i)

def apply [NeZero N] (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  last M g (run g L (mid g L C x) i)

theorem mid_pos [NeZero N] (g : Groups N) (hL : 2 ≤ L) (C : ℕ) (x : Fin N → ZMod M)
    (i : Fin N) : (mid g L C x i).pos = i := by
  change address ⌊run g L (fun j => first C j (x j)) i (none,0)⌋₊ = i
  rw [copy_pos _ _ (fun _ => rfl), Network.keep_eq hL, address_val]

theorem apply_eq [NeZero N] (g : Groups N) (hL : 2 ≤ L) (C : ℕ)
    (x : Fin N → ZMod M) (i : Fin N) :
    apply g L C x i = Network.compute g L C x i := by
  have hp : ∀ j, (first C j (x j)).pos = j := fun _ => rfl
  simp only [apply, last, decodeBank_run g L _ (mid_pos g hL C x)]
  simp only [mid, second, copy_pos g _ hp, copy_tok g _ hp, decodeBank_run g L _ hp]
  rfl

theorem count_error [NeZero N] [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L) (hn' : N ≤ 2^L)
    (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M) (x : Fin N → ZMod M) (i : Fin N) :
    ‖apply (halves hn) L C x i - (Match3.count x i : ℂ)‖ < 1/2 := by
  rw [apply_eq _ hL, Network.compute_eq _ hL]
  exact FixedMatch.count_error _ hL rfl hn' hm hc hc' x i

theorem all_moduli [NeZero N] [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L) (hn' : N ≤ 2^L)
    (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M) (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (apply (halves hn) L C x i).re ↔ ∃ j k, x i + x j + x k = 0 := by
  rw [apply_eq _ hL]
  exact Network.all_moduli hn hL hn' hm hc hc' x i

/-- Two matrix attention layers, no additional rows, and exactly two slots. -/
theorem match3 [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (apply (halves hn) (FixedMatch.bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  rw [apply_eq _ (show 2 ≤ FixedMatch.bits N from le_max_left _ _)]
  exact Network.match3 hn x i

end Transformer

end UnitTransformer

-- ===== Separation.lean =====
/-!
Explicit size and depth comparison for N ≥ 2^48.
This threshold is only a convenient sufficient bound.
-/
noncomputable section UnitSeparation
namespace Separation
open WireCount FixedMatch Balanced

variable {N M H m p L : ℕ}

def width (C L : ℕ) : ℕ :=
  max (Fintype.card (Feature C L))
    (max (Fintype.card (Inner L))
      (max (Fintype.card (Head C L)) (Fintype.card (Out C L))))

theorem near_linear [NeZero N] [NeZero M] (hn : 2 ≤ N) (h₁ : N < M) (h₂ : M ≤ 2*N)
    (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (Transformer.apply (halves hn) (bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  have he : 2*N ≤ 2 ^ bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact Transformer.all_moduli (L:=bits N) hn (le_max_left _ _) (by omega) (by omega) h₂ (by omega) x i

theorem upper [NeZero N] (hn : 2 ≤ N) :
    (∀ (x : Fin N → ZMod (2*N)) (i : Fin N),
      1/2 < (Transformer.apply (halves hn) (bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0) ∧
    width 2 (bits N) ≤ 600 * bits N ∧
    Fintype.card (Head 2 (bits N)) = 192 * bits N + 5 ∧
    width 2 (bits N) * (768*bits N) * Fintype.card (Head 2 (bits N)) * 2 ≤
      200000000 * (bits N)^3 := by
  have hl : 2 ≤ bits N := le_max_left _ _
  have hw := max_width (show 1 ≤ 2 by decide) hl
  refine ⟨Transformer.match3 hn, hw, ?_, ?_⟩
  · rw [card_head]
  · exact param_count_le (show 1 ≤ 2 by decide) hl hw le_rfl rfl

lemma cubic (hL : 49 ≤ L) : 2^31 * L^3 < 2^L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have he : 5*(n+1) ≤ 6*n := by omega
    have hf : (n+1)^3 ≤ 2*n^3 := by nlinarith [Nat.pow_le_pow_left he 3]
    rw [pow_succ 2 n]
    omega

lemma large (hn : 2^48 ≤ N) : 2^29 * (bits N)^3 < N := by
  have h1 : 48 < Nat.clog 2 (2*N) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have he := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < 2*N by omega)
  have hs : (Nat.clog 2 (2*N)).pred + 1 = bits N := by rw [Nat.pred_eq_sub_one]; unfold bits; omega
  have hlt := cubic (L:=bits N) (by unfold bits; omega)
  have hx : 2^(bits N) < 2*N*2 := by
    rw [← hs, pow_succ]
    exact Nat.mul_lt_mul_of_pos_right he (by decide)
  omega

theorem too_small (hn : 2^48 ≤ N)
    (hm : m ≤ 600 * bits N) (hp : p ≤ 768 * bits N) (hh : H ≤ 192 * bits N + 5) :
    2 * H * (m+1) * (p + Nat.clog 2 N + 2) < Encoding.half N := by
  have hl : 2 ≤ bits N := le_max_left _ _
  have hc : Nat.clog 2 N ≤ bits N :=
    (Nat.clog_mono_right 2 (show N ≤ 2*N by omega)).trans (le_max_right _ _)
  have ht := large hn
  have hpos : 0 < (bits N)^3 := by positivity
  calc
    _ ≤ 2 * (195*bits N) * (601*bits N) * (770*bits N) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ = (2 * 195 * 601 * 770) * (bits N)^3 := by ring
    _ < Encoding.half N := by unfold Encoding.half; omega

/-- A single layer with the given width, number of heads, and word budget
fails on some sequence, even with arbitrary per-key scores and values at the
fixed output query, and even if all head outputs are shown to the decoder. -/
theorem one_layer_fails [NeZero N] (hn : 2^48 ≤ N)
    (hm : m ≤ 600 * bits N) (hp : p ≤ 768 * bits N) (hh : H ≤ 192 * bits N + 5)
    (R : ℝ) (t : OneLayer.Scores N H) (v : OneLayer.Values N H m)
    (out : (Fin H → Fin m → ℝ) → Prop)
    (massBound : ∀ x : Fin N → OneLayer.Token N, x 0 = 1 → ∀ h j,
      |OneLayer.E R t h j (x j)| ≤ (2:ℤ)^p)
    (termBound : ∀ x : Fin N → OneLayer.Token N, x 0 = 1 → ∀ h k j,
      |OneLayer.U R t v h k (OneLayer.denom R t x h) j (x j)| ≤ (2:ℤ)^p) :
    ∃ x : Fin N → OneLayer.Token N, x 0 = 1 ∧
      ¬ (out (OneLayer.result R t v x) ↔ ∃ j k, x 0 + x j + x k = 0) := by
  by_contra! h
  exact (Nat.not_le_of_gt (too_small hn hm hp hh))
    (OneLayer.lower (by omega) R t v out massBound termBound h)

end Separation

end UnitSeparation

-- ===== Growth.lean =====
noncomputable section UnitGrowth
namespace Growth

open Filter Asymptotics

private lemma bits_le_log (N : ℕ) (hN : 4 ≤ N) :
    (FixedMatch.bits N : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
  have hclog_gt : 1 < Nat.clog 2 (2 * N) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have hbits : FixedMatch.bits N = Nat.clog 2 (2 * N) := by
    unfold FixedMatch.bits
    omega
  have hlt : 2 ^ (Nat.clog 2 (2 * N)).pred < 2 * N :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have hpow : 2 ^ FixedMatch.bits N < 4 * N := by
    have hs : (Nat.clog 2 (2 * N)).pred + 1 = FixedMatch.bits N := by
      rw [Nat.pred_eq_sub_one, hbits]
      omega
    rw [← hs, pow_succ]
    omega
  have hpowR : ((2 : ℝ) ^ FixedMatch.bits N) < (4 : ℝ) * (N : ℝ) := by
    exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ FixedMatch.bits N) < Real.log ((4 : ℝ) * (N : ℝ)) :=
    Real.log_lt_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
  have hlog4 : Real.log (4 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

theorem subpower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, (200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3 < (N : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 200000000 * (2 / Real.log 2) ^ 3
  have hC : 0 < C := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hδ).bound (by positivity : 0 < (2 * C)⁻¹)
  have hnat : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ) ^ (3 : ℝ)‖ ≤ (2 * C)⁻¹ * ‖(N : ℝ) ^ δ‖ :=
    tendsto_natCast_atTop_atTop.eventually ho
  filter_upwards [hnat, eventually_ge_atTop 4] with N hN h4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hrpow_pos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
      Real.norm_of_nonneg hrpow_pos.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hN
  have hb := bits_le_log N h4
  have hb3 : (FixedMatch.bits N : ℝ) ^ 3 ≤ ((2 / Real.log 2) * Real.log (N : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hb 3
  have hstep : (200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3 ≤ C * Real.log (N : ℝ) ^ 3 := by
    calc (200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3
        ≤ 200000000 * ((2 / Real.log 2) * Real.log (N : ℝ)) ^ 3 := by gcongr
      _ = C * Real.log (N : ℝ) ^ 3 := by simp only [C]; ring
  have hstep2 : C * Real.log (N : ℝ) ^ 3 ≤ (1 / 2) * (N : ℝ) ^ δ := by
    have hmul := mul_le_mul_of_nonneg_left hN hC.le
    calc C * Real.log (N : ℝ) ^ 3
        ≤ C * ((2 * C)⁻¹ * (N : ℝ) ^ δ) := hmul
      _ = (1 / 2) * (N : ℝ) ^ δ := by field_simp
  linarith

end Growth

end UnitGrowth

-- ===== Reachable.lean =====
/-!
Each of the two layers is evaluated on bounded ports. The second layer
gets its token and its position by reading a column of the first one.
-/
noncomputable section UnitReachable
namespace Reachable
open MatrixHeads WireCount Finset Grid Balanced Transformer

variable {N M L C : ℕ}

structure Valid (L : ℕ) (x : Fin N → Port N M C) : Prop where
  pos : ∀ i, (x i).pos = i
  tok : ∀ i, (x i).tok ≤ 2^L
  val : ∀ i c, ‖(x i).val c‖ ≤ 4*((2:ℝ)^L)^2

theorem first [NeZero M] (hm : M ≤ 2^L) (C : ℕ) (x : Fin N → ZMod M) :
    Valid L (fun i => Transformer.first C i (x i)) := by
  refine ⟨fun _ => rfl, fun i => (ZMod.val_lt (x i)).le.trans hm, ?_⟩
  intro i c
  have h : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  change ‖(1:ℂ)‖ ≤ _
  rw [norm_one]
  nlinarith

theorem mid_tok [NeZero N] (g : Groups N) (hL : 2 ≤ L) (C : ℕ) (x : Fin N → ZMod M)
    (i : Fin N) : (mid g L C x i).tok = (x i).val := by
  change ⌊run g L (fun j => Transformer.first C j (x j)) i (none,1)⌋₊ = _
  rw [copy_tok _ _ (fun _ => rfl), Network.keep_eq hL]
  rfl

theorem mid_val [NeZero N] (g : Groups N) (hL : 2 ≤ L) (x : Fin N → ZMod M)
    (i : Fin N) (c : Fin C) :
    (mid g L C x i).val c =
      if Packed.indexOf i c < M then
        FixedMatch.square g ((2:ℝ)^L) L x (Packed.indexOf i c : ZMod M)
      else 0 := by
  have hp : ∀ j, (Transformer.first C j (x j)).pos = j := fun _ => rfl
  simp only [mid, Transformer.second, copy_pos g _ hp, Network.keep_eq hL,
    decodeBank_run g L _ hp, Network.bank_eq g (FullHead.grid_one L)]
  rfl

theorem second [NeZero N] [NeZero M] (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (C : ℕ) (x : Fin N → ZMod M) :
    Valid L (mid g L C x) := by
  refine ⟨mid_pos g hL C x, ?_, ?_⟩
  · intro i
    rw [mid_tok g hL]
    exact (ZMod.val_lt (x i)).le.trans hm
  · intro i c
    rw [mid_val g hL]
    split
    · exact FixedMatch.square_size g hL rfl hn hm x _
    · rw [norm_zero]; positivity

end Reachable

end UnitReachable

-- ===== HeadWords.lean =====
/-!
Integer word-size bounds for the individual exponential masses, weighted summands,
and scaled head output of `OneLayer` / `FullHead.head`.
-/

noncomputable section UnitHeadWords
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

end UnitHeadWords

-- ===== ProjectionBounds.lean =====
noncomputable section UnitProjectionBounds
namespace ProjectionBounds
open SparseLayer WireCount MatrixHeads Grid Balanced

variable {N M C L : ℕ} {R : ℝ}

theorem nonpos (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (x y : Port N M C) (h : Head C L) :
    (∑ t : Inner L, project (embed g L x) (Q M R h t) * project (embed g L y) (K h t)) ≤ 0 := by
  rcases h with _ | ⟨c, s, h⟩
  · rw [score_copy]
    have hL0 : -192 * (L : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact mul_nonpos_of_nonpos_of_nonneg hL0 (sq_nonneg _)
  · rw [score_bank]
    have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
    have hq : q R (FixedScores.slope L M h.val) ≤ 0 :=
      (q_le hr _).trans (FixedScores.slope_nonpos L M h.val)
    refine Finset.sum_nonpos fun t _ => ?_
    refine mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hq (Nat.cast_nonneg _)) ?_
    split_ifs <;> positivity

theorem val_bound (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hn : N ≤ 2^L)
    (x : Port N M C) (ht : x.tok ≤ 2^L) (hv : ∀ c, ‖x.val c‖ ≤ 4*R^2)
    (h : Head C L) (o : Out C L) :
    |project (embed g L x) (route W h o)| ≤ 4*R^2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hR0 : 0 ≤ 4 * R ^ 2 := by positivity
  have h1R : 1 ≤ 4 * R ^ 2 := by nlinarith
  have hRR : R ≤ 4 * R ^ 2 := by nlinarith
  rcases o with ⟨h', k⟩
  by_cases hh : h = h'
  · subst hh
    rcases h with _ | ⟨c, s, h⟩
    · fin_cases k
      · norm_num [route, W, takeFrame, embed, frame, project_select,
          show (1 : Fin 4) ≠ 0 by decide]
        have hpos : (x.pos.val : ℝ) ≤ R := by
          rw [hR]
          exact_mod_cast (x.pos.isLt.le.trans hn)
        exact hpos.trans hRR
      · norm_num [route, W, takeFrame, embed, frame, project_select,
          show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 2 by decide]
        have htok : (x.tok : ℝ) ≤ R := by
          rw [hR]
          exact_mod_cast ht
        exact htok.trans hRR
      · norm_num [route, W, project_zero]
        exact sq_nonneg R
    · simp only [route, ↓reduceIte, W, project_select, embed, value, mul_one]
      split_ifs
      · exact (Complex.abs_re_le_norm (x.val c)).trans (hv c)
      · exact (Complex.abs_im_le_norm (x.val c)).trans (hv c)
      · simpa using hR0
      · simpa using h1R
      · simpa using hR0
  · simp only [route, hh, ↓reduceIte, project_zero, abs_zero]
    exact hR0

end ProjectionBounds

end UnitProjectionBounds

-- ===== RangeBudget.lean =====
/-!
Finite-range and bit-width budget bounds for the quantized weight sum,
arbitrary partial sums, and wide fixed-point scaled numerators.
-/
noncomputable section UnitRangeBudget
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

end UnitRangeBudget

-- ===== Certificate.lean =====
/-!
Entrypoint for the two-layer construction and bit bounds.
The one-layer comparison uses the same grid and the same two kinds of
bounded summands. It even allows arbitrary scalar scores for the fixed
target and access to each head separately.
-/
noncomputable section UnitCertificate
namespace Certificate
open SparseLayer WireCount MatrixHeads Grid Balanced FixedMatch Separation

variable {N M L C : ℕ}

def logit (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (i : Fin N) (h : Head C L) (j : Fin N) : ℝ :=
  ∑ t : Inner L, project (embed g L (x i)) (Q M ((2:ℝ)^L) h t) *
    project (embed g L (x j)) (K h t)

def val (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (h : Head C L) (o : Out C L) (j : Fin N) : ℝ :=
  project (embed g L (x j)) (route W h o)

/-- Magnitudes in integer ticks on a 192L fractional-bit grid. -/
structure Within (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) : Prop where
  exponential : ∀ i h j,
    |OneLayer.mass ((2:ℝ)^L) (logit g L x i h j)| ≤ (2:ℤ)^(384*L)
  weighted : ∀ i h o j, |OneLayer.term ((2:ℝ)^L) (logit g L x i h j) (val g L x h o j)
    (∑ k, OneLayer.mass ((2:ℝ)^L) (logit g L x i h k))| ≤ (2:ℤ)^(384*L)
  output : ∀ i o, ∃ z : ℤ, |z| ≤ (2:ℤ)^(384*L) ∧
    run g L x i o = (z:ℝ)/((2:ℝ)^L)^192

theorem within (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → Port N M C) (hx : Reachable.Valid L x) : Within g L x := by
  have hv (h : Head C L) (o : Out C L) (j : Fin N) :
      |val g L x h o j| ≤ 4*((2:ℝ)^L)^2 :=
    ProjectionBounds.val_bound g hL rfl hn (x j) (hx.tok j) (hx.val j) h o
  constructor
  · exact fun i h j => HeadWords.mass hL rfl (ProjectionBounds.nonpos g hL rfl (x i) (x j) h)
  · exact fun i h o j => HeadWords.term hL rfl (logit g L x i h) _ (hv h o) j
  · rintro i ⟨h,k⟩
    have he := HeadWords.output hL rfl hn (logit g L x i h) _ (hv h (h,k))
    unfold run
    rw [layer_route]
    have hev : val g L x h (h,k) = fun j => project (embed g L (x j)) (W h k) := by
      funext j
      simp [val, route]
    rw [hev] at he
    exact he

/-- The actual two-layer matrices fit the mass and term bounds used by
OneLayer.lower. The readout is within a half-unit of the ordered count. -/
theorem two_layers [NeZero N] [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L)
    (hn' : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) :
    Within (halves hn) L (fun i => Transformer.first C i (x i)) ∧
    Within (halves hn) L (Transformer.mid (halves hn) L C x) ∧
    ∀ i, ‖Transformer.apply (halves hn) L C x i - (Match3.count x i : ℂ)‖ < 1/2 ∧
      (1/2 < (Transformer.apply (halves hn) L C x i).re ↔ ∃ j k, x i + x j + x k = 0) := by
  refine ⟨within _ hL hn' _ (Reachable.first hm C x),
    within _ hL hn' _ (Reachable.second _ hL hn' hm C x), fun i =>
    ⟨Transformer.count_error hn hL hn' hm hc hc' x i,
      Transformer.all_moduli hn hL hn' hm hc hc' x i⟩⟩

/-- A uniform-in-input, subpolynomial-resource family at M = 2N.
The position is a public part of every input row. -/
theorem subpower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ hn : 2 ≤ N, ∃ _nz : NeZero N,
      ((width 2 (bits N) * (768*bits N) * Fintype.card (Head 2 (bits N)) * 2 : ℕ) : ℝ)
        < (N:ℝ)^δ ∧
      ∀ (x : Fin N → ZMod (2*N)),
        Within (halves hn) (bits N) (fun i => Transformer.first 2 i (x i)) ∧
        Within (halves hn) (bits N) (Transformer.mid (halves hn) (bits N) 2 x) ∧
        ∀ i, 1/2 < (Transformer.apply (halves hn) (bits N) 2 x i).re ↔
          ∃ j k, x i + x j + x k = 0 := by
  filter_upwards [Growth.subpower δ hδ, Filter.eventually_ge_atTop 2] with N he hn
  letI : NeZero N := ⟨by omega⟩
  refine ⟨hn, inferInstance, lt_of_le_of_lt ?_ he, ?_⟩
  · exact_mod_cast (Separation.upper hn).2.2.2
  · intro x
    have hm : 2*N ≤ 2 ^ bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hw := two_layers (L:=bits N) (C:=2) hn (le_max_left _ _)
      (by omega) hm le_rfl (by omega) x
    exact ⟨hw.1, hw.2.1, fun i => (hw.2.2 i).2⟩

end Certificate

end UnitCertificate

-- ===== BoundaryLayer.lean =====
/-!
Use exactly the original Q,K,V. Since V routes different heads to disjoint
triples of columns, each output column is the result of its unique owner.
Here softmax and its weighted mean are real, followed by one truncation of
the output coordinate. The local map adds 1/2 to copy fields before flooring.
-/
noncomputable section UnitBoundaryLayer
namespace BoundaryLayer
open SparseLayer MatrixHeads WireCount Finset Balanced PhaseKernel Grid
open Transformer BoundaryBank

variable {N M C L : ℕ}

def attend (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (i : Fin N) (o : Out C L) : ℝ :=
  RealHead.head ((2:ℝ)^L) (Certificate.logit g L x i o.1)
    (fun j => project (embed g L (x j)) (W o.1 o.2)) +
    if o.1 = none then 1/2 else 0

theorem copy_position (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (hL : 2 ≤ L) (hn : N ≤ 2^L) :
    ⌊attend g L x i (none,0)⌋₊ = i.val := by
  refine Eq.trans ?_ (RealHead.keep_eq hL hn i Fin.val
    (fun j => j.isLt.le.trans hn))
  unfold attend RealHead.keep Certificate.logit
  simp only [score_copy, hp]
  norm_num [W, takeFrame, embed, frame, hp]

theorem copy_token (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (hL : 2 ≤ L) (hn : N ≤ 2^L) (ht : ∀ j, (x j).tok ≤ 2^L) :
    ⌊attend g L x i (none,1)⌋₊ = (x i).tok := by
  refine Eq.trans ?_ (RealHead.keep_eq hL hn i (fun j => (x j).tok) ht)
  unfold attend RealHead.keep Certificate.logit
  simp only [score_copy, hp]
  norm_num [W, takeFrame, embed, frame,
    show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide]

theorem out (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) (k : Fin 3) :
    attend g L x i (some (c,s,h),k) =
    RealHead.head ((2:ℝ)^L)
      (Network.logits (side g s) ((2:ℝ)^L) L h.val ((x i).query c) (fun j => (x j).source c))
      (fun j => value ((x j).val c) (j ∈ side g s) k) := by
  unfold attend Certificate.logit
  simp only [score_bank, W, project_select, embed, hp, mul_one, reduceCtorEq,
    if_false, add_zero]
  rfl

theorem recover {s r : Finset (Fin N)} (hd : Disjoint s r) (hc : s ∪ r = univ)
    (R : ℝ) (L h : ℕ) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℝ) :
    let t := Network.logits s R L h a b
    q R ((#r:ℝ) * RealHead.head R t (fun j => if j ∈ s then v j else 0) /
      RealHead.head R t (fun j => if j ∈ s then 0 else 1)) =
    RealCoord.coord R s (#r) (fun j => Real.exp (FixedScores.score R L a (b j) h)) v := by
  have hr : (fun j => if j ∈ s then (0:ℝ) else 1) = (fun j => if j ∈ r then 1 else 0) := by
    funext j
    have hu : j ∈ s ∪ r := hc.symm ▸ mem_univ j
    rcases mem_union.mp hu with hs | hr
    · simp [hs, disjoint_left.mp hd hs]
    · simp [hr, disjoint_right.mp hd hr]
  dsimp only
  rw [hr, Network.logits_eq]
  unfold RealHead.head
  rw [← hc, SoftmaxSums.softmaxValue_eq_union_sum hd, SoftmaxSums.softmaxRef_eq_union_sum hd]
  rfl

theorem read_side (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) :
    decodeSide g (attend g L x i) c s h =
      halfMoment ((2:ℝ)^L) (side g s) (#(side g (!s)))
      (fun j => Real.exp (FixedScores.score ((2:ℝ)^L) L ((x i).query c) ((x j).source c) h.val))
      (fun j => (x j).val c) := by
  have hd : Disjoint (side g s) (side g (!s)) := by cases s; exact g.disjoint; exact g.disjoint.symm
  have hc : side g s ∪ side g (!s) = univ := by
    cases s
    · exact g.cover
    · rw [union_comm]
      exact g.cover
  simp only [decodeSide, out g x hp, halfMoment]
  simp only [value, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide,
    if_true, if_false]
  rw [recover hd hc _ _ _ _ _ (fun j => ((x j).val c).re),
    recover hd hc _ _ _ _ _ (fun j => ((x j).val c).im)]

theorem read_bank (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) :
    decodeBank g (attend g L x i) c =
    bank g ((2:ℝ)^L) L ((x i).query c)
      (fun j => (x j).source c) (fun j => (x j).val c) := by
  simp only [decodeBank, bank, read_side g x hp]
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

end BoundaryLayer

end UnitBoundaryLayer

-- ===== BoundaryTransformer.lean =====
/-!
Second convention. The exact softmax weighted mean is rounded once on
output. All inputs to the shared row maps remain finite. Both conventions
use the same projections, coefficient and slope grids, heads and width.
See ExactMatch3 and DepthGap for matching one-layer lower bounds.
-/
noncomputable section UnitBoundaryTransformer
namespace BoundaryTransformer
open MatrixHeads WireCount Finset Balanced Grid BoundaryLayer BoundaryBank Packed

variable {N M L C : ℕ}

def middle [NeZero N] (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  Transformer.second M g (attend g L (fun j => Transformer.first C j (x j)) i)

def apply [NeZero N] (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  Transformer.last M g (attend g L (middle g L C x) i)

def coeff (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  bank g ((2:ℝ)^L) L r x (fun _ => 1)

def sq (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  qc ((2:ℝ)^L) ((coeff g L x r)^2)

def slot (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (i : Fin N) (c : Fin C) : ℂ :=
  bank g ((2:ℝ)^L) L (x i) (fun j => (indexOf j c : ZMod M))
    (fun j => if indexOf j c < M then sq g L x (indexOf j c : ZMod M) else 0)

theorem apply_eq [NeZero N] [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (hm : M ≤ 2^L) (C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :
    apply g L C x i = qc ((2:ℝ)^L) ((∑ c : Fin C, slot g L x i c) / (M:ℂ)) := by
  have hp : ∀ j, (Transformer.first C j (x j)).pos = j := fun _ => rfl
  have ht : ∀ j, (Transformer.first C j (x j)).tok ≤ 2^L := (Reachable.first hm C x).tok
  have hp' : ∀ j, (middle g L C x j).pos = j := by
    intro j
    simp only [middle, Transformer.second, copy_position g _ hp _ hL hn, Transformer.address_val]
  simp only [apply, Transformer.last, read_bank g L _ hp']
  simp only [middle, Transformer.second, copy_position g _ hp _ hL hn,
    copy_token g _ hp _ hL hn ht, read_bank g L _ hp]
  simp only [Transformer.first, ZMod.natCast_zmod_val]
  rfl

theorem coeff_bound [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖coeff g L x r - TwoRound.first L x r‖ ≤ 2/((2:ℝ)^L)^24 := by
  have hr := HeadError.four_le_two_pow hL
  exact BoundaryBank.error g hL rfl hn hm r x _ (fun _ => by rw [norm_one]; nlinarith)

theorem size [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖sq g L x r‖ ≤ 4*((2:ℝ)^L)^2 := by
  let R := (2:ℝ)^L
  have hr := HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by unfold R; exact_mod_cast hn
  have hA : ‖coeff g L x r - Match3.spectrum x r‖ ≤ 1/R^8 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (TwoRound.first L x r) _).trans
    ((add_le_add (coeff_bound g hL hn hm x r)
      (TwoRound.first_error (by omega : 0 < L) hm x r)).trans (Margins.first hr hn'))
  have hnorm : ‖coeff g L x r‖ ≤ R + 1/R^8 := by
    linarith [Match3.spectrum_bound x r, norm_sub_norm_le (coeff g L x r) (Match3.spectrum x r)]
  have hq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hd := (norm_sub_norm_le (sq g L x r) ((coeff g L x r)^2)).trans
    ((qc_err hr _).trans (FixedRow.eps hr (show 8 ≤ 190 by decide)))
  rw [norm_pow] at hd
  change ‖sq g L x r‖ ≤ 4*R^2
  linarith [Margins.size hr]

theorem count_error [NeZero N] [NeZero M] (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖apply g L C x i - (Match3.count x i : ℂ)‖ < 1/2 := by
  have hr := HeadError.four_le_two_pow hL
  apply TwoRound.robust_count hL rfl hn hm x i (coeff g L x) (sq g L x)
  · exact coeff_bound g hL hn hm x
  · intro r
    exact (qc_err hr _).trans (FixedRow.eps hr (by decide))
  · apply Packed.merge hr hc hc' x i (sq g L x) (slot g L x i)
    · intro c
      apply BoundaryBank.error g hL rfl hn hm
      intro j
      split
      · exact size g hL hn hm x _
      · rw [norm_zero]; positivity
    · rw [apply_eq g hL hn hm]
      exact (qc_err hr _).trans ((FixedRow.eps hr (show 24 ≤ 190 by decide)).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

theorem match3 [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (apply (halves hn) (FixedMatch.bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  have hL : 2 ≤ FixedMatch.bits N := le_max_left _ _
  have hm : 2*N ≤ 2^FixedMatch.bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact Match3.threshold x i _ (count_error _ hL (by omega) hm le_rfl (by omega) x i)

end BoundaryTransformer

end UnitBoundaryTransformer

-- ===== FourierLayer.lean =====
/-!
A reusable one-layer transform with independently chosen query and
source addresses, and bounded complex values (pairs of real coordinates).
Both arithmetic conventions share the same Q, K and V projections.
-/
noncomputable section UnitFourierLayer
namespace FourierLayer
open Finset MatrixHeads Balanced WireCount Transformer Grid

inductive Mode where
  | fixed
  | boundary

variable {N M L C : ℕ}

def attend (mode : Mode) (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) (i : Fin N) :
    Out C L → ℝ :=
  match mode with
  | .fixed => run g L x i
  | .boundary => BoundaryLayer.attend g L x i

def bank (mode : Mode) (g : Groups N) (L : ℕ)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  match mode with
  | .fixed => FixedRow.run g ((2:ℝ)^L) L a b v
  | .boundary => BoundaryBank.bank g ((2:ℝ)^L) L a b v

theorem decode (mode : Mode) (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) :
    decodeBank g (attend mode g L x i) c =
    bank mode g L ((x i).query c) (fun j => (x j).source c) (fun j => (x j).val c) := by
  cases mode with
  | fixed =>
    simp only [attend, bank, decodeBank_run g L x hp, Network.bank_eq g (FullHead.grid_one L)]
  | boundary => exact BoundaryLayer.read_bank g L x hp i c

theorem copy (mode : Mode) (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → Port N M C) (hx : Reachable.Valid L x) (i : Fin N) :
    ⌊attend mode g L x i (none,0)⌋₊ = i.val ∧
    ⌊attend mode g L x i (none,1)⌋₊ = (x i).tok := by
  cases mode with
  | fixed =>
    rw [attend, copy_pos g x hx.pos, copy_tok g x hx.pos, Network.keep_eq hL, Network.keep_eq hL]
    exact ⟨rfl,rfl⟩
  | boundary =>
    exact ⟨BoundaryLayer.copy_position g x hx.pos i hL hn,
      BoundaryLayer.copy_token g x hx.pos i hL hn hx.tok⟩

theorem error [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2) :
    ‖bank mode g L a b v - Transforms.transform L a b v‖ ≤ 2/((2:ℝ)^L)^24 := by
  cases mode with
  | fixed => exact FixedRow.error g hL rfl hn hm a b v hv
  | boundary => exact BoundaryBank.error g hL rfl hn hm a b v hv

/-- Weighted character sum, with all arithmetic and kernel errors included. -/
theorem accurate [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ)
    (V : ℝ) (hV : V ≤ 4*((2:ℝ)^L)^2) (hv : ∀ j, ‖v j‖ ≤ V) :
    ‖bank mode g L a b v - Transforms.exact a b v‖ ≤
      2/((2:ℝ)^L)^24 + N * (1/((2:ℝ)^L)^10 * V) := by
  have ht := Transforms.transform_error (by omega : 0 < L) hm a b v V hv
  rw [Fintype.card_fin] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Transforms.transform L a b v) _).trans
    (add_le_add (error mode g hL hn hm a b v (fun j => (hv j).trans hV)) ht)

/-- Actual one-layer matrix computation. Each slot may carry different
addresses and different values. Inputs need not be equally spaced. -/
theorem matrix [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → Port N M C)
    (hp : ∀ j, (x j).pos = j) (i : Fin N) (c : Fin C)
    (V : ℝ) (hV : V ≤ 4*((2:ℝ)^L)^2) (hv : ∀ j, ‖(x j).val c‖ ≤ V) :
    ‖decodeBank g (attend mode g L x i) c -
      ∑ j, ZMod.stdAddChar ((x i).query c * (x j).source c) * (x j).val c‖ ≤
    2/((2:ℝ)^L)^24 + N * (1/((2:ℝ)^L)^10 * V) := by
  rw [decode mode g L x hp i c]
  exact accurate mode g hL hn hm _ _ _ V hV hv

theorem unit [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖bank mode g L a b v - Transforms.exact a b v‖ ≤ 1/((2:ℝ)^L)^8 := by
  have hr := HeadError.four_le_two_pow hL
  have he := accurate mode g hL hn hm a b v 1 (by nlinarith) hv
  rw [mul_one] at he
  exact he.trans (Margins.first hr (by exact_mod_cast hn))

end FourierLayer

end UnitFourierLayer

-- ===== GenericHead.lean =====
/-!
A generic masked-softmax head and balanced two-piece moment recovery,
shared across both arithmetic modes (`fixed` and `boundary`).
-/
noncomputable section UnitGenericHead
namespace GenericHead
open Finset Grid Balanced FourierLayer

def head {N : ℕ} (mode : Mode) (R : ℝ) (t v : Fin N → ℝ) : ℝ :=
  match mode with
  | .fixed => FullHead.head R t v
  | .boundary => RealHead.head R t v

def expVal (mode : Mode) (R z : ℝ) : ℝ :=
  match mode with
  | .fixed => q R (Real.exp z)
  | .boundary => Real.exp z

def piece {N : ℕ} (mode : Mode) (R : ℝ) (s r : Finset (Fin N)) (t : Fin N → ℝ)
    (v : Fin N → ℂ) : ℂ :=
  let score := fun j => if j ∈ s then t j else 0
  let flag := head mode R score (fun j => if j ∈ s then 0 else 1)
  let re := q R ((#r : ℝ) * head mode R score (fun j => if j ∈ s then (v j).re else 0) / flag)
  let im := q R ((#r : ℝ) * head mode R score (fun j => if j ∈ s then (v j).im else 0) / flag)
  (re : ℂ) + (im : ℂ) * Complex.I

def moment {N : ℕ} (mode : Mode) (g : Groups N) (R : ℝ) (t : Fin N → ℝ) (v : Fin N → ℂ) : ℂ :=
  piece mode R g.left g.right t v + piece mode R g.right g.left t v

private theorem boundary_coord {N : ℕ} {s r : Finset (Fin N)} (hd : Disjoint s r)
    (hc : s ∪ r = univ) (R : ℝ) (t v : Fin N → ℝ) :
    let score := fun j => if j ∈ s then t j else 0
    q R ((#r : ℝ) * RealHead.head R score (fun j => if j ∈ s then v j else 0) /
      RealHead.head R score (fun j => if j ∈ s then 0 else 1)) =
    RealCoord.coord R s (#r) (fun j => Real.exp (t j)) v := by
  have hr : (fun j => if j ∈ s then (0 : ℝ) else 1) = (fun j => if j ∈ r then 1 else 0) := by
    funext j
    have hu : j ∈ s ∪ r := hc.symm ▸ mem_univ j
    rcases mem_union.mp hu with hs | hr
    · simp [hs, disjoint_left.mp hd hs]
    · simp [hr, disjoint_right.mp hd hr]
  dsimp only
  rw [hr]
  unfold RealHead.head
  rw [← hc, SoftmaxSums.softmaxValue_eq_union_sum hd, SoftmaxSums.softmaxRef_eq_union_sum hd]
  rfl

private theorem piece_fixed {N : ℕ} {R : ℝ} (ho : q R 1 = 1) {s r : Finset (Fin N)}
    (hd : Disjoint s r) (hc : s ∪ r = univ) (u : Fin N → ℝ) (v : Fin N → ℂ) :
    piece .fixed R s r u v =
      FixedHeads.side R s (#r) (fun j => expVal .fixed R (u j)) v := by
  unfold piece head expVal FixedHeads.side
  dsimp only
  rw [FullHead.masked R ho s r hd hc u (fun j => (v j).re),
    FullHead.masked R ho s r hd hc u (fun j => (v j).im)]

private theorem piece_boundary {N : ℕ} {R : ℝ} {s r : Finset (Fin N)}
    (hd : Disjoint s r) (hc : s ∪ r = univ) (u : Fin N → ℝ) (v : Fin N → ℂ) :
    piece .boundary R s r u v =
      BoundaryBank.halfMoment R s (#r) (fun j => expVal .boundary R (u j)) v := by
  unfold piece head expVal BoundaryBank.halfMoment
  dsimp only
  rw [boundary_coord hd hc R u (fun j => (v j).re),
    boundary_coord hd hc R u (fun j => (v j).im)]

private theorem piece_err {N : ℕ} {R : ℝ} (mode : Mode) (hr : 4 ≤ R) (ho : q R 1 = 1)
    {s r : Finset (Fin N)} (hd : Disjoint s r) (hc : s ∪ r = univ)
    (hs : 0 < (#s : ℝ)) (hr' : 0 < (#r : ℝ))
    (hn : (#s : ℝ) + (#r : ℝ) ≤ R) (hf : ((#s : ℝ) + (#r : ℝ)) / 3 ≤ (#r : ℝ))
    (t u : Fin N → ℝ) (v : Fin N → ℂ) (ht : ∀ j, t j ≤ 0) (hv : ∀ j, ‖v j‖ ≤ 4 * R ^ 2)
    (he : ∀ j, |expVal mode R (u j) - Real.exp (t j)| ≤ R ^ 3 / R ^ 192) :
    ‖piece mode R s r u v - Transforms.recovered s t v (#r)‖ ≤
      R ^ 13 / R ^ 192 + R ^ 13 / R ^ 192 := by
  cases mode with
  | fixed =>
    rw [piece_fixed ho hd hc]
    exact FixedHeads.side_err hr (one_le hr') hn hf ht hv
      (fun j => q_nonneg hr (Real.exp_pos _).le) he
  | boundary =>
    rw [piece_boundary hd hc]
    exact BoundaryBank.halfMoment_err hr hs (one_le hr') hn hf ht hv
      (fun j => (Real.exp_pos _).le) he

theorem error {N : ℕ} {R : ℝ} (mode : Mode) (g : Groups N) (hr : 4 ≤ R) (ho : q R 1 = 1)
    (hn : (N : ℝ) ≤ R) (t u : Fin N → ℝ) (v : Fin N → ℂ) (ht : ∀ j, t j ≤ 0)
    (hv : ∀ j, ‖v j‖ ≤ 4 * R ^ 2)
    (he : ∀ j, |expVal mode R (u j) - Real.exp (t j)| ≤ R ^ 3 / R ^ 192) :
    ‖moment mode g R u v - ∑ j, (Real.exp (t j) : ℂ) * v j‖ ≤ 1 / R ^ 170 := by
  have hp : 0 < R := by linarith
  have hc : (#g.left : ℝ) + #g.right = (N : ℝ) := by exact_mod_cast card_pair g
  have hl : (N : ℝ) ≤ 3 * (#g.left : ℝ) := by exact_mod_cast g.left_big
  have hr' : (N : ℝ) ≤ 3 * (#g.right : ℝ) := by exact_mod_cast g.right_big
  have hu := piece_err mode hr ho g.disjoint g.cover g.leftpos g.rightpos
    (by linarith) (by linarith) t u v ht hv he
  have hw := piece_err mode hr ho g.disjoint.symm (by rw [union_comm]; exact g.cover)
    g.rightpos g.leftpos (by linarith) (by linarith) t u v ht hv he
  have hsum : Transforms.recovered g.left t v (#g.right) +
      Transforms.recovered g.right t v (#g.left) = ∑ j, (Real.exp (t j) : ℂ) * v j := by
    rw [Transforms.recovered_eq _ _ _ g.rightpos, Transforms.recovered_eq _ _ _ g.leftpos,
      ← sum_union g.disjoint, g.cover]
  rw [← hsum]
  unfold moment
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hu hw).trans ?_)
  have h9 : 4 ≤ R ^ 9 := hr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by decide))
  field_simp
  linarith

end GenericHead

end UnitGenericHead

-- ===== SharedPhase.lean =====
/-!
One family of real exponential features approximates all harmonics up
to a prescribed order. B controls the length of the integer representation.
L, generally larger, controls precision and the polynomial degree.
-/
noncomputable section UnitSharedPhase
namespace SharedPhase
open Finset Complex PhaseKernel PhaseBounds PhaseApprox Grid

variable {B P L t T : ℕ} {R : ℝ}

def angle (B P T : ℕ) : ℝ := (T:ℝ) / (4 * B * P)
def logit (B P T h : ℕ) : ℝ := -(h:ℝ) * angle B P T
def logitQ (R : ℝ) (B P T h : ℕ) : ℝ := q R (FixedScores.slope B P h) * T
def w (L B t h : ℕ) : ℂ := monomial (rate (t*B)) (48*L) h
def wq (R : ℝ) (L B t h : ℕ) : ℂ := qc R (w L B t h)
def core (L B P t T : ℕ) : ℂ :=
  ∑ h ∈ range (48*L+1), w L B t h * (Real.exp (logit B P T h) : ℂ)
def gridCore (R : ℝ) (L B P t T : ℕ) : ℂ :=
  ∑ h ∈ range (48*L+1), wq R L B t h * (Real.exp (logit B P T h) : ℂ)

theorem angle_bounds [NeZero P] (hb : 0 < B) (ht : T ≤ B*P) :
    0 ≤ angle B P T ∧ angle B P T ≤ 1/4 := by
  unfold angle
  refine ⟨by positivity, ?_⟩
  have hp := NeZero.pos P
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (T : ℝ) ≤ (B:ℝ)*P := by exact_mod_cast ht
  linarith

theorem nonpos (B P T h : ℕ) : logit B P T h ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by simp) (by unfold angle; positivity)

theorem bound_rate (ht : t*B ≤ L) : ‖rate (t*B)‖ ≤ ((32*L:ℕ) : ℝ) :=
  (rate_bound _).trans (by exact_mod_cast Nat.mul_le_mul_left 32 ht)

theorem weights (ht : t*B ≤ L) :
    ∑ h ∈ range (48*L+1), ‖w L B t h‖ ≤ (2:ℝ)^(128*L+1) := by
  have hh := monomial_norm_sum_le _ (32*L) (48*L) (bound_rate ht)
  rwa [show 32*L + 2*(48*L) + 1 = 128*L+1 by omega] at hh

theorem phase [NeZero P] (hb : 0 < B) (t T : ℕ) :
    cexp (rate (t*B) * angle B P T) = ZMod.stdAddChar (T : ZMod P) ^ t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← Complex.exp_nat_mul]
  have h₁ : (B : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h₂ : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  unfold rate angle
  push_cast
  congr 1
  field_simp
  ring

theorem core_eq (L B P t T : ℕ) :
    core L B P t T = partialSum (rate (t*B)) (48*L) (angle B P T) := by
  unfold core w logit partialSum
  rw [poly_expansion]
  refine sum_congr rfl fun h _ => ?_
  rw [ofReal_exp, ← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul, mul_neg]

theorem error [NeZero P] (hL : 0 < L) (hb : 0 < B) (ht : t*B ≤ L) (hT : T ≤ B*P) :
    ‖core L B P t T - ZMod.stdAddChar (T : ZMod P)^t‖ ≤ 1 / ((2:ℝ)^L)^10 := by
  rw [core_eq, ← phase hb, ← pow_mul, mul_comm L]
  have hh := angle_bounds hb hT
  exact (approximation _ (32*L) (48*L) (rate_re _) (bound_rate ht) hh.1 hh.2).trans
    (bound_arithmetic hL)

theorem wq_bound (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (ht : t*B ≤ L)
    {h : ℕ} (hh : h ∈ range (48*L+1)) : ‖wq R L B t h‖ ≤ R^130 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hq := (qc_err hr (w L B t h)).trans (FixedRow.eps hr (show 0 ≤ 190 by decide))
  have hw := (single_le_sum (f:=fun h => ‖w L B t h‖) (fun _ _ => norm_nonneg _) hh).trans (weights ht)
  rw [show (2:ℝ)^(128*L+1) = 2 * R^128 by rw [hR,pow_succ,← pow_mul,mul_comm L,mul_comm]] at hw
  have hm : 4 * R^128 ≤ R^130 := by
    rw [show 130 = 2+128 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h1 : 1 ≤ R^128 := one_le_pow₀ (by linarith)
  unfold wq
  rw [pow_zero, div_one] at hq
  linarith [norm_sub_norm_le (qc R (w L B t h)) (w L B t h)]

theorem grid_error [NeZero P] (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hb : 0 < B) (ht : t*B ≤ L) (hT : T ≤ B*P) :
    ‖gridCore R L B P t T - ZMod.stdAddChar (T : ZMod P)^t‖ ≤ 2/R^10 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hk := error (by omega : 0 < L) hb ht hT
  rw [← hR] at hk
  let u := fun h => (Real.exp (logit B P T h) : ℂ)
  have hu : ∀ h ∈ range (48*L+1), ‖u h‖ ≤ R^5 := by
    intro h _
    have hh := Real.exp_le_one_iff.mpr (nonpos B P T h)
    simpa [u] using hh.trans (one_le_pow₀ (by linarith : 1 ≤ R) (n:=5))
  have he : ‖gridCore R L B P t T - core L B P t T‖ ≤ 1/R^41 :=
    HeadError.head_error_strong hL hR (w L B t) (wq R L B t) u u (weights ht) hu
      (fun h _ => (qc_err hr _).trans (FixedRow.eps hr le_rfl))
      (fun _ _ => by rw [sub_self,norm_zero]; positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (core L B P t T) _).trans ?_
  have hi : 1/R^41 ≤ 1/R^10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  refine (add_le_add (he.trans hi) hk).trans_eq ?_
  ring

end SharedPhase

end UnitSharedPhase

-- ===== SharedBank.lean =====
/-!
One moment bank on N real input rows. The harmonic multiplier t is a
parameter of the local postprocessing, absent from every logit.
-/
noncomputable section UnitSharedBank
namespace SharedBank
open Finset Balanced Grid SharedPhase FourierLayer
variable {B P L N t : ℕ} {R : ℝ}

def sample (mode : Mode) (g : Groups N) (R : ℝ) (B P : ℕ)
    (T : Fin N → ℕ) (v : Fin N → ℂ) (h : ℕ) : ℂ :=
  GenericHead.moment mode g R (fun j => logitQ R B P (T j) h) v

def ideal (B P : ℕ) (T : Fin N → ℕ) (v : Fin N → ℂ) (h : ℕ) : ℂ :=
  ∑ j, (Real.exp (logit B P (T j) h) : ℂ) * v j

def combine (R : ℝ) (L B t : ℕ) (u : ℕ → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), wq R L B t h * u h)

theorem exp_error (mode : Mode) (hr : 4 ≤ R) (hb : (B:ℝ) ≤ R) (hp : (P:ℝ) ≤ R)
    {T : ℕ} (hT : T ≤ B*P) (h : ℕ) :
    |GenericHead.expVal mode R (logitQ R B P T h) - Real.exp (logit B P T h)| ≤ R^3/R^192 := by
  have hR : 0 < R := by linarith
  have ht : (T:ℝ) ≤ R^2 := by
    rw [pow_two]
    exact (show (T:ℝ) ≤ (B:ℝ)*P by exact_mod_cast hT).trans
      (mul_le_mul hb hp (Nat.cast_nonneg _) hR.le)
  have hs := (q_le hr (FixedScores.slope B P h)).trans (FixedScores.slope_nonpos _ _ _)
  have hu : logitQ R B P T h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (Nat.cast_nonneg _)
  have he : logit B P T h = FixedScores.slope B P h * T := by
    unfold logit angle FixedScores.slope
    ring
  have hd : |logitQ R B P T h - logit B P T h| ≤ 1/R^192 * R^2 := by
    rw [he, logitQ, ← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) T)]
    exact mul_le_mul (q_err hr _) ht (Nat.cast_nonneg _) (by positivity)
  have hq : |GenericHead.expVal mode R (logitQ R B P T h) - Real.exp (logitQ R B P T h)| ≤
      1/R^192 := by
    cases mode with
    | fixed => exact q_err hr _
    | boundary => rw [GenericHead.expVal, sub_self, abs_zero]; positivity
  have hx := (ExpGrid.exp_lipschitz_nonpos hu (nonpos _ _ _ _)).trans hd
  refine (abs_sub_le _ (Real.exp (logitQ R B P T h)) _).trans ((add_le_add hq hx).trans ?_)
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ R - 4 by linarith) (sq_nonneg R)]

theorem sample_error (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hn : (N:ℝ) ≤ R)
    (hb : (B:ℝ) ≤ R) (hp : (P:ℝ) ≤ R) (T : Fin N → ℕ) (hT : ∀ j, T j ≤ B*P)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*R^2) (h : ℕ) :
    ‖sample mode g R B P T v h - ideal B P T v h‖ ≤ 1/R^170 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have ho : q R 1 = 1 := hR.symm ▸ FullHead.grid_one L
  exact GenericHead.error mode g hr ho hn _ _ v (fun j => nonpos B P (T j) h)
    hv (fun j => exp_error mode hr hb hp (hT j) h)

theorem exp_le (B P T h : ℕ) : ‖(Real.exp (logit B P T h) : ℂ)‖ ≤ 1 := by
  simpa using Real.exp_le_one_iff.mpr (nonpos B P T h)

theorem ideal_le (B P : ℕ) (T : Fin N → ℕ) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) (h : ℕ) :
    ‖ideal B P T v h‖ ≤ (N:ℝ) := by
  refine (norm_sum_le_of_le _ (n:=fun _ => (1:ℝ)) ?_).trans ?_
  · intro j _
    rw [norm_mul]
    exact mul_le_one₀ (exp_le _ _ _ _) (norm_nonneg _) (hv j)
  · simp

theorem exchange (B P L t : ℕ) (T : Fin N → ℕ) (v : Fin N → ℂ) :
    (∑ h ∈ range (48*L+1), w L B t h * ideal B P T v h) =
      ∑ j, core L B P t (T j) * v j := by
  simp only [ideal, core, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- One shared array sample(...,h), used for all t with t*B ≤ L. -/
theorem analyze [NeZero P] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hn : (N:ℝ) ≤ R)
    (hB : 0 < B) (hb : (B:ℝ) ≤ R) (hp : (P:ℝ) ≤ R) (ht : t*B ≤ L)
    (T : Fin N → ℕ) (hT : ∀ j, T j ≤ B*P) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖combine R L B t (sample mode g R B P T v) -
        ∑ j, ZMod.stdAddChar (T j : ZMod P)^t * v j‖ ≤ 1/R^8 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hw : ∀ j, ‖v j‖ ≤ 4*R^2 := fun j => (hv j).trans (by nlinarith)
  have hu : ∀ h ∈ range (48*L+1), ‖ideal B P T v h‖ ≤ R^5 := fun h _ =>
    (ideal_le B P T v hv h).trans (hn.trans (le_self_pow₀ (by linarith) (by decide)))
  have he := HeadError.head_error hL hR (w L B t) (wq R L B t) (ideal B P T v)
    (sample mode g R B P T v) (weights ht) hu (fun h _ => FixedRow.weight_err hr _)
    (fun h _ => sample_error mode g hL hR hn hb hp T hT v hw h)
  rw [exchange] at he
  have ha : ‖(∑ j, core L B P t (T j) * v j) -
      ∑ j, ZMod.stdAddChar (T j : ZMod P)^t * v j‖ ≤ (N:ℝ)*(1/R^10) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n:=fun _ => 1/R^10) ?_).trans ?_
    · intro j _
      rw [← sub_mul,norm_mul]
      have hh := SharedPhase.error (by omega : 0 < L) hB ht (hT j)
      rw [← hR] at hh
      exact (mul_le_mul hh (hv j) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    · simp
  unfold combine
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j, core L B P t (T j) * v j) _).trans ?_
  refine (add_le_add ?_ ha).trans (Margins.first hr hn)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ h ∈ range (48*L+1), wq R L B t h * sample mode g R B P T v h) _).trans ?_
  exact (add_le_add ((qc_err hr _).trans (FixedRow.eps hr (show 24 ≤ 190 by decide))) he).trans_eq
    (by ring)

end SharedBank

end UnitSharedBank

-- ===== RealWords.lean =====
/-!
Finite output alphabet bound for `RealHead.head` with arbitrary real logits
and bounded values.
-/

noncomputable section UnitRealWords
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

end UnitRealWords

-- ===== SharedWidth.lean =====
section UnitSharedWidth
/-!
Exact cardinalities and uniform width bound for the shared-bank feature and
inner index types parameterized by an arbitrary finite chart index `J`.
-/

namespace SharedWidth

open WireCount

abbrev Feature (J : Type) (C L : ℕ) :=
  (Fin C × J) ⊕ (Fin C × Bool × J) ⊕ (Fin C × Bool × Fin (48 * L + 1) × Fin 3) ⊕ Fin 4

abbrev Inner (J : Type) :=
  J ⊕ Fin 3

def width (J : Type) [Fintype J] (C L : ℕ) :=
  max (Fintype.card (SharedWidth.Feature J C L))
    (max (Fintype.card (SharedWidth.Inner J))
      (max (Fintype.card (Head C L)) (Fintype.card (Out C L))))

theorem card_feature (J : Type) [Fintype J] (C L : ℕ) :
    Fintype.card (SharedWidth.Feature J C L) =
      3 * C * Fintype.card J + 288 * C * L + 6 * C + 4 := by
  simp only [SharedWidth.Feature, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_inner (J : Type) [Fintype J] :
    Fintype.card (SharedWidth.Inner J) = Fintype.card J + 3 := by
  simp only [SharedWidth.Inner, Fintype.card_sum, Fintype.card_fin]

theorem bound {J : Type} [Fintype J] {C L : ℕ}
    (hj : Fintype.card J ≤ 2 * L) (hc : 1 ≤ C) (hl : 2 ≤ L) :
    width J C L ≤ 300 * C * L := by
  unfold width
  refine max_le ?_ (max_le ?_ (max_le (card_head_le hc hl) (card_out_le hc hl)))
  · rw [card_feature]
    nlinarith
  · rw [card_inner]
    nlinarith

end SharedWidth

end UnitSharedWidth

-- ===== RoundedPower.lean =====
/-!
Powering uses one fixed grid throughout. Every multiplication is
rounded immediately. In particular no register needs d copies of the
fractional-bit budget even when d grows with the input length.
-/
noncomputable section UnitRoundedPower
namespace RoundedPower
open Grid

variable {R B : ℝ} {a z : ℂ}

def power (R : ℝ) (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => qc R (power R a j * a)

theorem inv_small (hr : 4 ≤ R) (k : ℕ) : 1 / R^k ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by linarith))

theorem propagate (hr : 4 ≤ R) (hz : ‖z‖ ≤ B) (ha : ‖a-z‖ ≤ 1/R^8) (d : ℕ) :
    ‖power R a d - z^d‖ ≤ (B+3)^d * (1/R^8) := by
  have hB := (norm_nonneg _).trans hz
  have hn : ‖a‖ ≤ B+1 := by linarith [norm_sub_norm_le a z, inv_small hr 8]
  induction d with
  | zero => rw [power, pow_zero, sub_self, norm_zero]; positivity
  | succ j ih =>
    have hj : 1 ≤ (B+3)^j := one_le_pow₀ (by linarith)
    have hj' : ‖z^j‖ ≤ (B+3)^j := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    have hq : ‖qc R (power R a j * a) - power R a j * a‖ ≤ 1/R^8 :=
      (qc_err hr _).trans (FixedRow.eps hr (by decide))
    have he : ‖power R a j * a - z^j * a‖ ≤ (B+3)^j * (1/R^8) * (B+1) := by
      rw [← sub_mul, norm_mul]
      exact mul_le_mul ih hn (norm_nonneg _) (by positivity)
    have hf : ‖z^j*a - z^j*z‖ ≤ (B+3)^j * (1/R^8) := by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul hj' ha (norm_nonneg _) (by positivity)
    rw [power, pow_succ z, pow_succ (B+3)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (power R a j * a) _).trans ?_
    refine (add_le_add hq ((norm_sub_le_norm_sub_add_norm_sub _ (z^j*a) _).trans
      (add_le_add he hf))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ 1/R^8 by positivity)]

theorem stable (hr : 4 ≤ R) (hz : ‖z‖ ≤ B) (ha : ‖a-z‖ ≤ 1/R^8)
    {d : ℕ} (hd : (B+3)^d ≤ R) :
    ‖power R a d - z^d‖ ≤ 1/R^7 ∧ ‖power R a d‖ ≤ 2*R := by
  have hR : 0 < R := by linarith
  have he : ‖power R a d - z^d‖ ≤ 1/R^7 := by
    refine (propagate hr hz ha d).trans ?_
    refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ 1/R^8 by positivity)).trans_eq ?_
    field_simp
  have hpow : ‖z^d‖ ≤ R := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖z‖ ≤ B+3) d).trans hd
  exact ⟨he, by linarith [norm_sub_norm_le (power R a d) (z^d), inv_small hr 7]⟩

theorem intermediate (hr : 4 ≤ R) (hz : ‖z‖ ≤ B) (ha : ‖a-z‖ ≤ 1/R^8)
    {d : ℕ} (hd : (B+3)^d ≤ R) {j : ℕ} (hj : j ≤ d) :
    ‖power R a j‖ ≤ 2*R := by
  have hB := (norm_nonneg _).trans hz
  exact (stable hr hz ha ((pow_le_pow_right₀ (by linarith : 1 ≤ B+3) hj).trans hd)).2

theorem close (hr : 4 ≤ R) : 1/R^5 + 1/R^7 < 1/2 := by
  have hl : 1/R^7 ≤ 1/R^5 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith) (by decide))
  have hs : 1/R^5 ≤ 1/(4:ℝ)^5 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_left₀ (by norm_num) hr _)
  linarith

end RoundedPower

end UnitRoundedPower

-- ===== BlendMargins.lean =====
section UnitBlendMargins
namespace BlendMargins

variable {R : ℝ}

private lemma one_div_pow_anti (hr : 4 ≤ R) {a b : ℕ} (h : a ≤ b) :
    1 / R ^ b ≤ 1 / R ^ a :=
  one_div_le_one_div_of_le (pow_pos (by linarith) a) (pow_le_pow_right₀ (by linarith) h)

theorem value (hr : 4 ≤ R) : R*(R^130 * R)/R^132 + 1/R^190 ≤ 4*R^2 := by
  have hR : 0 < R := by linarith
  have h1 : R * (R ^ 130 * R) / R ^ 132 = 1 := by field_simp
  have h2 : 1 / R ^ 190 ≤ 1 := RoundedPower.inv_small hr 190
  rw [h1]
  nlinarith

theorem quant (hr : 4 ≤ R) : R^132 * (R^5*(1/R^190)) + R*(2/R^10*R) ≤ 1/R^7 := by
  have hR : 0 < R := by linarith
  have h1 : R ^ 132 * (R ^ 5 * (1 / R ^ 190)) = 1 / R ^ 53 := by field_simp
  have h2 : R * (2 / R ^ 10 * R) = 2 * (1 / R ^ 8) := by field_simp
  have h3 : 1 / R ^ 53 ≤ 1 / R ^ 8 := one_div_pow_anti hr (by decide)
  have h4 : 3 * (1 / R ^ 8) ≤ R * (1 / R ^ 8) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : R * (1 / R ^ 8) = 1 / R ^ 7 := by field_simp
  rw [h1, h2]
  linarith

theorem row (hr : 4 ≤ R) : R^132 * (R^5*(1/R^170)) + R*(1/R^7) ≤ 1/R^5 := by
  have hR : 0 < R := by linarith
  have h1 : R ^ 132 * (R ^ 5 * (1 / R ^ 170)) = 1 / R ^ 33 := by field_simp
  have h2 : R * (1 / R ^ 7) = 1 / R ^ 6 := by field_simp
  have h3 : 1 / R ^ 33 ≤ 1 / R ^ 6 := one_div_pow_anti hr (by decide)
  have h4 : 2 * (1 / R ^ 6) ≤ R * (1 / R ^ 6) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : R * (1 / R ^ 6) = 1 / R ^ 5 := by field_simp
  rw [h1, h2]
  linarith

theorem final (hr : 4 ≤ R) : 1/R^190 + (1/R^5 + R*(1/R^7)) < 1/2 := by
  have hR : 0 < R := by linarith
  have h1 : R * (1 / R ^ 7) = 1 / R ^ 6 := by field_simp
  have h2 : 1 / R ^ 190 ≤ 1 / R ^ 5 := one_div_pow_anti hr (by decide)
  have h3 : 1 / R ^ 6 ≤ 1 / R ^ 5 := one_div_pow_anti hr (by decide)
  have h4 : 1 / R ^ 5 ≤ 1 / (4 : ℝ) ^ 5 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 5)
  rw [h1]
  linarith

end BlendMargins

end UnitBlendMargins

-- ===== Blend.lean =====
/-!
Compress the synthesis pass by commuting the harmonic sum past the
source sum. Each source provides one complex value per head, regardless
of the number of harmonics. The public power-of-two scale prevents large
coefficients from entering the softmax weighted means.
-/
noncomputable section UnitBlend
namespace Blend
open Finset FourierLayer Balanced Grid SharedPhase SharedBank
variable {B P L N d : ℕ} {R : ℝ}

def scale (R : ℝ) := (R:ℂ)^132

def raw (R : ℝ) (L B : ℕ) (u : Fin (d+1) → ℂ) (h : ℕ) : ℂ :=
  ∑ t, wq R L B (t.val+1) h * u t

def value (R : ℝ) (L B : ℕ) (u : Fin (d+1) → ℂ) (h : ℕ) : ℂ :=
  qc R (raw R L B u h / scale R)

def target (z : ℂ) (u : Fin (d+1) → ℂ) : ℂ :=
  ∑ t, z^(t.val+1) * u t

def localSum (R : ℝ) (L B P T : ℕ) (u : Fin (d+1) → ℂ) : ℂ :=
  scale R * ∑ h ∈ range (48*L+1), (Real.exp (logit B P T h) : ℂ) * value R L B u h

def synth (mode : Mode) (g : Groups N) (R : ℝ) (L B P : ℕ)
    (T : Fin N → ℕ) (u : Fin N → Fin (d+1) → ℂ) : ℂ :=
  scale R * ∑ h ∈ range (48*L+1), sample mode g R B P T (fun j => value R L B (u j) h) h

theorem scale_norm (hr : 4 ≤ R) : ‖scale R‖ = R^132 := by
  simp [scale, abs_of_nonneg (by linarith : 0 ≤ R)]

theorem rate_le (ht : (d+1)*B ≤ L) (t : Fin (d+1)) : (t.val+1)*B ≤ L :=
  (Nat.mul_le_mul_right B t.isLt).trans ht

theorem le_sum {I : Type} (s : Finset I) {A b : ℝ} (hs : (#s:ℝ) ≤ A) (hb : 0 ≤ b)
    (f : I → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ A*b := by
  refine (norm_sum_le_of_le _ (n:=fun _ => b) hf).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hb

theorem card_terms (hk : (d:ℝ)+1 ≤ R) : (#(univ : Finset (Fin (d+1))) : ℝ) ≤ R := by
  simpa only [card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hk

theorem card_heads (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) :
    (#(range (48*L+1)):ℝ) ≤ R^5 := by rw [card_range,hR]; exact HeadError.card_le_pow_five hL

theorem value_bound (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hk : (d:ℝ)+1 ≤ R)
    (ht : (d+1)*B ≤ L) (u : Fin (d+1) → ℂ) (hu : ∀ t, ‖u t‖ ≤ R)
    {h : ℕ} (hh : h ∈ range (48*L+1)) : ‖value R L B u h‖ ≤ 4*R^2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hs : ‖raw R L B u h‖ ≤ R*(R^130 * R) := by
    apply le_sum _ (card_terms hk) (by positivity)
    intro t _
    rw [norm_mul]
    exact mul_le_mul (wq_bound hL hR (rate_le ht t) hh) (hu t) (norm_nonneg _) (by positivity)
  have he := FixedRow.weight_err hr (raw R L B u h / scale R)
  have hy := (norm_sub_norm_le _ _).trans he
  rw [norm_div,scale_norm hr] at hy
  have hx := div_le_div_of_nonneg_right hs (show 0 ≤ R^132 by positivity)
  unfold value
  linarith only [hy,hx,BlendMargins.value hr]

theorem commute (hr : 4 ≤ R) (L B P T : ℕ) (u : Fin (d+1) → ℂ) :
    scale R * (∑ h ∈ range (48*L+1), (Real.exp (logit B P T h) : ℂ) *
      (raw R L B u h / scale R)) =
     ∑ t, gridCore R L B P (t.val+1) T * u t := by
  have hs : scale R ≠ 0 := norm_ne_zero_iff.mp (by rw [scale_norm hr]; positivity)
  simp only [gridCore, sum_mul]
  rw [sum_comm (s:=univ),mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_div_assoc, mul_div_cancel₀ _ hs]
  unfold raw
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem local_error [NeZero P] (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hk : (d:ℝ)+1 ≤ R) (hB : 0 < B) (ht : (d+1)*B ≤ L)
    {T : ℕ} (hT : T ≤ B*P) (u : Fin (d+1) → ℂ) (hu : ∀ t, ‖u t‖ ≤ R) :
    ‖localSum R L B P T u - target (ZMod.stdAddChar (T : ZMod P)) u‖ ≤ 1/R^7 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ t, gridCore R L B P (t.val+1) T * u t) _).trans ?_
  refine (add_le_add ?_ ?_).trans (BlendMargins.quant hr)
  · rw [← commute hr,localSum,← mul_sub, norm_mul,scale_norm hr,← sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_sum _ (card_heads hL hR) (by positivity)
    intro h _
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul (exp_le _ _ _ _) (FixedRow.weight_err hr _) (norm_nonneg _)
      (by norm_num)).trans_eq (one_mul _)
  · rw [target,← sum_sub_distrib]
    apply le_sum _ (card_terms hk) (by positivity)
    intro t _
    rw [← sub_mul,norm_mul]
    exact mul_le_mul (grid_error hL hR hB (rate_le ht t) hT) (hu t) (norm_nonneg _) (by positivity)

theorem row_error [NeZero P] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hR : R = (2:ℝ)^L) (hn : (N:ℝ) ≤ R) (hk : (d:ℝ)+1 ≤ R)
    (hB : 0 < B) (hb : (B:ℝ) ≤ R) (hp : (P:ℝ) ≤ R) (ht : (d+1)*B ≤ L)
    (T : Fin N → ℕ) (hT : ∀ j, T j ≤ B*P)
    (u : Fin N → Fin (d+1) → ℂ) (hu : ∀ j t, ‖u j t‖ ≤ R) :
    ‖synth mode g R L B P T u -
      ∑ j, target (ZMod.stdAddChar (T j : ZMod P)) (u j)‖ ≤ 1/R^5 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ j, localSum R L B P (T j) (u j)) _).trans ?_
  refine (add_le_add ?_ ?_).trans (BlendMargins.row hr)
  · unfold synth localSum
    rw [← mul_sum, sum_comm (s:=univ),← mul_sub,norm_mul,scale_norm hr,← sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_sum _ (card_heads hL hR) (by positivity)
    intro h hh
    exact sample_error mode g hL hR hn hb hp T hT _
      (fun j => value_bound hL hR hk ht (u j) (hu j) hh) h
  · rw [← sum_sub_distrib]
    have hc : (#(univ : Finset (Fin N)):ℝ) ≤ R := by simpa using hn
    exact le_sum _ hc (by positivity) _ (fun j _ => local_error hL hR hk hB ht (hT j) (u j) (hu j))
end Blend

end UnitBlend

-- ===== ShortBasis.lean =====
section UnitShortBasis
namespace ShortBasis
open Finset

theorem exists_basis (A : Type) [AddCommGroup A] [Fintype A] :
    ∃ (s : Finset A) (ε : A → A → ℤ),
      2 ^ #s ≤ Fintype.card A ∧
      (∀ x a, ε x a = -1 ∨ ε x a = 0 ∨ ε x a = 1) ∧
      ∀ x, ∑ a ∈ s, ε x a • a = x := by
  classical
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  have hdiss : ∀ s' : Finset A, s' ⊆ (univ : Finset A) →
      AddDissociated (s' : Set A) → #s' ≤ Nat.log 2 (Fintype.card A) := by
    intro s' _ hs'
    have hinj : Set.InjOn (fun t : Finset A => ∑ x ∈ t, x) (s'.powerset : Set (Finset A)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : (t₁ : Set A) ⊆ (s' : Set A) := by
        simpa [mem_coe, mem_powerset] using ht₁
      have ht₂' : (t₂ : Set A) ⊆ (s' : Set A) := by
        simpa [mem_coe, mem_powerset] using ht₂
      exact hs' ht₁' ht₂' heq
    have hpow : 2 ^ #s' ≤ Fintype.card A := by
      calc
        2 ^ #s' = #s'.powerset := (card_powerset s').symm
        _ = #(s'.powerset.image (fun t => ∑ x ∈ t, x)) := (card_image_of_injOn hinj).symm
        _ ≤ Fintype.card A := card_le_univ _
    exact Nat.le_log_of_pow_le (by decide) hpow
  obtain ⟨s, -, hcard, hspan⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated (s := (univ : Finset A))
      (d := Nat.log 2 (Fintype.card A)) hdiss
  have h2s : 2 ^ #s ≤ Fintype.card A :=
    (Nat.pow_le_pow_right (by decide) hcard).trans (Nat.pow_log_le_self 2 hpos.ne')
  have hmem : ∀ x : A, ∃ f : A → ℤ,
      (∀ a, f a = -1 ∨ f a = 0 ∨ f a = 1) ∧ ∑ a ∈ s, f a • a = x := fun x =>
    mem_addSpan.mp (hspan (mem_univ x))
  choose ε hε hsum using hmem
  exact ⟨s, ε, h2s, hε, hsum⟩

end ShortBasis

end UnitShortBasis

-- ===== CharacterRoot.lean =====
section UnitCharacterRoot
namespace CharacterRoot

theorem represent {A : Type} [AddCommGroup A] [Fintype A] (χ : AddChar A ℂ) (x : A) :
    ∃ r : ZMod (Fintype.card A), ZMod.stdAddChar r = χ x := by
  let n := Fintype.card A
  let u : ℂˣ :=
    ⟨χ x, χ (-x),
      by rw [← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one],
      by rw [← χ.map_add_eq_mul, neg_add_cancel, χ.map_zero_eq_one]⟩
  have hpow : (χ x) ^ n = 1 := by
    rw [← χ.map_nsmul_eq_pow, card_nsmul_eq_zero, χ.map_zero_eq_one]
  have hu : u ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity]
    ext
    simpa [u] using hpow
  obtain ⟨r, hr⟩ :=
    surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar n ⟨u, hu⟩
  refine ⟨r, ?_⟩
  have hval := congrArg (fun w : rootsOfUnity n ℂ => ((w.val : ℂˣ) : ℂ)) hr
  simpa [ZMod.stdAddChar_apply, u] using hval

end CharacterRoot

end UnitCharacterRoot

-- ===== Elementary.lean =====
noncomputable section UnitElementary
namespace Elementary
open Finset

variable {N : ℕ}

def e (s : Finset (Fin N)) (z : Fin N → ℂ) (d : ℕ) : ℂ :=
  ∑ u ∈ s.powersetCard d, ∏ j ∈ u, z j

theorem zero (s : Finset (Fin N)) (z : Fin N → ℂ) : e s z 0 = 1 := by
  simp [e]

theorem remove (s : Finset (Fin N)) (z : Fin N → ℂ) (d : ℕ) (i : Fin N) (hi : i ∈ s) :
    e s z (d + 1) = e (s.erase i) z (d + 1) + z i * e (s.erase i) z d := by
  have hnot : i ∉ s.erase i := notMem_erase i s
  have hdisj :
      Disjoint ((s.erase i).powersetCard (d + 1))
        (((s.erase i).powersetCard d).image (insert i)) := by
    rw [disjoint_left]
    intro u hu1 hu2
    rw [mem_powersetCard] at hu1
    rw [mem_image] at hu2
    rcases hu2 with ⟨v, _, rfl⟩
    exact hnot (hu1.1 (mem_insert_self i v))
  have hinj : Set.InjOn (insert i) ((s.erase i).powersetCard d : Set (Finset (Fin N))) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_coe, mem_powersetCard] at hu₁ hu₂
    have h1 : i ∉ u₁ := fun h => hnot (hu₁.1 h)
    have h2 : i ∉ u₂ := fun h => hnot (hu₂.1 h)
    have h := congrArg (fun t => t.erase i) heq
    simpa [erase_insert h1, erase_insert h2] using h
  unfold e
  conv_lhs => rw [← insert_erase hi, powersetCard_succ_insert hnot]
  rw [sum_union hdisj, sum_image hinj, mul_sum]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [mem_powersetCard] at hu
  have hiu : i ∉ u := fun h => hnot (hu.1 h)
  rw [prod_insert hiu]

theorem double (s : Finset (Fin N)) (z : Fin N → ℂ) (d : ℕ) :
    ∑ i ∈ s, z i * e (s.erase i) z d = ((d : ℂ) + 1) * e s z (d + 1) := by
  have hterm : ∀ i ∈ s,
      z i * e (s.erase i) z d =
        ∑ u ∈ s.powersetCard (d + 1), if i ∈ u then ∏ j ∈ u, z j else 0 := by
    intro i hi
    have hrem := remove s z d i hi
    have hfilt :
        (s.erase i).powersetCard (d + 1) =
          (s.powersetCard (d + 1)).filter (fun u => i ∉ u) := by
      ext u
      simp [mem_powersetCard, subset_erase, and_assoc, and_left_comm, and_comm]
    have hsplit :
        e s z (d + 1) =
          (∑ u ∈ (s.powersetCard (d + 1)).filter (fun u => i ∈ u), ∏ j ∈ u, z j) +
            e (s.erase i) z (d + 1) := by
      unfold e
      rw [hfilt, sum_filter_add_sum_filter_not]
    have heq :
        z i * e (s.erase i) z d =
          ∑ u ∈ (s.powersetCard (d + 1)).filter (fun u => i ∈ u), ∏ j ∈ u, z j := by
      linear_combination -hrem + hsplit
    rw [heq, sum_filter]
  rw [sum_congr rfl hterm, sum_comm]
  unfold e
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_powersetCard] at hu
  rw [← sum_filter]
  have hsu : s.filter (fun i => i ∈ u) = u := by
    ext i
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hu.1 h
  rw [hsu, sum_const, nsmul_eq_mul, hu.2]
  push_cast
  rfl

end Elementary

end UnitElementary

-- ===== Newton.lean =====
/-!
The target deletion formula and Newton recursion, derived here by
double counting marked subsets of positions. Polynomial variables belong
to positions. Coincident numerical values do not identify two variables.
-/
noncomputable section UnitNewton
namespace Newton
open Finset Elementary

variable {N : ℕ}

def p (s : Finset (Fin N)) (z : Fin N → ℂ) (t : ℕ) := ∑ i ∈ s, z i ^ (t+1)

/-- Power sum P(t) is indexed from zero, so it is the (t+1)st power sum. -/
def step (P E : ℕ → ℂ) (d : ℕ) : ℂ :=
  (∑ t : Fin (d+1), (-1:ℂ)^t.val * E (d-t.val) * P t.val) / ((d:ℂ)+1)

theorem exclude (s : Finset (Fin N)) (z : Fin N → ℂ) (i : Fin N) (hi : i ∈ s) (d : ℕ) :
    e (s.erase i) z d = ∑ t : Fin (d+1), (-z i)^t.val * e s z (d-t.val) := by
  induction d with
  | zero => simp [zero]
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub, pow_succ' (-z i), mul_assoc, ← mul_sum, ← ih]
    rw [remove s z d i hi]
    ring

theorem weighted_exclude (s : Finset (Fin N)) (z : Fin N → ℂ)
    (i : Fin N) (hi : i ∈ s) (d : ℕ) :
    z i * e (s.erase i) z d =
      ∑ t : Fin (d+1), (-1:ℂ)^t.val * e s z (d-t.val) * z i ^ (t.val+1) := by
  rw [exclude s z i hi d, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [neg_eq_neg_one_mul (z i), mul_pow, pow_succ]
  ring

theorem identity (s : Finset (Fin N)) (z : Fin N → ℂ) (d : ℕ) :
    e s z (d+1) = step (p s z) (e s z) d := by
  have hp : (d:ℂ)+1 ≠ 0 := by
    exact_mod_cast (show d+1 ≠ 0 by omega)
  rw [step, eq_div_iff hp, mul_comm, ← double]
  simp only [p, mul_sum]
  rw [sum_comm (s:=univ) (t:=s)]
  exact sum_congr rfl fun i hi => weighted_exclude s z i hi d

/-- Rounded after each Newton coefficient. Intermediate products are
sums on the double grid and are divided only once at the end of a step. -/
def compute (R : ℝ) (P : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | d+1 => Grid.qc R ((∑ t : Fin (d+1),
      (-1:ℂ)^t.val * compute R P (d-t.val) * P t.val) / ((d:ℂ)+1))
termination_by j => j
decreasing_by omega

theorem succ (R : ℝ) (P : ℕ → ℂ) (d : ℕ) :
    compute R P (d+1) = Grid.qc R (step P (compute R P) d) := by
  rw [compute]
  rfl
end Newton

end UnitNewton

-- ===== DistinctIdentity.lean =====
/-!
An exact identity for unordered witnesses disjoint from the query
index, for any finite orthogonal family of additive characters.
-/
noncomputable section UnitDistinctIdentity
namespace DistinctIdentity
open Finset Elementary
variable {A I : Type} [AddCommMonoid A] [DecidableEq A] {N M : ℕ}

def count (x : Fin N → A) (d : ℕ) (i : Fin N) : ℕ :=
  ∑ u ∈ (univ.erase i).powersetCard d, if x i + ∑ j ∈ u, x j = 0 then 1 else 0

def matchAt (x : Fin N → A) (d : ℕ) (i : Fin N) : Prop :=
  ∃ u : Finset (Fin N), #u = d ∧ i ∉ u ∧ x i + ∑ j ∈ u, x j = 0

theorem positive (x : Fin N → A) (d : ℕ) (i : Fin N) :
    0 < count x d i ↔ matchAt x d i := by
  simp only [count, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_powersetCard]
  simp [matchAt, Nat.pos_iff_ne_zero, subset_erase, and_assoc, and_comm]

structure System (A I : Type) [AddCommMonoid A] [DecidableEq A] [Fintype I] (M : ℕ) where
  char : I → A → ℂ
  zero : ∀ r, char r 0 = 1
  add : ∀ r a b, char r (a+b) = char r a * char r b
  norm : ∀ r a, ‖char r a‖ = 1
  orth : ∀ a, ∑ r, char r a = if a = 0 then (M:ℂ) else 0

variable [Fintype I]

def wave (S : System A I M) (x : Fin N → A) (r : I) (j : Fin N) : ℂ := S.char r (x j)

theorem product (S : System A I M) (x : Fin N → A) (r : I) (u : Finset (Fin N)) :
    ∏ j ∈ u, wave S x r j = S.char r (∑ j ∈ u, x j) := by
  induction u using Finset.induction_on with
  | empty => simp [S.zero]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, S.add, ih]
    rfl

theorem exact_count [NeZero M] (S : System A I M) (x : Fin N → A) (d : ℕ) (i : Fin N) :
    (∑ r, wave S x r i * e (univ.erase i) (wave S x r) d) / (M:ℂ) = (count x d i : ℂ) := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [div_eq_iff hm]
  simp only [e,count,mul_sum, product]
  rw [sum_comm]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [wave, ← S.add, S.orth]
  split <;> simp

def term (S : System A I M) (x : Fin N → A) (d : ℕ) (i : Fin N) (t : Fin (d+1)) : ℂ :=
  (∑ r, (wave S x r i)^(t.val+1) * e univ (wave S x r) (d-t.val)) / (M:ℂ)

theorem exclusion [NeZero M] (S : System A I M) (x : Fin N → A) (d : ℕ) (i : Fin N) :
    ∑ t : Fin (d+1), (-1:ℂ)^t.val * term S x d i t = (count x d i : ℂ) := by
  rw [← exact_count S x d i]
  simp only [term, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Newton.weighted_exclude univ _ i (mem_univ i) d]
  exact sum_congr rfl fun t _ => by ring

def cyclic (M : ℕ) [NeZero M] : System (ZMod M) (ZMod M) M where
  char := fun r a => ZMod.stdAddChar (a*r)
  zero := fun r => by simp [AddChar.map_zero_eq_one]
  add := fun r a b => by rw [add_mul,AddChar.map_add_eq_mul]
  norm := fun _ _ => Match3.character_norm _
  orth := Match3.character_sum

def shift {M : ℕ} (t : ℕ) (a : ZMod M) : ZMod M := (↑t+1)*a

theorem shift_power [NeZero M] (x : Fin N → ZMod M) (r : ZMod M) (i : Fin N) (t : ℕ) :
    wave (cyclic M) x r i ^ (t+1) = ZMod.stdAddChar (shift t (x i)*r) := by
  unfold wave cyclic shift
  dsimp only
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  push_cast
  rw [mul_assoc]

theorem cyclic_term [NeZero M] (x : Fin N → ZMod M) (d : ℕ) (i : Fin N) (t : Fin (d+1)) :
    term (cyclic M) x d i t =
    Match3.readout (fun r => e univ (wave (cyclic M) x r) (d-t.val)) (shift t.val (x i)) := by
  simp only [term,shift_power,Match3.readout]

end DistinctIdentity

end UnitDistinctIdentity

-- ===== Walsh.lean =====
section UnitWalsh
/-!
The Walsh-Hadamard character system on `b`-bit words `Fin b → ZMod 2`.
-/

namespace Walsh
open Finset

abbrev Word (b : ℕ) := Fin b → ZMod 2

def overlap {b : ℕ} (x y : Word b) : ℕ :=
  ∑ a, (x a).val * (y a).val

private theorem stdAddChar_one_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have h := Match3.character_sum (1 : ZMod 2)
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, sum_pair (by decide)] at h
  simp only [one_mul, mul_zero, AddChar.map_zero_eq_one] at h
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  rw [if_neg hne] at h
  linear_combination h

private theorem stdAddChar_natCast (n : ℕ) :
    ZMod.stdAddChar (n : ZMod 2) = (-1 : ℂ) ^ n := by
  have h : (n : ZMod 2) = n • (1 : ZMod 2) := by simp
  rw [h, AddChar.map_nsmul_eq_pow, stdAddChar_one_two]

private theorem overlap_cast {b : ℕ} (x r : Word b) :
    (overlap x r : ZMod 2) = ∑ a, x a * r a := by
  unfold overlap
  push_cast
  simp

private theorem overlap_comm {b : ℕ} (x y : Word b) :
    overlap x y = overlap y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

private theorem char_zero {b : ℕ} (r : Word b) :
    (-1 : ℂ) ^ overlap 0 r = 1 := by
  simp [overlap]

private theorem char_add {b : ℕ} (r x y : Word b) :
    (-1 : ℂ) ^ overlap (x + y) r = (-1 : ℂ) ^ overlap x r * (-1 : ℂ) ^ overlap y r := by
  rw [← stdAddChar_natCast, ← stdAddChar_natCast, ← stdAddChar_natCast,
    ← AddChar.map_add_eq_mul, overlap_cast, overlap_cast, overlap_cast, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  change (x a + y a) * r a = x a * r a + y a * r a
  ring

private theorem char_orth {b : ℕ} (x : Word b) :
    ∑ r : Word b, (-1 : ℂ) ^ overlap x r = if x = 0 then ((2 ^ b : ℕ) : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, char_zero, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [if_neg hx]
    have hex : ∃ i : Fin b, x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hex
    have hxi : x i = 1 := by
      have hv : (x i).val < 2 := ZMod.val_lt (x i)
      have hne : (x i).val ≠ 0 := fun h0 => hi (by rw [← ZMod.natCast_zmod_val (x i), h0]; rfl)
      have hv1 : (x i).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (x i), hv1, Nat.cast_one]
    let e : Word b := Pi.single i 1
    have hoe : (overlap x e : ZMod 2) = 1 := by
      rw [overlap_cast]
      have hterm : ∀ a : Fin b, x a * e a = if a = i then 1 else 0 := by
        intro a
        by_cases ha : a = i
        · subst ha
          simp [e, hxi]
        · simp [e, ha]
      simp [hterm]
    have hneg : ∀ r : Word b, (-1 : ℂ) ^ overlap x (r + e) = -((-1 : ℂ) ^ overlap x r) := by
      intro r
      rw [overlap_comm x (r + e), char_add, overlap_comm r x, overlap_comm e x,
        ← stdAddChar_natCast (overlap x e), hoe, stdAddChar_one_two]
      ring
    have hsum : ∑ r : Word b, (-1 : ℂ) ^ overlap x r =
        ∑ r : Word b, (-1 : ℂ) ^ overlap x (r + e) :=
      (Equiv.sum_comp (Equiv.addRight e) fun r => (-1 : ℂ) ^ overlap x r).symm
    simp_rw [hneg, sum_neg_distrib] at hsum
    linear_combination (1 / 2 : ℂ) * hsum

noncomputable def system (b : ℕ) : DistinctIdentity.System (Word b) (Word b) (2 ^ b) where
  char r x := (-1 : ℂ) ^ overlap x r
  zero := char_zero
  add := char_add
  norm _ _ := by simp
  orth := char_orth

theorem phase {b : ℕ} (r x : Word b) :
    ZMod.stdAddChar (overlap x r : ZMod 2) = (system b).char r x :=
  stdAddChar_natCast (overlap x r)

theorem bound {b : ℕ} (x r : Word b) : overlap x r ≤ b := by
  calc
    overlap x r ≤ ∑ _ : Fin b, 1 := by
      refine sum_le_sum fun a _ => ?_
      have hx : (x a).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt (x a))
      have hr : (r a).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt (r a))
      exact Nat.mul_le_mul hx hr
    _ = b := by simp

end Walsh

end UnitWalsh

-- ===== CharacterChart.lean =====
/-!
A chart represents every phase by a nonnegative integer dot product.
The group and its dual need not be identified. ZMod M only *numbers*
the M frequency slots. P is the order of the root used, which can be
smaller than M (in particular P = 2 for XOR).
-/
noncomputable section UnitCharacterChart
namespace CharacterChart
open Finset DistinctIdentity

structure Chart (A J : Type) [AddCommMonoid A] [DecidableEq A] [Fintype J]
    (M P B : ℕ) [NeZero M] [NeZero P] where
  sys : System A (ZMod M) M
  digit : A → J → ℕ
  key : ZMod M → J → ℕ
  short : Fintype.card J ≤ 2*B
  binary : ∀ x j, digit x j ≤ 1
  small : ∀ r j, key r j < P
  bound : ∀ r x, ∑ j, digit x j * key r j ≤ B*P
  phase : ∀ r x, ZMod.stdAddChar ((∑ j, digit x j * key r j : ℕ) : ZMod P) = sys.char r x

section
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {M P B : ℕ} [NeZero M] [NeZero P]

def Chart.dot (F : Chart A J M P B) (r : ZMod M) (x : A) := ∑ j, F.digit x j * F.key r j

/-- Each score uses a real query-key inner product. The scalar coefficient
is a quantized public constant. -/
theorem Chart.score (F : Chart A J M P B) (R : ℝ) (r : ZMod M) (x : A) (h : ℕ) :
    SharedPhase.logitQ R B P (F.dot r x) h =
      ∑ j, (Grid.q R (FixedScores.slope B P h) * (F.key r j:ℝ)) * (F.digit x j:ℝ) := by
  unfold SharedPhase.logitQ Chart.dot
  rw [Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_mul]; ring

theorem Chart.reverse (F : Chart A J M P B) (R : ℝ) (x : A) (r : ZMod M) (h : ℕ) :
    SharedPhase.logitQ R B P (F.dot r x) h =
      ∑ j, (Grid.q R (FixedScores.slope B P h) * (F.digit x j:ℝ)) * (F.key r j:ℝ) := by
  rw [F.score]
  exact sum_congr rfl fun j _ => by ring

end

def reindex {A I : Type} [AddCommMonoid A] [DecidableEq A] [Fintype I]
    {M : ℕ} [NeZero M] (S : System A I M) (e : ZMod M ≃ I) : System A (ZMod M) M where
  char := fun r => S.char (e r)
  zero := fun r => S.zero (e r)
  add := fun r => S.add (e r)
  norm := fun r => S.norm (e r)
  orth := fun x => (Equiv.sum_comp e (fun r => S.char r x)).trans (S.orth x)

def walshEquiv (b : ℕ) : ZMod (2^b) ≃ Walsh.Word b :=
  Fintype.equivOfCardEq (by simp [Walsh.Word, ZMod.card])

def xorChart (b B : ℕ) (hb : b ≤ B) : Chart (Walsh.Word b) (Fin b) (2^b) 2 B where
  sys := reindex (Walsh.system b) (walshEquiv b)
  digit := fun x j => (x j).val
  key := fun r j => (walshEquiv b r j).val
  short := by rw [Fintype.card_fin]; omega
  binary := fun x j => Nat.le_of_lt_succ (ZMod.val_lt (x j))
  small := fun r j => ZMod.val_lt _
  bound := fun r x => (Walsh.bound x (walshEquiv b r)).trans (by omega)
  phase := fun r x => Walsh.phase _ _

section
variable (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]

def dual : System A (AddChar A ℂ) (Fintype.card A) where
  char := fun χ x => χ x
  zero := fun χ => χ.map_zero_eq_one
  add := fun χ => χ.map_add_eq_mul
  norm := fun χ => χ.norm_apply
  orth := AddChar.sum_apply_eq_ite

def frequencies : ZMod (Fintype.card A) ≃ AddChar A ℂ :=
  Fintype.equivOfCardEq (by rw [ZMod.card, AddChar.card_eq])

end

section
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem sum_character {P : ℕ} [NeZero P] (χ : AddChar A ℂ) (s : Finset A)
    (f : A → ℕ) (g : A → A)
    (he : ∀ a, ZMod.stdAddChar (f a : ZMod P) = χ (g a)) :
    ZMod.stdAddChar ((∑ a ∈ s, f a : ℕ) : ZMod P) = χ (∑ a ∈ s, g a) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Nat.cast_add, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, he, ih]

/-- A signed spanning family of size ≤ B requires two binary wires per
generator, one for each sign. At most one is used per generator. -/
theorem abelian (B : ℕ) (hb : Fintype.card A ≤ 2^B) :
    ∃ s : Finset A, Nonempty (Chart A (↥s × Bool) (Fintype.card A) (Fintype.card A) B) := by
  obtain ⟨s,ε,hs,hε,hx⟩ := ShortBasis.exists_basis A
  have hc : #s ≤ B := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs.trans hb)
  let M := Fintype.card A
  let e := frequencies A
  choose root hroot using fun (r : ZMod M) (a : A) => CharacterRoot.represent (e r) a
  let digit := fun (x : A) (a : A) (b : Bool) =>
    if ε x a = (if b then (1:ℤ) else -1) then (1:ℕ) else 0
  let key := fun (r : ZMod M) (a : A) (b : Bool) => (root r (if b then a else -a)).val
  let f := fun r x a => digit x a true * key r a true + digit x a false * key r a false
  have hsimp (r : ZMod M) (x : A) :
      ∑ j : ↥s × Bool, digit x j.1 j.2 * key r j.1 j.2 = ∑ a ∈ s, f r x a := by
    rw [Fintype.sum_prod_type, ← sum_attach s (f r x)]
    simp only [Fintype.sum_bool]
    rfl
  have hle (r : ZMod M) (x a : A) : f r x a ≤ M := by
    rcases hε x a with h|h|h
    · simpa [f,digit,key,h] using (ZMod.val_lt (root r (-a))).le
    · simp [f,digit,h]
    · simpa [f,digit,key,h] using (ZMod.val_lt (root r a)).le
  have hchar (r : ZMod M) (x a : A) :
      ZMod.stdAddChar (f r x a : ZMod M) = e r (ε x a • a) := by
    rcases hε x a with h|h|h
    · simpa [f,digit,key,h] using hroot r (-a)
    · simp [f,digit,h,AddChar.map_zero_eq_one]
    · simpa [f,digit,key,h] using hroot r a
  refine ⟨s, ⟨⟨reindex (dual A) e,fun x j => digit x j.1 j.2,fun r j => key r j.1 j.2,
    ?_,?_,?_,?_,?_⟩⟩⟩
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    omega
  · intro x j; dsimp only [digit]; split_ifs <;> omega
  · intro r j; exact ZMod.val_lt _
  · intro r x
    rw [hsimp]
    refine (sum_le_sum (fun a _ => hle r x a)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  · intro r x
    rw [hsimp, sum_character (e r) s (f r x) (fun a => ε x a • a) (hchar r x), hx]
    rfl

end
end CharacterChart

end UnitCharacterChart

-- ===== NewtonError.lean =====
/-!
A stable finite-precision Newton recursion. Each step divides by the
number of terms being added. This lets us propagate the largest summand
error, without paying another factorial in the word length.
-/
noncomputable section UnitNewtonError
namespace NewtonError
open Finset Newton Elementary Grid

variable {N d : ℕ} {R : ℝ}

theorem mean (u : Fin (d+1) → ℂ) (X : ℝ) (hu : ∀ t, ‖u t‖ ≤ X) :
    ‖(∑ t, u t) / ((d:ℂ)+1)‖ ≤ X := by
  have hnorm : ‖(d:ℂ)+1‖ = (d:ℝ)+1 := by
    simpa using Complex.norm_natCast (d+1)
  rw [norm_div, hnorm, div_le_iff₀ (by positivity), mul_comm]
  refine (norm_sum_le_of_le _ (fun t _ => hu t)).trans ?_
  simp

theorem step_size (P E : ℕ → ℂ) (X : ℝ) (h : ∀ t : Fin (d+1), ‖E (d-t.val) * P t.val‖ ≤ X) :
    ‖step P E d‖ ≤ X := by
  apply mean
  intro t
  simpa only [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
    (show ‖E (d-t.val)‖ * ‖P t.val‖ ≤ X by simpa only [norm_mul] using h t)

theorem step_err (P E P' E' : ℕ → ℂ) (X : ℝ) (h : ∀ t : Fin (d+1),
    ‖E (d-t.val) * P t.val - E' (d-t.val) * P' t.val‖ ≤ X) :
    ‖step P E d - step P' E' d‖ ≤ X := by
  unfold step
  rw [← sub_div, ← sum_sub_distrib]
  apply mean
  intro t
  rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h t

theorem p_le (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (t : ℕ) :
    ‖p univ z t‖ ≤ (N:ℝ) := by
  refine (norm_sum_le_of_le _ (f:=fun i => z i ^ (t+1)) (n:=fun _ => 1) ?_).trans ?_
  · intro i _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz i)
  · simp

theorem propagate (hr : 4 ≤ R) (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (P : ℕ → ℂ)
    (d : ℕ) (hp : ∀ t < d, ‖P t - p univ z t‖ ≤ 1/R^8) :
    ‖compute R P d‖ ≤ ((N:ℝ)+3)^d ∧
    ‖compute R P d - e univ z d‖ ≤ ((N:ℝ)+3)^d * (1/R^8) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      rw [compute, zero, pow_zero, norm_one, sub_self, norm_zero]
      exact ⟨le_rfl,by positivity⟩
    | succ d =>
      let B := (N:ℝ)+3
      let δ := 1/R^8
      have hB : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) N]
      have hpow : 1 ≤ B^d := one_le_pow₀ hB
      have hδ : 0 ≤ δ := by unfold δ; positivity
      have hδ' : δ ≤ 1 := RoundedPower.inv_small hr _
      have hi (t : Fin (d+1)) :
          ‖compute R P (d-t.val)‖ ≤ B^d ∧
          ‖compute R P (d-t.val) - e univ z (d-t.val)‖ ≤ B^d * δ := by
        have hle : d-t.val < d+1 := by omega
        have hh := ih _ hle (fun j hj => hp j (hj.trans hle))
        have hl := pow_le_pow_right₀ hB (Nat.sub_le d t.val)
        exact ⟨hh.1.trans hl, hh.2.trans (mul_le_mul_of_nonneg_right hl hδ)⟩
      have hq := (qc_err hr (step P (compute R P) d)).trans
        (FixedRow.eps hr (show 8 ≤ 190 by decide))
      rw [Newton.succ, identity, pow_succ]
      constructor
      · have hs : ‖step P (compute R P) d‖ ≤ B^d * ((N:ℝ)+1) := by
          apply step_size
          intro t
          have ht : ‖P t.val‖ ≤ (N:ℝ)+1 := by
            have hpp := hp t.val t.isLt
            unfold δ at hδ'
            linarith [norm_sub_norm_le (P t.val) (p univ z t.val), p_le z hz t.val]
          rw [norm_mul]
          exact mul_le_mul (hi t).1 ht (norm_nonneg _) (by linarith)
        have hh := norm_sub_norm_le (qc R (step P (compute R P) d)) (step P (compute R P) d)
        change _ ≤ B^d * ((N:ℝ)+3)
        change _ ≤ δ at hq
        linarith only [hh,hq,hs,hpow,hδ']
      · have hs : ‖step P (compute R P) d - step (p univ z) (e univ z) d‖ ≤
            B^d * δ + B^d * δ * N := by
          apply step_err
          intro t
          refine (norm_sub_le_norm_sub_add_norm_sub _ (compute R P (d-t.val)*p univ z t.val) _).trans ?_
          rw [← mul_sub, ← sub_mul, norm_mul, norm_mul]
          exact add_le_add (mul_le_mul (hi t).1 (hp t.val t.isLt) (norm_nonneg _) (by linarith))
            (mul_le_mul (hi t).2 (p_le z hz t.val) (norm_nonneg _) (by positivity))
        refine (norm_sub_le_norm_sub_add_norm_sub _ (step P (compute R P) d) _).trans ?_
        refine (add_le_add hq hs).trans ?_
        change δ + _ ≤ B^d * ((N:ℝ)+3) * δ
        linarith only [mul_le_mul_of_nonneg_right hpow hδ, hδ]

theorem stable (hr : 4 ≤ R) (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (P : ℕ → ℂ)
    (hd : ((N:ℝ)+3)^d ≤ R) (hp : ∀ t < d, ‖P t - p univ z t‖ ≤ 1/R^8)
    {j : ℕ} (hj : j ≤ d) :
    ‖compute R P j‖ ≤ R ∧ ‖compute R P j - e univ z j‖ ≤ 1/R^7 := by
  have hj' := (pow_le_pow_right₀
    (show 1 ≤ (N:ℝ)+3 by linarith [Nat.cast_nonneg (α:=ℝ) N]) hj).trans hd
  have hh := propagate hr z hz P j (fun t ht => hp t (ht.trans_le hj))
  refine ⟨hh.1.trans hj',hh.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right hj' (show 0 ≤ 1/R^8 by positivity)).trans_eq ?_
  have hR : 0 < R := by linarith
  field_simp

end NewtonError

end UnitNewtonError

-- ===== KIdentity.lean =====
noncomputable section UnitKIdentity
open Finset ZMod
namespace KIdentity

variable {N M : ℕ} [NeZero M]

def count (x : Fin N → ZMod M) (d : ℕ) (i : Fin N) : ℕ :=
  ∑ j : Fin d → Fin N, if x i + ∑ t, x (j t) = 0 then 1 else 0

omit [NeZero M] in
theorem count_pos (x : Fin N → ZMod M) (d : ℕ) (i : Fin N) :
    0 < count x d i ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0 := by
  simp only [count, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ, true_and]
  simp [Nat.pos_iff_ne_zero]

theorem exact_count (x : Fin N → ZMod M) (d : ℕ) (i : Fin N) :
    Match3.readout (fun r => (Match3.spectrum x r)^d) (x i) = (count x d i : ℂ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Match3.readout, div_eq_iff hm]
  have hpow : ∀ r : ZMod M, (Match3.spectrum x r) ^ d =
      ∑ j : Fin d → Fin N, stdAddChar ((∑ t, x (j t)) * r) := by
    intro r
    calc
      (Match3.spectrum x r) ^ d
          = ∏ _ : Fin d, Match3.spectrum x r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ _ : Fin d, ∑ k : Fin N, stdAddChar (x k * r) := rfl
      _ = ∑ j : Fin d → Fin N, ∏ t : Fin d, stdAddChar (x (j t) * r) :=
            Fintype.prod_sum (fun (_ : Fin d) (k : Fin N) => stdAddChar (x k * r))
      _ = ∑ j : Fin d → Fin N, stdAddChar (∑ t : Fin d, x (j t) * r) := by
            refine sum_congr rfl fun j _ => ?_
            induction (univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp [AddChar.map_zero_eq_one]
            | insert a s ha ih =>
              rw [prod_insert ha, sum_insert ha, AddChar.map_add_eq_mul, ih]
      _ = ∑ j : Fin d → Fin N, stdAddChar ((∑ t, x (j t)) * r) := by
            refine sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
  simp_rw [hpow, mul_sum]
  rw [sum_comm]
  unfold count
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hchar :
      ∑ r : ZMod M, stdAddChar (x i * r) * stdAddChar ((∑ t, x (j t)) * r) =
        if x i + ∑ t, x (j t) = 0 then (M : ℂ) else 0 := by
    simpa only [← AddChar.map_add_eq_mul, ← add_mul] using
      Match3.character_sum (x i + ∑ t, x (j t))
  rw [hchar]
  split <;> simp

end KIdentity

end UnitKIdentity

-- ===== Spectral.lean =====
/-!
One transform, a local frequency-dependent function φ, and a second
transform. Query addresses a, source addresses b and values v are
independent. Each start row sees only its own i,a_i,b_i,v_i. The local
map in the middle reads only its own first-layer output.
-/
noncomputable section UnitSpectral
namespace Spectral
open Finset MatrixHeads WireCount Balanced Grid FourierLayer Packed
variable {N M C L : ℕ}

def start (C : ℕ) (i : Fin N) (a b : ZMod M) (v : ℂ) : Port N M C where
  pos := i
  tok := a.val
  query := fun c => (indexOf i c : ZMod M)
  source := fun _ => b
  val := fun _ => v

def localMap [NeZero N] (g : Groups N) (φ : ZMod M → ℂ → ℂ)
    (z : Out C L → ℝ) : Port N M C where
  pos := Transformer.address ⌊z (none,0)⌋₊
  tok := ⌊z (none,1)⌋₊
  query := fun _ => (⌊z (none,1)⌋₊ : ZMod M)
  source := fun c => ((⌊z (none,0)⌋₊ + c.val*N : ℕ) : ZMod M)
  val := fun c =>
    let r := ⌊z (none,0)⌋₊ + c.val*N
    if r < M then φ r (Transformer.decodeBank g z c) else 0

def middle [NeZero N] (mode : Mode) (g : Groups N) (L C : ℕ) (φ : ZMod M → ℂ → ℂ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (i : Fin N) : Port N M C :=
  localMap g φ (attend mode g L (fun j => start C j (a j) (b j) (v j)) i)

def apply [NeZero N] (mode : Mode) (g : Groups N) (L C : ℕ) (φ : ZMod M → ℂ → ℂ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  Transformer.last M g (attend mode g L (middle mode g L C φ a b v) i)

def mapped (mode : Mode) (g : Groups N) (L : ℕ) (φ : ZMod M → ℂ → ℂ)
    (b : Fin N → ZMod M) (v : Fin N → ℂ) (r : ZMod M) : ℂ :=
  φ r (bank mode g L r b v)

def slot (mode : Mode) (g : Groups N) (L : ℕ) (a : ZMod M)
    (B : ZMod M → ℂ) (c : Fin C) : ℂ :=
  bank mode g L a (fun j => (indexOf j c : ZMod M))
    (fun j => if indexOf j c < M then B (indexOf j c : ZMod M) else 0)

def ports (C : ℕ) (a : Fin N → ZMod M) (B : ZMod M → ℂ) (i : Fin N) : Port N M C where
  pos := i
  tok := (a i).val
  query := fun _ => a i
  source := fun c => (indexOf i c : ZMod M)
  val := fun c => if indexOf i c < M then B (indexOf i c : ZMod M) else 0

theorem start_valid [NeZero M] (hm : M ≤ 2^L) (C : ℕ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2) :
    Reachable.Valid L (fun j => start C j (a j) (b j) (v j)) :=
  ⟨fun _ => rfl, fun j => (ZMod.val_lt (a j)).le.trans hm, fun j _ => hv j⟩

theorem ports_valid [NeZero M] (hm : M ≤ 2^L) (C : ℕ)
    (a : Fin N → ZMod M) (B : ZMod M → ℂ) (hb : ∀ r, ‖B r‖ ≤ 4*((2:ℝ)^L)^2) :
    Reachable.Valid L (ports C a B) := by
  refine ⟨fun _ => rfl, fun j => (ZMod.val_lt (a j)).le.trans hm, ?_⟩
  intro j c
  simp only [ports]
  split
  · exact hb _
  · rw [norm_zero]; positivity

theorem middle_eq [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (C : ℕ) (φ : ZMod M → ℂ → ℂ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2) :
    middle mode g L C φ a b v = ports C a (mapped mode g L φ b v) := by
  have hs := start_valid hm C a b v hv
  have hp (i : Fin N) := (FourierLayer.copy mode g hL hn _ hs i).1
  have ht (i : Fin N) := (FourierLayer.copy mode g hL hn _ hs i).2
  funext i
  simp only [middle, localMap, hp, ht, Transformer.address_val, decode mode g L _ hs.pos]
  simp only [start, ZMod.natCast_zmod_val]
  rfl

theorem apply_eq [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (C : ℕ) (φ : ZMod M → ℂ → ℂ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2)
    (i : Fin N) :
    apply mode g L C φ a b v i = qc ((2:ℝ)^L)
      ((∑ c : Fin C, slot mode g L (a i) (mapped mode g L φ b v) c) / (M:ℂ)) := by
  let B := mapped mode g L φ b v
  have hp : ∀ j, (ports C a B j).pos = j := fun _ => rfl
  unfold apply
  rw [middle_eq mode g hL hn hm C φ a b v hv]
  simp only [Transformer.last, decode mode g L (ports C a (mapped mode g L φ b v)) hp]
  rfl

/-- The second layer's error against the exact normalized Fourier readout
of the actual intermediate values, including frequency packing. -/
theorem synthesis [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (φ : ZMod M → ℂ → ℂ) (a b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2)
    (hb : ∀ r, ‖mapped mode g L φ b v r‖ ≤ 4*((2:ℝ)^L)^2) (i : Fin N) :
    ‖apply mode g L C φ a b v i - Match3.readout (mapped mode g L φ b v) (a i)‖ ≤
      1/((2:ℝ)^L)^5 := by
  have hr := HeadError.four_le_two_pow hL
  let B := mapped mode g L φ b v
  have he : ‖apply mode g L C φ a b v i - TwoRound.last L a i B‖ ≤ 2/((2:ℝ)^L)^23 := by
    apply Packed.merge hr hc hc' a i B (slot mode g L (a i) B)
    · intro c
      apply FourierLayer.error mode g hL hn hm
      intro j
      split
      · exact hb _
      · rw [norm_zero]; positivity
    · rw [apply_eq mode g hL hn hm C φ a b v hv]
      exact (qc_err hr _).trans ((FixedRow.eps hr (show 24 ≤ 190 by decide)).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (TwoRound.last L a i B) _).trans
    ((add_le_add he (TwoRound.last_error (by omega : 0 < L) hm a i B _ hb)).trans
      (Margins.second hr))

/-- Any spectral rule with a uniform per-frequency implementation error
δ incurs at most δ additional error in the output. -/
theorem transfer [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (φ : ZMod M → ℂ → ℂ) (a b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2)
    (hb : ∀ r, ‖mapped mode g L φ b v r‖ ≤ 4*((2:ℝ)^L)^2)
    (B : ZMod M → ℂ) (δ : ℝ) (he : ∀ r, ‖mapped mode g L φ b v r - B r‖ ≤ δ) (i : Fin N) :
    ‖apply mode g L C φ a b v i - Match3.readout B (a i)‖ ≤ 1/((2:ℝ)^L)^5 + δ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (Match3.readout (mapped mode g L φ b v) (a i)) _).trans
    (add_le_add (synthesis mode g hL hn hm hc hc' φ a b v hv hb i)
      (Match3.readout_stable _ δ he))
end Spectral

end UnitSpectral

-- ===== OrderBudget.lean =====
section UnitOrderBudget
namespace OrderBudget

def base (N M : ℕ) := max 2 (Nat.clog 2 (max M (N+3)))

def bits (N M d : ℕ) := (d+1) * base N M

theorem bounds (N M d : ℕ) :
    2 ≤ bits N M d ∧ N ≤ 2^bits N M d ∧ M ≤ 2^bits N M d ∧ (N+3)^d ≤ 2^bits N M d := by
  have hb2 : 2 ≤ base N M := le_max_left _ _
  have hble : base N M ≤ bits N M d := by
    unfold bits
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  have hmax : max M (N+3) ≤ 2^base N M :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hpow : 2^base N M ≤ 2^bits N M d := Nat.pow_le_pow_right (by decide) hble
  refine ⟨hb2.trans hble, ?_, ?_, ?_⟩
  · exact ((Nat.le_add_right N 3).trans (le_max_right M (N+3))).trans (hmax.trans hpow)
  · exact (le_max_left M (N+3)).trans (hmax.trans hpow)
  · calc (N+3)^d ≤ (2^base N M)^d :=
          Nat.pow_le_pow_left ((le_max_right M (N+3)).trans hmax) d
      _ = 2^(base N M * d) := (pow_mul 2 (base N M) d).symm
      _ ≤ 2^bits N M d := by
          apply Nat.pow_le_pow_right (by decide)
          unfold bits
          nlinarith

theorem subpower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ d : ℕ, d+1 ≤ FixedMatch.bits N →
      (200000000 : ℝ) * (bits N (2*N) d : ℝ)^3 < (N : ℝ)^δ := by
  filter_upwards [Growth.subpower (δ / 2) (by linarith), Filter.eventually_ge_atTop 3] with N hN h3
  intro d hd
  have hbase : base N (2*N) = FixedMatch.bits N := by
    unfold base FixedMatch.bits
    rw [show max (2*N) (N+3) = 2*N by omega]
  have hbits_nat : bits N (2*N) d ≤ FixedMatch.bits N ^ 2 := by
    unfold bits
    rw [hbase, sq]
    exact Nat.mul_le_mul_right _ hd
  have hbits : (bits N (2*N) d : ℝ) ≤ (FixedMatch.bits N : ℝ) ^ 2 := by
    exact_mod_cast hbits_nat
  have hbits3 : (bits N (2*N) d : ℝ) ^ 3 ≤ (FixedMatch.bits N : ℝ) ^ 6 := by
    calc (bits N (2*N) d : ℝ) ^ 3
        ≤ ((FixedMatch.bits N : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hbits 3
      _ = (FixedMatch.bits N : ℝ) ^ 6 := by ring
  have hsq : ((200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3) ^ 2 < ((N : ℝ) ^ (δ / 2)) ^ 2 :=
    pow_lt_pow_left₀ hN (by positivity) (by decide)
  have hpow : ((N : ℝ) ^ (δ / 2)) ^ 2 = (N : ℝ) ^ δ := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (δ / 2)) 2, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hpow] at hsq
  have hle : (200000000 : ℝ) * (bits N (2*N) d : ℝ) ^ 3 ≤
      ((200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3) ^ 2 := by
    have hcoeff : (200000000 : ℝ) ≤ (200000000 : ℝ) ^ 2 := by norm_num
    calc (200000000 : ℝ) * (bits N (2*N) d : ℝ) ^ 3
        ≤ (200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 6 := by gcongr
      _ ≤ (200000000 : ℝ) ^ 2 * (FixedMatch.bits N : ℝ) ^ 6 := by gcongr
      _ = ((200000000 : ℝ) * (FixedMatch.bits N : ℝ) ^ 3) ^ 2 := by ring
  exact lt_of_le_of_lt hle hsq

end OrderBudget

end UnitOrderBudget

-- ===== MatchK.lean =====
/-!
Full sequence-to-sequence matching of order k = d+1. Indices are ordered
and reusable. The two calls to attention are the actual sparse matrix
layers in Spectral.apply. There is no oracle for a Fourier transform.
-/
noncomputable section UnitMatchK
namespace MatchK
open Finset Balanced FourierLayer RoundedPower KIdentity

variable {N M L C d : ℕ}

def φ (M L d : ℕ) : ZMod M → ℂ → ℂ := fun _ z => power ((2:ℝ)^L) z d

def result [NeZero N] (mode : Mode) (g : Groups N) (L C d : ℕ)
    (x : Fin N → ZMod M) : Fin N → ℂ :=
  Spectral.apply mode g L C (φ M L d) x x (fun _ => 1)

def solves [NeZero N] (mode : Mode) (g : Groups N) (L C d : ℕ)
    (x : Fin N → ZMod M) (i : Fin N) : Prop :=
  1/2 < (result mode g L C d x i).re

theorem spectrum [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖bank mode g L r x (fun _ => 1) - Match3.spectrum x r‖ ≤ 1/((2:ℝ)^L)^8 := by
  simpa only [Transforms.exact, Match3.spectrum, mul_one, mul_comm r] using
    FourierLayer.unit mode g hL hn hm r x (fun _ => 1) (fun _ => by simp)

theorem mapped_error [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L)
    (x : Fin N → ZMod M) (r : ZMod M) :
    ‖Spectral.mapped mode g L (φ M L d) x (fun _ => 1) r - (Match3.spectrum x r)^d‖
      ≤ 1/((2:ℝ)^L)^7 ∧
    ‖Spectral.mapped mode g L (φ M L d) x (fun _ => 1) r‖ ≤ 4*((2:ℝ)^L)^2 := by
  have hr := HeadError.four_le_two_pow hL
  have he := stable hr (Match3.spectrum_bound x r) (spectrum mode g hL hn hm x r)
    (d:=d) (by exact_mod_cast hd)
  exact ⟨he.1,he.2.trans (by nlinarith)⟩

/-- All power registers, including those used transiently, are bounded. -/
theorem registers [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L)
    (x : Fin N → ZMod M) (r : ZMod M) {j : ℕ} (hj : j ≤ d) :
    ‖power ((2:ℝ)^L) (bank mode g L r x (fun _ => 1)) j‖ ≤ 2*((2:ℝ)^L) :=
  intermediate (HeadError.four_le_two_pow hL) (Match3.spectrum_bound x r)
    (spectrum mode g hL hn hm x r) (by exact_mod_cast hd) hj

theorem ones (hL : 2 ≤ L) : ∀ _ : Fin N, ‖(1:ℂ)‖ ≤ 4*((2:ℝ)^L)^2 := by
  intro _
  rw [norm_one]
  nlinarith [HeadError.four_le_two_pow hL]

theorem count_error [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖result mode g L C d x i - (count x d i : ℂ)‖ < 1/2 := by
  rw [← KIdentity.exact_count]
  have hb := mapped_error mode g hL hn hm hd x
  exact (Spectral.transfer mode g hL hn hm hc hc' (φ M L d) x x (fun _ => 1)
    (ones hL) (fun r => (hb r).2) _ _ (fun r => (hb r).1) i).trans_lt
      (close (HeadError.four_le_two_pow hL))

theorem threshold (Y : ℂ) (c : ℕ) (h : ‖Y - (c:ℂ)‖ < (1:ℝ)/2) :
    1/2 < Y.re ↔ 0 < c := by
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re, Complex.natCast_re] at hr
  constructor
  · intro hY
    by_contra! ha
    have h0 : c = 0 := by omega
    rw [h0, Nat.cast_zero] at hr
    linarith
  · intro hpos
    have h1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hpos
    linarith

theorem nearest (Y : ℂ) (c : ℕ) (h : ‖Y - (c:ℂ)‖ < (1:ℝ)/2) :
    ⌊Y.re+1/2⌋₊ = c := by
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re, Complex.natCast_re] at hr
  exact Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) c]) |>.mpr
    ⟨by linarith, by linarith⟩

/-- Exact counts and decisions for both arithmetic conventions, every
order, every input, every output position and every allowed packing. -/
theorem two_layers [NeZero N] [NeZero M] (mode : Mode) (hN : 2 ≤ N)
    (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) (x : Fin N → ZMod M) (i : Fin N) :
    let L := OrderBudget.bits N M d
    ⌊(result mode (halves hN) L C d x i).re + 1/2⌋₊ = count x d i ∧
    (solves mode (halves hN) L C d x i ↔
      ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0) := by
  obtain ⟨hL,hn,hm,hd⟩ := OrderBudget.bounds N M d
  have h := count_error mode (halves hN) hL hn hm hd hc hc' x i
  exact ⟨nearest _ _ h, (threshold _ _ h).trans (count_pos x d i)⟩

theorem two_slots [NeZero N] (mode : Mode) (hN : 2 ≤ N)
    (d : ℕ) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    solves mode (halves hN) (OrderBudget.bits N (2*N) d) 2 d x i ↔
      ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0 :=
  (two_layers mode hN le_rfl (by omega) d x i).2

end MatchK

end UnitMatchK

-- ===== OrderCertificate.lean =====
/-!
Both actual attention layers meet their respective word/alphabet bounds.
The maximum dimension allows zero-padding each of the sparse matrix maps.
The resource measure m p H D is the one in the Match3 conjecture. The
local Boolean-circuit expansion is a separate accounting in the paper.
-/
noncomputable section UnitOrderCertificate
namespace OrderCertificate
open Finset MatrixHeads WireCount Balanced FourierLayer OrderBudget

variable {N M L C d : ℕ}

def width (C L : ℕ) :=
  max (Fintype.card (Feature C L)) (max (Fintype.card (Inner L))
    (max (Fintype.card (Head C L)) (Fintype.card (Out C L))))

def cost (C L : ℕ) := width C L * (768*L) * Fintype.card (Head C L) * 2

theorem budget (hC : 1 ≤ C) (hL : 2 ≤ L) : cost C L ≤ 50000000 * C^2 * L^3 :=
  param_count_le hC hL (max_width hC hL) le_rfl rfl

/-- The rounding occurs at the output of each real weighted mean. The
+1/2 used on copy fields belongs to the subsequent local decoding map. -/
def Visible (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) :=
  ∃ s : Finset ℝ, #s ≤ 2^(384*L+2) ∧ ∀ i h o,
    RealHead.head ((2:ℝ)^L) (Certificate.logit g L x i h) (Certificate.val g L x h o) ∈ s

theorem visible [NeZero N] (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → Port N M C) (hx : Reachable.Valid L x) : Visible g L x := by
  obtain ⟨s,hs,hv⟩ := RealWords.alphabet (N:=N) hL
  exact ⟨s,hs,fun i h o => hv _ _ (fun j => ProjectionBounds.val_bound g hL rfl hn
    (x j) (hx.tok j) (hx.val j) h o)⟩

def safe (mode : Mode) (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) : Prop :=
  match mode with
  | .fixed => Certificate.Within g L x
  | .boundary => Visible g L x

theorem safe_of_valid [NeZero N] (mode : Mode) (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → Port N M C) (hx : Reachable.Valid L x) : safe mode g L x := by
  cases mode with
  | fixed => exact Certificate.within g hL hn x hx
  | boundary => exact visible g hL hn x hx

/-- All-input theorem for variable order, with the layer interfaces
bounded and the outputs rounded to exact natural counts. -/
theorem certified [NeZero N] [NeZero M] (mode : Mode) (hN : 2 ≤ N)
    (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) (x : Fin N → ZMod M) :
    let L := bits N M d
    let g := halves hN
    cost C L ≤ 50000000 * C^2 * L^3 ∧
    safe mode g L (fun j => Spectral.start C j (x j) (x j) 1) ∧
    safe mode g L (Spectral.middle mode g L C (MatchK.φ M L d) x x (fun _ => 1)) ∧
    ∀ i, ⌊(MatchK.result mode g L C d x i).re+1/2⌋₊ = KIdentity.count x d i ∧
      (MatchK.solves mode g L C d x i ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0) := by
  have hC : 1 ≤ C := Nat.pos_of_mul_pos_right ((NeZero.pos M).trans_le hc)
  obtain ⟨hL,hn,hm,hd⟩ := bounds N M d
  refine ⟨budget hC hL, safe_of_valid mode _ hL hn _ (Spectral.start_valid hm C x x _
    (MatchK.ones hL)), safe_of_valid mode _ hL hn _ ?_, MatchK.two_layers mode hN hc hc' d x⟩
  rw [Spectral.middle_eq mode _ hL hn hm C _ x x _ (MatchK.ones hL)]
  exact Spectral.ports_valid hm C x _ (fun r => (MatchK.mapped_error mode _ hL hn hm hd x r).2)

/-- At two slots, even orders up to the logarithmic address budget have
subpolynomial cost. The threshold on N is independent of the order. -/
theorem subpower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ d : ℕ, d+1 ≤ FixedMatch.bits N →
      (cost 2 (bits N (2*N) d) : ℝ) < (N:ℝ)^δ := by
  filter_upwards [OrderBudget.subpower hδ] with N hN
  intro d hd
  refine lt_of_le_of_lt ?_ (hN d hd)
  have hb := budget (C:=2) (by decide) (bounds N (2*N) d).1
  norm_num at hb
  exact_mod_cast hb

end OrderCertificate

end UnitOrderCertificate

-- ===== DistinctLayer.lean =====
/-!
A direct two-layer implementation of distinct matching. The order slots t
and physical frequency slots c share one row vector. No extra input rows
are used. The second-layer values are computed by the same local map at
every row from that row's first-layer outputs alone.
-/
noncomputable section UnitDistinctLayer
namespace DistinctLayer
open Finset Balanced MatrixHeads WireCount FourierLayer DistinctIdentity Packed

variable {N M C d L : ℕ}

abbrev lanes (d C : ℕ) := (d+1)*C

def pack (t : Fin (d+1)) (c : Fin C) : Fin (lanes d C) :=
  finProdFinEquiv (t,c)

def order (d C : ℕ) (s : Fin (lanes d C)) : Fin (d+1) :=
  ((finProdFinEquiv.symm s) : Fin (d+1) × Fin C).1

def lane (d C : ℕ) (s : Fin (lanes d C)) : Fin C :=
  ((finProdFinEquiv.symm s) : Fin (d+1) × Fin C).2

@[simp] theorem order_pack (t : Fin (d+1)) (c : Fin C) :
    order d C (pack t c) = t := by simp [order,pack]
@[simp] theorem lane_pack (t : Fin (d+1)) (c : Fin C) :
    lane d C (pack t c) = c := by simp [lane,pack]

def start (d C : ℕ) (i : Fin N) (x : ZMod M) : Port N M (lanes d C) where
  pos := i
  tok := x.val
  query := fun s => shift (order d C s).val (indexOf i (lane d C s) : ZMod M)
  source := fun _ => x
  val := fun _ => 1

def powers (g : Groups N) (d C : ℕ) (z : Out (lanes d C) L → ℝ) (c : Fin C) (t : ℕ) : ℂ :=
  if h : t < d+1 then Transformer.decodeBank g z (pack (d:=d) ⟨t,h⟩ c) else 0

def localMap [NeZero N] (M : ℕ) (g : Groups N) (d C : ℕ) (z : Out (lanes d C) L → ℝ) :
    Port N M (lanes d C) where
  pos := Transformer.address ⌊z (none,0)⌋₊
  tok := ⌊z (none,1)⌋₊
  query := fun s => shift (order d C s).val (⌊z (none,1)⌋₊ : ZMod M)
  source := fun s => ((⌊z (none,0)⌋₊ + (lane d C s).val*N : ℕ) : ZMod M)
  val := fun s => if ⌊z (none,0)⌋₊ + (lane d C s).val*N < M then
    Newton.compute ((2:ℝ)^L) (powers g d C z (lane d C s)) (d-(order d C s).val) else 0

def middle [NeZero N] (mode : Mode) (g : Groups N) (L d C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  localMap M g d C (attend mode g L (fun j => start d C j (x j)) i)

def read (M : ℕ) (g : Groups N) (d C : ℕ) (z : Out (lanes d C) L → ℝ) (t : Fin (d+1)) :=
  Grid.qc ((2:ℝ)^L) ((∑ c : Fin C, Transformer.decodeBank g z (pack t c)) / (M:ℂ))

def result [NeZero N] (mode : Mode) (g : Groups N) (L d C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  let z := attend mode g L (middle mode g L d C x) i
  ∑ t : Fin (d+1), (-1:ℂ)^t.val * read M g d C z t

/-- Extensional descriptions used in the proof, not additional inputs. -/
def estimate (mode : Mode) (g : Groups N) (L d : ℕ) (x : Fin N → ZMod M)
    (r : ZMod M) (t : ℕ) : ℂ :=
  if t < d+1 then bank mode g L (shift t r) x (fun _ => 1) else 0

def coeff (mode : Mode) (g : Groups N) (L d : ℕ) (x : Fin N → ZMod M)
    (t : Fin (d+1)) (r : ZMod M) : ℂ :=
  Newton.compute ((2:ℝ)^L) (estimate mode g L d x r) (d-t.val)

def ports (mode : Mode) (g : Groups N) (L d C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :
    Port N M (lanes d C) where
  pos := i
  tok := (x i).val
  query := fun s => shift (order d C s).val (x i)
  source := fun s => (indexOf i (lane d C s) : ZMod M)
  val := fun s => if indexOf i (lane d C s) < M then
    coeff mode g L d x (order d C s) (indexOf i (lane d C s) : ZMod M) else 0

theorem start_valid [NeZero M] (hL : 2 ≤ L) (hm : M ≤ 2^L) (d C : ℕ)
    (x : Fin N → ZMod M) : Reachable.Valid L (fun i => start d C i (x i)) :=
  ⟨fun _ => rfl, fun i => (ZMod.val_lt (x i)).le.trans hm, fun i _ => MatchK.ones hL i⟩

theorem powers_eq (mode : Mode) (g : Groups N) (L d C : ℕ) (x : Fin N → ZMod M)
    (i : Fin N) (c : Fin C) :
    powers g d C (attend mode g L (fun j => start d C j (x j)) i) c =
      estimate mode g L d x (indexOf i c : ZMod M) := by
  have hp : ∀ j, (start d C j (x j)).pos = j := fun _ => rfl
  funext t
  by_cases h : t < d+1
  · simp only [powers, dif_pos h, estimate, if_pos h, decode mode g L _ hp]
    simp only [start, order_pack, lane_pack]
  · simp [powers,estimate,h]

theorem middle_eq [NeZero N] [NeZero M] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (d C : ℕ) (x : Fin N → ZMod M) :
    middle mode g L d C x = ports mode g L d C x := by
  have hs := start_valid hL hm d C x
  have hp (i : Fin N) := (FourierLayer.copy mode g hL hn _ hs i).1
  have ht (i : Fin N) := (FourierLayer.copy mode g hL hn _ hs i).2
  funext i
  simp only [middle, localMap, hp, ht, Transformer.address_val, powers_eq]
  simp only [start, ZMod.natCast_zmod_val]
  rfl

theorem read_eq [NeZero N] [NeZero M] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (d C : ℕ) (x : Fin N → ZMod M)
    (i : Fin N) (t : Fin (d+1)) :
    read M g d C (attend mode g L (middle mode g L d C x) i) t =
      Grid.qc ((2:ℝ)^L) ((∑ c : Fin C,
        Spectral.slot mode g L (shift t.val (x i)) (coeff mode g L d x t) c) / (M:ℂ)) := by
  have hp : ∀ j, (ports mode g L d C x j).pos = j := fun _ => rfl
  rw [middle_eq mode g hL hn hm]
  simp only [read,decode mode g L _ hp]
  simp only [ports, order_pack, lane_pack]
  rfl

end DistinctLayer

end UnitDistinctLayer

-- ===== DistinctMatch.lean =====
/-!
The full finite-precision proof for unordered witnesses on distinct
indices. The target i is removed once, even when many x_j equal x_i.
-/
noncomputable section UnitDistinctMatch
namespace DistinctMatch
open Finset Balanced MatrixHeads FourierLayer DistinctIdentity DistinctLayer Grid

variable {N M C d L : ℕ} {R : ℝ}

theorem estimate_error [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) (t : ℕ) (ht : t < d) :
    ‖estimate mode g L d x r t - Newton.p univ (wave (cyclic M) x r) t‖ ≤
      1/((2:ℝ)^L)^8 := by
  have he : Newton.p univ (wave (cyclic M) x r) t =
      Transforms.exact (shift t r) x (fun _ => 1) := by
    simp only [Newton.p, shift_power, Transforms.exact, mul_one]
    refine sum_congr rfl fun j _ => ?_
    unfold shift
    congr 1
    ring
  rw [estimate, if_pos (by omega), he]
  exact FourierLayer.unit mode g hL hn hm _ _ _ (fun _ => by simp)

theorem coeff_error [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L) (x : Fin N → ZMod M)
    (t : Fin (d+1)) (r : ZMod M) :
    ‖coeff mode g L d x t r‖ ≤ 4*((2:ℝ)^L)^2 ∧
    ‖coeff mode g L d x t r - Elementary.e univ (wave (cyclic M) x r) (d-t.val)‖ ≤
      1/((2:ℝ)^L)^7 := by
  have hr := HeadError.four_le_two_pow hL
  have he := NewtonError.stable hr (wave (cyclic M) x r)
    (fun j => ((cyclic M).norm r (x j)).le) (estimate mode g L d x r)
    (d:=d) (by exact_mod_cast hd) (estimate_error mode g hL hn hm x r) (Nat.sub_le d t.val)
  exact ⟨he.1.trans (by nlinarith), he.2⟩

theorem ports_valid [NeZero N] [NeZero M] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L)
    (C : ℕ) (x : Fin N → ZMod M) : Reachable.Valid L (middle mode g L d C x) := by
  rw [middle_eq mode g hL hn hm]
  refine ⟨fun _ => rfl,fun i => (ZMod.val_lt (x i)).le.trans hm,?_⟩
  intro j s
  simp only [ports]
  split
  · exact (coeff_error mode g hL hn hm hd x _ _).1
  · rw [norm_zero]; positivity

theorem read_error [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) (t : Fin (d+1)) :
    ‖read M g d C (attend mode g L (middle mode g L d C x) i) t - term (cyclic M) x d i t‖ ≤
    1/((2:ℝ)^L)^5 + 1/((2:ℝ)^L)^7 := by
  let a := fun j => shift t.val (x j)
  let B := coeff mode g L d x t
  have hb := coeff_error mode g hL hn hm hd x t
  have hr := HeadError.four_le_two_pow hL
  let y := read M g d C (attend mode g L (middle mode g L d C x) i) t
  have hy : ‖y - TwoRound.last L a i B‖ ≤ 2/((2:ℝ)^L)^23 := by
    apply Packed.merge hr hc hc' a i B (Spectral.slot mode g L (a i) B)
    · intro c
      apply FourierLayer.error mode g hL hn hm
      intro j
      split
      · exact (hb _).1
      · rw [norm_zero]; positivity
    · unfold y
      rw [read_eq mode g hL hn hm]
      exact (qc_err hr _).trans ((FixedRow.eps hr (show 24 ≤ 190 by decide)).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have hs : ‖y - Match3.readout B (a i)‖ ≤ 1/((2:ℝ)^L)^5 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (TwoRound.last L a i B) _).trans
      ((add_le_add hy (TwoRound.last_error (by omega : 0 < L) hm a i B _
        (fun r => (hb r).1))).trans (Margins.second hr))
  rw [cyclic_term]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Match3.readout B (a i)) _).trans
    (add_le_add hs (Match3.readout_stable _ _ (fun r => (hb r).2)))

theorem order_le (hd : (N+3)^d ≤ 2^L) : d+1 ≤ 2^L :=
  (Nat.lt_two_pow_self (n:=d)).trans_le ((Nat.pow_le_pow_left (by omega : 2 ≤ N+3) d).trans hd)

theorem margin (hr : 4 ≤ R) (hk : (d:ℝ)+1 ≤ R) :
    ((d:ℝ)+1) * (1/R^5 + 1/R^7) < 1/2 := by
  have hR : 0 < R := by linarith
  have h1 : 1/R^7 ≤ 1/R^5 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  have h2 : 4 < R^4 := lt_of_lt_of_le (by norm_num : (4:ℝ) < 4^4)
    (pow_le_pow_left₀ (by norm_num) hr _)
  calc
    _ ≤ R * (1/R^5+1/R^5) :=
      mul_le_mul hk (add_le_add le_rfl h1) (by positivity) hR.le
    _ = 2/R^4 := by field_simp; ring
    _ < 1/2 := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

theorem alternating (hr : 4 ≤ R) (hk : (d:ℝ)+1 ≤ R) (a b : Fin (d+1) → ℂ)
    (h : ∀ t, ‖a t-b t‖ ≤ 1/R^5+1/R^7) :
    ‖(∑ t, (-1:ℂ)^t.val*a t) - ∑ t, (-1:ℂ)^t.val*b t‖ < 1/2 := by
  rw [← sum_sub_distrib]
  refine lt_of_le_of_lt ?_ (margin hr hk)
  have he : (∑ _ : Fin (d+1), (1/R^5+1/R^7)) = ((d:ℝ)+1) * (1/R^5+1/R^7) := by simp [mul_add]
  rw [← he]
  apply norm_sum_le_of_le
  intro t _
  rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h t

theorem count_error [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖result mode g L d C x i - (count x d i : ℂ)‖ < 1/2 := by
  rw [← exclusion (cyclic M)]
  exact alternating (HeadError.four_le_two_pow hL) (by exact_mod_cast order_le hd)
    _ _ (read_error mode g hL hn hm hd hc hc' x i)

/-- Counts subsets, never ordered tuples. Each subset has size d,
excludes i, and has sum -x_i. No assumption that d < N is needed. -/
theorem two_layers [NeZero N] [NeZero M] (mode : Mode) (hN : 2 ≤ N)
    (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) (x : Fin N → ZMod M) (i : Fin N) :
    let L := OrderBudget.bits N M d
    let y := result mode (halves hN) L d C x i
    ⌊y.re+1/2⌋₊ = count x d i ∧
    (1/2 < y.re ↔ ∃ u : Finset (Fin N), #u = d ∧ i ∉ u ∧ x i + ∑ j ∈ u, x j = 0) := by
  obtain ⟨hL,hn,hm,hd⟩ := OrderBudget.bounds N M d
  have h := count_error mode (halves hN) hL hn hm hd hc hc' x i
  exact ⟨MatchK.nearest _ _ h, (MatchK.threshold _ _ h).trans (positive x d i)⟩

theorem interfaces [NeZero N] [NeZero M] (mode : Mode) (hN : 2 ≤ N)
    (hC : 1 ≤ C) (d : ℕ) (x : Fin N → ZMod M) :
    let L := OrderBudget.bits N M d
    let g := halves hN
    OrderCertificate.cost (lanes d C) L ≤ 50000000 * ((d+1)*C)^2 * L^3 ∧
    OrderCertificate.safe mode g L (fun j => start d C j (x j)) ∧
    OrderCertificate.safe mode g L (middle mode g L d C x) := by
  obtain ⟨hL,hn,hm,hd⟩ := OrderBudget.bounds N M d
  exact ⟨OrderCertificate.budget (show 1 ≤ lanes d C from Nat.mul_pos (Nat.succ_pos _) hC) hL,
    OrderCertificate.safe_of_valid mode _ hL hn _ (start_valid hL hm d C x),
    OrderCertificate.safe_of_valid mode _ hL hn _ (ports_valid mode _ hL hn hm hd C x)⟩

end DistinctMatch

end UnitDistinctMatch

-- ===== SharedRows.lean =====
/-!
The shared-bank construction uses the original N rows. Row j processes
frequencies j+c*N. Each bank has 2*(48L+1) heads and serves all powers.
In the reverse pass the query and key feature roles are interchanged.
The extra copy head transmits only the row's label and address.
-/
noncomputable section UnitSharedRows
namespace SharedRows
open Finset Grid Balanced FourierLayer CharacterChart DistinctIdentity Packed
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {M P N L B C d : ℕ} [NeZero M] [NeZero P]

def copy (mode : Mode) (L : ℕ) (i : Fin N) (x : Fin N → ℕ) :=
  match mode with
  | .fixed => Network.keep L i x
  | .boundary => RealHead.keep L i x

theorem copy_eq (mode : Mode) (hL : 2 ≤ L) (hn : N ≤ 2^L) (i : Fin N) (x : Fin N → ℕ)
    (hx : ∀ j, x j ≤ 2^L) : copy mode L i x = x i := by
  cases mode with
  | fixed => exact Network.keep_eq hL i x
  | boundary => exact RealHead.keep_eq hL hn i x hx

def pos [NeZero N] (mode : Mode) (L : ℕ) (i : Fin N) : Fin N :=
  Transformer.address (copy mode L i Fin.val)

def symbol (mode : Mode) (L : ℕ) (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) : A :=
  code.symm (copy mode L i (fun j => (code (x j)).val) : ZMod M)

theorem pos_eq [NeZero N] (mode : Mode) (hL : 2 ≤ L) (hn : N ≤ 2^L) (i : Fin N) :
    pos mode L i = i := by
  unfold pos
  rw [copy_eq mode hL hn _ _ (fun j => j.isLt.le.trans hn), Transformer.address_val]

omit [AddCommMonoid A] [DecidableEq A] in
theorem symbol_eq (mode : Mode) (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L)
    (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) : symbol mode L code x i = x i := by
  unfold symbol
  rw [copy_eq mode hL hn _ _ (fun j => (ZMod.val_lt _).le.trans hm)]
  simp

/-- Attention pass one. The scalar t is absent. The samples are used
only at the K+1 indices in the finite sum defining combine. -/
def samples (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (x : Fin N → A) (r : ZMod M) : ℕ → ℂ :=
  SharedBank.sample mode g ((2:ℝ)^L) B P (fun j => F.dot r (x j)) (fun _ => 1)

def spectrum (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (x : Fin N → A) (r : ZMod M) (t : ℕ) : ℂ :=
  SharedBank.combine ((2:ℝ)^L) L B (t+1) (samples F mode g L x r)

/-- Input to the local rule is the list of recovered power sums, indexed
from zero. The concrete rules below inspect only a finite initial segment. -/
abbrev Rule (d : ℕ) := (ℕ → ℂ) → Fin (d+1) → ℂ

def intermediate (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (φ : Rule d) (x : Fin N → A) (r : ZMod M) := φ (spectrum F mode g L x r)

def source [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (φ : Rule d) (x : Fin N → A) (c : Fin C) (j : Fin N) : Fin (d+1) → ℂ :=
  if indexOf (pos mode L j) c < M then intermediate F mode g L φ x (indexOf j c : ZMod M)
  else fun _ => 0

def slot [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) (i : Fin N) (c : Fin C) : ℂ :=
  Blend.synth mode g ((2:ℝ)^L) L B P
    (fun j => F.dot (indexOf (pos mode L j) c : ZMod M) (symbol mode L code x i))
    (source F mode g L φ x c)

def apply [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L C : ℕ)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) (i : Fin N) : ℂ :=
  qc ((2:ℝ)^L) ((∑ c : Fin C, slot F mode g L code φ x i c) / (M:ℂ))

/-- All scalar and dimension assumptions used for both passes. -/
structure Budget (N M P B L d : ℕ) : Prop where
  positive : 0 < B
  length : 2 ≤ L
  rows : N ≤ 2^L
  modulus : M ≤ 2^L
  roots : P ≤ 2^L
  order : (N+3)^d ≤ 2^L
  rate : (d+1)*B ≤ L

omit [NeZero M] [NeZero P] in
theorem Budget.base (h : Budget N M P B L d) : (B:ℝ) ≤ (2:ℝ)^L := by
  have hb : B ≤ L := (Nat.le_mul_of_pos_left B (Nat.succ_pos d)).trans h.rate
  exact_mod_cast hb.trans (Nat.lt_two_pow_self (n:=L)).le

omit [NeZero M] [NeZero P] in
theorem Budget.terms (h : Budget N M P B L d) : (d:ℝ)+1 ≤ (2:ℝ)^L := by
  exact_mod_cast DistinctMatch.order_le h.order

theorem scheduled (N M P d : ℕ) (hp : P ≤ max M (N+3)) :
    Budget N M P (OrderBudget.base N M) (OrderBudget.bits N M d) d := by
  obtain ⟨hL,hn,hm,hd⟩ := OrderBudget.bounds N M d
  have hmax : max M (N+3) ≤ 2^OrderBudget.base N M :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hle : OrderBudget.base N M ≤ OrderBudget.bits N M d :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _),hL,hn,hm,
    hp.trans (hmax.trans (Nat.pow_le_pow_right (by decide) hle)),hd,le_rfl⟩

theorem spec_error (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (x : Fin N → A) (r : ZMod M) (t : ℕ) (ht : t ≤ d) :
    ‖spectrum F mode g L x r t - Newton.p univ (wave F.sys x r) t‖ ≤ 1/((2:ℝ)^L)^8 := by
  have ht' := (Nat.mul_le_mul_right B (Nat.succ_le_succ ht)).trans h.rate
  have he := SharedBank.analyze mode g h.length rfl (by exact_mod_cast h.rows) h.positive
    h.base (by exact_mod_cast h.roots : (P:ℝ) ≤ (2:ℝ)^L) ht'
    (fun j => F.dot r (x j)) (fun j => F.bound r (x j)) (fun _ => 1) (fun _ => by simp)
  have hp (j : Fin N) : ZMod.stdAddChar (F.dot r (x j) : ZMod P) = F.sys.char r (x j) :=
    F.phase r (x j)
  simpa only [spectrum,samples,hp, mul_one,Newton.p,wave] using he

def idealSlot (F : Chart A J M P B) (a : A) (U : ZMod M → Fin (d+1) → ℂ) (c : Fin C)
    (N : ℕ) : ℂ :=
  ∑ j : Fin N, if indexOf j c < M then
    Blend.target (F.sys.char (indexOf j c : ZMod M) a) (U (indexOf j c : ZMod M)) else 0

theorem slot_error [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A)
    (hu : ∀ r t, ‖intermediate F mode g L φ x r t‖ ≤ (2:ℝ)^L) (i : Fin N) (c : Fin C) :
    ‖slot F mode g L code φ x i c -
      idealSlot F (x i) (intermediate F mode g L φ x) c N‖ ≤ 1/((2:ℝ)^L)^5 := by
  have hv (j : Fin N) (t : Fin (d+1)) :
      ‖source F mode g L φ x c j t‖ ≤ (2:ℝ)^L := by
    unfold source
    split
    · exact hu _ _
    · rw [norm_zero]; positivity
  let T := fun j : Fin N => F.dot (indexOf (pos mode L j) c : ZMod M) (symbol mode L code x i)
  have he := Blend.row_error mode g h.length rfl (by exact_mod_cast h.rows) h.terms
    h.positive h.base (by exact_mod_cast h.roots : (P:ℝ) ≤ (2:ℝ)^L) h.rate
    T (fun j => F.bound _ _) _ hv
  have heq : (∑ j, Blend.target (ZMod.stdAddChar (T j : ZMod P)) (source F mode g L φ x c j)) =
      idealSlot F (x i) (intermediate F mode g L φ x) c N := by
    refine sum_congr rfl fun j _ => ?_
    unfold T source
    rw [pos_eq mode h.length h.rows, symbol_eq mode h.length h.rows h.modulus]
    split
    · rw [Chart.dot, F.phase]
    · simp [Blend.target]
  rw [heq] at he
  exact he

end SharedRows

end UnitSharedRows

-- ===== SharedCorrect.lean =====
/-!
Composition theorem for a locally computed family of harmonic weights.
All count statements below refer to the integer read from the actual
second attention pass.
-/
noncomputable section UnitSharedCorrect
namespace SharedCorrect
open Finset CharacterChart DistinctIdentity Balanced FourierLayer SharedRows Grid

variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {M P N L B C d : ℕ} [NeZero M] [NeZero P] {R : ℝ}

def synth (S : System A (ZMod M) M) (a : A) (U : ZMod M → Fin (d+1) → ℂ) : ℂ :=
  (∑ r, Blend.target (S.char r a) (U r)) / (M:ℂ)

theorem normalize {I : Type} [Fintype I] (hm : Fintype.card I ≤ M) (u v : I → ℂ)
    (ε : ℝ) (he : 0 ≤ ε) (h : ∀ i, ‖u i - v i‖ ≤ ε) :
    ‖(∑ i, u i) / (M:ℂ) - (∑ i, v i) / (M:ℂ)‖ ≤ ε := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hp,mul_comm]
  have hi : (#(univ : Finset I) : ℝ) ≤ (M:ℝ) := by rw [card_univ]; exact_mod_cast hm
  exact Blend.le_sum _ hi he _ (fun i _ => h i)

theorem stable (S : System A (ZMod M) M) (a : A)
    (U V : ZMod M → Fin (d+1) → ℂ) (hr : 4 ≤ R) (hk : (d:ℝ)+1 ≤ R)
    (h : ∀ r t, ‖U r t - V r t‖ ≤ 1/R^7) :
    ‖synth S a U - synth S a V‖ ≤ R*(1/R^7) := by
  apply normalize (ZMod.card M).le _ _ _ (by positivity)
  intro r
  rw [Blend.target,Blend.target,← sum_sub_distrib]
  apply Blend.le_sum _ (Blend.card_terms hk) (by positivity)
  intro t _
  rw [← mul_sub,norm_mul,norm_pow,S.norm,one_pow,one_mul]
  exact h r t

theorem pack_eq (F : Chart A J M P B) (hc : M ≤ C*N) (a : A)
    (U : ZMod M → Fin (d+1) → ℂ) :
    (∑ c : Fin C, idealSlot F a U c N) / (M:ℂ) = synth F.sys a U := by
  unfold idealSlot synth
  rw [sum_comm, Packing.sum_zmod_packed hc]
  rfl

theorem recover [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (hc : M ≤ C*N) (hc' : C ≤ M)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A)
    (hu : ∀ r t, ‖intermediate F mode g L φ x r t‖ ≤ (2:ℝ)^L)
    (V : ZMod M → Fin (d+1) → ℂ)
    (he : ∀ r t, ‖intermediate F mode g L φ x r t - V r t‖ ≤ 1/((2:ℝ)^L)^7) (i : Fin N) :
    ‖SharedRows.apply F mode g L C code φ x i - synth F.sys (x i) V‖ < 1/2 := by
  let R := (2:ℝ)^L
  let U := intermediate F mode g L φ x
  let y := (∑ c : Fin C, slot F mode g L code φ x i c) / (M:ℂ)
  have hr := HeadError.four_le_two_pow h.length
  have hm : Fintype.card (Fin C) ≤ M := by simpa using hc'
  have ha : ‖y - synth F.sys (x i) U‖ ≤ 1/R^5 := by
    rw [← pack_eq F hc (x i) U]
    exact normalize hm _ _ _ (by positivity) (slot_error F mode g h code φ x hu i)
  have hb := stable F.sys (x i) U V hr h.terms he
  refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans_lt ?_
  have hq : ‖SharedRows.apply F mode g L C code φ x i - y‖ ≤ 1/R^190 := FixedRow.weight_err hr y
  exact (add_le_add hq ((norm_sub_le_norm_sub_add_norm_sub _ (synth F.sys (x i) U) _).trans
    (add_le_add ha hb))).trans_lt (BlendMargins.final hr)

/-- The local Newton rule for unordered witnesses excluding the target. -/
def noRepeat (L d : ℕ) : Rule d :=
  fun P t => (-1:ℂ)^t.val * Newton.compute ((2:ℝ)^L) P (d-t.val)

def elementary (S : System A (ZMod M) M) (x : Fin N → A) (d : ℕ)
    (r : ZMod M) (t : Fin (d+1)) : ℂ :=
  (-1:ℂ)^t.val * Elementary.e univ (wave S x r) (d-t.val)

theorem distinct_identity (S : System A (ZMod M) M) (x : Fin N → A) (d : ℕ) (i : Fin N) :
    synth S (x i) (elementary S x d) = (count x d i : ℂ) := by
  rw [← exact_count S x d i]
  unfold synth
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Newton.weighted_exclude univ _ i (mem_univ i)]
  unfold Blend.target elementary wave
  exact sum_congr rfl fun t _ => by ring

theorem accuracy (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (x : Fin N → A) (r : ZMod M) (t : Fin (d+1)) :
    ‖intermediate F mode g L (noRepeat L d) x r t‖ ≤ (2:ℝ)^L ∧
    ‖intermediate F mode g L (noRepeat L d) x r t - elementary F.sys x d r t‖ ≤
      1/((2:ℝ)^L)^7 := by
  have hz : ∀ j, ‖wave F.sys x r j‖ ≤ 1 := fun j => (F.sys.norm r (x j)).le
  have he := NewtonError.stable (HeadError.four_le_two_pow h.length) (wave F.sys x r) hz
    (spectrum F mode g L x r) (d:=d) (by exact_mod_cast h.order)
    (fun j hj => spec_error F mode g h x r j hj.le) (Nat.sub_le d t.val)
  unfold intermediate noRepeat elementary
  rw [← mul_sub,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,one_mul]
  exact he

theorem distinct [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (hc : M ≤ C*N) (hc' : C ≤ M)
    (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) :
    let y := SharedRows.apply F mode g L C code (noRepeat L d) x i
    ⌊y.re+1/2⌋₊ = count x d i ∧ (1/2 < y.re ↔ matchAt x d i) := by
  have ha := accuracy F mode g h x
  have he := recover F mode g h hc hc' code (noRepeat L d) x
    (fun r t => (ha r t).1) (elementary F.sys x d) (fun r t => (ha r t).2) i
  rw [distinct_identity] at he
  exact ⟨MatchK.nearest _ _ he,(MatchK.threshold _ _ he).trans (positive x d i)⟩

end SharedCorrect

end UnitSharedCorrect

-- ===== SharedRepeat.lean =====
/-!
The same shared banks, with a simpler local rule, count ordered tuples
with repetition in any group that has a character chart.
-/
noncomputable section UnitSharedRepeat
namespace SharedRepeat
open Finset Balanced FourierLayer CharacterChart DistinctIdentity SharedRows SharedCorrect
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {M P N L B C d : ℕ} [NeZero M] [NeZero P] {R : ℝ}

def tuples (x : Fin N → A) (d : ℕ) (i : Fin N) : ℕ :=
  ∑ j : Fin d → Fin N, if x i + ∑ t, x (j t) = 0 then 1 else 0

theorem positive (x : Fin N → A) (d : ℕ) (i : Fin N) :
    0 < tuples x d i ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0 := by
  simp only [tuples,sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,true_and]
  simp [Nat.pos_iff_ne_zero]

def atZero (d : ℕ) (z : ℂ) (t : Fin (d+1)) : ℂ := if t = 0 then z else 0

theorem atZero_eval (w z : ℂ) :
    Blend.target w (atZero d z) = w*z := by simp [Blend.target,atZero]

def rule (L d : ℕ) : Rule d := fun P => atZero d (RoundedPower.power ((2:ℝ)^L) (P 0) d)

def ideal (S : System A (ZMod M) M) (x : Fin N → A) (d : ℕ) (r : ZMod M) :=
  atZero d ((∑ j, wave S x r j)^d)

theorem tuple_identity (S : System A (ZMod M) M) (x : Fin N → A) (d : ℕ) (i : Fin N) :
    synth S (x i) (ideal S x d) = (tuples x d i:ℂ) := by
  have hp (r : ZMod M) : (∑ j, wave S x r j)^d =
      ∑ j : Fin d → Fin N, S.char r (∑ t, x (j t)) := by
    calc
      _ = ∏ _ : Fin d, ∑ j, wave S x r j := by simp
      _ = ∑ j : Fin d → Fin N, ∏ t, wave S x r (j t) :=
        Fintype.prod_sum (fun (_ : Fin d) (j : Fin N) => wave S x r j)
      _ = _ := sum_congr rfl fun j _ => DistinctIdentity.product S (fun t => x (j t)) r univ
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [synth,ideal,atZero_eval,hp,mul_sum,← S.add]
  rw [div_eq_iff hm,sum_comm]
  unfold tuples
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [S.orth]
  split <;> simp

theorem power_size (hr : 4 ≤ R) (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (n:ℝ)+1) (d : ℕ) :
    ‖RoundedPower.power R z d‖ ≤ ((n:ℝ)+3)^d := by
  induction d with
  | zero => simp [RoundedPower.power]
  | succ j ih =>
    have hq := FixedRow.weight_err hr (RoundedPower.power R z j * z)
    have hl := (norm_sub_norm_le _ _).trans hq
    rw [norm_mul] at hl
    have hx := mul_le_mul ih hz (norm_nonneg _) (by positivity)
    rw [RoundedPower.power,pow_succ]
    have hy : 1 ≤ ((n:ℝ)+3)^j :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith only [hl,hx,hy,RoundedPower.inv_small hr 190]

theorem accuracy (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (x : Fin N → A) (r : ZMod M) (t : Fin (d+1)) :
    ‖intermediate F mode g L (rule L d) x r t‖ ≤ (2:ℝ)^L ∧
    ‖intermediate F mode g L (rule L d) x r t - ideal F.sys x d r t‖ ≤ 1/((2:ℝ)^L)^7 := by
  have hr := HeadError.four_le_two_pow h.length
  let z := ∑ j, wave F.sys x r j
  let a := spectrum F mode g L x r 0
  have hz : ‖z‖ ≤ (N:ℝ) := by
    simpa using (norm_sum_le_of_le univ (f:=wave F.sys x r) (n:=fun _ => (1:ℝ))
      (fun j _ => (F.sys.norm r (x j)).le))
  have he : ‖a-z‖ ≤ 1/((2:ℝ)^L)^8 := by
    simpa [a,z,Newton.p] using spec_error F mode g h x r 0 (Nat.zero_le _)
  have hd : ((N:ℝ)+3)^d ≤ (2:ℝ)^L := by exact_mod_cast h.order
  have ha : ‖a‖ ≤ (N:ℝ)+1 := by linarith [norm_sub_norm_le a z,RoundedPower.inv_small hr 8]
  unfold intermediate rule ideal atZero
  split
  · exact ⟨(power_size hr N a ha d).trans hd,(RoundedPower.stable hr hz he hd).1⟩
  · simp

theorem repeat_count [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (hc : M ≤ C*N) (hc' : C ≤ M)
    (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) :
    let y := SharedRows.apply F mode g L C code (rule L d) x i
    ⌊y.re+1/2⌋₊ = tuples x d i ∧
      (1/2 < y.re ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0) := by
  have ha := accuracy F mode g h x
  have he := recover F mode g h hc hc' code (rule L d) x
    (fun r t => (ha r t).1) (ideal F.sys x d) (fun r t => (ha r t).2) i
  rw [tuple_identity] at he
  exact ⟨MatchK.nearest _ _ he,(MatchK.threshold _ _ he).trans (positive x d i)⟩

end SharedRepeat

end UnitSharedRepeat

-- ===== SharedMatrix.lean =====
/-!
The same real matrices are used in both passes. Each sample head owns
three output coordinates. Only its row-local value is allowed to depend
on the sample index. The copy head owns an additional triple.
-/
noncomputable section UnitSharedMatrix
namespace SharedMatrix
open scoped Classical
open Finset Grid SparseLayer Balanced FourierLayer SharedWidth
open WireCount (Head Out)
open MatrixHeads (side value)

def layer {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H]
    (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (o : O) : ℝ :=
  ∑ h, GenericHead.head mode R
    (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
    (fun j => project (X j) (V h o))

theorem route_eq {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (W : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (h : H) (o : O) :
    layer mode R Q K (route W) X i (h,o) =
      GenericHead.head mode R
        (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
        (fun j => project (X j) (W h o)) := by
  unfold layer
  rw [Finset.sum_eq_single h]
  · simp [route]
  · intro h' _ hh'
    cases mode <;> simp [route,hh',GenericHead.head,FullHead.head,RealHead.head,q]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

structure Port (J : Type) (N C L : ℕ) where
  pos : Fin N
  tok : ℕ
  query : Fin C → J → ℕ
  source : Fin C → J → ℕ
  val : Fin C → Fin (48*L+1) → ℂ

variable {J : Type} [Fintype J] {N C L : ℕ}

def frame (z : Port J N C L) (t : Fin 4) : ℝ :=
  if t = 0 then 1 else if t = 1 then z.pos.val else
    if t = 2 then (z.pos.val:ℝ)^2 else z.tok

def embed (g : Groups N) (z : Port J N C L) : Feature J C L → ℝ
  | .inl (c,t) => z.query c t
  | .inr (.inl (c,s,t)) => if z.pos ∈ side g s then (z.source c t:ℝ) else 0
  | .inr (.inr (.inl (c,s,h,k))) => value (z.val c h) (z.pos ∈ side g s) k
  | .inr (.inr (.inr t)) => frame z t

def takeFrame (k : Fin 4) (a : ℝ) : Feature J C L → ℝ :=
  select (.inr (.inr (.inr k))) a

def Q (B P : ℕ) (R : ℝ) : Head C L → Inner J → Feature J C L → ℝ
  | some (c,_,h), .inl t => select (.inl (c,t)) (q R (FixedScores.slope B P h.val))
  | none, .inr t =>
    if t = 0 then takeFrame 2 (-192 * L) else if t = 1 then takeFrame 1 (384 * L)
    else takeFrame 0 (-192 * L)
  | _, _ => fun _ => 0

def K : Head C L → Inner J → Feature J C L → ℝ
  | some (c,s,_), .inl t => select (.inr (.inl (c,s,t))) 1
  | none, .inr t =>
    if t = 0 then takeFrame 0 1 else if t = 1 then takeFrame 1 1 else takeFrame 2 1
  | _, _ => fun _ => 0

def W : Head C L → Fin 3 → Feature J C L → ℝ
  | some (c,s,h), k => select (.inr (.inr (.inl (c,s,h,k)))) 1
  | none, k => if k = 0 then takeFrame 1 1 else if k = 1 then takeFrame 3 1 else fun _ => 0

def run (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L) :
    Fin N → Out C L → ℝ :=
  let R := (2:ℝ)^L
  layer mode R (Q B P R) K (route W) (fun i => embed g (x i))

def dot (x y : Port J N C L) (c : Fin C) := ∑ t, x.query c t * y.source c t

theorem score_bank (g : Groups N) (B P : ℕ) (R : ℝ) (x y : Port J N C L)
    (c : Fin C) (s : Bool) (h : Fin (48*L+1)) :
    (∑ t : Inner J, project (embed g x) (Q B P R (some (c,s,h)) t) *
      project (embed g y) (K (some (c,s,h)) t)) =
    if y.pos ∈ side g s then SharedPhase.logitQ R B P (dot x y c) h.val else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [Q,K,project_select,project_zero,embed,mul_one,mul_zero,sum_const_zero,add_zero]
  by_cases hy : y.pos ∈ side g s
  · simp only [hy, if_true, SharedPhase.logitQ, dot, Nat.cast_sum, Nat.cast_mul, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  · simp [hy]

theorem score_copy (g : Groups N) (B P : ℕ) (R : ℝ) (x y : Port J N C L) :
    (∑ t : Inner J, project (embed g x) (Q B P R none t) *
      project (embed g y) (K none t)) =
    -192 * (L:ℝ) * ((x.pos.val:ℝ) - y.pos.val)^2 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  norm_num [Q, K, takeFrame, embed, frame, show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide]
  ring

theorem bank_out (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) (k : Fin 3) :
    run mode g B P x i (some (c,s,h),k) =
    GenericHead.head mode ((2:ℝ)^L) (fun j => if j ∈ side g s then
      SharedPhase.logitQ ((2:ℝ)^L) B P (dot (x i) (x j) c) h.val else 0)
      (fun j => value ((x j).val c h) (j ∈ side g s) k) := by
  unfold run
  rw [route_eq]
  simp only [score_bank,W,project_select,embed,hp,mul_one]

def rounded (mode : Mode) (y : ℝ) : ℕ :=
  match mode with
  | .fixed => ⌊y⌋₊
  | .boundary => ⌊y+1/2⌋₊

theorem copy_pos (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) :
    rounded mode (run mode g B P x i (none,0)) = SharedRows.copy mode L i Fin.val := by
  unfold run
  rw [route_eq]
  simp only [score_copy,hp]
  cases mode <;> norm_num [W,takeFrame,embed,frame,hp,rounded,GenericHead.head,SharedRows.copy,
    Network.keep,RealHead.keep,show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 2 by decide]

theorem copy_tok (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) :
    rounded mode (run mode g B P x i (none,1)) = SharedRows.copy mode L i (fun j => (x j).tok) := by
  unfold run
  rw [route_eq]
  simp only [score_copy,hp]
  cases mode <;> norm_num [W,takeFrame,embed,frame,hp,rounded,GenericHead.head,SharedRows.copy,
    Network.keep,RealHead.keep,show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 2 by decide]

theorem piece (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) :
    Transformer.decodeSide g (run mode g B P x i) c s h =
    GenericHead.piece mode ((2:ℝ)^L) (side g s) (side g (!s))
      (fun j => SharedPhase.logitQ ((2:ℝ)^L) B P (dot (x i) (x j) c) h.val)
      (fun j => (x j).val c h) := by
  simp only [Transformer.decodeSide,bank_out mode g B P x hp,GenericHead.piece]
  simp [value, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide]

def read (g : Groups N) (z : Out C L → ℝ) (c : Fin C) (h : ℕ) : ℂ :=
  if hh : h < 48*L+1 then Transformer.decodeSide g z c false ⟨h,hh⟩ +
    Transformer.decodeSide g z c true ⟨h,hh⟩ else 0

theorem read_eq (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) (h : ℕ) (hh : h < 48*L+1) :
    read g (run mode g B P x i) c h =
    SharedBank.sample mode g ((2:ℝ)^L) B P (fun j => dot (x i) (x j) c)
      (fun j => (x j).val c ⟨h,hh⟩) h := by
  rw [read,dif_pos hh,piece mode g B P x hp,piece mode g B P x hp]
  rfl

end SharedMatrix

end UnitSharedMatrix

-- ===== SharedBounds.lean =====
noncomputable section UnitSharedBounds
namespace SharedBounds
open scoped Classical
open SparseLayer WireCount SharedWidth SharedMatrix Grid Balanced MatrixHeads

def small {J : Type} {N C L : ℕ} (x : SharedMatrix.Port J N C L) : Prop :=
  x.tok ≤ 2^L ∧ ∀ c h, ‖x.val c h‖ ≤ 4*((2:ℝ)^L)^2

theorem nonpos {J : Type} [Fintype J] {N C L : ℕ}
    (g : Balanced.Groups N) (B P : ℕ) (hl : 2 ≤ L)
    (x y : SharedMatrix.Port J N C L) (h : WireCount.Head C L) :
    (∑ t : SharedWidth.Inner J,
      SparseLayer.project (SharedMatrix.embed g x) (SharedMatrix.Q B P ((2:ℝ)^L) h t) *
      SparseLayer.project (SharedMatrix.embed g y) (SharedMatrix.K h t)) ≤ 0 := by
  rcases h with _ | ⟨c, s, h⟩
  · rw [SharedMatrix.score_copy]
    have hL0 : -192 * (L : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact mul_nonpos_of_nonpos_of_nonneg hL0 (sq_nonneg _)
  · rw [SharedMatrix.score_bank]
    split_ifs
    · have hr : 4 ≤ (2 : ℝ) ^ L := HeadError.four_le_two_pow hl
      have hq : q ((2 : ℝ) ^ L) (FixedScores.slope B P h.val) ≤ 0 :=
        (q_le hr _).trans (FixedScores.slope_nonpos B P h.val)
      exact mul_nonpos_of_nonpos_of_nonneg hq (Nat.cast_nonneg _)
    · exact le_rfl

theorem val_bound {J : Type} [Fintype J] {N C L : ℕ}
    (g : Balanced.Groups N) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : SharedMatrix.Port J N C L) (hx : small x)
    (h : WireCount.Head C L) (o : Fin 3) :
    |SparseLayer.project (SharedMatrix.embed g x) (SharedMatrix.W h o)| ≤ 4*((2:ℝ)^L)^2 := by
  have hr : 4 ≤ (2 : ℝ) ^ L := HeadError.four_le_two_pow hl
  have h1R : 1 ≤ 4 * ((2 : ℝ) ^ L) ^ 2 := by nlinarith
  have hRR : (2 : ℝ) ^ L ≤ 4 * ((2 : ℝ) ^ L) ^ 2 := by nlinarith
  rcases h with _ | ⟨c, s, h⟩
  · fin_cases o
    · norm_num [SharedMatrix.W, SharedMatrix.takeFrame, SharedMatrix.embed, SharedMatrix.frame,
        project_select, show (1 : Fin 4) ≠ 0 by decide]
      have hpos : (x.pos.val : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast (x.pos.isLt.le.trans hn)
      exact hpos.trans hRR
    · norm_num [SharedMatrix.W, SharedMatrix.takeFrame, SharedMatrix.embed, SharedMatrix.frame,
        project_select, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide]
      have htok : (x.tok : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast hx.1
      exact htok.trans hRR
    · norm_num [SharedMatrix.W, project_zero]
  · simp only [SharedMatrix.W, project_select, SharedMatrix.embed, value, mul_one]
    split_ifs
    · exact (Complex.abs_re_le_norm (x.val c h)).trans (hx.2 c h)
    · exact (Complex.abs_im_le_norm (x.val c h)).trans (hx.2 c h)
    · simp
    · simpa using h1R
    · simp

end SharedBounds

end UnitSharedBounds

-- ===== SharedNetwork.lean =====
/-!
The two-layer network, factored into three row maps and two calls to the
same multi-head matrix operation. The middle map gets a single row of
the first layer's output. There is no separate residual channel.
-/
noncomputable section UnitSharedNetwork
namespace SharedNetwork
open Finset Grid Balanced FourierLayer CharacterChart SharedRows SharedMatrix Packed
open WireCount (Out)
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {N M P C B L d : ℕ} [NeZero M] [NeZero P]

def first (F : Chart A J M P B) (L C : ℕ) (code : A ≃ ZMod M) (i : Fin N) (x : A) :
    Port J N C L where
  pos := i
  tok := (code x).val
  query := fun c => F.key (indexOf i c : ZMod M)
  source := fun _ => F.digit x
  val := fun _ _ => 1

def decode (g : Groups N) (B : ℕ) (z : Out C L → ℝ) (c : Fin C) (t : ℕ) : ℂ :=
  SharedBank.combine ((2:ℝ)^L) L B (t+1) (SharedMatrix.read g z c)

def middle [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (code : A ≃ ZMod M) (φ : Rule d) (z : Out C L → ℝ) : Port J N C L :=
  let i := Transformer.address (N:=N) (rounded mode (z (none,0)))
  let a := code.symm (rounded mode (z (none,1)) : ZMod M)
  { pos := i
    tok := 0
    query := fun _ => F.digit a
    source := fun c => F.key (indexOf i c : ZMod M)
    val := fun c h => Blend.value ((2:ℝ)^L) L B
      (if indexOf i c < M then φ (decode g B z c) else fun _ => 0) h.val }

def last (g : Groups N) (M : ℕ) (z : Out C L → ℝ) : ℂ :=
  qc ((2:ℝ)^L) ((∑ c : Fin C, Blend.scale ((2:ℝ)^L) *
    ∑ h ∈ range (48*L+1), SharedMatrix.read g z c h) / (M:ℂ))

def firstRows (F : Chart A J M P B) (L C : ℕ) (code : A ≃ ZMod M) (x : Fin N → A) :=
  fun j => first F L C code j (x j)

def secondRows [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L C : ℕ)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) :=
  fun i => middle F mode g code φ (run mode g B P (firstRows F L C code x) i)

def network [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L C : ℕ)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) (i : Fin N) : ℂ :=
  last g M (run mode g B P (secondRows F mode g L C code φ x) i)

theorem decode_eq (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) (c : Fin C) :
    decode g B (run mode g B P (firstRows F L C code x) i) c =
      SharedRows.spectrum F mode g L x (indexOf i c : ZMod M) := by
  funext t
  unfold decode SharedRows.spectrum SharedBank.combine
  congr 1
  refine sum_congr rfl fun h hh => ?_
  rw [read_eq mode g B P _ (fun _ => rfl) i c h (mem_range.mp hh)]
  have he (j : Fin N) :
      dot (firstRows F L C code x i) (firstRows F L C code x j) c =
      F.dot (indexOf i c : ZMod M) (x j) :=
    sum_congr rfl fun _ _ => Nat.mul_comm _ _
  simp only [he]
  rfl

def specification [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (L C : ℕ) (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) (i : Fin N) :
    Port J N C L where
  pos := pos mode L i
  tok := 0
  query := fun _ => F.digit (symbol mode L code x i)
  source := fun c => F.key (indexOf (pos mode L i) c : ZMod M)
  val := fun c h => Blend.value ((2:ℝ)^L) L B (source F mode g L φ x c i) h.val

theorem second_eq [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (L C : ℕ) (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) :
    secondRows F mode g L C code φ x = specification F mode g L C code φ x := by
  funext i
  unfold secondRows middle
  simp only [copy_pos mode g B P (firstRows F L C code x) (fun _ => rfl),
    copy_tok mode g B P (firstRows F L C code x) (fun _ => rfl),decode_eq]
  rfl

theorem network_eq [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (C : ℕ) (code : A ≃ ZMod M) (φ : Rule d)
    (x : Fin N → A) (i : Fin N) :
    network F mode g L C code φ x i = SharedRows.apply F mode g L C code φ x i := by
  let z := specification F mode g L C code φ x
  have hp : ∀ j, (z j).pos = j := pos_eq mode h.length h.rows
  unfold network
  rw [second_eq]
  unfold last SharedRows.apply
  congr 2
  refine sum_congr rfl fun c _ => ?_
  unfold slot Blend.synth
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [read_eq mode g B P _ hp i c k (mem_range.mp hk)]
  rfl

end SharedNetwork

end UnitSharedNetwork

-- ===== SharedCertificate.lean =====
/-!
Interface bounds at the inputs and outputs of the actual attention layers.
For exact internal softmax the same output alphabet works simultaneously
for all inputs, heads, coordinates and calls. For the grid semantics we
bound the individual masses, weighted terms and output numerators.
-/
noncomputable section UnitSharedCertificate
namespace SharedCertificate
open Finset Balanced FourierLayer SharedMatrix SharedNetwork SharedRows CharacterChart
open SharedBounds SparseLayer
open WireCount (Out Head)
variable {J : Type} [Fintype J] {N C L P B : ℕ}

def logits (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (i : Fin N) (h : Head C L) (j : Fin N) : ℝ :=
  ∑ t : SharedWidth.Inner J, project (embed g (x i)) (Q B P ((2:ℝ)^L) h t) *
    project (embed g (x j)) (K h t)

def values (g : Groups N) (x : Fin N → Port J N C L) (h : Head C L)
    (o : Fin 3) (j : Fin N) : ℝ := project (embed g (x j)) (W h o)

structure Within (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L) : Prop where
  exponential : ∀ i h j,
    |OneLayer.mass ((2:ℝ)^L) (logits g B P x i h j)| ≤ (2:ℤ)^(384*L)
  weighted : ∀ i h o j, |OneLayer.term ((2:ℝ)^L) (logits g B P x i h j) (values g x h o j)
    (∑ k, OneLayer.mass ((2:ℝ)^L) (logits g B P x i h k))| ≤ (2:ℤ)^(384*L)
  output : ∀ i o, ∃ z : ℤ, |z| ≤ (2:ℤ)^(384*L) ∧
    run .fixed g B P x i o = (z:ℝ)/((2:ℝ)^L)^192

def safe (mode : Mode) (g : Groups N) (B P : ℕ) (s : Finset ℝ) (x : Fin N → Port J N C L) :=
  match mode with
  | .fixed => Within g B P x
  | .boundary => ∀ i o, run .boundary g B P x i o ∈ s

theorem alphabet [NeZero N] (hL : 2 ≤ L) (hn : N ≤ 2^L) :
    ∃ s : Finset ℝ, #s ≤ 2^(384*L+2) ∧
    ∀ (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L),
      (∀ j, small (x j)) → safe mode g B P s x := by
  obtain ⟨s,hs,ht⟩ := RealWords.alphabet (N:=N) hL
  refine ⟨s,hs,?_⟩
  intro mode g B P x hx
  have hv (h : Head C L) (o : Fin 3) (j : Fin N) :
      |values g x h o j| ≤ 4*((2:ℝ)^L)^2 := val_bound g hL hn (x j) (hx j) h o
  cases mode with
  | fixed =>
    refine ⟨fun i h j => HeadWords.mass hL rfl (nonpos g B P hL (x i) (x j) h),
      fun i h o j => HeadWords.term hL rfl (logits g B P x i h) _ (hv h o) j,?_⟩
    rintro i ⟨h,k⟩
    unfold run
    rw [route_eq]
    exact HeadWords.output hL rfl hn (logits g B P x i h) _ (hv h k)
  | boundary =>
    rintro i ⟨h,k⟩
    unfold run
    rw [route_eq]
    exact ht (logits g B P x i h) _ (hv h k)

variable {A : Type} [AddCommMonoid A] [DecidableEq A] {M d : ℕ} [NeZero M] [NeZero P]

theorem first_small (F : Chart A J M P B) (h : Budget N M P B L d) (C : ℕ)
    (code : A ≃ ZMod M) (x : Fin N → A) (j : Fin N) :
    small (firstRows F L C code x j) := by
  refine ⟨(ZMod.val_lt (code (x j))).le.trans h.modulus,?_⟩
  intro c u
  change ‖(1:ℂ)‖ ≤ _
  rw [norm_one]
  nlinarith [HeadError.four_le_two_pow h.length]

theorem second_small [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (C : ℕ) (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A)
    (hu : ∀ r t, ‖intermediate F mode g L φ x r t‖ ≤ (2:ℝ)^L) (j : Fin N) :
    small (secondRows F mode g L C code φ x j) := by
  rw [second_eq]
  refine ⟨Nat.zero_le _,?_⟩
  intro c k
  apply Blend.value_bound h.length rfl h.terms h.rate (source F mode g L φ x c j) _
    (mem_range.mpr k.isLt)
  intro t
  unfold source
  split
  · exact hu _ _
  · rw [norm_zero]; positivity

def cost (J : Type) [Fintype J] (C L : ℕ) :=
  SharedWidth.width J C L * (768*L) * Fintype.card (Head C L) * 2

theorem budget (F : Chart A J M P B) (h : Budget N M P B L d) (hc : M ≤ C*N) :
    SharedWidth.width J C L ≤ 300*C*L ∧ cost J C L ≤ 50000000*C^2*L^3 := by
  have hC : 1 ≤ C := Nat.pos_of_mul_pos_right ((NeZero.pos M).trans_le hc)
  have hB : B ≤ L := (Nat.le_mul_of_pos_left B (Nat.succ_pos d)).trans h.rate
  have hw := SharedWidth.bound (F.short.trans (Nat.mul_le_mul_left 2 hB)) hC h.length
  exact ⟨hw,WireCount.param_count_le hC h.length hw le_rfl rfl⟩

end SharedCertificate

end UnitSharedCertificate

-- ===== CyclicChart.lean =====
noncomputable section UnitCyclicChart
namespace CyclicChart
open CharacterChart

def chart (M B : ℕ) [NeZero M] (hm : M ≤ 2^B) : Chart (ZMod M) (Fin B) M M B where
  sys := DistinctIdentity.cyclic M
  digit := fun x j => BinaryPhase.bit x.val j.val
  key := fun r j => (2^j.val * r.val) % M
  short := by
    rw [Fintype.card_fin]
    omega
  binary := fun x j => BinaryPhase.bit_le_one x.val j.val
  small := fun r j => Nat.mod_lt _ (NeZero.pos M)
  bound := fun r x => by
    rw [Fin.sum_univ_eq_sum_range (fun t => BinaryPhase.bit x.val t * ((2^t * r.val) % M))]
    exact BinaryPhase.binaryPhaseSum_le (NeZero.pos M)
  phase := fun r x => by
    rw [Fin.sum_univ_eq_sum_range (fun t => BinaryPhase.bit x.val t * ((2^t * r.val) % M))]
    change ZMod.stdAddChar (N := M) (BinaryPhase.binaryPhaseSum B M x.val r.val : ZMod M) =
      ZMod.stdAddChar (x * r)
    rw [BinaryPhase.stdAddChar_binaryPhaseSum (lt_of_lt_of_le (ZMod.val_lt x) hm)]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end CyclicChart

end UnitCyclicChart

-- ===== FiniteGroups.lean =====
/-!
Every finite abelian group, both counting rules and both rounding modes.
The same head count and width suffice for either rule. The given mode,
public schedule and rule are fixed before the input is provided.
-/
noncomputable section UnitFiniteGroups
namespace FiniteGroups
open Finset Balanced FourierLayer CharacterChart SharedRows SharedNetwork
open SharedCertificate OrderBudget
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {N M P C d : ℕ} [NeZero M] [NeZero P]

def Good [NeZero N] (F : Chart A J M P (base N M)) (C d : ℕ)
    (code : A ≃ ZMod M) : Prop :=
  let L := bits N M d
  SharedWidth.width J C L ≤ 300*C*L ∧ cost J C L ≤ 50000000*C^2*L^3 ∧
  ∃ s : Finset ℝ, #s ≤ 2^(384*L+2) ∧
    ∀ (mode : Mode) (g : Groups N) (x : Fin N → A),
      let dist := SharedCorrect.noRepeat L d
      let rep := SharedRepeat.rule L d
      safe mode g (base N M) P s (firstRows F L C code x) ∧
      safe mode g (base N M) P s (secondRows F mode g L C code dist x) ∧
      safe mode g (base N M) P s (secondRows F mode g L C code rep x) ∧
      ∀ i, let y := network F mode g L C code dist x i
           let z := network F mode g L C code rep x i
           (⌊y.re+1/2⌋₊ = DistinctIdentity.count x d i ∧
             (1/2 < y.re ↔ DistinctIdentity.matchAt x d i)) ∧
           (⌊z.re+1/2⌋₊ = SharedRepeat.tuples x d i ∧
             (1/2 < z.re ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0))

theorem two_layers [NeZero N] (F : Chart A J M P (base N M)) (code : A ≃ ZMod M)
    (hp : P ≤ max M (N+3)) (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) : Good F C d code := by
  let L := bits N M d
  have h := scheduled N M P d hp
  obtain ⟨hw,hb⟩ := budget F h hc
  obtain ⟨s,hs,ha⟩ := alphabet (J:=J) (C:=C) h.length h.rows
  refine ⟨hw,hb,s,hs,?_⟩
  intro mode g x
  have safe' := ha mode g (base N M) P
  refine ⟨safe' _ (first_small F h C code x),
    safe' _ (second_small F mode g h C code _ x
      (fun r t => (SharedCorrect.accuracy F mode g h x r t).1)),
    safe' _ (second_small F mode g h C code _ x
      (fun r t => (SharedRepeat.accuracy F mode g h x r t).1)),?_⟩
  intro i
  simp only [network_eq F mode g h]
  exact ⟨SharedCorrect.distinct F mode g h hc hc' code x i,
    SharedRepeat.repeat_count F mode g h hc hc' code x i⟩

theorem base_le (N M : ℕ) : M ≤ 2^base N M :=
  (le_max_left M (N+3)).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem cyclic [NeZero N] (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) :
    Good (N:=N) (CyclicChart.chart M _ (base_le N M)) C d (Equiv.refl _) :=
  two_layers _ _ (le_max_left _ _) hc hc' d

theorem xor [NeZero N] {b : ℕ} (hc : 2^b ≤ C*N) (hc' : C ≤ 2^b) (d : ℕ) :
    Good (N:=N) (xorChart b _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (base_le N (2^b)))) C d (walshEquiv b).symm :=
  two_layers _ _ (le_trans (by omega : 2 ≤ N+3) (le_max_right _ _)) hc hc' d

/-- One choice of character features, independent of order and of the input.
The same construction handles all orders, with the precision schedule in Good. -/
theorem abelian (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [NeZero N]
    (hc : Fintype.card G ≤ C*N) (hc' : C ≤ Fintype.card G) :
    ∃ (s : Finset G) (F : Chart G (↥s × Bool) (Fintype.card G) (Fintype.card G)
      (base N (Fintype.card G))) (code : G ≃ ZMod (Fintype.card G)), ∀ d : ℕ,
      Good (N:=N) F C d code := by
  obtain ⟨s,⟨F⟩⟩ := CharacterChart.abelian (A:=G) _ (base_le N (Fintype.card G))
  let code : G ≃ ZMod (Fintype.card G) := Fintype.equivOfCardEq (by rw [ZMod.card])
  exact ⟨s,F,code,fun d => two_layers F code (le_max_left _ _) hc hc' d⟩

end FiniteGroups

end UnitFiniteGroups

-- ===== LinearModuli.lean =====
/-!
An explicit corollary of Volume I for Boolean Match3 with public row indices.
The same fixed slot count C works uniformly on the range N < M ≤ C * N.
The two rounding modes are quantified separately inside FiniteGroups.Good.
The input to SharedNetwork.first includes a position even on repeated symbols.
-/
noncomputable section UnitLinearModuli
namespace LinearModuli
open OrderBudget FiniteGroups SharedCertificate Filter

/-- The actual two-layer resource product m p H times the depth 2. -/
def resources (N M C : ℕ) : ℕ :=
  cost (Fin (base N M)) C (bits N M 2)

theorem precision {N M C : ℕ} (hn : 3 ≤ N) (hc : C ≤ N) (hm : M ≤ C*N) :
    bits N M 2 ≤ 6 * FixedMatch.bits N := by
  have hb : 2 ≤ FixedMatch.bits N := le_max_left ..
  have hpow : 2*N ≤ 2^FixedMatch.bits N :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have hm' : max M (N+3) ≤ 2^(2 * FixedMatch.bits N) := by
    rw [mul_comm, pow_mul]
    refine le_trans (b := (2*N)^2) ?_ (Nat.pow_le_pow_left hpow _)
    have := hm.trans (Nat.mul_le_mul_right N hc)
    exact max_le (by nlinarith) (by nlinarith)
  have hu : base N M ≤ 2 * FixedMatch.bits N := max_le (by omega)
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm')
  unfold bits
  omega

/-- The order-three, reuse-allowed bit at every row, with both rounding modes.
The Good certificate additionally contains the exact counts and safety bounds. -/
theorem linear_range {N M C : ℕ} [NeZero M] [NeZero N] (hn : 3 ≤ N)
    (hc : C ≤ N) (hlo : N < M) (hhi : M ≤ C*N) :
    Good (N:=N) (CyclicChart.chart M _ (base_le N M)) C 2 (Equiv.refl _) ∧
    resources N M C ≤ 10800000000 * C^2 * (FixedMatch.bits N)^3 ∧
    ∀ (mode : FourierLayer.Mode) (x : Fin N → ZMod M) (i : Fin N),
      1/2 < (SharedNetwork.network (CyclicChart.chart M _ (base_le N M))
        mode (Balanced.halves (by omega : 2 ≤ N)) (bits N M 2) C
        (Equiv.refl _) (SharedRepeat.rule (bits N M 2) 2) x i).re ↔
        ∃ j k, x i + x j + x k = 0 := by
  have hg := FiniteGroups.cyclic hhi (hc.trans hlo.le) 2
  refine ⟨hg, hg.2.1.trans ?_, ?_⟩
  · calc
      _ ≤ 50000000 * C^2 * (6 * FixedMatch.bits N)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (precision hn hc hhi) 3)
      _ = _ := by ring
  · obtain ⟨s, _, hs⟩ := hg.2.2
    intro mode x i
    rw [((hs mode (Balanced.halves (by omega : 2 ≤ N)) x).2.2.2 i).2.2]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j 0, j 1, ?_⟩
      simpa [Fin.sum_univ_two, add_assoc] using hj
    · rintro ⟨j, k, hjk⟩
      refine ⟨![j, k], ?_⟩
      simpa [Fin.sum_univ_two, add_assoc] using hjk

/-- One threshold for every modulus in the interval, for each fixed C and δ.
There is no positional encoding supplied by a function of the symbol alone. -/
theorem subpower (C : ℕ) (hC : 2 ≤ C) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (M : ℕ) [NeZero M], N < M → M ≤ C*N →
      Good (N:=N) (CyclicChart.chart M _ (base_le N M)) C 2 (Equiv.refl _) ∧
      (resources N M C : ℝ) < (N : ℝ)^δ := by
  filter_upwards [OrderBudget.subpower hd, eventually_ge_atTop 3,
    eventually_ge_atTop C, eventually_ge_atTop (2^(6*C))] with N hg hn hc ht
  intro _ M _ hlo hhi
  have hbits : 6*C+1 ≤ FixedMatch.bits N :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) |>.mpr
      (show 2^(6*C) < 2*N by omega)).trans_le (le_max_right ..)
  have hb : base N (2*N) = FixedMatch.bits N := by
    unfold base FixedMatch.bits
    rw [show max (2*N) (N+3) = 2*N by omega]
  obtain ⟨good, costBound, _⟩ := linear_range hn hc hlo hhi
  refine ⟨good, lt_of_le_of_lt ?_ (hg (6*C) hbits)⟩
  have bound : resources N M C ≤ 200000000 * (bits N (2*N) (6*C))^3 := by
    refine costBound.trans ?_
    rw [bits, hb, mul_pow]
    have hc3 : C^2 ≤ C^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have ht3 : (6*C)^3 ≤ (6*C+1)^3 := Nat.pow_le_pow_left (by omega) _
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    nlinarith
  exact_mod_cast bound

#check LinearModuli.linear_range
#check LinearModuli.subpower
#print axioms FiniteGroups.cyclic
#print axioms LinearModuli.linear_range
#print axioms LinearModuli.subpower
end LinearModuli
end UnitLinearModuli
