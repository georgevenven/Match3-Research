import MobiusDivisors
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Rigidity for Approximate Grid Hits of a Fractional-Linear Curve

Formalizes the determinant perturbation and integer rigidity step of
`sprint/curvature.md` ("Integer rigidity of the hits"), linking directly to
`MobiusDivisors.hitMatrix4_det_eq` and `MobiusDivisors.card_le_two_mul_divisors_of_det_zero`.

Main results:
1. **Exact vanishing (`realHitMatrix_det_eq_zero_of_bilinear`,
   `realHitMatrix_det_eq_zero_of_mobius`, `realHitMatrix_det_eq_zero_of_affine_mobius`)**:
   the `4 × 4` determinant with rows `(1, j, y, j * y)` vanishes whenever the four
   points satisfy a nontrivial bilinear / fractional-linear relation over `ℝ`.
2. **Exact perturbation inequality (`abs_realHitMatrix_det_sub_le`)**:
   if `|j r| ≤ B`, `|y r| ≤ A`, `|z r| ≤ A`, and `|y r - z r| ≤ δ` for all `r : Fin 4`, then
   `|(realHitMatrix j z).det - (realHitMatrix j y).det| ≤ 48 * B ^ 2 * A * δ`.
3. **Integer rigidity (`hitMatrix_det_eq_zero_of_near_exact`,
   `hitMatrix4_det_eq_zero_of_near_exact`, `cramer_eq_of_near_exact`)**:
   if the exact real determinant vanishes and `48 * B ^ 2 * A * δ < 1` with integer `j, z`,
   then `|(hitMatrix j z).det| < 1` as a real number, hence the integer determinant vanishes
   and the Cramer fractional-linear relation from `MobiusDivisors.hitMatrix4_det_eq` holds
   exactly over `ℤ`.
4. **End-to-end divisor bound (`card_le_two_mul_divisors_of_near_mobius`)**:
   combines integer rigidity with `MobiusDivisors.card_le_two_mul_divisors_of_det_zero`.
-/

namespace NearMobius

/-! ### Real hit matrices and casting from `MobiusDivisors` -/

/-- Real row `(1, j, y, j * y)` of the bilinear fractional-linear matrix. -/
def realHitRow (j y : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => j
  | 2 => y
  | 3 => j * y

/-- The `4 × 4` real matrix with rows `(1, j r, y r, j r * y r)` for `r : Fin 4`. -/
def realHitMatrix (j y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r => realHitRow (j r) (y r)

/-- The `4 × 4` real matrix formed by four points `(j₀, y₀), ..., (j₃, y₃)`. -/
def realHitMatrix4 (j₀ y₀ j₁ y₁ j₂ y₂ j₃ y₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![realHitRow j₀ y₀, realHitRow j₁ y₁, realHitRow j₂ y₂, realHitRow j₃ y₃]

theorem realHitMatrix4_eq_realHitMatrix (j₀ y₀ j₁ y₁ j₂ y₂ j₃ y₃ : ℝ) :
    realHitMatrix4 j₀ y₀ j₁ y₁ j₂ y₂ j₃ y₃ =
      realHitMatrix ![j₀, j₁, j₂, j₃] ![y₀, y₁, y₂, y₃] := by
  ext r c
  fin_cases r <;> rfl

theorem map_hitMatrix_intCast (j z : Fin 4 → ℤ) :
    (MobiusDivisors.hitMatrix j z).map (Int.castRingHom ℝ) =
      realHitMatrix (fun r => (j r : ℝ)) (fun r => (z r : ℝ)) := by
  ext r c
  fin_cases c <;> simp [MobiusDivisors.hitMatrix, MobiusDivisors.hitRow,
    realHitMatrix, realHitRow]

theorem int_hitMatrix_det_cast (j z : Fin 4 → ℤ) :
    ((MobiusDivisors.hitMatrix j z).det : ℝ) =
      (realHitMatrix (fun r => (j r : ℝ)) (fun r => (z r : ℝ))).det := by
  rw [← map_hitMatrix_intCast j z]
  simpa using (Int.castRingHom ℝ).map_det (MobiusDivisors.hitMatrix j z)

theorem int_hitMatrix4_det_cast (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) :
    ((MobiusDivisors.hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃).det : ℝ) =
      (realHitMatrix4 (j₀ : ℝ) (z₀ : ℝ) (j₁ : ℝ) (z₁ : ℝ)
        (j₂ : ℝ) (z₂ : ℝ) (j₃ : ℝ) (z₃ : ℝ)).det := by
  rw [MobiusDivisors.hitMatrix4_eq_hitMatrix, realHitMatrix4_eq_realHitMatrix,
    int_hitMatrix_det_cast]
  congr 1
  ext r c
  fin_cases r <;> fin_cases c <;> simp [realHitMatrix, realHitRow]

/-! ### Exact determinant vanishing on fractional-linear curves over `ℝ` -/

/-- Any square matrix over `ℝ` with a nonzero right-kernel vector has determinant zero. -/
theorem det_eq_zero_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hv : v ≠ 0) (hMv : M.mulVec v = 0) :
    M.det = 0 := by
  have hsmul : M.det • v = 0 := by
    calc
      M.det • v = (M.det • (1 : Matrix n n ℝ)).mulVec v := by
        simp [Matrix.smul_mulVec]
      _ = (M.adjugate * M).mulVec v := by
        rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVec v) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [hMv, Matrix.mulVec_zero]
  have ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hall
    apply hv
    ext k
    by_contra hvk
    exact hall ⟨k, hvk⟩
  have hk0 : M.det * v k = 0 := by
    simpa using congrFun hsmul k
  exact (mul_eq_zero.mp hk0).resolve_right hk

/-- Four real points satisfying a nontrivial bilinear relation `(c * j + d) * y = a * j + b`
have vanishing `realHitMatrix` determinant. -/
theorem realHitMatrix_det_eq_zero_of_bilinear {a b c d : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (j y : Fin 4 → ℝ) (h : ∀ r : Fin 4, (c * j r + d) * y r = a * j r + b) :
    (realHitMatrix j y).det = 0 := by
  let v : Fin 4 → ℝ := ![-b, -a, d, c]
  have hv : v ≠ 0 := by
    intro h0
    have h0' : -b = 0 := by simpa [v] using congrFun h0 0
    have h1' : -a = 0 := by simpa [v] using congrFun h0 1
    have h2' : d = 0 := by simpa [v] using congrFun h0 2
    have h3' : c = 0 := by simpa [v] using congrFun h0 3
    rcases hne with ha | hb | hc | hd
    · exact ha (neg_eq_zero.mp h1')
    · exact hb (neg_eq_zero.mp h0')
    · exact hc h3'
    · exact hd h2'
  have hMv : (realHitMatrix j y).mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, realHitMatrix, realHitRow, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
    linarith [h r]
  exact det_eq_zero_of_mulVec_eq_zero hv hMv

/-- Four real points on a rational fractional-linear curve `y = (p₀ + p₁ * j) / (q₀ + q₁ * j)`
have vanishing `realHitMatrix` determinant. -/
theorem realHitMatrix_det_eq_zero_of_mobius {p₀ p₁ q₀ q₁ : ℝ}
    (j y : Fin 4 → ℝ) (hq : ∀ r : Fin 4, q₀ + q₁ * j r ≠ 0)
    (hy : ∀ r : Fin 4, y r = (p₀ + p₁ * j r) / (q₀ + q₁ * j r)) :
    (realHitMatrix j y).det = 0 := by
  have hne : p₁ ≠ 0 ∨ p₀ ≠ 0 ∨ q₁ ≠ 0 ∨ q₀ ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨_, _, hq₁, hq₀⟩
    exact hq 0 (by simp [hq₀, hq₁])
  refine realHitMatrix_det_eq_zero_of_bilinear (a := p₁) (b := p₀) (c := q₁) (d := q₀) hne j y ?_
  intro r
  rw [hy r]
  have hqr : q₀ + q₁ * j r ≠ 0 := hq r
  calc
    (q₁ * j r + q₀) * ((p₀ + p₁ * j r) / (q₀ + q₁ * j r))
        = (q₀ + q₁ * j r) * ((p₀ + p₁ * j r) / (q₀ + q₁ * j r)) := by ring
    _ = p₀ + p₁ * j r := mul_div_cancel₀ _ hqr
    _ = p₁ * j r + p₀ := by ring

/-- Four real points obtained by affine rescaling `y = ((P₀ + P₁ * j) / (Z₀ + Z₁ * j) - a₀) / ε`
of a fractional-linear curve have vanishing `realHitMatrix` determinant. -/
theorem realHitMatrix_det_eq_zero_of_affine_mobius {P₀ P₁ Z₀ Z₁ a₀ ε : ℝ} (hε : ε ≠ 0)
    (j y : Fin 4 → ℝ) (hZ : ∀ r : Fin 4, Z₀ + Z₁ * j r ≠ 0)
    (hy : ∀ r : Fin 4, y r = ((P₀ + P₁ * j r) / (Z₀ + Z₁ * j r) - a₀) / ε) :
    (realHitMatrix j y).det = 0 := by
  refine realHitMatrix_det_eq_zero_of_mobius
    (p₀ := P₀ - a₀ * Z₀) (p₁ := P₁ - a₀ * Z₁) (q₀ := ε * Z₀) (q₁ := ε * Z₁) j y ?_ ?_
  · intro r
    have hmul : ε * Z₀ + ε * Z₁ * j r = ε * (Z₀ + Z₁ * j r) := by ring
    rw [hmul]
    exact mul_ne_zero hε (hZ r)
  · intro r
    rw [hy r]
    have hZr : Z₀ + Z₁ * j r ≠ 0 := hZ r
    have hden : ε * Z₀ + ε * Z₁ * j r ≠ 0 := by
      have hmul : ε * Z₀ + ε * Z₁ * j r = ε * (Z₀ + Z₁ * j r) := by ring
      rw [hmul]
      exact mul_ne_zero hε hZr
    rw [div_sub' hZr, div_div, div_eq_div_iff (mul_ne_zero hZr hε) hden]
    ring

/-! ### Exact `24`-term Leibniz perturbation inequality -/

/-- Explicit `24`-term Leibniz expansion of `det [1, j, y, j * y]`. -/
theorem realHitMatrix_det_eq_sum (j y : Fin 4 → ℝ) :
    (realHitMatrix j y).det =
      ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (j (σ 1) * j (σ 3) * (y (σ 2) * y (σ 3))) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
  simp only [realHitMatrix, realHitRow]
  ring

/-- Difference of two `realHitMatrix` determinants with shared abscissas `j`. -/
theorem realHitMatrix_det_sub_eq_sum (j y z : Fin 4 → ℝ) :
    (realHitMatrix j z).det - (realHitMatrix j y).det =
      ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (j (σ 1) * j (σ 3) * (z (σ 2) * z (σ 3) - y (σ 2) * y (σ 3))) := by
  rw [realHitMatrix_det_eq_sum j z, realHitMatrix_det_eq_sum j y, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _
  ring

private lemma abs_sign_cast (σ : Equiv.Perm (Fin 4)) :
    |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A δ : ℝ}
    (ha₁ : |a₁| ≤ A) (hb₂ : |b₂| ≤ A)
    (h₁ : |a₁ - b₁| ≤ δ) (h₂ : |a₂ - b₂| ≤ δ) :
    |b₁ * b₂ - a₁ * a₂| ≤ 2 * A * δ := by
  have hA : 0 ≤ A := le_trans (abs_nonneg a₁) ha₁
  have hδ : 0 ≤ δ := le_trans (abs_nonneg (a₁ - b₁)) h₁
  have hsplit : b₁ * b₂ - a₁ * a₂ = (b₁ - a₁) * b₂ + a₁ * (b₂ - a₂) := by ring
  rw [hsplit]
  calc
    |(b₁ - a₁) * b₂ + a₁ * (b₂ - a₂)|
        ≤ |(b₁ - a₁) * b₂| + |a₁ * (b₂ - a₂)| := abs_add_le _ _
    _ = |b₁ - a₁| * |b₂| + |a₁| * |b₂ - a₂| := by rw [abs_mul, abs_mul]
    _ = |a₁ - b₁| * |b₂| + |a₁| * |a₂ - b₂| := by rw [abs_sub_comm b₁ a₁, abs_sub_comm b₂ a₂]
    _ ≤ δ * A + A * δ := by
      gcongr
    _ = 2 * A * δ := by ring

/-- Exact polynomial perturbation inequality for four rows `(1, j, y, j * y)` vs `(1, j, z, j * z)`:
if `|j r| ≤ B`, `|y r| ≤ A`, `|z r| ≤ A`, and `|y r - z r| ≤ δ` for all `r : Fin 4`, then
`|(realHitMatrix j z).det - (realHitMatrix j y).det| ≤ 48 * B ^ 2 * A * δ`. -/
theorem abs_realHitMatrix_det_sub_le (j y z : Fin 4 → ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |j r| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |z r| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - z r| ≤ δ) :
    |(realHitMatrix j z).det - (realHitMatrix j y).det| ≤ 48 * B ^ 2 * A * δ := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (j 0)) (hj 0)
  have hA : 0 ≤ A := le_trans (abs_nonneg (y 0)) (hy 0)
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg (y 0 - z 0)) (hδ 0)
  rw [realHitMatrix_det_sub_eq_sum]
  calc
    |∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (j (σ 1) * j (σ 3) * (z (σ 2) * z (σ 3) - y (σ 2) * y (σ 3)))|
        ≤ ∑ σ : Equiv.Perm (Fin 4),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (j (σ 1) * j (σ 3) * (z (σ 2) * z (σ 3) - y (σ 2) * y (σ 3)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (B ^ 2 * (2 * A * δ)) := by
      refine Finset.sum_le_sum ?_
      intro σ _
      rw [abs_mul, abs_sign_cast, one_mul, abs_mul, abs_mul]
      have hjj : |j (σ 1)| * |j (σ 3)| ≤ B ^ 2 := by
        calc
          |j (σ 1)| * |j (σ 3)| ≤ B * B :=
            mul_le_mul (hj (σ 1)) (hj (σ 3)) (abs_nonneg _) hB
          _ = B ^ 2 := (sq B).symm
      have hyz : |z (σ 2) * z (σ 3) - y (σ 2) * y (σ 3)| ≤ 2 * A * δ :=
        abs_mul_sub_mul_le (hy (σ 2)) (hz (σ 3)) (hδ (σ 2)) (hδ (σ 3))
      exact mul_le_mul hjj hyz (abs_nonneg _) (sq_nonneg B)
    _ = ((Finset.univ : Finset (Equiv.Perm (Fin 4))).card : ℝ) * (B ^ 2 * (2 * A * δ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = 48 * B ^ 2 * A * δ := by
      have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rfl
      rw [hcard]
      norm_num
      ring

/-- Perturbation bound when the exact determinant `(realHitMatrix j y).det` vanishes. -/
theorem abs_realHitMatrix_det_le_of_det_eq_zero (j y z : Fin 4 → ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |j r| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |z r| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - z r| ≤ δ)
    (hdet0 : (realHitMatrix j y).det = 0) :
    |(realHitMatrix j z).det| ≤ 48 * B ^ 2 * A * δ := by
  have h := abs_realHitMatrix_det_sub_le j y z hj hy hz hδ
  simpa [hdet0] using h

/-- Strict `< 1` determinant bound when the exact determinant vanishes and
`48 * B ^ 2 * A * δ < 1`. -/
theorem abs_realHitMatrix_det_lt_one_of_det_eq_zero (j y z : Fin 4 → ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |j r| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |z r| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - z r| ≤ δ)
    (hdet0 : (realHitMatrix j y).det = 0)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    |(realHitMatrix j z).det| < 1 :=
  lt_of_le_of_lt (abs_realHitMatrix_det_le_of_det_eq_zero j y z hj hy hz hδ hdet0) hsmall

/-! ### Integer rigidity and connection to `MobiusDivisors` -/

/-- Any integer whose real absolute value is strictly less than `1` is zero. -/
theorem int_eq_zero_of_abs_cast_lt_one {n : ℤ} (h : |(n : ℝ)| < 1) : n = 0 := by
  have h1 : ((|n| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    simpa [Int.cast_abs] using h
  have h2 : |n| < 1 := Int.cast_lt.mp h1
  have h3 := abs_lt.mp h2
  linarith

/-- Integer determinant vanishing for 4 approximate grid hits whenever the exact real
determinant vanishes and `48 * B ^ 2 * A * δ < 1`. -/
theorem hitMatrix_det_eq_zero_of_near_exact (j z : Fin 4 → ℤ) (y : Fin 4 → ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |(z r : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - (z r : ℝ)| ≤ δ)
    (hdet0 : (realHitMatrix (fun r => (j r : ℝ)) y).det = 0)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix j z).det = 0 := by
  apply int_eq_zero_of_abs_cast_lt_one
  rw [int_hitMatrix_det_cast]
  exact abs_realHitMatrix_det_lt_one_of_det_eq_zero
    (fun r => (j r : ℝ)) y (fun r => (z r : ℝ)) hj hy hz hδ hdet0 hsmall

/-- Integer determinant vanishing for 4 approximate grid hits of a real bilinear curve. -/
theorem hitMatrix_det_eq_zero_of_near_bilinear {a b c d : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (j z : Fin 4 → ℤ) (y : Fin 4 → ℝ) {B A δ : ℝ}
    (hrel : ∀ r : Fin 4, (c * (j r : ℝ) + d) * y r = a * (j r : ℝ) + b)
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |(z r : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - (z r : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix j z).det = 0 :=
  hitMatrix_det_eq_zero_of_near_exact j z y hj hy hz hδ
    (realHitMatrix_det_eq_zero_of_bilinear hne (fun r => (j r : ℝ)) y hrel) hsmall

/-- Integer determinant vanishing for 4 approximate grid hits of a rational fractional-linear
curve `y = (p₀ + p₁ * j) / (q₀ + q₁ * j)`. -/
theorem hitMatrix_det_eq_zero_of_near_mobius {p₀ p₁ q₀ q₁ : ℝ}
    (j z : Fin 4 → ℤ) (y : Fin 4 → ℝ) {B A δ : ℝ}
    (hq : ∀ r : Fin 4, q₀ + q₁ * (j r : ℝ) ≠ 0)
    (hcurve : ∀ r : Fin 4, y r = (p₀ + p₁ * (j r : ℝ)) / (q₀ + q₁ * (j r : ℝ)))
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |(z r : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - (z r : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix j z).det = 0 :=
  hitMatrix_det_eq_zero_of_near_exact j z y hj hy hz hδ
    (realHitMatrix_det_eq_zero_of_mobius (fun r => (j r : ℝ)) y hq hcurve) hsmall

/-- Integer determinant vanishing for 4 approximate grid hits of an affine-rescaled
fractional-linear curve `y = ((P₀ + P₁ * j) / (Z₀ + Z₁ * j) - a₀) / ε`. -/
theorem hitMatrix_det_eq_zero_of_near_affine_mobius {P₀ P₁ Z₀ Z₁ a₀ ε : ℝ} (hε : ε ≠ 0)
    (j z : Fin 4 → ℤ) (y : Fin 4 → ℝ) {B A δ : ℝ}
    (hZ : ∀ r : Fin 4, Z₀ + Z₁ * (j r : ℝ) ≠ 0)
    (hcurve : ∀ r : Fin 4, y r = ((P₀ + P₁ * (j r : ℝ)) / (Z₀ + Z₁ * (j r : ℝ)) - a₀) / ε)
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |(z r : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - (z r : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix j z).det = 0 :=
  hitMatrix_det_eq_zero_of_near_exact j z y hj hy hz hδ
    (realHitMatrix_det_eq_zero_of_affine_mobius hε (fun r => (j r : ℝ)) y hZ hcurve) hsmall

/-! ### Explicit link to `MobiusDivisors.hitMatrix4_det_eq` and divisor bounds -/

/-- Quantitative Cramer residual bound obtained by combining `abs_realHitMatrix_det_le_of_det_eq_zero`
with `MobiusDivisors.hitMatrix4_det_eq`. -/
theorem abs_cramer_residual_le_of_near_exact
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hdet0 : (realHitMatrix4 (j₀ : ℝ) y₀ (j₁ : ℝ) y₁ (j₂ : ℝ) y₂ (j₃ : ℝ) y₃).det = 0) :
    |(((MobiusDivisors.cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
          MobiusDivisors.cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₃ -
        (MobiusDivisors.cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
          MobiusDivisors.cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) : ℤ) : ℝ)| ≤ 48 * B ^ 2 * A * δ := by
  rw [← MobiusDivisors.hitMatrix4_det_eq j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃,
    MobiusDivisors.hitMatrix4_eq_hitMatrix, int_hitMatrix_det_cast]
  have hdet0' :
      (realHitMatrix (fun r => ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)) ![y₀, y₁, y₂, y₃]).det = 0 := by
    rw [realHitMatrix4_eq_realHitMatrix] at hdet0
    convert hdet0 using 2
    ext r c
    fin_cases r <;> fin_cases c <;> simp [realHitMatrix, realHitRow]
  exact abs_realHitMatrix_det_le_of_det_eq_zero
    (fun r => ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ))
    ![y₀, y₁, y₂, y₃]
    (fun r => ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ))
    hj hy hz hδ hdet0'

/-- Vanishing of `MobiusDivisors.hitMatrix4` for four approximate integer grid hits
when the exact real determinant vanishes and `48 * B ^ 2 * A * δ < 1`. -/
theorem hitMatrix4_det_eq_zero_of_near_exact
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hdet0 : (realHitMatrix4 (j₀ : ℝ) y₀ (j₁ : ℝ) y₁ (j₂ : ℝ) y₂ (j₃ : ℝ) y₃).det = 0)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃).det = 0 := by
  apply int_eq_zero_of_abs_cast_lt_one
  rw [MobiusDivisors.hitMatrix4_det_eq]
  exact lt_of_le_of_lt
    (abs_cramer_residual_le_of_near_exact j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ y₀ y₁ y₂ y₃ hj hy hz hδ hdet0)
    hsmall

/-- Exact integer Cramer fractional-linear relation for four approximate grid hits,
via `MobiusDivisors.hitMatrix4_det_eq`. -/
theorem cramer_eq_of_near_exact
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hdet0 : (realHitMatrix4 (j₀ : ℝ) y₀ (j₁ : ℝ) y₁ (j₂ : ℝ) y₂ (j₃ : ℝ) y₃).det = 0)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
        MobiusDivisors.cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₃ =
      MobiusDivisors.cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
        MobiusDivisors.cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ := by
  have hdet := hitMatrix4_det_eq_zero_of_near_exact j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ y₀ y₁ y₂ y₃
    hj hy hz hδ hdet0 hsmall
  rw [MobiusDivisors.hitMatrix4_det_eq, sub_eq_zero] at hdet
  exact hdet

/-- Vanishing of `MobiusDivisors.hitMatrix4` for four approximate integer grid hits on a
real fractional-linear curve `y = (p₀ + p₁ * j) / (q₀ + q₁ * j)`. -/
theorem hitMatrix4_det_eq_zero_of_near_mobius {p₀ p₁ q₀ q₁ : ℝ}
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hq : ∀ r : Fin 4, q₀ + q₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ) ≠ 0)
    (hcurve : ∀ r : Fin 4,
      ![y₀, y₁, y₂, y₃] r =
        (p₀ + p₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)) /
          (q₀ + q₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)))
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃).det = 0 := by
  rw [MobiusDivisors.hitMatrix4_eq_hitMatrix]
  exact hitMatrix_det_eq_zero_of_near_mobius
    ![j₀, j₁, j₂, j₃] ![z₀, z₁, z₂, z₃] ![y₀, y₁, y₂, y₃]
    hq hcurve hj hy hz hδ hsmall

/-- Exact integer Cramer fractional-linear relation for four approximate grid hits on a
real fractional-linear curve `y = (p₀ + p₁ * j) / (q₀ + q₁ * j)`. -/
theorem cramer_eq_of_near_mobius {p₀ p₁ q₀ q₁ : ℝ}
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hq : ∀ r : Fin 4, q₀ + q₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ) ≠ 0)
    (hcurve : ∀ r : Fin 4,
      ![y₀, y₁, y₂, y₃] r =
        (p₀ + p₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)) /
          (q₀ + q₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)))
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
        MobiusDivisors.cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₃ =
      MobiusDivisors.cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
        MobiusDivisors.cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ := by
  have hdet := hitMatrix4_det_eq_zero_of_near_mobius
    j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ y₀ y₁ y₂ y₃ hq hcurve hj hy hz hδ hsmall
  rw [MobiusDivisors.hitMatrix4_det_eq, sub_eq_zero] at hdet
  exact hdet

/-- End-to-end finite hit bound for approximate grid hits of a real fractional-linear curve:
under uniform bounds `|j| ≤ B`, `|y j|, |z j| ≤ A`, `|y j - z j| ≤ δ` with `48 * B ^ 2 * A * δ < 1`,
any set `S` of approximate hits containing three non-collinear anchor hits with distinct abscissas
and distinct ordinates satisfies the `MobiusDivisors` divisor bound. -/
theorem card_le_two_mul_divisors_of_near_mobius {p₀ p₁ q₀ q₁ B A δ : ℝ}
    (S : Finset ℤ) (z : ℤ → ℤ) (y : ℤ → ℝ)
    (hq : ∀ j ∈ S, q₀ + q₁ * (j : ℝ) ≠ 0)
    (hcurve : ∀ j ∈ S, y j = (p₀ + p₁ * (j : ℝ)) / (q₀ + q₁ * (j : ℝ)))
    (hj : ∀ j ∈ S, |(j : ℝ)| ≤ B)
    (hy : ∀ j ∈ S, |y j| ≤ A)
    (hz : ∀ j ∈ S, |(z j : ℝ)| ≤ A)
    (hδ : ∀ j ∈ S, |y j - (z j : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1)
    {j₀ j₁ j₂ : ℤ} (h0 : j₀ ∈ S) (h1 : j₁ ∈ S) (h2 : j₂ ∈ S)
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂)
    (hnc : (j₁ - j₀) * (z j₂ - z j₀) ≠ (j₂ - j₀) * (z j₁ - z j₀)) :
    S.card ≤ 2 * (Nat.divisors
      ((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) *
        (z j₁ - z j₀) * (z j₂ - z j₀) * (z j₂ - z j₁)).natAbs).card := by
  refine MobiusDivisors.card_le_two_mul_divisors_of_det_zero S z
    hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂ hnc ?_
  intro j hjS
  refine hitMatrix4_det_eq_zero_of_near_mobius (p₀ := p₀) (p₁ := p₁) (q₀ := q₀) (q₁ := q₁)
    j₀ (z j₀) j₁ (z j₁) j₂ (z j₂) j (z j) (y j₀) (y j₁) (y j₂) (y j)
    ?_ ?_ ?_ ?_ ?_ ?_ hsmall
  · intro r; fin_cases r <;> simp [hq j₀ h0, hq j₁ h1, hq j₂ h2, hq j hjS]
  · intro r; fin_cases r <;> simp [hcurve j₀ h0, hcurve j₁ h1, hcurve j₂ h2, hcurve j hjS]
  · intro r; fin_cases r <;> simp [hj j₀ h0, hj j₁ h1, hj j₂ h2, hj j hjS]
  · intro r; fin_cases r <;> simp [hy j₀ h0, hy j₁ h1, hy j₂ h2, hy j hjS]
  · intro r; fin_cases r <;> simp [hz j₀ h0, hz j₁ h1, hz j₂ h2, hz j hjS]
  · intro r; fin_cases r <;> simp [hδ j₀ h0, hδ j₁ h1, hδ j₂ h2, hδ j hjS]

/-- End-to-end finite hit bound for approximate grid hits of an affine-rescaled
fractional-linear curve `y j = ((P₀ + P₁ * j) / (Z₀ + Z₁ * j) - a₀) / ε`, matching
`sprint/curvature.md` directly. -/
theorem card_le_two_mul_divisors_of_near_affine_mobius {P₀ P₁ Z₀ Z₁ a₀ ε B A δ : ℝ}
    (hε : ε ≠ 0) (S : Finset ℤ) (z : ℤ → ℤ) (y : ℤ → ℝ)
    (hZ : ∀ j ∈ S, Z₀ + Z₁ * (j : ℝ) ≠ 0)
    (hcurve : ∀ j ∈ S, y j = ((P₀ + P₁ * (j : ℝ)) / (Z₀ + Z₁ * (j : ℝ)) - a₀) / ε)
    (hj : ∀ j ∈ S, |(j : ℝ)| ≤ B)
    (hy : ∀ j ∈ S, |y j| ≤ A)
    (hz : ∀ j ∈ S, |(z j : ℝ)| ≤ A)
    (hδ : ∀ j ∈ S, |y j - (z j : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1)
    {j₀ j₁ j₂ : ℤ} (h0 : j₀ ∈ S) (h1 : j₁ ∈ S) (h2 : j₂ ∈ S)
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂)
    (hnc : (j₁ - j₀) * (z j₂ - z j₀) ≠ (j₂ - j₀) * (z j₁ - z j₀)) :
    S.card ≤ 2 * (Nat.divisors
      ((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) *
        (z j₁ - z j₀) * (z j₂ - z j₀) * (z j₂ - z j₁)).natAbs).card := by
  refine MobiusDivisors.card_le_two_mul_divisors_of_det_zero S z
    hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂ hnc ?_
  intro j hjS
  rw [MobiusDivisors.hitMatrix4_eq_hitMatrix]
  refine hitMatrix_det_eq_zero_of_near_affine_mobius
    (P₀ := P₀) (P₁ := P₁) (Z₀ := Z₀) (Z₁ := Z₁) (a₀ := a₀) hε
    ![j₀, j₁, j₂, j] ![z j₀, z j₁, z j₂, z j] ![y j₀, y j₁, y j₂, y j]
    ?_ ?_ ?_ ?_ ?_ ?_ hsmall
  · intro r; fin_cases r <;> simp [hZ j₀ h0, hZ j₁ h1, hZ j₂ h2, hZ j hjS]
  · intro r; fin_cases r <;> simp [hcurve j₀ h0, hcurve j₁ h1, hcurve j₂ h2, hcurve j hjS]
  · intro r; fin_cases r <;> simp [hj j₀ h0, hj j₁ h1, hj j₂ h2, hj j hjS]
  · intro r; fin_cases r <;> simp [hy j₀ h0, hy j₁ h1, hy j₂ h2, hy j hjS]
  · intro r; fin_cases r <;> simp [hz j₀ h0, hz j₁ h1, hz j₂ h2, hz j hjS]
  · intro r; fin_cases r <;> simp [hδ j₀ h0, hδ j₁ h1, hδ j₂ h2, hδ j hjS]

end NearMobius
