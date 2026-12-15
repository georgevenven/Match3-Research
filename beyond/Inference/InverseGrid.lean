import NearMobius

/-!
# Invert the Possible Cut: Quantitative Noncollinearity and Inverse-Grid Divisor Bound

Formalizes the "Invert the possible cut" lemma in `README.md`,
combining:
1. **Direction selection** for the two variable reference slots `c₀ (v₀ - k) + c₁ w (v₁ - k)`
   (`0 < w ≤ 1`) along directions `(1, 0)` and `(1, 1)`, guaranteeing slope at least `A_k / 2`
   and bilinear form `F_k(j) = a₀ + a₁ k + j (b₀ - b₁ k)` with `1 ≤ b₁ ≤ 2`.
2. **Inversion `j = J(k)` and coordinate uniqueness**: small residual bounds yield
   `|j - J(k)| ≤ λ`, uniqueness of integer `j` for fixed `k` (when `2 λ < 1`), and uniqueness
   of integer `k` for fixed `j` (when the normalized denominator `|a₁ - j b₁|` exceeds twice the
   residual).
3. **Lagrange interpolation and quantitative noncollinearity**: exact three-point quadratic
   divided-difference bound (`|c₂| ≤ 2 ρ ≤ 3 ρ`) and exact algebraic collinearity-defect
   identity for `F_k(j)`, proving that any three hits with distinct `k` and distinct `j` are
   noncollinear whenever `2 K ρ < |b₁|` (in particular `6 U² λ < 1` for `k ∈ [0, U]`, `|b₁| ≥ 1`,
   `ρ = 2 U λ`).
4. **Column-replacement determinant rigidity**: replacing column 3 of `[1, k, j, k * j]` by
   `F_k(j)` multiplies the determinant by `-b₁` and bounds it by `24 U B ρ` (`48 U² B λ`),
   forcing `(MobiusDivisors.hitMatrix k j).det = 0`.
5. **Signed divisor bound applied to the inverse curve `j = J(k)`**: combines quantitative
   noncollinearity and coordinate uniqueness with `NearMobius.card_le_two_mul_divisors_of_near_mobius`
   (and also with `MobiusDivisors.card_le_two_mul_divisors_of_det_zero` via the sharper
   `48 U² B λ < 1` column-replacement bound), including polynomial bounds on the Cramer
   coefficients and nonzero discriminant `D = c f - e d`.
-/

namespace InverseGrid

/-! ### 1. Direction selection and two-reference line form -/

/-- The two integer line directions `(1, 0)` and `(1, 1)` in the `(c₀, c₁)` count plane. -/
inductive LineDir
  | horiz
  | diag
  deriving DecidableEq, Repr

/-- Signed slope along a chosen direction for two slot contributions `u = v₀ - k` and
`v = w (v₁ - k)`. -/
def dirSlope : LineDir → ℝ → ℝ → ℝ
  | .horiz, u, _ => u
  | .diag, u, v => u + v

/-- Elementary slope-selection inequality: `max |u| |v| ≤ 2 * max |u| |u + v|`. -/
theorem max_abs_le_two_mul_max_dirSlope (u v : ℝ) :
    max |u| |v| ≤ 2 * max |u| |u + v| := by
  have hu : |u| ≤ 2 * max |u| |u + v| := by
    have h1 : |u| ≤ max |u| |u + v| := le_max_left _ _
    have h2 : 0 ≤ max |u| |u + v| := le_trans (abs_nonneg u) h1
    linarith
  have hv : |v| ≤ 2 * max |u| |u + v| := by
    have htri : |v| ≤ |u + v| + |u| := by
      have hsplit : v = (u + v) + (-u) := by ring
      calc
        |v| = |(u + v) + (-u)| := congrArg abs hsplit
        _ ≤ |u + v| + |-u| := abs_add_le _ _
        _ = |u + v| + |u| := by rw [abs_neg]
    have h1 : |u| ≤ max |u| |u + v| := le_max_left _ _
    have h2 : |u + v| ≤ max |u| |u + v| := le_max_right _ _
    linarith
  exact max_le hu hv

/-- For every pair `(u, v)`, at least one of the two directions `(1, 0)` or `(1, 1)` has
slope magnitude at least `max |u| |v| / 2`. -/
theorem exists_dir_slope_ge_half (u v : ℝ) :
    ∃ d : LineDir, max |u| |v| / 2 ≤ |dirSlope d u v| := by
  have hmax := max_abs_le_two_mul_max_dirSlope u v
  rcases le_total |u| |u + v| with h | h
  · refine ⟨.diag, ?_⟩
    rw [max_eq_right h] at hmax
    simp only [dirSlope]
    linarith
  · refine ⟨.horiz, ?_⟩
    rw [max_eq_left h] at hmax
    simp only [dirSlope]
    linarith

/-- Canonical direction assignment choosing the direction with larger slope magnitude. -/
noncomputable def chooseDir (u v : ℝ) : LineDir :=
  if |u + v| ≤ |u| then .horiz else .diag

/-- The canonically assigned direction always achieves slope magnitude at least `A / 2`,
where `A = max |u| |v|`. -/
theorem abs_dirSlope_chooseDir_ge_half (u v : ℝ) :
    max |u| |v| / 2 ≤ |dirSlope (chooseDir u v) u v| := by
  have hmax := max_abs_le_two_mul_max_dirSlope u v
  unfold chooseDir
  split_ifs with h
  · rw [max_eq_left h] at hmax
    simp only [dirSlope]
    linarith
  · push_neg at h
    rw [max_eq_right (le_of_lt h)] at hmax
    simp only [dirSlope]
    linarith

/-- Whenever `A = max |u| |v| > 0`, the canonically assigned direction has nonzero slope. -/
theorem dirSlope_chooseDir_ne_zero {u v : ℝ} (hA : 0 < max |u| |v|) :
    dirSlope (chooseDir u v) u v ≠ 0 := by
  intro h0
  have hge := abs_dirSlope_chooseDir_ge_half u v
  rw [h0, abs_zero] at hge
  linarith

/-- Bilinear cut test `F_k(j) = a₀ + a₁ k + j (b₀ - b₁ k)` along an integer line. -/
def evalF (a₀ a₁ b₀ b₁ k j : ℝ) : ℝ :=
  a₀ + a₁ * k + j * (b₀ - b₁ * k)

/-- Step vector `(d₀, d₁)` of a line direction. -/
def dirStepC0 : LineDir → ℝ
  | .horiz => 1
  | .diag => 1

def dirStepC1 : LineDir → ℝ
  | .horiz => 0
  | .diag => 1

/-- Rescaled signed numerator `F_k` with fixed background `P_rest - Z_rest * k` and two
variable reference slots moving along line `(c₀Base + d₀ * j, c₁Base + d₁ * j)`. -/
def twoRefLineEval (d : LineDir) (P_rest Z_rest c₀Base c₁Base v₀ v₁ w k j : ℝ) : ℝ :=
  (P_rest - Z_rest * k) +
    (c₀Base + dirStepC0 d * j) * (v₀ - k) +
    (c₁Base + dirStepC1 d * j) * w * (v₁ - k)

/-- Coefficients `(a₀, a₁, b₀, b₁)` of `twoRefLineEval` along direction `d`. -/
def lineA0 (P_rest c₀Base c₁Base v₀ v₁ w : ℝ) : ℝ :=
  P_rest + c₀Base * v₀ + c₁Base * w * v₁

def lineA1 (Z_rest c₀Base c₁Base w : ℝ) : ℝ :=
  -(Z_rest + c₀Base + c₁Base * w)

def lineB0 (d : LineDir) (v₀ v₁ w : ℝ) : ℝ :=
  dirStepC0 d * v₀ + dirStepC1 d * w * v₁

def lineB1 (d : LineDir) (w : ℝ) : ℝ :=
  dirStepC0 d + dirStepC1 d * w

/-- Along either direction `(1, 0)` or `(1, 1)`, the two-reference signed test has the exact
form `evalF a₀ a₁ b₀ b₁ k j = a₀ + a₁ k + j (b₀ - b₁ k)`. -/
theorem twoRefLineEval_eq_evalF (d : LineDir) (P_rest Z_rest c₀Base c₁Base v₀ v₁ w k j : ℝ) :
    twoRefLineEval d P_rest Z_rest c₀Base c₁Base v₀ v₁ w k j =
      evalF (lineA0 P_rest c₀Base c₁Base v₀ v₁ w)
            (lineA1 Z_rest c₀Base c₁Base w)
            (lineB0 d v₀ v₁ w)
            (lineB1 d w) k j := by
  cases d <;>
    simp [twoRefLineEval, evalF, lineA0, lineA1, lineB0, lineB1, dirStepC0, dirStepC1] <;>
    ring

/-- The coefficient `b₀ - b₁ k` of `j` along direction `d` is precisely `dirSlope d (v₀ - k) (w * (v₁ - k))`. -/
theorem line_slope_eq_dirSlope (d : LineDir) (v₀ v₁ w k : ℝ) :
    lineB0 d v₀ v₁ w - lineB1 d w * k = dirSlope d (v₀ - k) (w * (v₁ - k)) := by
  cases d
  · simp [lineB0, lineB1, dirStepC0, dirStepC1, dirSlope]
  · simp [lineB0, lineB1, dirStepC0, dirStepC1, dirSlope]
    ring

/-- For `0 < w ≤ 1`, the slope-in-`k` coefficient `b₁` lies in `[1, 2]` (hence `1 ≤ |b₁|`). -/
theorem lineB1_bounds (d : LineDir) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    1 ≤ lineB1 d w ∧ lineB1 d w ≤ 2 := by
  cases d
  · simp [lineB1, dirStepC0, dirStepC1]
  · simp [lineB1, dirStepC0, dirStepC1]
    constructor <;> linarith

/-- Upper bound `|b₀ - b₁ k| ≤ 2 U` whenever `|v₀ - k| ≤ U`, `|v₁ - k| ≤ U`, and `0 ≤ w ≤ 1`. -/
theorem abs_line_slope_le_two_mul (d : LineDir) {v₀ v₁ w k U : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hv₀ : |v₀ - k| ≤ U) (hv₁ : |v₁ - k| ≤ U) :
    |lineB0 d v₀ v₁ w - lineB1 d w * k| ≤ 2 * U := by
  rw [line_slope_eq_dirSlope]
  have hU : 0 ≤ U := le_trans (abs_nonneg _) hv₀
  cases d
  · simp only [dirSlope]
    linarith
  · simp only [dirSlope]
    calc
      |(v₀ - k) + w * (v₁ - k)| ≤ |v₀ - k| + |w * (v₁ - k)| := abs_add_le _ _
      _ = |v₀ - k| + |w| * |v₁ - k| := by rw [abs_mul]
      _ = |v₀ - k| + w * |v₁ - k| := by rw [abs_of_nonneg hw0]
      _ ≤ U + 1 * U := by
        have hmul : w * |v₁ - k| ≤ 1 * U :=
          mul_le_mul hw1 hv₁ (abs_nonneg _) zero_le_one
        linarith
      _ = 2 * U := by ring

/-- The negative `k`-slope `-(a₁ - j b₁)` equals the total rescaled denominator at step `j`,
which is at least `1` whenever at least one copy of the first reference is present. -/
theorem neg_k_slope_ge_one (d : LineDir) {Z_rest c₀Base c₁Base w j : ℝ}
    (hZ : 0 ≤ Z_rest) (hc₀ : 1 ≤ c₀Base + dirStepC0 d * j)
    (hc₁ : 0 ≤ c₁Base + dirStepC1 d * j) (hw : 0 ≤ w) :
    1 ≤ -(lineA1 Z_rest c₀Base c₁Base w - j * lineB1 d w) := by
  have hterm : 0 ≤ (c₁Base + dirStepC1 d * j) * w := mul_nonneg hc₁ hw
  cases d <;> simp [lineA1, lineB1, dirStepC0, dirStepC1] at hc₀ hc₁ hterm ⊢ <;> linarith

/-! ### 2. Inversion `j = J(k)` and coordinate uniqueness -/

/-- Exact inverse curve `J(k) = -(a₀ + a₁ k) / (b₀ - b₁ k)` solving `F_k(J(k)) = 0`. -/
noncomputable def invJ (a₀ a₁ b₀ b₁ k : ℝ) : ℝ :=
  -(a₀ + a₁ * k) / (b₀ - b₁ * k)

/-- `invJ` matches the rational fractional-linear form `(-a₀ + (-a₁) * k) / (b₀ + (-b₁) * k)`
used by `NearMobius`. -/
theorem invJ_eq_mobius (a₀ a₁ b₀ b₁ k : ℝ) :
    invJ a₀ a₁ b₀ b₁ k = (-a₀ + (-a₁) * k) / (b₀ + (-b₁) * k) := by
  unfold invJ
  congr 1 <;> ring

/-- Exact factorization `F_k(j) = (b₀ - b₁ k) * (j - J(k))` whenever `b₀ - b₁ k ≠ 0`. -/
theorem evalF_eq_mul_sub_invJ {a₀ a₁ b₀ b₁ k : ℝ} (hden : b₀ - b₁ * k ≠ 0) (j : ℝ) :
    evalF a₀ a₁ b₀ b₁ k j = (b₀ - b₁ * k) * (j - invJ a₀ a₁ b₀ b₁ k) := by
  have h1 : (b₀ - b₁ * k) * (-(a₀ + a₁ * k) / (b₀ - b₁ * k)) = -(a₀ + a₁ * k) :=
    mul_div_cancel₀ _ hden
  calc
    evalF a₀ a₁ b₀ b₁ k j = j * (b₀ - b₁ * k) - (-(a₀ + a₁ * k)) := by unfold evalF; ring
    _ = j * (b₀ - b₁ * k) - (b₀ - b₁ * k) * (-(a₀ + a₁ * k) / (b₀ - b₁ * k)) := by rw [h1]
    _ = (b₀ - b₁ * k) * (j - invJ a₀ a₁ b₀ b₁ k) := by unfold invJ; ring

/-- Inverting an unresolved test `|F_k(j)| ≤ ε * A` with assigned slope `|b₀ - b₁ k| ≥ A / 2`
and `A > 0` yields `b₀ - b₁ k ≠ 0` and `|j - J(k)| ≤ 2 * ε`. -/
theorem abs_sub_invJ_le_of_evalF {a₀ a₁ b₀ b₁ k j A ε : ℝ}
    (hA : 0 < A) (hslope : A / 2 ≤ |b₀ - b₁ * k|)
    (hF : |evalF a₀ a₁ b₀ b₁ k j| ≤ ε * A) :
    b₀ - b₁ * k ≠ 0 ∧ |j - invJ a₀ a₁ b₀ b₁ k| ≤ 2 * ε := by
  have hden_pos : 0 < |b₀ - b₁ * k| := lt_of_lt_of_le (by linarith) hslope
  have hden : b₀ - b₁ * k ≠ 0 := abs_pos.mp hden_pos
  refine ⟨hden, ?_⟩
  have hmul : |b₀ - b₁ * k| * |j - invJ a₀ a₁ b₀ b₁ k| ≤ ε * A := by
    rw [← abs_mul, ← evalF_eq_mul_sub_invJ hden j]
    exact hF
  have hA2 : (A / 2) * |j - invJ a₀ a₁ b₀ b₁ k| ≤ ε * A := by
    calc
      (A / 2) * |j - invJ a₀ a₁ b₀ b₁ k|
          ≤ |b₀ - b₁ * k| * |j - invJ a₀ a₁ b₀ b₁ k| :=
            mul_le_mul_of_nonneg_right hslope (abs_nonneg _)
      _ ≤ ε * A := hmul
  nlinarith

/-- Forward residual bound from `|j - J(k)| ≤ λ` and `|b₀ - b₁ k| ≤ M_b`. -/
theorem abs_evalF_le_of_abs_sub_invJ {a₀ a₁ b₀ b₁ k j M_b lam : ℝ}
    (hden : b₀ - b₁ * k ≠ 0) (hb : |b₀ - b₁ * k| ≤ M_b)
    (hJ : |j - invJ a₀ a₁ b₀ b₁ k| ≤ lam) :
    |evalF a₀ a₁ b₀ b₁ k j| ≤ M_b * lam := by
  rw [evalF_eq_mul_sub_invJ hden j, abs_mul]
  exact mul_le_mul hb hJ (abs_nonneg _) (le_trans (abs_nonneg _) hb)

/-- Uniqueness of integer `j` for a fixed cut `k`: if two integers `j₁, j₂` both lie within
`lam < 1 / 2` of `J`, then `j₁ = j₂`. -/
theorem unique_j_of_abs_sub_le {j₁ j₂ : ℤ} {J lam : ℝ}
    (h₁ : |(j₁ : ℝ) - J| ≤ lam) (h₂ : |(j₂ : ℝ) - J| ≤ lam) (hlam : 2 * lam < 1) :
    j₁ = j₂ := by
  have hdiff : |((j₁ - j₂ : ℤ) : ℝ)| < 1 := by
    have hsplit : ((j₁ - j₂ : ℤ) : ℝ) = ((j₁ : ℝ) - J) + (J - (j₂ : ℝ)) := by
      push_cast; ring
    rw [hsplit]
    calc
      |((j₁ : ℝ) - J) + (J - (j₂ : ℝ))|
          ≤ |(j₁ : ℝ) - J| + |J - (j₂ : ℝ)| := abs_add_le _ _
      _ = |(j₁ : ℝ) - J| + |(j₂ : ℝ) - J| := by rw [abs_sub_comm J (j₂ : ℝ)]
      _ ≤ lam + lam := add_le_add h₁ h₂
      _ = 2 * lam := by ring
      _ < 1 := hlam
  exact sub_eq_zero.mp (NearMobius.int_eq_zero_of_abs_cast_lt_one hdiff)

/-- Uniqueness of integer `j` for a fixed cut `k`, stated directly in terms of `evalF`. -/
theorem unique_j_of_evalF {a₀ a₁ b₀ b₁ k lam : ℝ} {j₁ j₂ : ℤ}
    (hden : b₀ - b₁ * k ≠ 0)
    (h₁ : |evalF a₀ a₁ b₀ b₁ k (j₁ : ℝ)| ≤ |b₀ - b₁ * k| * lam)
    (h₂ : |evalF a₀ a₁ b₀ b₁ k (j₂ : ℝ)| ≤ |b₀ - b₁ * k| * lam)
    (hlam : 2 * lam < 1) :
    j₁ = j₂ := by
  have hpos : 0 < |b₀ - b₁ * k| := abs_pos.mpr hden
  have hj₁ : |(j₁ : ℝ) - invJ a₀ a₁ b₀ b₁ k| ≤ lam := by
    rw [evalF_eq_mul_sub_invJ hden, abs_mul] at h₁
    exact le_of_mul_le_mul_left h₁ hpos
  have hj₂ : |(j₂ : ℝ) - invJ a₀ a₁ b₀ b₁ k| ≤ lam := by
    rw [evalF_eq_mul_sub_invJ hden, abs_mul] at h₂
    exact le_of_mul_le_mul_left h₂ hpos
  exact unique_j_of_abs_sub_le hj₁ hj₂ hlam

/-- Difference of `evalF` at two cuts `k₁, k₂` for a fixed line parameter `j`. -/
theorem evalF_sub_evalF_k (a₀ a₁ b₀ b₁ k₁ k₂ j : ℝ) :
    evalF a₀ a₁ b₀ b₁ k₁ j - evalF a₀ a₁ b₀ b₁ k₂ j = (a₁ - j * b₁) * (k₁ - k₂) := by
  unfold evalF
  ring

/-- Distance between the actual mean `(a₀ + j b₀) / Z` and cut `k` when `Z = -(a₁ - j b₁) ≥ 1`. -/
theorem abs_mean_sub_k_le {a₀ a₁ b₀ b₁ k j : ℝ} (hZ : 1 ≤ -(a₁ - j * b₁)) :
    |(a₀ + j * b₀) / (-(a₁ - j * b₁)) - k| ≤ |evalF a₀ a₁ b₀ b₁ k j| := by
  set Z : ℝ := -(a₁ - j * b₁)
  have hZpos : 0 < Z := by linarith
  have hZne : Z ≠ 0 := ne_of_gt hZpos
  have hfac : evalF a₀ a₁ b₀ b₁ k j = Z * ((a₀ + j * b₀) / Z - k) := by
    have hmul : Z * ((a₀ + j * b₀) / Z) = a₀ + j * b₀ := mul_div_cancel₀ _ hZne
    calc
      evalF a₀ a₁ b₀ b₁ k j = (a₀ + j * b₀) - Z * k := by unfold evalF; dsimp [Z]; ring
      _ = Z * ((a₀ + j * b₀) / Z) - Z * k := by rw [hmul]
      _ = Z * ((a₀ + j * b₀) / Z - k) := by ring
  rw [hfac, abs_mul, abs_of_pos hZpos]
  nlinarith [abs_nonneg ((a₀ + j * b₀) / Z - k)]

/-- Uniqueness of integer cut `k` for a fixed line parameter `j`: when the normalized
denominator `|a₁ - j b₁|` is at least `Z_min` and `2 * η < Z_min`, at most one integer `k`
satisfies `|F_k(j)| ≤ η`. -/
theorem unique_k_of_evalF {a₀ a₁ b₀ b₁ j Z_min η : ℝ} {k₁ k₂ : ℤ}
    (hZ : Z_min ≤ |a₁ - j * b₁|)
    (h₁ : |evalF a₀ a₁ b₀ b₁ (k₁ : ℝ) j| ≤ η)
    (h₂ : |evalF a₀ a₁ b₀ b₁ (k₂ : ℝ) j| ≤ η)
    (hsmall : 2 * η < Z_min) :
    k₁ = k₂ := by
  have hη : 0 ≤ η := le_trans (abs_nonneg _) h₁
  have hZpos : 0 < Z_min := by linarith
  have hden_pos : 0 < |a₁ - j * b₁| := lt_of_lt_of_le hZpos hZ
  have hprod : |a₁ - j * b₁| * |((k₁ - k₂ : ℤ) : ℝ)| ≤ 2 * η := by
    have heq :
        (a₁ - j * b₁) * ((k₁ - k₂ : ℤ) : ℝ) =
          evalF a₀ a₁ b₀ b₁ (k₁ : ℝ) j - evalF a₀ a₁ b₀ b₁ (k₂ : ℝ) j := by
      push_cast
      exact (evalF_sub_evalF_k a₀ a₁ b₀ b₁ (k₁ : ℝ) (k₂ : ℝ) j).symm
    rw [← abs_mul, heq]
    calc
      |evalF a₀ a₁ b₀ b₁ (k₁ : ℝ) j - evalF a₀ a₁ b₀ b₁ (k₂ : ℝ) j|
          ≤ |evalF a₀ a₁ b₀ b₁ (k₁ : ℝ) j| + |evalF a₀ a₁ b₀ b₁ (k₂ : ℝ) j| := abs_sub _ _
      _ ≤ η + η := add_le_add h₁ h₂
      _ = 2 * η := by ring
  have hlt : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by
    by_contra hge
    push_neg at hge
    have h1 : Z_min ≤ |a₁ - j * b₁| * |((k₁ - k₂ : ℤ) : ℝ)| := by
      calc
        Z_min = Z_min * 1 := (mul_one Z_min).symm
        _ ≤ |a₁ - j * b₁| * |((k₁ - k₂ : ℤ) : ℝ)| :=
          mul_le_mul hZ hge zero_le_one (le_of_lt hden_pos)
    linarith
  exact sub_eq_zero.mp (NearMobius.int_eq_zero_of_abs_cast_lt_one hlt)

/-! ### 3. Lagrange interpolation and quantitative noncollinearity -/

/-- Exact three-point Lagrange divided-difference identity recovering the leading coefficient
`c₂` of any quadratic `Q(x) = c₂ x² + c₁ x + c₀` from its values at three distinct points. -/
theorem quad_divided_diff_eq {c₂ c₁ c₀ x₀ x₁ x₂ : ℝ}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    let Q := fun x : ℝ => c₂ * x ^ 2 + c₁ * x + c₀
    c₂ =
      Q x₀ / ((x₀ - x₁) * (x₀ - x₂)) +
      Q x₁ / ((x₁ - x₀) * (x₁ - x₂)) +
      Q x₂ / ((x₂ - x₀) * (x₂ - x₁)) := by
  intro Q
  have hd01 : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr h01
  have hd02 : x₀ - x₂ ≠ 0 := sub_ne_zero.mpr h02
  have hd12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd10 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd20 : x₂ - x₀ ≠ 0 := sub_ne_zero.mpr h02.symm
  have hd21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  let P : ℝ := (x₀ - x₁) * (x₀ - x₂) * (x₁ - x₂)
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero hd01 hd02) hd12
  apply mul_right_cancel₀ hP
  have ht0 : Q x₀ / ((x₀ - x₁) * (x₀ - x₂)) * P = Q x₀ * (x₁ - x₂) := by
    have hsplit : P = ((x₀ - x₁) * (x₀ - x₂)) * (x₁ - x₂) := by ring
    rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hd01 hd02)]
  have ht1 : Q x₁ / ((x₁ - x₀) * (x₁ - x₂)) * P = Q x₁ * (x₂ - x₀) := by
    have hsplit : P = ((x₁ - x₀) * (x₁ - x₂)) * (x₂ - x₀) := by ring
    rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hd10 hd12)]
  have ht2 : Q x₂ / ((x₂ - x₀) * (x₂ - x₁)) * P = Q x₂ * (x₀ - x₁) := by
    have hsplit : P = ((x₂ - x₀) * (x₂ - x₁)) * (x₀ - x₁) := by ring
    rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hd20 hd21)]
  rw [add_mul, add_mul, ht0, ht1, ht2]
  dsimp [Q, P]
  ring

/-- Among any three pairwise distinct integers, at least one pairwise gap has magnitude `≥ 2`. -/
private lemma int_three_distinct_gap_ge_two {k₀ k₁ k₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) :
    2 ≤ |k₀ - k₁| ∨ 2 ≤ |k₀ - k₂| ∨ 2 ≤ |k₁ - k₂| := by
  have a01 := le_abs_self (k₀ - k₁)
  have b01 := neg_le_abs (k₀ - k₁)
  have a02 := le_abs_self (k₀ - k₂)
  have b02 := neg_le_abs (k₀ - k₂)
  have a12 := le_abs_self (k₁ - k₂)
  have b12 := neg_le_abs (k₁ - k₂)
  omega

/-- For any two distinct integers `a ≠ b`, `1 ≤ |(a : ℝ) - b|`. -/
private lemma one_le_abs_int_sub {a b : ℤ} (h : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |a - b| := by
    have ha := le_abs_self (a - b)
    have hb := neg_le_abs (a - b)
    omega
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|a - b| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs, Int.cast_sub] using h2

/-- Sum of reciprocal products over three pairwise distinct integers is at most `2`. -/
private lemma sum_inv_prod_three_distinct_le_two {k₀ k₁ k₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) :
    1 / (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂|) +
      1 / (|(k₁ : ℝ) - k₀| * |(k₁ : ℝ) - k₂|) +
      1 / (|(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|) ≤ 2 := by
  have a01 : (1 : ℝ) ≤ |(k₀ : ℝ) - k₁| := one_le_abs_int_sub h01
  have a02 : (1 : ℝ) ≤ |(k₀ : ℝ) - k₂| := one_le_abs_int_sub h02
  have a12 : (1 : ℝ) ≤ |(k₁ : ℝ) - k₂| := one_le_abs_int_sub h12
  rw [abs_sub_comm (k₁ : ℝ) (k₀ : ℝ), abs_sub_comm (k₂ : ℝ) (k₀ : ℝ),
      abs_sub_comm (k₂ : ℝ) (k₁ : ℝ)]
  have p01 : 0 < |(k₀ : ℝ) - k₁| := by linarith
  have p02 : 0 < |(k₀ : ℝ) - k₂| := by linarith
  have p12 : 0 < |(k₁ : ℝ) - k₂| := by linarith
  have hle1 : ∀ {x y : ℝ}, 1 ≤ x → 1 ≤ y → 1 / (x * y) ≤ 1 := by
    intro x y hx hy
    rw [div_le_one (mul_pos (by linarith) (by linarith))]
    nlinarith
  have hleHalf : ∀ {x y : ℝ}, 2 ≤ x → 1 ≤ y → 1 / (x * y) ≤ (1 : ℝ) / 2 := by
    intro x y hx hy
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) zero_lt_two]
    nlinarith
  rcases int_three_distinct_gap_ge_two h01 h02 h12 with g01 | g02 | g12
  · have b01 : (2 : ℝ) ≤ |(k₀ : ℝ) - k₁| := by
      have h' : ((2 : ℤ) : ℝ) ≤ ((|k₀ - k₁| : ℤ) : ℝ) := Int.cast_le.mpr g01
      simpa [Int.cast_abs, Int.cast_sub] using h'
    have t0 := hleHalf b01 a02
    have t1 := hleHalf b01 a12
    have t2 := hle1 a02 a12
    linarith
  · have b02 : (2 : ℝ) ≤ |(k₀ : ℝ) - k₂| := by
      have h' : ((2 : ℤ) : ℝ) ≤ ((|k₀ - k₂| : ℤ) : ℝ) := Int.cast_le.mpr g02
      simpa [Int.cast_abs, Int.cast_sub] using h'
    have t0 : 1 / (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂|) ≤ 1 / 2 := by
      rw [mul_comm]
      exact hleHalf b02 a01
    have t1 := hle1 a01 a12
    have t2 := hleHalf b02 a12
    linarith
  · have b12 : (2 : ℝ) ≤ |(k₁ : ℝ) - k₂| := by
      have h' : ((2 : ℤ) : ℝ) ≤ ((|k₁ - k₂| : ℤ) : ℝ) := Int.cast_le.mpr g12
      simpa [Int.cast_abs, Int.cast_sub] using h'
    have t0 := hle1 a01 a02
    have t1 : 1 / (|(k₀ : ℝ) - k₁| * |(k₁ : ℝ) - k₂|) ≤ 1 / 2 := by
      rw [mul_comm]
      exact hleHalf b12 a01
    have t2 : 1 / (|(k₀ : ℝ) - k₂| * |(k₁ : ℝ) - k₂|) ≤ 1 / 2 := by
      rw [mul_comm]
      exact hleHalf b12 a02
    linarith

/-- Sharp Lagrange interpolation bound on the leading coefficient of a quadratic evaluated at
three pairwise distinct integers: `|c₂| ≤ 2 * ρ`. -/
theorem abs_quad_lead_le_two_mul {c₂ c₁ c₀ ρ : ℝ} {k₀ k₁ k₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hQ₀ : |c₂ * (k₀ : ℝ) ^ 2 + c₁ * (k₀ : ℝ) + c₀| ≤ ρ)
    (hQ₁ : |c₂ * (k₁ : ℝ) ^ 2 + c₁ * (k₁ : ℝ) + c₀| ≤ ρ)
    (hQ₂ : |c₂ * (k₂ : ℝ) ^ 2 + c₁ * (k₂ : ℝ) + c₀| ≤ ρ) :
    |c₂| ≤ 2 * ρ := by
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) hQ₀
  have h01' : (k₀ : ℝ) ≠ (k₁ : ℝ) := Int.cast_injective.ne h01
  have h02' : (k₀ : ℝ) ≠ (k₂ : ℝ) := Int.cast_injective.ne h02
  have h12' : (k₁ : ℝ) ≠ (k₂ : ℝ) := Int.cast_injective.ne h12
  have hdd := quad_divided_diff_eq (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) h01' h02' h12'
  dsimp only at hdd
  rw [hdd]
  have habs_div : ∀ a b : ℝ, |a / b| = |a| / |b| := by
    intro a b
    by_cases hb : b = 0
    · simp [hb]
    · have hab : |b| ≠ 0 := abs_ne_zero.mpr hb
      apply mul_left_cancel₀ hab
      calc
        |b| * |a / b| = |b * (a / b)| := (abs_mul b (a / b)).symm
        _ = |a| := by rw [mul_div_cancel₀ _ hb]
        _ = |b| * (|a| / |b|) := (mul_div_cancel₀ _ hab).symm
  have hadd3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
    le_trans (abs_add_le (a + b) c) (add_le_add_right (abs_add_le a b) |c|)
  have htri :
      |(c₂ * (k₀ : ℝ) ^ 2 + c₁ * k₀ + c₀) / (((k₀ : ℝ) - k₁) * ((k₀ : ℝ) - k₂)) +
        (c₂ * (k₁ : ℝ) ^ 2 + c₁ * k₁ + c₀) / (((k₁ : ℝ) - k₀) * ((k₁ : ℝ) - k₂)) +
        (c₂ * (k₂ : ℝ) ^ 2 + c₁ * k₂ + c₀) / (((k₂ : ℝ) - k₀) * ((k₂ : ℝ) - k₁))| ≤
      |c₂ * (k₀ : ℝ) ^ 2 + c₁ * k₀ + c₀| / (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂|) +
        |c₂ * (k₁ : ℝ) ^ 2 + c₁ * k₁ + c₀| / (|(k₁ : ℝ) - k₀| * |(k₁ : ℝ) - k₂|) +
        |c₂ * (k₂ : ℝ) ^ 2 + c₁ * k₂ + c₀| / (|(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|) := by
    have h :=
      hadd3
        ((c₂ * (k₀ : ℝ) ^ 2 + c₁ * k₀ + c₀) / (((k₀ : ℝ) - k₁) * ((k₀ : ℝ) - k₂)))
        ((c₂ * (k₁ : ℝ) ^ 2 + c₁ * k₁ + c₀) / (((k₁ : ℝ) - k₀) * ((k₁ : ℝ) - k₂)))
        ((c₂ * (k₂ : ℝ) ^ 2 + c₁ * k₂ + c₀) / (((k₂ : ℝ) - k₀) * ((k₂ : ℝ) - k₁)))
    rwa [habs_div, habs_div, habs_div, abs_mul, abs_mul, abs_mul] at h
  have hstep :
      |c₂ * (k₀ : ℝ) ^ 2 + c₁ * k₀ + c₀| / (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂|) +
        |c₂ * (k₁ : ℝ) ^ 2 + c₁ * k₁ + c₀| / (|(k₁ : ℝ) - k₀| * |(k₁ : ℝ) - k₂|) +
        |c₂ * (k₂ : ℝ) ^ 2 + c₁ * k₂ + c₀| / (|(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|) ≤
      ρ * (1 / (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂|) +
            1 / (|(k₁ : ℝ) - k₀| * |(k₁ : ℝ) - k₂|) +
            1 / (|(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|)) := by
    have e0 : |c₂ * (k₀ : ℝ) ^ 2 + c₁ * k₀ + c₀| / (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂|) ≤
        ρ * (1 / (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂|)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hQ₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have e1 : |c₂ * (k₁ : ℝ) ^ 2 + c₁ * k₁ + c₀| / (|(k₁ : ℝ) - k₀| * |(k₁ : ℝ) - k₂|) ≤
        ρ * (1 / (|(k₁ : ℝ) - k₀| * |(k₁ : ℝ) - k₂|)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hQ₁ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have e2 : |c₂ * (k₂ : ℝ) ^ 2 + c₁ * k₂ + c₀| / (|(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|) ≤
        ρ * (1 / (|(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hQ₂ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  have hsum := sum_inv_prod_three_distinct_le_two h01 h02 h12
  calc
    _ ≤ _ := le_trans htri hstep
    _ ≤ ρ * 2 := mul_le_mul_of_nonneg_left hsum hρ
    _ = 2 * ρ := by ring

/-- Lagrange interpolation bound `|c₂| ≤ 3 * ρ` (matching the `6 U λ` constant in
`causal-proof.md` when `ρ = 2 U λ`). -/
theorem abs_quad_lead_le_three_mul {c₂ c₁ c₀ ρ : ℝ} {k₀ k₁ k₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hQ₀ : |c₂ * (k₀ : ℝ) ^ 2 + c₁ * (k₀ : ℝ) + c₀| ≤ ρ)
    (hQ₁ : |c₂ * (k₁ : ℝ) ^ 2 + c₁ * (k₁ : ℝ) + c₀| ≤ ρ)
    (hQ₂ : |c₂ * (k₂ : ℝ) ^ 2 + c₁ * (k₂ : ℝ) + c₀| ≤ ρ) :
    |c₂| ≤ 3 * ρ := by
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) hQ₀
  have h2 := abs_quad_lead_le_two_mul h01 h02 h12 hQ₀ hQ₁ hQ₂
  linarith

/-- Exact algebraic collinearity-defect identity for `evalF a₀ a₁ b₀ b₁`:
relates `(b₀ - b₁ k₂)` times the collinearity determinant
`γ = (k₁ - k₀) * (j₂ - j₀) - (k₂ - k₀) * (j₁ - j₀)` to `b₁ (j₁ - j₀) (k₂ - k₀) (k₂ - k₁)`
and a linear combination of the three residuals `F_{kᵢ}(jᵢ)`. -/
theorem collinear_defect_identity (a₀ a₁ b₀ b₁ k₀ j₀ k₁ j₁ k₂ j₂ : ℝ) :
    (b₀ - b₁ * k₂) * ((k₁ - k₀) * (j₂ - j₀) - (k₂ - k₀) * (j₁ - j₀)) =
      b₁ * (j₁ - j₀) * (k₂ - k₀) * (k₂ - k₁) +
      evalF a₀ a₁ b₀ b₁ k₀ j₀ * (k₂ - k₁) +
      evalF a₀ a₁ b₀ b₁ k₁ j₁ * (k₀ - k₂) +
      evalF a₀ a₁ b₀ b₁ k₂ j₂ * (k₁ - k₀) := by
  unfold evalF
  ring

/-- Quantitative noncollinearity lower bound: for any three integer points `(k₀, j₀), (k₁, j₁),
(k₂, j₂)` with pairwise distinct `k₀, k₁, k₂` and residuals `|F_{kᵢ}(jᵢ)| ≤ ρ`, the collinearity
determinant `γ = (k₁ - k₀) (j₂ - j₀) - (k₂ - k₀) (j₁ - j₀)` satisfies
`|(k₂ - k₀) (k₂ - k₁)| * (|b₁| |j₁ - j₀| - 2 ρ |k₁ - k₀|) ≤ |(b₀ - b₁ k₂) γ|`. -/
theorem quantitative_noncollinearity_lower_bound {a₀ a₁ b₀ b₁ ρ : ℝ}
    {k₀ j₀ k₁ j₁ k₂ j₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hF₀ : |evalF a₀ a₁ b₀ b₁ (k₀ : ℝ) (j₀ : ℝ)| ≤ ρ)
    (hF₁ : |evalF a₀ a₁ b₀ b₁ (k₁ : ℝ) (j₁ : ℝ)| ≤ ρ)
    (hF₂ : |evalF a₀ a₁ b₀ b₁ (k₂ : ℝ) (j₂ : ℝ)| ≤ ρ) :
    |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| *
        (|b₁| * |(j₁ : ℝ) - j₀| - 2 * ρ * |(k₁ : ℝ) - k₀|) ≤
      |(b₀ - b₁ * (k₂ : ℝ)) *
        (((k₁ - k₀) * (j₂ - j₀) - (k₂ - k₀) * (j₁ - j₀) : ℤ) : ℝ)| := by
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) hF₀
  have hid := collinear_defect_identity a₀ a₁ b₀ b₁ k₀ j₀ k₁ j₁ k₂ j₂
  have hid' :
      b₁ * ((j₁ : ℝ) - j₀) * ((k₂ : ℝ) - k₀) * ((k₂ : ℝ) - k₁) =
        (b₀ - b₁ * (k₂ : ℝ)) *
          (((k₁ - k₀) * (j₂ - j₀) - (k₂ - k₀) * (j₁ - j₀) : ℤ) : ℝ) -
        (evalF a₀ a₁ b₀ b₁ k₀ j₀ * ((k₂ : ℝ) - k₁) +
          evalF a₀ a₁ b₀ b₁ k₁ j₁ * ((k₀ : ℝ) - k₂) +
          evalF a₀ a₁ b₀ b₁ k₂ j₂ * ((k₁ : ℝ) - k₀)) := by
    push_cast
    linarith
  have htri :
      |b₁ * ((j₁ : ℝ) - j₀) * ((k₂ : ℝ) - k₀) * ((k₂ : ℝ) - k₁)| ≤
        |(b₀ - b₁ * (k₂ : ℝ)) *
          (((k₁ - k₀) * (j₂ - j₀) - (k₂ - k₀) * (j₁ - j₀) : ℤ) : ℝ)| +
        |evalF a₀ a₁ b₀ b₁ k₀ j₀ * ((k₂ : ℝ) - k₁) +
          evalF a₀ a₁ b₀ b₁ k₁ j₁ * ((k₀ : ℝ) - k₂) +
          evalF a₀ a₁ b₀ b₁ k₂ j₂ * ((k₁ : ℝ) - k₀)| := by
    rw [hid']
    exact abs_sub _ _
  have herr :
      |evalF a₀ a₁ b₀ b₁ k₀ j₀ * ((k₂ : ℝ) - k₁) +
        evalF a₀ a₁ b₀ b₁ k₁ j₁ * ((k₀ : ℝ) - k₂) +
        evalF a₀ a₁ b₀ b₁ k₂ j₂ * ((k₁ : ℝ) - k₀)| ≤
      ρ * (|(k₂ : ℝ) - k₁| + |(k₀ : ℝ) - k₂| + |(k₁ : ℝ) - k₀|) := by
    have hadd3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      le_trans (abs_add_le (a + b) c) (add_le_add_right (abs_add_le a b) |c|)
    have hstep1 :
        |evalF a₀ a₁ b₀ b₁ k₀ j₀ * ((k₂ : ℝ) - k₁) +
          evalF a₀ a₁ b₀ b₁ k₁ j₁ * ((k₀ : ℝ) - k₂) +
          evalF a₀ a₁ b₀ b₁ k₂ j₂ * ((k₁ : ℝ) - k₀)| ≤
        |evalF a₀ a₁ b₀ b₁ k₀ j₀| * |(k₂ : ℝ) - k₁| +
          |evalF a₀ a₁ b₀ b₁ k₁ j₁| * |(k₀ : ℝ) - k₂| +
          |evalF a₀ a₁ b₀ b₁ k₂ j₂| * |(k₁ : ℝ) - k₀| := by
      simpa only [abs_mul] using
        hadd3
          (evalF a₀ a₁ b₀ b₁ k₀ j₀ * ((k₂ : ℝ) - k₁))
          (evalF a₀ a₁ b₀ b₁ k₁ j₁ * ((k₀ : ℝ) - k₂))
          (evalF a₀ a₁ b₀ b₁ k₂ j₂ * ((k₁ : ℝ) - k₀))
    have e0 : |evalF a₀ a₁ b₀ b₁ k₀ j₀| * |(k₂ : ℝ) - k₁| ≤ ρ * |(k₂ : ℝ) - k₁| :=
      mul_le_mul_of_nonneg_right hF₀ (abs_nonneg _)
    have e1 : |evalF a₀ a₁ b₀ b₁ k₁ j₁| * |(k₀ : ℝ) - k₂| ≤ ρ * |(k₀ : ℝ) - k₂| :=
      mul_le_mul_of_nonneg_right hF₁ (abs_nonneg _)
    have e2 : |evalF a₀ a₁ b₀ b₁ k₂ j₂| * |(k₁ : ℝ) - k₀| ≤ ρ * |(k₁ : ℝ) - k₀| :=
      mul_le_mul_of_nonneg_right hF₂ (abs_nonneg _)
    linarith
  have hgap :
      |(k₂ : ℝ) - k₁| + |(k₀ : ℝ) - k₂| + |(k₁ : ℝ) - k₀| ≤
        2 * |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| := by
    have hsum := sum_inv_prod_three_distinct_le_two h01 h02 h12
    have p01 : 0 < |(k₀ : ℝ) - k₁| := lt_of_lt_of_le zero_lt_one (one_le_abs_int_sub h01)
    have p02 : 0 < |(k₀ : ℝ) - k₂| := lt_of_lt_of_le zero_lt_one (one_le_abs_int_sub h02)
    have p12 : 0 < |(k₁ : ℝ) - k₂| := lt_of_lt_of_le zero_lt_one (one_le_abs_int_sub h12)
    have hPpos : 0 < |(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂| * |(k₁ : ℝ) - k₂| :=
      mul_pos (mul_pos p01 p02) p12
    have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt hPpos)
    have s0 :
        1 / (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂|) *
          (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂| * |(k₁ : ℝ) - k₂|) = |(k₁ : ℝ) - k₂| := by
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (mul_pos p01 p02)), one_mul]
    have s1 :
        1 / (|(k₁ : ℝ) - k₀| * |(k₁ : ℝ) - k₂|) *
          (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂| * |(k₁ : ℝ) - k₂|) = |(k₀ : ℝ) - k₂| := by
      rw [abs_sub_comm (k₁ : ℝ) (k₀ : ℝ)]
      have hre :
          |(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂| * |(k₁ : ℝ) - k₂| =
            (|(k₀ : ℝ) - k₁| * |(k₁ : ℝ) - k₂|) * |(k₀ : ℝ) - k₂| := by ring
      rw [hre, one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (mul_pos p01 p12)), one_mul]
    have s2 :
        1 / (|(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|) *
          (|(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂| * |(k₁ : ℝ) - k₂|) = |(k₀ : ℝ) - k₁| := by
      rw [abs_sub_comm (k₂ : ℝ) (k₀ : ℝ), abs_sub_comm (k₂ : ℝ) (k₁ : ℝ)]
      have hre :
          |(k₀ : ℝ) - k₁| * |(k₀ : ℝ) - k₂| * |(k₁ : ℝ) - k₂| =
            (|(k₀ : ℝ) - k₂| * |(k₁ : ℝ) - k₂|) * |(k₀ : ℝ) - k₁| := by ring
      rw [hre, one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (mul_pos p02 p12)), one_mul]
    rw [add_mul, add_mul, s0, s1, s2] at hmul
    rw [abs_sub_comm (k₂ : ℝ) (k₁ : ℝ), abs_sub_comm (k₁ : ℝ) (k₀ : ℝ),
        abs_sub_comm (k₂ : ℝ) (k₀ : ℝ)]
    linarith
  have herr2 :
      |evalF a₀ a₁ b₀ b₁ k₀ j₀ * ((k₂ : ℝ) - k₁) +
        evalF a₀ a₁ b₀ b₁ k₁ j₁ * ((k₀ : ℝ) - k₂) +
        evalF a₀ a₁ b₀ b₁ k₂ j₂ * ((k₁ : ℝ) - k₀)| ≤
      2 * ρ * |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| := by
    calc
      _ ≤ ρ * (|(k₂ : ℝ) - k₁| + |(k₀ : ℝ) - k₂| + |(k₁ : ℝ) - k₀|) := herr
      _ ≤ ρ * (2 * |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|) :=
        mul_le_mul_of_nonneg_left hgap hρ
      _ = 2 * ρ * |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| := by ring
  have hlhs :
      |b₁ * ((j₁ : ℝ) - j₀) * ((k₂ : ℝ) - k₀) * ((k₂ : ℝ) - k₁)| =
        |b₁| * |(j₁ : ℝ) - j₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| := by
    simp only [abs_mul]
  rw [hlhs] at htri
  linarith

/-- Quantitative noncollinearity for three integer points `(k₀, j₀), (k₁, j₁), (k₂, j₂)`
passing small-residual tests `|F_{kᵢ}(jᵢ)| ≤ ρ`: if `k₀, k₁, k₂` are pairwise distinct with
`|k₁ - k₀| ≤ K`, `j₀ ≠ j₁`, and `2 * K * ρ < |b₁|`, then the three points are noncollinear. -/
theorem noncollinear_of_small_evalF {a₀ a₁ b₀ b₁ K ρ : ℝ}
    {k₀ j₀ k₁ j₁ k₂ j₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hj01 : j₀ ≠ j₁)
    (hK : |(k₁ : ℝ) - k₀| ≤ K)
    (hF₀ : |evalF a₀ a₁ b₀ b₁ (k₀ : ℝ) (j₀ : ℝ)| ≤ ρ)
    (hF₁ : |evalF a₀ a₁ b₀ b₁ (k₁ : ℝ) (j₁ : ℝ)| ≤ ρ)
    (hF₂ : |evalF a₀ a₁ b₀ b₁ (k₂ : ℝ) (j₂ : ℝ)| ≤ ρ)
    (hsmall : 2 * K * ρ < |b₁|) :
    (k₁ - k₀) * (j₂ - j₀) ≠ (k₂ - k₀) * (j₁ - j₀) := by
  intro hcol
  have hlb := quantitative_noncollinearity_lower_bound h01 h02 h12 hF₀ hF₁ hF₂
  have hγ0 : ((k₁ - k₀) * (j₂ - j₀) - (k₂ - k₀) * (j₁ - j₀) : ℤ) = 0 := sub_eq_zero.mpr hcol
  rw [hγ0, Int.cast_zero, mul_zero, abs_zero] at hlb
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) hF₀
  have hp02 : 0 < |(k₂ : ℝ) - k₀| := lt_of_lt_of_le zero_lt_one (one_le_abs_int_sub h02.symm)
  have hp12 : 0 < |(k₂ : ℝ) - k₁| := lt_of_lt_of_le zero_lt_one (one_le_abs_int_sub h12.symm)
  have hj1 : (1 : ℝ) ≤ |(j₁ : ℝ) - j₀| := one_le_abs_int_sub hj01.symm
  have hpos_inner : 0 < |b₁| * |(j₁ : ℝ) - j₀| - 2 * ρ * |(k₁ : ℝ) - k₀| := by
    have h1 : |b₁| ≤ |b₁| * |(j₁ : ℝ) - j₀| := by
      nlinarith [abs_nonneg b₁]
    have h2 : 2 * ρ * |(k₁ : ℝ) - k₀| ≤ 2 * K * ρ := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ 2 * ρ)
      linarith
    linarith
  have hpos :
      0 < |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| *
        (|b₁| * |(j₁ : ℝ) - j₀| - 2 * ρ * |(k₁ : ℝ) - k₀|) :=
    mul_pos (mul_pos hp02 hp12) hpos_inner
  linarith

/-- Noncollinearity directly in the inverse-curve form of `causal-proof.md`:
`|b₁| ≥ 1`, `|b₀ - b₁ kᵢ| ≤ 2 U`, `|jᵢ - J(kᵢ)| ≤ λ`, `|k₁ - k₀| ≤ K`, and `4 K U λ < 1`. -/
theorem noncollinear_of_small_invJ {a₀ a₁ b₀ b₁ K U lam : ℝ}
    {k₀ j₀ k₁ j₁ k₂ j₂ : ℤ}
    (hb₁ : 1 ≤ |b₁|)
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hj01 : j₀ ≠ j₁)
    (hK : |(k₁ : ℝ) - k₀| ≤ K)
    (hd₀ : b₀ - b₁ * k₀ ≠ 0) (hd₁ : b₀ - b₁ * k₁ ≠ 0) (hd₂ : b₀ - b₁ * k₂ ≠ 0)
    (hb₀ : |b₀ - b₁ * k₀| ≤ 2 * U) (hb₁' : |b₀ - b₁ * k₁| ≤ 2 * U) (hb₂ : |b₀ - b₁ * k₂| ≤ 2 * U)
    (hJ₀ : |(j₀ : ℝ) - invJ a₀ a₁ b₀ b₁ k₀| ≤ lam)
    (hJ₁ : |(j₁ : ℝ) - invJ a₀ a₁ b₀ b₁ k₁| ≤ lam)
    (hJ₂ : |(j₂ : ℝ) - invJ a₀ a₁ b₀ b₁ k₂| ≤ lam)
    (hsmall : 4 * K * U * lam < 1) :
    (k₁ - k₀) * (j₂ - j₀) ≠ (k₂ - k₀) * (j₁ - j₀) := by
  refine noncollinear_of_small_evalF (K := K) (ρ := 2 * U * lam)
    h01 h02 h12 hj01 hK
    (abs_evalF_le_of_abs_sub_invJ hd₀ hb₀ hJ₀)
    (abs_evalF_le_of_abs_sub_invJ hd₁ hb₁' hJ₁)
    (abs_evalF_le_of_abs_sub_invJ hd₂ hb₂ hJ₂) ?_
  linarith

/-- Noncollinearity matching the exact `6 U² λ < 1` threshold in `causal-proof.md` for
cuts `kᵢ ∈ [0, U]` (so `|k₁ - k₀| ≤ U`). -/
theorem noncollinear_of_small_invJ_unitInterval {a₀ a₁ b₀ b₁ U lam : ℝ}
    {k₀ j₀ k₁ j₁ k₂ j₂ : ℤ}
    (hb₁ : 1 ≤ |b₁|)
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hj01 : j₀ ≠ j₁)
    (hk₀0 : (0 : ℤ) ≤ k₀) (hk₀U : (k₀ : ℝ) ≤ U)
    (hk₁0 : (0 : ℤ) ≤ k₁) (hk₁U : (k₁ : ℝ) ≤ U)
    (hd₀ : b₀ - b₁ * k₀ ≠ 0) (hd₁ : b₀ - b₁ * k₁ ≠ 0) (hd₂ : b₀ - b₁ * k₂ ≠ 0)
    (hb₀ : |b₀ - b₁ * k₀| ≤ 2 * U) (hb₁' : |b₀ - b₁ * k₁| ≤ 2 * U) (hb₂ : |b₀ - b₁ * k₂| ≤ 2 * U)
    (hJ₀ : |(j₀ : ℝ) - invJ a₀ a₁ b₀ b₁ k₀| ≤ lam)
    (hJ₁ : |(j₁ : ℝ) - invJ a₀ a₁ b₀ b₁ k₁| ≤ lam)
    (hJ₂ : |(j₂ : ℝ) - invJ a₀ a₁ b₀ b₁ k₂| ≤ lam)
    (hsmall : 6 * U ^ 2 * lam < 1) :
    (k₁ - k₀) * (j₂ - j₀) ≠ (k₂ - k₀) * (j₁ - j₀) := by
  have hk₀0' : (0 : ℝ) ≤ k₀ := Int.cast_nonneg.mpr hk₀0
  have hk₁0' : (0 : ℝ) ≤ k₁ := Int.cast_nonneg.mpr hk₁0
  have hK : |(k₁ : ℝ) - k₀| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlam : 0 ≤ lam := le_trans (abs_nonneg _) hJ₀
  have hU : 0 ≤ U := le_trans hk₀0' hk₀U
  have h4 : 4 * U * U * lam < 1 := by
    nlinarith [sq_nonneg U]
  exact noncollinear_of_small_invJ hb₁ h01 h02 h12 hj01 hK
    hd₀ hd₁ hd₂ hb₀ hb₁' hb₂ hJ₀ hJ₁ hJ₂ h4

/-! ### 4. Column-replacement determinant rigidity (`48 U² B λ < 1`) -/

/-- Row `(1, k, j, F_k(j))` obtained by replacing the last column `k * j` of `realHitRow`
by the bilinear test value `evalF a₀ a₁ b₀ b₁ k j`. -/
def realEvalRow (a₀ a₁ b₀ b₁ k j : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => k
  | 2 => j
  | 3 => evalF a₀ a₁ b₀ b₁ k j

/-- The `4 × 4` matrix with rows `(1, k r, j r, F_{k r}(j r))`. -/
def realEvalMatrix (a₀ a₁ b₀ b₁ : ℝ) (k j : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r => realEvalRow a₀ a₁ b₀ b₁ (k r) (j r)

/-- Upper-triangular column-operation matrix sending `(1, k, j, k * j)` to `(1, k, j, F_k(j))`. -/
def colOp (a₀ a₁ b₀ b₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![1, 0, 0, a₀],
    ![0, 1, 0, a₁],
    ![0, 0, 1, b₀],
    ![0, 0, 0, -b₁]
  ]

theorem realHitMatrix_mul_colOp (a₀ a₁ b₀ b₁ : ℝ) (k j : Fin 4 → ℝ) :
    NearMobius.realHitMatrix k j * colOp a₀ a₁ b₀ b₁ = realEvalMatrix a₀ a₁ b₀ b₁ k j := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases c
  · simp [NearMobius.realHitMatrix, NearMobius.realHitRow, colOp, realEvalMatrix, realEvalRow]
  · simp [NearMobius.realHitMatrix, NearMobius.realHitRow, colOp, realEvalMatrix, realEvalRow]
  · simp [NearMobius.realHitMatrix, NearMobius.realHitRow, colOp, realEvalMatrix, realEvalRow]
  · simp [NearMobius.realHitMatrix, NearMobius.realHitRow, colOp, realEvalMatrix,
      realEvalRow, evalF]
    ring

theorem colOp_det (a₀ a₁ b₀ b₁ : ℝ) :
    (colOp a₀ a₁ b₀ b₁).det = -b₁ := by
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp [colOp, Matrix.det_fin_three, Fin.succAbove]
  norm_num

/-- Replacing the last column `k * j` of `[1, k, j, k * j]` by `F_k(j)` multiplies the
determinant by `-b₁`. -/
theorem realEvalMatrix_det_eq (a₀ a₁ b₀ b₁ : ℝ) (k j : Fin 4 → ℝ) :
    (realEvalMatrix a₀ a₁ b₀ b₁ k j).det = -b₁ * (NearMobius.realHitMatrix k j).det := by
  rw [← realHitMatrix_mul_colOp, Matrix.det_mul, colOp_det]
  ring

/-- Explicit `24`-term Leibniz expansion of `det [1, k, j, F_k(j)]`. -/
theorem realEvalMatrix_det_eq_sum (a₀ a₁ b₀ b₁ : ℝ) (k j : Fin 4 → ℝ) :
    (realEvalMatrix a₀ a₁ b₀ b₁ k j).det =
      ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (k (σ 1) * j (σ 2) * evalF a₀ a₁ b₀ b₁ (k (σ 3)) (j (σ 3))) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
  simp only [realEvalMatrix, realEvalRow]
  ring

private lemma abs_sign_cast (σ : Equiv.Perm (Fin 4)) :
    |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Leibniz bound: `|b₁| * |det [1, k, j, k * j]| ≤ 24 * U * B * ρ`. -/
theorem abs_mul_realHitMatrix_det_le {a₀ a₁ b₀ b₁ U B ρ : ℝ} (k j : Fin 4 → ℝ)
    (hk : ∀ r : Fin 4, |k r| ≤ U)
    (hj : ∀ r : Fin 4, |j r| ≤ B)
    (hF : ∀ r : Fin 4, |evalF a₀ a₁ b₀ b₁ (k r) (j r)| ≤ ρ) :
    |b₁| * |(NearMobius.realHitMatrix k j).det| ≤ 24 * U * B * ρ := by
  have hU : 0 ≤ U := le_trans (abs_nonneg (k 0)) (hk 0)
  have hB : 0 ≤ B := le_trans (abs_nonneg (j 0)) (hj 0)
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) (hF 0)
  have hrew : |b₁| * |(NearMobius.realHitMatrix k j).det| =
      |(realEvalMatrix a₀ a₁ b₀ b₁ k j).det| := by
    rw [realEvalMatrix_det_eq, abs_mul, abs_neg]
  rw [hrew, realEvalMatrix_det_eq_sum]
  calc
    |∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (k (σ 1) * j (σ 2) * evalF a₀ a₁ b₀ b₁ (k (σ 3)) (j (σ 3)))|
        ≤ ∑ σ : Equiv.Perm (Fin 4),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (k (σ 1) * j (σ 2) * evalF a₀ a₁ b₀ b₁ (k (σ 3)) (j (σ 3)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (U * B * ρ) := by
      refine Finset.sum_le_sum ?_
      intro σ _
      rw [abs_mul, abs_sign_cast, one_mul, abs_mul, abs_mul]
      have hkj : |k (σ 1)| * |j (σ 2)| ≤ U * B :=
        mul_le_mul (hk (σ 1)) (hj (σ 2)) (abs_nonneg _) hU
      exact mul_le_mul hkj (hF (σ 3)) (abs_nonneg _) (mul_nonneg hU hB)
    _ = ((Finset.univ : Finset (Equiv.Perm (Fin 4))).card : ℝ) * (U * B * ρ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = 24 * U * B * ρ := by
      have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rfl
      rw [hcard]
      norm_num
      ring

/-- Integer determinant vanishing for four integer hits `(k r, j r)` directly from
`24 * U * B * ρ < |b₁|` (column-replacement rigidity). -/
theorem hitMatrix_det_eq_zero_of_small_evalF {a₀ a₁ b₀ b₁ U B ρ : ℝ}
    (k j : Fin 4 → ℤ)
    (hk : ∀ r : Fin 4, |(k r : ℝ)| ≤ U)
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hF : ∀ r : Fin 4, |evalF a₀ a₁ b₀ b₁ (k r : ℝ) (j r : ℝ)| ≤ ρ)
    (hsmall : 24 * U * B * ρ < |b₁|) :
    (MobiusDivisors.hitMatrix k j).det = 0 := by
  have hU : 0 ≤ U := le_trans (abs_nonneg _) (hk 0)
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hj 0)
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) (hF 0)
  have hb₁_pos : 0 < |b₁| := lt_of_le_of_lt (by positivity) hsmall
  have hbound := abs_mul_realHitMatrix_det_le (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (fun r => (k r : ℝ)) (fun r => (j r : ℝ)) hk hj hF
  have hlt : |(NearMobius.realHitMatrix (fun r => (k r : ℝ)) (fun r => (j r : ℝ))).det| < 1 := by
    have : |b₁| * |(NearMobius.realHitMatrix (fun r => (k r : ℝ)) (fun r => (j r : ℝ))).det| <
        |b₁| * 1 := by
      linarith
    exact lt_of_mul_lt_mul_left this (le_of_lt hb₁_pos)
  apply NearMobius.int_eq_zero_of_abs_cast_lt_one
  rw [NearMobius.int_hitMatrix_det_cast]
  exact hlt

/-- Exact `48 * U ^ 2 * B * λ < 1` determinant vanishing matching line 58 of `causal-proof.md`. -/
theorem hitMatrix_det_eq_zero_of_small_invJ {a₀ a₁ b₀ b₁ U B lam : ℝ}
    (hb₁ : 1 ≤ |b₁|)
    (k j : Fin 4 → ℤ)
    (hk : ∀ r : Fin 4, |(k r : ℝ)| ≤ U)
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hden : ∀ r : Fin 4, b₀ - b₁ * (k r : ℝ) ≠ 0)
    (hb : ∀ r : Fin 4, |b₀ - b₁ * (k r : ℝ)| ≤ 2 * U)
    (hJ : ∀ r : Fin 4, |(j r : ℝ) - invJ a₀ a₁ b₀ b₁ (k r : ℝ)| ≤ lam)
    (hsmall : 48 * U ^ 2 * B * lam < 1) :
    (MobiusDivisors.hitMatrix k j).det = 0 := by
  refine hitMatrix_det_eq_zero_of_small_evalF (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (U := U) (B := B) (ρ := 2 * U * lam) k j hk hj
    (fun r => abs_evalF_le_of_abs_sub_invJ (hden r) (hb r) (hJ r)) ?_
  have heq : 24 * U * B * (2 * U * lam) = 48 * U ^ 2 * B * lam := by ring
  linarith

/-! ### 5. Signed divisor bounds via `NearMobius` and `MobiusDivisors` -/

/-- Helper: extracting three pairwise distinct elements from any `Finset` of cardinality `≥ 3`. -/
private lemma exists_three_distinct_of_card_ge_three {α : Type*} [DecidableEq α]
    {S : Finset α} (hcard : 3 ≤ S.card) :
    ∃ x₀ ∈ S, ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ := by
  have hpos0 : 0 < S.card := by omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos0
  have hcard1 : (S.erase x₀).card = S.card - 1 := Finset.card_erase_of_mem hx₀
  have hpos1 : 0 < (S.erase x₀).card := by omega
  obtain ⟨x₁, hx₁'⟩ := Finset.card_pos.mp hpos1
  have ⟨hx₁₀, hx₁⟩ := Finset.mem_erase.mp hx₁'
  have hcard2 : ((S.erase x₀).erase x₁).card = (S.erase x₀).card - 1 :=
    Finset.card_erase_of_mem hx₁'
  have hpos2 : 0 < ((S.erase x₀).erase x₁).card := by omega
  obtain ⟨x₂, hx₂''⟩ := Finset.card_pos.mp hpos2
  have ⟨hx₂₁, hx₂'⟩ := Finset.mem_erase.mp hx₂''
  have ⟨hx₂₀, hx₂⟩ := Finset.mem_erase.mp hx₂'
  exact ⟨x₀, hx₀, x₁, hx₁, x₂, hx₂, hx₁₀.symm, hx₂₀.symm, hx₂₁.symm⟩

/-- Polynomial magnitude bound on the Cramer discriminant `D` when `0 ≤ kᵢ ≤ U` and `0 ≤ jᵢ ≤ B`. -/
theorem abs_discriminant_le_cube {k₀ k₁ k₂ j₀ j₁ j₂ : ℤ} {U B : ℝ}
    (hk₀0 : (0 : ℤ) ≤ k₀) (hk₀U : (k₀ : ℝ) ≤ U)
    (hk₁0 : (0 : ℤ) ≤ k₁) (hk₁U : (k₁ : ℝ) ≤ U)
    (hk₂0 : (0 : ℤ) ≤ k₂) (hk₂U : (k₂ : ℝ) ≤ U)
    (hj₀0 : (0 : ℤ) ≤ j₀) (hj₀B : (j₀ : ℝ) ≤ B)
    (hj₁0 : (0 : ℤ) ≤ j₁) (hj₁B : (j₁ : ℝ) ≤ B)
    (hj₂0 : (0 : ℤ) ≤ j₂) (hj₂B : (j₂ : ℝ) ≤ B) :
    ((((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
      (j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁)).natAbs : ℕ) : ℝ) ≤ U ^ 3 * B ^ 3 := by
  have hk0' : (0 : ℝ) ≤ k₀ := Int.cast_nonneg.mpr hk₀0
  have hk1' : (0 : ℝ) ≤ k₁ := Int.cast_nonneg.mpr hk₁0
  have hk2' : (0 : ℝ) ≤ k₂ := Int.cast_nonneg.mpr hk₂0
  have hj0' : (0 : ℝ) ≤ j₀ := Int.cast_nonneg.mpr hj₀0
  have hj1' : (0 : ℝ) ≤ j₁ := Int.cast_nonneg.mpr hj₁0
  have hj2' : (0 : ℝ) ≤ j₂ := Int.cast_nonneg.mpr hj₂0
  have hU : 0 ≤ U := le_trans hk0' hk₀U
  have hB : 0 ≤ B := le_trans hj0' hj₀B
  have dk10 : |(k₁ : ℝ) - k₀| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have dk20 : |(k₂ : ℝ) - k₀| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have dk21 : |(k₂ : ℝ) - k₁| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have dj10 : |(j₁ : ℝ) - j₀| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have dj20 : |(j₂ : ℝ) - j₀| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have dj21 : |(j₂ : ℝ) - j₁| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcast :
      ((((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
        (j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁)).natAbs : ℕ) : ℝ) =
      |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| *
        |(j₁ : ℝ) - j₀| * |(j₂ : ℝ) - j₀| * |(j₂ : ℝ) - j₁| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    push_cast
    simp only [abs_mul]
  rw [hcast]
  have hkprod : |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| ≤ U ^ 3 := by
    have h12 : |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| ≤ U * U :=
      mul_le_mul dk10 dk20 (abs_nonneg _) hU
    calc
      |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|
          ≤ (U * U) * U := mul_le_mul h12 dk21 (abs_nonneg _) (mul_nonneg hU hU)
      _ = U ^ 3 := by ring
  have hjprod : |(j₁ : ℝ) - j₀| * |(j₂ : ℝ) - j₀| * |(j₂ : ℝ) - j₁| ≤ B ^ 3 := by
    have h12 : |(j₁ : ℝ) - j₀| * |(j₂ : ℝ) - j₀| ≤ B * B :=
      mul_le_mul dj10 dj20 (abs_nonneg _) hB
    calc
      |(j₁ : ℝ) - j₀| * |(j₂ : ℝ) - j₀| * |(j₂ : ℝ) - j₁|
          ≤ (B * B) * B := mul_le_mul h12 dj21 (abs_nonneg _) (mul_nonneg hB hB)
      _ = B ^ 3 := by ring
  calc
    |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| *
        |(j₁ : ℝ) - j₀| * |(j₂ : ℝ) - j₀| * |(j₂ : ℝ) - j₁|
        = (|(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|) *
          (|(j₁ : ℝ) - j₀| * |(j₂ : ℝ) - j₀| * |(j₂ : ℝ) - j₁|) := by ring
    _ ≤ U ^ 3 * B ^ 3 :=
      mul_le_mul hkprod hjprod (by positivity) (by positivity)

/-- Polynomial magnitude bounds on the four Cramer coefficients `(α, β, γ, δ)` extracted from
three anchor hits with `|kᵢ| ≤ U`, `|jᵢ| ≤ B`. -/
theorem abs_cramer_coeffs_le {k₀ k₁ k₂ j₀ j₁ j₂ : ℤ} {U B : ℝ}
    (hk₀ : |(k₀ : ℝ)| ≤ U) (hk₁ : |(k₁ : ℝ)| ≤ U) (hk₂ : |(k₂ : ℝ)| ≤ U)
    (hj₀ : |(j₀ : ℝ)| ≤ B) (hj₁ : |(j₁ : ℝ)| ≤ B) (hj₂ : |(j₂ : ℝ)| ≤ B) :
    |(MobiusDivisors.cramerGamma k₀ j₀ k₁ j₁ k₂ j₂ : ℝ)| ≤ 6 * U * B ∧
    |(MobiusDivisors.cramerDelta k₀ j₀ k₁ j₁ k₂ j₂ : ℝ)| ≤ 6 * U ^ 2 * B ∧
    |(MobiusDivisors.cramerAlpha k₀ j₀ k₁ j₁ k₂ j₂ : ℝ)| ≤ 6 * U * B ^ 2 ∧
    |(MobiusDivisors.cramerBeta k₀ j₀ k₁ j₁ k₂ j₂ : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 := by
  have hU : 0 ≤ U := le_trans (abs_nonneg _) hk₀
  have hB : 0 ≤ B := le_trans (abs_nonneg _) hj₀
  have hkj : ∀ {x y : ℝ}, |x| ≤ U → |y| ≤ B → |x * y| ≤ U * B := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hU
  have hsum6 : ∀ {t₁ t₂ t₃ t₄ t₅ t₆ M : ℝ},
      |t₁| ≤ M → |t₂| ≤ M → |t₃| ≤ M → |t₄| ≤ M → |t₅| ≤ M → |t₆| ≤ M →
      |t₁ + t₂ + t₃ + t₄ + t₅ + t₆| ≤ 6 * M := by
    intro t₁ t₂ t₃ t₄ t₅ t₆ M h1 h2 h3 h4 h5 h6
    have a1 := abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅) t₆
    have a2 := abs_add_le (t₁ + t₂ + t₃ + t₄) t₅
    have a3 := abs_add_le (t₁ + t₂ + t₃) t₄
    have a4 := abs_add_le (t₁ + t₂) t₃
    have a5 := abs_add_le t₁ t₂
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hform :
        (MobiusDivisors.cramerGamma k₀ j₀ k₁ j₁ k₂ j₂ : ℝ) =
          (k₁ : ℝ) * j₂ + (-(k₁ * j₀)) + (-(k₀ * j₂)) +
            (-(k₂ * j₁)) + k₂ * j₀ + k₀ * j₁ := by
      rw [MobiusDivisors.cramerGamma_eq]
      push_cast; ring
    rw [hform, show 6 * U * B = 6 * (U * B) by ring]
    refine hsum6 (hkj hk₁ hj₂) ?_ ?_ ?_ (hkj hk₂ hj₀) (hkj hk₀ hj₁) <;>
      rw [abs_neg] <;> exact hkj ‹_› ‹_›
  · have hform :
        (MobiusDivisors.cramerDelta k₀ j₀ k₁ j₁ k₂ j₂ : ℝ) =
          (-((k₁ : ℝ) * (k₂ * j₂))) + (k₁ * (k₀ * j₀)) + (k₀ * (k₂ * j₂)) +
            (k₂ * (k₁ * j₁)) + (-(k₂ * (k₀ * j₀))) + (-(k₀ * (k₁ * j₁))) := by
      have hint : MobiusDivisors.cramerDelta k₀ j₀ k₁ j₁ k₂ j₂ =
          -(k₁ * (k₂ * j₂)) + k₁ * (k₀ * j₀) + k₀ * (k₂ * j₂) +
            k₂ * (k₁ * j₁) - k₂ * (k₀ * j₀) - k₀ * (k₁ * j₁) := by
        simp [MobiusDivisors.cramerDelta, MobiusDivisors.minor3, Matrix.det_fin_three,
          MobiusDivisors.threeHitMatrix, MobiusDivisors.hitRow, Fin.succAbove]
        ring
      rw [hint]; push_cast; ring
    rw [hform, show 6 * U ^ 2 * B = 6 * (U ^ 2 * B) by ring]
    have hkkj : ∀ {x y z : ℝ}, |x| ≤ U → |y| ≤ U → |z| ≤ B → |x * (y * z)| ≤ U ^ 2 * B := by
      intro x y z hx hy hz
      rw [abs_mul, abs_mul]
      calc
        |x| * (|y| * |z|) ≤ U * (U * B) :=
          mul_le_mul hx (mul_le_mul hy hz (abs_nonneg _) hU) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hU
        _ = U ^ 2 * B := by ring
    refine hsum6 ?_ (hkkj hk₁ hk₀ hj₀) (hkkj hk₀ hk₂ hj₂) (hkkj hk₂ hk₁ hj₁) ?_ ?_ <;>
      rw [abs_neg] <;> exact hkkj ‹_› ‹_› ‹_›
  · have hform :
        (MobiusDivisors.cramerAlpha k₀ j₀ k₁ j₁ k₂ j₂ : ℝ) =
          (-((j₁ : ℝ) * (k₂ * j₂))) + (j₁ * (k₀ * j₀)) + (j₀ * (k₂ * j₂)) +
            (j₂ * (k₁ * j₁)) + (-(j₂ * (k₀ * j₀))) + (-(j₀ * (k₁ * j₁))) := by
      have hint : MobiusDivisors.cramerAlpha k₀ j₀ k₁ j₁ k₂ j₂ =
          -(j₁ * (k₂ * j₂)) + j₁ * (k₀ * j₀) + j₀ * (k₂ * j₂) +
            j₂ * (k₁ * j₁) - j₂ * (k₀ * j₀) - j₀ * (k₁ * j₁) := by
        simp [MobiusDivisors.cramerAlpha, MobiusDivisors.minor3, Matrix.det_fin_three,
          MobiusDivisors.threeHitMatrix, MobiusDivisors.hitRow, Fin.succAbove]
        ring
      rw [hint]; push_cast; ring
    rw [hform, show 6 * U * B ^ 2 = 6 * (U * B ^ 2) by ring]
    have hjkj : ∀ {x y z : ℝ}, |x| ≤ B → |y| ≤ U → |z| ≤ B → |x * (y * z)| ≤ U * B ^ 2 := by
      intro x y z hx hy hz
      rw [abs_mul, abs_mul]
      calc
        |x| * (|y| * |z|) ≤ B * (U * B) :=
          mul_le_mul hx (mul_le_mul hy hz (abs_nonneg _) hU) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
        _ = U * B ^ 2 := by ring
    refine hsum6 ?_ (hjkj hj₁ hk₀ hj₀) (hjkj hj₀ hk₂ hj₂) (hjkj hj₂ hk₁ hj₁) ?_ ?_ <;>
      rw [abs_neg] <;> exact hjkj ‹_› ‹_› ‹_›
  · have hform :
        (MobiusDivisors.cramerBeta k₀ j₀ k₁ j₁ k₂ j₂ : ℝ) =
          ((k₀ : ℝ) * j₁ * (k₂ * j₂)) + (-(k₀ * j₂ * (k₁ * j₁))) +
            (-(k₁ * j₀ * (k₂ * j₂))) + (k₁ * j₂ * (k₀ * j₀)) +
            (k₂ * j₀ * (k₁ * j₁)) + (-(k₂ * j₁ * (k₀ * j₀))) := by
      have hint : MobiusDivisors.cramerBeta k₀ j₀ k₁ j₁ k₂ j₂ =
          k₀ * j₁ * (k₂ * j₂) - k₀ * j₂ * (k₁ * j₁) -
            k₁ * j₀ * (k₂ * j₂) + k₁ * j₂ * (k₀ * j₀) +
            k₂ * j₀ * (k₁ * j₁) - k₂ * j₁ * (k₀ * j₀) := by
        simp [MobiusDivisors.cramerBeta, MobiusDivisors.minor3, Matrix.det_fin_three,
          MobiusDivisors.threeHitMatrix, MobiusDivisors.hitRow]
        ring
      rw [hint]; push_cast; ring
    rw [hform, show 6 * U ^ 2 * B ^ 2 = 6 * (U ^ 2 * B ^ 2) by ring]
    have hkjkj : ∀ {x₁ y₁ x₂ y₂ : ℝ},
        |x₁| ≤ U → |y₁| ≤ B → |x₂| ≤ U → |y₂| ≤ B →
        |x₁ * y₁ * (x₂ * y₂)| ≤ U ^ 2 * B ^ 2 := by
      intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
      rw [abs_mul, abs_mul, abs_mul]
      calc
        |x₁| * |y₁| * (|x₂| * |y₂|) ≤ (U * B) * (U * B) :=
          mul_le_mul (mul_le_mul hx₁ hy₁ (abs_nonneg _) hU)
            (mul_le_mul hx₂ hy₂ (abs_nonneg _) hU)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hU hB)
        _ = U ^ 2 * B ^ 2 := by ring
    refine hsum6 (hkjkj hk₀ hj₁ hk₂ hj₂) ?_ ?_ (hkjkj hk₁ hj₂ hk₀ hj₀) (hkjkj hk₂ hj₀ hk₁ hj₁) ?_ <;>
      rw [abs_neg] <;> exact hkjkj ‹_› ‹_› ‹_› ‹_›

/-- **Main Inverse-Grid Divisor Bound (via `NearMobius.card_le_two_mul_divisors_of_near_mobius`)**:
combines quantitative noncollinearity with the existing `sprint/NearMobius.lean` signed divisor
theorem applied directly to the inverse curve `j = J(k) = -(a₀ + a₁ k) / (b₀ - b₁ k)`. -/
theorem card_le_two_mul_divisors_of_inverse_grid_nearMobius
    {a₀ a₁ b₀ b₁ U B lam : ℝ} (hb₁ : 1 ≤ |b₁|)
    (S : Finset ℤ) (j : ℤ → ℤ)
    (hB : 1 ≤ B)
    (hk : ∀ k ∈ S, |(k : ℝ)| ≤ U)
    (hj : ∀ k ∈ S, |(j k : ℝ)| ≤ B)
    (hden : ∀ k ∈ S, b₀ - b₁ * (k : ℝ) ≠ 0)
    (hb : ∀ k ∈ S, |b₀ - b₁ * (k : ℝ)| ≤ 2 * U)
    (hJ : ∀ k ∈ S, |(j k : ℝ) - invJ a₀ a₁ b₀ b₁ (k : ℝ)| ≤ lam)
    (hsmall : 48 * U ^ 2 * (B + lam) * lam < 1)
    {k₀ k₁ k₂ : ℤ} (h0 : k₀ ∈ S) (h1 : k₁ ∈ S) (h2 : k₂ ∈ S)
    (hk01 : k₀ ≠ k₁) (hk02 : k₀ ≠ k₂) (hk12 : k₁ ≠ k₂)
    (hj01 : j k₀ ≠ j k₁) (hj02 : j k₀ ≠ j k₂) (hj12 : j k₁ ≠ j k₂) :
    S.card ≤ 2 * (Nat.divisors
      ((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
        (j k₁ - j k₀) * (j k₂ - j k₀) * (j k₂ - j k₁)).natAbs).card := by
  have hlam : 0 ≤ lam := le_trans (abs_nonneg _) (hJ k₀ h0)
  have hK : |(k₁ : ℝ) - k₀| ≤ 2 * U := by
    calc
      |(k₁ : ℝ) - k₀| ≤ |(k₁ : ℝ)| + |(k₀ : ℝ)| := abs_sub _ _
      _ ≤ U + U := add_le_add (hk k₁ h1) (hk k₀ h0)
      _ = 2 * U := by ring
  have h8 : 4 * (2 * U) * U * lam < 1 := by
    have hU2 : 0 ≤ U ^ 2 := sq_nonneg U
    nlinarith
  have hnc : (k₁ - k₀) * (j k₂ - j k₀) ≠ (k₂ - k₀) * (j k₁ - j k₀) :=
    noncollinear_of_small_invJ hb₁ hk01 hk02 hk12 hj01 hK
      (hden k₀ h0) (hden k₁ h1) (hden k₂ h2)
      (hb k₀ h0) (hb k₁ h1) (hb k₂ h2)
      (hJ k₀ h0) (hJ k₁ h1) (hJ k₂ h2) h8
  refine NearMobius.card_le_two_mul_divisors_of_near_mobius
    (p₀ := -a₀) (p₁ := -a₁) (q₀ := b₀) (q₁ := -b₁)
    (B := U) (A := B + lam) (δ := lam)
    S j (fun k => invJ a₀ a₁ b₀ b₁ (k : ℝ))
    ?_ ?_ hk ?_ ?_ ?_ hsmall h0 h1 h2 hk01 hk02 hk12 hj01 hj02 hj12 hnc
  · intro k hkS
    have hrew : b₀ + -b₁ * (k : ℝ) = b₀ - b₁ * (k : ℝ) := by ring
    rw [hrew]
    exact hden k hkS
  · intro k _
    exact invJ_eq_mobius a₀ a₁ b₀ b₁ (k : ℝ)
  · intro k hkS
    calc
      |invJ a₀ a₁ b₀ b₁ (k : ℝ)|
          = |(j k : ℝ) - ((j k : ℝ) - invJ a₀ a₁ b₀ b₁ (k : ℝ))| := by ring_nf
      _ ≤ |(j k : ℝ)| + |(j k : ℝ) - invJ a₀ a₁ b₀ b₁ (k : ℝ)| := abs_sub _ _
      _ ≤ B + lam := add_le_add (hj k hkS) (hJ k hkS)
  · intro k hkS
    linarith [hj k hkS]
  · intro k hkS
    rw [abs_sub_comm]
    exact hJ k hkS

/-- **Main Inverse-Grid Divisor Bound (sharper `48 * U ^ 2 * B * λ < 1` via column replacement)**:
combines quantitative noncollinearity and the column-replacement determinant bound with
`MobiusDivisors.card_le_two_mul_divisors_of_det_zero`. -/
theorem card_le_two_mul_divisors_of_inverse_grid_exact48
    {a₀ a₁ b₀ b₁ U B lam : ℝ} (hb₁ : 1 ≤ |b₁|)
    (S : Finset ℤ) (j : ℤ → ℤ)
    (hB : 1 ≤ B)
    (hk : ∀ k ∈ S, |(k : ℝ)| ≤ U)
    (hj : ∀ k ∈ S, |(j k : ℝ)| ≤ B)
    (hden : ∀ k ∈ S, b₀ - b₁ * (k : ℝ) ≠ 0)
    (hb : ∀ k ∈ S, |b₀ - b₁ * (k : ℝ)| ≤ 2 * U)
    (hJ : ∀ k ∈ S, |(j k : ℝ) - invJ a₀ a₁ b₀ b₁ (k : ℝ)| ≤ lam)
    (hsmall : 48 * U ^ 2 * B * lam < 1)
    {k₀ k₁ k₂ : ℤ} (h0 : k₀ ∈ S) (h1 : k₁ ∈ S) (h2 : k₂ ∈ S)
    (hk01 : k₀ ≠ k₁) (hk02 : k₀ ≠ k₂) (hk12 : k₁ ≠ k₂)
    (hj01 : j k₀ ≠ j k₁) (hj02 : j k₀ ≠ j k₂) (hj12 : j k₁ ≠ j k₂) :
    S.card ≤ 2 * (Nat.divisors
      ((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
        (j k₁ - j k₀) * (j k₂ - j k₀) * (j k₂ - j k₁)).natAbs).card := by
  have hlam : 0 ≤ lam := le_trans (abs_nonneg _) (hJ k₀ h0)
  have hK : |(k₁ : ℝ) - k₀| ≤ 2 * U := by
    calc
      |(k₁ : ℝ) - k₀| ≤ |(k₁ : ℝ)| + |(k₀ : ℝ)| := abs_sub _ _
      _ ≤ U + U := add_le_add (hk k₁ h1) (hk k₀ h0)
      _ = 2 * U := by ring
  have h8 : 4 * (2 * U) * U * lam < 1 := by
    have hU2 : 0 ≤ U ^ 2 := sq_nonneg U
    nlinarith
  have hnc : (k₁ - k₀) * (j k₂ - j k₀) ≠ (k₂ - k₀) * (j k₁ - j k₀) :=
    noncollinear_of_small_invJ hb₁ hk01 hk02 hk12 hj01 hK
      (hden k₀ h0) (hden k₁ h1) (hden k₂ h2)
      (hb k₀ h0) (hb k₁ h1) (hb k₂ h2)
      (hJ k₀ h0) (hJ k₁ h1) (hJ k₂ h2) h8
  refine MobiusDivisors.card_le_two_mul_divisors_of_det_zero S j
    hk01 hk02 hk12 hj01 hj02 hj12 hnc ?_
  intro k hkS
  rw [MobiusDivisors.hitMatrix4_eq_hitMatrix]
  refine hitMatrix_det_eq_zero_of_small_invJ (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    hb₁ ![k₀, k₁, k₂, k] ![j k₀, j k₁, j k₂, j k] ?_ ?_ ?_ ?_ ?_ hsmall
  · intro r; fin_cases r <;> simp [hk k₀ h0, hk k₁ h1, hk k₂ h2, hk k hkS]
  · intro r; fin_cases r <;> simp [hj k₀ h0, hj k₁ h1, hj k₂ h2, hj k hkS]
  · intro r; fin_cases r <;> simp [hden k₀ h0, hden k₁ h1, hden k₂ h2, hden k hkS]
  · intro r; fin_cases r <;> simp [hb k₀ h0, hb k₁ h1, hb k₂ h2, hb k hkS]
  · intro r; fin_cases r <;> simp [hJ k₀ h0, hJ k₁ h1, hJ k₂ h2, hJ k hkS]

/-- **Full end-to-end "Invert the possible cut" theorem on a finite set of hit pairs `H` along
a single line** (combining uniqueness of `j`, uniqueness of `k`, quantitative noncollinearity,
`NearMobius.card_le_two_mul_divisors_of_near_mobius`, and polynomial discriminant bounds):

For any finite set `H : Finset (ℤ × ℤ)` of integer pairs `(k, j)` in `[0, U] × [0, B]`
passing assigned tests with `1 ≤ |b₁|`, `b₀ - b₁ k ≠ 0`, `|b₀ - b₁ k| ≤ 2 U`,
`|j - J(k)| ≤ λ`, normalized denominator `|a₁ - j b₁| ≥ 1`, `1 ≤ U`, `1 ≤ B`, `0 ≤ λ`, and
`48 U² (B + λ) λ < 1`:
1. Each cut `k` has at most one `j` in `H` (`Prod.fst` is injective on `H`).
2. Each `j` has at most one cut `k` in `H` (`Prod.snd` is injective on `H`).
3. Any three distinct pairs in `H` are noncollinear.
4. Either `H.card ≤ 2`, or there exist integer coefficients `(c, d, e, f)` of polynomial
   magnitude with `c ≠ 0`, `D = c * f - e * d ≠ 0`, `D.natAbs ≤ U³ B³`, every `(k, j) ∈ H`
   satisfying `(c * k + d) * j = e * k + f`, and `H.card ≤ 2 * (Nat.divisors D.natAbs).card`. -/
theorem invert_possible_cut_hit_pairs_nearMobius
    {a₀ a₁ b₀ b₁ U B lam : ℝ} (hb₁ : 1 ≤ |b₁|)
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hlam : 0 ≤ lam)
    (H : Finset (ℤ × ℤ))
    (hk0 : ∀ p ∈ H, (0 : ℤ) ≤ p.1)
    (hkU : ∀ p ∈ H, (p.1 : ℝ) ≤ U)
    (hj0 : ∀ p ∈ H, (0 : ℤ) ≤ p.2)
    (hjB : ∀ p ∈ H, (p.2 : ℝ) ≤ B)
    (hden : ∀ p ∈ H, b₀ - b₁ * (p.1 : ℝ) ≠ 0)
    (hb : ∀ p ∈ H, |b₀ - b₁ * (p.1 : ℝ)| ≤ 2 * U)
    (hJ : ∀ p ∈ H, |(p.2 : ℝ) - invJ a₀ a₁ b₀ b₁ (p.1 : ℝ)| ≤ lam)
    (hZ : ∀ p ∈ H, 1 ≤ |a₁ - (p.2 : ℝ) * b₁|)
    (hsmall : 48 * U ^ 2 * (B + lam) * lam < 1) :
    (∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H, ∀ q ∈ H, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H, ∀ p₁ ∈ H, ∀ p₂ ∈ H,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H.card ≤ 2 ∨
      ∃ c d e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d ≠ 0 ∧
        ((c * f - e * d).natAbs : ℝ) ≤ U ^ 3 * B ^ 3 ∧
        |(c : ℝ)| ≤ 6 * U * B ∧
        |(d : ℝ)| ≤ 6 * U ^ 2 * B ∧
        |(e : ℝ)| ≤ 6 * U * B ^ 2 ∧
        |(f : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 ∧
        (∀ p ∈ H, (c * p.1 + d) * p.2 = e * p.1 + f) ∧
        H.card ≤ 2 * (Nat.divisors (c * f - e * d).natAbs).card) := by
  have hU2 : 1 ≤ U ^ 2 := by nlinarith
  have hUB : 1 ≤ U ^ 2 * (B + lam) := by nlinarith
  have hU_le_UB : U ≤ U ^ 2 * (B + lam) := by nlinarith
  have hU2_le_UB : U ^ 2 ≤ U ^ 2 * (B + lam) := by nlinarith
  have h2lam : 2 * lam < 1 := by nlinarith
  have h4Ulam : 2 * (2 * U * lam) < 1 := by nlinarith
  have h6U2lam : 6 * U ^ 2 * lam < 1 := by nlinarith
  have hk_abs : ∀ p ∈ H, |(p.1 : ℝ)| ≤ U := fun p hp => by
    have hp0 : (0 : ℝ) ≤ (p.1 : ℝ) := Int.cast_nonneg.mpr (hk0 p hp)
    exact abs_le.mpr ⟨by linarith, hkU p hp⟩
  have hj_abs : ∀ p ∈ H, |(p.2 : ℝ)| ≤ B := fun p hp => by
    have hp0 : (0 : ℝ) ≤ (p.2 : ℝ) := Int.cast_nonneg.mpr (hj0 p hp)
    exact abs_le.mpr ⟨by linarith, hjB p hp⟩
  have hinj_fst : ∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 → p = q := by
    intro p hp q hq hk_eq
    have hj_eq : p.2 = q.2 := by
      have hJp := hJ p hp
      have hJq := hJ q hq
      rw [← hk_eq] at hJq
      exact unique_j_of_abs_sub_le hJp hJq h2lam
    exact Prod.ext hk_eq hj_eq
  have hinj_snd : ∀ p ∈ H, ∀ q ∈ H, p.2 = q.2 → p = q := by
    intro p hp q hq hj_eq
    have hk_eq : p.1 = q.1 := by
      have hFp : |evalF a₀ a₁ b₀ b₁ (p.1 : ℝ) (p.2 : ℝ)| ≤ 2 * U * lam :=
        abs_evalF_le_of_abs_sub_invJ (hden p hp) (hb p hp) (hJ p hp)
      have hFq : |evalF a₀ a₁ b₀ b₁ (q.1 : ℝ) (p.2 : ℝ)| ≤ 2 * U * lam := by
        rw [hj_eq]
        exact abs_evalF_le_of_abs_sub_invJ (hden q hq) (hb q hq) (hJ q hq)
      exact unique_k_of_evalF (hZ p hp) hFp hFq h4Ulam
    exact Prod.ext hk_eq hj_eq
  have hnoncol : ∀ p₀ ∈ H, ∀ p₁ ∈ H, ∀ p₂ ∈ H,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2) := by
    intro p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
    have hk01 : p₀.1 ≠ p₁.1 := fun h => h01 (hinj_fst p₀ hp₀ p₁ hp₁ h)
    have hk02 : p₀.1 ≠ p₂.1 := fun h => h02 (hinj_fst p₀ hp₀ p₂ hp₂ h)
    have hk12 : p₁.1 ≠ p₂.1 := fun h => h12 (hinj_fst p₁ hp₁ p₂ hp₂ h)
    have hj01 : p₀.2 ≠ p₁.2 := fun h => h01 (hinj_snd p₀ hp₀ p₁ hp₁ h)
    exact noncollinear_of_small_invJ_unitInterval hb₁ hk01 hk02 hk12 hj01
      (hk0 p₀ hp₀) (hkU p₀ hp₀) (hk0 p₁ hp₁) (hkU p₁ hp₁)
      (hden p₀ hp₀) (hden p₁ hp₁) (hden p₂ hp₂)
      (hb p₀ hp₀) (hb p₁ hp₁) (hb p₂ hp₂)
      (hJ p₀ hp₀) (hJ p₁ hp₁) (hJ p₂ hp₂) h6U2lam
  refine ⟨hinj_fst, hinj_snd, hnoncol, ?_⟩
  by_cases hcard : H.card ≤ 2
  · exact Or.inl hcard
  · right
    classical
    have hge3 : 3 ≤ H.card := by omega
    let S : Finset ℤ := H.image Prod.fst
    have hcardS : S.card = H.card := Finset.card_image_of_injOn (fun p hp q hq h => hinj_fst p hp q hq h)
    let jFn : ℤ → ℤ := fun k =>
      if h : ∃ j, (k, j) ∈ H then Classical.choose h else 0
    have hmem_pair : ∀ k ∈ S, (k, jFn k) ∈ H := by
      intro k hkS
      rcases Finset.mem_image.mp hkS with ⟨p, hpH, rfl⟩
      have hex : ∃ j, (p.1, j) ∈ H := ⟨p.2, hpH⟩
      have hspec : (p.1, Classical.choose hex) ∈ H := Classical.choose_spec hex
      simpa [jFn, hex] using hspec
    have hjFn_eq : ∀ p ∈ H, jFn p.1 = p.2 := by
      intro p hpH
      have hkS : p.1 ∈ S := Finset.mem_image_of_mem Prod.fst hpH
      have hmem := hmem_pair p.1 hkS
      have hpeq := hinj_fst (p.1, jFn p.1) hmem p hpH rfl
      exact congrArg Prod.snd hpeq
    obtain ⟨k₀, hk₀S, k₁, hk₁S, k₂, hk₂S, hk01, hk02, hk12⟩ :=
      exists_three_distinct_of_card_ge_three (by omega : 3 ≤ S.card)
    have hp₀ : (k₀, jFn k₀) ∈ H := hmem_pair k₀ hk₀S
    have hp₁ : (k₁, jFn k₁) ∈ H := hmem_pair k₁ hk₁S
    have hp₂ : (k₂, jFn k₂) ∈ H := hmem_pair k₂ hk₂S
    have hj01 : jFn k₀ ≠ jFn k₁ := fun h => hk01 (congrArg Prod.fst (hinj_snd _ hp₀ _ hp₁ h))
    have hj02 : jFn k₀ ≠ jFn k₂ := fun h => hk02 (congrArg Prod.fst (hinj_snd _ hp₀ _ hp₂ h))
    have hj12 : jFn k₁ ≠ jFn k₂ := fun h => hk12 (congrArg Prod.fst (hinj_snd _ hp₁ _ hp₂ h))
    have hnc : (k₁ - k₀) * (jFn k₂ - jFn k₀) ≠ (k₂ - k₀) * (jFn k₁ - jFn k₀) :=
      hnoncol _ hp₀ _ hp₁ _ hp₂
        (fun h => hk01 (congrArg Prod.fst h))
        (fun h => hk02 (congrArg Prod.fst h))
        (fun h => hk12 (congrArg Prod.fst h))
    have hdivS : S.card ≤ 2 * (Nat.divisors
        ((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
          (jFn k₁ - jFn k₀) * (jFn k₂ - jFn k₀) * (jFn k₂ - jFn k₁)).natAbs).card :=
      card_le_two_mul_divisors_of_inverse_grid_nearMobius
        (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
        hb₁ S jFn hB
        (fun k hkS => hk_abs _ (hmem_pair k hkS))
        (fun k hkS => hj_abs _ (hmem_pair k hkS))
        (fun k hkS => hden _ (hmem_pair k hkS))
        (fun k hkS => hb _ (hmem_pair k hkS))
        (fun k hkS => hJ _ (hmem_pair k hkS))
        hsmall hk₀S hk₁S hk₂S hk01 hk02 hk12 hj01 hj02 hj12
    have hdet : ∀ k ∈ S,
        (MobiusDivisors.hitMatrix4 k₀ (jFn k₀) k₁ (jFn k₁) k₂ (jFn k₂) k (jFn k)).det = 0 := by
      intro k hkS
      refine NearMobius.hitMatrix4_det_eq_zero_of_near_mobius
        (p₀ := -a₀) (p₁ := -a₁) (q₀ := b₀) (q₁ := -b₁)
        (B := U) (A := B + lam) (δ := lam)
        k₀ (jFn k₀) k₁ (jFn k₁) k₂ (jFn k₂) k (jFn k)
        (invJ a₀ a₁ b₀ b₁ k₀) (invJ a₀ a₁ b₀ b₁ k₁) (invJ a₀ a₁ b₀ b₁ k₂) (invJ a₀ a₁ b₀ b₁ k)
        ?_ ?_ ?_ ?_ ?_ ?_ hsmall
      · intro r
        have hden' : ∀ x ∈ S, b₀ + -b₁ * (x : ℝ) ≠ 0 := fun x hx => by
          have h := hden _ (hmem_pair x hx)
          convert h using 1
          ring
        fin_cases r
        · exact hden' k₀ hk₀S
        · exact hden' k₁ hk₁S
        · exact hden' k₂ hk₂S
        · exact hden' k hkS
      · intro r
        fin_cases r <;> simp [invJ_eq_mobius]
      · intro r
        fin_cases r <;> simp [hk_abs _ hp₀, hk_abs _ hp₁, hk_abs _ hp₂, hk_abs _ (hmem_pair k hkS)]
      · intro r
        have hyb : ∀ x ∈ S, |invJ a₀ a₁ b₀ b₁ (x : ℝ)| ≤ B + lam := fun x hx => by
          calc
            |invJ a₀ a₁ b₀ b₁ (x : ℝ)|
                = |(jFn x : ℝ) - ((jFn x : ℝ) - invJ a₀ a₁ b₀ b₁ (x : ℝ))| := by ring_nf
            _ ≤ |(jFn x : ℝ)| + |(jFn x : ℝ) - invJ a₀ a₁ b₀ b₁ (x : ℝ)| := abs_sub _ _
            _ ≤ B + lam := add_le_add (hj_abs _ (hmem_pair x hx)) (hJ _ (hmem_pair x hx))
        fin_cases r <;> simp [hyb k₀ hk₀S, hyb k₁ hk₁S, hyb k₂ hk₂S, hyb k hkS]
      · intro r
        have hzb : ∀ x ∈ S, |(jFn x : ℝ)| ≤ B + lam := fun x hx => by
          linarith [hj_abs _ (hmem_pair x hx)]
        fin_cases r <;> simp [hzb k₀ hk₀S, hzb k₁ hk₁S, hzb k₂ hk₂S, hzb k hkS]
      · intro r
        have hdb : ∀ x ∈ S, |invJ a₀ a₁ b₀ b₁ (x : ℝ) - (jFn x : ℝ)| ≤ lam := fun x hx => by
          rw [abs_sub_comm]; exact hJ _ (hmem_pair x hx)
        fin_cases r <;> simp [hdb k₀ hk₀S, hdb k₁ hk₁S, hdb k₂ hk₂S, hdb k hkS]
    have hcoeffs := abs_cramer_coeffs_le
      (hk_abs _ hp₀) (hk_abs _ hp₁) (hk_abs _ hp₂)
      (hj_abs _ hp₀) (hj_abs _ hp₁) (hj_abs _ hp₂)
    refine ⟨MobiusDivisors.cramerGamma k₀ (jFn k₀) k₁ (jFn k₁) k₂ (jFn k₂),
      MobiusDivisors.cramerDelta k₀ (jFn k₀) k₁ (jFn k₁) k₂ (jFn k₂),
      MobiusDivisors.cramerAlpha k₀ (jFn k₀) k₁ (jFn k₁) k₂ (jFn k₂),
      MobiusDivisors.cramerBeta k₀ (jFn k₀) k₁ (jFn k₁) k₂ (jFn k₂),
      ?_, ?_, ?_, hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2.1, hcoeffs.2.2.2, ?_, ?_⟩
    · rw [MobiusDivisors.cramerGamma_eq]; exact sub_ne_zero.mpr hnc
    · exact MobiusDivisors.cramer_discriminant_ne_zero hk01 hk02 hk12 hj01 hj02 hj12
    · rw [MobiusDivisors.cramer_discriminant_eq, Int.natAbs_neg]
      exact abs_discriminant_le_cube
        (hk0 _ hp₀) (hkU _ hp₀) (hk0 _ hp₁) (hkU _ hp₁) (hk0 _ hp₂) (hkU _ hp₂)
        (hj0 _ hp₀) (hjB _ hp₀) (hj0 _ hp₁) (hjB _ hp₁) (hj0 _ hp₂) (hjB _ hp₂)
    · intro p hpH
      have hkS : p.1 ∈ S := Finset.mem_image_of_mem Prod.fst hpH
      rw [← hjFn_eq p hpH]
      exact (MobiusDivisors.hitMatrix4_det_eq_zero_iff
        k₀ (jFn k₀) k₁ (jFn k₁) k₂ (jFn k₂) p.1 (jFn p.1)).mp (hdet p.1 hkS)
    · rw [MobiusDivisors.cramer_discriminant_eq, Int.natAbs_neg, ← hcardS]
      exact hdivS

/-- **End-to-end two-reference line theorem combining direction selection and the inverse-grid
signed divisor bound**:
Fix a direction `d ∈ {horiz, diag}` and a line `(c₀Base + d₀ j, c₁Base + d₁ j)` in the count
square. Every finite set `H : Finset (ℤ × ℤ)` of unresolved hits `(k, j) ∈ [0, U] × [0, B]`
assigned to direction `d` (so `chooseDir (v₀ - k) (w (v₁ - k)) = d` and
`|twoRefLineEval d ... k j| ≤ ε * A_k` with `A_k > 0`) satisfies coordinate uniqueness,
noncollinearity, and the signed divisor bound with `λ = 2 ε` and polynomial discriminant
`≤ U³ B³`. -/
theorem invert_possible_cut_twoRef_line
    (d : LineDir) {P_rest Z_rest c₀Base c₁Base v₀ v₁ w U B ε : ℝ}
    (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hZrest : 0 ≤ Z_rest)
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (H : Finset (ℤ × ℤ))
    (hk0 : ∀ p ∈ H, (0 : ℤ) ≤ p.1)
    (hkU : ∀ p ∈ H, (p.1 : ℝ) ≤ U)
    (hj0 : ∀ p ∈ H, (0 : ℤ) ≤ p.2)
    (hjB : ∀ p ∈ H, (p.2 : ℝ) ≤ B)
    (hc₀ : ∀ p ∈ H, 1 ≤ c₀Base + dirStepC0 d * (p.2 : ℝ))
    (hc₁ : ∀ p ∈ H, 0 ≤ c₁Base + dirStepC1 d * (p.2 : ℝ))
    (hv₀ : ∀ p ∈ H, |v₀ - (p.1 : ℝ)| ≤ U)
    (hv₁ : ∀ p ∈ H, |v₁ - (p.1 : ℝ)| ≤ U)
    (hdir : ∀ p ∈ H, chooseDir (v₀ - (p.1 : ℝ)) (w * (v₁ - (p.1 : ℝ))) = d)
    (hApos : ∀ p ∈ H, 0 < max |v₀ - (p.1 : ℝ)| |w * (v₁ - (p.1 : ℝ))|)
    (hF : ∀ p ∈ H,
      |twoRefLineEval d P_rest Z_rest c₀Base c₁Base v₀ v₁ w (p.1 : ℝ) (p.2 : ℝ)| ≤
        ε * max |v₀ - (p.1 : ℝ)| |w * (v₁ - (p.1 : ℝ))|)
    (hsmall : 48 * U ^ 2 * (B + 2 * ε) * (2 * ε) < 1) :
    (∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H, ∀ q ∈ H, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H, ∀ p₁ ∈ H, ∀ p₂ ∈ H,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H.card ≤ 2 ∨
      ∃ c d' e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d' ≠ 0 ∧
        ((c * f - e * d').natAbs : ℝ) ≤ U ^ 3 * B ^ 3 ∧
        (∀ p ∈ H, (c * p.1 + d') * p.2 = e * p.1 + f) ∧
        H.card ≤ 2 * (Nat.divisors (c * f - e * d').natAbs).card) := by
  set a₀ := lineA0 P_rest c₀Base c₁Base v₀ v₁ w
  set a₁ := lineA1 Z_rest c₀Base c₁Base w
  set b₀ := lineB0 d v₀ v₁ w
  set b₁ := lineB1 d w
  have hb₁_bnds := lineB1_bounds d hw0 hw1
  have hb₁ : 1 ≤ |b₁| := by
    rw [abs_of_nonneg (by linarith [hb₁_bnds.1])]
    exact hb₁_bnds.1
  have hinv : ∀ p ∈ H,
      b₀ - b₁ * (p.1 : ℝ) ≠ 0 ∧
        |(p.2 : ℝ) - invJ a₀ a₁ b₀ b₁ (p.1 : ℝ)| ≤ 2 * ε := by
    intro p hp
    have hslope_ge :
        max |v₀ - (p.1 : ℝ)| |w * (v₁ - (p.1 : ℝ))| / 2 ≤ |b₀ - b₁ * (p.1 : ℝ)| := by
      have h1 := abs_dirSlope_chooseDir_ge_half (v₀ - (p.1 : ℝ)) (w * (v₁ - (p.1 : ℝ)))
      rw [hdir p hp, ← line_slope_eq_dirSlope] at h1
      exact h1
    have hFp : |evalF a₀ a₁ b₀ b₁ (p.1 : ℝ) (p.2 : ℝ)| ≤
        ε * max |v₀ - (p.1 : ℝ)| |w * (v₁ - (p.1 : ℝ))| := by
      rw [← twoRefLineEval_eq_evalF]
      exact hF p hp
    exact abs_sub_invJ_le_of_evalF (hApos p hp) hslope_ge hFp
  have hZ : ∀ p ∈ H, 1 ≤ |a₁ - (p.2 : ℝ) * b₁| := by
    intro p hp
    have hneg := neg_k_slope_ge_one d hZrest (hc₀ p hp) (hc₁ p hp) (le_of_lt hw0)
    have h1 : 1 ≤ -(a₁ - (p.2 : ℝ) * b₁) := hneg
    calc
      (1 : ℝ) ≤ -(a₁ - (p.2 : ℝ) * b₁) := h1
      _ ≤ |-(a₁ - (p.2 : ℝ) * b₁)| := le_abs_self _
      _ = |a₁ - (p.2 : ℝ) * b₁| := abs_neg _
  have hres := invert_possible_cut_hit_pairs_nearMobius
    (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) (U := U) (B := B) (lam := 2 * ε)
    hb₁ hU hB (by linarith) H hk0 hkU hj0 hjB
    (fun p hp => (hinv p hp).1)
    (fun p hp => abs_line_slope_le_two_mul d (le_of_lt hw0) hw1 (hv₀ p hp) (hv₁ p hp))
    (fun p hp => (hinv p hp).2)
    hZ hsmall
  rcases hres with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with hle2 | ⟨c, d', e, f, hc, hD, hDle, _, _, _, _, hrel, hcard⟩
  · exact Or.inl hle2
  · exact Or.inr ⟨c, d', e, f, hc, hD, hDle, hrel, hcard⟩

end InverseGrid

#print axioms InverseGrid.abs_dirSlope_chooseDir_ge_half
#print axioms InverseGrid.unique_j_of_abs_sub_le
#print axioms InverseGrid.unique_k_of_evalF
#print axioms InverseGrid.abs_quad_lead_le_two_mul
#print axioms InverseGrid.abs_quad_lead_le_three_mul
#print axioms InverseGrid.quantitative_noncollinearity_lower_bound
#print axioms InverseGrid.noncollinear_of_small_evalF
#print axioms InverseGrid.noncollinear_of_small_invJ_unitInterval
#print axioms InverseGrid.hitMatrix_det_eq_zero_of_small_invJ
#print axioms InverseGrid.card_le_two_mul_divisors_of_inverse_grid_nearMobius
#print axioms InverseGrid.card_le_two_mul_divisors_of_inverse_grid_exact48
#print axioms InverseGrid.invert_possible_cut_hit_pairs_nearMobius
#print axioms InverseGrid.invert_possible_cut_twoRef_line
