import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CountReadout: Exact Continuous ReLU Readout of Integer Sums through Real Softmax

Formalizes Section 6 ("Reading integer sums through real softmax") of
`allprefix.md`:

1. **Continuous ReLU primitives**: `relu`, integer step indicator, unsigned and signed
   bit gates (`bitGate`, `signedBitGate`), and the continuous ramp (`ramp` and its
   nested-ReLU clamp form `clampedRamp`, proved equal everywhere on `ℝ`).
2. **Real softmax with reference position and quadratic affine-equality scores**:
   proves `1 / N ≤ Z ≤ 1`, `A = Z * (S + e)`, and `|e| ≤ N * V * exp (-G)`
   (with `|e| ≤ 1 / 16` for `G ≥ log (16 * N * V)`).
3. **High-to-low continuous ReLU digit extraction**:
   - `readoutReLUPerturbed` and `readoutReLU`: purely continuous ReLU + affine
     recursive algorithms (no `floor`, no `round`, no discontinuous real branching),
     proved `Continuous` on `ℝ × ℝ`.
   - Quantitative step and loop invariants under nonzero softmax leakage `e`,
     input perturbations `|A' - A| ≤ η`, `|Z' - Z| ≤ η`, initial error `δ_init`,
     and per-step local operation errors `δ_test`, `δ_D`, including the sharp
     coefficient bound `|P₀ - H - w + 1 / 2| ≤ P₀` (strengthening `(1 + 4 P₀) η`).
   - Exact recovery `readoutReLUPerturbed ... = (S : ℝ)` and `readoutReLU ... = (S : ℝ)`
     under explicit margin assumptions, specialized to Section 6's `α = 4 N`, `L = 2`,
     `|e| ≤ 1 / 16`, total test error `≤ 1 / (8 N)`, and to `Z = 1`.
4. **Functional recursive integer readout (`readoutInt`)**:
   returns `S : ℤ` directly from `(A, Z)` by high-to-low half-integer tests with no
   `floor`, proved equal to `S` and matching `readoutReLU` under the margin assumptions.
5. **End-to-end softmax-to-readout theorems**:
   connect `eqScore` + real softmax directly to `readoutReLUPerturbed`, `readoutReLU`,
   and `readoutInt`.
-/

namespace CountReadout

open Finset

/-! ## 1. Continuous ReLU Primitives, Bit Gates, and Ramps -/

/-- The rectified linear unit `ReLU(x) = max(x, 0)`. -/
def relu (x : ℝ) : ℝ := max x 0

/-- Continuous ramp equal to `0` on `(-∞, 0]` and `1` on `[1 / α, ∞)` for `α > 0`. -/
def ramp (α x : ℝ) : ℝ := relu (α * x) - relu (α * x - 1)

/-- Nested-ReLU clamped ramp `1 - ReLU(1 - ReLU(α x))` from Section 6. -/
def clampedRamp (α x : ℝ) : ℝ := 1 - relu (1 - relu (α * x))

/-- Unsigned ReLU bit gate `ReLU(x - L (1 - b))`, equal to `b * x` for `0 ≤ x ≤ L`, `b ∈ {0, 1}`. -/
def bitGate (L b x : ℝ) : ℝ := relu (x - L * (1 - b))

/-- Signed ReLU bit gate using positive and negative parts, equal to `b * x` for `|x| ≤ L`, `b ∈ {0, 1}`. -/
def signedBitGate (L b x : ℝ) : ℝ :=
  relu (x - L * (1 - b)) - relu (-x - L * (1 - b))

/-- ReLU step indicator `ReLU(x + 1) - ReLU(x)` for integer inputs. -/
def intStep (x : ℝ) : ℝ := relu (x + 1) - relu x

lemma relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

lemma relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

lemma relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

lemma relu_sub_relu_neg (x : ℝ) : relu x - relu (-x) = x := by
  unfold relu
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right hx, max_eq_left (by linarith)]
    ring

lemma relu_mul_of_nonneg {w x : ℝ} (hw : 0 ≤ w) : relu (w * x) = w * relu x := by
  unfold relu
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left (mul_nonneg hw hx), max_eq_left hx]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hw hx), max_eq_right hx, mul_zero]

lemma continuous_relu : Continuous relu :=
  continuous_id.max continuous_const

lemma intStep_int (z : ℤ) : intStep (z : ℝ) = if 0 ≤ z then 1 else 0 := by
  unfold intStep
  split_ifs with hz
  · have hz' : (0 : ℝ) ≤ (z : ℝ) := Int.cast_nonneg.mpr hz
    rw [relu_of_nonneg (by linarith), relu_of_nonneg hz']
    ring
  · have hz1 : z ≤ -1 := by omega
    have hz1' : (z : ℝ) ≤ -1 := by exact_mod_cast hz1
    rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
    ring

lemma bitGate_zero {L x : ℝ} (hx : x ≤ L) : bitGate L 0 x = 0 := by
  unfold bitGate
  rw [relu_of_nonpos (by linarith)]

lemma bitGate_one {L x : ℝ} (hx : 0 ≤ x) : bitGate L 1 x = x := by
  unfold bitGate
  have h : x - L * (1 - 1) = x := by ring
  rw [h, relu_of_nonneg hx]

lemma bitGate_eq_mul {L b x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) (hb : b = 0 ∨ b = 1) :
    bitGate L b x = b * x := by
  rcases hb with rfl | rfl
  · rw [bitGate_zero hxL, zero_mul]
  · rw [bitGate_one hx0, one_mul]

lemma bitGate_scale {w L b x : ℝ} (hw : 0 ≤ w) :
    bitGate (w * L) b (w * x) = w * bitGate L b x := by
  unfold bitGate
  have h : w * x - w * L * (1 - b) = w * (x - L * (1 - b)) := by ring
  rw [h, relu_mul_of_nonneg hw]

lemma signedBitGate_eq_mul {L b x : ℝ} (hx : |x| ≤ L) (hb : b = 0 ∨ b = 1) :
    signedBitGate L b x = b * x := by
  have hx1 : -L ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ L := (abs_le.mp hx).2
  unfold signedBitGate
  rcases hb with rfl | rfl
  · rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
    ring
  · have h1 : x - L * (1 - 1) = x := by ring
    have h2 : -x - L * (1 - 1) = -x := by ring
    rw [h1, h2, relu_sub_relu_neg, one_mul]

lemma continuous_bitGate (L : ℝ) : Continuous (fun p : ℝ × ℝ => bitGate L p.1 p.2) := by
  unfold bitGate
  exact continuous_relu.comp
    (continuous_snd.sub (continuous_const.mul (continuous_const.sub continuous_fst)))

lemma ramp_eq_min_max (α x : ℝ) : ramp α x = min 1 (max 0 (α * x)) := by
  unfold ramp relu
  rcases le_total (α * x) 0 with h0 | h0
  · rw [max_eq_right h0, max_eq_right (by linarith), max_eq_left h0, min_eq_right (by norm_num)]
    ring
  · rcases le_total (α * x) 1 with h1 | h1
    · rw [max_eq_left h0, max_eq_right (by linarith), max_eq_right h0, min_eq_right h1]
      ring
    · rw [max_eq_left h0, max_eq_left (by linarith), max_eq_right h0, min_eq_left h1]
      ring

lemma clampedRamp_eq_ramp (α x : ℝ) : clampedRamp α x = ramp α x := by
  rw [ramp_eq_min_max]
  unfold clampedRamp relu
  rcases le_total (α * x) 0 with h0 | h0
  · rw [max_eq_right h0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0),
        max_eq_left h0, min_eq_right (by norm_num)]
    ring
  · rcases le_total (α * x) 1 with h1 | h1
    · rw [max_eq_left h0, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - α * x),
          max_eq_right h0, min_eq_right h1]
      ring
    · rw [max_eq_left h0, max_eq_right (by linarith : 1 - α * x ≤ 0),
          max_eq_right h0, min_eq_left h1]
      ring

lemma ramp_zero_of_nonpos {α x : ℝ} (hα : 0 ≤ α) (hx : x ≤ 0) : ramp α x = 0 := by
  rw [ramp_eq_min_max]
  have hax : α * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hx
  rw [max_eq_left hax, min_eq_right (by norm_num)]

lemma ramp_one_of_ge_inv {α x : ℝ} (hα : 0 < α) (hx : 1 / α ≤ x) : ramp α x = 1 := by
  rw [ramp_eq_min_max]
  have hax : 1 ≤ α * x := by
    have h1 := mul_le_mul_of_nonneg_left hx hα.le
    rwa [mul_one_div_cancel hα.ne'] at h1
  rw [max_eq_right (by linarith), min_eq_left hax]

lemma ramp_bounds (α x : ℝ) : 0 ≤ ramp α x ∧ ramp α x ≤ 1 := by
  rw [ramp_eq_min_max]
  exact ⟨le_min (by norm_num) (le_max_left 0 _), min_le_left 1 _⟩

lemma continuous_ramp (α : ℝ) : Continuous (ramp α) := by
  unfold ramp
  exact (continuous_relu.comp (continuous_const.mul continuous_id)).sub
    (continuous_relu.comp ((continuous_const.mul continuous_id).sub continuous_const))

/-! ## 2. Real Softmax with Reference Position and Quadratic Equality Scores -/

section Softmax

section EqScore

variable {ι : Type*} [DecidableEq ι]

/-- Quadratic affine-equality test score `-G ∑_j L_j(i)²` on nonreference rows, `0` at `ref`. -/
def eqScore {q : ℕ} (G : ℝ) (ref : ι) (L : ι → Fin q → ℤ) (i : ι) : ℝ :=
  if i = ref then 0 else -G * ∑ j : Fin q, ((L i j : ℝ) ^ 2)

lemma eqScore_ref {q : ℕ} (G : ℝ) (ref : ι) (L : ι → Fin q → ℤ) :
    eqScore G ref L ref = 0 := if_pos rfl

lemma eqScore_nonpos {q : ℕ} {G : ℝ} (hG : 0 ≤ G) (ref : ι) (L : ι → Fin q → ℤ) (i : ι) :
    eqScore G ref L i ≤ 0 := by
  unfold eqScore
  split_ifs
  · exact le_rfl
  · have hsum : 0 ≤ ∑ j : Fin q, ((L i j : ℝ) ^ 2) :=
      sum_nonneg (fun j _ => sq_nonneg _)
    nlinarith

lemma eqScore_eq_zero_of_selected {q : ℕ} (G : ℝ) (ref : ι) (L : ι → Fin q → ℤ) {i : ι}
    (hsel : ∀ j : Fin q, L i j = 0) : eqScore G ref L i = 0 := by
  unfold eqScore
  split_ifs
  · rfl
  · simp [hsel]

lemma eqScore_le_neg_of_unselected {q : ℕ} {G : ℝ} (hG : 0 ≤ G) (ref : ι) (L : ι → Fin q → ℤ)
    {i : ι} (hiref : i ≠ ref) (hunsel : ∃ j : Fin q, L i j ≠ 0) :
    eqScore G ref L i ≤ -G := by
  unfold eqScore
  rw [if_neg hiref]
  rcases hunsel with ⟨j0, hj0⟩
  have hsq1 : (1 : ℝ) ≤ (L i j0 : ℝ) ^ 2 := by
    have hz : (1 : ℤ) ≤ (L i j0) ^ 2 := by
      have hcases : L i j0 ≤ -1 ∨ 1 ≤ L i j0 := by omega
      rcases hcases with h | h <;> nlinarith
    exact_mod_cast hz
  have hsum : (1 : ℝ) ≤ ∑ j : Fin q, ((L i j : ℝ) ^ 2) :=
    le_trans hsq1
      (single_le_sum (f := fun j : Fin q => ((L i j : ℝ) ^ 2)) (fun j _ => sq_nonneg _) (mem_univ j0))
  nlinarith

end EqScore

section Denom

variable {ι : Type*} [Fintype ι]

/-- Softmax denominator `∑_i exp(score i)`. -/
noncomputable def softmaxDenom (score : ι → ℝ) : ℝ :=
  ∑ i : ι, Real.exp (score i)

/-- Softmax mean of the reference indicator (`1` at `ref`, `0` elsewhere). -/
noncomputable def softmaxZ (score : ι → ℝ) (ref : ι) : ℝ :=
  Real.exp (score ref) / softmaxDenom score

lemma softmaxDenom_pos (score : ι → ℝ) (ref : ι) : 0 < softmaxDenom score := by
  unfold softmaxDenom
  exact lt_of_lt_of_le (Real.exp_pos (score ref))
    (single_le_sum (fun i _ => (Real.exp_pos (score i)).le) (mem_univ ref))

lemma one_le_softmaxDenom {score : ι → ℝ} {ref : ι} (href : score ref = 0) :
    1 ≤ softmaxDenom score := by
  unfold softmaxDenom
  have h1 : (1 : ℝ) = Real.exp (score ref) := by rw [href, Real.exp_zero]
  rw [h1]
  exact single_le_sum (fun i _ => (Real.exp_pos (score i)).le) (mem_univ ref)

lemma softmaxDenom_le_card {score : ι → ℝ} (hnonpos : ∀ i, score i ≤ 0) :
    softmaxDenom score ≤ (Fintype.card ι : ℝ) := by
  unfold softmaxDenom
  calc
    ∑ i : ι, Real.exp (score i) ≤ ∑ _i : ι, (1 : ℝ) :=
      sum_le_sum (fun i _ => Real.exp_le_one_iff.mpr (hnonpos i))
    _ = (Fintype.card ι : ℝ) := by simp

lemma softmaxZ_bounds {score : ι → ℝ} {ref : ι} (href : score ref = 0)
    (hnonpos : ∀ i, score i ≤ 0) :
    1 / (Fintype.card ι : ℝ) ≤ softmaxZ score ref ∧ softmaxZ score ref ≤ 1 := by
  have hden_pos : 0 < softmaxDenom score := softmaxDenom_pos score ref
  have hden_ge1 : 1 ≤ softmaxDenom score := one_le_softmaxDenom href
  have hden_le : softmaxDenom score ≤ (Fintype.card ι : ℝ) := softmaxDenom_le_card hnonpos
  unfold softmaxZ
  rw [href, Real.exp_zero]
  constructor
  · exact one_div_le_one_div_of_le hden_pos hden_le
  · exact div_le_one_of_le₀ hden_ge1 hden_pos.le

end Denom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Softmax mean of the payload (`0` at `ref`, `v i` elsewhere). -/
noncomputable def softmaxA (score : ι → ℝ) (ref : ι) (v : ι → ℤ) : ℝ :=
  (∑ i ∈ univ.erase ref, Real.exp (score i) * (v i : ℝ)) / softmaxDenom score

/-- Exact integer sum of payloads over the selected nonreference rows. -/
def selectedSum (sel : Finset ι) (v : ι → ℤ) : ℤ :=
  ∑ i ∈ sel, v i

/-- Unnormalized leakage `e` from unselected nonreference rows. -/
noncomputable def softmaxLeakage (score : ι → ℝ) (ref : ι) (sel : Finset ι) (v : ι → ℤ) : ℝ :=
  ∑ i ∈ (univ.erase ref) \ sel, Real.exp (score i) * (v i : ℝ)

lemma softmaxA_eq {score : ι → ℝ} {ref : ι} {sel : Finset ι} (v : ι → ℤ)
    (href : score ref = 0) (hsel_sub : sel ⊆ univ.erase ref)
    (hsel_zero : ∀ i ∈ sel, score i = 0) :
    softmaxA score ref v =
      softmaxZ score ref * ((selectedSum sel v : ℝ) + softmaxLeakage score ref sel v) := by
  unfold softmaxA softmaxZ selectedSum softmaxLeakage
  rw [href, Real.exp_zero, one_div]
  have hsplit :
      ∑ i ∈ univ.erase ref, Real.exp (score i) * (v i : ℝ) =
        (∑ i ∈ sel, Real.exp (score i) * (v i : ℝ)) +
        (∑ i ∈ (univ.erase ref) \ sel, Real.exp (score i) * (v i : ℝ)) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsel_sub]
  have hsel_sum : ∑ i ∈ sel, Real.exp (score i) * (v i : ℝ) = ∑ i ∈ sel, (v i : ℝ) := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [hsel_zero i hi, Real.exp_zero, one_mul]
  rw [hsplit, hsel_sum, Int.cast_sum, div_eq_inv_mul]

lemma abs_softmaxLeakage_le {score : ι → ℝ} {ref : ι} {sel : Finset ι} {v : ι → ℤ}
    {G V : ℝ} (hV : 0 ≤ V)
    (hunsel : ∀ i ∈ (univ.erase ref) \ sel, score i ≤ -G)
    (hv : ∀ i ≠ ref, |(v i : ℝ)| ≤ V) :
    |softmaxLeakage score ref sel v| ≤ (Fintype.card ι : ℝ) * V * Real.exp (-G) := by
  unfold softmaxLeakage
  have hcard : (((univ.erase ref) \ sel).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast card_le_univ ((univ.erase ref) \ sel)
  have hterm :
      ∀ i ∈ (univ.erase ref) \ sel,
        |Real.exp (score i) * (v i : ℝ)| ≤ V * Real.exp (-G) := by
    intro i hi
    have hiref : i ≠ ref := (mem_erase.mp (mem_sdiff.mp hi).1).1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (score i) * |(v i : ℝ)|
          ≤ Real.exp (-G) * V :=
            mul_le_mul (Real.exp_le_exp.mpr (hunsel i hi)) (hv i hiref) (abs_nonneg _)
              (Real.exp_pos _).le
      _ = V * Real.exp (-G) := mul_comm _ _
  calc
    |∑ i ∈ (univ.erase ref) \ sel, Real.exp (score i) * (v i : ℝ)|
        ≤ ∑ i ∈ (univ.erase ref) \ sel, |Real.exp (score i) * (v i : ℝ)| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ (univ.erase ref) \ sel, (V * Real.exp (-G)) := sum_le_sum hterm
    _ = (((univ.erase ref) \ sel).card : ℝ) * (V * Real.exp (-G)) := by simp
    _ ≤ (Fintype.card ι : ℝ) * (V * Real.exp (-G)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hV (Real.exp_pos _).le)
    _ = (Fintype.card ι : ℝ) * V * Real.exp (-G) := by ring

lemma abs_selectedSum_le {ref : ι} {sel : Finset ι} {v : ι → ℤ} {V : ℝ} (hV : 0 ≤ V)
    (hsel_sub : sel ⊆ univ.erase ref) (hv : ∀ i ≠ ref, |(v i : ℝ)| ≤ V) :
    |(selectedSum sel v : ℝ)| ≤ (Fintype.card ι : ℝ) * V := by
  unfold selectedSum
  rw [Int.cast_sum]
  have hcard : (sel.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast card_le_univ sel
  calc
    |∑ i ∈ sel, (v i : ℝ)| ≤ ∑ i ∈ sel, |(v i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ sel, V := sum_le_sum (fun i hi => hv i (mem_erase.mp (hsel_sub hi)).1)
    _ = (sel.card : ℝ) * V := by simp
    _ ≤ (Fintype.card ι : ℝ) * V := mul_le_mul_of_nonneg_right hcard hV

lemma leakage_le_one_sixteenth_of_log {N V G : ℝ} (hNV : 0 < N * V)
    (hG : Real.log (16 * (N * V)) ≤ G) :
    N * V * Real.exp (-G) ≤ 1 / 16 := by
  have hpos : 0 < 16 * (N * V) := by linarith
  have hexp : Real.exp (-G) ≤ (16 * (N * V))⁻¹ := by
    calc
      Real.exp (-G) ≤ Real.exp (-Real.log (16 * (N * V))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (16 * (N * V))))⁻¹ := Real.exp_neg _
      _ = (16 * (N * V))⁻¹ := by rw [Real.exp_log hpos]
  calc
    N * V * Real.exp (-G) ≤ N * V * (16 * (N * V))⁻¹ :=
      mul_le_mul_of_nonneg_left hexp hNV.le
    _ = (N * V) * (N * V)⁻¹ * (1 / 16) := by
      rw [mul_inv_rev]
      ring
    _ = 1 / 16 := by
      rw [mul_inv_cancel₀ hNV.ne', one_mul]

end Softmax

/-! ## 3. Continuous ReLU High-to-Low Digit Extraction with Perturbations -/

/-- One perturbed continuous ReLU digit-extraction step at weight `w`. -/
noncomputable def extractStepPerturbed (α L w Z' δ_test δ_D : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  let b := ramp α (state.1 - (w - 1 / 2) * Z' + δ_test)
  (state.1 - w * bitGate L b Z' + δ_D, state.2 + w * b)

/-- One exact-local-operation continuous ReLU digit-extraction step at weight `w`. -/
noncomputable def extractStep (α L w Z : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  let b := ramp α (state.1 - (w - 1 / 2) * Z)
  (state.1 - w * bitGate L b Z, state.2 + w * b)

/-- Perturbed recursive high-to-low loop trying powers `2^(m-1), ..., 2^0`. -/
noncomputable def extractLoopPerturbed (α L Z' : ℝ) (δ_test δ_D : ℕ → ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, state => state
  | m + 1, state =>
      extractLoopPerturbed α L Z' δ_test δ_D m
        (extractStepPerturbed α L ((2 : ℝ) ^ m) Z' (δ_test m) (δ_D m) state)

/-- Exact-local-operation recursive high-to-low loop trying powers `2^(m-1), ..., 2^0`. -/
noncomputable def extractLoop (α L Z : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, state => state
  | m + 1, state =>
      extractLoop α L Z m (extractStep α L ((2 : ℝ) ^ m) Z state)

/-- Full perturbed continuous ReLU readout returning the recovered value in `ℝ` (no `floor`). -/
noncomputable def readoutReLUPerturbed (k : ℕ) (α L A' Z' δ_init : ℝ) (δ_test δ_D : ℕ → ℝ) : ℝ :=
  let P0 : ℝ := (2 : ℝ) ^ k
  (extractLoopPerturbed α L Z' δ_test δ_D (k + 1) (A' + P0 * Z' + δ_init, 0)).2 - P0

/-- Full continuous ReLU readout from `(A, Z)` with zero local-op errors (no `floor`, no `if`). -/
noncomputable def readoutReLU (k : ℕ) (α L A Z : ℝ) : ℝ :=
  let P0 : ℝ := (2 : ℝ) ^ k
  (extractLoop α L Z (k + 1) (A + P0 * Z, 0)).2 - P0

lemma extractStep_eq_perturbed_zero (α L w Z : ℝ) (state : ℝ × ℝ) :
    extractStep α L w Z state = extractStepPerturbed α L w Z 0 0 state := by
  unfold extractStep extractStepPerturbed
  simp

lemma extractLoop_eq_perturbed_zero (α L Z : ℝ) :
    ∀ (m : ℕ) (state : ℝ × ℝ),
      extractLoop α L Z m state =
        extractLoopPerturbed α L Z (fun _ => 0) (fun _ => 0) m state
  | 0, _ => rfl
  | m + 1, state => by
      simp only [extractLoop, extractLoopPerturbed, extractStep_eq_perturbed_zero]
      exact extractLoop_eq_perturbed_zero α L Z m _

lemma readoutReLU_eq_perturbed_zero (k : ℕ) (α L A Z : ℝ) :
    readoutReLU k α L A Z =
      readoutReLUPerturbed k α L A Z 0 (fun _ => 0) (fun _ => 0) := by
  unfold readoutReLU readoutReLUPerturbed
  simp only [add_zero, extractLoop_eq_perturbed_zero]

lemma continuous_extractStep (α L w : ℝ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => extractStep α L w p.1 p.2) := by
  unfold extractStep
  have hb : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      ramp α (p.2.1 - (w - 1 / 2) * p.1)) :=
    (continuous_ramp α).comp
      ((continuous_fst.comp continuous_snd).sub (continuous_const.mul continuous_fst))
  have hgate : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      bitGate L (ramp α (p.2.1 - (w - 1 / 2) * p.1)) p.1) :=
    (continuous_bitGate L).comp (hb.prodMk continuous_fst)
  exact ((continuous_fst.comp continuous_snd).sub (continuous_const.mul hgate)).prodMk
    ((continuous_snd.comp continuous_snd).add (continuous_const.mul hb))

lemma continuous_extractLoop (α L : ℝ) :
    ∀ m : ℕ, Continuous (fun p : ℝ × (ℝ × ℝ) => extractLoop α L p.1 m p.2)
  | 0 => continuous_snd
  | m + 1 =>
      (continuous_extractLoop α L m).comp
        (continuous_fst.prodMk (continuous_extractStep α L ((2 : ℝ) ^ m)))

/-- The continuous ReLU readout `readoutReLU k α L` is continuous on `ℝ × ℝ`. -/
theorem continuous_readoutReLU (k : ℕ) (α L : ℝ) :
    Continuous (fun p : ℝ × ℝ => readoutReLU k α L p.1 p.2) := by
  unfold readoutReLU
  have hinit : Continuous (fun p : ℝ × ℝ => (p.2, (p.1 + (2 : ℝ) ^ k * p.2, (0 : ℝ)))) :=
    continuous_snd.prodMk
      ((continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_const)
  exact (continuous_snd.comp ((continuous_extractLoop α L (k + 1)).comp hinit)).sub
    continuous_const

/-- Sharp bound on the `δZ` amplification coefficient at any step on the valid path:
`|P₀ - H - 2^m + 1/2| ≤ P₀` (strengthening the paper's `4 P₀`). -/
lemma abs_shift_coeff_le {k m H : ℕ} (hH : H + 2 ^ (m + 1) ≤ 2 ^ (k + 1)) :
    |(2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2| ≤ (2 : ℝ) ^ k := by
  have hH_real : (H : ℝ) + 2 * (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ k := by
    have h1 : ((H + 2 ^ (m + 1) : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hH
    push_cast at h1
    linarith [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring,
              show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
  have hH_nonneg : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- High-to-low digit extraction step invariant with nonzero leakage and perturbations. -/
theorem extractStepPerturbed_invariant
    {k m H : ℕ} {S : ℤ}
    {α L Z Z' Z_min e e_max δA δZ accErr δ_test δ_D τ_max D h : ℝ}
    (hα : 0 < α)
    (hZmin_pos : 0 < Z_min) (hZmin : Z_min ≤ Z)
    (hZ'0 : 0 ≤ Z') (hZ'L : Z' ≤ L)
    (he : |e| ≤ e_max)
    (hZ' : Z' = Z + δZ)
    (hH_le : H + 2 ^ (m + 1) ≤ 2 ^ (k + 1))
    (hr_lo : 0 ≤ S + (2 ^ k : ℤ) - (H : ℤ))
    (hr_hi : S + (2 ^ k : ℤ) - (H : ℤ) < (2 ^ (m + 1) : ℤ))
    (hh : h = (H : ℝ))
    (hD : D = Z * (((S + (2 ^ k : ℤ) - (H : ℤ) : ℤ) : ℝ) + e) +
              δA + ((2 : ℝ) ^ k - (H : ℝ)) * δZ + accErr)
    (hτ : |δA + ((2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2) * δZ + accErr + δ_test| ≤ τ_max)
    (hmargin : 1 / α + τ_max ≤ Z_min * (1 / 2 - e_max)) :
    let b_nat : ℕ := if (2 ^ m : ℤ) ≤ S + (2 ^ k : ℤ) - (H : ℤ) then 1 else 0
    let H' : ℕ := H + b_nat * 2 ^ m
    let st' := extractStepPerturbed α L ((2 : ℝ) ^ m) Z' δ_test δ_D (D, h)
    ramp α (D - ((2 : ℝ) ^ m - 1 / 2) * Z' + δ_test) = (b_nat : ℝ) ∧
    H' + 2 ^ m ≤ 2 ^ (k + 1) ∧
    0 ≤ S + (2 ^ k : ℤ) - (H' : ℤ) ∧
    S + (2 ^ k : ℤ) - (H' : ℤ) < (2 ^ m : ℤ) ∧
    st'.2 = (H' : ℝ) ∧
    st'.1 = Z * (((S + (2 ^ k : ℤ) - (H' : ℤ) : ℤ) : ℝ) + e) +
            δA + ((2 : ℝ) ^ k - (H' : ℝ)) * δZ + (accErr + δ_D) := by
  set r : ℤ := S + (2 ^ k : ℤ) - (H : ℤ)
  set w : ℝ := (2 : ℝ) ^ m
  set τ : ℝ := δA + ((2 : ℝ) ^ k - (H : ℝ) - w + 1 / 2) * δZ + accErr + δ_test
  have htest_eq : D - (w - 1 / 2) * Z' + δ_test = Z * ((r : ℝ) - w + 1 / 2 + e) + τ := by
    rw [hD, hZ']
    dsimp only [r, w, τ]
    ring
  have hτ_bounds : -τ_max ≤ τ ∧ τ ≤ τ_max := abs_le.mp hτ
  have he_bounds : -e_max ≤ e ∧ e ≤ e_max := abs_le.mp he
  have hZ_pos : 0 < Z := lt_of_lt_of_le hZmin_pos hZmin
  have hmargin_pos : 0 < 1 / α := one_div_pos.mpr hα
  have he_half : 0 < 1 / 2 - e_max := by
    have hτ_nonneg : 0 ≤ τ_max := le_trans (abs_nonneg τ) hτ
    have : 0 < Z_min * (1 / 2 - e_max) := by linarith
    nlinarith
  by_cases hbit : (2 ^ m : ℤ) ≤ r
  · -- Branch 1: next binary digit is 1
    have hrw_real : w ≤ (r : ℝ) := by
      dsimp only [w]
      exact_mod_cast hbit
    have hcore : 1 / 2 - e_max ≤ (r : ℝ) - w + 1 / 2 + e := by linarith
    have hZcore : Z_min * (1 / 2 - e_max) ≤ Z * ((r : ℝ) - w + 1 / 2 + e) := by
      calc
        Z_min * (1 / 2 - e_max) ≤ Z * (1 / 2 - e_max) :=
          mul_le_mul_of_nonneg_right hZmin he_half.le
        _ ≤ Z * ((r : ℝ) - w + 1 / 2 + e) :=
          mul_le_mul_of_nonneg_left hcore hZ_pos.le
    have htest_ge : 1 / α ≤ D - (w - 1 / 2) * Z' + δ_test := by
      rw [htest_eq]
      linarith
    have hramp : ramp α (D - (w - 1 / 2) * Z' + δ_test) = 1 :=
      ramp_one_of_ge_inv hα htest_ge
    have hgate : bitGate L 1 Z' = Z' := bitGate_one hZ'0
    dsimp only
    rw [if_pos hbit]
    refine ⟨by simpa [w] using hramp, ?_, ?_, ?_, ?_, ?_⟩
    · have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    · have : S + (2 ^ k : ℤ) - ((H + 1 * 2 ^ m : ℕ) : ℤ) = r - (2 ^ m : ℤ) := by
        dsimp only [r]; push_cast; ring
      omega
    · have : S + (2 ^ k : ℤ) - ((H + 1 * 2 ^ m : ℕ) : ℤ) = r - (2 ^ m : ℤ) := by
        dsimp only [r]; push_cast; ring
      have hpow : (2 ^ (m + 1) : ℤ) = 2 * (2 ^ m : ℤ) := by ring
      omega
    · unfold extractStepPerturbed
      dsimp only
      rw [show ramp α (D - ((2 : ℝ) ^ m - 1 / 2) * Z' + δ_test) = 1 from hramp, hh]
      push_cast
      ring
    · unfold extractStepPerturbed
      dsimp only
      rw [show ramp α (D - ((2 : ℝ) ^ m - 1 / 2) * Z' + δ_test) = 1 from hramp, hgate, hD, hZ']
      dsimp only [r, w]
      push_cast
      ring
  · -- Branch 0: next binary digit is 0
    have hlt : r ≤ (2 ^ m : ℤ) - 1 := by omega
    have hrw_real : (r : ℝ) ≤ w - 1 := by
      dsimp only [w]
      exact_mod_cast hlt
    have hcore : (r : ℝ) - w + 1 / 2 + e ≤ -(1 / 2 - e_max) := by linarith
    have hZcore : Z * ((r : ℝ) - w + 1 / 2 + e) ≤ -(Z_min * (1 / 2 - e_max)) := by
      calc
        Z * ((r : ℝ) - w + 1 / 2 + e) ≤ Z * (-(1 / 2 - e_max)) :=
          mul_le_mul_of_nonneg_left hcore hZ_pos.le
        _ = -(Z * (1 / 2 - e_max)) := by ring
        _ ≤ -(Z_min * (1 / 2 - e_max)) := by
          linarith [mul_le_mul_of_nonneg_right hZmin he_half.le]
    have htest_le : D - (w - 1 / 2) * Z' + δ_test ≤ 0 := by
      rw [htest_eq]
      linarith
    have hramp : ramp α (D - (w - 1 / 2) * Z' + δ_test) = 0 :=
      ramp_zero_of_nonpos hα.le htest_le
    have hgate : bitGate L 0 Z' = 0 := bitGate_zero hZ'L
    dsimp only
    rw [if_neg hbit]
    refine ⟨by simpa [w] using hramp, ?_, ?_, ?_, ?_, ?_⟩
    · have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      simp only [zero_mul, add_zero]
      linarith
    · simpa [r] using hr_lo
    · have : r < (2 ^ m : ℤ) := by omega
      simpa [r] using this
    · unfold extractStepPerturbed
      dsimp only
      rw [show ramp α (D - ((2 : ℝ) ^ m - 1 / 2) * Z' + δ_test) = 0 from hramp, hh]
      push_cast
      ring
    · unfold extractStepPerturbed
      dsimp only
      rw [show ramp α (D - ((2 : ℝ) ^ m - 1 / 2) * Z' + δ_test) = 0 from hramp, hgate, hD]
      dsimp only [r, w]
      push_cast
      ring

/-- Full inductive high-to-low loop invariant returning exact `S + 2^k` in the accumulator. -/
theorem extractLoopPerturbed_invariant
    {k : ℕ} {S : ℤ}
    {α L Z Z' Z_min e e_max δA δZ η ε_ops : ℝ}
    {δ_test δ_D : ℕ → ℝ}
    (hα : 0 < α)
    (hZmin_pos : 0 < Z_min) (hZmin : Z_min ≤ Z)
    (hZ'0 : 0 ≤ Z') (hZ'L : Z' ≤ L)
    (he : |e| ≤ e_max)
    (hZ' : Z' = Z + δZ)
    (hδA : |δA| ≤ η) (hδZ : |δZ| ≤ η)
    (hmargin : 1 / α + ((1 + (2 : ℝ) ^ k) * η + ε_ops) ≤ Z_min * (1 / 2 - e_max)) :
    ∀ (m H : ℕ) (accErr D h : ℝ),
      H + 2 ^ m ≤ 2 ^ (k + 1) →
      0 ≤ S + (2 ^ k : ℤ) - (H : ℤ) →
      S + (2 ^ k : ℤ) - (H : ℤ) < (2 ^ m : ℤ) →
      h = (H : ℝ) →
      D = Z * (((S + (2 ^ k : ℤ) - (H : ℤ) : ℤ) : ℝ) + e) +
          δA + ((2 : ℝ) ^ k - (H : ℝ)) * δZ + accErr →
      (∀ j < m, |accErr| + (∑ i ∈ Ico (j + 1) m, |δ_D i|) + |δ_test j| ≤ ε_ops) →
      (extractLoopPerturbed α L Z' δ_test δ_D m (D, h)).2 = ((S + (2 ^ k : ℤ) : ℤ) : ℝ)
  | 0, H, _accErr, _D, h, _hH, hr_lo, hr_hi, hh, _hD, _herr => by
      have hr0 : S + (2 ^ k : ℤ) = (H : ℤ) := by
        have h1 : (2 ^ 0 : ℤ) = 1 := rfl
        omega
      simp only [extractLoopPerturbed, hh, hr0, Int.cast_natCast]
  | m + 1, H, accErr, D, h, hH, hr_lo, hr_hi, hh, hD, herr => by
      have hcoeff : |(2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2| ≤ (2 : ℝ) ^ k :=
        abs_shift_coeff_le hH
      have herr_m : |accErr| + |δ_test m| ≤ ε_ops := by
        have hm := herr m (Nat.lt_succ_self m)
        simpa [Ico_self] using hm
      have hη_nonneg : 0 ≤ η := le_trans (abs_nonneg δA) hδA
      have hτ :
          |δA + ((2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2) * δZ + accErr + δ_test m| ≤
            (1 + (2 : ℝ) ^ k) * η + ε_ops := by
        calc
          |δA + ((2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2) * δZ + accErr + δ_test m|
              ≤ |δA + ((2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2) * δZ + accErr| + |δ_test m| :=
                abs_add_le _ _
          _ ≤ |δA + ((2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2) * δZ| + |accErr| + |δ_test m| := by
                linarith [abs_add_le (δA + ((2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2) * δZ) accErr]
          _ ≤ |δA| + |((2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2) * δZ| + |accErr| + |δ_test m| := by
                linarith [abs_add_le δA (((2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2) * δZ)]
          _ = |δA| + |(2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2| * |δZ| + |accErr| + |δ_test m| := by
                rw [abs_mul]
          _ ≤ η + (2 : ℝ) ^ k * η + |accErr| + |δ_test m| := by
                have hprod :
                    |(2 : ℝ) ^ k - (H : ℝ) - (2 : ℝ) ^ m + 1 / 2| * |δZ| ≤ (2 : ℝ) ^ k * η :=
                  mul_le_mul hcoeff hδZ (abs_nonneg _) (by positivity)
                linarith
          _ ≤ (1 + (2 : ℝ) ^ k) * η + ε_ops := by linarith
      have hstep :=
        extractStepPerturbed_invariant (k := k) (m := m) (H := H) (S := S) (δ_D := δ_D m)
          hα hZmin_pos hZmin hZ'0 hZ'L he hZ' hH hr_lo hr_hi hh hD hτ hmargin
      rcases hstep with ⟨_, hH', hr_lo', hr_hi', hh', hD'⟩
      set b_nat : ℕ := if (2 ^ m : ℤ) ≤ S + (2 ^ k : ℤ) - (H : ℤ) then 1 else 0
      set H' : ℕ := H + b_nat * 2 ^ m
      set st' := extractStepPerturbed α L ((2 : ℝ) ^ m) Z' (δ_test m) (δ_D m) (D, h)
      have herr' :
          ∀ j < m, |accErr + δ_D m| + (∑ i ∈ Ico (j + 1) m, |δ_D i|) + |δ_test j| ≤ ε_ops := by
        intro j hj
        have hstep_sum :
            ∑ i ∈ Ico (j + 1) (m + 1), |δ_D i| =
              (∑ i ∈ Ico (j + 1) m, |δ_D i|) + |δ_D m| :=
          sum_Ico_succ_top (by omega) (fun i => |δ_D i|)
        have hprev := herr j (Nat.lt_succ_of_lt hj)
        rw [hstep_sum] at hprev
        linarith [abs_add_le accErr (δ_D m)]
      simp only [extractLoopPerturbed]
      exact extractLoopPerturbed_invariant hα hZmin_pos hZmin hZ'0 hZ'L he hZ' hδA hδZ hmargin
        m H' (accErr + δ_D m) st'.1 st'.2 hH' hr_lo' hr_hi' hh' hD' herr'

/-- Exact recovery theorem for the perturbed continuous ReLU readout under general
explicit margin assumptions (nonzero leakage `e`, nonzero input perturbations `η`,
and nonzero per-step local operation perturbations `δ_init, δ_test, δ_D`). -/
theorem readoutReLUPerturbed_eq_exact
    {k : ℕ} {S : ℤ}
    {α L A Z A' Z' Z_min e e_max η δ_init ε_test ε_ops : ℝ}
    {δ_test δ_D : ℕ → ℝ}
    (hS_lo : -(2 ^ k : ℤ) ≤ S) (hS_hi : S < (2 ^ k : ℤ))
    (hα : 0 < α)
    (hZmin_pos : 0 < Z_min) (hZmin : Z_min ≤ Z)
    (hZ'0 : 0 ≤ Z') (hZ'L : Z' ≤ L)
    (hA : A = Z * ((S : ℝ) + e)) (he : |e| ≤ e_max)
    (hA' : |A' - A| ≤ η) (hZ' : |Z' - Z| ≤ η)
    (hδ_test : ∀ j < k + 1, |δ_test j| ≤ ε_test)
    (hε_ops : |δ_init| + (∑ i ∈ range (k + 1), |δ_D i|) + ε_test ≤ ε_ops)
    (hmargin : 1 / α + ((1 + (2 : ℝ) ^ k) * η + ε_ops) ≤ Z_min * (1 / 2 - e_max)) :
    readoutReLUPerturbed k α L A' Z' δ_init δ_test δ_D = (S : ℝ) := by
  unfold readoutReLUPerturbed
  have hH0 : 0 + 2 ^ (k + 1) ≤ 2 ^ (k + 1) := by simp
  have hr_lo : 0 ≤ S + (2 ^ k : ℤ) - (0 : ℕ) := by omega
  have hr_hi : S + (2 ^ k : ℤ) - (0 : ℕ) < (2 ^ (k + 1) : ℤ) := by
    have hpow : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
    omega
  have hD0 :
      A' + (2 : ℝ) ^ k * Z' + δ_init =
        Z * (((S + (2 ^ k : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) + e) +
        (A' - A) + ((2 : ℝ) ^ k - ((0 : ℕ) : ℝ)) * (Z' - Z) + δ_init := by
    rw [hA]
    push_cast
    ring
  have herr0 :
      ∀ j < k + 1,
        |δ_init| + (∑ i ∈ Ico (j + 1) (k + 1), |δ_D i|) + |δ_test j| ≤ ε_ops := by
    intro j hj
    have hsub : Ico (j + 1) (k + 1) ⊆ range (k + 1) := by
      intro i hi
      exact mem_range.mpr (mem_Ico.mp hi).2
    have hsum_le : ∑ i ∈ Ico (j + 1) (k + 1), |δ_D i| ≤ ∑ i ∈ range (k + 1), |δ_D i| :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => abs_nonneg _)
    linarith [hδ_test j hj]
  have hloop :=
    extractLoopPerturbed_invariant (k := k) (S := S) (δA := A' - A) (δZ := Z' - Z)
      hα hZmin_pos hZmin hZ'0 hZ'L he (by ring) hA' hZ' hmargin
      (k + 1) 0 δ_init (A' + (2 : ℝ) ^ k * Z' + δ_init) 0
      hH0 hr_lo hr_hi (by simp) hD0 herr0
  dsimp only
  rw [hloop]
  push_cast
  ring

/-- Exact recovery theorem for the clean continuous ReLU readout `readoutReLU` on
perturbed inputs `(A', Z')` with nonzero leakage `e`. -/
theorem readoutReLU_eq_exact
    {k : ℕ} {S : ℤ}
    {α L A Z A' Z' Z_min e e_max η : ℝ}
    (hS_lo : -(2 ^ k : ℤ) ≤ S) (hS_hi : S < (2 ^ k : ℤ))
    (hα : 0 < α)
    (hZmin_pos : 0 < Z_min) (hZmin : Z_min ≤ Z)
    (hZ'0 : 0 ≤ Z') (hZ'L : Z' ≤ L)
    (hA : A = Z * ((S : ℝ) + e)) (he : |e| ≤ e_max)
    (hA' : |A' - A| ≤ η) (hZ' : |Z' - Z| ≤ η)
    (hmargin : 1 / α + (1 + (2 : ℝ) ^ k) * η ≤ Z_min * (1 / 2 - e_max)) :
    readoutReLU k α L A' Z' = (S : ℝ) := by
  rw [readoutReLU_eq_perturbed_zero]
  exact readoutReLUPerturbed_eq_exact hS_lo hS_hi hα hZmin_pos hZmin hZ'0 hZ'L hA he hA' hZ'
    (ε_test := 0) (ε_ops := 0) (fun _ _ => by simp) (by simp) (by simpa using hmargin)

/-- Section 6 specialization with `α = 4 N`, `L = 2`, `1 / N ≤ Z ≤ 1`, `|e| ≤ 1 / 16`,
and total test error `(1 + 4 P₀) η + ε_ops ≤ 1 / (8 N)`. -/
theorem readoutReLUPerturbed_sec6
    {k : ℕ} {S : ℤ}
    {N A Z A' Z' e η δ_init ε_test ε_ops : ℝ}
    {δ_test δ_D : ℕ → ℝ}
    (hN : 0 < N)
    (hS_lo : -(2 ^ k : ℤ) ≤ S) (hS_hi : S < (2 ^ k : ℤ))
    (hZ_lo : 1 / N ≤ Z) (hZ_hi : Z ≤ 1)
    (hA : A = Z * ((S : ℝ) + e)) (he : |e| ≤ 1 / 16)
    (hA' : |A' - A| ≤ η) (hZ' : |Z' - Z| ≤ η)
    (hδ_test : ∀ j < k + 1, |δ_test j| ≤ ε_test)
    (hε_ops : |δ_init| + (∑ i ∈ range (k + 1), |δ_D i|) + ε_test ≤ ε_ops)
    (hterr : (1 + 4 * (2 : ℝ) ^ k) * η + ε_ops ≤ 1 / (8 * N)) :
    readoutReLUPerturbed k (4 * N) 2 A' Z' δ_init δ_test δ_D = (S : ℝ) := by
  have hη_nonneg : 0 ≤ η := le_trans (abs_nonneg _) hA'
  have hε_test_nonneg : 0 ≤ ε_test := le_trans (abs_nonneg (δ_test 0)) (hδ_test 0 (Nat.succ_pos k))
  have hε_ops_nonneg : 0 ≤ ε_ops := by
    have hsum : 0 ≤ ∑ i ∈ range (k + 1), |δ_D i| := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith [abs_nonneg δ_init]
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hη_le : η ≤ 1 / (8 * N) := by
    have h1 : η ≤ (1 + 4 * (2 : ℝ) ^ k) * η := by nlinarith
    linarith
  have hZ'_bounds : -η ≤ Z' - Z ∧ Z' - Z ≤ η := abs_le.mp hZ'
  have hZ'0 : 0 ≤ Z' := by
    have : 1 / (8 * N) ≤ 1 / N := by
      rw [one_div_le_one_div (by positivity) hN]
      linarith
    linarith
  have hZ'L : Z' ≤ 2 := by
    have : 1 / (8 * N) ≤ 1 := by
      have : (0 : ℝ) < 1 / N := one_div_pos.mpr hN
      have : 1 / (8 * N) = (1 / 8) * (1 / N) := by ring
      linarith
    linarith
  have hmargin :
      1 / (4 * N) + ((1 + (2 : ℝ) ^ k) * η + ε_ops) ≤ (1 / N) * (1 / 2 - 1 / 16) := by
    have hsharp : (1 + (2 : ℝ) ^ k) * η ≤ (1 + 4 * (2 : ℝ) ^ k) * η := by nlinarith
    have hconst : 1 / (4 * N) + 1 / (8 * N) ≤ (1 / N) * (1 / 2 - 1 / 16) := by
      have h1 : 1 / (4 * N) + 1 / (8 * N) = (6 / 16) * (1 / N) := by ring
      have h2 : (1 / N) * (1 / 2 - 1 / 16) = (7 / 16) * (1 / N) := by ring
      rw [h1, h2]
      have : 0 < 1 / N := one_div_pos.mpr hN
      linarith
    linarith
  exact readoutReLUPerturbed_eq_exact hS_lo hS_hi (by positivity) (one_div_pos.mpr hN)
    hZ_lo hZ'0 hZ'L hA he hA' hZ' hδ_test hε_ops hmargin

/-- Section 6 specialization for `Z = 1` (position-1 lookup or final accumulation with
error `< 1 / 4`, e.g. `|e| ≤ e_max < 1 / 2`). -/
theorem readoutReLU_unitZ_eq_exact
    {k : ℕ} {S : ℤ} {α A e e_max : ℝ}
    (hS_lo : -(2 ^ k : ℤ) ≤ S) (hS_hi : S < (2 ^ k : ℤ))
    (hα : 0 < α)
    (hA : A = (S : ℝ) + e) (he : |e| ≤ e_max)
    (hmargin : 1 / α ≤ 1 / 2 - e_max) :
    readoutReLU k α 1 A 1 = (S : ℝ) := by
  exact readoutReLU_eq_exact (Z := 1) (Z' := 1) (Z_min := 1) (η := 0)
    hS_lo hS_hi hα (by norm_num) le_rfl (by norm_num) le_rfl
    (by simpa using hA) he (by simp) (by simp) (by simpa using hmargin)

/-! ## 4. Functional Recursive Integer Readout (No `floor`) -/

/-- Recursive high-to-low digit extraction maintaining `(D : ℝ, h : ℤ)` via half-integer
comparisons `D - (2^m - 1/2) Z > 0` (no `floor` or `round`). -/
noncomputable def extractIntLoop (Z : ℝ) : ℕ → ℝ × ℤ → ℝ × ℤ
  | 0, state => state
  | m + 1, (D, h) =>
      let w : ℝ := (2 : ℝ) ^ m
      if 0 < D - (w - 1 / 2) * Z then
        extractIntLoop Z m (D - w * Z, h + (2 ^ m : ℤ))
      else
        extractIntLoop Z m (D, h)

/-- Functional recursive algorithm returning `S : ℤ` directly from `(A, Z)` with no `floor`. -/
noncomputable def readoutInt (k : ℕ) (A Z : ℝ) : ℤ :=
  (extractIntLoop Z (k + 1) (A + (2 : ℝ) ^ k * Z, 0)).2 - (2 ^ k : ℤ)

/-- Inductive invariant for `extractIntLoop` under nonzero leakage and input perturbations. -/
theorem extractIntLoop_invariant
    {k : ℕ} {S : ℤ}
    {Z Z' Z_min e e_max δA δZ η : ℝ}
    (hZmin_pos : 0 < Z_min) (hZmin : Z_min ≤ Z)
    (he : |e| ≤ e_max)
    (hZ' : Z' = Z + δZ)
    (hδA : |δA| ≤ η) (hδZ : |δZ| ≤ η)
    (hmargin : (1 + (2 : ℝ) ^ k) * η < Z_min * (1 / 2 - e_max)) :
    ∀ (m H : ℕ) (D : ℝ),
      H + 2 ^ m ≤ 2 ^ (k + 1) →
      0 ≤ S + (2 ^ k : ℤ) - (H : ℤ) →
      S + (2 ^ k : ℤ) - (H : ℤ) < (2 ^ m : ℤ) →
      D = Z * (((S + (2 ^ k : ℤ) - (H : ℤ) : ℤ) : ℝ) + e) +
          δA + ((2 : ℝ) ^ k - (H : ℝ)) * δZ →
      (extractIntLoop Z' m (D, (H : ℤ))).2 = S + (2 ^ k : ℤ)
  | 0, H, _D, _hH, hr_lo, hr_hi, _hD => by
      have h1 : (2 ^ 0 : ℤ) = 1 := rfl
      simp only [extractIntLoop]
      omega
  | m + 1, H, D, hH, hr_lo, hr_hi, hD => by
      set r : ℤ := S + (2 ^ k : ℤ) - (H : ℤ)
      set w : ℝ := (2 : ℝ) ^ m
      set τ : ℝ := δA + ((2 : ℝ) ^ k - (H : ℝ) - w + 1 / 2) * δZ
      have htest_eq : D - (w - 1 / 2) * Z' = Z * ((r : ℝ) - w + 1 / 2 + e) + τ := by
        rw [hD, hZ']
        dsimp only [r, w, τ]
        ring
      have hcoeff : |(2 : ℝ) ^ k - (H : ℝ) - w + 1 / 2| ≤ (2 : ℝ) ^ k :=
        abs_shift_coeff_le hH
      have hτ_le : |τ| ≤ (1 + (2 : ℝ) ^ k) * η := by
        calc
          |τ| ≤ |δA| + |((2 : ℝ) ^ k - (H : ℝ) - w + 1 / 2) * δZ| := abs_add_le _ _
          _ = |δA| + |(2 : ℝ) ^ k - (H : ℝ) - w + 1 / 2| * |δZ| := by rw [abs_mul]
          _ ≤ η + (2 : ℝ) ^ k * η := by
                have hprod := mul_le_mul hcoeff hδZ (abs_nonneg _) (by positivity)
                linarith
          _ = (1 + (2 : ℝ) ^ k) * η := by ring
      have hτ_bounds : -((1 + (2 : ℝ) ^ k) * η) ≤ τ ∧ τ ≤ (1 + (2 : ℝ) ^ k) * η :=
        abs_le.mp hτ_le
      have he_bounds : -e_max ≤ e ∧ e ≤ e_max := abs_le.mp he
      have hZ_pos : 0 < Z := lt_of_lt_of_le hZmin_pos hZmin
      have hη_nonneg : 0 ≤ η := le_trans (abs_nonneg δA) hδA
      have he_half : 0 < 1 / 2 - e_max := by
        have : 0 < Z_min * (1 / 2 - e_max) := by
          have : 0 ≤ (1 + (2 : ℝ) ^ k) * η := by positivity
          linarith
        nlinarith
      by_cases hbit : (2 ^ m : ℤ) ≤ r
      · have hrw_real : w ≤ (r : ℝ) := by
          dsimp only [w]
          exact_mod_cast hbit
        have hZcore : Z_min * (1 / 2 - e_max) ≤ Z * ((r : ℝ) - w + 1 / 2 + e) := by
          calc
            Z_min * (1 / 2 - e_max) ≤ Z * (1 / 2 - e_max) :=
              mul_le_mul_of_nonneg_right hZmin he_half.le
            _ ≤ Z * ((r : ℝ) - w + 1 / 2 + e) :=
              mul_le_mul_of_nonneg_left (by linarith) hZ_pos.le
        have hpos : 0 < D - ((2 : ℝ) ^ m - 1 / 2) * Z' := by
          dsimp only [w] at htest_eq
          rw [htest_eq]; linarith
        simp only [extractIntLoop, if_pos hpos]
        have hH' : (H + 2 ^ m) + 2 ^ m ≤ 2 ^ (k + 1) := by
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          linarith
        have hr_lo' : 0 ≤ S + (2 ^ k : ℤ) - ((H + 2 ^ m : ℕ) : ℤ) := by
          have : S + (2 ^ k : ℤ) - ((H + 2 ^ m : ℕ) : ℤ) = r - (2 ^ m : ℤ) := by
            dsimp only [r]; push_cast; ring
          omega
        have hr_hi' : S + (2 ^ k : ℤ) - ((H + 2 ^ m : ℕ) : ℤ) < (2 ^ m : ℤ) := by
          have : S + (2 ^ k : ℤ) - ((H + 2 ^ m : ℕ) : ℤ) = r - (2 ^ m : ℤ) := by
            dsimp only [r]; push_cast; ring
          have hpow : (2 ^ (m + 1) : ℤ) = 2 * (2 ^ m : ℤ) := by ring
          omega
        have hD' :
            D - (2 : ℝ) ^ m * Z' =
              Z * (((S + (2 ^ k : ℤ) - ((H + 2 ^ m : ℕ) : ℤ) : ℤ) : ℝ) + e) +
              δA + ((2 : ℝ) ^ k - ((H + 2 ^ m : ℕ) : ℝ)) * δZ := by
          rw [hD, hZ']
          dsimp only [r]
          push_cast
          ring
        have hcast : (H : ℤ) + (2 ^ m : ℤ) = ((H + 2 ^ m : ℕ) : ℤ) := by push_cast; ring
        rw [hcast]
        exact extractIntLoop_invariant hZmin_pos hZmin he hZ' hδA hδZ hmargin
          m (H + 2 ^ m) (D - (2 : ℝ) ^ m * Z') hH' hr_lo' hr_hi' hD'
      · have hlt : r ≤ (2 ^ m : ℤ) - 1 := by omega
        have hrw_real : (r : ℝ) ≤ w - 1 := by
          dsimp only [w]
          exact_mod_cast hlt
        have hZcore : Z * ((r : ℝ) - w + 1 / 2 + e) ≤ -(Z_min * (1 / 2 - e_max)) := by
          calc
            Z * ((r : ℝ) - w + 1 / 2 + e) ≤ Z * (-(1 / 2 - e_max)) :=
              mul_le_mul_of_nonneg_left (by linarith) hZ_pos.le
            _ = -(Z * (1 / 2 - e_max)) := by ring
            _ ≤ -(Z_min * (1 / 2 - e_max)) := by
              linarith [mul_le_mul_of_nonneg_right hZmin he_half.le]
        have hnonpos : ¬ (0 < D - ((2 : ℝ) ^ m - 1 / 2) * Z') := by
          dsimp only [w] at htest_eq
          rw [htest_eq]; linarith
        simp only [extractIntLoop, if_neg hnonpos]
        have hH' : H + 2 ^ m ≤ 2 ^ (k + 1) := by
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          linarith
        have hr_hi' : S + (2 ^ k : ℤ) - (H : ℤ) < (2 ^ m : ℤ) := by
          have : r < (2 ^ m : ℤ) := by omega
          simpa [r] using this
        exact extractIntLoop_invariant hZmin_pos hZmin he hZ' hδA hδZ hmargin
          m H D hH' hr_lo hr_hi' hD

/-- `readoutInt` returns the exact integer `S` from perturbed `(A', Z')` with no `floor`. -/
theorem readoutInt_eq_exact
    {k : ℕ} {S : ℤ} {A Z A' Z' Z_min e e_max η : ℝ}
    (hS_lo : -(2 ^ k : ℤ) ≤ S) (hS_hi : S < (2 ^ k : ℤ))
    (hZmin_pos : 0 < Z_min) (hZmin : Z_min ≤ Z)
    (hA : A = Z * ((S : ℝ) + e)) (he : |e| ≤ e_max)
    (hA' : |A' - A| ≤ η) (hZ' : |Z' - Z| ≤ η)
    (hmargin : (1 + (2 : ℝ) ^ k) * η < Z_min * (1 / 2 - e_max)) :
    readoutInt k A' Z' = S := by
  unfold readoutInt
  have hH0 : 0 + 2 ^ (k + 1) ≤ 2 ^ (k + 1) := by simp
  have hr_lo : 0 ≤ S + (2 ^ k : ℤ) - ((0 : ℕ) : ℤ) := by omega
  have hr_hi : S + (2 ^ k : ℤ) - ((0 : ℕ) : ℤ) < (2 ^ (k + 1) : ℤ) := by
    have hpow : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
    omega
  have hD0 :
      A' + (2 : ℝ) ^ k * Z' =
        Z * (((S + (2 ^ k : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) + e) +
        (A' - A) + ((2 : ℝ) ^ k - ((0 : ℕ) : ℝ)) * (Z' - Z) := by
    rw [hA]
    push_cast
    ring
  have hloop :=
    extractIntLoop_invariant (k := k) (S := S) (Z' := Z') (δA := A' - A) (δZ := Z' - Z)
      hZmin_pos hZmin he (by ring) hA' hZ' hmargin
      (k + 1) 0 (A' + (2 : ℝ) ^ k * Z') hH0 hr_lo hr_hi hD0
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hloop]
  ring

/-- Exact agreement between `readoutInt` and the continuous ReLU circuit `readoutReLU`. -/
theorem readoutInt_cast_eq_readoutReLU
    {k : ℕ} {S : ℤ} {α L A Z A' Z' Z_min e e_max η : ℝ}
    (hS_lo : -(2 ^ k : ℤ) ≤ S) (hS_hi : S < (2 ^ k : ℤ))
    (hα : 0 < α)
    (hZmin_pos : 0 < Z_min) (hZmin : Z_min ≤ Z)
    (hZ'0 : 0 ≤ Z') (hZ'L : Z' ≤ L)
    (hA : A = Z * ((S : ℝ) + e)) (he : |e| ≤ e_max)
    (hA' : |A' - A| ≤ η) (hZ' : |Z' - Z| ≤ η)
    (hmargin : 1 / α + (1 + (2 : ℝ) ^ k) * η ≤ Z_min * (1 / 2 - e_max)) :
    (readoutInt k A' Z' : ℝ) = readoutReLU k α L A' Z' := by
  have hstrict : (1 + (2 : ℝ) ^ k) * η < Z_min * (1 / 2 - e_max) := by
    have : 0 < 1 / α := one_div_pos.mpr hα
    linarith
  rw [readoutInt_eq_exact hS_lo hS_hi hZmin_pos hZmin hA he hA' hZ' hstrict,
      readoutReLU_eq_exact hS_lo hS_hi hα hZmin_pos hZmin hZ'0 hZ'L hA he hA' hZ' hmargin]

/-! ## 5. End-to-End Real Softmax to Continuous ReLU Readout -/

section EndToEnd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- End-to-end exact recovery of a selected integer sum through real softmax with
quadratic affine-equality scores, reference position `ref`, input perturbations `η`,
and per-step local operation perturbations `δ_init, δ_test, δ_D`. -/
theorem softmax_readoutReLUPerturbed_eq_selectedSum
    {q k : ℕ} {G V η δ_init ε_test ε_ops A' Z' : ℝ}
    {δ_test δ_D : ℕ → ℝ}
    (ref : ι) (L : ι → Fin q → ℤ) (v : ι → ℤ)
    (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hv : ∀ i ≠ ref, |(v i : ℝ)| ≤ V)
    (hNV_pow : (Fintype.card ι : ℝ) * V < (2 : ℝ) ^ k)
    (hleak : (Fintype.card ι : ℝ) * V * Real.exp (-G) ≤ 1 / 16)
    (hA' : |A' - softmaxA (eqScore G ref L) ref v| ≤ η)
    (hZ' : |Z' - softmaxZ (eqScore G ref L) ref| ≤ η)
    (hδ_test : ∀ j < k + 1, |δ_test j| ≤ ε_test)
    (hε_ops : |δ_init| + (∑ i ∈ range (k + 1), |δ_D i|) + ε_test ≤ ε_ops)
    (hterr : (1 + 4 * (2 : ℝ) ^ k) * η + ε_ops ≤ 1 / (8 * (Fintype.card ι : ℝ))) :
    let sel := (univ.erase ref).filter (fun i => ∀ j : Fin q, L i j = 0)
    readoutReLUPerturbed k (4 * (Fintype.card ι : ℝ)) 2 A' Z' δ_init δ_test δ_D =
      (selectedSum sel v : ℝ) := by
  intro sel
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨ref⟩
    exact_mod_cast this
  have hsel_sub : sel ⊆ univ.erase ref := filter_subset _ _
  have href : eqScore G ref L ref = 0 := eqScore_ref G ref L
  have hnonpos : ∀ i, eqScore G ref L i ≤ 0 := eqScore_nonpos hG ref L
  have hsel_zero : ∀ i ∈ sel, eqScore G ref L i = 0 := by
    intro i hi
    exact eqScore_eq_zero_of_selected G ref L (mem_filter.mp hi).2
  have hunsel : ∀ i ∈ (univ.erase ref) \ sel, eqScore G ref L i ≤ -G := by
    intro i hi
    have hi_erase : i ∈ univ.erase ref := (mem_sdiff.mp hi).1
    have hi_not_sel : i ∉ sel := (mem_sdiff.mp hi).2
    have hiref : i ≠ ref := (mem_erase.mp hi_erase).1
    have hex : ∃ j : Fin q, L i j ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hi_not_sel (mem_filter.mpr ⟨hi_erase, hall⟩)
    exact eqScore_le_neg_of_unselected hG ref L hiref hex
  have hZ_bounds := softmaxZ_bounds href hnonpos
  have hA_eq := softmaxA_eq v href hsel_sub hsel_zero
  have he_le : |softmaxLeakage (eqScore G ref L) ref sel v| ≤ 1 / 16 :=
    le_trans (abs_softmaxLeakage_le hV hunsel hv) hleak
  have hS_abs : |(selectedSum sel v : ℝ)| < (2 : ℝ) ^ k :=
    lt_of_le_of_lt (abs_selectedSum_le hV hsel_sub hv) hNV_pow
  have hS_lo : -(2 ^ k : ℤ) ≤ selectedSum sel v := by
    have h1 : -((2 : ℝ) ^ k) ≤ (selectedSum sel v : ℝ) := le_of_lt (abs_lt.mp hS_abs).1
    exact_mod_cast h1
  have hS_hi : selectedSum sel v < (2 ^ k : ℤ) := by
    have h1 : (selectedSum sel v : ℝ) < (2 : ℝ) ^ k := (abs_lt.mp hS_abs).2
    exact_mod_cast h1
  exact readoutReLUPerturbed_sec6 hN_pos hS_lo hS_hi hZ_bounds.1 hZ_bounds.2
    hA_eq he_le hA' hZ' hδ_test hε_ops hterr

/-- End-to-end exact recovery via the unperturbed-local-ops continuous ReLU readout
and the functional recursive integer readout `readoutInt`. -/
theorem softmax_readout_eq_selectedSum
    {q k : ℕ} {G V η A' Z' : ℝ}
    (ref : ι) (L : ι → Fin q → ℤ) (v : ι → ℤ)
    (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hv : ∀ i ≠ ref, |(v i : ℝ)| ≤ V)
    (hNV_pow : (Fintype.card ι : ℝ) * V < (2 : ℝ) ^ k)
    (hleak : (Fintype.card ι : ℝ) * V * Real.exp (-G) ≤ 1 / 16)
    (hA' : |A' - softmaxA (eqScore G ref L) ref v| ≤ η)
    (hZ' : |Z' - softmaxZ (eqScore G ref L) ref| ≤ η)
    (hterr : (1 + 4 * (2 : ℝ) ^ k) * η ≤ 1 / (8 * (Fintype.card ι : ℝ))) :
    let sel := (univ.erase ref).filter (fun i => ∀ j : Fin q, L i j = 0)
    readoutReLU k (4 * (Fintype.card ι : ℝ)) 2 A' Z' = (selectedSum sel v : ℝ) ∧
    readoutInt k A' Z' = selectedSum sel v := by
  intro sel
  have hrelu :
      readoutReLU k (4 * (Fintype.card ι : ℝ)) 2 A' Z' = (selectedSum sel v : ℝ) := by
    rw [readoutReLU_eq_perturbed_zero]
    exact softmax_readoutReLUPerturbed_eq_selectedSum (ε_test := 0) (ε_ops := 0)
      ref L v hG hV hv hNV_pow hleak hA' hZ' (fun _ _ => by simp) (by simp)
      (by simpa using hterr)
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨ref⟩
    exact_mod_cast this
  have hsel_sub : sel ⊆ univ.erase ref := filter_subset _ _
  have href : eqScore G ref L ref = 0 := eqScore_ref G ref L
  have hnonpos : ∀ i, eqScore G ref L i ≤ 0 := eqScore_nonpos hG ref L
  have hsel_zero : ∀ i ∈ sel, eqScore G ref L i = 0 := by
    intro i hi
    exact eqScore_eq_zero_of_selected G ref L (mem_filter.mp hi).2
  have hunsel : ∀ i ∈ (univ.erase ref) \ sel, eqScore G ref L i ≤ -G := by
    intro i hi
    have hi_erase : i ∈ univ.erase ref := (mem_sdiff.mp hi).1
    have hi_not_sel : i ∉ sel := (mem_sdiff.mp hi).2
    have hiref : i ≠ ref := (mem_erase.mp hi_erase).1
    have hex : ∃ j : Fin q, L i j ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hi_not_sel (mem_filter.mpr ⟨hi_erase, hall⟩)
    exact eqScore_le_neg_of_unselected hG ref L hiref hex
  have hZ_bounds := softmaxZ_bounds href hnonpos
  have hA_eq := softmaxA_eq v href hsel_sub hsel_zero
  have he_le : |softmaxLeakage (eqScore G ref L) ref sel v| ≤ 1 / 16 :=
    le_trans (abs_softmaxLeakage_le hV hunsel hv) hleak
  have hS_abs : |(selectedSum sel v : ℝ)| < (2 : ℝ) ^ k :=
    lt_of_le_of_lt (abs_selectedSum_le hV hsel_sub hv) hNV_pow
  have hS_lo : -(2 ^ k : ℤ) ≤ selectedSum sel v := by
    have h1 : -((2 : ℝ) ^ k) ≤ (selectedSum sel v : ℝ) := le_of_lt (abs_lt.mp hS_abs).1
    exact_mod_cast h1
  have hS_hi : selectedSum sel v < (2 ^ k : ℤ) := by
    have h1 : (selectedSum sel v : ℝ) < (2 : ℝ) ^ k := (abs_lt.mp hS_abs).2
    exact_mod_cast h1
  have hη_nonneg : 0 ≤ η := le_trans (abs_nonneg _) hA'
  have hmargin :
      (1 + (2 : ℝ) ^ k) * η < (1 / (Fintype.card ι : ℝ)) * (1 / 2 - 1 / 16) := by
    have h1 : (1 + (2 : ℝ) ^ k) * η ≤ (1 + 4 * (2 : ℝ) ^ k) * η := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      nlinarith
    have h2 : 1 / (8 * (Fintype.card ι : ℝ)) < (1 / (Fintype.card ι : ℝ)) * (1 / 2 - 1 / 16) := by
      have hpos : 0 < 1 / (Fintype.card ι : ℝ) := one_div_pos.mpr hN_pos
      have ha : 1 / (8 * (Fintype.card ι : ℝ)) = (2 / 16) * (1 / (Fintype.card ι : ℝ)) := by ring
      have hb : (1 / (Fintype.card ι : ℝ)) * (1 / 2 - 1 / 16) =
          (7 / 16) * (1 / (Fintype.card ι : ℝ)) := by ring
      rw [ha, hb]
      linarith
    linarith
  exact ⟨hrelu,
    readoutInt_eq_exact hS_lo hS_hi (one_div_pos.mpr hN_pos) hZ_bounds.1 hA_eq he_le
      hA' hZ' hmargin⟩

end EndToEnd

/-! ## 6. Axiom Audit -/

#print axioms bitGate_eq_mul
#print axioms signedBitGate_eq_mul
#print axioms clampedRamp_eq_ramp
#print axioms ramp_zero_of_nonpos
#print axioms ramp_one_of_ge_inv
#print axioms continuous_readoutReLU
#print axioms softmaxZ_bounds
#print axioms softmaxA_eq
#print axioms abs_softmaxLeakage_le
#print axioms leakage_le_one_sixteenth_of_log
#print axioms abs_shift_coeff_le
#print axioms extractStepPerturbed_invariant
#print axioms extractLoopPerturbed_invariant
#print axioms readoutReLUPerturbed_eq_exact
#print axioms readoutReLU_eq_exact
#print axioms readoutReLUPerturbed_sec6
#print axioms readoutReLU_unitZ_eq_exact
#print axioms readoutInt_eq_exact
#print axioms readoutInt_cast_eq_readoutReLU
#print axioms softmax_readoutReLUPerturbed_eq_selectedSum
#print axioms softmax_readout_eq_selectedSum

end CountReadout
