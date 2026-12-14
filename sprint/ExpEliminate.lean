import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Two-Block Elimination for Exponential Mixtures

Formalizes the signed two-block elimination argument from Section 2 of
`sprint/scalar_depth.md` with exact finite sums and no hidden assumptions.

Given two nonempty finite row blocks `I` and `L` with cuts `θ` and `φ` separated by
`|φ l - θ i| ≥ δ > 0`, nonnegative kernels `K₁` and `K₂` (specialized to
`Real.exp (q₁ i * y j)` and `Real.exp (q₂ l * y j)`), and coefficient vectors `lam, mu`:

1. Eliminating the unknown node value `v` between the two signed block sums yields the
   exact cross-mixture identity (`elimination_identity`, `exp_elimination_identity`):
   `(∑ i ∈ I, lam i * (v - θ i) * K₁ i) * (∑ l ∈ L, mu l * K₂ l) -
    (∑ i ∈ I, lam i * K₁ i) * (∑ l ∈ L, mu l * (v - φ l) * K₂ l) =
    ∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)`.
2. When both per-block weighted maxima `M_λ = max_{i ∈ I} |lam i| K₁ i` and
   `M_μ = max_{l ∈ L} |mu l| K₂ l` are at least `1` (automatic for supnorm-one `lam, mu`
   and kernels `≥ 1`, such as `exp (q * y)` with `q * y ≥ 0`), a single-node relative
   lower bound `ε` on the product mixture forces the sharp quantitative witness bound
   `ε * δ / (|I| + |L|) ≤ max |S₁| |S₂|` (`kernel_witness_lower_bound`), and for
   `|I|, |L| ≤ h` and `2 * h * η < ε * δ` forces some single-block sum to have absolute
   value `≥ η` (`kernel_exists_block_abs_ge`, `exp_exists_block_abs_ge`).
3. Assuming the relative univariate exponential inequality `RelExpLowerBound` (Section 1,
   eq. (2)) for the cross exponents `q₁ i + q₂ l`, at least one of the two blocks
   satisfies the uniform `ℓ_∞` lower bound with constant `η` whenever `2 * h * η ≤ ε * δ`
   (`exp_two_block_dichotomy`, `kernel_two_block_dichotomy`).
-/

namespace ExpEliminate

open Finset

/-- Relative lower bound for a finite kernel mixture over index set `U` and node set `J`:
every nonzero coefficient vector `c` attains relative size at least `ε` at some node `j ∈ J`. -/
def RelKernelLowerBound {ι γ : Type*}
    (U : Finset ι) (hU : U.Nonempty) (J : Finset γ) (K : ι → γ → ℝ) (ε : ℝ) : Prop :=
  ∀ c : ι → ℝ, (∃ u ∈ U, c u ≠ 0) →
    ∃ j ∈ J,
      ε * U.sup' hU (fun u => |c u| * K u j) ≤ |∑ u ∈ U, c u * K u j|

/-- Relative univariate exponential inequality (Section 1, eq. (2)) for exponents `x` on `U`
and nodes `y` on `J`. -/
def RelExpLowerBound {ι γ : Type*}
    (U : Finset ι) (hU : U.Nonempty) (J : Finset γ) (x : ι → ℝ) (y : γ → ℝ) (ε : ℝ) : Prop :=
  RelKernelLowerBound U hU J (fun u j => Real.exp (x u * y j)) ε

/-- Exact algebraic two-block elimination identity canceling the unknown value `v`. -/
theorem elimination_identity {α β : Type*}
    (I : Finset α) (L : Finset β)
    (lam θ K₁ : α → ℝ) (mu φ K₂ : β → ℝ) (v : ℝ) :
    (∑ i ∈ I, lam i * (v - θ i) * K₁ i) * (∑ l ∈ L, mu l * K₂ l) -
      (∑ i ∈ I, lam i * K₁ i) * (∑ l ∈ L, mu l * (v - φ l) * K₂ l) =
    ∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l) := by
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  ring

/-- Exponential-kernel specialization of `elimination_identity`, combining
`exp (q₁ i * y) * exp (q₂ l * y) = exp ((q₁ i + q₂ l) * y)`. -/
theorem exp_elimination_identity {α β : Type*}
    (I : Finset α) (L : Finset β)
    (lam θ q₁ : α → ℝ) (mu φ q₂ : β → ℝ) (v y : ℝ) :
    (∑ i ∈ I, lam i * (v - θ i) * Real.exp (q₁ i * y)) *
        (∑ l ∈ L, mu l * Real.exp (q₂ l * y)) -
      (∑ i ∈ I, lam i * Real.exp (q₁ i * y)) *
        (∑ l ∈ L, mu l * (v - φ l) * Real.exp (q₂ l * y)) =
    ∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * Real.exp ((q₁ i + q₂ l) * y) := by
  rw [elimination_identity]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [← Real.exp_add, ← add_mul]

/-- Triangle-inequality bound for a nonnegative-kernel weighted sum in terms of its
maximum term. -/
theorem abs_sum_mul_le_card_mul_sup {α : Type*}
    {I : Finset α} (hI : I.Nonempty) {c K : α → ℝ}
    (hK : ∀ i ∈ I, 0 ≤ K i) :
    |∑ i ∈ I, c i * K i| ≤ (I.card : ℝ) * I.sup' hI (fun i => |c i| * K i) := by
  calc |∑ i ∈ I, c i * K i|
      ≤ ∑ i ∈ I, |c i * K i| := abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ I, |c i| * K i := by
        refine sum_congr rfl fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hK i hi)]
    _ ≤ ∑ _i ∈ I, I.sup' hI (fun i => |c i| * K i) :=
        sum_le_sum fun i hi => le_sup' (fun i => |c i| * K i) hi
    _ = (I.card : ℝ) * I.sup' hI (fun i => |c i| * K i) := by
        simp [nsmul_eq_mul]

/-- Pointwise upper bound on the eliminated cross-mixture sum in terms of the two
single-block signed sums and their per-block weighted maxima. -/
theorem abs_cross_sum_le {α β : Type*}
    {I : Finset α} {L : Finset β} (hI : I.Nonempty) (hL : L.Nonempty)
    {lam θ K₁ : α → ℝ} {mu φ K₂ : β → ℝ} {v : ℝ}
    (hK₁ : ∀ i ∈ I, 0 ≤ K₁ i) (hK₂ : ∀ l ∈ L, 0 ≤ K₂ l) :
    |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)| ≤
      |∑ i ∈ I, lam i * (v - θ i) * K₁ i| *
          ((L.card : ℝ) * L.sup' hL (fun l => |mu l| * K₂ l)) +
        |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
          ((I.card : ℝ) * I.sup' hI (fun i => |lam i| * K₁ i)) := by
  rw [← elimination_identity I L lam θ K₁ mu φ K₂ v]
  have hE₁ := abs_sum_mul_le_card_mul_sup hI hK₁ (c := lam)
  have hE₂ := abs_sum_mul_le_card_mul_sup hL hK₂ (c := mu)
  calc |((∑ i ∈ I, lam i * (v - θ i) * K₁ i) * (∑ l ∈ L, mu l * K₂ l)) -
          ((∑ i ∈ I, lam i * K₁ i) * (∑ l ∈ L, mu l * (v - φ l) * K₂ l))|
      ≤ |(∑ i ∈ I, lam i * (v - θ i) * K₁ i) * (∑ l ∈ L, mu l * K₂ l)| +
          |(∑ i ∈ I, lam i * K₁ i) * (∑ l ∈ L, mu l * (v - φ l) * K₂ l)| :=
        abs_sub _ _
    _ = |∑ i ∈ I, lam i * (v - θ i) * K₁ i| * |∑ l ∈ L, mu l * K₂ l| +
          |∑ l ∈ L, mu l * (v - φ l) * K₂ l| * |∑ i ∈ I, lam i * K₁ i| := by
        rw [abs_mul, abs_mul, mul_comm |∑ i ∈ I, lam i * K₁ i|]
    _ ≤ |∑ i ∈ I, lam i * (v - θ i) * K₁ i| *
            ((L.card : ℝ) * L.sup' hL (fun l => |mu l| * K₂ l)) +
          |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
            ((I.card : ℝ) * I.sup' hI (fun i => |lam i| * K₁ i)) := by
        gcongr

/-- When both per-block weighted maxima are at least `1`, the eliminated cross-mixture
is bounded by `(|I| + |L|) * max(|S₁|, |S₂|) * (M_λ * M_μ)`. -/
theorem abs_cross_sum_le_mul_max {α β : Type*}
    {I : Finset α} {L : Finset β} (hI : I.Nonempty) (hL : L.Nonempty)
    {lam θ K₁ : α → ℝ} {mu φ K₂ : β → ℝ} {v : ℝ}
    (hK₁ : ∀ i ∈ I, 0 ≤ K₁ i) (hK₂ : ∀ l ∈ L, 0 ≤ K₂ l)
    (hM₁ : 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i))
    (hM₂ : 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l)) :
    |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)| ≤
      ((I.card : ℝ) + (L.card : ℝ)) *
        max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
        (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) := by
  set M₁ := I.sup' hI (fun i => |lam i| * K₁ i)
  set M₂ := L.sup' hL (fun l => |mu l| * K₂ l)
  set S₁ := |∑ i ∈ I, lam i * (v - θ i) * K₁ i|
  set S₂ := |∑ l ∈ L, mu l * (v - φ l) * K₂ l|
  have hM₁_nonneg : 0 ≤ M₁ := by linarith
  have hM₂_nonneg : 0 ≤ M₂ := by linarith
  have hS₁_le : S₁ ≤ max S₁ S₂ := le_max_left S₁ S₂
  have hS₂_le : S₂ ≤ max S₁ S₂ := le_max_right S₁ S₂
  have hSmax_nonneg : 0 ≤ max S₁ S₂ := le_trans (abs_nonneg _) hS₁_le
  have hM₂_le : M₂ ≤ M₁ * M₂ := by nlinarith
  have hM₁_le : M₁ ≤ M₁ * M₂ := by nlinarith
  have hbase := abs_cross_sum_le hI hL hK₁ hK₂ (lam := lam) (θ := θ) (mu := mu) (φ := φ) (v := v)
  have h1 : S₁ * ((L.card : ℝ) * M₂) ≤ (L.card : ℝ) * max S₁ S₂ * (M₁ * M₂) := by
    have hL0 : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
    have : S₁ * ((L.card : ℝ) * M₂) ≤ max S₁ S₂ * ((L.card : ℝ) * (M₁ * M₂)) := by
      gcongr
    linarith
  have h2 : S₂ * ((I.card : ℝ) * M₁) ≤ (I.card : ℝ) * max S₁ S₂ * (M₁ * M₂) := by
    have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have : S₂ * ((I.card : ℝ) * M₁) ≤ max S₁ S₂ * ((I.card : ℝ) * (M₁ * M₂)) := by
      gcongr
    linarith
  linarith

/-- Lower bound on the largest absolute summand of the eliminated cross-mixture:
if `|φ l - θ i| ≥ δ` across `I × L`, then the maximum cross term is at least `δ * M_λ * M_μ`. -/
theorem delta_mul_sup_le_cross_sup {α β : Type*}
    {I : Finset α} {L : Finset β} (hI : I.Nonempty) (hL : L.Nonempty)
    {lam θ K₁ : α → ℝ} {mu φ K₂ : β → ℝ} {δ : ℝ}
    (hK₁ : ∀ i ∈ I, 0 ≤ K₁ i) (hK₂ : ∀ l ∈ L, 0 ≤ K₂ l)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|) :
    δ * (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) ≤
      (I ×ˢ L).sup' (hI.product hL)
        (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 * K₂ p.2)) := by
  obtain ⟨i, hi, hi_eq⟩ := exists_mem_eq_sup' hI (fun i => |lam i| * K₁ i)
  obtain ⟨l, hl, hl_eq⟩ := exists_mem_eq_sup' hL (fun l => |mu l| * K₂ l)
  rw [hi_eq, hl_eq]
  have hterm₁ : 0 ≤ |lam i| * K₁ i := mul_nonneg (abs_nonneg _) (hK₁ i hi)
  have hterm₂ : 0 ≤ |mu l| * K₂ l := mul_nonneg (abs_nonneg _) (hK₂ l hl)
  have hprod_nonneg : 0 ≤ (|lam i| * K₁ i) * (|mu l| * K₂ l) := mul_nonneg hterm₁ hterm₂
  have hstep :
      δ * ((|lam i| * K₁ i) * (|mu l| * K₂ l)) ≤
        |φ l - θ i| * ((|lam i| * K₁ i) * (|mu l| * K₂ l)) :=
    mul_le_mul_of_nonneg_right (hδ i hi l hl) hprod_nonneg
  have hrewrite :
      |φ l - θ i| * ((|lam i| * K₁ i) * (|mu l| * K₂ l)) =
        |lam i * mu l * (φ l - θ i)| * (K₁ i * K₂ l) := by
    rw [abs_mul, abs_mul]
    ring
  rw [hrewrite] at hstep
  have hmem : (i, l) ∈ I ×ˢ L := mem_product.mpr ⟨hi, hl⟩
  exact hstep.trans (le_sup'
    (fun p : α × β => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 * K₂ p.2)) hmem)

/-- A kernel bounded below by `1` preserves or increases the `ℓ_∞` norm of coefficients. -/
theorem sup_abs_le_sup_mul {α : Type*}
    {I : Finset α} (hI : I.Nonempty) {c K : α → ℝ}
    (hK : ∀ i ∈ I, 1 ≤ K i) :
    I.sup' hI (fun i => |c i|) ≤ I.sup' hI (fun i => |c i| * K i) := by
  refine sup'_le hI _ fun i hi => ?_
  calc |c i| = |c i| * 1 := (mul_one _).symm
    _ ≤ |c i| * K i := mul_le_mul_of_nonneg_left (hK i hi) (abs_nonneg _)
    _ ≤ I.sup' hI (fun i => |c i| * K i) := le_sup' (fun i => |c i| * K i) hi

/-- Supnorm-one coefficients weighted by a kernel `≥ 1` have weighted maximum `≥ 1`. -/
theorem one_le_sup_mul_of_sup_abs_eq_one {α : Type*}
    {I : Finset α} (hI : I.Nonempty) {c K : α → ℝ}
    (hc : I.sup' hI (fun i => |c i|) = 1) (hK : ∀ i ∈ I, 1 ≤ K i) :
    1 ≤ I.sup' hI (fun i => |c i| * K i) := by
  rw [← hc]
  exact sup_abs_le_sup_mul hI hK

/-- Sharp quantitative single-node witness lower bound for general nonnegative kernels:
a relative lower bound `ε` on the eliminated cross-mixture forces
`ε * δ / (|I| + |L|) ≤ max(|S₁|, |S₂|)`. -/
theorem kernel_witness_lower_bound {α β : Type*}
    {I : Finset α} {L : Finset β} (hI : I.Nonempty) (hL : L.Nonempty)
    {lam θ K₁ : α → ℝ} {mu φ K₂ : β → ℝ} {v δ ε : ℝ}
    (hK₁ : ∀ i ∈ I, 0 ≤ K₁ i) (hK₂ : ∀ l ∈ L, 0 ≤ K₂ l)
    (hM₁ : 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i))
    (hM₂ : 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l))
    (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ε * (I ×ˢ L).sup' (hI.product hL)
        (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 * K₂ p.2)) ≤
      |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)|) :
    ε * δ / ((I.card : ℝ) + (L.card : ℝ)) ≤
      max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| := by
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) + (L.card : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
    linarith
  rw [div_le_iff₀ hcard_pos]
  by_cases hε : 0 ≤ ε
  · have hM_pos :
        0 < I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l) := by
      nlinarith
    have hlow :
        ε * δ * (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) ≤
          |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)| := by
      calc ε * δ *
              (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l))
          = ε * (δ *
              (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l))) := by
            ring
        _ ≤ ε * (I ×ˢ L).sup' (hI.product hL)
              (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 * K₂ p.2)) :=
            mul_le_mul_of_nonneg_left (delta_mul_sup_le_cross_sup hI hL hK₁ hK₂ hδ) hε
        _ ≤ |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)| := hrel
    have hup := abs_cross_sum_le_mul_max hI hL hK₁ hK₂ hM₁ hM₂
      (lam := lam) (θ := θ) (mu := mu) (φ := φ) (v := v)
    have hcomb :
        ε * δ * (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) ≤
          max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
            ((I.card : ℝ) + (L.card : ℝ)) *
            (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) := by
      calc _ ≤ ((I.card : ℝ) + (L.card : ℝ)) *
                max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
                (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) :=
            hlow.trans hup
        _ = _ := by ring
    exact le_of_mul_le_mul_right hcomb hM_pos
  · have hε_neg : ε ≤ 0 := le_of_not_ge hε
    have hlhs : ε * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε_neg hδ_nonneg
    have hmax_nonneg :
        0 ≤ max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    exact hlhs.trans (mul_nonneg hmax_nonneg hcard_pos.le)

/-- Multi-node quantitative witness lower bound for general nonnegative kernels with block
sizes bounded by `h`: `∃ j ∈ J, ε * δ / (2 * h) ≤ max(|S₁ j|, |S₂ j|)`. -/
theorem kernel_exists_block_witness {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {lam θ : α → ℝ} {mu φ : β → ℝ} {v : γ → ℝ}
    {K₁ : α → γ → ℝ} {K₂ : β → γ → ℝ} {δ ε : ℝ}
    (hK₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ K₁ i j)
    (hK₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ K₂ l j)
    (hM₁ : ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i j))
    (hM₂ : ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l j))
    (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 j * K₂ p.2 j)) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i j * K₂ l j)|) :
    ∃ j ∈ J,
      ε * δ / (2 * (h : ℝ)) ≤
        max |∑ i ∈ I, lam i * (v j - θ i) * K₁ i j|
            |∑ l ∈ L, mu l * (v j - φ l) * K₂ l j| := by
  obtain ⟨j, hj, hrel_j⟩ := hrel
  refine ⟨j, hj, ?_⟩
  have hbound := kernel_witness_lower_bound hI hL (hK₁ j hj) (hK₂ j hj) (hM₁ j hj) (hM₂ j hj)
    hδ_nonneg hδ hrel_j (v := v j)
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) + (L.card : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
    linarith
  have hcard_le : (I.card : ℝ) + (L.card : ℝ) ≤ 2 * (h : ℝ) := by
    have hI' : (I.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hI_card
    have hL' : (L.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hL_card
    linarith
  by_cases hεδ : 0 ≤ ε * δ
  · exact (div_le_div_of_nonneg_left hεδ hcard_pos hcard_le).trans hbound
  · have h2h_nonneg : (0 : ℝ) ≤ 2 * (h : ℝ) := by linarith
    have hlhs : ε * δ / (2 * (h : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hεδ) h2h_nonneg
    exact hlhs.trans (le_trans (abs_nonneg _) (le_max_left _ _))

/-- Multi-node threshold form for general nonnegative kernels: if `2 * h * η < ε * δ`
(in fact `2 * h * η ≤ ε * δ`), some single-block signed sum has absolute value `≥ η`. -/
theorem kernel_exists_block_abs_ge {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {lam θ : α → ℝ} {mu φ : β → ℝ} {v : γ → ℝ}
    {K₁ : α → γ → ℝ} {K₂ : β → γ → ℝ} {δ ε η : ℝ}
    (hK₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ K₁ i j)
    (hK₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ K₂ l j)
    (hM₁ : ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i j))
    (hM₂ : ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l j))
    (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 j * K₂ p.2 j)) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i j * K₂ l j)|)
    (hη : 2 * (h : ℝ) * η < ε * δ) :
    ∃ j ∈ J,
      η ≤ |∑ i ∈ I, lam i * (v j - θ i) * K₁ i j| ∨
      η ≤ |∑ l ∈ L, mu l * (v j - φ l) * K₂ l j| := by
  obtain ⟨j, hj, hw⟩ := kernel_exists_block_witness hI hL hI_card hL_card
    hK₁ hK₂ hM₁ hM₂ hδ_pos.le hδ hrel (v := v)
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hI' : (I.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hI_card
    linarith
  have hη_lt : η < ε * δ / (2 * (h : ℝ)) := by
    rw [lt_div_iff₀ hh_pos]
    linarith
  have hmax : η ≤ max |∑ i ∈ I, lam i * (v j - θ i) * K₁ i j|
      |∑ l ∈ L, mu l * (v j - φ l) * K₂ l j| := hη_lt.le.trans hw
  exact ⟨j, hj, le_max_iff.mp hmax⟩

/-- Quantitative witness lower bound for exponential kernels `exp (q₁ i * y j)` and
`exp (q₂ l * y j)` with per-block weighted maxima `≥ 1`. -/
theorem exp_exists_block_witness {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {lam θ q₁ : α → ℝ} {mu φ q₂ : β → ℝ} {v y : γ → ℝ} {δ ε : ℝ}
    (hM₁ : ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * Real.exp (q₁ i * y j)))
    (hM₂ : ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * Real.exp (q₂ l * y j)))
    (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * Real.exp ((q₁ p.1 + q₂ p.2) * y j)) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * Real.exp ((q₁ i + q₂ l) * y j)|) :
    ∃ j ∈ J,
      ε * δ / (2 * (h : ℝ)) ≤
        max |∑ i ∈ I, lam i * (v j - θ i) * Real.exp (q₁ i * y j)|
            |∑ l ∈ L, mu l * (v j - φ l) * Real.exp (q₂ l * y j)| := by
  have hrel' : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| *
            (Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j))) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) *
          (Real.exp (q₁ i * y j) * Real.exp (q₂ l * y j))| := by
    obtain ⟨j, hj, hrel_j⟩ := hrel
    refine ⟨j, hj, ?_⟩
    have hfun :
        (fun p : α × β => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| *
            (Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j))) =
        (fun p : α × β => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| *
            Real.exp ((q₁ p.1 + q₂ p.2) * y j)) := by
      funext p
      rw [← Real.exp_add, ← add_mul]
    rw [hfun]
    have hsum :
        (∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) *
            (Real.exp (q₁ i * y j) * Real.exp (q₂ l * y j))) =
        ∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) *
            Real.exp ((q₁ i + q₂ l) * y j) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      rw [← Real.exp_add, ← add_mul]
    rw [hsum]
    exact hrel_j
  exact kernel_exists_block_witness hI hL hI_card hL_card
    (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ _ _ _ => (Real.exp_pos _).le)
    hM₁ hM₂ hδ_nonneg hδ hrel'

/-- Signed two-block elimination for exponential kernels with supnorm-one `lam, mu`,
cuts separated by `≥ δ > 0`, and nonnegative exponents `q₁ i * y j, q₂ l * y j ≥ 0`:
if the cross-mixture has a one-node relative lower bound `ε` and `2 * h * η < ε * δ`,
then some single-block signed sum has absolute value `≥ η`. -/
theorem exp_exists_block_abs_ge {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {lam θ q₁ : α → ℝ} {mu φ q₂ : β → ℝ} {v y : γ → ℝ} {δ ε η : ℝ}
    (hlam : I.sup' hI (fun i => |lam i|) = 1)
    (hmu : L.sup' hL (fun l => |mu l|) = 1)
    (hq₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ q₁ i * y j)
    (hq₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ q₂ l * y j)
    (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * Real.exp ((q₁ p.1 + q₂ p.2) * y j)) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * Real.exp ((q₁ i + q₂ l) * y j)|)
    (hη : 2 * (h : ℝ) * η < ε * δ) :
    ∃ j ∈ J,
      η ≤ |∑ i ∈ I, lam i * (v j - θ i) * Real.exp (q₁ i * y j)| ∨
      η ≤ |∑ l ∈ L, mu l * (v j - φ l) * Real.exp (q₂ l * y j)| := by
  have hM₁ : ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * Real.exp (q₁ i * y j)) :=
    fun j hj => one_le_sup_mul_of_sup_abs_eq_one hI hlam fun i hi => Real.one_le_exp (hq₁ j hj i hi)
  have hM₂ : ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * Real.exp (q₂ l * y j)) :=
    fun j hj => one_le_sup_mul_of_sup_abs_eq_one hL hmu fun l hl => Real.one_le_exp (hq₂ j hj l hl)
  obtain ⟨j, hj, hw⟩ := exp_exists_block_witness hI hL hI_card hL_card
    hM₁ hM₂ hδ_pos.le hδ hrel (v := v)
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hI' : (I.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hI_card
    linarith
  have hη_lt : η < ε * δ / (2 * (h : ℝ)) := by
    rw [lt_div_iff₀ hh_pos]
    linarith
  exact ⟨j, hj, le_max_iff.mp (hη_lt.le.trans hw)⟩

private lemma sup_abs_div_eq_one {α : Type*}
    {I : Finset α} (hI : I.Nonempty) {c : α → ℝ}
    (ha : 0 < I.sup' hI (fun i => |c i|)) :
    I.sup' hI (fun i => |c i / I.sup' hI (fun i => |c i|)|) = 1 := by
  set a := I.sup' hI (fun i => |c i|)
  apply le_antisymm
  · refine sup'_le hI _ fun i hi => ?_
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    exact le_sup' (fun i => |c i|) hi
  · obtain ⟨i, hi, hi_eq⟩ := exists_mem_eq_sup' hI (fun i => |c i|)
    have h1 : |c i / a| = 1 := by
      rw [abs_div, abs_of_pos ha, ← hi_eq, div_self ha.ne']
    rw [← h1]
    exact le_sup' (fun i => |c i / a|) hi

/-- General two-block dichotomy assuming a relative cross-kernel lower bound `ε`:
if per-unit coefficient maxima are `≥ 1` and `2 * h * η ≤ ε * δ`, then at least one of
the two blocks satisfies the uniform `ℓ_∞` lower bound with factor `η`. -/
theorem kernel_two_block_dichotomy {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {θ : α → ℝ} {φ : β → ℝ} {v : γ → ℝ}
    {K₁ : α → γ → ℝ} {K₂ : β → γ → ℝ} {δ ε η : ℝ}
    (hK₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ K₁ i j)
    (hK₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ K₂ l j)
    (hM₁ : ∀ lam : α → ℝ, I.sup' hI (fun i => |lam i|) = 1 →
      ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i j))
    (hM₂ : ∀ mu : β → ℝ, L.sup' hL (fun l => |mu l|) = 1 →
      ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l j))
    (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : RelKernelLowerBound (I ×ˢ L) (hI.product hL) J
      (fun p j => K₁ p.1 j * K₂ p.2 j) ε)
    (hη : 2 * (h : ℝ) * η ≤ ε * δ) :
    (∀ lam : α → ℝ, ∃ j ∈ J,
        η * I.sup' hI (fun i => |lam i|) ≤ |∑ i ∈ I, lam i * (v j - θ i) * K₁ i j|) ∨
    (∀ mu : β → ℝ, ∃ j ∈ J,
        η * L.sup' hL (fun l => |mu l|) ≤ |∑ l ∈ L, mu l * (v j - φ l) * K₂ l j|) := by
  by_contra hboth
  push_neg at hboth
  obtain ⟨⟨lam, hlam⟩, ⟨mu, hmu⟩⟩ := hboth
  have ⟨i₀, hi₀⟩ := hI
  have ⟨l₀, hl₀⟩ := hL
  obtain ⟨j₀, hj₀, _⟩ := hrel (fun _ => (1 : ℝ))
    ⟨(i₀, l₀), mem_product.mpr ⟨hi₀, hl₀⟩, one_ne_zero⟩
  set a := I.sup' hI (fun i => |lam i|)
  set b := L.sup' hL (fun l => |mu l|)
  have ha_nonneg : 0 ≤ a := le_trans (abs_nonneg (lam i₀)) (le_sup' (fun i => |lam i|) hi₀)
  have hb_nonneg : 0 ≤ b := le_trans (abs_nonneg (mu l₀)) (le_sup' (fun l => |mu l|) hl₀)
  have hηa_pos : 0 < η * a := lt_of_le_of_lt (abs_nonneg _) (hlam j₀ hj₀)
  have hηb_pos : 0 < η * b := lt_of_le_of_lt (abs_nonneg _) (hmu j₀ hj₀)
  have ha_pos : 0 < a := by
    by_contra ha0
    have : a = 0 := le_antisymm (le_of_not_gt ha0) ha_nonneg
    rw [this, mul_zero] at hηa_pos
    exact lt_irrefl _ hηa_pos
  have hb_pos : 0 < b := by
    by_contra hb0
    have : b = 0 := le_antisymm (le_of_not_gt hb0) hb_nonneg
    rw [this, mul_zero] at hηb_pos
    exact lt_irrefl _ hηb_pos
  let lam' : α → ℝ := fun i => lam i / a
  let mu' : β → ℝ := fun l => mu l / b
  have hlam'_sup : I.sup' hI (fun i => |lam' i|) = 1 := sup_abs_div_eq_one hI ha_pos
  have hmu'_sup : L.sup' hL (fun l => |mu' l|) = 1 := sup_abs_div_eq_one hL hb_pos
  obtain ⟨i₁, hi₁, hi₁_eq⟩ := exists_mem_eq_sup' hI (fun i => |lam' i|)
  obtain ⟨l₁, hl₁, hl₁_eq⟩ := exists_mem_eq_sup' hL (fun l => |mu' l|)
  have hi₁_one : |lam' i₁| = 1 := hi₁_eq.symm.trans hlam'_sup
  have hl₁_one : |mu' l₁| = 1 := hl₁_eq.symm.trans hmu'_sup
  let c : α × β → ℝ := fun p => lam' p.1 * mu' p.2 * (φ p.2 - θ p.1)
  have hc_ne : c (i₁, l₁) ≠ 0 := by
    intro hc0
    have hpos : 0 < |c (i₁, l₁)| := by
      dsimp [c]
      rw [abs_mul, abs_mul, hi₁_one, hl₁_one, one_mul, one_mul]
      exact lt_of_lt_of_le hδ_pos (hδ i₁ hi₁ l₁ hl₁)
    rw [hc0, abs_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨j, hj, hrel_j⟩ := hrel c ⟨(i₁, l₁), mem_product.mpr ⟨hi₁, hl₁⟩, hc_ne⟩
  rw [sum_product] at hrel_j
  obtain ⟨j', hj', hw⟩ := kernel_exists_block_witness hI hL hI_card hL_card
    hK₁ hK₂ (hM₁ lam' hlam'_sup) (hM₂ mu' hmu'_sup) hδ_pos.le hδ ⟨j, hj, hrel_j⟩ (v := v)
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hI' : (I.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hI_card
    linarith
  have hη_le : η ≤ ε * δ / (2 * (h : ℝ)) := by
    rw [le_div_iff₀ hh_pos]
    linarith
  have hS₁' : |∑ i ∈ I, lam' i * (v j' - θ i) * K₁ i j'| < η := by
    have hsum :
        (∑ i ∈ I, lam' i * (v j' - θ i) * K₁ i j') =
          (∑ i ∈ I, lam i * (v j' - θ i) * K₁ i j') / a := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      dsimp [lam']
      ring
    rw [hsum, abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    exact hlam j' hj'
  have hS₂' : |∑ l ∈ L, mu' l * (v j' - φ l) * K₂ l j'| < η := by
    have hsum :
        (∑ l ∈ L, mu' l * (v j' - φ l) * K₂ l j') =
          (∑ l ∈ L, mu l * (v j' - φ l) * K₂ l j') / b := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      dsimp [mu']
      ring
    rw [hsum, abs_div, abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
    exact hmu j' hj'
  exact not_lt_of_ge (hη_le.trans hw) (max_lt hS₁' hS₂')

/-- Section 2 signed two-block dichotomy assuming the relative univariate exponential
inequality `RelExpLowerBound` on the cross exponents `q₁ i + q₂ l`:
when cuts are separated by `≥ δ > 0`, exponents satisfy `q₁ i * y j, q₂ l * y j ≥ 0`,
and `2 * h * η ≤ ε * δ`, at least one block satisfies the uniform `ℓ_∞` lower bound
with constant `η`. -/
theorem exp_two_block_dichotomy {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {θ q₁ : α → ℝ} {φ q₂ : β → ℝ} {v y : γ → ℝ} {δ ε η : ℝ}
    (hq₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ q₁ i * y j)
    (hq₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ q₂ l * y j)
    (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : RelExpLowerBound (I ×ˢ L) (hI.product hL) J (fun p => q₁ p.1 + q₂ p.2) y ε)
    (hη : 2 * (h : ℝ) * η ≤ ε * δ) :
    (∀ lam : α → ℝ, ∃ j ∈ J,
        η * I.sup' hI (fun i => |lam i|) ≤
          |∑ i ∈ I, lam i * (v j - θ i) * Real.exp (q₁ i * y j)|) ∨
    (∀ mu : β → ℝ, ∃ j ∈ J,
        η * L.sup' hL (fun l => |mu l|) ≤
          |∑ l ∈ L, mu l * (v j - φ l) * Real.exp (q₂ l * y j)|) := by
  have hrelK : RelKernelLowerBound (I ×ˢ L) (hI.product hL) J
      (fun p j => Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j)) ε := by
    intro c hc
    obtain ⟨j, hj, hrel_j⟩ := hrel c hc
    refine ⟨j, hj, ?_⟩
    have hfun :
        (fun p : α × β => |c p| * (Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j))) =
        (fun p : α × β => |c p| * Real.exp ((q₁ p.1 + q₂ p.2) * y j)) := by
      funext p
      rw [← Real.exp_add, ← add_mul]
    rw [hfun]
    have hsum :
        (∑ p ∈ I ×ˢ L, c p * (Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j))) =
        ∑ p ∈ I ×ˢ L, c p * Real.exp ((q₁ p.1 + q₂ p.2) * y j) := by
      refine sum_congr rfl fun p _ => ?_
      rw [← Real.exp_add, ← add_mul]
    rw [hsum]
    exact hrel_j
  exact kernel_two_block_dichotomy hI hL hI_card hL_card
    (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ hlam j hj => one_le_sup_mul_of_sup_abs_eq_one hI hlam fun i hi =>
      Real.one_le_exp (hq₁ j hj i hi))
    (fun _ hmu j hj => one_le_sup_mul_of_sup_abs_eq_one hL hmu fun l hl =>
      Real.one_le_exp (hq₂ j hj l hl))
    hδ_pos hδ hrelK hη

end ExpEliminate
