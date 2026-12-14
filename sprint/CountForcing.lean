import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Count-Forcing Step for `vector_depth.md` (5)

Formalizes the finite counting and inversion step underlying equation (5) of
`sprint/vector_depth.md`:

1. **Selected counts in `{1, 2}` and sum-determined filler**:
   `m` independent selected counts are modeled as `s : Fin m → Bool` via
   `countNat : Bool → ℕ` (`false ↦ 1`, `true ↦ 2`) and `countReal : Bool → ℝ`.
   Their sum `selectedSum s = ∑ j, countNat (s j)` lies in `[m, 2m]`, taking at most
   `m + 1` values (`selectedSumIndex : (Fin m → Bool) → Fin (m + 1)`). Hence any subset
   of `Fin m → Bool` on which `s ↦ filler (selectedSum s)` is injective has cardinality
   at most `m + 1` (`card_le_succ_of_filler_inj`).

2. **Explicit coefficient / left-inverse lemmas turning `ℓ∞` error into exact equality**:
   - Rational coordinate separation: distinct rationals `p ≠ q` satisfy
     `((p.den * q.den : ℕ) : ℝ)⁻¹ ≤ |(p : ℝ) - (q : ℝ)|` (`abs_rat_sub_ge_inv_mul_den`),
     yielding `N⁻ᵃ` separation when `p.den * q.den ≤ N ^ a` (`abs_rat_sub_ge_inv_pow`) and
     `N⁻²ᵃ` separation when `p.den, q.den ≤ N ^ a` (`abs_rat_sub_ge_inv_pow_two`).
   - Exact real linear left inverse (`IsLeftInverse`) and scaled left inverse
     (`IsScaledLeftInverse`): an `ℓ∞` bound on the difference of affine images controls each
     coordinate difference via the `ℓ₁` row norm (`abs_sub_le_of_isLeftInverse`,
     `abs_coeff_mul_count_diff_le`), turning sufficiently small `ℓ∞` error into exact
     equality under `N⁻ᵃ` separation (`vec_eq_of_isLeftInverse_of_pow_sep`,
     `rat_vec_eq_of_isLeftInverse_of_linf_err`, `eq_of_same_filler_of_pow_sep`).
   - Single-column (constant-cut, `N⁻²ᵃ · scale`) and paired-column (`N⁻ᵃ · scale`)
     reductions from a matrix `A` with left inverse `Ainv`
     (`isScaledLeftInverse_of_singleColumn`, `isScaledLeftInverse_of_pairedColumns`).

3. **Small-statistic cardinality and density bounds over remaining base choices**:
   For an affine statistic `affineStat M filler other s l` with arbitrary term
   `other (filler (selectedSum s))` fixed within each filler value, the set of small-statistic
   assignments has cardinality `≤ m + 1` (`card_smallStatSet_le_of_scaledLeftInverse`,
   `card_smallStatSet_le_of_pow_sep`, `card_smallStatSet_le_of_singleColumn`,
   `card_smallStatSet_le_of_pairedColumns`, `card_ratAffineSmallStatSet_le`).
   Summing over a finite set `B` of base choices of remaining counts `R` gives the cardinal
   bound `≤ B.card * (m + 1)` (`card_prod_filter_le`, `card_familySmallStatSet_le`,
   `card_univ_familySmallStatSet_le`) and uniform density bound `(m + 1) / 2 ^ m`
   (`density_familySmallStatSet_le`, `density_familySmallStatSet_le_vectorDepth`).
-/

namespace CountForcing

open Finset
open scoped Classical

/-! ### Section 1: Selected counts in `{1, 2}` and sum-determined filler -/

/-- Count in `{1, 2}` encoded by a Boolean: `false ↦ 1`, `true ↦ 2`. -/
def countNat (b : Bool) : ℕ :=
  if b then 2 else 1

/-- Real-valued count in `{1, 2}` encoded by a Boolean. -/
def countReal (b : Bool) : ℝ :=
  (countNat b : ℝ)

/-- Sum of `m` selected counts in `{1, 2}`. -/
def selectedSum {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, countNat (s j)

/-- Concrete sum-constraint filler count: `total - selectedSum s`. -/
def fillerCount {m : ℕ} (total : ℕ) (s : Fin m → Bool) : ℕ :=
  total - selectedSum s

lemma one_le_countNat (b : Bool) : 1 ≤ countNat b := by
  cases b <;> decide

lemma countNat_le_two (b : Bool) : countNat b ≤ 2 := by
  cases b <;> decide

lemma abs_countReal_sub_eq_one {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    |countReal b₁ - countReal b₂| = 1 := by
  cases b₁ <;> cases b₂
  · exact (h rfl).elim
  · norm_num [countReal, countNat]
  · norm_num [countReal, countNat]
  · exact (h rfl).elim

lemma le_selectedSum {m : ℕ} (s : Fin m → Bool) : m ≤ selectedSum s := by
  calc
    m = ∑ _j : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ j : Fin m, countNat (s j) := Finset.sum_le_sum fun j _ => one_le_countNat (s j)

lemma selectedSum_le {m : ℕ} (s : Fin m → Bool) : selectedSum s ≤ 2 * m := by
  calc
    selectedSum s = ∑ j : Fin m, countNat (s j) := rfl
    _ ≤ ∑ _j : Fin m, (2 : ℕ) := Finset.sum_le_sum fun j _ => countNat_le_two (s j)
    _ = 2 * m := by simp [Nat.mul_comm]

/-- Re-indexing `selectedSum s ∈ [m, 2m]` into `Fin (m + 1)`. -/
def selectedSumIndex {m : ℕ} (s : Fin m → Bool) : Fin (m + 1) :=
  ⟨selectedSum s - m, by
    have hle := selectedSum_le s
    omega⟩

lemma selectedSum_eq_of_selectedSumIndex_eq {m : ℕ} {s₁ s₂ : Fin m → Bool}
    (h : selectedSumIndex s₁ = selectedSumIndex s₂) :
    selectedSum s₁ = selectedSum s₂ := by
  have hsub : selectedSum s₁ - m = selectedSum s₂ - m := congrArg Fin.val h
  have h₁ := le_selectedSum s₁
  have h₂ := le_selectedSum s₂
  omega

/-- If a sum-determined filler uniquely determines the selected assignment on `S`,
then `S` has cardinality at most `m + 1`. -/
theorem card_le_succ_of_filler_inj {m : ℕ} {Φ : Type*}
    (filler : ℕ → Φ) (S : Finset (Fin m → Bool))
    (hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, filler (selectedSum s₁) = filler (selectedSum s₂) → s₁ = s₂) :
    S.card ≤ m + 1 := by
  have hcard :
      S.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := by
    refine Finset.card_le_card_of_injOn selectedSumIndex
      (fun _ _ => Finset.mem_univ _) ?_
    intro s₁ hs₁ s₂ hs₂ hidx
    have hsum : selectedSum s₁ = selectedSum s₂ :=
      selectedSum_eq_of_selectedSumIndex_eq hidx
    exact hinj s₁ hs₁ s₂ hs₂ (congrArg filler hsum)
  simpa using hcard

/-! ### Section 2: Rational coordinate separation and real linear left inverses -/

/-- Exact separation of distinct rational numbers by the reciprocal of the product of
their denominators. -/
lemma abs_rat_sub_ge_inv_mul_den {p q : ℚ} (h : p ≠ q) :
    ((p.den * q.den : ℕ) : ℝ)⁻¹ ≤ |(p : ℝ) - (q : ℝ)| := by
  have hpden : (p.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
  have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hprod_pos : (0 : ℝ) < ((p.den * q.den : ℕ) : ℝ) := by
    have : 0 < p.den * q.den := Nat.mul_pos (Nat.pos_of_ne_zero p.den_nz) (Nat.pos_of_ne_zero q.den_nz)
    exact Nat.cast_pos.mpr this
  let z : ℤ := p.num * (q.den : ℤ) - q.num * (p.den : ℤ)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hq_eq : (p.num : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (p.den : ℚ) := by
      have hz' : p.num * (q.den : ℤ) = q.num * (p.den : ℤ) := sub_eq_zero.mp hz0
      exact_mod_cast hz'
    have hp_mul : p * (p.den : ℚ) = (p.num : ℚ) := Rat.mul_den_eq_num p
    have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hmul : p * ((p.den : ℚ) * (q.den : ℚ)) = q * ((p.den : ℚ) * (q.den : ℚ)) := by
      calc
        p * ((p.den : ℚ) * (q.den : ℚ)) = (p * (p.den : ℚ)) * (q.den : ℚ) := by ring
        _ = (p.num : ℚ) * (q.den : ℚ) := by rw [hp_mul]
        _ = (q.num : ℚ) * (p.den : ℚ) := hq_eq
        _ = (q * (q.den : ℚ)) * (p.den : ℚ) := by rw [hq_mul]
        _ = q * ((p.den : ℚ) * (q.den : ℚ)) := by ring
    have hden_ne : (p.den : ℚ) * (q.den : ℚ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr p.den_nz) (Nat.cast_ne_zero.mpr q.den_nz)
    exact h (mul_right_cancel₀ hden_ne hmul)
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hz1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    have hz1' : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := Int.cast_le.mpr hz1
    simpa [Int.cast_abs] using hz1'
  have hmul_eq : ((p : ℝ) - (q : ℝ)) * ((p.den * q.den : ℕ) : ℝ) = (z : ℝ) := by
    have hp_mul : (p : ℝ) * (p.den : ℝ) = (p.num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num p
    have hq_mul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num q
    calc
      ((p : ℝ) - (q : ℝ)) * ((p.den * q.den : ℕ) : ℝ)
          = ((p : ℝ) * (p.den : ℝ)) * (q.den : ℝ) - ((q : ℝ) * (q.den : ℝ)) * (p.den : ℝ) := by
              push_cast; ring
      _ = (p.num : ℝ) * (q.den : ℝ) - (q.num : ℝ) * (p.den : ℝ) := by
            rw [hp_mul, hq_mul]
      _ = (z : ℝ) := by
            dsimp [z]; push_cast; ring
  have h1 : (1 : ℝ) ≤ |(p : ℝ) - (q : ℝ)| * ((p.den * q.den : ℕ) : ℝ) := by
    calc
      (1 : ℝ) ≤ |(z : ℝ)| := hz_abs
      _ = |((p : ℝ) - (q : ℝ)) * ((p.den * q.den : ℕ) : ℝ)| := by rw [hmul_eq]
      _ = |(p : ℝ) - (q : ℝ)| * |((p.den * q.den : ℕ) : ℝ)| := abs_mul _ _
      _ = |(p : ℝ) - (q : ℝ)| * ((p.den * q.den : ℕ) : ℝ) := by rw [abs_of_pos hprod_pos]
  exact (inv_le_iff_one_le_mul₀ hprod_pos).mpr (by simpa [mul_comm] using h1)

/-- `N⁻ᵃ` separation for distinct rationals with `p.den * q.den ≤ N ^ a`. -/
lemma abs_rat_sub_ge_inv_pow {p q : ℚ} {N a : ℕ}
    (h : p ≠ q) (hden : p.den * q.den ≤ N ^ a) :
    ((N : ℝ) ^ a)⁻¹ ≤ |(p : ℝ) - (q : ℝ)| := by
  have hprod_pos : (0 : ℝ) < ((p.den * q.den : ℕ) : ℝ) := by
    have : 0 < p.den * q.den := Nat.mul_pos (Nat.pos_of_ne_zero p.den_nz) (Nat.pos_of_ne_zero q.den_nz)
    exact Nat.cast_pos.mpr this
  have hle : ((p.den * q.den : ℕ) : ℝ) ≤ (N : ℝ) ^ a := by
    exact_mod_cast hden
  exact le_trans (inv_anti₀ hprod_pos hle) (abs_rat_sub_ge_inv_mul_den h)

/-- `N⁻²ᵃ` separation for distinct rationals with individual denominators at most `N ^ a`. -/
lemma abs_rat_sub_ge_inv_pow_two {p q : ℚ} {N a : ℕ}
    (h : p ≠ q) (hp : p.den ≤ N ^ a) (hq : q.den ≤ N ^ a) :
    ((N : ℝ) ^ (2 * a))⁻¹ ≤ |(p : ℝ) - (q : ℝ)| := by
  have hden : p.den * q.den ≤ N ^ (2 * a) := by
    calc
      p.den * q.den ≤ N ^ a * N ^ a := Nat.mul_le_mul hp hq
      _ = N ^ (a + a) := (pow_add N a a).symm
      _ = N ^ (2 * a) := by rw [two_mul]
  exact abs_rat_sub_ge_inv_pow h hden

/-- Real linear left inverse relation `L * A = I`. -/
def IsLeftInverse {k u : ℕ} (L : Fin u → Fin k → ℝ) (A : Fin k → Fin u → ℝ) : Prop :=
  ∀ i c : Fin u, ∑ l : Fin k, L i l * A l c = if i = c then 1 else 0

/-- Scaled real linear left inverse relation `L * M = diag(coeff)`. -/
def IsScaledLeftInverse {k m : ℕ}
    (L : Fin m → Fin k → ℝ) (M : Fin k → Fin m → ℝ) (coeff : Fin m → ℝ) : Prop :=
  ∀ j j' : Fin m, ∑ l : Fin k, L j l * M l j' = if j = j' then coeff j else 0

lemma isScaledLeftInverse_one_iff {k m : ℕ}
    (L : Fin m → Fin k → ℝ) (M : Fin k → Fin m → ℝ) :
    IsScaledLeftInverse L M (fun _ => 1) ↔ IsLeftInverse L M :=
  Iff.rfl

/-- Single-column specialization (constant-cut case of `vector_depth.md` (5)):
each selected count `j` scales a distinct column `idx j` of `A` by `coeff j`. -/
lemma isScaledLeftInverse_of_singleColumn {k u m : ℕ}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {idx : Fin m → Fin u} (hidx : Function.Injective idx)
    (coeff : Fin m → ℝ) :
    IsScaledLeftInverse (fun j l => Ainv (idx j) l)
      (fun l j => A l (idx j) * coeff j) coeff := by
  intro j j'
  calc
    ∑ l : Fin k, Ainv (idx j) l * (A l (idx j') * coeff j')
        = (∑ l : Fin k, Ainv (idx j) l * A l (idx j')) * coeff j' := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
    _ = (if idx j = idx j' then (1 : ℝ) else 0) * coeff j' := by
            rw [hinv (idx j) (idx j')]
    _ = if j = j' then coeff j else 0 := by
            by_cases h : j = j'
            · subst h; simp
            · have hne : idx j ≠ idx j' := fun heq => h (hidx heq)
              simp [h, hne]

/-- Paired-column specialization (varying-cut case of `vector_depth.md` (4)–(5)):
each selected count `j` scales columns `idx₁ j` and `idx₂ j` of `A`, where `idx₂` is
injective and disjoint from the range of `idx₁`. Selecting row `idx₂ j` of `Ainv`
isolates `coeff₂ j`. -/
lemma isScaledLeftInverse_of_pairedColumns {k u m : ℕ}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {idx₁ idx₂ : Fin m → Fin u}
    (hidx₂ : Function.Injective idx₂)
    (hdisj : ∀ j j', idx₂ j ≠ idx₁ j')
    (coeff₁ coeff₂ : Fin m → ℝ) :
    IsScaledLeftInverse (fun j l => Ainv (idx₂ j) l)
      (fun l j => A l (idx₁ j) * coeff₁ j + A l (idx₂ j) * coeff₂ j) coeff₂ := by
  intro j j'
  calc
    ∑ l : Fin k, Ainv (idx₂ j) l * (A l (idx₁ j') * coeff₁ j' + A l (idx₂ j') * coeff₂ j')
        = (∑ l : Fin k, Ainv (idx₂ j) l * A l (idx₁ j')) * coeff₁ j'
          + (∑ l : Fin k, Ainv (idx₂ j) l * A l (idx₂ j')) * coeff₂ j' := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
    _ = (if idx₂ j = idx₁ j' then (1 : ℝ) else 0) * coeff₁ j'
          + (if idx₂ j = idx₂ j' then (1 : ℝ) else 0) * coeff₂ j' := by
            rw [hinv (idx₂ j) (idx₁ j'), hinv (idx₂ j) (idx₂ j')]
    _ = if j = j' then coeff₂ j else 0 := by
            have hd : idx₂ j ≠ idx₁ j' := hdisj j j'
            by_cases h : j = j'
            · subst h; simp [hd]
            · have hne : idx₂ j ≠ idx₂ j' := fun heq => h (hidx₂ heq)
              simp [hd, h, hne]

/-- Multiplying an affine difference by a real linear left inverse recovers the exact
coordinate difference and bounds it by the row `ℓ₁` norm times the `ℓ∞` error. -/
lemma abs_sub_le_of_isLeftInverse {k u : ℕ}
    {L : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse L A)
    (x₁ x₂ : Fin u → ℝ) (b : Fin k → ℝ) {δ : ℝ}
    (herr : ∀ l : Fin k,
      |(∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l)| ≤ δ)
    (i : Fin u) :
    |x₁ i - x₂ i| ≤ (∑ l : Fin k, |L i l|) * δ := by
  have hrec :
      ∑ l : Fin k, L i l *
        ((∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l)) =
        x₁ i - x₂ i := by
    calc
      ∑ l : Fin k, L i l *
          ((∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l))
          = ∑ l : Fin k, ∑ c : Fin u, L i l * (A l c * (x₁ c - x₂ c)) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have hdiff :
                  (∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l) =
                    ∑ c : Fin u, A l c * (x₁ c - x₂ c) := by
                rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
              rw [hdiff, Finset.mul_sum]
      _ = ∑ c : Fin u, (∑ l : Fin k, L i l * A l c) * (x₁ c - x₂ c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ c : Fin u, (if i = c then (1 : ℝ) else 0) * (x₁ c - x₂ c) := by
            refine Finset.sum_congr rfl fun c _ => by rw [hinv i c]
      _ = x₁ i - x₂ i := by simp
  calc
    |x₁ i - x₂ i|
        = |∑ l : Fin k, L i l *
            ((∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l))| := by
            rw [hrec]
    _ ≤ ∑ l : Fin k, |L i l *
          ((∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin k, |L i l| *
          |(∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l)| := by
          refine Finset.sum_congr rfl fun l _ => abs_mul _ _
    _ ≤ ∑ l : Fin k, |L i l| * δ :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (herr l) (abs_nonneg _)
    _ = (∑ l : Fin k, |L i l|) * δ := (Finset.sum_mul _ _ _).symm

/-- Explicit coefficient/inverse lemma turning an `ℓ∞` affine error bound into exact
vector equality using `N⁻ᵃ · scale` coordinate separation. -/
theorem vec_eq_of_isLeftInverse_of_pow_sep {k u : ℕ}
    {L : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse L A)
    {x₁ x₂ : Fin u → ℝ} {b : Fin k → ℝ}
    {N a : ℕ} {C δ scale : ℝ}
    (hL : ∀ i l, |L i l| ≤ C)
    (hδ0 : 0 ≤ δ)
    (hsep : ∀ i, x₁ i ≠ x₂ i → ((N : ℝ) ^ a)⁻¹ * scale ≤ |x₁ i - x₂ i|)
    (herr : ∀ l : Fin k,
      |(∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l)| ≤ δ)
    (hsmall : (k : ℝ) * C * δ < ((N : ℝ) ^ a)⁻¹ * scale) :
    x₁ = x₂ := by
  funext i
  by_contra hne
  have h1 : ((N : ℝ) ^ a)⁻¹ * scale ≤ |x₁ i - x₂ i| := hsep i hne
  have h2 : |x₁ i - x₂ i| ≤ (∑ l : Fin k, |L i l|) * δ :=
    abs_sub_le_of_isLeftInverse hinv x₁ x₂ b herr i
  have hrow : ∑ l : Fin k, |L i l| ≤ (k : ℝ) * C := by
    calc
      ∑ l : Fin k, |L i l| ≤ ∑ _l : Fin k, C := Finset.sum_le_sum fun l _ => hL i l
      _ = (k : ℝ) * C := by simp
  have h3 : (∑ l : Fin k, |L i l|) * δ ≤ (k : ℝ) * C * δ :=
    mul_le_mul_of_nonneg_right hrow hδ0
  linarith

/-- Explicit inverse lemma turning an `ℓ∞` affine error bound into exact equality of
rational coordinate vectors using `N⁻ᵃ` rational separation. -/
theorem rat_vec_eq_of_isLeftInverse_of_linf_err {k u : ℕ}
    {L : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse L A)
    {q₁ q₂ : Fin u → ℚ} {b : Fin k → ℝ}
    {N a : ℕ} {C δ : ℝ}
    (hL : ∀ i l, |L i l| ≤ C)
    (hδ0 : 0 ≤ δ)
    (hden : ∀ i, (q₁ i).den * (q₂ i).den ≤ N ^ a)
    (herr : ∀ l : Fin k,
      |(∑ c : Fin u, A l c * (q₁ c : ℝ) + b l) - (∑ c : Fin u, A l c * (q₂ c : ℝ) + b l)| ≤ δ)
    (hsmall : (k : ℝ) * C * δ < ((N : ℝ) ^ a)⁻¹) :
    q₁ = q₂ := by
  have hcast : (fun c => (q₁ c : ℝ)) = (fun c => (q₂ c : ℝ)) := by
    refine vec_eq_of_isLeftInverse_of_pow_sep (scale := (1 : ℝ)) hinv hL hδ0 ?_ herr
      (by simpa using hsmall)
    intro i hne
    have hqne : q₁ i ≠ q₂ i := fun h => hne (by rw [h])
    simpa using abs_rat_sub_ge_inv_pow hqne (hden i)
  funext i
  exact Rat.cast_injective (congrFun hcast i)

/-! ### Section 3: Affine statistic with filler-dependent other term and uniqueness -/

/-- Real affine map from `m` Boolean selected counts in `{1, 2}` to `k` statistic coordinates,
plus an arbitrary `other` term fixed within each value of `filler (selectedSum s)`. -/
def affineStat {m k : ℕ} {Φ : Type*}
    (M : Fin k → Fin m → ℝ) (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    (s : Fin m → Bool) (l : Fin k) : ℝ :=
  (∑ j : Fin m, M l j * countReal (s j)) + other (filler (selectedSum s)) l

/-- Scaled left inverse controls `|coeff j| * |countReal (s₁ j) - countReal (s₂ j)|`
for two assignments sharing the same filler value. -/
lemma abs_coeff_mul_count_diff_le {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    {filler : ℕ → Φ} {other : Φ → Fin k → ℝ}
    {s₁ s₂ : Fin m → Bool}
    (hfill : filler (selectedSum s₁) = filler (selectedSum s₂))
    {δ : ℝ}
    (herr : ∀ l : Fin k,
      |affineStat M filler other s₁ l - affineStat M filler other s₂ l| ≤ δ)
    (j : Fin m) :
    |coeff j| * |countReal (s₁ j) - countReal (s₂ j)| ≤ (∑ l : Fin k, |L j l|) * δ := by
  have hrec :
      ∑ l : Fin k, L j l *
        (affineStat M filler other s₁ l - affineStat M filler other s₂ l) =
        coeff j * (countReal (s₁ j) - countReal (s₂ j)) := by
    calc
      ∑ l : Fin k, L j l *
          (affineStat M filler other s₁ l - affineStat M filler other s₂ l)
          = ∑ l : Fin k, ∑ j' : Fin m,
              L j l * (M l j' * (countReal (s₁ j') - countReal (s₂ j'))) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have hdiff :
                  affineStat M filler other s₁ l - affineStat M filler other s₂ l =
                    ∑ j' : Fin m, M l j' * (countReal (s₁ j') - countReal (s₂ j')) := by
                unfold affineStat
                rw [hfill, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j' _ => by ring
              rw [hdiff, Finset.mul_sum]
      _ = ∑ j' : Fin m, (∑ l : Fin k, L j l * M l j') *
            (countReal (s₁ j') - countReal (s₂ j')) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ j' : Fin m, (if j = j' then coeff j else 0) *
            (countReal (s₁ j') - countReal (s₂ j')) := by
            refine Finset.sum_congr rfl fun j' _ => by rw [hinv j j']
      _ = coeff j * (countReal (s₁ j) - countReal (s₂ j)) := by simp
  calc
    |coeff j| * |countReal (s₁ j) - countReal (s₂ j)|
        = |coeff j * (countReal (s₁ j) - countReal (s₂ j))| := (abs_mul _ _).symm
    _ = |∑ l : Fin k, L j l *
          (affineStat M filler other s₁ l - affineStat M filler other s₂ l)| := by
          rw [hrec]
    _ ≤ ∑ l : Fin k, |L j l *
          (affineStat M filler other s₁ l - affineStat M filler other s₂ l)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin k, |L j l| *
          |affineStat M filler other s₁ l - affineStat M filler other s₂ l| := by
          refine Finset.sum_congr rfl fun l _ => abs_mul _ _
    _ ≤ ∑ l : Fin k, |L j l| * δ :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (herr l) (abs_nonneg _)
    _ = (∑ l : Fin k, |L j l|) * δ := (Finset.sum_mul _ _ _).symm

/-- Within a fixed filler value, a scaled left inverse turns a sufficiently small `ℓ∞`
error on `affineStat` into exact equality of the Boolean count assignments. -/
theorem eq_of_same_filler_of_scaledLeftInverse {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    {filler : ℕ → Φ} {other : Φ → Fin k → ℝ}
    {s₁ s₂ : Fin m → Bool}
    (hfill : filler (selectedSum s₁) = filler (selectedSum s₂))
    {δ : ℝ}
    (herr : ∀ l : Fin k,
      |affineStat M filler other s₁ l - affineStat M filler other s₂ l| ≤ δ)
    (hgap : ∀ j : Fin m, (∑ l : Fin k, |L j l|) * δ < |coeff j|) :
    s₁ = s₂ := by
  funext j
  by_contra hne
  have h1 := abs_coeff_mul_count_diff_le hinv hfill herr j
  rw [abs_countReal_sub_eq_one hne, mul_one] at h1
  linarith [hgap j]

/-- Explicit coefficient/inverse lemma turning an `ℓ∞` error bound on `affineStat` into
exact equality of Boolean selected counts using `N⁻ᵃ · scale` coefficient separation. -/
theorem eq_of_same_filler_of_pow_sep {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    {filler : ℕ → Φ} {other : Φ → Fin k → ℝ}
    {s₁ s₂ : Fin m → Bool}
    (hfill : filler (selectedSum s₁) = filler (selectedSum s₂))
    {N a : ℕ} {C δ scale : ℝ}
    (hL : ∀ j l, |L j l| ≤ C)
    (hδ0 : 0 ≤ δ)
    (hcoeff : ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff j|)
    (herr : ∀ l : Fin k,
      |affineStat M filler other s₁ l - affineStat M filler other s₂ l| ≤ δ)
    (hsmall : (k : ℝ) * C * δ < ((N : ℝ) ^ a)⁻¹ * scale) :
    s₁ = s₂ := by
  refine eq_of_same_filler_of_scaledLeftInverse hinv hfill herr fun j => ?_
  have hrow : ∑ l : Fin k, |L j l| ≤ (k : ℝ) * C := by
    calc
      ∑ l : Fin k, |L j l| ≤ ∑ _l : Fin k, C := Finset.sum_le_sum fun l _ => hL j l
      _ = (k : ℝ) * C := by simp
  have hmul : (∑ l : Fin k, |L j l|) * δ ≤ (k : ℝ) * C * δ :=
    mul_le_mul_of_nonneg_right hrow hδ0
  linarith [hcoeff j]

/-- Coefficient lower bound for the constant-cut case (`w ≥ N⁻ᵃ`, `|v - θ| ≥ N⁻ᵃ`,
`eFactor ≥ scale ≥ 0` implies `|w * (v - θ) * eFactor| ≥ N⁻²ᵃ * scale`). -/
lemma abs_constCut_coeff_ge {N a : ℕ} {w v θ eFactor scale : ℝ}
    (hN : 0 < N)
    (hw : ((N : ℝ) ^ a)⁻¹ ≤ w)
    (hv : ((N : ℝ) ^ a)⁻¹ ≤ |v - θ|)
    (hscale0 : 0 ≤ scale)
    (he : scale ≤ eFactor) :
    ((N : ℝ) ^ (2 * a))⁻¹ * scale ≤ |w * (v - θ) * eFactor| := by
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hN) a
  have hinv_nonneg : (0 : ℝ) ≤ ((N : ℝ) ^ a)⁻¹ := inv_nonneg.mpr (le_of_lt hpow_pos)
  have hw0 : 0 ≤ w := le_trans hinv_nonneg hw
  have he0 : 0 ≤ eFactor := le_trans hscale0 he
  have hinv_mul : ((N : ℝ) ^ (2 * a))⁻¹ = ((N : ℝ) ^ a)⁻¹ * ((N : ℝ) ^ a)⁻¹ := by
    rw [two_mul, pow_add, mul_inv]
  rw [hinv_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg he0]
  have h1 : ((N : ℝ) ^ a)⁻¹ * ((N : ℝ) ^ a)⁻¹ ≤ w * |v - θ| :=
    mul_le_mul hw hv hinv_nonneg hw0
  exact mul_le_mul h1 he hscale0 (mul_nonneg hw0 (abs_nonneg _))

/-- Coefficient lower bound for the paired-column case (`w ≥ N⁻ᵃ`, `eFactor ≥ scale ≥ 0`
implies `|-(w * eFactor)| ≥ N⁻ᵃ * scale`). -/
lemma abs_paired_coeff_ge {N a : ℕ} {w eFactor scale : ℝ}
    (hN : 0 < N)
    (hw : ((N : ℝ) ^ a)⁻¹ ≤ w)
    (hscale0 : 0 ≤ scale)
    (he : scale ≤ eFactor) :
    ((N : ℝ) ^ a)⁻¹ * scale ≤ |-(w * eFactor)| := by
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hN) a
  have hinv_nonneg : (0 : ℝ) ≤ ((N : ℝ) ^ a)⁻¹ := inv_nonneg.mpr (le_of_lt hpow_pos)
  have hw0 : 0 ≤ w := le_trans hinv_nonneg hw
  have he0 : 0 ≤ eFactor := le_trans hscale0 he
  rw [abs_neg, abs_mul, abs_of_nonneg hw0, abs_of_nonneg he0]
  exact mul_le_mul hw he hscale0 hw0

/-! ### Section 4: `≤ m + 1` possibilities for small statistics -/

/-- Set of selected count assignments whose `k` affine statistics all have magnitude `≤ ε`. -/
noncomputable def smallStatSet {m k : ℕ} {Φ : Type*}
    (M : Fin k → Fin m → ℝ) (filler : ℕ → Φ) (other : Φ → Fin k → ℝ) (ε : ℝ) :
    Finset (Fin m → Bool) :=
  Finset.univ.filter (fun s => ∀ l : Fin k, |affineStat M filler other s l| ≤ ε)

lemma abs_sub_le_two_mul_of_le {x y ε : ℝ} (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    |x - y| ≤ 2 * ε := by
  calc
    |x - y| ≤ |x| + |y| := abs_sub x y
    _ ≤ ε + ε := add_le_add hx hy
    _ = 2 * ε := by ring

/-- At most `m + 1` selected count assignments have all `k` statistics bounded by `ε`,
given a scaled left inverse whose row `ℓ₁` norms beat the coefficient magnitudes. -/
theorem card_smallStatSet_le_of_scaledLeftInverse {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ) {ε : ℝ}
    (hgap : ∀ j : Fin m, (∑ l : Fin k, |L j l|) * (2 * ε) < |coeff j|) :
    (smallStatSet M filler other ε).card ≤ m + 1 := by
  refine card_le_succ_of_filler_inj filler _ ?_
  intro s₁ hs₁ s₂ hs₂ hfill
  have h₁ : ∀ l : Fin k, |affineStat M filler other s₁ l| ≤ ε := (Finset.mem_filter.mp hs₁).2
  have h₂ : ∀ l : Fin k, |affineStat M filler other s₂ l| ≤ ε := (Finset.mem_filter.mp hs₂).2
  exact eq_of_same_filler_of_scaledLeftInverse (other := other) hinv hfill
    (fun l => abs_sub_le_two_mul_of_le (h₁ l) (h₂ l)) hgap

/-- At most `m + 1` small-statistic assignments under an entrywise inverse bound `C`,
`N⁻ᵃ · scale` coefficient separation, and `2 * k * C * ε < N⁻ᵃ * scale`. -/
theorem card_smallStatSet_le_of_pow_sep {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hL : ∀ j l, |L j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (smallStatSet M filler other ε).card ≤ m + 1 := by
  refine card_le_succ_of_filler_inj filler _ ?_
  intro s₁ hs₁ s₂ hs₂ hfill
  have h₁ : ∀ l : Fin k, |affineStat M filler other s₁ l| ≤ ε := (Finset.mem_filter.mp hs₁).2
  have h₂ : ∀ l : Fin k, |affineStat M filler other s₂ l| ≤ ε := (Finset.mem_filter.mp hs₂).2
  refine eq_of_same_filler_of_pow_sep hinv hfill hL (by linarith) hcoeff
    (fun l => abs_sub_le_two_mul_of_le (h₁ l) (h₂ l)) (by linarith)

/-- Constant-cut specialization of `vector_depth.md` (5): `≤ m + 1` small-statistic
assignments using `N⁻²ᵃ · scale` separation from `w_j ≥ N⁻ᵃ`, `|v_j - θ| ≥ N⁻ᵃ`,
and `eFactor_j ≥ scale`. -/
theorem card_smallStatSet_le_of_singleColumn {m k u : ℕ} {Φ : Type*}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {idx : Fin m → Fin u} (hidx : Function.Injective idx)
    (w v eFactor : Fin m → ℝ) (θ : ℝ)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hN : 0 < N)
    (hAinv : ∀ i l, |Ainv i l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hscale0 : 0 ≤ scale)
    (hw : ∀ j, ((N : ℝ) ^ a)⁻¹ ≤ w j)
    (hv : ∀ j, ((N : ℝ) ^ a)⁻¹ ≤ |v j - θ|)
    (he : ∀ j, scale ≤ eFactor j)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ (2 * a))⁻¹ * scale) :
    (smallStatSet (fun l j => A l (idx j) * (w j * (v j - θ) * eFactor j))
      filler other ε).card ≤ m + 1 := by
  refine card_smallStatSet_le_of_pow_sep
    (isScaledLeftInverse_of_singleColumn hinv hidx (fun j => w j * (v j - θ) * eFactor j))
    filler other (fun j l => hAinv (idx j) l) hε0 ?_ hsmall
  intro j
  exact abs_constCut_coeff_ge hN (hw j) (hv j) hscale0 (he j)

/-- Paired-column specialization of `vector_depth.md` (4)–(5): `≤ m + 1` small-statistic
assignments using `N⁻ᵃ · scale` separation from the second column of each pair. -/
theorem card_smallStatSet_le_of_pairedColumns {m k u : ℕ} {Φ : Type*}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {idx₁ idx₂ : Fin m → Fin u}
    (hidx₂ : Function.Injective idx₂)
    (hdisj : ∀ j j', idx₂ j ≠ idx₁ j')
    (coeff₁ w eFactor : Fin m → ℝ)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hN : 0 < N)
    (hAinv : ∀ i l, |Ainv i l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hscale0 : 0 ≤ scale)
    (hw : ∀ j, ((N : ℝ) ^ a)⁻¹ ≤ w j)
    (he : ∀ j, scale ≤ eFactor j)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (smallStatSet
      (fun l j => A l (idx₁ j) * coeff₁ j + A l (idx₂ j) * (-(w j * eFactor j)))
      filler other ε).card ≤ m + 1 := by
  refine card_smallStatSet_le_of_pow_sep
    (isScaledLeftInverse_of_pairedColumns hinv hidx₂ hdisj coeff₁ (fun j => -(w j * eFactor j)))
    filler other (fun j l => hAinv (idx₂ j) l) hε0 ?_ hsmall
  intro j
  exact abs_paired_coeff_ge hN (hw j) hscale0 (he j)

/-- Affine statistic through a rational coordinate map `q : (Fin m → Bool) → (Fin u → ℚ)`
and a real matrix `A`, with filler-dependent `other` term. -/
def ratAffineStat {m k u : ℕ} {Φ : Type*}
    (A : Fin k → Fin u → ℝ) (q : (Fin m → Bool) → (Fin u → ℚ))
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    (s : Fin m → Bool) (l : Fin k) : ℝ :=
  (∑ c : Fin u, A l c * (q s c : ℝ)) + other (filler (selectedSum s)) l

/-- Rational-coordinate-separation variant: if `q` is injective with denominator products
at most `N ^ a` and `A` has left inverse `Ainv` bounded by `C`, then `2 * k * C * ε < N⁻ᵃ`
implies at most `m + 1` small-statistic assignments. -/
theorem card_ratAffineSmallStatSet_le {m k u : ℕ} {Φ : Type*}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {q : (Fin m → Bool) → (Fin u → ℚ)} (hq : Function.Injective q)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    {N a : ℕ} {C ε : ℝ}
    (hAinv : ∀ i l, |Ainv i l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hden : ∀ s₁ s₂ c, (q s₁ c).den * (q s₂ c).den ≤ N ^ a)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹) :
    (Finset.univ.filter (fun s => ∀ l : Fin k, |ratAffineStat A q filler other s l| ≤ ε)).card ≤
      m + 1 := by
  refine card_le_succ_of_filler_inj filler _ ?_
  intro s₁ hs₁ s₂ hs₂ hfill
  have h₁ : ∀ l : Fin k, |ratAffineStat A q filler other s₁ l| ≤ ε := (Finset.mem_filter.mp hs₁).2
  have h₂ : ∀ l : Fin k, |ratAffineStat A q filler other s₂ l| ≤ ε := (Finset.mem_filter.mp hs₂).2
  have hqeq : q s₁ = q s₂ := by
    refine rat_vec_eq_of_isLeftInverse_of_linf_err (b := other (filler (selectedSum s₁)))
      (δ := 2 * ε) hinv hAinv (by linarith) (hden s₁ s₂) ?_ (by linarith)
    intro l
    have hsub := abs_sub_le_two_mul_of_le (h₁ l) (h₂ l)
    simpa [ratAffineStat, hfill] using hsub
  exact hq hqeq

/-! ### Section 5: Cardinal and uniform density bounds over finite remaining base choices -/

/-- General slice-counting bound over a finite base set `B` of remaining count choices. -/
theorem card_prod_filter_le {R : Type*} {m : ℕ}
    (B : Finset R) (P : R → (Fin m → Bool) → Prop)
    [DecidablePred (fun p : R × (Fin m → Bool) => P p.1 p.2)]
    [∀ r, DecidablePred (P r)]
    (hslice : ∀ r ∈ B, (Finset.univ.filter (P r)).card ≤ m + 1) :
    ((B ×ˢ (Finset.univ : Finset (Fin m → Bool))).filter (fun p => P p.1 p.2)).card ≤
      B.card * (m + 1) := by
  rw [Finset.card_filter, Finset.sum_product]
  calc
    ∑ r ∈ B, ∑ s : Fin m → Bool, (if P r s then 1 else 0)
        = ∑ r ∈ B, (Finset.univ.filter (P r)).card := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.card_filter]
    _ ≤ ∑ _r ∈ B, (m + 1) := Finset.sum_le_sum hslice
    _ = B.card * (m + 1) := by simp

/-- Family of `(r, s)` pairs (remaining choice `r ∈ B`, selected counts `s : Fin m → Bool`)
whose `k` affine statistics all have magnitude at most `ε`. -/
noncomputable def familySmallStatSet {R : Type*} {m k : ℕ} {Φ : Type*}
    (B : Finset R)
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ) (ε : ℝ) :
    Finset (R × (Fin m → Bool)) :=
  (B ×ˢ (Finset.univ : Finset (Fin m → Bool))).filter
    (fun p => ∀ l : Fin k, |affineStat (M p.1) (filler p.1) (other p.1) p.2 l| ≤ ε)

/-- Cardinal bound over a finite set `B` of base choices of remaining counts:
if each `r ∈ B` admits a scaled left inverse with `N⁻ᵃ · scale` separation and
`2 * k * C * ε < N⁻ᵃ * scale`, then at most `B.card * (m + 1)` pairs have all statistics `≤ ε`. -/
theorem card_familySmallStatSet_le {R : Type*} {m k : ℕ} {Φ : Type*}
    (B : Finset R)
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r ∈ B, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r ∈ B, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r ∈ B, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (familySmallStatSet B M filler other ε).card ≤ B.card * (m + 1) := by
  unfold familySmallStatSet
  refine card_prod_filter_le B
    (fun r s => ∀ l : Fin k, |affineStat (M r) (filler r) (other r) s l| ≤ ε) fun r hr => ?_
  exact card_smallStatSet_le_of_pow_sep
    (hinv r hr) (filler r) (other r) (hL r hr) hε0 (hcoeff r hr) hsmall

/-- Cardinal bound over a finite set `B` of base choices of remaining counts for the
rational-coordinate-separation model. -/
theorem card_familyRatAffineSmallStatSet_le {R : Type*} {m k u : ℕ} {Φ : Type*}
    (B : Finset R)
    (A : R → Fin k → Fin u → ℝ) (Ainv : R → Fin u → Fin k → ℝ)
    (q : R → (Fin m → Bool) → (Fin u → ℚ))
    (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    {N a : ℕ} {C ε : ℝ}
    (hinv : ∀ r ∈ B, IsLeftInverse (Ainv r) (A r))
    (hq : ∀ r ∈ B, Function.Injective (q r))
    (hAinv : ∀ r ∈ B, ∀ i l, |Ainv r i l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hden : ∀ r ∈ B, ∀ s₁ s₂ c, (q r s₁ c).den * (q r s₂ c).den ≤ N ^ a)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹) :
    ((B ×ˢ (Finset.univ : Finset (Fin m → Bool))).filter
      (fun p => ∀ l : Fin k, |ratAffineStat (A p.1) (q p.1) (filler p.1) (other p.1) p.2 l| ≤ ε)).card ≤
      B.card * (m + 1) := by
  refine card_prod_filter_le B
    (fun r s => ∀ l : Fin k, |ratAffineStat (A r) (q r) (filler r) (other r) s l| ≤ ε) fun r hr => ?_
  exact card_ratAffineSmallStatSet_le
    (hinv r hr) (hq r hr) (filler r) (other r) (hAinv r hr) hε0 (hden r hr) hsmall

/-- Cardinal bound over all base choices `r : R` of a finite type `R`. -/
theorem card_univ_familySmallStatSet_le {R : Type*} [Fintype R] {m k : ℕ} {Φ : Type*}
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r : R, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r : R, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r : R, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (familySmallStatSet (Finset.univ : Finset R) M filler other ε).card ≤
      Fintype.card R * (m + 1) := by
  simpa using card_familySmallStatSet_le (Finset.univ : Finset R) M filler other L coeff
    (fun r _ => hinv r) (fun r _ => hL r) hε0 (fun r _ => hcoeff r) hsmall

/-- Concrete total-row-budget specialization where `filler r sum = total r - sum`
(i.e. `fillerCount (total r) s`). -/
theorem card_univ_familySmallStatSet_fillerCount_le {R : Type*} [Fintype R] {m k : ℕ}
    (total : R → ℕ)
    (M : R → Fin k → Fin m → ℝ) (other : R → ℕ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r : R, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r : R, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r : R, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (familySmallStatSet (Finset.univ : Finset R) M (fun r sum => total r - sum) other ε).card ≤
      Fintype.card R * (m + 1) :=
  card_univ_familySmallStatSet_le M (fun r sum => total r - sum) other L coeff
    hinv hL hε0 hcoeff hsmall

lemma card_fin_bool (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp

/-- Cross-multiplied cardinal/density form over `R × (Fin m → Bool)` (no nonemptiness needed). -/
theorem card_familySmallStatSet_mul_pow_le {R : Type*} [Fintype R] {m k : ℕ} {Φ : Type*}
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r : R, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r : R, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r : R, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (familySmallStatSet (Finset.univ : Finset R) M filler other ε).card * 2 ^ m ≤
      Fintype.card (R × (Fin m → Bool)) * (m + 1) := by
  have hcard := card_univ_familySmallStatSet_le M filler other L coeff hinv hL hε0 hcoeff hsmall
  have hprod : Fintype.card (R × (Fin m → Bool)) = Fintype.card R * 2 ^ m := by
    rw [Fintype.card_prod, card_fin_bool]
  rw [hprod]
  calc
    (familySmallStatSet (Finset.univ : Finset R) M filler other ε).card * 2 ^ m
        ≤ (Fintype.card R * (m + 1)) * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hcard
    _ = (Fintype.card R * 2 ^ m) * (m + 1) := by ring

/-- Uniform probability / density bound `(m + 1) / 2 ^ m` over `B ×ˢ univ`. -/
theorem density_familySmallStatSet_le {R : Type*} {m k : ℕ} {Φ : Type*}
    (B : Finset R) (hB : 0 < B.card)
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r ∈ B, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r ∈ B, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r ∈ B, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    ((familySmallStatSet B M filler other ε).card : ℝ) /
        ((B ×ˢ (Finset.univ : Finset (Fin m → Bool))).card : ℝ) ≤
      (m + 1 : ℝ) / (2 : ℝ) ^ m := by
  have hcard :
      ((familySmallStatSet B M filler other ε).card : ℝ) ≤ (B.card : ℝ) * (m + 1 : ℝ) := by
    exact_mod_cast card_familySmallStatSet_le B M filler other L coeff hinv hL hε0 hcoeff hsmall
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hden :
      ((B ×ˢ (Finset.univ : Finset (Fin m → Bool))).card : ℝ) = (B.card : ℝ) * (2 : ℝ) ^ m := by
    rw [Finset.card_product, Finset.card_univ, card_fin_bool]
    push_cast
    rfl
  rw [hden, div_le_div_iff₀ (mul_pos hBpos hpowpos) hpowpos]
  nlinarith

/-- Uniform density bound in the exact `(h + 1) / 2 ^ (h - 1)` form of `vector_depth.md` (5),
covering both `m = h - 1` and `m = h` selected ordinary representatives (`h - 1 ≤ m ≤ h`). -/
theorem density_familySmallStatSet_le_vectorDepth {R : Type*} [Fintype R] [Nonempty R]
    {h m k : ℕ} {Φ : Type*}
    (hm_lo : h - 1 ≤ m) (hm_hi : m ≤ h)
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r : R, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r : R, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r : R, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    ((familySmallStatSet (Finset.univ : Finset R) M filler other ε).card : ℝ) /
        (Fintype.card (R × (Fin m → Bool)) : ℝ) ≤
      (h + 1 : ℝ) / (2 : ℝ) ^ (h - 1) := by
  have hB : 0 < (Finset.univ : Finset R).card := by
    simpa using Fintype.card_pos (α := R)
  have hbase := density_familySmallStatSet_le (Finset.univ : Finset R) hB M filler other L coeff
    (fun r _ => hinv r) (fun r _ => hL r) hε0 (fun r _ => hcoeff r) hsmall
  have hprod :
      ((Finset.univ : Finset R) ×ˢ (Finset.univ : Finset (Fin m → Bool))).card =
        Fintype.card (R × (Fin m → Bool)) := by
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_prod]
  rw [hprod] at hbase
  have hnum : (m + 1 : ℝ) ≤ (h + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hm_hi 1
  have hpow : (2 : ℝ) ^ (h - 1) ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_lo
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (h - 1) := pow_pos (by norm_num) (h - 1)
  have hpow_m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hstep : (m + 1 : ℝ) / (2 : ℝ) ^ m ≤ (h + 1 : ℝ) / (2 : ℝ) ^ (h - 1) := by
    rw [div_le_div_iff₀ hpow_m_pos hpow_pos]
    nlinarith
  exact le_trans hbase hstep

end CountForcing
