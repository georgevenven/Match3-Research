import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Sign Projections, Paley-Zygmund, and Balanced Sign Directions

Formalizes the elementary finite-sum sign-projection estimates underlying
`sprint/balanced.md` ("Using the same public rows for every coordinate"), using
only finite sums and no probability-theory imports:

1. **Double-sum identity and finite Cauchy-Schwarz**:
   `∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 = 2 * #s * ∑ x ∈ s, (f x) ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2`,
   yielding both `(∑ x ∈ s, f x) ^ 2 ≤ #s * ∑ x ∈ s, (f x) ^ 2` and the centered
   variance identity `∑ i, ∑ j, (v i - v j) ^ 2 = 2 * |I| * ∑ i, (v i - mean v) ^ 2`.

2. **Elementary finite Paley-Zygmund inequalities**:
   for `Z : Ω → ℝ`, `U ≥ 0`, `E[Z²] ≥ U`, and `E[Z⁴] ≤ C * U²`, the good event
   `4 * Z² ≥ U` has cardinality at least `(3 / 16) * #S` when `C = 3` and at least
   `(3 / 64) * #S` when `C = 12` (with general threshold `θ ∈ [0, 1]` and constant `C`).

3. **Independent uniform sign projections (Rademacher sums)**:
   for any finite index type `I` and real weights `d : I → ℝ` with uniform independent
   signs `ε : I → Bool` (`sign b = ±1`),
   - `E[(∑ i, sign (ε i) * d i) ^ 2] = ∑ i, (d i) ^ 2`,
   - `E[(∑ i, sign (ε i) * d i) ^ 4] = 3 * (∑ i, (d i) ^ 2) ^ 2 - 2 * ∑ i, (d i) ^ 4 ≤ 3 * (∑ i, (d i) ^ 2) ^ 2`,
   - at least `3 / 16` of all sign vectors satisfy `∑ i, (d i) ^ 2 ≤ 4 * (∑ i, sign (ε i) * d i) ^ 2`.

4. **Pairing squared-difference bound**:
   for any partition into pairs `e : Fin m ⊕ Fin m ≃ I` and any real shift `c`
   (in particular `c = mean v`),
   `∑ k, (v (e (inl k)) - v (e (inr k))) ^ 2 ≤ 2 * ∑ i, (v i - c) ^ 2`.

5. **Uniform balanced sign projections**:
   on `I` with `Fintype.card I = 2 * m`, over the `Finset` `balancedSigns m` of sign vectors
   with `m` entries equal to `+1` and `m` entries equal to `-1`:
   - random perfect matching with independent opposite signs per pair has uniform law on
     `balancedSigns m`,
   - for `0 < m`, `E[(σ · g) ^ 2] = (2m / (2m - 1)) * ∑ i, (g i - mean g) ^ 2 ≥ ∑ i, (g i - mean g) ^ 2`,
   - `E[(σ · g) ^ 4] ≤ 12 * (∑ i, (g i - mean g) ^ 2) ^ 2`,
   - at least `3 / 64` of balanced sign vectors satisfy
     `∑ i, (g i - mean g) ^ 2 ≤ 4 * (σ · g) ^ 2`,
   - among `J` independent balanced sign vectors, the fraction where none works is at most
     `(61 / 64) ^ J`.
-/

noncomputable section

namespace SignDirections

open Finset

/-! ### Core definitions -/

/-- Real `±1` sign associated to a Boolean. -/
def sign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Signed weighted sum over a finite subset `s`. -/
def signSum {I : Type*} (s : Finset I) (d : I → ℝ) (ε : I → Bool) : ℝ :=
  ∑ i ∈ s, sign (ε i) * d i

/-- Full Rademacher sum `∑ i : I, sign (ε i) * d i`. -/
def rademacher {I : Type*} [Fintype I] (d : I → ℝ) (ε : I → Bool) : ℝ :=
  ∑ i : I, sign (ε i) * d i

/-- Uniform average of a real-valued function over a finite set `S`. -/
def finsetAvg {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) : ℝ :=
  (∑ ω ∈ S, f ω) / (S.card : ℝ)

/-- Uniform average of a real-valued function over a finite type `Ω`. -/
def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  finsetAvg Finset.univ f

/-- Arithmetic mean of `v : I → ℝ`. -/
def mean {I : Type*} [Fintype I] (v : I → ℝ) : ℝ :=
  avg v

/-- Balanced sign vectors on `I` having exactly `m` entries equal to `true` (`+1`). -/
def balancedSigns (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) : Finset (I → Bool) :=
  Finset.univ.filter fun σ : I → Bool => (Finset.univ.filter fun i : I => σ i = true).card = m

/-- Balanced sign vector obtained by applying a permutation `π` to a reference pairing `e₀`
and orienting each pair oppositely according to `ε`. -/
def pairedSign {I : Type*} {m : ℕ} (e₀ : Fin m ⊕ Fin m ≃ I)
    (π : Equiv.Perm I) (ε : Fin m → Bool) (i : I) : Bool :=
  match e₀.symm (π.symm i) with
  | Sum.inl k => ε k
  | Sum.inr k => !(ε k)

lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

lemma sign_sq (b : Bool) : (sign b) ^ 2 = 1 := by
  cases b <;> simp [sign]

lemma sign_pow_four (b : Bool) : (sign b) ^ 4 = 1 := by
  cases b
  · norm_num [sign]
  · simp [sign]

/-! ### Double-sum identity and finite Cauchy-Schwarz -/

/-- Exact expansion of the pairwise squared-difference sum on a `Finset`. -/
theorem sum_sq_sub_eq_two_mul {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2 := by
  have hexp :
      ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        ∑ x ∈ s, ∑ y ∈ s, ((f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hexp]
  have hsplit :
      ∑ x ∈ s, ∑ y ∈ s, ((f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2) =
        (∑ x ∈ s, ∑ _y ∈ s, (f x) ^ 2) -
          2 * (∑ x ∈ s, ∑ y ∈ s, f x * f y) +
          (∑ _x ∈ s, ∑ y ∈ s, (f y) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have h1 : ∑ x ∈ s, ∑ _y ∈ s, (f x) ^ 2 = (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ x ∈ s, ∑ y ∈ s, f x * f y = (∑ x ∈ s, f x) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  have h3 : ∑ _x ∈ s, ∑ y ∈ s, (f y) ^ 2 = (s.card : ℝ) * ∑ y ∈ s, (f y) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, h3]
  ring

/-- Elementary finite Cauchy-Schwarz inequality `(∑ f)² ≤ |s| * ∑ f²`. -/
theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [sum_sq_sub_eq_two_mul s f]

/-- Centered coordinates sum to zero on any nonempty finite index type. -/
theorem sum_sub_mean_eq_zero {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) :
    ∑ i : I, (v i - mean v) = 0 := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mean, avg, finsetAvg]
  field_simp [hcard]
  ring

/-- Double-sum squared-difference identity in terms of centered coordinates. -/
theorem sum_sq_sub_eq_two_mul_centered {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) :
    ∑ i : I, ∑ j : I, (v i - v j) ^ 2 =
      2 * (Fintype.card I : ℝ) * ∑ i : I, (v i - mean v) ^ 2 := by
  have hshift :
      ∑ i : I, ∑ j : I, (v i - v j) ^ 2 =
        ∑ i : I, ∑ j : I, ((v i - mean v) - (v j - mean v)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hshift, sum_sq_sub_eq_two_mul, sum_sub_mean_eq_zero]
  simp

/-! ### Elementary finite Paley-Zygmund inequalities -/

/-- General finite-sum Paley-Zygmund lower bound for nonnegative squares `Z²`. -/
theorem paley_zygmund_sum {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U θ C : ℝ)
    [DecidablePred fun ω => θ * U ≤ (Z ω) ^ 2]
    (hU : 0 ≤ U) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : (1 - θ) ^ 2 ≤ C)
    (h2 : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2)
    (h4 : ∑ ω ∈ S, (Z ω) ^ 4 ≤ C * (S.card : ℝ) * U ^ 2) :
    (1 - θ) ^ 2 * (S.card : ℝ) ≤
      C * ((S.filter fun ω => θ * U ≤ (Z ω) ^ 2).card : ℝ) := by
  set G := S.filter fun ω => θ * U ≤ (Z ω) ^ 2
  set B := S.filter fun ω => ¬ (θ * U ≤ (Z ω) ^ 2)
  by_cases hU0 : U = 0
  · subst hU0
    have hGS : G = S := by
      ext ω
      simp only [G, Finset.mem_filter, mul_zero, and_iff_left_iff_imp]
      intro _
      exact sq_nonneg (Z ω)
    rw [hGS]
    have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right hC hSnn
  · have hUpos : 0 < U := lt_of_le_of_ne hU (Ne.symm hU0)
    by_cases hS0 : S.card = 0
    · have hG0 : G.card = 0 := Nat.eq_zero_of_le_zero <|
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hS0
      simp [hS0, hG0]
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      have hsplit :
          ∑ ω ∈ G, (Z ω) ^ 2 + ∑ ω ∈ B, (Z ω) ^ 2 = ∑ ω ∈ S, (Z ω) ^ 2 :=
        Finset.sum_filter_add_sum_filter_not S (fun ω => θ * U ≤ (Z ω) ^ 2) (fun ω => (Z ω) ^ 2)
      have hB_le : ∑ ω ∈ B, (Z ω) ^ 2 ≤ (S.card : ℝ) * (θ * U) := by
        have h1 : ∑ ω ∈ B, (Z ω) ^ 2 ≤ ∑ _ω ∈ B, (θ * U) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hnot : ¬ (θ * U ≤ (Z ω) ^ 2) := (Finset.mem_filter.mp hω).2
          linarith
        have hBcard : (B.card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        calc
          ∑ ω ∈ B, (Z ω) ^ 2 ≤ (B.card : ℝ) * (θ * U) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
          _ ≤ (S.card : ℝ) * (θ * U) :=
            mul_le_mul_of_nonneg_right hBcard (mul_nonneg hθ0 hU)
      have hG_ge : (1 - θ) * (S.card : ℝ) * U ≤ ∑ ω ∈ G, (Z ω) ^ 2 := by
        linarith
      have hG_lhs_nn : 0 ≤ (1 - θ) * (S.card : ℝ) * U :=
        mul_nonneg (mul_nonneg (by linarith) (le_of_lt hSpos)) hU
      have hsq : ((1 - θ) * (S.card : ℝ) * U) ^ 2 ≤ (∑ ω ∈ G, (Z ω) ^ 2) ^ 2 := by
        nlinarith
      have hcs : (∑ ω ∈ G, (Z ω) ^ 2) ^ 2 ≤ (G.card : ℝ) * ∑ ω ∈ G, ((Z ω) ^ 2) ^ 2 :=
        sq_sum_le_card_mul_sum_sq G (fun ω => (Z ω) ^ 2)
      have hG4_le : ∑ ω ∈ G, ((Z ω) ^ 2) ^ 2 ≤ ∑ ω ∈ S, (Z ω) ^ 4 := by
        have hpow : ∑ ω ∈ G, ((Z ω) ^ 2) ^ 2 = ∑ ω ∈ G, (Z ω) ^ 4 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          ring
        rw [hpow]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          by positivity
      have hcomb :
          ((1 - θ) ^ 2 * (S.card : ℝ)) * ((S.card : ℝ) * U ^ 2) ≤
            (C * (G.card : ℝ)) * ((S.card : ℝ) * U ^ 2) := by
        have hGnn : (0 : ℝ) ≤ (G.card : ℝ) := Nat.cast_nonneg _
        have h1 : (G.card : ℝ) * ∑ ω ∈ G, ((Z ω) ^ 2) ^ 2 ≤
            (G.card : ℝ) * (C * (S.card : ℝ) * U ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans hG4_le h4) hGnn
        nlinarith
      have hfac : 0 < (S.card : ℝ) * U ^ 2 := mul_pos hSpos (sq_pos_of_pos hUpos)
      exact le_of_mul_le_mul_right hcomb hfac

/-- Paley-Zygmund `3/16` cardinality bound in raw-sum form (`C = 3`, threshold `4 Z² ≥ U`). -/
theorem paley_zygmund_three_sixteenths_sum {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U : ℝ)
    [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hU : 0 ≤ U)
    (h2 : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2)
    (h4 : ∑ ω ∈ S, (Z ω) ^ 4 ≤ 3 * (S.card : ℝ) * U ^ 2) :
    3 * S.card ≤ 16 * (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  classical
  have hpz := paley_zygmund_sum S Z U (1 / 4 : ℝ) 3 hU (by norm_num) (by norm_num)
    (by norm_num) h2 h4
  have hfilt :
      (S.filter fun ω => (1 / 4 : ℝ) * U ≤ (Z ω) ^ 2) =
        (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2) := by
    ext ω
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor <;> intro h <;> linarith
  rw [hfilt] at hpz
  have hreal : (3 : ℝ) * (S.card : ℝ) ≤
      (16 : ℝ) * ((S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- Paley-Zygmund `3/64` cardinality bound in raw-sum form (`C = 12`, threshold `4 Z² ≥ U`). -/
theorem paley_zygmund_three_sixtyfourths_sum {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U : ℝ)
    [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hU : 0 ≤ U)
    (h2 : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2)
    (h4 : ∑ ω ∈ S, (Z ω) ^ 4 ≤ 12 * (S.card : ℝ) * U ^ 2) :
    3 * S.card ≤ 64 * (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  classical
  have hpz := paley_zygmund_sum S Z U (1 / 4 : ℝ) 12 hU (by norm_num) (by norm_num)
    (by norm_num) h2 h4
  have hfilt :
      (S.filter fun ω => (1 / 4 : ℝ) * U ≤ (Z ω) ^ 2) =
        (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2) := by
    ext ω
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor <;> intro h <;> linarith
  rw [hfilt] at hpz
  have hreal : (3 : ℝ) * (S.card : ℝ) ≤
      (64 : ℝ) * ((S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- Paley-Zygmund `3/16` cardinality bound from `finsetAvg` moment hypotheses. -/
theorem paley_zygmund_three_sixteenths_finset {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U : ℝ)
    [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hS : S.Nonempty) (hU : 0 ≤ U)
    (h2 : U ≤ finsetAvg S fun ω => (Z ω) ^ 2)
    (h4 : finsetAvg S (fun ω => (Z ω) ^ 4) ≤ 3 * U ^ 2) :
    3 * S.card ≤ 16 * (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h2' : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2 := by
    unfold finsetAvg at h2
    have hmul := (le_div_iff₀ hSpos).mp h2
    linarith
  have h4' : ∑ ω ∈ S, (Z ω) ^ 4 ≤ 3 * (S.card : ℝ) * U ^ 2 := by
    unfold finsetAvg at h4
    have hmul := (div_le_iff₀ hSpos).mp h4
    linarith
  exact paley_zygmund_three_sixteenths_sum S Z U hU h2' h4'

/-- Paley-Zygmund `3/64` cardinality bound from `finsetAvg` moment hypotheses. -/
theorem paley_zygmund_three_sixtyfourths_finset {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U : ℝ)
    [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hS : S.Nonempty) (hU : 0 ≤ U)
    (h2 : U ≤ finsetAvg S fun ω => (Z ω) ^ 2)
    (h4 : finsetAvg S (fun ω => (Z ω) ^ 4) ≤ 12 * U ^ 2) :
    3 * S.card ≤ 64 * (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h2' : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2 := by
    unfold finsetAvg at h2
    have hmul := (le_div_iff₀ hSpos).mp h2
    linarith
  have h4' : ∑ ω ∈ S, (Z ω) ^ 4 ≤ 12 * (S.card : ℝ) * U ^ 2 := by
    unfold finsetAvg at h4
    have hmul := (div_le_iff₀ hSpos).mp h4
    linarith
  exact paley_zygmund_three_sixtyfourths_sum S Z U hU h2' h4'

/-- Paley-Zygmund `3/16` cardinality bound on a nonempty finite type `Ω`. -/
theorem paley_zygmund_three_sixteenths {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) (U : ℝ) [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hU : 0 ≤ U)
    (h2 : U ≤ avg fun ω => (Z ω) ^ 2)
    (h4 : avg (fun ω => (Z ω) ^ 4) ≤ 3 * U ^ 2) :
    3 * Fintype.card Ω ≤ 16 * (Finset.univ.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  simpa [Finset.card_univ] using
    paley_zygmund_three_sixteenths_finset Finset.univ Z U Finset.univ_nonempty hU h2 h4

/-- Paley-Zygmund `3/64` cardinality bound on a nonempty finite type `Ω`. -/
theorem paley_zygmund_three_sixtyfourths {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) (U : ℝ) [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hU : 0 ≤ U)
    (h2 : U ≤ avg fun ω => (Z ω) ^ 2)
    (h4 : avg (fun ω => (Z ω) ^ 4) ≤ 12 * U ^ 2) :
    3 * Fintype.card Ω ≤ 64 * (Finset.univ.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  simpa [Finset.card_univ] using
    paley_zygmund_three_sixtyfourths_finset Finset.univ Z U Finset.univ_nonempty hU h2 h4

/-! ### Independent uniform sign projections (Rademacher moments) -/

private def flipAt {I : Type*} [DecidableEq I] (i : I) (ε : I → Bool) : I → Bool :=
  Function.update ε i (!(ε i))

private lemma flipAt_involutive {I : Type*} [DecidableEq I] (i : I) :
    Function.Involutive (flipAt i) := by
  intro ε
  ext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt]
  · simp [flipAt, hj]

private lemma sum_flipAt {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    (F : (I → Bool) → ℝ) :
    ∑ ε : I → Bool, F (flipAt i ε) = ∑ ε : I → Bool, F ε :=
  Fintype.sum_equiv (flipAt_involutive i).toPerm (fun ε => F (flipAt i ε)) F fun _ => rfl

private lemma signSum_flipAt_of_notMem {I : Type*} [DecidableEq I] {s : Finset I} {i : I}
    (hi : i ∉ s) (d : I → ℝ) (ε : I → Bool) :
    signSum s d (flipAt i ε) = signSum s d ε := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [flipAt, hji]

private lemma card_sign_vecs {I : Type*} [Fintype I] [DecidableEq I] :
    (Fintype.card (I → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card I := by
  simp

/-- Exact 2nd moment (raw sum) of a Rademacher sum over `s : Finset I`. -/
theorem sum_sq_signSum {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (d : I → ℝ) :
    ∑ ε : I → Bool, (signSum s d ε) ^ 2 =
      (2 : ℝ) ^ Fintype.card I * ∑ i ∈ s, (d i) ^ 2 := by
  induction s using Finset.induction with
  | empty =>
    simp [signSum]
  | @insert a s ha ih =>
    have hstep : ∀ ε : I → Bool,
        signSum (insert a s) d ε = sign (ε a) * d a + signSum s d ε := fun ε => by
      simp [signSum, Finset.sum_insert ha]
    have hflip : ∀ ε : I → Bool,
        signSum (insert a s) d (flipAt a ε) = -(sign (ε a) * d a) + signSum s d ε := fun ε => by
      rw [hstep, signSum_flipAt_of_notMem ha]
      simp [flipAt, sign_not]
    have h2 : 2 * ∑ ε : I → Bool, (signSum (insert a s) d ε) ^ 2 =
        ∑ ε : I → Bool, ((signSum (insert a s) d ε) ^ 2 +
          (signSum (insert a s) d (flipAt a ε)) ^ 2) := by
      rw [Finset.sum_add_distrib, sum_flipAt a (fun ε => (signSum (insert a s) d ε) ^ 2)]
      ring
    have hpair : ∀ ε : I → Bool,
        (signSum (insert a s) d ε) ^ 2 + (signSum (insert a s) d (flipAt a ε)) ^ 2 =
          2 * (d a) ^ 2 + 2 * (signSum s d ε) ^ 2 := fun ε => by
      rw [hstep, hflip]
      have hsq : (sign (ε a)) ^ 2 = 1 := sign_sq (ε a)
      linear_combination 2 * (d a) ^ 2 * hsq
    have hsum :
        ∑ ε : I → Bool, ((signSum (insert a s) d ε) ^ 2 +
          (signSum (insert a s) d (flipAt a ε)) ^ 2) =
        2 * ((2 : ℝ) ^ Fintype.card I * (d a) ^ 2) +
          2 * ∑ ε : I → Bool, (signSum s d ε) ^ 2 := by
      simp_rw [hpair]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_sign_vecs, ← Finset.mul_sum]
      ring
    rw [Finset.sum_insert ha]
    linarith

/-- Exact 4th moment (raw sum) of a Rademacher sum over `s : Finset I`. -/
theorem sum_pow_four_signSum {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (d : I → ℝ) :
    ∑ ε : I → Bool, (signSum s d ε) ^ 4 =
      (2 : ℝ) ^ Fintype.card I *
        (3 * (∑ i ∈ s, (d i) ^ 2) ^ 2 - 2 * ∑ i ∈ s, (d i) ^ 4) := by
  induction s using Finset.induction with
  | empty =>
    simp [signSum]
  | @insert a s ha ih =>
    have hstep : ∀ ε : I → Bool,
        signSum (insert a s) d ε = sign (ε a) * d a + signSum s d ε := fun ε => by
      simp [signSum, Finset.sum_insert ha]
    have hflip : ∀ ε : I → Bool,
        signSum (insert a s) d (flipAt a ε) = -(sign (ε a) * d a) + signSum s d ε := fun ε => by
      rw [hstep, signSum_flipAt_of_notMem ha]
      simp [flipAt, sign_not]
    have h2 : 2 * ∑ ε : I → Bool, (signSum (insert a s) d ε) ^ 4 =
        ∑ ε : I → Bool, ((signSum (insert a s) d ε) ^ 4 +
          (signSum (insert a s) d (flipAt a ε)) ^ 4) := by
      rw [Finset.sum_add_distrib, sum_flipAt a (fun ε => (signSum (insert a s) d ε) ^ 4)]
      ring
    have hpair : ∀ ε : I → Bool,
        (signSum (insert a s) d ε) ^ 4 + (signSum (insert a s) d (flipAt a ε)) ^ 4 =
          2 * (d a) ^ 4 + 12 * (d a) ^ 2 * (signSum s d ε) ^ 2 +
            2 * (signSum s d ε) ^ 4 := fun ε => by
      rw [hstep, hflip]
      have hsq : (sign (ε a)) ^ 2 = 1 := sign_sq (ε a)
      have hq : (sign (ε a)) ^ 4 = 1 := sign_pow_four (ε a)
      linear_combination
        2 * (d a) ^ 4 * hq + 12 * (d a) ^ 2 * (signSum s d ε) ^ 2 * hsq
    have hsum :
        ∑ ε : I → Bool, ((signSum (insert a s) d ε) ^ 4 +
          (signSum (insert a s) d (flipAt a ε)) ^ 4) =
        2 * ((2 : ℝ) ^ Fintype.card I * (d a) ^ 4) +
          12 * (d a) ^ 2 * ∑ ε : I → Bool, (signSum s d ε) ^ 2 +
          2 * ∑ ε : I → Bool, (signSum s d ε) ^ 4 := by
      simp_rw [hpair]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_sign_vecs, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have h2s := sum_sq_signSum s d
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith

/-- Khintchine-4 upper bound (raw sum) for a Rademacher sum over `s : Finset I`. -/
theorem sum_pow_four_signSum_le {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (d : I → ℝ) :
    ∑ ε : I → Bool, (signSum s d ε) ^ 4 ≤
      (2 : ℝ) ^ Fintype.card I * (3 * (∑ i ∈ s, (d i) ^ 2) ^ 2) := by
  rw [sum_pow_four_signSum]
  have h4nn : 0 ≤ ∑ i ∈ s, (d i) ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card I := by positivity
  nlinarith

/-- Uniform expectation of `(∑ i, ε_i d_i)²` equals `∑ i, d_i²`. -/
theorem avg_sq_rademacher {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ) :
    avg (fun ε : I → Bool => (rademacher d ε) ^ 2) = ∑ i : I, (d i) ^ 2 := by
  unfold avg finsetAvg
  rw [Finset.card_univ, card_sign_vecs]
  have hsum : ∑ ε : I → Bool, (rademacher d ε) ^ 2 =
      (2 : ℝ) ^ Fintype.card I * ∑ i : I, (d i) ^ 2 := by
    simpa [rademacher, signSum] using sum_sq_signSum (Finset.univ : Finset I) d
  rw [hsum]
  have hpos : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
  field_simp [hpos]

/-- Exact uniform expectation of `(∑ i, ε_i d_i)⁴`. -/
theorem avg_pow_four_rademacher {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ) :
    avg (fun ε : I → Bool => (rademacher d ε) ^ 4) =
      3 * (∑ i : I, (d i) ^ 2) ^ 2 - 2 * ∑ i : I, (d i) ^ 4 := by
  unfold avg finsetAvg
  rw [Finset.card_univ, card_sign_vecs]
  have hsum : ∑ ε : I → Bool, (rademacher d ε) ^ 4 =
      (2 : ℝ) ^ Fintype.card I *
        (3 * (∑ i : I, (d i) ^ 2) ^ 2 - 2 * ∑ i : I, (d i) ^ 4) := by
    simpa [rademacher, signSum] using sum_pow_four_signSum (Finset.univ : Finset I) d
  rw [hsum]
  have hpos : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
  field_simp [hpos]

/-- Uniform expectation bound `E[(∑ i, ε_i d_i)⁴] ≤ 3 * (∑ i, d_i²)²`. -/
theorem avg_pow_four_rademacher_le {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ) :
    avg (fun ε : I → Bool => (rademacher d ε) ^ 4) ≤ 3 * (∑ i : I, (d i) ^ 2) ^ 2 := by
  rw [avg_pow_four_rademacher]
  have h4nn : 0 ≤ ∑ i : I, (d i) ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  linarith

/-- At least `3/16` of uniform independent sign vectors satisfy `∑ d_i² ≤ 4 * (∑ ε_i d_i)²`. -/
theorem card_good_rademacher {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ)
    [DecidablePred fun ε : I → Bool => ∑ i : I, (d i) ^ 2 ≤ 4 * (rademacher d ε) ^ 2] :
    3 * Fintype.card (I → Bool) ≤
      16 * (Finset.univ.filter fun ε : I → Bool =>
        ∑ i : I, (d i) ^ 2 ≤ 4 * (rademacher d ε) ^ 2).card := by
  have hU : 0 ≤ ∑ i : I, (d i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (d i)
  have h2 : ∑ i : I, (d i) ^ 2 ≤ avg (fun ε : I → Bool => (rademacher d ε) ^ 2) :=
    le_of_eq (avg_sq_rademacher d).symm
  have h4 : avg (fun ε : I → Bool => (rademacher d ε) ^ 4) ≤ 3 * (∑ i : I, (d i) ^ 2) ^ 2 :=
    avg_pow_four_rademacher_le d
  exact paley_zygmund_three_sixteenths (rademacher d) (∑ i : I, (d i) ^ 2) hU h2 h4

/-! ### Pairing squared-difference bound -/

/-- Elementary two-term inequality `(a - b)² ≤ 2 * ((a - c)² + (b - c)²)`. -/
lemma sq_sub_le_two_mul_sq_sub_add (a b c : ℝ) :
    (a - b) ^ 2 ≤ 2 * ((a - c) ^ 2 + (b - c) ^ 2) := by
  nlinarith [sq_nonneg (a + b - 2 * c)]

/-- For any pairing `e : Fin m ⊕ Fin m ≃ I` and any shift `c`,
the sum of squared paired differences is at most `2 * ∑ i, (v i - c)²`. -/
theorem pairing_sq_diff_le {I : Type*} [Fintype I] {m : ℕ}
    (e : Fin m ⊕ Fin m ≃ I) (v : I → ℝ) (c : ℝ) :
    ∑ k : Fin m, (v (e (Sum.inl k)) - v (e (Sum.inr k))) ^ 2 ≤
      2 * ∑ i : I, (v i - c) ^ 2 := by
  have h1 :
      ∑ k : Fin m, (v (e (Sum.inl k)) - v (e (Sum.inr k))) ^ 2 ≤
        ∑ k : Fin m, 2 * ((v (e (Sum.inl k)) - c) ^ 2 + (v (e (Sum.inr k)) - c) ^ 2) :=
    Finset.sum_le_sum fun k _ => sq_sub_le_two_mul_sq_sub_add _ _ c
  have h2 :
      ∑ k : Fin m, 2 * ((v (e (Sum.inl k)) - c) ^ 2 + (v (e (Sum.inr k)) - c) ^ 2) =
        2 * ∑ i : I, (v i - c) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hreindex :
        ∑ i : I, (v i - c) ^ 2 =
          ∑ x : Fin m ⊕ Fin m, (v (e x) - c) ^ 2 :=
      (Fintype.sum_equiv e (fun x => (v (e x) - c) ^ 2) (fun i => (v i - c) ^ 2) fun _ => rfl).symm
    rw [hreindex, Fintype.sum_sum_type]
  linarith

/-- For any pairing `e : Fin m ⊕ Fin m ≃ I`,
`∑ k, (v (a_k) - v (b_k))² ≤ 2 * ∑ i, (v i - mean v)²`. -/
theorem pairing_sq_diff_le_mean {I : Type*} [Fintype I] {m : ℕ}
    (e : Fin m ⊕ Fin m ≃ I) (v : I → ℝ) :
    ∑ k : Fin m, (v (e (Sum.inl k)) - v (e (Sum.inr k))) ^ 2 ≤
      2 * ∑ i : I, (v i - mean v) ^ 2 :=
  pairing_sq_diff_le e v (mean v)

/-! ### Uniform balanced sign projections (`sprint/balanced.md`) -/

/-- Every balanced sign vector sums to zero. -/
theorem balanced_sign_sum_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) {σ : I → Bool} (hσ : σ ∈ balancedSigns I m) :
    ∑ i : I, sign (σ i) = 0 := by
  have ht : (Finset.univ.filter fun i : I => σ i = true).card = m :=
    (Finset.mem_filter.mp hσ).2
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I))
    (p := fun i : I => σ i = true)
  rw [Finset.card_univ, hcard, ht] at hpart
  have hf : (Finset.univ.filter fun i : I => ¬ (σ i = true)).card = m := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I)
    (fun i : I => σ i = true) (fun i => sign (σ i))
  have hsum_t : ∑ i ∈ Finset.univ.filter (fun i : I => σ i = true), sign (σ i) = (m : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : I => σ i = true), sign (σ i) =
        ∑ _i ∈ Finset.univ.filter (fun i : I => σ i = true), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : σ i = true := (Finset.mem_filter.mp hi).2
      simp [sign, hbi]
    rw [hcongr, Finset.sum_const, ht, nsmul_eq_mul, mul_one]
  have hsum_f : ∑ i ∈ Finset.univ.filter (fun i : I => ¬ (σ i = true)), sign (σ i) = -(m : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : I => ¬ (σ i = true)), sign (σ i) =
        ∑ _i ∈ Finset.univ.filter (fun i : I => ¬ (σ i = true)), (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : σ i = false := by
        cases h : σ i
        · rfl
        · exact absurd h (Finset.mem_filter.mp hi).2
      simp [sign, hbi]
    rw [hcongr, Finset.sum_const, hf, nsmul_eq_mul]
    ring
  linarith

/-- Adding a constant shift to `g` leaves `σ · g` unchanged for balanced `σ`. -/
theorem rademacher_sub_const_of_balanced {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) {σ : I → Bool} (hσ : σ ∈ balancedSigns I m)
    (g : I → ℝ) (c : ℝ) :
    rademacher (fun i => g i - c) σ = rademacher g σ := by
  unfold rademacher
  have h : ∑ i : I, sign (σ i) * (g i - c) =
      ∑ i : I, sign (σ i) * g i - (∑ i : I, sign (σ i)) * c := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [h, balanced_sign_sum_eq_zero hcard hσ, zero_mul, sub_zero]

private lemma pairedSign_mem_balancedSigns {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (e₀ : Fin m ⊕ Fin m ≃ I) (π : Equiv.Perm I) (ε : Fin m → Bool) :
    pairedSign e₀ π ε ∈ balancedSigns I m := by
  rw [balancedSigns, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  let φ : Fin m ⊕ Fin m ≃ I := e₀.trans π
  let sideBool : Fin m ⊕ Fin m → Bool
    | Sum.inl k => ε k
    | Sum.inr k => !(ε k)
  have hcard_eq :
      (Finset.univ.filter fun i : I => pairedSign e₀ π ε i = true).card =
        (Finset.univ.filter fun x : Fin m ⊕ Fin m => sideBool x = true).card := by
    refine Finset.card_bij (fun i _ => φ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      unfold pairedSign at hi
      have hφ : φ.symm i = e₀.symm (π.symm i) := rfl
      rw [hφ]
      cases h : e₀.symm (π.symm i) with
      | inl k => simpa [sideBool, h] using hi
      | inr k => simpa [sideBool, h] using hi
    · intro i₁ _ i₂ _ h
      exact φ.symm.injective h
    · intro x hx
      refine ⟨φ x, ?_, φ.symm_apply_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      unfold pairedSign
      have hφ : e₀.symm (π.symm (φ x)) = x := φ.symm_apply_apply x
      rw [hφ]
      cases x with
      | inl k => simpa [sideBool] using hx
      | inr k => simpa [sideBool] using hx
  rw [hcard_eq]
  have hsum :
      (Finset.univ.filter fun x : Fin m ⊕ Fin m => sideBool x = true).card =
        (Finset.univ.filter fun k : Fin m => ε k = true).card +
          (Finset.univ.filter fun k : Fin m => (!(ε k)) = true).card := by
    have h1 :
        (Finset.univ.filter fun x : Fin m ⊕ Fin m => sideBool x = true).card =
        ∑ x : Fin m ⊕ Fin m, if sideBool x = true then 1 else 0 := by
      rw [Finset.card_filter]
    rw [h1, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
  rw [hsum]
  have hneg :
      (Finset.univ.filter fun k : Fin m => (!(ε k)) = true) =
        (Finset.univ.filter fun k : Fin m => ¬ (ε k = true)) := by
    ext k
    cases h : ε k <;> simp
  rw [hneg]
  simpa [Finset.card_univ] using
    Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m => ε k = true)

private lemma pairedSign_mul_apply {I : Type*} {m : ℕ}
    (e₀ : Fin m ⊕ Fin m ≃ I) (τ π : Equiv.Perm I) (ε : Fin m → Bool) (i : I) :
    pairedSign e₀ (τ * π) ε i = pairedSign e₀ π ε (τ.symm i) := by
  rfl

private lemma rademacher_pairedSign {I : Type*} [Fintype I] {m : ℕ}
    (e₀ : Fin m ⊕ Fin m ≃ I) (π : Equiv.Perm I) (ε : Fin m → Bool) (g : I → ℝ) :
    rademacher g (pairedSign e₀ π ε) =
      rademacher (fun k : Fin m => g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ε := by
  unfold rademacher
  let φ : Fin m ⊕ Fin m ≃ I := e₀.trans π
  rw [← Fintype.sum_equiv φ
    (fun x => sign (pairedSign e₀ π ε (φ x)) * g (φ x))
    (fun i => sign (pairedSign e₀ π ε i) * g i)
    (fun _ => rfl)]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : pairedSign e₀ π ε (φ (Sum.inl k)) = ε k := by
    unfold pairedSign
    have h : e₀.symm (π.symm (φ (Sum.inl k))) = Sum.inl k := φ.symm_apply_apply (Sum.inl k)
    rw [h]
  have hr : pairedSign e₀ π ε (φ (Sum.inr k)) = !(ε k) := by
    unfold pairedSign
    have h : e₀.symm (π.symm (φ (Sum.inr k))) = Sum.inr k := φ.symm_apply_apply (Sum.inr k)
    rw [h]
  rw [hl, hr, sign_not]
  change sign (ε k) * g (π (e₀ (Sum.inl k))) + -sign (ε k) * g (π (e₀ (Sum.inr k))) =
    sign (ε k) * (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k))))
  ring

private lemma exists_perm_balanced {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {σ₁ σ₂ : I → Bool} (h₁ : σ₁ ∈ balancedSigns I m) (h₂ : σ₂ ∈ balancedSigns I m) :
    ∃ τ : Equiv.Perm I, ∀ i : I, σ₂ (τ i) = σ₁ i := by
  classical
  have ht₁ : (Finset.univ.filter fun i : I => σ₁ i = true).card = m :=
    (Finset.mem_filter.mp h₁).2
  have ht₂ : (Finset.univ.filter fun i : I => σ₂ i = true).card = m :=
    (Finset.mem_filter.mp h₂).2
  have hcard_t :
      Fintype.card {i : I // σ₁ i = true} = Fintype.card {i : I // σ₂ i = true} := by
    simp [Fintype.card_subtype, ht₁, ht₂]
  have hf₁ := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I))
    (p := fun i : I => σ₁ i = true)
  have hf₂ := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I))
    (p := fun i : I => σ₂ i = true)
  have hcard_f :
      Fintype.card {i : I // ¬ (σ₁ i = true)} = Fintype.card {i : I // ¬ (σ₂ i = true)} := by
    simp only [Fintype.card_subtype]
    omega
  let eT : {i : I // σ₁ i = true} ≃ {i : I // σ₂ i = true} := Fintype.equivOfCardEq hcard_t
  let eF : {i : I // ¬ (σ₁ i = true)} ≃ {i : I // ¬ (σ₂ i = true)} := Fintype.equivOfCardEq hcard_f
  let τ : Equiv.Perm I :=
    (Equiv.sumCompl fun i : I => σ₁ i = true).symm.trans
      ((eT.sumCongr eF).trans (Equiv.sumCompl fun i : I => σ₂ i = true))
  refine ⟨τ, fun i => ?_⟩
  by_cases hi : σ₁ i = true
  · have hs : (Equiv.sumCompl fun i : I => σ₁ i = true).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have hτ : τ i = (eT ⟨i, hi⟩).1 := by
      simp [τ, hs]
    rw [hτ, (eT ⟨i, hi⟩).2, hi]
  · have hs : (Equiv.sumCompl fun i : I => σ₁ i = true).symm i = Sum.inr ⟨i, hi⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have hτ : τ i = (eF ⟨i, hi⟩).1 := by
      simp [τ, hs]
    have hnot : ¬ (σ₂ (eF ⟨i, hi⟩).1 = true) := (eF ⟨i, hi⟩).2
    rw [hτ]
    cases h1 : σ₁ i <;> cases h2 : σ₂ (eF ⟨i, hi⟩).1 <;> simp_all

/-- Symmetry of the paired-sign construction: the uniform average over `balancedSigns I m`
equals the uniform average of `pairedSign e₀ π ε` over all `(π, ε)`. -/
theorem finsetAvg_balancedSigns_eq_avg_pairedSign {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (e₀ : Fin m ⊕ Fin m ≃ I) (F : (I → Bool) → ℝ) :
    finsetAvg (balancedSigns I m) F =
      avg fun x : Equiv.Perm I × (Fin m → Bool) => F (pairedSign e₀ x.1 x.2) := by
  classical
  let σ₀ : I → Bool := pairedSign e₀ 1 (fun _ => true)
  have hσ₀ : σ₀ ∈ balancedSigns I m := pairedSign_mem_balancedSigns e₀ 1 (fun _ => true)
  let fiber (σ : I → Bool) : Finset (Equiv.Perm I × (Fin m → Bool)) :=
    Finset.univ.filter fun x => pairedSign e₀ x.1 x.2 = σ
  have hfiber_eq : ∀ σ ∈ balancedSigns I m, (fiber σ).card = (fiber σ₀).card := by
    intro σ hσ
    obtain ⟨τ, hτ⟩ := exists_perm_balanced hσ₀ hσ
    refine Finset.card_bij (fun x _ => (τ⁻¹ * x.1, x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      ext i
      rw [pairedSign_mul_apply, Equiv.Perm.inv_def, Equiv.symm_symm, hx]
      exact hτ i
    · intro x₁ _ x₂ _ h
      dsimp only at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (mul_left_cancel h1) h2
    · intro y hy
      refine ⟨(τ * y.1, y.2), ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        ext i
        rw [pairedSign_mul_apply, hy]
        simpa using (hτ (τ.symm i)).symm
      · ext
        · simp
        · rfl
  have hsum_eq :
      ∀ G : (I → Bool) → ℝ,
        ∑ x : Equiv.Perm I × (Fin m → Bool), G (pairedSign e₀ x.1 x.2) =
          ((fiber σ₀).card : ℝ) * ∑ σ ∈ balancedSigns I m, G σ := by
    intro G
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm I × (Fin m → Bool))))
      (t := balancedSigns I m)
      (g := fun x => pairedSign e₀ x.1 x.2)
      (f := fun x => G (pairedSign e₀ x.1 x.2))
      (fun x _ => pairedSign_mem_balancedSigns e₀ x.1 x.2)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hconst :
        ∑ x ∈ fiber σ, G (pairedSign e₀ x.1 x.2) = ∑ _x ∈ fiber σ, G σ := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    change ∑ x ∈ fiber σ, G (pairedSign e₀ x.1 x.2) = ((fiber σ₀).card : ℝ) * G σ
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber_eq σ hσ]
  have hKpos : 0 < (fiber σ₀).card := by
    refine Finset.card_pos.mpr ⟨(1, fun _ => true), ?_⟩
    simp [fiber, σ₀]
  have hKne : ((fiber σ₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hKpos)
  have hcard_total :
      (Fintype.card (Equiv.Perm I × (Fin m → Bool)) : ℝ) =
        ((fiber σ₀).card : ℝ) * ((balancedSigns I m).card : ℝ) := by
    have h1 := hsum_eq (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
  unfold avg finsetAvg
  rw [Finset.card_univ, hsum_eq F, hcard_total]
  have hBne : ((balancedSigns I m).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr ⟨σ₀, hσ₀⟩))
  field_simp [hKne, hBne]

private lemma exists_perm_pair {I : Type*} [DecidableEq I]
    {x₁ y₁ x₂ y₂ : I} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    ∃ τ : Equiv.Perm I, τ x₁ = x₂ ∧ τ y₁ = y₂ := by
  let τ₁ : Equiv.Perm I := Equiv.swap x₁ x₂
  have hy₁' : τ₁ y₁ ≠ x₂ := by
    intro heq
    have : τ₁ y₁ = τ₁ x₁ := by simpa [τ₁] using heq
    exact h₁ (τ₁.injective this).symm
  let τ₂ : Equiv.Perm I := Equiv.swap (τ₁ y₁) y₂
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · change τ₂ (τ₁ x₁) = x₂
    have h1 : τ₁ x₁ = x₂ := Equiv.swap_apply_left x₁ x₂
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hy₁'.symm h₂
  · change τ₂ (τ₁ y₁) = y₂
    exact Equiv.swap_apply_left (τ₁ y₁) y₂

private lemma avg_perm_pair_sq {I : Type*} [Fintype I] [DecidableEq I]
    {a b : I} (hab : a ≠ b) (g : I → ℝ) :
    avg (fun π : Equiv.Perm I => (g (π a) - g (π b)) ^ 2) =
      (∑ i : I, ∑ j : I, (g i - g j) ^ 2) /
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) := by
  classical
  let off : Finset (I × I) := Finset.univ.filter fun p : I × I => p.1 ≠ p.2
  let fiber (p : I × I) : Finset (Equiv.Perm I) :=
    Finset.univ.filter fun π : Equiv.Perm I => (π a, π b) = p
  have hab_mem : (a, b) ∈ off := by simp [off, hab]
  have hfiber_eq : ∀ p ∈ off, (fiber p).card = (fiber (a, b)).card := by
    intro p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_pair hab hpne
    refine Finset.card_bij (fun π _ => τ⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have ha' : π a = p.1 := congrArg Prod.fst hπ
      have hb' : π b = p.2 := congrArg Prod.snd hπ
      exact Prod.ext
        (by change τ⁻¹ (π a) = a; rw [ha', ← hτ1]; exact τ.symm_apply_apply a)
        (by change τ⁻¹ (π b) = b; rw [hb', ← hτ2]; exact τ.symm_apply_apply b)
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      refine ⟨τ * π, ?_, by simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have ha' : π a = a := congrArg Prod.fst hπ
      have hb' : π b = b := congrArg Prod.snd hπ
      exact Prod.ext
        (by change τ (π a) = p.1; rw [ha', hτ1])
        (by change τ (π b) = p.2; rw [hb', hτ2])
  have hsum_eq :
      ∀ H : I × I → ℝ,
        ∑ π : Equiv.Perm I, H (π a, π b) =
          ((fiber (a, b)).card : ℝ) * ∑ p ∈ off, H p := by
    intro H
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm I)))
      (t := off)
      (g := fun π : Equiv.Perm I => (π a, π b))
      (f := fun π : Equiv.Perm I => H (π a, π b))
      (fun π _ => by simp [off, hab])
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hconst : ∑ π ∈ fiber p, H (π a, π b) = ∑ _π ∈ fiber p, H p := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      rw [(Finset.mem_filter.mp hπ).2]
    change ∑ π ∈ fiber p, H (π a, π b) = ((fiber (a, b)).card : ℝ) * H p
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber_eq p hp]
  have hKpos : 0 < (fiber (a, b)).card := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    simp [fiber]
  have hKne : ((fiber (a, b)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hKpos)
  have hoff_card : (off.card : ℝ) = (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) := by
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (I × I))) (p := fun p : I × I => p.1 ≠ p.2)
    have hdiag : (Finset.univ.filter fun p : I × I => ¬ (p.1 ≠ p.2)).card = Fintype.card I := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ p.1
      · intro p₁ hp₁ p₂ hp₂ h
        dsimp only at h
        have h1 : p₁.1 = p₁.2 := not_not.mp (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := not_not.mp (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (by rw [← h1, h, h2])
      · intro i _
        exact ⟨(i, i), by simp, rfl⟩
    have hcard_nat : off.card + Fintype.card I = Fintype.card I * Fintype.card I := by
      rw [hdiag, Finset.card_univ, Fintype.card_prod] at hpart
      exact hpart
    have hcard_real : (off.card : ℝ) + (Fintype.card I : ℝ) =
        (Fintype.card I : ℝ) * (Fintype.card I : ℝ) := by
      exact_mod_cast hcard_nat
    linarith
  have hsum_off :
      ∑ p ∈ off, (g p.1 - g p.2) ^ 2 = ∑ i : I, ∑ j : I, (g i - g j) ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (I × I))
      (fun p : I × I => p.1 ≠ p.2) (fun p => (g p.1 - g p.2) ^ 2)
    have hdiag_zero :
        ∑ p ∈ Finset.univ.filter (fun p : I × I => ¬ (p.1 ≠ p.2)), (g p.1 - g p.2) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have heq : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
      simp [heq]
    have htot : ∑ p : I × I, (g p.1 - g p.2) ^ 2 = ∑ i : I, ∑ j : I, (g i - g j) ^ 2 := by
      rw [Fintype.sum_prod_type]
    change ∑ p ∈ off, (g p.1 - g p.2) ^ 2 = ∑ i : I, ∑ j : I, (g i - g j) ^ 2
    linarith
  have hcard_perm :
      (Fintype.card (Equiv.Perm I) : ℝ) = ((fiber (a, b)).card : ℝ) * (off.card : ℝ) := by
    have h1 := hsum_eq (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
  have h2le : 2 ≤ Fintype.card I := by
    have hsub : ({a, b} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    simpa [Finset.card_pair hab, Finset.card_univ] using hc
  have hoff_ne : (off.card : ℝ) ≠ 0 := by
    rw [hoff_card]
    have h2r : (2 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast h2le
    nlinarith
  unfold avg finsetAvg
  rw [Finset.card_univ, hsum_eq (fun p => (g p.1 - g p.2) ^ 2), hsum_off, hcard_perm, ← hoff_card]
  field_simp [hKne, hoff_ne]

/-- Exact 2nd moment of `σ · g` over uniform balanced sign vectors (`0 < m`, `|I| = 2m`). -/
theorem avg_sq_balancedSigns {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (hm : 0 < m) (g : I → ℝ) :
    finsetAvg (balancedSigns I m) (fun σ => (rademacher g σ) ^ 2) =
      ((2 * m : ℝ) / ((2 * m : ℝ) - 1)) * ∑ i : I, (g i - mean g) ^ 2 := by
  classical
  have hne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hsum_card : Fintype.card (Fin m ⊕ Fin m) = Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard]
    omega
  let e₀ : Fin m ⊕ Fin m ≃ I := Fintype.equivOfCardEq hsum_card
  rw [finsetAvg_balancedSigns_eq_avg_pairedSign e₀ (fun σ => (rademacher g σ) ^ 2)]
  have hprod :
      avg (fun x : Equiv.Perm I × (Fin m → Bool) => (rademacher g (pairedSign e₀ x.1 x.2)) ^ 2) =
        avg (fun π : Equiv.Perm I =>
          avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 2)) := by
    unfold avg finsetAvg
    rw [Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [div_div, mul_comm]
  rw [hprod]
  have hinner : ∀ π : Equiv.Perm I,
      avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 2) =
        ∑ k : Fin m, (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2 := fun π => by
    simp_rw [rademacher_pairedSign]
    exact avg_sq_rademacher _
  simp_rw [hinner]
  have hswap :
      avg (fun π : Equiv.Perm I =>
          ∑ k : Fin m, (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2) =
        ∑ k : Fin m,
          avg (fun π : Equiv.Perm I =>
            (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2) := by
    unfold avg finsetAvg
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hswap]
  have hterm : ∀ k : Fin m,
      avg (fun π : Equiv.Perm I =>
        (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2) =
      (2 * (Fintype.card I : ℝ) * ∑ i : I, (g i - mean g) ^ 2) /
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) := fun k => by
    have hne_pair : e₀ (Sum.inl k) ≠ e₀ (Sum.inr k) := fun h => by
      have := e₀.injective h
      cases this
    rw [avg_perm_pair_sq hne_pair g, sum_sq_sub_eq_two_mul_centered]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcardR : (Fintype.card I : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hcard
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
  have h2mne : (2 * (m : ℝ)) ≠ 0 := by linarith
  rw [hcardR]
  field_simp [hden, h2mne]

/-- Second moment lower bound over uniform balanced sign vectors:
`∑ i, (g i - mean g)² ≤ E[(σ · g)²]`. -/
theorem avg_sq_balancedSigns_ge {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (hm : 0 < m) (g : I → ℝ) :
    ∑ i : I, (g i - mean g) ^ 2 ≤
      finsetAvg (balancedSigns I m) (fun σ => (rademacher g σ) ^ 2) := by
  rw [avg_sq_balancedSigns hcard hm g]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hratio : (1 : ℝ) ≤ (2 * (m : ℝ)) / (2 * (m : ℝ) - 1) := by
    rw [one_le_div hden]
    linarith
  have hnn : 0 ≤ ∑ i : I, (g i - mean g) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- Fourth moment upper bound over uniform balanced sign vectors:
`E[(σ · g)⁴] ≤ 12 * (∑ i, (g i - mean g)²)²`. -/
theorem avg_pow_four_balancedSigns_le {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (g : I → ℝ) :
    finsetAvg (balancedSigns I m) (fun σ => (rademacher g σ) ^ 4) ≤
      12 * (∑ i : I, (g i - mean g) ^ 2) ^ 2 := by
  classical
  have hsum_card : Fintype.card (Fin m ⊕ Fin m) = Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard]
    omega
  let e₀ : Fin m ⊕ Fin m ≃ I := Fintype.equivOfCardEq hsum_card
  rw [finsetAvg_balancedSigns_eq_avg_pairedSign e₀ (fun σ => (rademacher g σ) ^ 4)]
  have hprod :
      avg (fun x : Equiv.Perm I × (Fin m → Bool) => (rademacher g (pairedSign e₀ x.1 x.2)) ^ 4) =
        avg (fun π : Equiv.Perm I =>
          avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 4)) := by
    unfold avg finsetAvg
    rw [Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [div_div, mul_comm]
  rw [hprod]
  have hpoint : ∀ π : Equiv.Perm I,
      avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 4) ≤
        12 * (∑ i : I, (g i - mean g) ^ 2) ^ 2 := by
    intro π
    simp_rw [rademacher_pairedSign]
    have h4 := avg_pow_four_rademacher_le
      (fun k : Fin m => g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k))))
    have hpair :
        ∑ k : Fin m, (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2 ≤
          2 * ∑ i : I, (g i - mean g) ^ 2 := by
      simpa [Equiv.trans_apply] using pairing_sq_diff_le_mean (e₀.trans π) g
    have hnn : 0 ≤ ∑ k : Fin m, (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith
  unfold avg finsetAvg
  have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset (Equiv.Perm I)).card : ℝ) :=
    Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
  rw [div_le_iff₀ hcard_pos]
  calc
    ∑ π : Equiv.Perm I, avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 4)
        ≤ ∑ _π : Equiv.Perm I, (12 * (∑ i : I, (g i - mean g) ^ 2) ^ 2) :=
      Finset.sum_le_sum fun π _ => hpoint π
    _ = 12 * (∑ i : I, (g i - mean g) ^ 2) ^ 2 *
          ((Finset.univ : Finset (Equiv.Perm I)).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Nonemptiness of `balancedSigns I m` when `Fintype.card I = 2 * m`. -/
theorem balancedSigns_nonempty {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) : (balancedSigns I m).Nonempty := by
  have hsum_card : Fintype.card (Fin m ⊕ Fin m) = Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard]
    omega
  let e₀ : Fin m ⊕ Fin m ≃ I := Fintype.equivOfCardEq hsum_card
  exact ⟨pairedSign e₀ 1 (fun _ => true), pairedSign_mem_balancedSigns e₀ 1 (fun _ => true)⟩

/-- At least `3/64` of all balanced sign vectors satisfy
`∑ i, (g i - mean g)² ≤ 4 * (σ · g)²` (from `sprint/balanced.md`). -/
theorem card_good_balancedSigns {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (g : I → ℝ)
    [DecidablePred fun σ : I → Bool =>
      ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2] :
    3 * (balancedSigns I m).card ≤
      64 * ((balancedSigns I m).filter fun σ : I → Bool =>
        ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2).card := by
  by_cases hm : m = 0
  · subst hm
    have hempty : IsEmpty I := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    have hfilt :
        ((balancedSigns I 0).filter fun σ : I → Bool =>
          ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2) = balancedSigns I 0 := by
      ext σ
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      simp [rademacher]
    rw [hfilt]
    omega
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hU : 0 ≤ ∑ i : I, (g i - mean g) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact paley_zygmund_three_sixtyfourths_finset (balancedSigns I m) (rademacher g)
      (∑ i : I, (g i - mean g) ^ 2)
      (balancedSigns_nonempty hcard) hU
      (avg_sq_balancedSigns_ge hcard hmpos g)
      (avg_pow_four_balancedSigns_le hcard g)

/-- Among `J` independent draws from `balancedSigns I m`, the fraction of tuples where no draw
satisfies `∑ i, (g i - mean g)² ≤ 4 * (σ · g)²` is at most `(61 / 64) ^ J`. -/
theorem card_bad_balancedSigns_tuples {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (g : I → ℝ) (J : ℕ)
    [DecidablePred fun σ : I → Bool =>
      ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2] :
    64 ^ J *
        (Fintype.piFinset fun _ : Fin J =>
          (balancedSigns I m).filter fun σ : I → Bool =>
            ¬ (∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2)).card ≤
      61 ^ J * (Fintype.piFinset fun _ : Fin J => balancedSigns I m).card := by
  set S := balancedSigns I m
  set G := S.filter fun σ : I → Bool => ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2
  set B := S.filter fun σ : I → Bool => ¬ (∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2)
  have hgood : 3 * S.card ≤ 64 * G.card := card_good_balancedSigns hcard g
  have hpart : G.card + B.card = S.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := S)
      (p := fun σ : I → Bool => ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2)
  have hbad : 64 * B.card ≤ 61 * S.card := by omega
  have hpow : (64 * B.card) ^ J ≤ (61 * S.card) ^ J := Nat.pow_le_pow_left hbad J
  rw [mul_pow, mul_pow] at hpow
  simpa [Fintype.card_piFinset_const, Finset.card_univ] using hpow

end SignDirections
