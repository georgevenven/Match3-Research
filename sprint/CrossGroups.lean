import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite algebra for cross-group extraction and Markov pruning

This self-contained module formalizes the finite algebraic steps of `sprint/opposite_two.md` §1:

1. **Weight-doubling crossing bound.** Starting from unit weights on a finite family `H` of tests,
   doubling the weight of every test crossed at step `j : Fin J` preserves the bound
   `totalWeight H cross J ≤ H.card * (1 + α) ^ J` whenever each step's crossed weight is at most
   an `α`-fraction of the current total weight. Consequently,
   `2 ^ numberCrossings cross h ≤ H.card * (1 + α) ^ J` for every `h ∈ H`, and
   `2 ^ unionCrossings ≤ (H.card * (1 + α) ^ J) ^ 2` for any pair of tests in `H`.
2. **Simultaneous choice of two groups.** Given two nonempty finite index families of groups
   `GX`, `GY`, finite nonempty slot sets per group (or separate finite nonempty slot types
   `SX`, `SY`), and a finite tape family `Ω` (weighted or uniform), if every test indexed by an
   ordered pair of slots in an opposite group and a tape crosses with probability at most `δX`
   (resp. `δY`) over the own group family, then there exists a pair `(gx, gy)` whose sum of
   expected bad-pair fractions across both directions is at most `δX + δY` (in particular `2 * δ`
   when `δX = δY = δ`).
3. **Markov pruning and public reference-list selection.** Any finite set `S` whose nonnegative
   failure probabilities have mean at most `δ / 2` contains a subset `S' ⊆ S` of size at least
   `S.card / 2` (in fact `S.card ≤ 2 * S'.card`) on which every element has failure probability
   at most `δ`. Combined with averaging over a finite nonempty family of candidate lists `L` and
   the union bound over a random `T`-tuple of slots, this yields a fixed reference list and a
   retained half-size subset with per-symbol tape failure probability at most `δ`.
-/

noncomputable section

namespace CrossGroups

open Finset

/-! ### Part 1: Weight-doubling crossing bound -/

/-- Number of steps strictly before `t` at which test `h` is crossed. -/
def prefixCrossings {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) (h : ι) : ℕ :=
  (Finset.univ.filter fun i : Fin J => i.val < t ∧ cross i h).card

/-- Total number of steps `j : Fin J` at which test `h` is crossed. -/
def numberCrossings {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (h : ι) : ℕ :=
  (Finset.univ.filter fun i : Fin J => cross i h).card

/-- Current doubled weight of test `h` after the first `t` steps. -/
def testWeight {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) (h : ι) : ℝ :=
  (2 : ℝ) ^ prefixCrossings cross t h

/-- Total weight across a finite test family `H` after the first `t` steps. -/
def totalWeight {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) : ℝ :=
  ∑ h ∈ H, testWeight cross t h

lemma testWeight_pos {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) (h : ι) :
    0 < testWeight cross t h :=
  pow_pos (by norm_num : (0 : ℝ) < 2) _

lemma testWeight_nonneg {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) (h : ι) :
    0 ≤ testWeight cross t h :=
  le_of_lt (testWeight_pos cross t h)

lemma prefixCrossings_zero {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (h : ι) :
    prefixCrossings cross 0 h = 0 := by
  simp [prefixCrossings]

lemma prefixCrossings_eq_numberCrossings {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (h : ι) :
    prefixCrossings cross J h = numberCrossings cross h := by
  unfold prefixCrossings numberCrossings
  congr 1
  ext i
  simp

lemma prefixCrossings_succ {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {t : ℕ} (ht : t < J) (h : ι) :
    prefixCrossings cross (t + 1) h =
      prefixCrossings cross t h + if cross ⟨t, ht⟩ h then 1 else 0 := by
  unfold prefixCrossings
  set s : Finset (Fin J) := Finset.univ.filter fun i : Fin J => i.val < t ∧ cross i h
  set s' : Finset (Fin J) := Finset.univ.filter fun i : Fin J => i.val < t + 1 ∧ cross i h
  by_cases hc : cross ⟨t, ht⟩ h
  · have hmem : (⟨t, ht⟩ : Fin J) ∉ s := by
      simp [s]
    have hset : s' = insert ⟨t, ht⟩ s := by
      ext i
      simp only [s', s, mem_insert, mem_filter, mem_univ, true_and, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hle, hci⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inr ⟨hlt, hci⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hci⟩)
        · exact ⟨le_rfl, hc⟩
        · exact ⟨le_of_lt hlt, hci⟩
    rw [hset, card_insert_of_notMem hmem, if_pos hc]
  · have hset : s' = s := by
      ext i
      simp only [s', s, mem_filter, mem_univ, true_and, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hle, hci⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact ⟨hlt, hci⟩
        · exfalso
          have hi : i = ⟨t, ht⟩ := Fin.ext heq
          subst hi
          exact hc hci
      · rintro ⟨hlt, hci⟩
        exact ⟨le_of_lt hlt, hci⟩
    rw [hset, if_neg hc, add_zero]

lemma testWeight_succ {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {t : ℕ} (ht : t < J) (h : ι) :
    testWeight cross (t + 1) h =
      testWeight cross t h + if cross ⟨t, ht⟩ h then testWeight cross t h else 0 := by
  unfold testWeight
  rw [prefixCrossings_succ cross ht h]
  by_cases hc : cross ⟨t, ht⟩ h
  · rw [if_pos hc, if_pos hc, pow_succ]
    ring
  · rw [if_neg hc, if_neg hc, add_zero, add_zero]

lemma totalWeight_zero {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] :
    totalWeight H cross 0 = (H.card : ℝ) := by
  simp [totalWeight, testWeight, prefixCrossings_zero]

lemma totalWeight_succ {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {t : ℕ} (ht : t < J) :
    totalWeight H cross (t + 1) =
      totalWeight H cross t + ∑ h ∈ H.filter (cross ⟨t, ht⟩), testWeight cross t h := by
  unfold totalWeight
  calc
    ∑ h ∈ H, testWeight cross (t + 1) h
      = ∑ h ∈ H, (testWeight cross t h +
          if cross ⟨t, ht⟩ h then testWeight cross t h else 0) := by
            refine Finset.sum_congr rfl fun h _ => testWeight_succ cross ht h
    _ = (∑ h ∈ H, testWeight cross t h) +
          ∑ h ∈ H, (if cross ⟨t, ht⟩ h then testWeight cross t h else 0) :=
            Finset.sum_add_distrib
    _ = (∑ h ∈ H, testWeight cross t h) +
          ∑ h ∈ H.filter (cross ⟨t, ht⟩), testWeight cross t h := by
            rw [Finset.sum_filter]

/-- If at each step `j : Fin J` the crossed tests in `H` carry at most an `α`-fraction of the
current total weight, then after `t ≤ J` steps the total weight is at most `H.card * (1 + α) ^ t`. -/
theorem totalWeight_le_step {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {α : ℝ}
    (hstep : ∀ j : Fin J,
      ∑ h ∈ H.filter (cross j), testWeight cross j.val h ≤
        α * totalWeight H cross j.val) :
    ∀ t : ℕ, t ≤ J → totalWeight H cross t ≤ (H.card : ℝ) * (1 + α) ^ t := by
  intro t
  induction t with
  | zero =>
      intro _
      rw [totalWeight_zero, pow_zero, mul_one]
  | succ t ih =>
      intro htJ
      have ht : t < J := Nat.lt_of_succ_le htJ
      rcases H.eq_empty_or_nonempty with rfl | hH
      · simp [totalWeight]
      · have hWpos : 0 < totalWeight H cross t := by
          unfold totalWeight
          exact Finset.sum_pos (fun h _ => testWeight_pos cross t h) hH
        have hcross_nonneg : 0 ≤ ∑ h ∈ H.filter (cross ⟨t, ht⟩), testWeight cross t h :=
          Finset.sum_nonneg fun h _ => testWeight_nonneg cross t h
        have hαW : 0 ≤ α * totalWeight H cross t :=
          le_trans hcross_nonneg (hstep ⟨t, ht⟩)
        have hα_nonneg : 0 ≤ α := nonneg_of_mul_nonneg_left hαW hWpos
        have h1α_nonneg : 0 ≤ 1 + α := by linarith
        have hrec : totalWeight H cross (t + 1) ≤ (1 + α) * totalWeight H cross t := by
          rw [totalWeight_succ H cross ht]
          have hs := hstep ⟨t, ht⟩
          dsimp at hs
          linarith
        calc
          totalWeight H cross (t + 1)
            ≤ (1 + α) * totalWeight H cross t := hrec
          _ ≤ (1 + α) * ((H.card : ℝ) * (1 + α) ^ t) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt ht)) h1α_nonneg
          _ = (H.card : ℝ) * (1 + α) ^ (t + 1) := by
              rw [pow_succ]
              ring

/-- After `J` weight-doubling steps, the total weight over `H` is at most `H.card * (1 + α) ^ J`. -/
theorem totalWeight_le {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {α : ℝ}
    (hstep : ∀ j : Fin J,
      ∑ h ∈ H.filter (cross j), testWeight cross j.val h ≤
        α * totalWeight H cross j.val) :
    totalWeight H cross J ≤ (H.card : ℝ) * (1 + α) ^ J :=
  totalWeight_le_step H cross hstep J le_rfl

/-- Weight-doubling crossing bound: if at each step `j : Fin J` the crossed tests in `H` have at
most an `α`-fraction of the current doubled weight, then every test `h ∈ H` satisfies
`2 ^ numberCrossings cross h ≤ H.card * (1 + α) ^ J`. -/
theorem two_pow_numberCrossings_le {J : ℕ} {ι : Type*} (H : Finset ι)
    (cross : Fin J → ι → Prop) [∀ j h, Decidable (cross j h)] {α : ℝ}
    (hstep : ∀ j : Fin J,
      ∑ h ∈ H.filter (cross j), testWeight cross j.val h ≤
        α * totalWeight H cross j.val)
    {h : ι} (hh : h ∈ H) :
    (2 : ℝ) ^ numberCrossings cross h ≤ (H.card : ℝ) * (1 + α) ^ J := by
  have hsingle : (2 : ℝ) ^ numberCrossings cross h ≤ totalWeight H cross J := by
    rw [← prefixCrossings_eq_numberCrossings cross h]
    exact Finset.single_le_sum (fun h' _ => testWeight_nonneg cross J h') hh
  exact le_trans hsingle (totalWeight_le H cross hstep)

/-- Pairwise union corollary for two perturbed tests `h₁, h₂ ∈ H`: the number of steps where either
test crosses satisfies `2 ^ card ≤ (H.card * (1 + α) ^ J) ^ 2`. -/
theorem two_pow_pairUnionCrossings_le {J : ℕ} {ι : Type*} (H : Finset ι)
    (cross : Fin J → ι → Prop) [∀ j h, Decidable (cross j h)] {α : ℝ}
    (hstep : ∀ j : Fin J,
      ∑ h ∈ H.filter (cross j), testWeight cross j.val h ≤
        α * totalWeight H cross j.val)
    {h₁ h₂ : ι} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    (2 : ℝ) ^ (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂).card ≤
      ((H.card : ℝ) * (1 + α) ^ J) ^ 2 := by
  have hsub :
      (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂) ⊆
        (Finset.univ.filter fun j : Fin J => cross j h₁) ∪
          (Finset.univ.filter fun j : Fin J => cross j h₂) := by
    intro j hj
    simp only [mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    exact hj
  have hcard :
      (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂).card ≤
        numberCrossings cross h₁ + numberCrossings cross h₂ := by
    calc
      (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂).card
        ≤ ((Finset.univ.filter fun j : Fin J => cross j h₁) ∪
            (Finset.univ.filter fun j : Fin J => cross j h₂)).card :=
            Finset.card_le_card hsub
      _ ≤ numberCrossings cross h₁ + numberCrossings cross h₂ :=
            Finset.card_union_le _ _
  have h1 := two_pow_numberCrossings_le H cross hstep hh₁
  have h2 := two_pow_numberCrossings_le H cross hstep hh₂
  have h1_nonneg : 0 ≤ (2 : ℝ) ^ numberCrossings cross h₁ :=
    pow_nonneg (by norm_num) _
  have h2_pow_nonneg : 0 ≤ (2 : ℝ) ^ numberCrossings cross h₂ :=
    pow_nonneg (by norm_num) _
  have h2_nonneg : 0 ≤ (H.card : ℝ) * (1 + α) ^ J := le_trans h1_nonneg h1
  calc
    (2 : ℝ) ^ (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂).card
      ≤ (2 : ℝ) ^ (numberCrossings cross h₁ + numberCrossings cross h₂) :=
          pow_le_pow_right₀ (by norm_num) hcard
    _ = (2 : ℝ) ^ numberCrossings cross h₁ * (2 : ℝ) ^ numberCrossings cross h₂ :=
          pow_add _ _ _
    _ ≤ ((H.card : ℝ) * (1 + α) ^ J) * ((H.card : ℝ) * (1 + α) ^ J) :=
          mul_le_mul h1 h2 h2_pow_nonneg h2_nonneg
    _ = ((H.card : ℝ) * (1 + α) ^ J) ^ 2 := by ring

/-! ### Part 2: Finite averaging and simultaneous choice of two groups -/

/-- Finite averaging principle: on a nonempty finite set `S`, some element is at most the mean. -/
theorem exists_le_avg {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ) {B : ℝ}
    (havg : (∑ i ∈ S, f i) / (S.card : ℝ) ≤ B) :
    ∃ i ∈ S, f i ≤ B := by
  by_contra h
  push_neg at h
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_le : ∑ i ∈ S, f i ≤ B * (S.card : ℝ) := (div_le_iff₀ hcard_pos).mp havg
  have hsum_lt : (S.card : ℝ) * B < ∑ i ∈ S, f i := by
    calc
      (S.card : ℝ) * B = ∑ _i ∈ S, B := by simp [nsmul_eq_mul]
      _ < ∑ i ∈ S, f i := Finset.sum_lt_sum_of_nonempty hS h
  linarith

/-- Finite averaging principle over a nonempty `Fintype`. -/
theorem exists_le_fintype_avg {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) {B : ℝ}
    (havg : (∑ i : ι, f i) / (Fintype.card ι : ℝ) ≤ B) :
    ∃ i : ι, f i ≤ B := by
  have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have havg' : (∑ i ∈ (Finset.univ : Finset ι), f i) /
      ((Finset.univ : Finset ι).card : ℝ) ≤ B := by
    simpa using havg
  rcases exists_le_avg Finset.univ huniv f havg' with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Uniform probability of a decidable event over a finite type `ι`. -/
def eventProb {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card ι : ℝ)

lemma eventProb_eq_sum_div {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    eventProb P = (∑ i : ι, if P i then (1 : ℝ) else 0) / (Fintype.card ι : ℝ) := by
  simp [eventProb, Finset.sum_boole]

/-- Fraction of ordered pairs `(a, b) ∈ S × S` satisfying `P a b`. -/
def badPairFrac {γ : Type*} (S : Finset γ) (P : γ → γ → Prop)
    [∀ a b, Decidable (P a b)] : ℝ :=
  (∑ a ∈ S, ∑ b ∈ S, if P a b then (1 : ℝ) else 0) / ((S.card : ℝ) * (S.card : ℝ))

lemma badPairFrac_nonneg {γ : Type*} (S : Finset γ) (P : γ → γ → Prop)
    [∀ a b, Decidable (P a b)] :
    0 ≤ badPairFrac S P := by
  unfold badPairFrac
  refine div_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs <;> norm_num

/-- Expected bad-pair fraction over a finite tape space `Ω` with probability weights `w`. -/
def weightedExpectedBadFrac {γ Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] : ℝ :=
  ∑ ω : Ω, w ω * badPairFrac S (fun a b => bad a b ω)

lemma weightedExpectedBadFrac_nonneg {γ Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] :
    0 ≤ weightedExpectedBadFrac w S bad :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (badPairFrac_nonneg S _)

/-- Uniform expected bad-pair fraction over a finite tape family `Ω`. -/
def expectedBadFrac {γ Ω : Type*} [Fintype Ω]
    (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] : ℝ :=
  (∑ ω : Ω, badPairFrac S (fun a b => bad a b ω)) / (Fintype.card Ω : ℝ)

lemma expectedBadFrac_nonneg {γ Ω : Type*} [Fintype Ω]
    (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] :
    0 ≤ expectedBadFrac S bad :=
  div_nonneg (Finset.sum_nonneg fun _ω _ => badPairFrac_nonneg S _) (Nat.cast_nonneg _)

lemma expectedBadFrac_eq_weighted {γ Ω : Type*} [Fintype Ω]
    (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] :
    expectedBadFrac S bad =
      weightedExpectedBadFrac (fun _ => (Fintype.card Ω : ℝ)⁻¹) S bad := by
  unfold expectedBadFrac weightedExpectedBadFrac
  rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]

/-- One-directional conditional averaging: for a fixed opposite slot set `S` and weighted tape
space `Ω`, if each test `(a, b, ω)` has crossing probability at most `δ` over `G`, then the mean
over `g : G` of the expected bad-pair fraction is at most `δ`. -/
theorem avg_weightedExpectedBadFrac_le {G γ Ω : Type*} [Fintype G] [Nonempty G] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (S : Finset γ) (hS : S.Nonempty)
    (bad : G → γ → γ → Ω → Prop) [∀ g a b ω, Decidable (bad g a b ω)] {δ : ℝ}
    (hbad : ∀ a ∈ S, ∀ b ∈ S, ∀ ω : Ω, eventProb (fun g : G => bad g a b ω) ≤ δ) :
    (∑ g : G, weightedExpectedBadFrac w S (bad g)) / (Fintype.card G : ℝ) ≤ δ := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) * (S.card : ℝ) := by
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    exact mul_pos hpos hpos
  have hswap :
      (∑ g : G, weightedExpectedBadFrac w S (bad g)) / (Fintype.card G : ℝ) =
        ∑ ω : Ω, w ω *
          ((∑ a ∈ S, ∑ b ∈ S, eventProb (fun g : G => bad g a b ω)) /
            ((S.card : ℝ) * (S.card : ℝ))) := by
    unfold weightedExpectedBadFrac badPairFrac
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [← Finset.sum_div, div_div, mul_comm ((S.card : ℝ) * (S.card : ℝ)), ← div_div]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [eventProb_eq_sum_div]
  rw [hswap]
  calc
    ∑ ω : Ω, w ω *
        ((∑ a ∈ S, ∑ b ∈ S, eventProb (fun g : G => bad g a b ω)) /
          ((S.card : ℝ) * (S.card : ℝ)))
      ≤ ∑ ω : Ω, w ω * δ := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
          rw [div_le_iff₀ hSpos]
          calc
            ∑ a ∈ S, ∑ b ∈ S, eventProb (fun g : G => bad g a b ω)
              ≤ ∑ _a ∈ S, ∑ _b ∈ S, δ :=
                  Finset.sum_le_sum fun a ha =>
                    Finset.sum_le_sum fun b hb => hbad a ha b hb ω
            _ = δ * ((S.card : ℝ) * (S.card : ℝ)) := by
                  simp [nsmul_eq_mul]
                  ring
    _ = (∑ ω : Ω, w ω) * δ := by rw [← Finset.sum_mul]
    _ = δ := by rw [hsum, one_mul]

/-- Simultaneous choice of two groups across both directions (general weighted tapes and
group-dependent slot sets, with separate bounds `δX`, `δY`). -/
theorem exists_joint_good_groups_weighted
    {GX GY α β Ω : Type*} [Fintype GX] [Nonempty GX] [Fintype GY] [Nonempty GY] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (slotsX : GX → Finset α) (hX : ∀ gx, (slotsX gx).Nonempty)
    (slotsY : GY → Finset β) (hY : ∀ gy, (slotsY gy).Nonempty)
    (badX : GX → GY → β → β → Ω → Prop) [∀ gx gy y₁ y₂ ω, Decidable (badX gx gy y₁ y₂ ω)]
    (badY : GY → GX → α → α → Ω → Prop) [∀ gy gx x₁ x₂ ω, Decidable (badY gy gx x₁ x₂ ω)]
    {δX δY : ℝ}
    (hbadX : ∀ gy : GY, ∀ y₁ ∈ slotsY gy, ∀ y₂ ∈ slotsY gy, ∀ ω : Ω,
      eventProb (fun gx : GX => badX gx gy y₁ y₂ ω) ≤ δX)
    (hbadY : ∀ gx : GX, ∀ x₁ ∈ slotsX gx, ∀ x₂ ∈ slotsX gx, ∀ ω : Ω,
      eventProb (fun gy : GY => badY gy gx x₁ x₂ ω) ≤ δY) :
    ∃ gx : GX, ∃ gy : GY,
      weightedExpectedBadFrac w (slotsY gy) (badX gx gy) +
        weightedExpectedBadFrac w (slotsX gx) (badY gy gx) ≤ δX + δY := by
  have hGXpos : (0 : ℝ) < (Fintype.card GX : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hGYpos : (0 : ℝ) < (Fintype.card GY : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havgX :
      (∑ p : GX × GY, weightedExpectedBadFrac w (slotsY p.2) (badX p.1 p.2)) /
        (Fintype.card (GX × GY) : ℝ) ≤ δX := by
    rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← div_div, Finset.sum_div]
    rw [div_le_iff₀ hGYpos]
    calc
      ∑ gy : GY, (∑ gx : GX, weightedExpectedBadFrac w (slotsY gy) (badX gx gy)) /
          (Fintype.card GX : ℝ)
        ≤ ∑ _gy : GY, δX :=
            Finset.sum_le_sum fun gy _ =>
              avg_weightedExpectedBadFrac_le hw hsum (slotsY gy) (hY gy)
                (fun gx y₁ y₂ ω => badX gx gy y₁ y₂ ω) (hbadX gy)
      _ = δX * (Fintype.card GY : ℝ) := by
            simp [nsmul_eq_mul, mul_comm]
  have havgY :
      (∑ p : GX × GY, weightedExpectedBadFrac w (slotsX p.1) (badY p.2 p.1)) /
        (Fintype.card (GX × GY) : ℝ) ≤ δY := by
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm, ← div_div,
      Finset.sum_div]
    rw [div_le_iff₀ hGXpos]
    calc
      ∑ gx : GX, (∑ gy : GY, weightedExpectedBadFrac w (slotsX gx) (badY gy gx)) /
          (Fintype.card GY : ℝ)
        ≤ ∑ _gx : GX, δY :=
            Finset.sum_le_sum fun gx _ =>
              avg_weightedExpectedBadFrac_le hw hsum (slotsX gx) (hX gx)
                (fun gy x₁ x₂ ω => badY gy gx x₁ x₂ ω) (hbadY gx)
      _ = δY * (Fintype.card GX : ℝ) := by
            simp [nsmul_eq_mul, mul_comm]
  have havgSum :
      (∑ p : GX × GY,
          (weightedExpectedBadFrac w (slotsY p.2) (badX p.1 p.2) +
            weightedExpectedBadFrac w (slotsX p.1) (badY p.2 p.1))) /
        (Fintype.card (GX × GY) : ℝ) ≤ δX + δY := by
    rw [Finset.sum_add_distrib, add_div]
    exact add_le_add havgX havgY
  rcases exists_le_fintype_avg _ havgSum with ⟨⟨gx, gy⟩, hle⟩
  exact ⟨gx, gy, hle⟩

/-- Simultaneous choice of two groups across both directions over a uniform finite tape family `Ω`:
if every test specified by an ordered pair of slots in an opposite group and a tape has crossing
probability at most `δ` over the own group family, then some pair `(gx, gy)` jointly has sum of
expected bad-pair fractions across both directions at most `2 * δ` (hence each direction is at
most `2 * δ`). -/
theorem exists_joint_good_groups
    {GX GY α β Ω : Type*} [Fintype GX] [Nonempty GX] [Fintype GY] [Nonempty GY]
    [Fintype Ω] [Nonempty Ω]
    (slotsX : GX → Finset α) (hX : ∀ gx, (slotsX gx).Nonempty)
    (slotsY : GY → Finset β) (hY : ∀ gy, (slotsY gy).Nonempty)
    (badX : GX → GY → β → β → Ω → Prop) [∀ gx gy y₁ y₂ ω, Decidable (badX gx gy y₁ y₂ ω)]
    (badY : GY → GX → α → α → Ω → Prop) [∀ gy gx x₁ x₂ ω, Decidable (badY gy gx x₁ x₂ ω)]
    {δ : ℝ}
    (hbadX : ∀ gy : GY, ∀ y₁ ∈ slotsY gy, ∀ y₂ ∈ slotsY gy, ∀ ω : Ω,
      eventProb (fun gx : GX => badX gx gy y₁ y₂ ω) ≤ δ)
    (hbadY : ∀ gx : GX, ∀ x₁ ∈ slotsX gx, ∀ x₂ ∈ slotsX gx, ∀ ω : Ω,
      eventProb (fun gy : GY => badY gy gx x₁ x₂ ω) ≤ δ) :
    ∃ gx : GX, ∃ gy : GY,
      expectedBadFrac (slotsY gy) (badX gx gy) +
        expectedBadFrac (slotsX gx) (badY gy gx) ≤ 2 * δ := by
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∀ _ω : Ω, 0 ≤ (Fintype.card Ω : ℝ)⁻¹ := fun _ => inv_nonneg.mpr (le_of_lt hΩpos)
  have hsum : ∑ _ω : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 := by
    simp [nsmul_eq_mul, ne_of_gt hΩpos]
  rcases exists_joint_good_groups_weighted hw hsum slotsX hX slotsY hY badX badY hbadX hbadY with
    ⟨gx, gy, hle⟩
  refine ⟨gx, gy, ?_⟩
  rw [expectedBadFrac_eq_weighted, expectedBadFrac_eq_weighted]
  linarith

/-- Specialization of `exists_joint_good_groups` to two separate nonempty finite slot types
`SX` and `SY` (allowing separate group counts `|GX|, |GY|` and separate slot counts `|SX|, |SY|`). -/
theorem exists_joint_good_groups_slotTypes
    {GX GY SX SY Ω : Type*}
    [Fintype GX] [Nonempty GX] [Fintype GY] [Nonempty GY]
    [Fintype SX] [Nonempty SX] [Fintype SY] [Nonempty SY]
    [Fintype Ω] [Nonempty Ω]
    (badX : GX → GY → SY → SY → Ω → Prop) [∀ gx gy y₁ y₂ ω, Decidable (badX gx gy y₁ y₂ ω)]
    (badY : GY → GX → SX → SX → Ω → Prop) [∀ gy gx x₁ x₂ ω, Decidable (badY gy gx x₁ x₂ ω)]
    {δ : ℝ}
    (hbadX : ∀ gy : GY, ∀ y₁ y₂ : SY, ∀ ω : Ω,
      eventProb (fun gx : GX => badX gx gy y₁ y₂ ω) ≤ δ)
    (hbadY : ∀ gx : GX, ∀ x₁ x₂ : SX, ∀ ω : Ω,
      eventProb (fun gy : GY => badY gy gx x₁ x₂ ω) ≤ δ) :
    ∃ gx : GX, ∃ gy : GY,
      expectedBadFrac (Finset.univ : Finset SY) (badX gx gy) +
        expectedBadFrac (Finset.univ : Finset SX) (badY gy gx) ≤ 2 * δ ∧
      expectedBadFrac (Finset.univ : Finset SY) (badX gx gy) ≤ 2 * δ ∧
      expectedBadFrac (Finset.univ : Finset SX) (badY gy gx) ≤ 2 * δ := by
  rcases exists_joint_good_groups
      (slotsX := fun _ : GX => (Finset.univ : Finset SX))
      (hX := fun _ => Finset.univ_nonempty)
      (slotsY := fun _ : GY => (Finset.univ : Finset SY))
      (hY := fun _ => Finset.univ_nonempty)
      badX badY
      (fun gy y₁ _ y₂ _ ω => hbadX gy y₁ y₂ ω)
      (fun gx x₁ _ x₂ _ ω => hbadY gx x₁ x₂ ω) with
    ⟨gx, gy, hsum⟩
  have hXnn := expectedBadFrac_nonneg (Finset.univ : Finset SY) (badX gx gy)
  have hYnn := expectedBadFrac_nonneg (Finset.univ : Finset SX) (badY gy gx)
  exact ⟨gx, gy, hsum, by linarith, by linarith⟩

/-! ### Part 3: Markov pruning and public reference-list selection -/

/-- General finite Markov pruning: if nonnegative values `p` on a finite set `S` satisfy
`∑ y ∈ S, p y ≤ μ * S.card` and `c > 0`, then at most a `μ / c`-fraction exceeds `c`, so the
retained set `{y ∈ S | p y ≤ c}` has cardinality at least `(1 - μ / c) * S.card`. -/
theorem markov_prune_general {γ : Type*} (S : Finset γ) (p : γ → ℝ)
    (hp : ∀ y ∈ S, 0 ≤ p y) {μ c : ℝ} (hc : 0 < c)
    (hmean : ∑ y ∈ S, p y ≤ μ * (S.card : ℝ)) :
    (1 - μ / c) * (S.card : ℝ) ≤ ((S.filter fun y => p y ≤ c).card : ℝ) := by
  have hbad_bound : c * ((S.filter fun y => ¬ p y ≤ c).card : ℝ) ≤ ∑ y ∈ S, p y := by
    calc
      c * ((S.filter fun y => ¬ p y ≤ c).card : ℝ)
        = ∑ _y ∈ S.filter (fun y => ¬ p y ≤ c), c := by
            simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ S.filter (fun y => ¬ p y ≤ c), p y := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hlt : c < p y := lt_of_not_ge (Finset.mem_filter.mp hy).2
            exact le_of_lt hlt
      _ ≤ ∑ y ∈ S, p y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun y hy _ => hp y hy
  have hbad_div : ((S.filter fun y => ¬ p y ≤ c).card : ℝ) ≤ (μ / c) * (S.card : ℝ) := by
    have h1 : c * ((S.filter fun y => ¬ p y ≤ c).card : ℝ) ≤ μ * (S.card : ℝ) :=
      le_trans hbad_bound hmean
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hpart :
      ((S.filter fun y => p y ≤ c).card : ℝ) +
        ((S.filter fun y => ¬ p y ≤ c).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun y => p y ≤ c)
  linarith

/-- Half-size Markov pruning (`c = δ`, mean `≤ δ / 2`, valid for all `δ ≥ 0`): discarding elements
with `p y > δ` retains a subset `S' ⊆ S` with `S.card ≤ 2 * S'.card` (hence `|S'| ≥ |S| / 2`). -/
theorem markov_prune_half {γ : Type*} (S : Finset γ) (p : γ → ℝ)
    (hp : ∀ y ∈ S, 0 ≤ p y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmean : ∑ y ∈ S, p y ≤ (δ / 2) * (S.card : ℝ)) :
    S.card ≤ 2 * (S.filter fun y => p y ≤ δ).card := by
  rcases lt_or_eq_of_le hδ with hδpos | rfl
  · have hreal := markov_prune_general S p hp hδpos hmean
    have hhalf : (1 - (δ / 2) / δ) = (1 / 2 : ℝ) := by
      have hne : δ ≠ 0 := ne_of_gt hδpos
      rw [div_div, mul_comm (2 : ℝ) δ, ← div_div, div_self hne]
      norm_num
    rw [hhalf] at hreal
    have h2 : (S.card : ℝ) ≤ (2 * (S.filter fun y => p y ≤ δ).card : ℝ) := by linarith
    exact_mod_cast h2
  · have hsum_zero : ∑ y ∈ S, p y = 0 := by
      have hle : ∑ y ∈ S, p y ≤ 0 := by simpa using hmean
      have hge : 0 ≤ ∑ y ∈ S, p y := Finset.sum_nonneg hp
      linarith
    have hall : ∀ y ∈ S, p y ≤ 0 := by
      intro y hy
      have hzero : p y = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hsum_zero y hy
      linarith
    have hfilt : (S.filter fun y => p y ≤ 0) = S := Finset.filter_true_of_mem hall
    rw [hfilt]
    omega

/-- Tape failure probability of an event `fail ℓ y ω` under tape weights `w`. -/
def tapeFailProb {L γ Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (fail : L → γ → Ω → Prop) [∀ ℓ y ω, Decidable (fail ℓ y ω)] (ℓ : L) (y : γ) : ℝ :=
  ∑ ω : Ω, if fail ℓ y ω then w ω else 0

lemma tapeFailProb_nonneg {L γ Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (fail : L → γ → Ω → Prop) [∀ ℓ y ω, Decidable (fail ℓ y ω)] (ℓ : L) (y : γ) :
    0 ≤ tapeFailProb w fail ℓ y := by
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact hw ω
  · exact le_rfl

/-- List-averaging plus Markov pruning (weighted tapes): if the average failure probability over
lists `ℓ : L`, symbols `y ∈ S`, and tapes `ω : Ω` is at most `δ / 2`, then there exist a fixed
list `ℓ : L` and a subset `S' ⊆ S` with `S.card ≤ 2 * S'.card` such that every `y ∈ S'` fails with
tape probability at most `δ`. -/
theorem exists_list_and_pruned_subset_weighted
    {L γ Ω : Type*} [Fintype L] [Nonempty L] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset γ) (hS : S.Nonempty)
    (fail : L → γ → Ω → Prop) [∀ ℓ y ω, Decidable (fail ℓ y ω)]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : (∑ ℓ : L, (∑ y ∈ S, tapeFailProb w fail ℓ y) / (S.card : ℝ)) /
      (Fintype.card L : ℝ) ≤ δ / 2) :
    ∃ ℓ : L, ∃ S' ⊆ S,
      S.card ≤ 2 * S'.card ∧
      ∀ y ∈ S', tapeFailProb w fail ℓ y ≤ δ := by
  rcases exists_le_fintype_avg _ havg with ⟨ℓ, hℓ⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : ∑ y ∈ S, tapeFailProb w fail ℓ y ≤ (δ / 2) * (S.card : ℝ) :=
    (div_le_iff₀ hSpos).mp hℓ
  refine ⟨ℓ, S.filter (fun y => tapeFailProb w fail ℓ y ≤ δ),
    Finset.filter_subset _ S, ?_, ?_⟩
  · exact markov_prune_half S (tapeFailProb w fail ℓ)
      (fun y _ => tapeFailProb_nonneg hw fail ℓ y) hδ hsum
  · intro y hy
    exact (Finset.mem_filter.mp hy).2

/-- Uniform-tape specialization of `exists_list_and_pruned_subset_weighted`. -/
theorem exists_list_and_pruned_subset
    {L γ Ω : Type*} [Fintype L] [Nonempty L] [Fintype Ω] [Nonempty Ω]
    (S : Finset γ) (hS : S.Nonempty)
    (fail : L → γ → Ω → Prop) [∀ ℓ y ω, Decidable (fail ℓ y ω)]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : (∑ ℓ : L, (∑ y ∈ S, eventProb (fun ω : Ω => fail ℓ y ω)) / (S.card : ℝ)) /
      (Fintype.card L : ℝ) ≤ δ / 2) :
    ∃ ℓ : L, ∃ S' ⊆ S,
      S.card ≤ 2 * S'.card ∧
      ∀ y ∈ S', eventProb (fun ω : Ω => fail ℓ y ω) ≤ δ := by
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∀ _ω : Ω, 0 ≤ (Fintype.card Ω : ℝ)⁻¹ := fun _ => inv_nonneg.mpr (le_of_lt hΩpos)
  have hprob : ∀ ℓ y,
      tapeFailProb (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) fail ℓ y =
        eventProb (fun ω : Ω => fail ℓ y ω) := by
    intro ℓ y
    unfold tapeFailProb
    rw [eventProb_eq_sum_div, div_eq_mul_inv, mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  have havg' :
      (∑ ℓ : L, (∑ y ∈ S, tapeFailProb (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) fail ℓ y) /
        (S.card : ℝ)) / (Fintype.card L : ℝ) ≤ δ / 2 := by
    simpa only [hprob] using havg
  rcases exists_list_and_pruned_subset_weighted hw S hS fail hδ havg' with
    ⟨ℓ, S', hsub, hcard, hbound⟩
  refine ⟨ℓ, S', hsub, hcard, fun y hy => ?_⟩
  simpa only [hprob] using hbound y hy

/-- Splitting a tuple `Fin T → SY` at coordinate `i` into its `i`-th entry and the remaining
coordinates. -/
private def splitTuple {T : ℕ} {SY : Type*} (i : Fin T) :
    (Fin T → SY) ≃ SY × ({j : Fin T // j ≠ i} → SY) where
  toFun ℓ := (ℓ i, fun j => ℓ j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv ℓ := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.2]

/-- Uniform average of a coordinate evaluation `f (ℓ i)` over `ℓ : Fin T → SY` equals the uniform
average of `f` over `SY`. -/
lemma avg_tuple_coord {T : ℕ} {SY : Type*} [Fintype SY] [Nonempty SY]
    (i : Fin T) (f : SY → ℝ) :
    (∑ ℓ : Fin T → SY, f (ℓ i)) / (Fintype.card (Fin T → SY) : ℝ) =
      (∑ s : SY, f s) / (Fintype.card SY : ℝ) := by
  let e := splitTuple (SY := SY) i
  have hsum : ∑ ℓ : Fin T → SY, f (ℓ i) =
      (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) * ∑ s : SY, f s := by
    calc
      ∑ ℓ : Fin T → SY, f (ℓ i)
        = ∑ p : SY × ({j : Fin T // j ≠ i} → SY), f p.1 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ s : SY, ∑ _r : {j : Fin T // j ≠ i} → SY, f s := Fintype.sum_prod_type _
      _ = ∑ s : SY, (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) * f s := by
            simp [nsmul_eq_mul]
      _ = (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) * ∑ s : SY, f s := by
            rw [Finset.mul_sum]
  have hcard : (Fintype.card (Fin T → SY) : ℝ) =
      (Fintype.card SY : ℝ) * (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) := by
    have hc : Fintype.card (Fin T → SY) =
        Fintype.card SY * Fintype.card ({j : Fin T // j ≠ i} → SY) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    exact_mod_cast hc
  have hrest_ne : (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) ≠ 0 := by
    haveI : Nonempty ({j : Fin T // j ≠ i} → SY) := ⟨fun _ => Classical.arbitrary SY⟩
    exact Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [hsum, hcard, mul_comm (Fintype.card SY : ℝ), mul_div_mul_left _ _ hrest_ne]

/-- Union bound over a uniform `T`-list of symbols from `SY`: the average probability that an
independent symbol `y : SY` has a bad pair with at least one listed symbol `ℓ i` is at most
`T * weightedExpectedBadFrac w Finset.univ bad`. -/
theorem avg_list_anyBad_le {T : ℕ} {SY Ω : Type*} [Fintype SY] [Nonempty SY] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (bad : SY → SY → Ω → Prop) [∀ s y ω, Decidable (bad s y ω)] :
    (∑ ℓ : Fin T → SY,
        (∑ y : SY, tapeFailProb w (fun ℓ y ω => ∃ i : Fin T, bad (ℓ i) y ω) ℓ y) /
          (Fintype.card SY : ℝ)) /
      (Fintype.card (Fin T → SY) : ℝ) ≤
      (T : ℝ) * weightedExpectedBadFrac w (Finset.univ : Finset SY) bad := by
  have hSYpos : (0 : ℝ) < (Fintype.card SY : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  haveI : Nonempty (Fin T → SY) := ⟨fun _ => Classical.arbitrary SY⟩
  have hLpos : (0 : ℝ) < (Fintype.card (Fin T → SY) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpoint : ∀ ℓ : Fin T → SY, ∀ y : SY, ∀ ω : Ω,
      (if ∃ i : Fin T, bad (ℓ i) y ω then w ω else 0) ≤
        ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0 := by
    intro ℓ y ω
    by_cases h : ∃ i : Fin T, bad (ℓ i) y ω
    · rcases h with ⟨i₀, hi₀⟩
      rw [if_pos ⟨i₀, hi₀⟩]
      calc
        w ω = if bad (ℓ i₀) y ω then w ω else 0 := by rw [if_pos hi₀]
        _ ≤ ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0 :=
            Finset.single_le_sum (f := fun i : Fin T => if bad (ℓ i) y ω then w ω else 0)
              (fun i _ => by dsimp only; split_ifs <;> [exact hw ω; exact le_rfl])
              (Finset.mem_univ i₀)
    · rw [if_neg h]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hw ω; exact le_rfl]
  have hle1 :
      (∑ ℓ : Fin T → SY,
          (∑ y : SY, tapeFailProb w (fun ℓ y ω => ∃ i : Fin T, bad (ℓ i) y ω) ℓ y) /
            (Fintype.card SY : ℝ)) /
        (Fintype.card (Fin T → SY) : ℝ) ≤
      (∑ ℓ : Fin T → SY,
          (∑ y : SY, ∑ ω : Ω, ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0) /
            (Fintype.card SY : ℝ)) /
        (Fintype.card (Fin T → SY) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hLpos)
    refine Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right ?_ (le_of_lt hSYpos)
    exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun ω _ => hpoint ℓ y ω
  have heq :
      (∑ ℓ : Fin T → SY,
          (∑ y : SY, ∑ ω : Ω, ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0) /
            (Fintype.card SY : ℝ)) /
        (Fintype.card (Fin T → SY) : ℝ) =
      (T : ℝ) * weightedExpectedBadFrac w (Finset.univ : Finset SY) bad := by
    rw [← Finset.sum_div, div_div, mul_comm (Fintype.card SY : ℝ), ← div_div]
    have hinner :
        (∑ ℓ : Fin T → SY, ∑ y : SY, ∑ ω : Ω, ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0) /
          (Fintype.card (Fin T → SY) : ℝ) =
        ∑ i : Fin T, ∑ ω : Ω, w ω *
          ∑ s : SY, ∑ y : SY, (if bad s y ω then (1 : ℝ) else 0) / (Fintype.card SY : ℝ) := by
      have hcomm :
          (∑ ℓ : Fin T → SY, ∑ y : SY, ∑ ω : Ω, ∑ i : Fin T,
              if bad (ℓ i) y ω then w ω else 0) =
            ∑ i : Fin T, ∑ ω : Ω, ∑ y : SY, ∑ ℓ : Fin T → SY,
              if bad (ℓ i) y ω then w ω else 0 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T → SY)))
          (t := (Finset.univ : Finset Ω))]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T → SY)))
          (t := (Finset.univ : Finset (Fin T)))]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset SY))
          (t := (Finset.univ : Finset (Fin T)))]
        rw [Finset.sum_comm]
      rw [hcomm, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_div]
      calc
        ∑ y : SY, (∑ ℓ : Fin T → SY, if bad (ℓ i) y ω then w ω else 0) /
            (Fintype.card (Fin T → SY) : ℝ)
          = ∑ y : SY, (∑ s : SY, if bad s y ω then w ω else 0) / (Fintype.card SY : ℝ) := by
              refine Finset.sum_congr rfl fun y _ =>
                avg_tuple_coord i (fun s => if bad s y ω then w ω else 0)
        _ = ∑ y : SY, ∑ s : SY, (if bad s y ω then w ω else 0) / (Fintype.card SY : ℝ) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_div _ _ _
        _ = ∑ s : SY, ∑ y : SY, (if bad s y ω then w ω else 0) / (Fintype.card SY : ℝ) :=
              Finset.sum_comm
        _ = w ω * ∑ s : SY, ∑ y : SY,
              (if bad s y ω then (1 : ℝ) else 0) / (Fintype.card SY : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              split_ifs <;> ring
    rw [hinner, Finset.sum_div]
    calc
      ∑ _i : Fin T, (∑ ω : Ω, w ω *
            ∑ s : SY, ∑ y : SY, (if bad s y ω then (1 : ℝ) else 0) / (Fintype.card SY : ℝ)) /
          (Fintype.card SY : ℝ)
        = (T : ℝ) * ((∑ ω : Ω, w ω *
            ∑ s : SY, ∑ y : SY, (if bad s y ω then (1 : ℝ) else 0) / (Fintype.card SY : ℝ)) /
            (Fintype.card SY : ℝ)) := by
            simp [nsmul_eq_mul]
      _ = (T : ℝ) * weightedExpectedBadFrac w (Finset.univ : Finset SY) bad := by
            congr 1
            unfold weightedExpectedBadFrac badPairFrac
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [mul_div_assoc]
            congr 1
            simp only [Finset.card_univ, ← Finset.sum_div, div_div]
  exact le_of_le_of_eq hle1 heq

/-- Full public-list extraction and Markov pruning step: combining the `T`-list bad-pair union
bound with an auxiliary failure event `extraFail` of average probability at most `η`, if
`T * weightedExpectedBadFrac + η ≤ δ / 2`, then there exist a fixed list `ℓ : Fin T → SY` and a
retained subset `Y' : Finset SY` with `Fintype.card SY ≤ 2 * Y'.card` such that every `y ∈ Y'`
satisfies both properties except on a set of tapes of weight at most `δ`. -/
theorem exists_public_list_and_pruned_subset
    {T : ℕ} {SY Ω : Type*} [Fintype SY] [Nonempty SY] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (bad : SY → SY → Ω → Prop) [∀ s y ω, Decidable (bad s y ω)]
    (extraFail : (Fin T → SY) → SY → Ω → Prop) [∀ ℓ y ω, Decidable (extraFail ℓ y ω)]
    {η δ : ℝ} (hδ : 0 ≤ δ)
    (hextra : (∑ ℓ : Fin T → SY,
        (∑ y : SY, tapeFailProb w extraFail ℓ y) / (Fintype.card SY : ℝ)) /
      (Fintype.card (Fin T → SY) : ℝ) ≤ η)
    (hbudget : (T : ℝ) * weightedExpectedBadFrac w (Finset.univ : Finset SY) bad + η ≤ δ / 2) :
    ∃ ℓ : Fin T → SY, ∃ Y' : Finset SY,
      Fintype.card SY ≤ 2 * Y'.card ∧
      ∀ y ∈ Y',
        tapeFailProb w (fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω) ℓ y ≤ δ := by
  haveI : Nonempty (Fin T → SY) := ⟨fun _ => Classical.arbitrary SY⟩
  have hSYpos : (0 : ℝ) < (Fintype.card SY : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hLpos : (0 : ℝ) < (Fintype.card (Fin T → SY) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpair := avg_list_anyBad_le (T := T) hw bad
  have hunion :
      (∑ ℓ : Fin T → SY,
          (∑ y ∈ (Finset.univ : Finset SY),
            tapeFailProb w (fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω) ℓ y) /
            ((Finset.univ : Finset SY).card : ℝ)) /
        (Fintype.card (Fin T → SY) : ℝ) ≤ δ / 2 := by
    have hsplit : ∀ ℓ y,
        tapeFailProb w (fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω) ℓ y ≤
          tapeFailProb w (fun ℓ y ω => ∃ i : Fin T, bad (ℓ i) y ω) ℓ y +
            tapeFailProb w extraFail ℓ y := by
      intro ℓ y
      unfold tapeFailProb
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h1 : ∃ i : Fin T, bad (ℓ i) y ω
      · rw [if_pos (Or.inl h1), if_pos h1]
        by_cases h2 : extraFail ℓ y ω
        · rw [if_pos h2]; linarith [hw ω]
        · rw [if_neg h2, add_zero]
      · rw [if_neg h1, zero_add]
        by_cases h2 : extraFail ℓ y ω
        · rw [if_pos (Or.inr h2), if_pos h2]
        · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h2]
    have hle :
        (∑ ℓ : Fin T → SY,
            (∑ y : SY,
              tapeFailProb w (fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω) ℓ y) /
              (Fintype.card SY : ℝ)) /
          (Fintype.card (Fin T → SY) : ℝ) ≤
        (∑ ℓ : Fin T → SY,
            (∑ y : SY, tapeFailProb w (fun ℓ y ω => ∃ i : Fin T, bad (ℓ i) y ω) ℓ y) /
              (Fintype.card SY : ℝ)) /
          (Fintype.card (Fin T → SY) : ℝ) +
        (∑ ℓ : Fin T → SY,
            (∑ y : SY, tapeFailProb w extraFail ℓ y) / (Fintype.card SY : ℝ)) /
          (Fintype.card (Fin T → SY) : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hLpos)
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hsplit ℓ y) (le_of_lt hSYpos)
    rw [Finset.card_univ]
    exact le_trans hle (le_trans (add_le_add hpair hextra) hbudget)
  have hres := exists_list_and_pruned_subset_weighted (L := Fin T → SY)
      (S := (Finset.univ : Finset SY))
      (fail := fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω)
      hw Finset.univ_nonempty hδ hunion
  rcases hres with ⟨ℓ, Y', _, hcard, hbound⟩
  rw [Finset.card_univ] at hcard
  exact ⟨ℓ, Y', hcard, hbound⟩

end CrossGroups
