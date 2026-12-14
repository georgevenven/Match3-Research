import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite algebraic and combinatorial core of `sprint/checkerboard.md` (2)–(3):

1. **Cancellation charging** (`cancellation_charging_sharp`, `cancellation_charging`):
   From partition cancellation `∑ ℓ, a ℓ * b ℓ * u ℓ * v ℓ = 0`, nonnegative masses
   (zero allowed), bounded parities `|u ℓ|, |v ℓ| ≤ 1`, and `passing → bias ≥ 1/2`
   at positive mass `a ℓ * b ℓ > 0`, we prove the sharp bound `S ≤ 10 * ∑ W` (tight on
   two leaves) and hence the paper's bound `S ≤ 25 * ∑ W`.

2. **Factorial deletion** (`factorial_deletion_orders`, `factorial_deletion`,
   `factorial_deletion_proper`):
   Via strong induction on `J.card`, explicitly counting the `Finset` of deletion
   orders `deletionOrders (J \ T)` (with cardinality `(J \ T).card!`), we prove
   `b J ≤ ∑ T ⊆ J, 2^(|J| - |T|) * (|J| - |T|)! * b T * 1_{passes b T}`.

3. **Passing ⇒ bias ≥ 1/2** (`evenOneZero_prob_le_quarter`, `passing_implies_bias`):
   For a nonnegative Boolean-cube weight `g : Finset α → ℝ`, passing the deletion test
   at positive mass forces the conditional probability of even one zero in `T` to be
   at most `1/4`, hence the conditional parity mean on `T` is at least `1/2`.
-/

noncomputable section
open Finset
open scoped Classical

namespace CheckerEnergy

/-! ### Part 1: Cancellation charging (equation (2)) -/

/-- Leaf energy `a b (u^2 + v^2)`. -/
def leafEnergy {ι : Type*} (a b u v : ι → ℝ) (ℓ : ι) : ℝ :=
  a ℓ * b ℓ * (u ℓ ^ 2 + v ℓ ^ 2)

/-- Charged leaf energy `a b (u^2 1_{¬pB} + v^2 1_{¬pA})`. -/
def leafCharge {ι : Type*} (a b u v : ι → ℝ) (pA pB : ι → Prop) (ℓ : ι) : ℝ :=
  a ℓ * b ℓ * ((if pB ℓ then 0 else u ℓ ^ 2) + (if pA ℓ then 0 else v ℓ ^ 2))

lemma leafCharge_nonneg {ι : Type*} (a b u v : ι → ℝ) (pA pB : ι → Prop) {ℓ : ι}
    (ha : 0 ≤ a ℓ) (hb : 0 ≤ b ℓ) :
    0 ≤ leafCharge a b u v pA pB ℓ := by
  unfold leafCharge
  apply mul_nonneg (mul_nonneg ha hb)
  apply add_nonneg <;> split_ifs <;> positivity

/-- Pointwise cancellation-charging inequality at a single leaf, allowing zero mass. -/
lemma leaf_charging_pointwise {a b u v : ℝ} {pA pB : Prop}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hpassA : pA → 0 < a * b → (1 / 2 : ℝ) ≤ u)
    (hpassB : pB → 0 < a * b → (1 / 2 : ℝ) ≤ v) :
    a * b * (u ^ 2 + v ^ 2) ≤
      10 * (a * b * ((if pB then 0 else u ^ 2) + (if pA then 0 else v ^ 2))) +
        (5 / 2) * (a * b * u * v) := by
  have hm : 0 ≤ a * b := mul_nonneg ha hb
  rcases eq_or_lt_of_le hm with h0 | hpos
  · rw [← h0]; simp
  · have hu1 : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
    have hv1 : -1 ≤ v ∧ v ≤ 1 := abs_le.mp hv
    have hcore : u ^ 2 + v ^ 2 ≤
        10 * ((if pB then 0 else u ^ 2) + (if pA then 0 else v ^ 2)) + (5 / 2) * (u * v) := by
      by_cases hpA : pA <;> by_cases hpB : pB
      · have hA : (1 / 2 : ℝ) ≤ u := hpassA hpA hpos
        have hB : (1 / 2 : ℝ) ≤ v := hpassB hpB hpos
        simp only [hpA, hpB, ↓reduceIte, add_zero, mul_zero, zero_add]
        nlinarith [mul_nonneg (show 0 ≤ 2 * u - v by linarith) (show 0 ≤ 2 * v - u by linarith)]
      · have hA : (1 / 2 : ℝ) ≤ u := hpassA hpA hpos
        simp only [hpA, hpB, ↓reduceIte, add_zero]
        nlinarith [mul_nonneg (show 0 ≤ 2 * u + v by linarith) (show 0 ≤ 9 * u - 2 * v by linarith)]
      · have hB : (1 / 2 : ℝ) ≤ v := hpassB hpB hpos
        simp only [hpA, hpB, ↓reduceIte, zero_add]
        nlinarith [mul_nonneg (show 0 ≤ 2 * v + u by linarith) (show 0 ≤ 9 * v - 2 * u by linarith)]
      · simp only [hpA, hpB, ↓reduceIte]
        nlinarith [sq_nonneg (u + v)]
    have hmul := mul_le_mul_of_nonneg_left hcore hm
    linarith

/-- Sharp cancellation-charging inequality over a `Finset`: `S ≤ 10 * ∑ W`. -/
theorem cancellation_charging_sharp {ι : Type*} (s : Finset ι)
    (a b u v : ι → ℝ) (pA pB : ι → Prop)
    (hcancel : ∑ ℓ ∈ s, a ℓ * b ℓ * u ℓ * v ℓ = 0)
    (ha : ∀ ℓ ∈ s, 0 ≤ a ℓ) (hb : ∀ ℓ ∈ s, 0 ≤ b ℓ)
    (hu : ∀ ℓ ∈ s, |u ℓ| ≤ 1) (hv : ∀ ℓ ∈ s, |v ℓ| ≤ 1)
    (hpassA : ∀ ℓ ∈ s, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ)
    (hpassB : ∀ ℓ ∈ s, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) :
    ∑ ℓ ∈ s, leafEnergy a b u v ℓ ≤ 10 * ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ := by
  calc
    ∑ ℓ ∈ s, leafEnergy a b u v ℓ
        ≤ ∑ ℓ ∈ s, (10 * leafCharge a b u v pA pB ℓ + (5 / 2) * (a ℓ * b ℓ * u ℓ * v ℓ)) := by
          refine sum_le_sum fun ℓ hℓ => ?_
          exact leaf_charging_pointwise (ha ℓ hℓ) (hb ℓ hℓ) (hu ℓ hℓ) (hv ℓ hℓ)
            (hpassA ℓ hℓ) (hpassB ℓ hℓ)
    _ = 10 * ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ +
          (5 / 2) * ∑ ℓ ∈ s, a ℓ * b ℓ * u ℓ * v ℓ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 10 * ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ := by
          rw [hcancel, mul_zero, add_zero]

/-- Paper's cancellation-charging inequality over a `Finset`: `S ≤ 25 * ∑ W`. -/
theorem cancellation_charging {ι : Type*} (s : Finset ι)
    (a b u v : ι → ℝ) (pA pB : ι → Prop)
    (hcancel : ∑ ℓ ∈ s, a ℓ * b ℓ * u ℓ * v ℓ = 0)
    (ha : ∀ ℓ ∈ s, 0 ≤ a ℓ) (hb : ∀ ℓ ∈ s, 0 ≤ b ℓ)
    (hu : ∀ ℓ ∈ s, |u ℓ| ≤ 1) (hv : ∀ ℓ ∈ s, |v ℓ| ≤ 1)
    (hpassA : ∀ ℓ ∈ s, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ)
    (hpassB : ∀ ℓ ∈ s, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) :
    ∑ ℓ ∈ s, leafEnergy a b u v ℓ ≤ 25 * ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ := by
  have h10 := cancellation_charging_sharp s a b u v pA pB hcancel ha hb hu hv hpassA hpassB
  have hW : 0 ≤ ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ :=
    sum_nonneg fun ℓ hℓ => leafCharge_nonneg a b u v pA pB (ha ℓ hℓ) (hb ℓ hℓ)
  linarith

/-- Sharp cancellation-charging inequality over a `Fintype`: `S ≤ 10 * ∑ W`. -/
theorem cancellation_charging_sharp_fintype {ι : Type*} [Fintype ι]
    (a b u v : ι → ℝ) (pA pB : ι → Prop)
    (hcancel : ∑ ℓ, a ℓ * b ℓ * u ℓ * v ℓ = 0)
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hu : ∀ ℓ, |u ℓ| ≤ 1) (hv : ∀ ℓ, |v ℓ| ≤ 1)
    (hpassA : ∀ ℓ, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ)
    (hpassB : ∀ ℓ, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) :
    ∑ ℓ, leafEnergy a b u v ℓ ≤ 10 * ∑ ℓ, leafCharge a b u v pA pB ℓ :=
  cancellation_charging_sharp univ a b u v pA pB hcancel
    (fun ℓ _ => ha ℓ) (fun ℓ _ => hb ℓ) (fun ℓ _ => hu ℓ) (fun ℓ _ => hv ℓ)
    (fun ℓ _ => hpassA ℓ) (fun ℓ _ => hpassB ℓ)

/-- Paper's cancellation-charging inequality over a `Fintype`: `S ≤ 25 * ∑ W`. -/
theorem cancellation_charging_fintype {ι : Type*} [Fintype ι]
    (a b u v : ι → ℝ) (pA pB : ι → Prop)
    (hcancel : ∑ ℓ, a ℓ * b ℓ * u ℓ * v ℓ = 0)
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hu : ∀ ℓ, |u ℓ| ≤ 1) (hv : ∀ ℓ, |v ℓ| ≤ 1)
    (hpassA : ∀ ℓ, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ)
    (hpassB : ∀ ℓ, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) :
    ∑ ℓ, leafEnergy a b u v ℓ ≤ 25 * ∑ ℓ, leafCharge a b u v pA pB ℓ :=
  cancellation_charging univ a b u v pA pB hcancel
    (fun ℓ _ => ha ℓ) (fun ℓ _ => hb ℓ) (fun ℓ _ => hu ℓ) (fun ℓ _ => hv ℓ)
    (fun ℓ _ => hpassA ℓ) (fun ℓ _ => hpassB ℓ)

/-- Tightness witness: the constant `10` in `cancellation_charging_sharp` is exact. -/
theorem cancellation_charging_sharp_tight :
    ∃ (a b u v : Bool → ℝ) (pA pB : Bool → Prop),
      (∑ ℓ, a ℓ * b ℓ * u ℓ * v ℓ = 0) ∧
      (∀ ℓ, 0 ≤ a ℓ) ∧ (∀ ℓ, 0 ≤ b ℓ) ∧
      (∀ ℓ, |u ℓ| ≤ 1) ∧ (∀ ℓ, |v ℓ| ≤ 1) ∧
      (∀ ℓ, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ) ∧
      (∀ ℓ, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) ∧
      0 < ∑ ℓ, leafCharge a b u v pA pB ℓ ∧
      ∑ ℓ, leafEnergy a b u v ℓ = 10 * ∑ ℓ, leafCharge a b u v pA pB ℓ := by
  have huniv : (univ : Finset Bool) = {true, false} := by decide
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1 / 2, fun i => if i then 1 else -1,
    fun _ => True, fun i => i = true, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [huniv]; simp
  · intro _; norm_num
  · intro _; norm_num
  · intro _; norm_num
  · intro i; cases i <;> norm_num
  · intro _ _ _; norm_num
  · intro i hi _; subst hi; norm_num
  · rw [huniv]; simp [leafCharge]
  · rw [huniv]; simp [leafEnergy, leafCharge]; norm_num

/-! ### Part 2: Factorial deletion (equation (3)) with explicit deletion orders -/

/-- Deletion-test predicate `D(T)`: `2 * ∑_{i ∈ T} b(T \ {i}) ≤ b(T)`. -/
def passes {α : Type*} [DecidableEq α] (b : Finset α → ℝ) (T : Finset α) : Prop :=
  2 * ∑ i ∈ T, b (T.erase i) ≤ b T

/-- The empty set always passes when `b ∅ ≥ 0`. -/
lemma passes_empty {α : Type*} [DecidableEq α] {b : Finset α → ℝ} (h0 : 0 ≤ b ∅) :
    passes b ∅ := by
  simpa [passes] using h0

/-- The explicit `Finset` of all deletion orders of a finite set `S`:
    sequences deleting elements of `S` one by one until empty. -/
def deletionOrders {α : Type*} [DecidableEq α] (S : Finset α) : Finset (List α) :=
  if S = ∅ then {[]}
  else S.attach.biUnion fun x =>
    (deletionOrders (S.erase x.1)).image (List.cons x.1)
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem x.2

lemma deletionOrders_empty {α : Type*} [DecidableEq α] :
    deletionOrders (∅ : Finset α) = {[]} := by
  rw [deletionOrders]
  simp

lemma deletionOrders_nonempty {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.Nonempty) :
    deletionOrders S = S.biUnion fun i => (deletionOrders (S.erase i)).image (List.cons i) := by
  rw [deletionOrders, if_neg hS.ne_empty]
  ext l
  simp

/-- `deletionOrders S` consists precisely of duplicate-free lists with element set `S`. -/
theorem mem_deletionOrders {α : Type*} [DecidableEq α] {S : Finset α} {l : List α} :
    l ∈ deletionOrders S ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S l with
  | h n ih =>
    by_cases hS : S = ∅
    · subst hS
      rw [deletionOrders_empty, mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨_, hmem⟩
        cases l with
        | nil => rfl
        | cons a tl =>
          exfalso
          have := (hmem a).mp (by simp)
          simp at this
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hS
      rw [deletionOrders_nonempty hne, mem_biUnion]
      constructor
      · rintro ⟨i, hi, hl⟩
        rw [mem_image] at hl
        rcases hl with ⟨tl, htl, rfl⟩
        have hlt : (S.erase i).card < n := by
          rw [← hn]
          exact card_erase_lt_of_mem hi
        obtain ⟨hnodup, hmem⟩ := (ih _ hlt rfl).mp htl
        refine ⟨List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
        · intro hmemi
          have := (hmem i).mp hmemi
          exact (notMem_erase i S) this
        · intro x
          rw [List.mem_cons, hmem x, mem_erase]
          constructor
          · rintro (rfl | ⟨_, hx⟩)
            · exact hi
            · exact hx
          · intro hx
            by_cases hxi : x = i
            · exact Or.inl hxi
            · exact Or.inr ⟨hxi, hx⟩
      · rintro ⟨hnodup, hmem⟩
        cases l with
        | nil =>
          rcases hne with ⟨a, ha⟩
          exfalso
          have := (hmem a).mpr ha
          simp at this
        | cons i tl =>
          have hi : i ∈ S := (hmem i).mp (by simp)
          rw [List.nodup_cons] at hnodup
          refine ⟨i, hi, mem_image.mpr ⟨tl, ?_, rfl⟩⟩
          have hlt : (S.erase i).card < n := by
            rw [← hn]
            exact card_erase_lt_of_mem hi
          apply (ih _ hlt rfl).mpr
          refine ⟨hnodup.2, ?_⟩
          intro x
          rw [mem_erase]
          constructor
          · intro hxtl
            refine ⟨?_, (hmem x).mp (List.mem_cons_of_mem i hxtl)⟩
            rintro rfl
            exact hnodup.1 hxtl
          · rintro ⟨hxi, hxS⟩
            have := (hmem x).mpr hxS
            rw [List.mem_cons] at this
            exact this.resolve_left hxi

/-- Counting deletion orders by first deleted element. -/
lemma card_deletionOrders_eq_sum {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.Nonempty) :
    (deletionOrders S).card = ∑ i ∈ S, (deletionOrders (S.erase i)).card := by
  rw [deletionOrders_nonempty hS, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    exact card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    rw [mem_image] at hl1 hl2
    rcases hl1 with ⟨tl1, _, rfl⟩
    rcases hl2 with ⟨tl2, _, hEq⟩
    exact hij (List.cons.inj hEq).1.symm

/-- The number of deletion orders of `S` is `|S|!`. -/
theorem card_deletionOrders {α : Type*} [DecidableEq α] (S : Finset α) :
    (deletionOrders S).card = S.card.factorial := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hS : S = ∅
    · subst hS
      simp [← hn, deletionOrders_empty]
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hS
      rw [card_deletionOrders_eq_sum hne]
      have hterm : ∀ i ∈ S, (deletionOrders (S.erase i)).card = (S.card - 1).factorial := by
        intro i hi
        have hlt : (S.erase i).card < n := by
          rw [← hn]
          exact card_erase_lt_of_mem hi
        rw [ih _ hlt (S.erase i) rfl, card_erase_of_mem hi]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul,
        Nat.mul_factorial_pred (card_pos.mpr hne).ne', hn]

private lemma powerset_erase_eq_filter {α : Type*} [DecidableEq α] {J : Finset α} {i : α}
    (hi : i ∈ J) :
    (J.erase i).powerset = J.powerset.filter (fun T => i ∈ J \ T) := by
  ext T
  simp only [mem_powerset, mem_filter, mem_sdiff]
  constructor
  · intro hT
    refine ⟨hT.trans (erase_subset i J), hi, ?_⟩
    intro hiT
    exact notMem_erase i J (hT hiT)
  · rintro ⟨hTJ, _, hiT⟩ x hx
    exact mem_erase.mpr ⟨fun h => hiT (h ▸ hx), hTJ hx⟩

private lemma erase_sdiff_eq_sdiff_erase {α : Type*} [DecidableEq α] (J T : Finset α) (i : α) :
    (J.erase i) \ T = (J \ T).erase i := by
  ext x
  simp only [mem_sdiff, mem_erase]
  tauto

/-- Factorial deletion inequality proved via strong induction, counting deletion orders explicitly. -/
theorem factorial_deletion_orders {α : Type*} [DecidableEq α] (b : Finset α → ℝ) (J : Finset α)
    (hb : ∀ T ⊆ J, 0 ≤ b T) :
    b J ≤ ∑ T ∈ J.powerset,
      (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) *
        (if passes b T then b T else 0) := by
  induction hn : J.card using Nat.strong_induction_on generalizing J with
  | h n ih =>
    let f : Finset α → ℝ := fun T => if passes b T then b T else 0
    have hf_nonneg : ∀ T ⊆ J, 0 ≤ f T := by
      intro T hT
      dsimp only [f]
      split_ifs
      · exact hb T hT
      · exact le_rfl
    change b J ≤ ∑ T ∈ J.powerset,
      (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) * f T
    by_cases hpass : passes b J
    · have hself : b J =
          (2 : ℝ) ^ (J \ J).card * ((deletionOrders (J \ J)).card : ℝ) * f J := by
        simp [f, hpass, deletionOrders_empty]
      rw [hself]
      refine single_le_sum (f := fun T =>
        (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) * f T) ?_
        (mem_powerset.mpr Subset.rfl)
      intro T hT
      have hTJ : T ⊆ J := mem_powerset.mp hT
      exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (hf_nonneg T hTJ)
    · have hbJ : b J ≤ 2 * ∑ i ∈ J, b (J.erase i) := by
        unfold passes at hpass
        linarith
      have hstep :
          2 * ∑ i ∈ J, b (J.erase i) ≤
            2 * ∑ i ∈ J, ∑ T ∈ (J.erase i).powerset,
              (2 : ℝ) ^ ((J.erase i) \ T).card *
                ((deletionOrders ((J.erase i) \ T)).card : ℝ) * f T := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
        have hlt : (J.erase i).card < n := by
          rw [← hn]
          exact card_erase_lt_of_mem hi
        exact ih _ hlt (J.erase i) (fun T hT => hb T (hT.trans (erase_subset i J))) rfl
      have hrearr :
          2 * ∑ i ∈ J, ∑ T ∈ (J.erase i).powerset,
            (2 : ℝ) ^ ((J.erase i) \ T).card *
              ((deletionOrders ((J.erase i) \ T)).card : ℝ) * f T =
          ∑ T ∈ J.powerset, ∑ i ∈ J \ T,
            (2 : ℝ) ^ (J \ T).card *
              ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T := by
        rw [mul_sum]
        have hinner :
            ∀ i ∈ J,
              2 * ∑ T ∈ (J.erase i).powerset,
                (2 : ℝ) ^ ((J.erase i) \ T).card *
                  ((deletionOrders ((J.erase i) \ T)).card : ℝ) * f T =
              ∑ T ∈ J.powerset,
                if i ∈ J \ T then
                  (2 : ℝ) ^ (J \ T).card *
                    ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T
                else 0 := by
          intro i hi
          rw [powerset_erase_eq_filter hi, mul_sum, sum_filter]
          refine sum_congr rfl fun T _ => ?_
          split_ifs with hiJT
          · rw [erase_sdiff_eq_sdiff_erase]
            have hpow : (2 : ℝ) * (2 : ℝ) ^ ((J \ T).erase i).card = (2 : ℝ) ^ (J \ T).card := by
              rw [← pow_succ', card_erase_add_one hiJT]
            calc
              2 * ((2 : ℝ) ^ ((J \ T).erase i).card *
                    ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T)
                  = (2 * (2 : ℝ) ^ ((J \ T).erase i).card) *
                      ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T := by ring
              _ = (2 : ℝ) ^ (J \ T).card *
                    ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T := by rw [hpow]
          · ring
        rw [sum_congr rfl hinner, sum_comm]
        refine sum_congr rfl fun T hT => ?_
        have hfilt : J.filter (fun i => i ∈ J \ T) = J \ T := by
          ext i
          simp only [mem_filter, mem_sdiff]
          tauto
        rw [← sum_filter, hfilt]
      calc
        b J ≤ 2 * ∑ i ∈ J, b (J.erase i) := hbJ
        _ ≤ 2 * ∑ i ∈ J, ∑ T ∈ (J.erase i).powerset,
              (2 : ℝ) ^ ((J.erase i) \ T).card *
                ((deletionOrders ((J.erase i) \ T)).card : ℝ) * f T := hstep
        _ = ∑ T ∈ J.powerset, ∑ i ∈ J \ T,
              (2 : ℝ) ^ (J \ T).card *
                ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T := hrearr
        _ ≤ ∑ T ∈ J.powerset,
              (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) * f T := by
          refine sum_le_sum fun T hT => ?_
          by_cases hne : (J \ T).Nonempty
          · apply le_of_eq
            have hsum_cast :
                ∑ i ∈ J \ T, ((deletionOrders ((J \ T).erase i)).card : ℝ) =
                  ((deletionOrders (J \ T)).card : ℝ) := by
              rw [← Nat.cast_sum, card_deletionOrders_eq_sum hne]
            calc
              ∑ i ∈ J \ T,
                  (2 : ℝ) ^ (J \ T).card *
                    ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T
                  = (2 : ℝ) ^ (J \ T).card *
                      (∑ i ∈ J \ T, ((deletionOrders ((J \ T).erase i)).card : ℝ)) * f T := by
                    rw [mul_sum, sum_mul]
              _ = (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) * f T := by
                    rw [hsum_cast]
          · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
            exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
              (hf_nonneg T (mem_powerset.mp hT))

/-- Factorial deletion inequality (equation (3)) over `J.powerset`. -/
theorem factorial_deletion {α : Type*} [DecidableEq α] (b : Finset α → ℝ) (J : Finset α)
    (hb : ∀ T ⊆ J, 0 ≤ b T) :
    b J ≤ ∑ T ∈ J.powerset,
      (2 : ℝ) ^ (J.card - T.card) * ((J.card - T.card).factorial : ℝ) *
        (if passes b T then b T else 0) := by
  have h := factorial_deletion_orders b J hb
  refine h.trans_eq (sum_congr rfl fun T hT => ?_)
  have hTJ : T ⊆ J := mem_powerset.mp hT
  rw [card_deletionOrders, card_sdiff, inter_eq_left.mpr hTJ]

private lemma powerset_eq_insert_ssubsets {α : Type*} [DecidableEq α] (J : Finset α) :
    J.powerset = insert J J.ssubsets := by
  ext T
  simp only [mem_powerset, mem_insert, mem_ssubsets, Finset.ssubset_iff_subset_ne]
  constructor
  · intro hTJ
    by_cases hEq : T = J
    · exact Or.inl hEq
    · exact Or.inr ⟨hTJ, hEq⟩
  · rintro (rfl | ⟨hTJ, _⟩)
    · exact Subset.rfl
    · exact hTJ

/-- When `J` fails `passes b J`, only proper subsets `T ∈ J.ssubsets` contribute in (3). -/
theorem factorial_deletion_proper {α : Type*} [DecidableEq α] (b : Finset α → ℝ) (J : Finset α)
    (hb : ∀ T ⊆ J, 0 ≤ b T) (hfail : ¬ passes b J) :
    b J ≤ ∑ T ∈ J.ssubsets,
      (2 : ℝ) ^ (J.card - T.card) * ((J.card - T.card).factorial : ℝ) *
        (if passes b T then b T else 0) := by
  have h := factorial_deletion b J hb
  rw [powerset_eq_insert_ssubsets, sum_insert (by rw [mem_ssubsets]; exact ssubset_irrefl J)] at h
  simpa [hfail] using h

/-! ### Part 3: Passing ⇒ bias ≥ 1/2 from the even-one-zero bound -/

/-- Mass `b_T = 2^{-|T|} ∑_{S ⊆ T} g(S)` where `S ⊆ T` is the set of 1-bits inside `T`
    (with bits outside `T` fixed to 0). -/
def subsetMass {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ T.card * ∑ S ∈ T.powerset, g S

/-- Mass of assignments on `T` with at least one zero bit (`S ⊂ T`). -/
def evenOneZeroMass {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ T.card * ∑ S ∈ T.ssubsets, g S

/-- Parity character `∏_{i ∈ T} (2 y_i - 1)` for 1-bit support `S`. -/
def parity {α : Type*} [DecidableEq α] (T S : Finset α) : ℝ :=
  ∏ i ∈ T, if i ∈ S then (1 : ℝ) else -1

/-- Signed parity mass `2^{-|T|} ∑_{S ⊆ T} χ_T(S) g(S)`. -/
def parityMass {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ T.card * ∑ S ∈ T.powerset, parity T S * g S

/-- Conditional parity mean on `T` (defined as `0` on a null set `b_T = 0`). -/
def condParityMean {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  if subsetMass g T = 0 then 0 else parityMass g T / subsetMass g T

lemma subsetMass_nonneg {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S) :
    0 ≤ subsetMass g T := by
  unfold subsetMass
  exact mul_nonneg (by positivity) (sum_nonneg fun S hS => hg S (mem_powerset.mp hS))

lemma parity_self {α : Type*} [DecidableEq α] (T : Finset α) :
    parity T T = 1 := by
  unfold parity
  exact prod_eq_one fun i hi => by simp [hi]

lemma abs_parity {α : Type*} [DecidableEq α] (T S : Finset α) :
    |parity T S| = 1 := by
  unfold parity
  induction T using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, abs_mul, ih, mul_one]
    split_ifs <;> norm_num

lemma neg_one_le_parity {α : Type*} [DecidableEq α] (T S : Finset α) :
    -1 ≤ parity T S :=
  (abs_le.mp (le_of_eq (abs_parity T S))).1

lemma abs_condParityMean_le_one {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S) :
    |condParityMean g T| ≤ 1 := by
  unfold condParityMean
  split_ifs with h0
  · norm_num
  · have hpos : 0 < subsetMass g T :=
      lt_of_le_of_ne (subsetMass_nonneg g T hg) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    unfold parityMass subsetMass
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |∑ S ∈ T.powerset, parity T S * g S|
          ≤ ∑ S ∈ T.powerset, |parity T S * g S| := abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ T.powerset, g S := by
          refine sum_congr rfl fun S hS => ?_
          rw [abs_mul, abs_parity, one_mul, abs_of_nonneg (hg S (mem_powerset.mp hS))]

/-- Union bound: the mass of having even one zero in `T` is at most `(∑_{i ∈ T} b_{T \ {i}}) / 2`. -/
theorem evenOneZeroMass_le_half_sum_erase {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α) (hg : ∀ S ⊆ T, 0 ≤ g S) :
    evenOneZeroMass g T ≤ (∑ i ∈ T, subsetMass g (T.erase i)) / 2 := by
  have hrhs :
      (∑ i ∈ T, subsetMass g (T.erase i)) / 2 =
        (2 : ℝ)⁻¹ ^ T.card * ∑ i ∈ T, ∑ S ∈ (T.erase i).powerset, g S := by
    rw [div_eq_mul_inv, mul_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold subsetMass
    rw [← mul_assoc, ← pow_succ', card_erase_add_one hi]
  rw [hrhs]
  unfold evenOneZeroMass
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfilt :
      ∀ i ∈ T,
        ∑ S ∈ (T.erase i).powerset, g S =
          ∑ S ∈ T.ssubsets, if i ∉ S then g S else 0 := by
    intro i hi
    have hset : (T.erase i).powerset = T.ssubsets.filter (fun S => i ∉ S) := by
      ext S
      simp only [mem_powerset, mem_filter, mem_ssubsets, ssubset_iff_subset_ne]
      constructor
      · intro hS
        have hST : S ⊆ T := hS.trans (erase_subset i T)
        have hiS : i ∉ S := fun h => notMem_erase i T (hS h)
        exact ⟨⟨hST, fun hEq => hiS (hEq ▸ hi)⟩, hiS⟩
      · rintro ⟨⟨hST, _⟩, hiS⟩ x hx
        exact mem_erase.mpr ⟨fun h => hiS (h ▸ hx), hST hx⟩
    rw [hset, sum_filter]
  rw [sum_congr rfl hfilt, sum_comm]
  refine sum_le_sum fun S hS => ?_
  have hSsub : S ⊂ T := mem_ssubsets.mp hS
  have hne : (T \ S).Nonempty := by
    rw [sdiff_nonempty]
    exact fun hTS => hSsub.2 hTS
  have hsum : (∑ i ∈ T, if i ∉ S then g S else 0) = ((T \ S).card : ℝ) * g S := by
    rw [← sum_filter]
    have hTf : T.filter (fun i => i ∉ S) = T \ S := by
      ext i; simp [mem_sdiff]
    rw [hTf, sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard : (1 : ℝ) ≤ ((T \ S).card : ℝ) := by
    exact_mod_cast (card_pos.mpr hne)
  have hgS : 0 ≤ g S := hg S hSsub.1
  nlinarith

/-- Passing `D(T)` at positive mass forces the conditional probability of even one zero in `T`
    to be at most `1 / 4`. -/
theorem evenOneZero_prob_le_quarter {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S)
    (hpass : passes (subsetMass g) T)
    (hpos : 0 < subsetMass g T) :
    evenOneZeroMass g T / subsetMass g T ≤ 1 / 4 := by
  have h1 := evenOneZeroMass_le_half_sum_erase g T hg
  unfold passes at hpass
  have h2 : evenOneZeroMass g T ≤ subsetMass g T / 4 := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- Conditional parity mean lower bound in terms of the even-one-zero conditional probability:
    `v_T ≥ 1 - 2 * Pr[even one zero in T]`. -/
theorem condParityMean_ge_one_sub_two_zeroProb {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S)
    (hpos : 0 < subsetMass g T) :
    1 - 2 * (evenOneZeroMass g T / subsetMass g T) ≤ condParityMean g T := by
  have hne : subsetMass g T ≠ 0 := ne_of_gt hpos
  unfold condParityMean
  rw [if_neg hne]
  have hnotmem : T ∉ T.ssubsets := by
    rw [mem_ssubsets]
    exact ssubset_irrefl T
  have hsub : subsetMass g T = (2 : ℝ)⁻¹ ^ T.card * g T + evenOneZeroMass g T := by
    unfold subsetMass evenOneZeroMass
    rw [powerset_eq_insert_ssubsets, sum_insert hnotmem, mul_add]
  have hpar :
      (2 : ℝ)⁻¹ ^ T.card * g T - evenOneZeroMass g T ≤ parityMass g T := by
    unfold parityMass evenOneZeroMass
    rw [powerset_eq_insert_ssubsets, sum_insert hnotmem, parity_self, one_mul,
      mul_add, sub_eq_add_neg, ← mul_neg]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    rw [← sum_neg_distrib]
    refine sum_le_sum fun S hS => ?_
    have hST : S ⊆ T := (mem_ssubsets.mp hS).1
    have hgS : 0 ≤ g S := hg S hST
    have hp : -1 ≤ parity T S := neg_one_le_parity T S
    nlinarith
  have hmass : subsetMass g T - 2 * evenOneZeroMass g T ≤ parityMass g T := by linarith
  rw [le_div_iff₀ hpos]
  have hmul : (1 - 2 * (evenOneZeroMass g T / subsetMass g T)) * subsetMass g T =
      subsetMass g T - 2 * evenOneZeroMass g T := by
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hne]
  linarith

/-- Passing `D(T)` at positive mass implies conditional parity bias at least `1 / 2`. -/
theorem passing_implies_bias {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S)
    (hpass : passes (subsetMass g) T)
    (hpos : 0 < subsetMass g T) :
    (1 / 2 : ℝ) ≤ condParityMean g T := by
  have hq := evenOneZero_prob_le_quarter g T hg hpass hpos
  have hb := condParityMean_ge_one_sub_two_zeroProb g T hg hpos
  linarith

end CheckerEnergy
