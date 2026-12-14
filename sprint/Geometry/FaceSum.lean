import Fiber
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum

/-!
An elimination argument for weights on the support of the subset relation.
This file concerns one slice of the Boolean lattice. The first step is
a linear dependence on the slice. The second is inclusion-exclusion on
a single fiber. Both work in arbitrary characteristic.
-/
noncomputable section
namespace MatchPrice.Face
open Finset Module
open scoped Classical
variable {F V E X : Type} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {m r : ℕ}

/-- All subsets of A of cardinality less than k. -/
def small (A : Finset E) (k : ℕ) := A.powerset.filter (fun T => #T < k)

lemma small_mem {A T : Finset E} {k : ℕ} :
    T ∈ small A k ↔ T ⊆ A ∧ #T < k := by simp [small]

lemma small_card (A : Finset E) {k : ℕ} (hk : k ≤ #A + 1) :
    #(small A k) = ∑ i ∈ range k, (#A).choose i := by
  rw [small, card_filter, sum_powerset_apply_card (fun i => if i < k then (1:ℕ) else 0)]
  symm
  trans ∑ i ∈ range k, (#A).choose i • (if i < k then (1:ℕ) else 0)
  · exact sum_congr rfl fun _ h => by simp [mem_range.mp h]
  · exact sum_subset (range_mono hk) (fun _ _ hi => by simp [mem_range.not.mp hi])

/-- The row type of the constant-weight restriction. -/
abbrev Slice (A : Finset E) (m : ℕ) := ↥(A.powersetCard m)

lemma slice_card {A : Finset E} (x : Slice A m) : #x.val = m :=
  (mem_powersetCard.mp x.property).2

lemma slice_sub {A : Finset E} (x : Slice A m) : x.val ⊆ A :=
  (mem_powersetCard.mp x.property).1

variable [DecidableEq E]

def upper [Fintype X] (s : X → Finset E) (f : X → V) (T : Finset E) : V :=
  ∑ x, if T ⊆ s x then f x else 0

/-- There is a nonzero dependency on the rows that cancels every small
upper sum, simultaneously in all vector coordinates. -/
theorem cancelling {A : Finset E} {k : ℕ} (u : Slice A m → V)
    (hr : finrank F V ≤ r) (hcount : #(small A k) * r < (#A).choose m) :
    ∃ (c : Slice A m → F) (S : Slice A m), c S ≠ 0 ∧
      ∀ T ∈ small A k, upper Subtype.val (fun x => c x • u x) T = 0 := by
  let L : Slice A m → ↥(small A k) → V := fun x T => if T.val ⊆ x.val then u x else 0
  have hdep : ¬LinearIndependent F L := by
    intro hl
    have h := hl.fintype_card_le_finrank
    rw [Module.finrank_pi_fintype, sum_const, smul_eq_mul, card_univ,
      Fintype.card_coe, Fintype.card_coe, card_powersetCard] at h
    exact not_le.mpr hcount (h.trans (Nat.mul_le_mul_left _ hr))
  obtain ⟨c,hc,S,hs⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c,S,hs,?_⟩
  intro T hT
  have hh := congrFun hc (⟨T,hT⟩ : ↥(small A k))
  simpa only [upper,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,L,smul_ite,smul_zero] using hh

variable [Fintype X]

lemma upper_slice {A : Finset E} (f : Slice A m → V) (S : Slice A m) :
    upper Subtype.val f S.val = f S := by
  unfold upper
  rw [sum_eq_single S]
  · simp
  · intro x _ hx
    refine ite_eq_right fun e => hx (Subtype.ext ?_)
    exact (eq_of_subset_of_card_le e (by rw [slice_card,slice_card])).symm
  · simp

/-- Inclusion-exclusion for an exact assignment B on B ∪ D. -/
lemma strip (s : X → Finset E) (f : X → F) (B D : Finset E) :
    (∑ x, if B ⊆ s x ∧ Disjoint D (s x) then f x else 0) =
      ∑ T ∈ D.powerset, (-1:F)^#T * upper s f (B ∪ T) := by
  have he (x : X) : (∑ T ∈ D.powerset, (-1:F)^#T *
      (if B ∪ T ⊆ s x then f x else 0)) =
      if B ⊆ s x ∧ Disjoint D (s x) then f x else 0 := by
    by_cases hb : B ⊆ s x
    · have hh : (∑ T ∈ D.powerset, (-1:F)^#T *
          (if B ∪ T ⊆ s x then f x else 0)) =
        ∑ T ∈ (D ∩ s x).powerset, (-1:F)^#T * f x := by
        rw [show (D ∩ s x).powerset = D.powerset.filter (fun T => T ⊆ s x) by
              ext T; simp [subset_inter_iff], sum_filter]
        exact sum_congr rfl fun T _ => by simp [union_subset_iff,hb,mul_ite]
      rw [hh, ← sum_mul]
      by_cases hd : Disjoint D (s x)
      · simp [hb,hd,disjoint_iff_inter_eq_empty.mp hd]
      · have hn := sum_powerset_neg_one_pow_card_of_nonempty
          (nonempty_iff_ne_empty.mpr (disjoint_iff_inter_eq_empty.not.mp hd))
        have hz := congrArg (Int.castRingHom F) hn
        simp only [map_sum,map_pow,map_neg,map_one,map_zero] at hz
        simp [hb,hd,hz]
    · simp [union_subset_iff,hb]
  simp only [upper,Finset.mul_sum]
  rw [sum_comm (s := D.powerset)]
  exact sum_congr rfl fun x _ => (he x).symm

/-- A minimal surviving upper sum determines every subassignment on its
coordinates. This identity uses no division and includes characteristic two. -/
theorem exact_slice (s : X → Finset E) (f : X → F) (A y z : Finset E)
    (hy : y ⊆ A) (hm : ∀ T ⊂ A, y ⊆ T → upper s f T = 0) :
    (∑ x, if s x ∩ A = z ∩ A then bit F (y ⊆ s x) * f x else 0) =
      (-1:F)^#(A \ z) * upper s f A * bit F (y ⊆ z) := by
  have he (x : X) : s x ∩ A = z ∩ A ↔ z ∩ A ⊆ s x ∧ Disjoint (A \ z) (s x) := by
    simp only [Finset.disjoint_left]
    constructor
    · intro e
      refine ⟨by rw [← e]; exact inter_subset_left, ?_⟩
      intro i hi hi'
      exact (mem_sdiff.mp hi).2 (mem_inter.mp
        (e ▸ mem_inter.mpr ⟨hi',(mem_sdiff.mp hi).1⟩ : i ∈ z ∩ A)).1
    · rintro ⟨h,h'⟩
      ext i
      simp only [mem_inter]
      exact ⟨fun e => ⟨by
        by_contra h0
        exact h' (mem_sdiff.mpr ⟨e.2,h0⟩) e.1, e.2⟩,
        fun e => ⟨h (mem_inter.mpr e),e.2⟩⟩
  have heq (x : X) (hx : s x ∩ A = z ∩ A) : y ⊆ s x ↔ y ⊆ z := by
    rw [show y ⊆ s x ↔ y ⊆ s x ∩ A by simp [subset_inter_iff,hy],hx]
    simp [subset_inter_iff,hy]
  by_cases hz : y ⊆ z
  · rw [bit_true _ hz,mul_one]
    trans ∑ x, if z ∩ A ⊆ s x ∧ Disjoint (A \ z) (s x) then f x else 0
    · apply sum_congr rfl
      intro x _
      simp only [← he x]
      split_ifs with h
      · rw [bit_true _ ((heq x h).mpr hz),one_mul]
      · rfl
    rw [strip, sum_eq_single (A \ z)]
    · rw [show z ∩ A ∪ (A \ z) = A by ext; simp; tauto]
    · intro T hT hne
      have ht := mem_powerset.mp hT
      rw [hm (z ∩ A ∪ T) ?_ (fun _ hi => mem_union.mpr (Or.inl (mem_inter.mpr ⟨hz hi,hy hi⟩))),mul_zero]
      refine ⟨union_subset inter_subset_right (ht.trans sdiff_subset), ?_⟩
      intro ha
      apply hne
      exact Subset.antisymm ht fun i hi =>
        (mem_union.mp (ha (mem_sdiff.mp hi).1)).resolve_left
          (fun e => (mem_sdiff.mp hi).2 (mem_inter.mp e).1)
    · simp
  · rw [show bit F (y ⊆ z) = 0 by simp [bit,hz],mul_zero]
    refine sum_eq_zero fun x _ => ?_
    split_ifs with h
    · simp [bit, (heq x h).not.mpr hz]
    · rfl

end MatchPrice.Face
