import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Delete forbidden off-diagonal triples at the cost of a sparse graph.
A minimum-closed-degree induction gives the finite independence estimate
directly. Neither a probability space nor a choice of random real is needed.
-/
namespace Arithmetic.CubePacking
open Finset
variable {I : Type*} [DecidableEq I]

def near (E : Finset (I × I)) (i j : I) : Prop :=
  i = j ∨ (i,j) ∈ E ∨ (j,i) ∈ E

instance (E : Finset (I × I)) : DecidableRel (near E) :=
  fun i j => by unfold near; infer_instance

def hood (E : Finset (I × I)) (S : Finset I) (i : I) := S.filter (near E i)

def weight (E : Finset (I × I)) (S : Finset I) :=
  ∑ i ∈ S, (hood E S i).card

theorem hood_mono {S T : Finset I} (E : Finset (I × I)) (h : T ⊆ S) (i : I) :
    hood E T i ⊆ hood E S i :=
  filter_subset_filter _ h

theorem weight_le (E : Finset (I × I)) (S : Finset I) :
    weight E S ≤ S.card + 2*E.card := by
  have h (i : I) : (hood E S i).card ≤ 1 +
      (E.filter (fun e => e.1 = i)).card + (E.filter (fun e => e.2 = i)).card := by
    let A := (E.filter (fun e => e.1 = i)).image Prod.snd
    let B := (E.filter (fun e => e.2 = i)).image Prod.fst
    have hi : hood E S i ⊆ ({i} ∪ A) ∪ B := by
      intro j hj
      obtain h'|h'|h' := (mem_filter.mp hj).2
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h'.symm))
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨(i,j),mem_filter.mpr ⟨h',rfl⟩,rfl⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨h',rfl⟩,rfl⟩)
    apply (card_le_card hi).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ card_image_le
    apply (card_union_le _ _).trans
    rw [card_singleton]
    exact Nat.add_le_add_left card_image_le _
  unfold weight
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter]
  have ha := card_filter_le E (fun e => e.1 ∈ S)
  have hb := card_filter_le E (fun e => e.2 ∈ S)
  omega

/-- The induction uses (D - v u)² ≥ 0 with D the closed-degree sum. -/
private theorem step {v u d w k : ℕ}
    (hd : w + u^2 ≤ d) (hi : v^2 ≤ k*w) :
    (u+v)^2 ≤ (k+1)*d := by
  have hu : u^2 ≤ d := by omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hu
  rw [hz] at hd ⊢
  have ha : v^2 ≤ k*z := hi.trans (Nat.mul_le_mul_left _ (by omega))
  by_cases he : z = 0
  · rw [he,mul_zero] at ha
    have hv : v = 0 := by nlinarith
    rw [he,hv,add_zero,add_zero]
    nlinarith
  · have hb : 2*(u*v)*z ≤ (u*v)^2 + z^2 := two_mul_le_add_sq _ _
    have hc : (u+v)^2 * z ≤ (k+1)*(u^2+z)*z := by
      nlinarith only [hb, Nat.mul_le_mul_left (u^2+z) ha]
    exact Nat.le_of_mul_le_mul_right hc (Nat.pos_of_ne_zero he)

theorem packing (E : Finset (I × I)) (S : Finset I) :
    ∃ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, near E i j → i = j) ∧
      S.card^2 ≤ T.card * weight E S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => (hood E S j).card) hs
      let U := hood E S i
      let R := S \ U
      have hiu : i ∈ U := mem_filter.mpr ⟨hi,Or.inl rfl⟩
      have hir : i ∉ R := fun h => (mem_sdiff.mp h).2 hiu
      have hsub : R ⊆ S := sdiff_subset
      have hu : U ⊆ S := filter_subset _ _
      obtain ⟨T,ht,hind,hbound⟩ := ih R ⟨hsub,fun h => hir (h hi)⟩
      refine ⟨insert i T, insert_subset hi (ht.trans hsub), ?_, ?_⟩
      · have hj (j : I) (h : j ∈ T) : ¬near E i j := fun n =>
          (mem_sdiff.mp (ht h)).2 (mem_filter.mpr ⟨hsub (ht h),n⟩)
        intro u hu0 v hv0 hn
        rcases mem_insert.mp hu0 with hux|hu'
        · rcases mem_insert.mp hv0 with hvx|hv'
          · exact hux.trans hvx.symm
          · exact (hj _ hv' (hux ▸ hn)).elim
        · rcases mem_insert.mp hv0 with hvx|hv'
          · rw [hvx] at hn
            apply (hj _ hu' _).elim
            rcases hn with h|h|h
            · exact .inl h.symm
            · exact .inr (.inr h)
            · exact .inr (.inl h)
          · exact hind _ hu' _ hv' hn
      · have hd : weight E R + U.card^2 ≤ weight E S := by
          unfold weight
          conv_rhs => rw [← sum_sdiff hu]
          apply Nat.add_le_add
          · exact sum_le_sum (fun j _ => card_le_card (hood_mono E hsub j))
          · have hh := sum_le_sum (s := U) (fun j hj => hmin j (hu hj))
            simpa [U, pow_two] using hh
        have hS : U.card + R.card = S.card := by
          rw [show R = S \ U from rfl, card_sdiff_of_subset hu]
          have := card_le_card hu
          omega
        rw [card_insert_of_notMem (fun h => hir (ht h))]
        simpa only [hS] using step hd hbound
    · exact ⟨∅,empty_subset _,by simp, by simp [not_nonempty_iff_eq_empty.mp hs]⟩

#print axioms Arithmetic.CubePacking.weight_le
#print axioms Arithmetic.CubePacking.packing
end Arithmetic.CubePacking
