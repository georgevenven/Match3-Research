import FiberCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
Summing over short lattice displacements. A fiber with shortest step d
has size at most 2m/d. At most 6d distinct colors can have such a step.
All longer-step fibers have bounded cardinality.
-/
noncomputable section
namespace MultiTarget.FiberCount.Lines
open Finset
open scoped Classical
variable {m : ℕ} {f : Box m → ℝ}
variable (A : Lines f)

def charge (x : ℝ) (i : ℕ) := if A.step x (i+1) then 2*m / (i+1) else 0

theorem per_color (x : ℝ) :
    (univ.filter fun p => f p = x).card ≤ 25 + ∑ i ∈ range (m/24), A.charge x i := by
  by_cases h : ∃ i, A.step x (i+1)
  · let i := Nat.find h
    have hi : A.step x (i+1) := Nat.find_spec h
    have hs : ∀ j < i+1, 0 < j → ¬A.step x j := by
      intro j hj hj' hs
      have hm : i ≤ j-1 := Nat.find_min' h (by rwa [Nat.sub_add_cancel hj'])
      omega
    have hp := A.project_pack x (i+1) hs
    by_cases hs' : i < m / 24
    · have hb : (univ.filter fun p => f p = x).card ≤ 2*m / (i+1) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (hp.trans (by omega))
      have he : A.charge x i = 2*m / (i+1) := ite_eq_left hi
      have hsum := single_le_sum (f := A.charge x) (s := range (m/24))
        (fun j _ => Nat.zero_le _) (mem_range.mpr hs')
      rw [he] at hsum
      exact (hb.trans hsum).trans (Nat.le_add_left _ _)
    · apply le_trans _ (Nat.le_add_right _ _)
      exact Nat.le_of_mul_le_mul_right (hp.trans (by omega)) (by omega)
  · have hp := A.project_pack x (m+1) (by
      intro j _ hj hh; exact h ⟨j-1,by rwa [Nat.sub_add_cancel hj]⟩)
    apply le_trans _ (Nat.le_add_right _ _)
    exact Nat.le_of_mul_le_mul_right (hp.trans (by omega)) (by omega)

theorem per_step (V : Finset ℝ) (i : ℕ) : ∑ x ∈ V, A.charge x i ≤ 12*m := by
  simp only [charge,← sum_filter,sum_const,smul_eq_mul]
  apply le_trans (Nat.mul_le_mul_right (2*m/(i+1)) (A.count_steps V (d := i+1) (by omega)))
  calc
    _ = 6 * (2*m/(i+1) * (i+1)) := by ring
    _ ≤ 6 * (2*m) := Nat.mul_le_mul_left 6 (Nat.div_mul_le_self _ _)
    _ = _ := by ring

include A in
theorem colors (V : Finset ℝ) (hall : ∀ p, f p ∈ V) :
    m^2 ≤ 50 * V.card := by
  have h₀ : m^2 = ∑ x ∈ V, (univ.filter fun p => f p = x).card := by
    have he := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := V) (fun p _ => hall p)
    simpa only [Box,card_univ,Fintype.card_prod,Fintype.card_fin,sq] using he
  have h₁ := sum_le_sum (s := V) (fun x _ => A.per_color x)
  rw [← h₀,sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at h₁
  have h₂ := sum_le_sum (s := range (m/24)) (fun i _ => A.per_step V i)
  rw [sum_const,smul_eq_mul,card_range] at h₂
  have h₃ := Nat.mul_le_mul_right m (Nat.div_mul_le_self m 24)
  have h₄ := h₁.trans (Nat.add_le_add_left h₂ _)
  nlinarith only [h₄,h₃]

end MultiTarget.FiberCount.Lines
#print axioms MultiTarget.FiberCount.Lines.colors
