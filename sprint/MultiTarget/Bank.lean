import Chain

/-!
A shared list of rank-one matrices on the two perturbation axes. Each output
may take a different linear combination of the same list.
-/
noncomputable section
namespace MultiTarget
open Finset
variable {A B L K J I : Type}

structure Bank (A B L : Type) where
  x : L → A → ℝ
  y : L → B → ℝ

namespace Bank
def append (P : Bank A B L) (Q : Bank A B K) : Bank A B (L ⊕ K) :=
  ⟨Sum.elim P.x Q.x,Sum.elim P.y Q.y⟩

variable [Fintype L] [Fintype K]
def Fits (P : Bank A B L) (f : A → B → ℝ) : Prop :=
  ∃ c : L → ℝ, ∀ a b, f a b = ∑ l, P.x l a * P.y l b * c l

variable {P : Bank A B L} {f g : A → B → ℝ}
theorem fits_zero (P : Bank A B L) : P.Fits (fun _ _ => 0) :=
  ⟨0,by simp⟩

theorem atom (P : Bank A B L) (i : L) :
    P.Fits (fun a b => P.x i a * P.y i b) := by
  classical
  exact ⟨fun l => if i = l then 1 else 0,by intro a b; simp [mul_ite]⟩

theorem Fits.plus (hf : P.Fits f) (hg : P.Fits g) :
    P.Fits (fun a b => f a b + g a b) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨fun l => c l + d l, by intro a b; simp only [hc,hd,mul_add,sum_add_distrib]⟩

theorem Fits.scale (hf : P.Fits f) (z : ℝ) :
    P.Fits (fun a b => z * f a b) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨fun l => z*c l, ?_⟩
  intro a b
  simp only [hc,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem fits_sum [Fintype I] {u : I → A → B → ℝ} (h : ∀ i, P.Fits (u i)) :
    P.Fits (fun a b => ∑ i, u i a b) := by
  unfold Fits at h
  choose c hc using h
  refine ⟨fun l => ∑ i, c i l, ?_⟩
  intro a b
  simp only [hc, mul_sum]
  rw [sum_comm]

theorem Fits.keep (hf : P.Fits f) (Q : Bank A B K) : (P.append Q).Fits f := by
  obtain ⟨c,h⟩ := hf
  refine ⟨Sum.elim c (fun _ => 0), ?_⟩
  intro a b
  rw [h,Fintype.sum_sum_type]
  simp [append]

theorem Fits.extend (hf : P.Fits f) (Q : Bank A B K) : (Q.append P).Fits f := by
  obtain ⟨c,h⟩ := hf
  refine ⟨Sum.elim (fun _ => 0) c, ?_⟩
  intro a b
  rw [h,Fintype.sum_sum_type]
  simp [append]

end Bank

abbrev State (A B J I : Type) := J → I → Probe A B

def Cost (X : State A B J I) (r : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (P : Bank A B L),
    Fintype.card L ≤ r ∧ ∀ j i, P.Fits (X j i).xy

theorem independent (X : State A B J I) (h : ∀ j i a b, (X j i).xy a b = 0) :
    Cost X 0 := by
  let P : Bank A B Empty := ⟨Empty.elim, Empty.elim⟩
  refine ⟨Empty, inferInstance, P, by simp, ?_⟩
  intro j i
  rw [show (X j i).xy = (fun _ _ => 0) from funext (fun a => funext (h j i a))]
  exact P.fits_zero

end MultiTarget
