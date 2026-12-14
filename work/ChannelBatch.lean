import ChannelLayer

/-!
General block-diagonal identity for running many independent attention jobs in
parallel inside a single layer.
-/
noncomputable section
namespace ChannelBatch
open SparseLayer FourierLayer

variable {N : ℕ} {A I J H O : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J] [Fintype H]

private theorem project_lift (x : A × I → ℝ) (a : A) (w : I → ℝ) :
    project x (ChannelMatrix.lift a w) = project (fun k => x (a, k)) w := by
  unfold project ChannelMatrix.lift
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private theorem head_zero (mode : Mode) (R : ℝ) (t : Fin N → ℝ) :
    GenericHead.head mode R t (fun _ => 0) = 0 := by
  cases mode <;> simp [GenericHead.head, FullHead.head, RealHead.head, Grid.q]

def run (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ)
    (X : A → Fin N → I → ℝ) : Fin N → A × O → ℝ :=
  SharedMatrix.layer mode R (H := A × H) (J := A × J)
    (fun h t => if h.1 = t.1 then ChannelMatrix.lift h.1 (Q h.2 t.2) else fun _ => 0)
    (fun h t => if h.1 = t.1 then ChannelMatrix.lift h.1 (K h.2 t.2) else fun _ => 0)
    (fun h o => if h.1 = o.1 then ChannelMatrix.lift h.1 (V h.2 o.2) else fun _ => 0)
    (fun j p => X p.1 j p.2)

theorem realize (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ)
    (X : A → Fin N → I → ℝ) (i : Fin N) (a : A) (o : O) :
    run mode R Q K V X i (a, o) = SharedMatrix.layer mode R Q K V (X a) i o := by
  unfold run SharedMatrix.layer
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun h _ => ?_
    have hs (j : Fin N) :
        (∑ t : A × J,
          project (fun p => X p.1 i p.2)
            (if a = t.1 then ChannelMatrix.lift a (Q h t.2) else fun _ => 0) *
          project (fun p => X p.1 j p.2)
            (if a = t.1 then ChannelMatrix.lift a (K h t.2) else fun _ => 0)) =
        ∑ t : J, project (X a i) (Q h t) * project (X a j) (K h t) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp only [↓reduceIte, project_lift]
      · intro b _ hb
        simp [Ne.symm hb]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    simp only [↓reduceIte, project_lift, hs]
  · intro b _ hb
    refine Finset.sum_eq_zero fun h _ => ?_
    simp [hb, head_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

end ChannelBatch
