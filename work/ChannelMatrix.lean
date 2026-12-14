import SharedMatrix

noncomputable section
namespace ChannelMatrix
open SparseLayer FourierLayer

variable {N : ℕ} {A I J H O : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J] [Fintype H]

def lift (a : A) (w : I → ℝ) : A × I → ℝ :=
  fun p => if p.1 = a then w p.2 else 0

private theorem project_lift (x : A × I → ℝ) (a : A) (w : I → ℝ) :
    project x (lift a w) = project (fun k => x (a, k)) w := by
  unfold project lift
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

def run (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ)
    (a0 : A) (X : A → Fin N → I → ℝ) : Fin N → A × O → ℝ :=
  SharedMatrix.layer mode R
    (fun h t => lift a0 (Q h t))
    (fun h t => lift a0 (K h t))
    (fun h o => lift o.1 (V h o.2))
    (fun j p => X p.1 j p.2)

theorem realize (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ)
    (a0 : A) (X : A → Fin N → I → ℝ)
    (hs : ∀ a i j h,
      (∑ t, project (X a0 i) (Q h t) * project (X a0 j) (K h t)) =
      ∑ t, project (X a i) (Q h t) * project (X a j) (K h t))
    (i : Fin N) (a : A) (o : O) :
    run mode R Q K V a0 X i (a, o) = SharedMatrix.layer mode R Q K V (X a) i o := by
  unfold run SharedMatrix.layer
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [project_lift, hs a i _ h]

end ChannelMatrix
