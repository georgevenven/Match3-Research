import SharedMatrix

/-!
Permutation invariance of `GenericHead.head` and permutation equivariance of
`SharedMatrix.layer` across both arithmetic modes (`fixed` and `boundary`).
-/
noncomputable section
namespace MatrixPerm
open FourierLayer

variable {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H]

theorem head (mode : Mode) (R : ℝ) (t v : Fin N → ℝ) (e : Fin N ≃ Fin N) :
    GenericHead.head mode R (t ∘ e) (v ∘ e) = GenericHead.head mode R t v := by
  cases mode with
  | fixed =>
    unfold GenericHead.head FullHead.head
    dsimp only [Function.comp_apply]
    rw [Equiv.sum_comp e (fun j => Grid.q R (Real.exp (t j)))]
    exact Equiv.sum_comp e (fun j =>
      Grid.q R (Grid.q R (Grid.q R (Real.exp (t j)) / ∑ k, Grid.q R (Real.exp (t k))) * v j))
  | boundary =>
    unfold GenericHead.head RealHead.head
    dsimp only [Function.comp_apply]
    rw [Equiv.sum_comp e (fun j => Real.exp (t j) * v j),
      Equiv.sum_comp e (fun j => Real.exp (t j))]

theorem perm (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ)
    (X : Fin N → I → ℝ) (e : Fin N ≃ Fin N) (i : Fin N) :
    SharedMatrix.layer mode R Q K V (X ∘ e) i = SharedMatrix.layer mode R Q K V X (e i) := by
  funext o
  unfold SharedMatrix.layer
  refine Finset.sum_congr rfl fun h _ => ?_
  exact head mode R
    (fun j => ∑ t, SparseLayer.project (X (e i)) (Q h t) * SparseLayer.project (X j) (K h t))
    (fun j => SparseLayer.project (X j) (V h o)) e

end MatrixPerm
