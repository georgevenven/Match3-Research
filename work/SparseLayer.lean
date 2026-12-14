import Network

noncomputable section
namespace SparseLayer
open Finset

def select {I : Type} [DecidableEq I] (i : I) (c : ℝ) : I → ℝ :=
  fun k => if k = i then c else 0

def project {I : Type} [Fintype I] (x a : I → ℝ) : ℝ :=
  ∑ i, x i * a i

@[simp] theorem project_select {I : Type} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (i : I) (c : ℝ) :
    project x (select i c) = x i * c := by
  simp [project, select]

@[simp] theorem project_zero {I : Type} [Fintype I] (x : I → ℝ) :
    project x (fun _ => 0) = 0 := by
  simp [project]

def layer {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H]
    (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (o : O) : ℝ :=
  ∑ h, FullHead.head R
    (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
    (fun j => project (X j) (V h o))

def route {I H O : Type} [DecidableEq H] (W : H → O → I → ℝ) (h : H) (o : H × O) : I → ℝ :=
  if h = o.1 then W h o.2 else fun _ => 0

theorem layer_route {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    (R : ℝ) (Q K : H → J → I → ℝ) (W : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (h : H) (o : O) :
    layer R Q K (route W) X i (h, o) =
      FullHead.head R
        (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
        (fun j => project (X j) (W h o)) := by
  unfold layer
  rw [Finset.sum_eq_single h]
  · simp [route]
  · intro h' _ hh'
    simp [route, hh', FullHead.head, Grid.q]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

end SparseLayer
