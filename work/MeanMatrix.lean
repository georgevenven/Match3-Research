import GatherMatrix
import RealHead

/-!
Real-valued counterpart of `GatherMatrix.run`: uses the same sparse QKV
embedding and `SparseLayer.route` output wiring, with unrounded real softmax
internals and output quantization via `RealHead.head`.
-/
noncomputable section
namespace MeanMatrix
open scoped Classical
open SparseLayer Finset

def layer {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H]
    (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (o : O) : ℝ :=
  ∑ h, RealHead.head R
    (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
    (fun j => project (X j) (V h o))

theorem layer_route {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    (R : ℝ) (Q K : H → J → I → ℝ) (W : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (h : H) (o : O) :
    layer R Q K (route W) X i (h, o) =
      RealHead.head R
        (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
        (fun j => project (X j) (W h o)) := by
  unfold layer
  rw [Finset.sum_eq_single h]
  · simp [route]
  · intro h' _ hh'
    simp [route, hh', RealHead.head, Grid.q]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

def run {N : ℕ} {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool) (v : Fin N → H → O → ℝ) :
    Fin N → H × O → ℝ :=
  layer ((2 : ℝ) ^ L) GatherMatrix.Q GatherMatrix.K (route GatherMatrix.W)
    (GatherMatrix.embed L a k act v)

theorem realize {N : ℕ} {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool) (v : Fin N → H → O → ℝ)
    (i : Fin N) (h : H) (o : O) :
    run L a k act v i (h, o) =
      RealHead.head ((2 : ℝ) ^ L)
        (ExactGather.logits L (a i h) (fun j => k j h) (fun j => act j h))
        (fun j => v j h o) := by
  unfold run
  rw [layer_route]
  simp only [GatherMatrix.score_eq, GatherMatrix.W, project_select, GatherMatrix.embed, mul_one]

end MeanMatrix
