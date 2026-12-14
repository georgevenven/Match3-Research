import ChannelMatrix
import Spectral

/-!
A collection of payloads with common query and source addresses needs
only one set of softmax weights. The boundary-mode offset is a row-local
postprocessing of the copy fields.
-/
noncomputable section
namespace ChannelLayer
open SparseLayer WireCount Balanced FourierLayer MatrixHeads

variable {N M C L : ℕ} {A : Type} [Fintype A] [DecidableEq A]

def aligned (X : A → Fin N → Port N M C) (a0 : A) : Prop :=
  ∀ a i, (X a0 i).pos = (X a i).pos ∧
    (X a0 i).query = (X a i).query ∧ (X a0 i).source = (X a i).source

def adjust (mode : Mode) (o : Out C L) : ℝ :=
  match mode with
  | .fixed => 0
  | .boundary => if o.1 = none then 1/2 else 0

def run (mode : Mode) (g : Groups N) (L : ℕ) (a0 : A) (X : A → Fin N → Port N M C)
    (i : Fin N) (a : A) (o : Out C L) : ℝ :=
  let R := (2:ℝ)^L
  ChannelMatrix.run mode R (Q M R) K (route W) a0
    (fun b j => embed g L (X b j)) i (a,o) + adjust mode o

theorem realize (mode : Mode) (g : Groups N) (L : ℕ) (a0 : A)
    (X : A → Fin N → Port N M C) (hx : aligned X a0) (i : Fin N) (a : A) :
    run mode g L a0 X i a = attend mode g L (X a) i := by
  let R := (2:ℝ)^L
  have hs (b : A) (u v : Fin N) (h : Head C L) :
      (∑ t, project (embed g L (X a0 u)) (Q M R h t) *
        project (embed g L (X a0 v)) (K h t)) =
      ∑ t, project (embed g L (X b u)) (Q M R h t) * project (embed g L (X b v)) (K h t) := by
    rcases h with _ | ⟨c,s,h⟩
    · rw [score_copy, score_copy, (hx b u).1, (hx b v).1]
    · rw [score_bank, score_bank, (hx b u).2.1, (hx b v).2.2, (hx b v).1]
  funext o
  unfold run
  dsimp only
  rw [ChannelMatrix.realize _ _ _ _ _ a0 _ hs]
  rcases o with ⟨h,k⟩
  rw [SharedMatrix.route_eq]
  cases mode with
  | fixed =>
    simp only [adjust, add_zero, attend, MatrixHeads.run, layer_route, GenericHead.head]
  | boundary => rfl

end ChannelLayer
