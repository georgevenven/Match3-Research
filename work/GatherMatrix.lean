import ExactGather
import SparseLayer

/-!
Generic sparse real QKV wiring for a batch of independent `ExactGather.read`
heads. Each head owns three query coordinates, three key coordinates, and `O`
payload coordinates in the shared row vector, and writes to dedicated output
coordinates via `SparseLayer.route`.
-/
noncomputable section
namespace GatherMatrix
open scoped Classical
open SparseLayer Finset

abbrev Feature (H O : Type) := H × (Fin 3 ⊕ Fin 3 ⊕ O)

def embed {N : ℕ} {H O : Type} (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool)
    (v : Fin N → H → O → ℝ) (i : Fin N) : Feature H O → ℝ
  | (h, .inl t) => ExactGather.Q L (a i h) t
  | (h, .inr (.inl t)) => ExactGather.K (k i h) (act i h) t
  | (h, .inr (.inr o)) => v i h o

def Q {H O : Type} (h : H) (t : Fin 3) : Feature H O → ℝ :=
  select (h, .inl t) 1

def K {H O : Type} (h : H) (t : Fin 3) : Feature H O → ℝ :=
  select (h, .inr (.inl t)) 1

def W {H O : Type} (h : H) (o : O) : Feature H O → ℝ :=
  select (h, .inr (.inr o)) 1

def run {N : ℕ} {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool) (v : Fin N → H → O → ℝ) :
    Fin N → H × O → ℝ :=
  layer ((2 : ℝ) ^ L) Q K (route W) (embed L a k act v)

theorem score_eq {N : ℕ} {H O : Type} [Fintype H] [Fintype O]
    (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool) (v : Fin N → H → O → ℝ)
    (i j : Fin N) (h : H) :
    (∑ t : Fin 3, project (embed L a k act v i) (Q h t) *
      project (embed L a k act v j) (K h t)) =
      ExactGather.logits L (a i h) (fun r => k r h) (fun r => act r h) j := by
  simp only [Q, K, project_select, embed, mul_one, ExactGather.logits]

theorem score_nonpos {N : ℕ} {H O : Type} [Fintype H] [Fintype O]
    (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool) (v : Fin N → H → O → ℝ)
    (i j : Fin N) (h : H) :
    (∑ t : Fin 3, project (embed L a k act v i) (Q h t) *
      project (embed L a k act v j) (K h t)) ≤ 0 := by
  rw [score_eq, ExactGather.logits, ExactGather.dot]
  cases act j h
  · simp
  · simp only [↓reduceIte, ExactGather.score]
    have hL : -192 * (L : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact mul_nonpos_of_nonpos_of_nonneg hL (sq_nonneg _)

theorem realize {N : ℕ} {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool) (v : Fin N → H → O → ℝ)
    (i : Fin N) (h : H) (o : O) :
    run L a k act v i (h, o) =
      ExactGather.read L (a i h) (fun j => k j h) (fun j => act j h) (fun j => v j h o) := by
  unfold run
  rw [layer_route]
  simp only [score_eq, W, project_select, embed, mul_one]
  rfl

theorem dimension (H O : Type) [Fintype H] [Fintype O] :
    Fintype.card (Feature H O) = Fintype.card H * (6 + Fintype.card O) := by
  simp only [Feature, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

end GatherMatrix
