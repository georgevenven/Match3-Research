import RepeatRank
import CloneRows

/-!
Column repetition in the position-free model. The observed columns can come
from a head weight, an internally rounded product, or any function of the
sender's record with a parameter fixed over all senders of the row.
-/
noncomputable section
namespace RepeatRank
open PosFree Matrix Finset SparseLayer
open scoped Classical

variable {I J C F H K : Type} [Fintype I] [Fintype J] [Fintype C]
  [Fintype F] [Fintype H] [Field K] {n : ℕ}

theorem clone_rank (P : Primitive) (layers : List (Block F H)) (f : ℕ → Row F)
    (x : Fin n → ℕ) (j₀ : J → Fin n) (src : J → C → Fin n)
    (copies : ∀ j c, x (src j c) = x (j₀ j))
    (obs : I → Row F → K) (B : Matrix I (J × C) K)
    {b : ℕ} (E : I → Finset (J × C)) (hcard : ∀ i, (E i).card ≤ b)
    (hgood : ∀ i j c, (j,c) ∉ E i →
      B i (j,c) = obs i (run P layers (f ∘ x) (src j c)))
    (hpos : 0 < Fintype.card C) (hsize : 2 * b ≤ Fintype.card C) :
    (Matrix.of (fun i j ↦ obs i (run P layers (f ∘ x) (j₀ j)))).rank ≤ 2 * B.rank := by
  apply rank_le_twice _ B E hcard _ hpos hsize
  intro i j c hc
  exact (hgood i j c hc).trans (congrArg (obs i)
    (CloneRows.run_congr P layers (f ∘ x) (a := src j c) (b := j₀ j)
      (by simp only [Function.comp_apply,copies])))

/-- The actual scalar contribution before summing in a fixed-grid head.
The denominator in Z depends on the whole receiver row. -/
def term (R : ℝ) (A : Block F H) (h : H) (o : F) (u : Row F)
    (Z : ℝ) (v : Row F) : ℝ :=
  Grid.q R (Grid.q R (Grid.q R (Real.exp (score A h u v)) / Z) * project v (A.V h o))

omit [Fintype H] in
theorem fixed_sum (R : ℝ) (A : Block F H) (h : H) (o : F)
    (X : Fin n → Row F) (i : Fin n) :
    coord (fixed R) A X i h o =
      ∑ j, term R A h o (X i) (∑ z, Grid.q R (Real.exp (score A h (X i) (X z)))) (X j) :=
  rfl

/-- In particular, this gives the factor-two rank bound for the *actual*
positive softmax kernel at a position-free second layer. -/
theorem exp_rank (P : Primitive) (A₁ A₂ : Block F H) (h : H)
    (f : ℕ → Row F) (x : Fin n → ℕ) (targets : I → Fin n)
    (j₀ : J → Fin n) (src : J → C → Fin n) (copies : ∀ j c, x (src j c) = x (j₀ j))
    (B : Matrix I (J × C) ℝ) {b : ℕ} (E : I → Finset (J × C))
    (hcard : ∀ i, (E i).card ≤ b)
    (hpos : 0 < Fintype.card C) (hsize : 2 * b ≤ Fintype.card C) :
    let X := step P A₁ (f ∘ x)
    (∀ i j c, (j,c) ∉ E i →
      B i (j,c) = Real.exp (score A₂ h (X (targets i)) (X (src j c)))) →
    (Matrix.of (fun i j ↦ Real.exp (score A₂ h (X (targets i)) (X (j₀ j))))).rank ≤
      2 * B.rank := by
  intro X hgood
  exact clone_rank P [A₁] f x j₀ src copies
    (fun i v ↦ Real.exp (score A₂ h (X (targets i)) v)) B E hcard hgood hpos hsize

end RepeatRank
#print axioms RepeatRank.rank_bound
#print axioms RepeatRank.rank_le_twice
#print axioms RepeatRank.clone_rank
#print axioms RepeatRank.fixed_sum
#print axioms RepeatRank.exp_rank
