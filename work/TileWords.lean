import TraceWords

/-!
Bookkeeping for the stored alphabet under three-lane parallel tiling.
Every matrix entry, projection, logit, head coordinate, and head sum
matches one of the three branches or vanishes.
-/
noncomputable section
namespace TileWords
open PosFree TraceWords TileBlocks
variable {F H : Type} [Fintype F] [Fintype H] {n B : ℕ} {P : Primitive} {S : Finset ℝ}

omit [Fintype H] in
theorem matrix (hz : (0 : ℝ) ∈ S) {W : H → F → Row F} {X : Fin n → Row (Wide F)}
    (h : ∀ b : Lane, MatrixOK S W (branch X b)) : MatrixOK S (mat W) X := by
  refine ⟨?_, ?_⟩
  · intro k o u
    unfold mat
    split_ifs
    · exact (h k.1).1 k.2 o.2 u.2
    · exact hz
  · intro i k o
    rw [TileBlocks.projection]
    split_ifs
    · exact (h k.1).2 i k.2 o.2
    · exact hz

theorem block (hz : (0 : ℝ) ∈ S) {A : Block F H} {X : Fin n → Row (Wide F)}
    (h : ∀ b : Lane, BlockOK S P A (branch X b)) : BlockOK S P (tile A) X := by
  refine ⟨matrix hz (fun b => (h b).q), matrix hz (fun b => (h b).k),
    matrix hz (fun b => (h b).v), ?_, ?_, ?_⟩
  · intro k i j
    rw [score_eq]
    exact (h k.1).logits k.2 i j
  · intro i k o
    unfold coord
    by_cases ho : o.1 = k.1
    · simp only [score_eq, show (tile A).V = mat A.V by rfl, TileBlocks.projection, ho, if_true]
      exact (h k.1).head i k.2 o.2
    · simp only [show (tile A).V = mat A.V by rfl, TileBlocks.projection, ho, if_false]
      rw [P.zero]
      exact hz
  · intro i o
    change part (raw P (tile A) X i) o.1 o.2 ∈ S
    rw [raw_eq]
    exact (h o.1).sum i o.2

theorem uses (hz : (0 : ℝ) ∈ S) (As : List (Block F H)) (X : Fin n → Row (Wide F))
    (h : ∀ b : Lane, Uses S P As (branch X b)) : Uses S P (As.map tile) X := by
  induction As generalizing X with
  | nil =>
    intro i o
    exact h o.1 i o.2
  | cons A As ih =>
    rw [List.map_cons, Uses]
    refine ⟨fun i o => (h o.1).1 i o.2, block hz (fun b => (h b).2.1), ih _ (fun b => ?_)⟩
    rw [step_eq]
    exact (h b).2.2

theorem fits (hz : (0 : ℝ) ∈ S) {T : Model F H} (h : Fits S P T n B)
    (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) {M : ℕ}
    (he : ∀ w x, x < M → e w x < B) :
    Fits S P (parallel T e f) n M := by
  intro x hx
  exact uses hz T.blocks _ (fun b => h (e b ∘ x) (fun i => he b (x i) (hx i)))

end TileWords
