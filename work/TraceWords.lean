import TileBlocks
import ReplicateLayers

/-!
Bookkeeping for the stored alphabet. It covers the Q/K/V matrices,
each embedded row, all projections, logits, returned coordinates and
sums across heads. The internal calculation of a primitive or a local
row map is outside this definition.
-/
noncomputable section
namespace TraceWords
open PosFree ReplicateCounts ReplicateLayers SparseLayer
variable {F H : Type} [Fintype F] [Fintype H] {n r : ℕ}
    {P P' : Primitive} {S : Finset ℝ}

def MatrixOK (S : Finset ℝ) (A : H → F → Row F) (X : Fin n → Row F) :=
  (∀ h o u, A h o u ∈ S) ∧ ∀ i h o, project (X i) (A h o) ∈ S

structure BlockOK (S : Finset ℝ) (P : Primitive) (A : Block F H) (X : Fin n → Row F) : Prop where
  q : MatrixOK S A.Q X
  k : MatrixOK S A.K X
  v : MatrixOK S A.V X
  logits : ∀ h i j, score A h (X i) (X j) ∈ S
  head : ∀ i h o, coord P A X i h o ∈ S
  sum : ∀ i o, raw P A X i o ∈ S

def Uses (S : Finset ℝ) (P : Primitive) : List (Block F H) → (Fin n → Row F) → Prop
  | [], X => ∀ i o, X i o ∈ S
  | A::rest, X => (∀ i o, X i o ∈ S) ∧ BlockOK S P A X ∧ Uses S P rest (step P A X)

def Fits (S : Finset ℝ) (P : Primitive) (T : Model F H) (n B : ℕ) :=
  ∀ x : Fin n → ℕ, (∀ i, x i < B) → Uses S P T.blocks (T.embed ∘ x)

omit [Fintype H] in
theorem matrix (hr : 0 < r) {W : H → F → Row F} {X : Fin n → Row F}
    (h : MatrixOK S W (X ∘ proj n r)) : MatrixOK S W X := by
  refine ⟨h.1,?_⟩
  intro i k o
  obtain ⟨a,rfl⟩ := onto hr i
  exact h.2 a k o

theorem block (hr : 0 < r) (hp : Mirrors P P' n r) {A : Block F H} {X : Fin n → Row F}
    (h : BlockOK S P A (X ∘ proj n r)) : BlockOK S P' A X := by
  refine ⟨matrix hr h.q,matrix hr h.k,matrix hr h.v,?_,?_,?_⟩
  · intro k i j
    obtain ⟨a,rfl⟩ := onto hr i
    obtain ⟨b,rfl⟩ := onto hr j
    exact h.logits k a b
  · intro i k o
    obtain ⟨a,rfl⟩ := onto hr i
    rw [← coord_eq hp A X a k o]
    exact h.head a k o
  · intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    rw [← raw_eq hp A X a]
    exact h.sum a o

theorem uses (hr : 0 < r) (hp : Mirrors P P' n r) (As : List (Block F H)) (X : Fin n → Row F)
    (h : Uses S P As (X ∘ proj n r)) : Uses S P' As X := by
  induction As generalizing X with
  | nil =>
    intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    exact h a o
  | cons A As ih =>
    rw [Uses,step_eq hp] at h
    rw [Uses]
    refine ⟨?_,block hr hp h.2.1,ih _ h.2.2⟩
    intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    exact h.1 a o

theorem fits (hr : 0 < r) (hp : Mirrors P P' n r) {T : Model F H} {B : ℕ}
    (h : Fits S P T (n*r) B) : Fits S P' T n B := by
  intro x hx
  exact uses hr hp _ _ (h (x ∘ proj n r) (fun j => hx _))

end TraceWords
