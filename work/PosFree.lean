import SparseLayer
import RealHead
import Mathlib.Tactic.Ring

/-!
Position-free matrix attention. All maps operate on one row, with no
index argument. The scalar primitive specifies where rounding occurs.
Matrices are square, and heads are summed before the next local map.
-/
noncomputable section
namespace PosFree
open Finset SparseLayer

structure Primitive where
  eval : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  zero : ∀ {n : ℕ} (t : Fin n → ℝ), eval t (fun _ => 0) = 0

def exactMean (q : ℝ → ℝ) (hq : q 0 = 0) : Primitive where
  eval t v := q ((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j))
  zero t := by simp [hq]

def outputGrid (R : ℝ) := exactMean (Grid.q R) (by simp [Grid.q])

def fixed (R : ℝ) : Primitive where
  eval t v := FullHead.head R t v
  zero t := by simp [FullHead.head,Grid.q]

abbrev Row (F : Type) := F → ℝ

structure Block (F H : Type) where
  Q : H → F → Row F
  K : H → F → Row F
  V : H → F → Row F
  act : Row F → Row F

structure Model (F H : Type) where
  embed : ℕ → Row F
  blocks : List (Block F H)
  read : Row F → ℕ

variable {F H : Type} [Fintype F] [Fintype H] {n : ℕ}

def score (A : Block F H) (h : H) (u v : Row F) : ℝ :=
  ∑ a, project u (A.Q h a) * project v (A.K h a)

def coord (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (h : H) (o : F) :=
  P.eval (fun j => score A h (X i) (X j)) (fun j => project (X j) (A.V h o))

def raw (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :=
  ∑ h, coord P A X i h o

def step (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) :=
  A.act (raw P A X i)

def run (P : Primitive) : List (Block F H) → (Fin n → Row F) → Fin n → Row F
  | [], X => X
  | A::rest, X => run P rest (step P A X)

def output (P : Primitive) (T : Model F H) (x : Fin n → ℕ) (i : Fin n) :=
  T.read (run P T.blocks (T.embed ∘ x) i)

def cost (T : Model F H) (p : ℕ) :=
  Fintype.card F * p * Fintype.card H * T.blocks.length

theorem grid_eq (R : ℝ) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :
    raw (fixed R) A X i o = SparseLayer.layer R A.Q A.K A.V X i o := rfl

theorem boundary_eq (R : ℝ) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :
    raw (outputGrid R) A X i o =
      ∑ h, RealHead.head R (fun j => score A h (X i) (X j)) (fun j => project (X j) (A.V h o)) := rfl

end PosFree
