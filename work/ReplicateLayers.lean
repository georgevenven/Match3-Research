import PosFree
import ReplicateCounts
import GridReplication

/-!
A layer-by-layer simulation between models differing only in the
number of token copies. Exact normalized heads use the identical
arithmetic rule. Fixed grids require a change in two rounding steps.
-/
noncomputable section
namespace ReplicateLayers
open PosFree ReplicateCounts Finset
variable {F H : Type} {n r : ℕ} {P P' : Primitive}

def Mirrors (P P' : Primitive) (n r : ℕ) :=
  ∀ t v : Fin n → ℝ, P.eval (t ∘ proj n r) (v ∘ proj n r) = P'.eval t v

theorem boundary (q : ℝ → ℝ) (hq : q 0 = 0) (hr : 0 < r) :
    Mirrors (exactMean q hq) (exactMean q hq) n r := by
  intro t v
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have h₁ := ReplicateCounts.sum (r:=r) (fun i => Real.exp (t i) * v i)
  have h₂ := ReplicateCounts.sum (r:=r) (fun i => Real.exp (t i))
  simp only [exactMean,Function.comp_apply,h₁,h₂,mul_div_mul_left _ _ hr']

def compact (r : ℕ) (R : ℝ) : Primitive where
  eval t v := GridReplication.compact r R t v
  zero t := by simp [GridReplication.compact,GridReplication.each,Grid.q]

theorem grid (R : ℝ) (hr : 0 < r) :
    Mirrors (fixed R) (compact r R) n r := by
  intro t v
  exact GridReplication.replicate hr R t v _ (ReplicateCounts.sum (r:=r))

variable [Fintype F] [Fintype H]

omit [Fintype H] in
theorem coord_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F)
    (a : Fin (n*r)) (h : H) (o : F) :
    coord P A (X ∘ proj n r) a h o = coord P' A X (proj n r a) h o :=
  hp (fun j => score A h (X (proj n r a)) (X j)) (fun j => SparseLayer.project (X j) (A.V h o))

theorem raw_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F)
    (a : Fin (n*r)) :
    raw P A (X ∘ proj n r) a = raw P' A X (proj n r a) := by
  funext o
  exact sum_congr rfl (fun h _ => coord_eq hp A X a h o)

theorem step_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F) :
    step P A (X ∘ proj n r) = step P' A X ∘ proj n r := by
  funext a
  exact congrArg A.act (raw_eq hp A X a)

theorem run_eq (hp : Mirrors P P' n r) (As : List (Block F H)) (X : Fin n → Row F) :
    run P As (X ∘ proj n r) = run P' As X ∘ proj n r := by
  induction As generalizing X with
  | nil => rfl
  | cons A As ih => rw [run,run,step_eq hp,ih]

theorem output_eq (hp : Mirrors P P' n r) (T : Model F H) (x : Fin n → ℕ)
    (a : Fin (n*r)) : output P T (x ∘ proj n r) a = output P' T x (proj n r a) := by
  change T.read (run P T.blocks ((T.embed ∘ x) ∘ proj n r) a) = _
  rw [run_eq hp]
  rfl

end ReplicateLayers
