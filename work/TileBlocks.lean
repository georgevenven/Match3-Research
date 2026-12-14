import PosFree

/-!
Three independent copies of the same model executed in parallel.
The ordinary sum over heads is retained. Block-diagonal projections
ensure every coordinate receives only the heads for its own branch.
-/
noncomputable section
namespace TileBlocks
open PosFree SparseLayer Finset
variable {F H : Type} {n : ℕ}

abbrev Lane := Fin 3
abbrev Wide (F : Type) := Lane × F

def part (x : Row (Wide F)) (b : Lane) : Row F := fun o => x (b,o)
def branch (X : Fin n → Row (Wide F)) (b : Lane) := fun i => part (X i) b

def mat (W : H → F → Row F) (h : Wide H) (o : Wide F) : Row (Wide F) :=
  fun u => if o.1 = h.1 ∧ u.1 = h.1 then W h.2 o.2 u.2 else 0

def tile (A : Block F H) : Block (Wide F) (Wide H) where
  Q := mat A.Q
  K := mat A.K
  V := mat A.V
  act x u := A.act (part x u.1) u.2

def parallel (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) :
    Model (Wide F) (Wide H) where
  embed x u := T.embed (e u.1 x) u.2
  blocks := T.blocks.map tile
  read x := f (fun w => T.read (part x w))

variable [Fintype F] [Fintype H]

omit [Fintype H] in
theorem projection (W : H → F → Row F) (x : Row (Wide F)) (h : Wide H) (o : Wide F) :
    project x (mat W h o) =
    if o.1 = h.1 then project (part x h.1) (W h.2 o.2) else 0 := by
  by_cases he : o.1 = h.1
  · simp only [project,mat,he,true_and,if_true,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem h.1 (mem_univ _)]
    · simp [part]
    · intro b _ hb; simp [hb]
  · simp [project,mat,he]

omit [Fintype H] in
theorem score_eq (A : Block F H) (h : Wide H) (x y : Row (Wide F)) :
    score (tile A) h x y = score A h.2 (part x h.1) (part y h.1) := by
  unfold score
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem h.1 (mem_univ _)]
  · simp only [tile,projection,if_true]
  · intro b _ hb
    simp [tile,projection,hb]

theorem raw_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide F)) (i : Fin n)
    (b : Lane) : part (raw P (tile A) X i) b = raw P A (branch X b) i := by
  funext o
  unfold part raw
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem b (mem_univ _)]
  · apply sum_congr rfl
    intro h _
    unfold coord
    simp only [score_eq,show (tile A).V = mat A.V by rfl,projection,if_true]
    rfl
  · intro a _ ha
    apply sum_eq_zero
    intro h _
    unfold coord
    simp only [show (tile A).V = mat A.V by rfl,projection,Ne.symm ha,if_false]
    exact P.zero _

theorem step_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide F)) (b : Lane) :
    branch (step P (tile A) X) b = step P A (branch X b) := by
  funext i
  change A.act (part (raw P (tile A) X i) b) = _
  rw [raw_eq]
  rfl

theorem run_eq (P : Primitive) (As : List (Block F H)) (X : Fin n → Row (Wide F)) (b : Lane) :
    branch (run P (As.map tile) X) b = run P As (branch X b) := by
  induction As generalizing X with
  | nil => rfl
  | cons A As ih => rw [List.map_cons, run, run, ih, step_eq]

theorem output_eq (P : Primitive) (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ)
    (x : Fin n → ℕ) (i : Fin n) :
    output P (parallel T e f) x i = f (fun w => output P T (e w ∘ x) i) := by
  let X := (parallel T e f).embed ∘ x
  apply congrArg f
  funext w
  change T.read (branch (run P (T.blocks.map tile) X) w i) = _
  rw [run_eq]
  rfl

theorem resources (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) (p : ℕ) :
    (parallel T e f).blocks.length = T.blocks.length ∧
      cost (parallel T e f) p = 9 * cost T p := by
  simp only [parallel,List.length_map,cost,Wide,Lane,Fintype.card_prod,Fintype.card_fin]
  exact ⟨trivial,by ring⟩

end TileBlocks
