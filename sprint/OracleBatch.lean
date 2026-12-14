import TraceWords

/-!
Any finite number of independent copies of the same model executed in parallel.
The ordinary sum over heads is retained. Block-diagonal projections
ensure every coordinate receives only the heads for its own branch.
-/
noncomputable section
namespace OracleBatch
open PosFree SparseLayer Finset
variable {F H : Type} {n : ℕ}

variable {Lane : Type}
abbrev Wide (Lane F : Type) := Lane × F

def part (x : Row (Wide Lane F)) (b : Lane) : Row F := fun o => x (b,o)
def branch (X : Fin n → Row (Wide Lane F)) (b : Lane) := fun i => part (X i) b

variable [DecidableEq Lane]

def mat (W : H → F → Row F) (h : Wide Lane H) (o : Wide Lane F) : Row (Wide Lane F) :=
  fun u => if o.1 = h.1 ∧ u.1 = h.1 then W h.2 o.2 u.2 else 0

def tile (Lane : Type) [DecidableEq Lane] (A : Block F H) : Block (Wide Lane F) (Wide Lane H) where
  Q := mat A.Q
  K := mat A.K
  V := mat A.V
  act x u := A.act (part x u.1) u.2

def parallel (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) :
    Model (Wide Lane F) (Wide Lane H) where
  embed x u := T.embed (e u.1 x) u.2
  blocks := T.blocks.map (tile Lane)
  read x := f (fun w => T.read (part x w))

variable [Fintype F] [Fintype H] [Fintype Lane]

omit [Fintype H] in
theorem projection (W : H → F → Row F) (x : Row (Wide Lane F)) (h : Wide Lane H) (o : Wide Lane F) :
    project x (mat W h o) =
    if o.1 = h.1 then project (part x h.1) (W h.2 o.2) else 0 := by
  by_cases he : o.1 = h.1
  · simp only [project,mat,he,true_and,if_true,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem h.1 (mem_univ _)]
    · simp [part]
    · intro b _ hb; simp [hb]
  · simp [project,mat,he]

omit [Fintype H] in
theorem score_eq (A : Block F H) (h : Wide Lane H) (x y : Row (Wide Lane F)) :
    score (tile Lane A) h x y = score A h.2 (part x h.1) (part y h.1) := by
  unfold score
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem h.1 (mem_univ _)]
  · simp only [tile,projection,if_true]
  · intro b _ hb
    simp [tile,projection,hb]

theorem raw_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide Lane F)) (i : Fin n)
    (b : Lane) : part (raw P (tile Lane A) X i) b = raw P A (branch X b) i := by
  funext o
  unfold part raw
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem b (mem_univ _)]
  · apply sum_congr rfl
    intro h _
    unfold coord
    simp only [score_eq,show (tile Lane A).V = mat A.V by rfl,projection,if_true]
    rfl
  · intro a _ ha
    apply sum_eq_zero
    intro h _
    unfold coord
    simp only [show (tile Lane A).V = mat A.V by rfl,projection,Ne.symm ha,if_false]
    exact P.zero _

theorem step_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide Lane F)) (b : Lane) :
    branch (step P (tile Lane A) X) b = step P A (branch X b) := by
  funext i
  change A.act (part (raw P (tile Lane A) X i) b) = _
  rw [raw_eq]
  rfl

theorem run_eq (P : Primitive) (As : List (Block F H)) (X : Fin n → Row (Wide Lane F)) (b : Lane) :
    branch (run P (As.map (tile Lane)) X) b = run P As (branch X b) := by
  induction As generalizing X with
  | nil => rfl
  | cons A As ih => rw [List.map_cons, run, run, ih, step_eq]

theorem output_eq (P : Primitive) (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ)
    (x : Fin n → ℕ) (i : Fin n) :
    output P (parallel T e f) x i = f (fun w => output P T (e w ∘ x) i) := by
  let X := (parallel T e f).embed ∘ x
  apply congrArg f
  funext w
  change T.read (branch (run P (T.blocks.map (tile Lane)) X) w i) = _
  rw [run_eq]
  rfl

theorem resources (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) (p : ℕ) :
    (parallel T e f).blocks.length = T.blocks.length ∧
      cost (parallel T e f) p = (Fintype.card Lane)^2 * cost T p := by
  simp only [parallel,List.length_map,cost,Wide,Fintype.card_prod]
  exact ⟨trivial,by ring⟩

end OracleBatch

namespace OracleBatch
open PosFree TraceWords
variable {Lane : Type} [DecidableEq Lane] [Fintype Lane] {F H : Type} [Fintype F] [Fintype H] {n B : ℕ} {P : Primitive} {S : Finset ℝ}

omit [Fintype H] in
theorem matrix (hz : (0 : ℝ) ∈ S) {W : H → F → Row F} {X : Fin n → Row (Wide Lane F)}
    (h : ∀ b : Lane, MatrixOK S W (branch X b)) : MatrixOK S (mat W) X := by
  refine ⟨?_, ?_⟩
  · intro k o u
    unfold mat
    split_ifs
    · exact (h k.1).1 k.2 o.2 u.2
    · exact hz
  · intro i k o
    rw [OracleBatch.projection]
    split_ifs
    · exact (h k.1).2 i k.2 o.2
    · exact hz

theorem block (hz : (0 : ℝ) ∈ S) {A : Block F H} {X : Fin n → Row (Wide Lane F)}
    (h : ∀ b : Lane, BlockOK S P A (branch X b)) : BlockOK S P (tile Lane A) X := by
  refine ⟨matrix hz (fun b => (h b).q), matrix hz (fun b => (h b).k),
    matrix hz (fun b => (h b).v), ?_, ?_, ?_⟩
  · intro k i j
    rw [score_eq]
    exact (h k.1).logits k.2 i j
  · intro i k o
    unfold coord
    by_cases ho : o.1 = k.1
    · simp only [score_eq, show (tile Lane A).V = mat A.V by rfl, OracleBatch.projection, ho, if_true]
      exact (h k.1).head i k.2 o.2
    · simp only [show (tile Lane A).V = mat A.V by rfl, OracleBatch.projection, ho, if_false]
      rw [P.zero]
      exact hz
  · intro i o
    change part (raw P (tile Lane A) X i) o.1 o.2 ∈ S
    rw [raw_eq]
    exact (h o.1).sum i o.2

theorem uses (hz : (0 : ℝ) ∈ S) (As : List (Block F H)) (X : Fin n → Row (Wide Lane F))
    (h : ∀ b : Lane, Uses S P As (branch X b)) : Uses S P (As.map (tile Lane)) X := by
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

end OracleBatch
