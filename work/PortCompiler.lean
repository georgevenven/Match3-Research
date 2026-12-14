import PortMatrix

/-! Compile typed chains to a position-free model with square matrices,
one attention block for each step. No state bypasses the matrix output. -/
noncomputable section
namespace PortCompiler
open PortNet PortStage PortMatrix FourierLayer

abbrev F (L B : ℕ) := Col (All L) (J L) (O B)
abbrev Vector (L B : ℕ) := PosFree.Row (F L B)
abbrev Model (L B : ℕ) := PosFree.Model (F L B) (All L)
variable {N L B : ℕ} {X Y Z : Type}

def input (s : Chain L B X Y) : X → Vector L B := row ∘ start s

def link (s : Step L B X Y) (t : Chain L B Y Z) : Vector L B → Vector L B :=
  input t ∘ s.dec ∘ take

def blocks {X : Type} : Chain L B X Y → List (PosFree.Block (F L B) (All L))
  | .last _ => [block id]
  | .cons s t => block (link s t) :: blocks t

def read {X : Type} : Chain L B X Y → Vector L B → Y
  | .last s => s.dec ∘ take
  | .cons _ t => read t

def compile (s : Chain L B ℕ ℕ) : Model L B := ⟨input s,blocks s,read s⟩

theorem length (s : Chain L B X Y) : (blocks s).length = depth s := by
  induction s with
  | last => rfl
  | cons _ _ ih => simp only [blocks,List.length_cons,depth,ih]

theorem step (mode : Mode) (s : Step L B X Y) (t : Chain L B Y Z) (x : Fin N → X) :
    PosFree.step (prim L mode) (block (link s t)) (input (.cons s t) ∘ x) =
      input t ∘ run mode s x := by
  funext i
  exact congrArg (input t ∘ s.dec) (realize mode L (link s t) (s.enc ∘ x) i)

theorem evaluate (mode : Mode) (s : Chain L B X Y) (x : Fin N → X) :
    read s ∘ PosFree.run (prim L mode) (blocks s) (input s ∘ x) = execute mode s x := by
  induction s with
  | last s =>
    funext i
    exact congrArg s.dec (realize mode L id (s.enc ∘ x) i)
  | cons s t ih =>
    rw [blocks,PosFree.run,step,read,execute]
    exact ih _

theorem output (mode : Mode) (s : Chain L B ℕ ℕ) (x : Fin N → ℕ) :
    PosFree.output (prim L mode) (compile s) x = execute mode s x := evaluate mode s x

def numHeads (L : ℕ) := 192*(L+1)+1
def width (L B : ℕ) := numHeads L * (2*(L+3) + 3*B + 48)

theorem dimensions (L B : ℕ) :
    Fintype.card (F L B) = width L B ∧ Fintype.card (All L) = numHeads L := by
  simp only [width,numHeads,F,Col,Side,All,H,J,O,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_option]
  exact ⟨by ring,trivial⟩

theorem cost (s : Chain L B ℕ ℕ) (p : ℕ) :
    PosFree.cost (compile s) p = width L B * p * numHeads L * depth s := by
  rw [PosFree.cost,(dimensions L B).1,(dimensions L B).2,compile]
  exact congrArg _ (length s)

end PortCompiler
