import PortStage

/-! A chain has typed local maps. The intermediate types disappear in
compilation, which fuses each decoder with the following encoder. -/
noncomputable section
namespace PortNet
open PortStage FourierLayer
variable {L B N : ℕ} {X Y Z U : Type}

inductive Chain (L B : ℕ) : Type → Type → Type 1
  | last {X Y : Type} : Step L B X Y → Chain L B X Y
  | cons {X Y Z : Type} : Step L B X Y → Chain L B Y Z → Chain L B X Z

def start : Chain L B X Y → X → Bus L B
  | .last s => s.enc
  | .cons s _ => s.enc

def depth {X : Type} : Chain L B X Y → ℕ
  | .last _ => 1
  | .cons _ t => depth t + 1

def safe {X : Type} : Chain L B X Y → Prop
  | .last s => Safe s
  | .cons s t => Safe s ∧ safe t

def execute (mode : Mode) {X : Type} : Chain L B X Y → (Fin N → X) → Fin N → Y
  | .last s,x => run mode s x
  | .cons s t,x => execute mode t (run mode s x)

def join {X : Type} : Chain L B X Y → Chain L B Y Z → Chain L B X Z
  | .last s,u => .cons s u
  | .cons s t,u => .cons s (join t u)

theorem execute_join (mode : Mode) (s : Chain L B X Y) (t : Chain L B Y Z) (x : Fin N → X) :
    execute mode (join s t) x = execute mode t (execute mode s x) := by
  induction s with
  | last => rfl
  | cons _ _ ih => exact ih t _

theorem depth_join (s : Chain L B X Y) (t : Chain L B Y Z) :
    depth (join s t) = depth s + depth t := by
  induction s with
  | last => simp only [join,depth,add_comm]
  | cons _ _ ih => simp only [join,depth,ih]; omega

theorem safe_join {s : Chain L B X Y} {t : Chain L B Y Z} (hs : safe s) (ht : safe t) :
    safe (join s t) := by
  induction s with
  | last => exact ⟨hs,ht⟩
  | cons _ _ ih => exact ⟨hs.1,ih hs.2 ht⟩

theorem start_safe {s : Chain L B X Y} (hs : safe s) (x : X) (h : All L) :
    PortWord.Good L (start s x h) := by
  cases s with
  | last => exact hs x h
  | cons => exact hs.1 x h

end PortNet
