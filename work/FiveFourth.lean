import FiveWire

/-!
Twenty-seven block reads. The remaining head carries the row state,
nine labels and the corresponding twenty-seven group populations.
The rowwise test sees only these channels.
-/
noncomputable section
namespace FiveFourth
open FiveWire SparseRank SparseAlgorithm FourierLayer BlockChain MeanCells SparseRoute
open SparseCells MeanOps SparseCheck
open scoped Classical
local instance : Inhabited Cell := ⟨⟨0,0⟩⟩

abbrev Head := Option (Lane × Fin 3)
variable {N W : ℕ}

def fieldOf (r : Fin 3) : Triple → ℕ := ![Triple.a,Triple.b,Triple.c] r

def supportData (M : ℕ) (s : Work) (l : Lane) : Option (Fin 3) → ℕ
  | none => (request M s.p l).a
  | some r => s.pop (fieldOf r (request M s.p l))

def enc (M W : ℕ) (s : Work) : Head → FiveWire.Port W
  | none => FiveWire.keep s.p.info (supportData M s)
  | some (l,r) =>
    ⟨fieldOf r (request M s.p l),s.p.info.group,true,data (fun _ => 0)
      (fun a t => if s.p.info.off = t then (if a = 0 then 1 else s.p.info.tok) else 0)
      (fun _ _ => 0)⟩

def cells (y : Reply Head W) (l : Lane) (r : Fin 3) :=
  let c := nearest (y (none,aux l (some r)))
  extract fun t : Fin W =>
    let n := nearest ((c:ℝ)*y (some (l,r),slot 0 t))
    let z := nearest ((c:ℝ)*y (some (l,r),slot 1 t))
    (⟨z/n,n⟩ : Cell)

def decode (d : Bool) (M : ℕ) (y : Reply Head W) : Packet :=
  let s := state y none
  ⟨s,fun l => nearest (y (none,aux l none)),fun l =>
    FiniteSlots.cut W fun t =>
    if test d M (BlockShape.width s.D) (cells y l 0) (cells y l 1) (cells y l 2) t then 1 else 0⟩

def run (mode : Mode) (d : Bool) (M L : ℕ) (w : Fin N → Work) (i : Fin N) :=
  decode d M (layer mode L (enc M (limit N)) w i)

theorem label_eq (mode : Mode) (M L W : ℕ) (w : Fin N → Work) (i : Fin N) (l : Lane) :
    nearest (layer mode L (enc M W) w i (none,aux l none)) =
    copy mode L (MeanRoute.tok w) (MeanRoute.req M w l Triple.a) i := by
  rw [coord]
  rfl

theorem cells_eq (mode : Mode) (M L : ℕ) (w : Fin N → Work) (i : Fin N)
    (l : Lane) (r : Fin 3) :
    cells (layer mode L (enc M (limit N)) w i) l r =
      MeanRoute.fetch mode L w i (MeanRoute.req M w l (fieldOf r)) := by
  unfold cells MeanRoute.fetch
  dsimp only
  apply extract_eq
  intro t
  simp only [coord,enc,FiveWire.keep,aux,slot,data,supportData]
  simp only [show (1:Fin 3) ≠ 0 by decide,↓reduceIte,MeanCells.cell,decide_eq_true_eq]
  rfl

theorem run_eq (mode : Mode) (d : Bool) (M L : ℕ) (w : Fin N → Work) :
    run mode d M L w = MeanRoute.fourth mode d M L w := by
  funext i
  have hs := state_eq mode L (enc M (limit N)) w i none (fun s => s.p.info) (supportData M)
    (fun _ => rfl)
  unfold run decode
  simp only [hs,label_eq,cells_eq]
  rfl

end FiveFourth
