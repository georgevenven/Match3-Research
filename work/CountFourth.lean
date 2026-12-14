import JobCells
import CountAux
import CountLast
import Mathlib.Tactic.FinCases

/-!
The fourth matrix has 33 heads. The decoder reads 27 candidate blocks
and uses the five additional heads for counts and addressing.
-/
noncomputable section
namespace CountFourth
open Finset FiveWire FourierLayer MeanOps MeanCells SparseAlgorithm SparseRank SparseCells
open SparseCheck BlockShape BlockIndex BlockChain Multiplicity
variable {N W L M : ℕ}
local instance : Inhabited Cell := ⟨⟨0,0⟩⟩

abbrev Head := FiveFourth.Head ⊕ CountAux.Head

def enc (M W : ℕ) (s : Work) : Head → FiveWire.Port W :=
  Sum.elim (FiveFourth.enc M W s) (CountAux.enc M W s)

def main (y : Reply Head W) : Reply FiveFourth.Head W := fun p => y (.inl p.1,p.2)
def extra (y : Reply Head W) : Reply CountAux.Head W := fun p => y (.inr p.1,p.2)

theorem main_eq (mode : Mode) (M L W : ℕ) (w : Fin N → Work) (i : Fin N) :
    main (layer mode L (enc M W) w i) = layer mode L (FiveFourth.enc M W) w i := by
  funext ⟨h,o⟩
  rw [main,coord,coord]
  rfl

theorem extra_eq (mode : Mode) (M L W : ℕ) (w : Fin N → Work) (i : Fin N) :
    extra (layer mode L (enc M W) w i) = layer mode L (CountAux.enc M W) w i := by
  funext ⟨h,o⟩
  rw [extra,coord,coord]
  rfl

def label (y : Reply FiveFourth.Head W) (l : Lane) := nearest (y (none,aux l none))

def jobOf (y : Reply FiveFourth.Head W) (z : Reply CountAux.Head W) (l : Lane) : Triple :=
  ⟨label y l, CountAux.labelB z l, CountAux.labelC z l⟩

def decode (d : Bool) (M N : ℕ) (u : Reply Head (limit N)) : CountLast.Packet :=
  let y := main u
  let z := extra u
  let s := state y none
  ⟨s,label y,CountAux.pop N z,fun l => FiniteSlots.cut (limit N) fun t =>
    CountJob.work d M s.D s.r l (jobOf y z l)
      (FiveFourth.cells y l 0) (FiveFourth.cells y l 1) (FiveFourth.cells y l 2) t *
        (JobTotal.scale N / CountAux.copies z)⟩

def run (mode : Mode) (d : Bool) (M L : ℕ) (w : Fin N → Work) (i : Fin N) :=
  decode d M N (layer mode L (enc M (limit N)) w i)

def packet (d : Bool) (M L : ℕ) (x : Fin N → ℕ) (i : Fin N) : CountLast.Packet :=
  ⟨ranked x i,fun l => (assigned M x i l).a,
    fun l => population (ranked x i).group (fun j => (assigned M x j l).a),
    fun l => FiniteSlots.cut (limit N) fun t =>
      JobCells.result d M L x (x i) l t * (JobTotal.scale N / mult x (x i))⟩

variable [NeZero N]

theorem main_data (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hb : ∀ i, x i ≤ 2^L) (M : ℕ) (i : Fin N) :
    let y := layer mode L (FiveFourth.enc M (limit N)) (planned x) i
    state y none = ranked x i ∧ ∀ l,
      label y l = (assigned M x i l).a ∧
      ∀ r, FiveFourth.cells y l r =
        FiniteSlots.cut (limit N) (block L (ranked x) (FiveFourth.fieldOf r (assigned M x i l))) := by
  intro y
  have hs := state_eq mode L (FiveFourth.enc M (limit N)) (planned x) i none
    (fun s => s.p.info) (FiveFourth.supportData M) (fun _ => rfl)
  change state y none = MeanCells.retain mode L (ranked x) i at hs
  rw [MeanCells.retain_eq mode hl hn x hb] at hs
  have hG : groups #(support x) ≤ 2^L :=
    (Nat.sqrt_le_self _).trans ((support_le x).trans hn)
  refine ⟨hs,fun l => ⟨?_,fun r => ?_⟩⟩
  · unfold label y
    rw [FiveFourth.label_eq,show MeanRoute.tok (planned x) = x by rfl]
    have hv (j) : MeanRoute.req M (planned x) l Triple.a j ≤ 2^L := by
      rw [MeanRoute.req,request_eq]
      exact (in_bounds M x j l).1.le.trans hG
    rw [copy_eq mode hl hn _ _ i hv (MeanRoute.same M x l Triple.a i)]
    exact congrArg Triple.a (request_eq M x i l)
  · have hv (j) : MeanRoute.req M (planned x) l (FiveFourth.fieldOf r) j < groups #(support x) := by
      rw [MeanRoute.req,request_eq]
      obtain ⟨ha,hb',hc⟩ := in_bounds M x j l
      fin_cases r
      · exact ha
      · exact hb'
      · exact hc
    unfold y
    rw [FiveFourth.cells_eq,MeanRoute.fetch_eq mode hl hn x hb i _ hv
      (MeanRoute.same M x l _ i),MeanRoute.req,request_eq]

theorem run_eq (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hb : ∀ i, x i ≤ 2^L) (d : Bool) (M : ℕ) :
    run mode d M L (planned x) = packet d M L x := by
  funext i
  obtain ⟨hs,hy⟩ := main_data mode hl hn x hb M i
  obtain ⟨hm,hz⟩ := CountAux.correct mode hl hn x hb M i
  let y := layer mode L (FiveFourth.enc M (limit N)) (planned x) i
  let z := layer mode L (CountAux.enc M (limit N)) (planned x) i
  have hj (l : Lane) : jobOf y z l = assigned M x i l := by
    unfold jobOf y z
    rw [(hy l).1,(hz l).1,(hz l).2.1]
  have he : label y = fun l => (assigned M x i l).a := funext fun l => (hy l).1
  have hp : CountAux.pop N z = fun l =>
      population (ranked x i).group (fun j => (assigned M x j l).a) := funext fun l => (hz l).2.2
  dsimp only [run,decode,packet]
  rw [main_eq,extra_eq,hs,hm]
  dsimp only [y,z] at hj he hp
  rw [he,hp]
  congr 1
  funext l t
  by_cases ht : t < limit N
  · have he' (f : ℕ → ℕ) : FiniteSlots.cut (limit N) f t = f t := if_pos ht
    rw [he',he',hj,(hy l).2,(hy l).2,(hy l).2]
    rw [show (ranked x i).D = #(support x) by rfl,JobCells.cut _ _ _ _ _ _ _ _ _ (block_bounds x).2 ht]
    rfl
  · simp only [FiniteSlots.cut,if_neg ht]

end CountFourth
