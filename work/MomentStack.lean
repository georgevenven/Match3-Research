import MomentMatch
import DigitStack

/-!
Three vector-valued branches use two successive multi-head matrices.
All data passed to the second encoder and to the decoder are row-local.
-/
noncomputable section
namespace MomentStack
open MatrixHeads ChannelIdentity ChannelNetwork WireCount
open ChannelMatrix (lift)
open SparseLayer Balanced FourierLayer MomentMatch MomentNetwork
open DigitJob (Kind)

variable {N S L : ℕ}
abbrev Row (N S : ℕ) := Kind → Ch (2*S) → Port N N 1
abbrev Results (S L : ℕ) := Kind → Output S L

def pass (mode : Mode) (g : Groups N) (L : ℕ) (X : Fin N → Row N S) (i : Fin N) :
    Results S L :=
  let R := (2:ℝ)^L
  let raw := ChannelBatch.run mode R
    (fun h t => lift (none : Ch (2*S)) (MatrixHeads.Q N R h t))
    (fun h t => lift (none : Ch (2*S)) (MatrixHeads.K h t))
    (fun h o => lift o.1 (route W h o.2))
    (fun j u p => embed g L (X u j p.1) p.2)
  fun j a o => raw i (j,a,o) + ChannelLayer.adjust mode o

theorem pass_eq (mode : Mode) (g : Groups N) (L : ℕ) (X : Fin N → Row N S)
    (i : Fin N) (j : Kind) :
    pass mode g L X i j = ChannelNetwork.pass mode g L none (fun u => X u j) i := by
  funext a o
  simp only [pass,ChannelBatch.realize]
  rfl

def source : Kind → ℕ → ℕ
  | .other => twice
  | _ => id

def target : Kind → ℕ → ℕ
  | .target => twice
  | _ => id

def start (p S : ℕ) (pos : Fin N) (x : ℕ) : Row N S :=
  fun j => firstPort 1 pos (fun _ => x) (addr N (source j x))
    (WeightedEngine.payload p (2*S) (source j x))

def localRow [NeZero N] (g : Groups N) (p : ℕ) (z : Results S L) : Row N S :=
  fun j => secondPort g none (fun t => addr N (target j (t none)))
    (WeightedEngine.combine L (weights p (2*S) (decide (j = .all)))) (z j)

def decode (g : Groups N) (d : Bool) (M p : ℕ) (y : Results S L) :=
  let a := metadata (y .all) none
  let n := value M p g id (y .all)
  if d then
    let u := value M p g twice (y .target)
    let v := value M p g id (y .other)
    n + 2*(if (a+a+a)%M = 0 then 1 else 0) - (u*2+v)
  else n

def run [NeZero N] (mode : Mode) (g : Groups N) (d : Bool) (M L p S : ℕ)
    (pos : Fin N → Fin N) (x : Fin N → ℕ) (i : Fin N) :=
  let z := pass mode g L (fun j => start p S (pos j) (x j))
  let y := pass mode g L (fun j => localRow g p (z j))
  decode g d M p (y i)

theorem eq_solve [NeZero N] (mode : Mode) (g : Groups N) (d : Bool)
    (M L p S : ℕ) (pos : Fin N → Fin N) (x : Fin N → ℕ) :
    run mode g d M L p S pos x = solve mode g d M L p S pos x := by
  funext i
  simp only [run,decode,pass_eq,localRow]
  rfl

end MomentStack
