import DigitNetwork
import ChannelBatch

/-!
The nine jobs are simultaneous. Each call to pass below is a single
multi-head matrix, using one independent family of scores per job.
-/
noncomputable section
namespace DigitStack
open MatrixHeads ChannelIdentity ChannelNetwork ChannelFilter WireCount
open ChannelMatrix (lift)
open SparseLayer Balanced FourierLayer DigitNetwork DigitJob

variable {N K L : ℕ}

abbrev Row (N K : ℕ) := Jobs → Ch K → Port N (3*N) 3

def pass (mode : Mode) (g : Groups N) (L : ℕ) (X : Fin N → Row N K) (i : Fin N) :
    Results K L :=
  let R := (2:ℝ)^L
  let raw := ChannelBatch.run mode R
    (fun h t => lift (none : Ch K) (MatrixHeads.Q (3*N) R h t))
    (fun h t => lift (none : Ch K) (MatrixHeads.K h t))
    (fun h o => lift o.1 (route W h o.2))
    (fun j u p => embed g L (X u j p.1) p.2)
  fun j a o => raw i (j,a,o) + ChannelLayer.adjust mode o

theorem pass_eq (mode : Mode) (g : Groups N) (L : ℕ) (X : Fin N → Row N K)
    (i : Fin N) (j : Jobs) :
    pass mode g L X i j = ChannelNetwork.pass mode g L none (fun u => X u j) i := by
  funext a o
  simp only [pass,ChannelBatch.realize]
  rfl

def start [NeZero K] (pos : Fin N) (t : Info K) : Row N K :=
  fun j => firstPort 3 pos t (key N j.2 (t none)) (point (color N t))

def localRow [NeZero N] (g : Groups N) (Q : ℕ) (z : Results K L) : Row N K :=
  fun j => secondPort g none (query N j.1 j.2)
    (fun t => combine L (test Q j.1 j.2 (dict t))) (z j)

def run [NeZero N] [NeZero K] (mode : Mode) (g : Groups N) (d : Bool)
    (L Q : ℕ) (pos : Fin N → Fin N) (T : Fin N → Info K) (i : Fin N) :=
  let z := pass mode g L (fun j => start (pos j) (T j))
  let y := pass mode g L (fun j => localRow g Q (z j))
  decode g d Q (y i)

theorem eq_solve [NeZero N] [NeZero K] (mode : Mode) (g : Groups N) (d : Bool)
    (L Q : ℕ) (pos : Fin N → Fin N) (T : Fin N → Info K) :
    run mode g d L Q pos T = solve mode g d L Q pos T := by
  funext i
  unfold run solve
  apply congrArg (decode g d Q)
  funext j
  simp only [pass_eq,localRow]
  rfl

end DigitStack
