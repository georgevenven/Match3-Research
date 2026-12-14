import PrefixNetwork

/-! Both attention layers including all prefix checks, with three
independent sets of scores and shared value coordinates at all scales. -/
noncomputable section
namespace PrefixStack
open PrefixCheck PrefixNetwork MatrixHeads ChannelNetwork WireCount
open ChannelMatrix (lift)
open SparseLayer Balanced FourierLayer MomentMatch MomentNetwork
open DigitJob (Kind)
open Finset CountOracle

variable {N M p S H L : ℕ}
abbrev Row (N S H : ℕ) := Kind → Lane S H → Port N N 1

def pass (mode : Mode) (g : Groups N) (L : ℕ) (X : Fin N → Row N S H)
    (i : Fin N) : Responses S H L :=
  let R := (2:ℝ)^L
  let raw := ChannelBatch.run mode R
    (fun h t => lift ((0,none) : Lane S H) (MatrixHeads.Q N R h t))
    (fun h t => lift ((0,none) : Lane S H) (MatrixHeads.K h t))
    (fun h o => lift o.1 (route W h o.2))
    (fun j u p => embed g L (X u j p.1) p.2)
  fun j a o => raw i (j,a,o) + ChannelLayer.adjust mode o

theorem pass_eq (mode : Mode) (g : Groups N) (L : ℕ) (X : Fin N → Row N S H)
    (i : Fin N) (k : Kind) :
    pass mode g L X i k = ChannelNetwork.pass mode g L (0,none) (fun u => X u k) i := by
  funext a o
  simp only [pass,ChannelBatch.realize]
  rfl

def start (p S H : ℕ) (pos : Fin N) (x : ℕ) : Row N S H :=
  fun k => firstPort 1 pos (fun _ => x) (addressAt k x)
    (fun a => WeightedEngine.payload p (2 * cap S) (dropBits k a.1 x) a.2)

def localRow [NeZero N] (g : Groups N) (p : ℕ) (z : Responses S H L) : Row N S H :=
  fun k => secondPort g (0,none) (fun t => question k (t (0,none)))
    (PowerBatch.blend L (weights p (2 * cap S) (decide (k = .all)))) (z k)

def run [NeZero N] (mode : Mode) (g : Groups N) (d : Bool) (M L p S H : ℕ)
    (pos : Fin N → Fin N) (x : Fin N → ℕ) (i : Fin N) :=
  let z := pass mode g L (fun j => start p S H (pos j) (x j))
  let y := pass mode g L (fun j => localRow g p (z j))
  finish g d M p (y i)

theorem run_eq [NeZero N] (mode : Mode) (g : Groups N) (d : Bool)
    (M L p S H : ℕ) (pos : Fin N → Fin N) (x : Fin N → ℕ) (i : Fin N) :
    run mode g d M L p S H pos x i = finish g d M p (parallel mode g L p S H pos x i) := by
  unfold run
  apply congrArg (finish g d M p)
  funext k
  simp only [pass_eq,localRow]
  rfl

theorem correct [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (d : Bool) (cfg : Config N M p (cap S) L) (hM : M ≤ 2^H)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) :
    run mode g d M L p S H pos x i =
      if #(MomentDecode.support x i) ≤ S then some (spec (policy d) M x i) else none := by
  rw [run_eq]
  exact PrefixNetwork.correct mode g d cfg hM pos hp x hx i

end PrefixStack
