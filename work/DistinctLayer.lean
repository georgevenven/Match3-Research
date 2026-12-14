import NewtonError
import DistinctIdentity
import OrderCertificate

/-!
A direct two-layer implementation of distinct matching. The order slots t
and physical frequency slots c share one row vector. No extra input rows
are used. The second-layer values are computed by the same local map at
every row from that row's first-layer outputs alone.
-/
noncomputable section
namespace DistinctLayer
open Finset Balanced MatrixHeads WireCount FourierLayer DistinctIdentity Packed

variable {N M C d L : ℕ}

abbrev lanes (d C : ℕ) := (d+1)*C

def pack (t : Fin (d+1)) (c : Fin C) : Fin (lanes d C) :=
  finProdFinEquiv (t,c)

def order (d C : ℕ) (s : Fin (lanes d C)) : Fin (d+1) :=
  ((finProdFinEquiv.symm s) : Fin (d+1) × Fin C).1

def lane (d C : ℕ) (s : Fin (lanes d C)) : Fin C :=
  ((finProdFinEquiv.symm s) : Fin (d+1) × Fin C).2

@[simp] theorem order_pack (t : Fin (d+1)) (c : Fin C) :
    order d C (pack t c) = t := by simp [order,pack]
@[simp] theorem lane_pack (t : Fin (d+1)) (c : Fin C) :
    lane d C (pack t c) = c := by simp [lane,pack]

def start (d C : ℕ) (i : Fin N) (x : ZMod M) : Port N M (lanes d C) where
  pos := i
  tok := x.val
  query := fun s => shift (order d C s).val (indexOf i (lane d C s) : ZMod M)
  source := fun _ => x
  val := fun _ => 1

def powers (g : Groups N) (d C : ℕ) (z : Out (lanes d C) L → ℝ) (c : Fin C) (t : ℕ) : ℂ :=
  if h : t < d+1 then Transformer.decodeBank g z (pack (d:=d) ⟨t,h⟩ c) else 0

def localMap [NeZero N] (M : ℕ) (g : Groups N) (d C : ℕ) (z : Out (lanes d C) L → ℝ) :
    Port N M (lanes d C) where
  pos := Transformer.address ⌊z (none,0)⌋₊
  tok := ⌊z (none,1)⌋₊
  query := fun s => shift (order d C s).val (⌊z (none,1)⌋₊ : ZMod M)
  source := fun s => ((⌊z (none,0)⌋₊ + (lane d C s).val*N : ℕ) : ZMod M)
  val := fun s => if ⌊z (none,0)⌋₊ + (lane d C s).val*N < M then
    Newton.compute ((2:ℝ)^L) (powers g d C z (lane d C s)) (d-(order d C s).val) else 0

def middle [NeZero N] (mode : Mode) (g : Groups N) (L d C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  localMap M g d C (attend mode g L (fun j => start d C j (x j)) i)

def read (M : ℕ) (g : Groups N) (d C : ℕ) (z : Out (lanes d C) L → ℝ) (t : Fin (d+1)) :=
  Grid.qc ((2:ℝ)^L) ((∑ c : Fin C, Transformer.decodeBank g z (pack t c)) / (M:ℂ))

def result [NeZero N] (mode : Mode) (g : Groups N) (L d C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  let z := attend mode g L (middle mode g L d C x) i
  ∑ t : Fin (d+1), (-1:ℂ)^t.val * read M g d C z t

/-- Extensional descriptions used in the proof, not additional inputs. -/
def estimate (mode : Mode) (g : Groups N) (L d : ℕ) (x : Fin N → ZMod M)
    (r : ZMod M) (t : ℕ) : ℂ :=
  if t < d+1 then bank mode g L (shift t r) x (fun _ => 1) else 0

def coeff (mode : Mode) (g : Groups N) (L d : ℕ) (x : Fin N → ZMod M)
    (t : Fin (d+1)) (r : ZMod M) : ℂ :=
  Newton.compute ((2:ℝ)^L) (estimate mode g L d x r) (d-t.val)

def ports (mode : Mode) (g : Groups N) (L d C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :
    Port N M (lanes d C) where
  pos := i
  tok := (x i).val
  query := fun s => shift (order d C s).val (x i)
  source := fun s => (indexOf i (lane d C s) : ZMod M)
  val := fun s => if indexOf i (lane d C s) < M then
    coeff mode g L d x (order d C s) (indexOf i (lane d C s) : ZMod M) else 0

theorem start_valid [NeZero M] (hL : 2 ≤ L) (hm : M ≤ 2^L) (d C : ℕ)
    (x : Fin N → ZMod M) : Reachable.Valid L (fun i => start d C i (x i)) :=
  ⟨fun _ => rfl, fun i => (ZMod.val_lt (x i)).le.trans hm, fun i _ => MatchK.ones hL i⟩

theorem powers_eq (mode : Mode) (g : Groups N) (L d C : ℕ) (x : Fin N → ZMod M)
    (i : Fin N) (c : Fin C) :
    powers g d C (attend mode g L (fun j => start d C j (x j)) i) c =
      estimate mode g L d x (indexOf i c : ZMod M) := by
  have hp : ∀ j, (start d C j (x j)).pos = j := fun _ => rfl
  funext t
  by_cases h : t < d+1
  · simp only [powers, dif_pos h, estimate, if_pos h, decode mode g L _ hp]
    simp only [start, order_pack, lane_pack]
  · simp [powers,estimate,h]

theorem middle_eq [NeZero N] [NeZero M] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (d C : ℕ) (x : Fin N → ZMod M) :
    middle mode g L d C x = ports mode g L d C x := by
  have hs := start_valid hL hm d C x
  have hp (i : Fin N) := (FourierLayer.copy mode g hL hn _ hs i).1
  have ht (i : Fin N) := (FourierLayer.copy mode g hL hn _ hs i).2
  funext i
  simp only [middle, localMap, hp, ht, Transformer.address_val, powers_eq]
  simp only [start, ZMod.natCast_zmod_val]
  rfl

theorem read_eq [NeZero N] [NeZero M] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (d C : ℕ) (x : Fin N → ZMod M)
    (i : Fin N) (t : Fin (d+1)) :
    read M g d C (attend mode g L (middle mode g L d C x) i) t =
      Grid.qc ((2:ℝ)^L) ((∑ c : Fin C,
        Spectral.slot mode g L (shift t.val (x i)) (coeff mode g L d x t) c) / (M:ℂ)) := by
  have hp : ∀ j, (ports mode g L d C x j).pos = j := fun _ => rfl
  rw [middle_eq mode g hL hn hm]
  simp only [read,decode mode g L _ hp]
  simp only [ports, order_pack, lane_pack]
  rfl

end DistinctLayer
