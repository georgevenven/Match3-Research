import FiveWire

/-!
A base-A digit per source and query. Head none carries the token. Each
other head reads two histograms on a single prefix, one ordinary and
one reweighted. Every access uses an explicit finite coordinate.
-/
noncomputable section
namespace FiveRank
open FiveWire SparseRank SparseAlgorithm FourierLayer RadixOrder MeanOps Finset
variable {N A H W : ℕ}
abbrev Head (H : ℕ) := Option (Fin H)

def enc (N A H W : ℕ) (s : Input) : Head H → FiveWire.Port W
  | none => ⟨s.tok,s.tok,true,data (fun _ => s.tok) (fun _ _ => 0) (fun _ _ => 0)⟩
  | some u =>
    let p := pref A s.tok (u.val+1)
    ⟨p,p,true,data (fun _ => 0) (fun r b =>
      if digit A s.tok u.val = b then (if r = 0 then 1 else (N+1)/s.copies) else 0)
        (fun _ _ => 0)⟩

def token (y : Reply (Head H) W) := nearest (y (none,field 0))
def atCell (y : Reply (Head H) W) (u : ℕ) (r : Fin 3) (b : ℕ) : ℝ :=
  if hu : u < H then extract (fun t : Fin W => y (some ⟨u,hu⟩,slot r t)) b else 0

def down (N A : ℕ) (y : Reply (Head H) W) (z : ℕ) : ℕ → ℕ
  | 0 => N
  | s+1 =>
    let u := H-(s+1)
    nearest ((down N A y z s:ℝ)*atCell y u 0 (digit A z u))

def hist (N A : ℕ) (y : Reply (Head H) W) (z u b : ℕ) :=
  IntegerHistogram.decode (N+1) (nearest ((down N A y z (H-(u+1)):ℝ) * atCell y u 1 b))

def one (N A : ℕ) (y : Reply (Head H) W) : Input :=
  ⟨token y,down N A y (token y) H⟩

def two (N A : ℕ) (y : Reply (Head H) W) : State :=
  let z := token y
  let f := hist N A y z
  ⟨z,∑ j ∈ range H, ∑ b ∈ range (digit A z j), f j b, ∑ b ∈ range A, f (H-1) b⟩

def first (mode : Mode) (L A H : ℕ) (x : Fin N → ℕ) (i : Fin N) : Input :=
  one N A (layer mode L (enc N A H (limit N)) (fun j => ⟨x j,0⟩) i)
def second (mode : Mode) (L A H : ℕ) (w : Fin N → Input) (i : Fin N) : State :=
  two N A (layer mode L (enc N A H (limit N)) w i)
def run (mode : Mode) (L A H : ℕ) (x : Fin N → ℕ) :=
  second mode L A H (first mode L A H x)

theorem tok_eq (mode : Mode) (L A H W : ℕ) (w : Fin N → Input) (i : Fin N) :
    token (layer mode L (enc N A H W) w i) =
      copy mode L (fun j => (w j).tok) (fun j => (w j).tok) i := by
  rw [token,coord]
  rfl

theorem cell_eq (mode : Mode) (L : ℕ) (A : ℕ) (w : Fin N → Input) (i : Fin N)
    (u b : ℕ) (hu : u < H) (hb : b < W) (r : Fin 3) :
    atCell (layer mode L (enc N A H W) w i) u r b =
    let p := MeanRank.key A (fun j => (w j).tok) (u+1)
    MeanOps.read mode L (p i) p (live N) (fun j =>
      if digit A (w j).tok u = b then (if r = 0 then 1 else (N+1)/(w j).copies) else 0) := by
  rw [atCell,dif_pos hu,extract,dif_pos hb,coord]
  rfl

theorem down_eq (mode : Mode) (L : ℕ) (ha : 0 < A) (hw : A ≤ W)
    (w : Fin N → Input) (i : Fin N) (z s : ℕ) (hs : s ≤ H) :
    down N A (layer mode L (enc N A H W) w i) z s =
      MeanRank.descend mode L A H (fun j => (w j).tok) i z s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let u := H-(s+1)
    have hb : digit A z u < W := (Nat.mod_lt _ ha).trans_le hw
    rw [down,ih (by omega)]
    rw [cell_eq mode L A w i u _ (by unfold u; omega) hb]
    rfl

theorem first_eq (mode : Mode) (L H : ℕ) (ha : 0 < A) (hw : A ≤ limit N)
    (x : Fin N → ℕ) : first mode L A H x = MeanRank.first mode L A H x := by
  funext i
  rw [first,one,tok_eq,down_eq mode L ha hw _ _ _ H le_rfl]
  rfl

theorem hist_eq (mode : Mode) (L : ℕ) (ha : 0 < A) (hw : A ≤ W)
    (w : Fin N → Input) (i : Fin N) (z u b : ℕ) (hu : u < H) (hb : b < A) :
    hist N A (layer mode L (enc N A H W) w i) z u b =
    MeanRank.hist mode L A H w i z u b := by
  rw [hist,down_eq mode L ha hw _ _ _ _ (Nat.sub_le _ _),cell_eq mode L A w i u b hu (hb.trans_le hw)]
  rfl

theorem second_eq (mode : Mode) (L : ℕ) (ha : 0 < A) (hw : A ≤ limit N)
    (hh : 0 < H) (w : Fin N → Input) :
    second mode L A H w = MeanRank.second mode L A H w := by
  funext i
  unfold second two MeanRank.second
  dsimp only
  rw [tok_eq]
  congr 1
  · exact sum_congr rfl fun u hu => sum_congr rfl fun b hb =>
      hist_eq mode L ha hw w i _ u b (mem_range.mp hu) ((mem_range.mp hb).trans (Nat.mod_lt _ ha))
  · exact sum_congr rfl fun b hb =>
      hist_eq mode L ha hw w i _ (H-1) b (by omega) (mem_range.mp hb)

theorem run_eq (mode : Mode) (L : ℕ) (ha : 0 < A) (hw : A ≤ limit N) (hh : 0 < H)
    (x : Fin N → ℕ) : run mode L A H x = MeanRank.rows mode L A H x := by
  rw [run,first_eq mode L H ha hw,second_eq mode L ha hw hh]; rfl

end FiveRank
