import MeanFive

/-!
The outer type is the head number. Each head projects three queries,
three keys and one copy of the common finite payload type. No input to a
row decoder is available except this row's output in the matrix layer.
-/
noncomputable section
namespace FiveWire
open BlockChain SparseRank FourierLayer MeanOps

abbrev Col (W : ℕ) := Fin 3 ⊕ (Fin 3 × Fin W) ⊕ (Lane × Option (Fin 3))
abbrev Reply (H : Type) (W : ℕ) := H × Col W → ℝ
variable {N L W : ℕ} {H X : Type} [Fintype H] [DecidableEq H]

structure Port (W : ℕ) where
  query : ℕ
  key : ℕ
  live : Bool
  value : Col W → ℕ

def field (r : Fin 3) : Col W := .inl r
def slot (r : Fin 3) (t : Fin W) : Col W := .inr (.inl (r,t))
def aux (l : Lane) (r : Option (Fin 3)) : Col W := .inr (.inr (l,r))

def data (s : Fin 3 → ℕ) (f : Fin 3 → ℕ → ℕ)
    (g : Lane → Option (Fin 3) → ℕ) : Col W → ℕ
  | .inl r => s r
  | .inr (.inl (r,t)) => f r t.val
  | .inr (.inr (l,r)) => g l r

def layer (mode : Mode) (L : ℕ) (enc : X → H → Port W) (x : Fin N → X) :
    Fin N → Reply H W :=
  matrix mode L (fun i h => (enc (x i) h).query) (fun i h => (enc (x i) h).key)
    (fun i h => (enc (x i) h).live) (fun i h => (enc (x i) h).value)

theorem coord (mode : Mode) (L : ℕ) (enc : X → H → Port W)
    (x : Fin N → X) (i : Fin N) (h : H) (o : Col W) :
    layer mode L enc x i (h,o) = MeanOps.read mode L (enc (x i) h).query
    (fun j => (enc (x j) h).key) (fun j => (enc (x j) h).live)
    (fun j => (enc (x j) h).value o) :=
  MeanOps.realize mode L _ _ _ _ i h o

def keep (s : State) (g : Lane → Option (Fin 3) → ℕ := fun _ _ => 0) : Port W :=
  ⟨s.tok,s.tok,true,data ![s.tok,s.r,s.D] (fun _ _ => 0) g⟩

def state (y : Reply H W) (h : H) : State :=
  ⟨nearest (y (h,field 0)), nearest (y (h,field 1)), nearest (y (h,field 2))⟩

theorem state_eq (mode : Mode) (L : ℕ) (enc : X → H → Port W)
    (x : Fin N → X) (i : Fin N) (h : H) (s : X → State)
    (g : X → Lane → Option (Fin 3) → ℕ) (he : ∀ z, enc z h = keep (s z) (g z)) :
    state (layer mode L enc x i) h = MeanCells.retain mode L (fun j => s (x j)) i := by
  unfold state
  simp only [coord,he]
  rfl

def extract {α : Type} [Inhabited α] (f : Fin W → α) (t : ℕ) : α :=
  if h : t < W then f ⟨t,h⟩ else default

theorem extract_eq {α : Type} [Inhabited α] (f : Fin W → α) (g : ℕ → α)
    (h : ∀ t, f t = g t.val) : extract f = FiniteSlots.cut W g := by
  funext t
  by_cases ht : t < W
  · simp only [extract,FiniteSlots.cut,ht,↓reduceDIte,↓reduceIte,h]
  · simp [extract,FiniteSlots.cut,ht]

theorem card (W : ℕ) : Fintype.card (Col W) = 3*W+39 := by
  simp only [Col,Lane,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  ring

end FiveWire
