import RankInit
import CountStage

/-! Compress a bank of fixed-width slots by identifying all columns
in a constant suffix. The resulting projection has the smaller width.
Arbitrary local decoders can use the original column numbers. -/
noncomputable section
namespace TrimWire
open Finset FiveWire FourierLayer
variable {N W K : ℕ} {H X : Type} [Fintype H] [DecidableEq H]

def choose (K : ℕ) (c : Col W) : Col K :=
  match c with
  | .inl r => field r
  | .inr (.inl (r,t)) =>
    if h : t.val < K then slot r ⟨t,h⟩
    else if hk : 0 < K then slot r ⟨K-1,by omega⟩ else field 0
  | .inr (.inr (l,r)) => aux l r

def trim (W : ℕ) (enc : X → H → Port K) (x : X) (h : H) : Port W :=
  let p := enc x h
  ⟨p.query,p.key,p.live,fun c => p.value (choose K c)⟩

def output (W : ℕ) (mode : Mode) (L : ℕ) (enc : X → H → Port K) (x : Fin N → X)
    (i : Fin N) : Reply H K :=
  let y := layer mode L (trim W enc) x i
  fun a => y (a.1,choose W a.2)

theorem coord_eq (W : ℕ) (mode : Mode) (L : ℕ) (enc : X → H → Port K)
    (x : Fin N → X) (i : Fin N) (h : H) (c : Col K) :
    output W mode L enc x i (h,c) = layer mode L enc x i (h,choose K (choose W c)) := by
  unfold output
  dsimp only
  rw [coord,coord]
  rfl

theorem small (mode : Mode) (L : ℕ) (enc : X → H → Port K) (x : Fin N → X)
    (i : Fin N) (h : H) (r : Fin 3) (t : Fin K) (ht : t.val < W) :
    output W mode L enc x i (h,slot r t) = layer mode L enc x i (h,slot r t) := by
  rw [coord_eq]
  simp [choose,slot,ht]

def Flat (B : ℕ) (p : Port K) :=
  ∀ (r : Fin 3) (t u : Fin K), B ≤ t.val → B ≤ u.val →
    p.value (slot r t) = p.value (slot r u)

theorem exact {B : ℕ} (mode : Mode) (L : ℕ) (enc : X → H → Port K) (x : Fin N → X)
    (hf : ∀ j h, Flat B (enc (x j) h)) (i : Fin N) :
    output (B+1) mode L enc x i = layer mode L enc x i := by
  funext ⟨h,c⟩
  rcases c with r|⟨r,t⟩|⟨l,r⟩
  · rw [coord_eq]; rfl
  · change output _ _ _ _ _ _ (h,slot r t) = _
    by_cases ht : t.val < B+1
    · exact small mode L enc x i h r t ht
    have hb : B < K := by omega
    have he : choose K (choose (B+1) (slot r t)) = slot r ⟨B,hb⟩ := by
      simp [choose,slot,ht,hb]
    rw [coord_eq,he]
    change _ = layer mode L enc x i (h,slot r t)
    rw [coord,coord]
    congr 1
    exact funext fun j => hf j h r _ t le_rfl (by omega)
  · rw [coord_eq]; rfl

end TrimWire
