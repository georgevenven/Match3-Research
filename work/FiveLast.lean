import FiveWire

/-!
The final layer realizes `MeanFive.finish` on the finite wire format.
One copy head keeps the row state so its slot offset can be read back,
and the eighteen lane-route heads deliver the masked flag signals.
-/
noncomputable section
namespace FiveLast
open FiveWire SparseRank SparseAlgorithm FourierLayer SparseRoute BlockChain

abbrev Head := Option (Lane × Bool)

def enc (W : ℕ) (s : Packet) : Head → FiveWire.Port W
  | none => FiveWire.keep s.info (fun _ _ => 0)
  | some (l, b) =>
      let ok := decide (decide (s.info.r = 0) = b)
      ⟨s.info.group, s.label l, ok,
        data (fun _ => 0)
          ![fun t => if ok then s.flag l t else 0, fun _ => 0, fun _ => 0]
          (fun _ _ => 0)⟩

def decode (N : ℕ) (y : Reply Head (limit N)) : Prop :=
  let t := (state y none).off
  if ht : t < limit N then
    ∃ (l : Lane) (b : Bool), 1 / 2 < (N : ℝ) * y (some (l, b), slot 0 ⟨t, ht⟩)
  else
    False

def run {N : ℕ} (mode : Mode) (L : ℕ) (w : Fin N → Packet) (i : Fin N) :=
  decode N (layer mode L (enc (limit N)) w i)

theorem run_eq {N L : ℕ} [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hb : ∀ i, x i ≤ 2^L) (d : Bool) (M : ℕ) (i : Fin N) :
    run mode L (MeanRoute.trim (flags d M L x)) i ↔ SparseCheck.accepts d M L x i := by
  let w := MeanRoute.trim (flags d M L x)
  rw [← MeanFive.finish_eq mode hl hn x hb d M i]
  have hs : state (layer mode L (enc (limit N)) w i) none =
      MeanCells.retain mode L (fun j => (w j).info) i :=
    state_eq mode L (enc (limit N)) w i none Packet.info (fun _ _ _ => 0) (fun _ => rfl)
  have hr : MeanCells.retain mode L (fun j => (w j).info) i = ranked x i := by
    change MeanCells.retain mode L (ranked x) i = ranked x i
    rw [MeanCells.retain_eq mode hl hn x hb]
  have ht : (state (layer mode L (enc (limit N)) w i) none).off < limit N := by
    rw [hs, hr]
    exact FiniteSlots.off_lt x i
  unfold run decode MeanFive.finish
  dsimp only
  rw [dif_pos ht]
  refine exists_congr fun l => exists_congr fun b => ?_
  rw [coord]
  dsimp only [enc, data, slot]
  rw [hs]
  rfl

end FiveLast
