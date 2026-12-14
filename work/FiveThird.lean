import FiveWire

/-!
Matrix realization of layer three (`MeanCells.third`).
-/
noncomputable section
namespace FiveThird
open FiveWire SparseRank SparseAlgorithm FourierLayer

def enc (W : ℕ) (s : State) : Bool → FiveWire.Port W
  | false => FiveWire.keep s (fun _ _ => 0)
  | true =>
      ⟨0, 0, true, data (fun _ => 0) ![
        fun g => if s.r = BlockShape.top s.D g then 1 else 0,
        fun g => if s.r = BlockShape.top s.D g then s.tok else 0,
        fun g => if g = s.group then 1 else 0
      ] (fun _ _ => 0)⟩

def decode (N : ℕ) (y : Reply Bool (limit N)) : MeanCells.Work :=
  ⟨⟨state y false,
    FiveWire.extract fun t =>
      MeanOps.nearest ((N : ℝ) * y (true, slot 1 t)) /
      MeanOps.nearest ((N : ℝ) * y (true, slot 0 t))⟩,
   FiveWire.extract fun t => MeanOps.nearest ((N : ℝ) * y (true, slot 2 t))⟩

def run {N : ℕ} (mode : Mode) (L : ℕ) (w : Fin N → State) (i : Fin N) :=
  decode N (layer mode L (enc (limit N)) w i)

theorem run_eq {N : ℕ} (mode : Mode) (L : ℕ) (w : Fin N → State) :
    run mode L w = MeanCells.third mode L w := by
  funext i
  unfold run decode MeanCells.third
  congr 1
  · congr 1
    · exact FiveWire.state_eq mode L (enc (limit N)) w i false id (fun _ _ _ => 0) (fun _ => rfl)
    · refine FiveWire.extract_eq _ _ fun t => ?_
      simp only [FiveWire.coord, enc, data, slot, MeanCells.cap, MeanCells.cell, MeanOps.sumAt,
        decide_eq_true_eq]
      rfl
  · refine FiveWire.extract_eq _ _ fun t => ?_
    simp only [FiveWire.coord, enc, data, slot, MeanCells.headcount, MeanOps.sumAt]
    rfl

end FiveThird
