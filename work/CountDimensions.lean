import CountStage
noncomputable section
namespace CountDimensions
open SparseAlgorithm FiveWire
variable {H : ℕ}

def heads (H : ℕ) := max (max (Fintype.card (FiveRank.Head H)) (Fintype.card Bool))
                            (max (Fintype.card CountFourth.Head) (Fintype.card CountLast.Head))

def width (N H : ℕ) :=
  let row := fun (X : Type) [Fintype X] => Fintype.card (GatherMatrix.Feature X (Col (limit N)))
  max (max (row (FiveRank.Head H)) (row Bool))
    (max (row CountFourth.Head) (row CountLast.Head))

theorem dimensions (N : ℕ) (hh : H ≤ 32) :
    heads H = 33 ∧ width N H = 33 * (3 * limit N + 45) := by
  have h₁ : Fintype.card (FiveRank.Head H) = H+1 := by simp [FiveRank.Head]
  have h₂ : Fintype.card CountFourth.Head = 33 := by
    simp [CountFourth.Head,FiveFourth.Head,CountAux.Head,BlockChain.Lane]
  have h₃ : Fintype.card CountLast.Head = 10 := by
    simp [CountLast.Head,BlockChain.Lane]
  have h₄ : H+1 ≤ 33 := by omega
  unfold heads width
  dsimp only
  simp only [GatherMatrix.dimension,FiveWire.card,h₁,h₂,h₃,Fintype.card_bool]
  have h₅ := Nat.mul_le_mul_right (6+(3*limit N+39)) h₄
  omega

def cost (N M H : ℕ) := width N H * (768*CountStage.bitsFor N M) * heads H * 5

theorem resource (N M : ℕ) (hh : H ≤ 32) :
    cost N M H = 25090560 * (3 * limit N + 45) * bits N M := by
  rw [cost,CountStage.bitsFor,(dimensions N hh).1,(dimensions N hh).2]
  ring

end CountDimensions
