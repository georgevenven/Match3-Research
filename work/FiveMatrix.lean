import FiveRank
import FiveThird
import FiveFourth
import FiveLast

/-!
End-to-end implementation. The only cross-row operations here are
five calls to FiveWire.layer. Each uses fixed sparse Q,K,V projections
and a decoder shared across rows. No token index enters a row map.
-/
noncomputable section
namespace FiveMatrix
open FiveWire SparseAlgorithm SparseRank FourierLayer SparseCheck
variable {N M L A H : ℕ}

def run (mode : Mode) (d : Bool) (M L A H : ℕ) (x : Fin N → ℕ) :=
  FiveLast.run mode L (FiveFourth.run mode d M L
    (FiveThird.run mode L (FiveRank.run mode L A H x)))

theorem correct [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L)
    (ha : 0 < A) (hw : A ≤ limit N) (hh : 0 < H) (hm : M ≤ A^H) (hb : M ≤ 2^L)
    (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    run mode d M L A H x i ↔ matchAt d M x i := by
  have hn' : N ≤ 2^L := by omega
  have hb' (j) := ((hx j).trans_le hb).le
  rw [run,FiveRank.run_eq mode L ha hw hh,MeanRank.rows_eq mode hl hn ha hh x
    (fun j => (hx j).trans_le hm) hb',FiveThird.run_eq,MeanCells.third_eq mode hl hn' x hb',
    FiveFourth.run_eq, MeanRoute.fourth_eq mode hl hn' x hb',
    FiveLast.run_eq mode hl hn' x hb', SparseCheck.correct hl hn' d x hx]

theorem polynomial [NeZero N] {e : ℕ} (mode : Mode) (he : 0 < e) (hm : M ≤ N^e)
    (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    run mode d M (bits N M) (radix N) (2*e) x i ↔ matchAt d M x i := by
  have h := hm.trans (Nat.pow_le_pow_left (base N).le e)
  rw [← pow_mul] at h
  exact correct mode (parameters N M).1 (MeanFive.enough N M) (Nat.succ_pos _)
    (by unfold limit; omega) (by omega) h (parameters N M).2.2 d x hx i

theorem cubic [NeZero N] (mode : Mode) (d : Bool) (x : Fin N → ℕ)
    (hx : ∀ i, x i < N^3) (i : Fin N) :
    run mode d (N^3) (bits N (N^3)) (radix N) 6 x i ↔ matchAt d (N^3) x i :=
  polynomial (e:=3) mode (by decide) le_rfl d x hx i

theorem quartic [NeZero N] (mode : Mode) (d : Bool) (x : Fin N → ℕ)
    (hx : ∀ i, x i < N^4) (i : Fin N) :
    run mode d (N^4) (bits N (N^4)) (radix N) 8 x i ↔ matchAt d (N^4) x i :=
  polynomial (e:=4) mode (by decide) le_rfl d x hx i

def heads (H : ℕ) := max (max (Fintype.card (FiveRank.Head H)) (Fintype.card Bool))
                            (max (Fintype.card FiveFourth.Head) (Fintype.card FiveLast.Head))

def width (N H : ℕ) :=
  let row := fun (X : Type) [Fintype X] => Fintype.card (GatherMatrix.Feature X (Col (limit N)))
  max (max (row (FiveRank.Head H)) (row Bool))
    (max (row FiveFourth.Head) (row FiveLast.Head))

theorem dimensions (N : ℕ) (hh : H ≤ 27) :
    heads H = 28 ∧ width N H = 28 * (3 * limit N + 45) := by
  have h₁ : Fintype.card (FiveRank.Head H) = H+1 := by simp [FiveRank.Head]
  have h₂ : Fintype.card FiveFourth.Head = 28 := by
    simp [FiveFourth.Head,BlockChain.Lane]
  have h₃ : Fintype.card FiveLast.Head = 19 := by
    simp [FiveLast.Head,BlockChain.Lane]
  have h₄ : H+1 ≤ 28 := by omega
  unfold heads width
  dsimp only
  simp only [GatherMatrix.dimension,FiveWire.card,h₁,h₂,h₃,Fintype.card_bool]
  have h₅ := Nat.mul_le_mul_right (6+(3*limit N+39)) h₄
  omega

def cost (N M H : ℕ) := width N H * (768*bits N M) * heads H * 5

theorem resource (N M : ℕ) (hh : H ≤ 27) :
    cost N M H = 3010560 * (3 * limit N + 45) * bits N M := by
  rw [cost,(dimensions N hh).1,(dimensions N hh).2]
  ring

end FiveMatrix
