import CountFourth
import FiveMatrix

/-!
Five layers of position-free standard dot-product attention with
integer-valued row outputs. Every projection has a finite index type.
The last step compensates for duplicate copies of processor rows.
-/
noncomputable section
namespace CountStage
open Finset FourierLayer CountOracle BlockChain BlockIndex Multiplicity
open SparseAlgorithm SparseRank SparseCheck FiveWire
variable {N M L A H : ℕ}

def bitsFor (N M : ℕ) := 6 * bits N M

theorem parameters (N M : ℕ) :
    let L := bitsFor N M
    2 ≤ L ∧ N+1 ≤ 2^L ∧ M ≤ 2^L ∧ N^2 * JobTotal.scale N ≤ 2^L := by
  let B := bits N M
  have he := MeanFive.enough N M
  obtain ⟨hl,_,hm⟩ := SparseAlgorithm.parameters N M
  have h : 2^B ≤ 2^bitsFor N M := Nat.pow_le_pow_right (by decide) (by unfold B bitsFor; omega)
  refine ⟨by unfold bitsFor; omega,he.trans h,hm.trans h,?_⟩
  calc
    N^2 * JobTotal.scale N ≤ (N+1)^6 := by
      unfold JobTotal.scale
      nlinarith [Nat.zero_le (N^6),Nat.zero_le (N^5),Nat.zero_le (N^4),Nat.zero_le (N^3)]
    _ ≤ (2^B)^6 := Nat.pow_le_pow_left he _
    _ = _ := by unfold B bitsFor; rw [← pow_mul,mul_comm]

variable [NeZero N]

theorem payload (hl : 2 ≤ L) (hn : N ≤ 2^L) (hc : N^2 * JobTotal.scale N ≤ 2^L)
    (d : Bool) (x : Fin N → ℕ) (hx : ∀ j, x j < M) (j : Fin N) (l : Lane) (t : ℕ) :
    (CountFourth.packet d M L x j).send l t ≤ 2^L := by
  simp only [CountFourth.packet,FiniteSlots.cut]
  split
  · exact (Nat.mul_le_mul (JobCells.bounded d hl hn x hx (BlockIndex.mem x j) l t)
      (Nat.div_le_self _ _)).trans hc
  · exact Nat.zero_le _

theorem deliver (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (hb : M ≤ 2^L)
    (hc : N^2 * JobTotal.scale N ≤ 2^L) (d : Bool)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) :
    IntegerHistogram.decode (JobTotal.scale N)
      (CountLast.run mode L (CountFourth.packet d M L x) i) = spec (policy d) M x i := by
  rw [CountLast.run_eq mode hl hn x (fun j => ((hx j).trans_le hb).le) _ (fun _ => rfl)
    (fun _ _ => rfl) (fun j l t _ => payload hl hn hc d x hx j l t),← JobTotal.decode d x hx i]
  apply congrArg (IntegerHistogram.decode _)
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro j _
  have ht : (ranked x i).off < limit N := FiniteSlots.off_lt x i
  simp only [CountFourth.packet,FiniteSlots.cut,if_pos ht]
  rw [← JobCells.routed d hl hn x hx i (x j) l,ite_mul,zero_mul]
  rfl

def run (mode : Mode) (d : Bool) (M L A H : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  IntegerHistogram.decode (JobTotal.scale N) (CountLast.run mode L (CountFourth.run mode d M L
    (FiveThird.run mode L (FiveRank.run mode L A H x))) i)

theorem correct (mode : Mode) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L)
    (ha : 0 < A) (hw : A ≤ limit N) (hh : 0 < H) (hm : M ≤ A^H) (hb : M ≤ 2^L)
    (hc : N^2 * JobTotal.scale N ≤ 2^L) (d : Bool) :
    implements (N:=N) (policy d) M (run mode d M L A H) := by
  intro x hx
  have hn' : N ≤ 2^L := by omega
  have hb' (j) := ((hx j).trans_le hb).le
  funext i
  rw [run,FiveRank.run_eq mode L ha hw hh,MeanRank.rows_eq mode hl hn ha hh x
    (fun j => (hx j).trans_le hm) hb',FiveThird.run_eq,MeanCells.third_eq mode hl hn' x hb',
    CountFourth.run_eq mode hl hn' x hb']
  exact deliver mode hl hn' hb hc d x hx i

theorem polynomial {e : ℕ} (mode : Mode) (he : 0 < e) (hm : M ≤ N^e) (d : Bool) :
    implements (N:=N) (policy d) M (run mode d M (bitsFor N M) (radix N) (2*e)) := by
  have h := hm.trans (Nat.pow_le_pow_left (base N).le e)
  rw [← pow_mul] at h
  obtain ⟨hl,hn,hb,hc⟩ := parameters N M
  exact correct mode hl hn (Nat.succ_pos _) (by unfold limit; omega) (by omega) h hb hc d

theorem quadratic (mode : Mode) (d : Bool) :
    implements (N:=N) (policy d) (N^2) (run mode d (N^2) (bitsFor N (N^2)) (radix N) 4) :=
  polynomial (e:=2) mode (by decide) le_rfl d

theorem cubic (mode : Mode) (d : Bool) :
    implements (N:=N) (policy d) (N^3) (run mode d (N^3) (bitsFor N (N^3)) (radix N) 6) :=
  polynomial (e:=3) mode (by decide) le_rfl d

theorem quartic (mode : Mode) (d : Bool) :
    implements (N:=N) (policy d) (N^4) (run mode d (N^4) (bitsFor N (N^4)) (radix N) 8) :=
  polynomial (e:=4) mode (by decide) le_rfl d

end CountStage
