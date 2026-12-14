import MeanRoute
import BlockBudget

/-!
Five position-free stages using the same weights and the same local
arithmetic for either precision convention. No tie-count channels.
-/
noncomputable section
namespace MeanFive
open Finset Multiplicity SparseRank SparseCells SparseRoute SparseAlgorithm
open FourierLayer MeanOps BlockChain SparseCheck MeanRoute
variable {N L A H M : ℕ}

def finish (mode : Mode) (L : ℕ) (w : Fin N → Packet) (i : Fin N) :=
  let s := MeanCells.retain mode L (fun j => (w j).info) i
  ∃ (l : Lane) (b : Bool), MeanOps.positive mode L (w i).info.group
    (fun j => (w j).label l) (mask w b) (fun j => (w j).flag l s.off)

theorem finish_eq [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hb : ∀ i, x i ≤ 2^L) (d : Bool) (M : ℕ) (i : Fin N) :
    finish mode L (trim (flags d M L x)) i ↔ accepts d M L x i := by
  let w := flags d M L x
  let t := (ranked x i).off
  have ht : t < limit N := FiniteSlots.off_lt x i
  have hw : (fun j => (trim w j).info) = ranked x := rfl
  have hr : (fun j => (w j).info) = ranked x := rfl
  rw [← SparseRoute.finish_eq hl hn]
  change finish mode L (trim w) i ↔ SparseRoute.finish L w i
  unfold finish SparseRoute.finish
  rw [hw,hr,MeanCells.retain_eq mode hl hn x hb,SparseRoute.retain_eq hl hn x]
  dsimp only
  refine exists_congr fun l => exists_congr fun b => ?_
  have he : (fun j => (trim w j).flag l t) = fun j => (w j).flag l t := by
    funext j
    exact if_pos ht
  have hv (j) : (w j).flag l t ≤ 2^L := by
    dsimp only [w,flags]
    split
    · exact Nat.one_le_pow _ _ (by decide)
    · omega
  rw [he]
  exact positive_iff mode hl hn _ _ _ (route_valid d M L x i l b) _ hv

def run (mode : Mode) (d : Bool) (M L A H : ℕ) (x : Fin N → ℕ) : Fin N → Prop :=
  finish mode L (MeanRoute.fourth mode d M L (MeanCells.third mode L (MeanRank.rows mode L A H x)))

theorem correct [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (ha : 0 < A)
    (hh : 0 < H) (hm : M ≤ A^H) (hb : M ≤ 2^L) (d : Bool)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    run mode d M L A H x i ↔ matchAt d M x i := by
  have hn' : N ≤ 2^L := by omega
  have hb' (j) := ((hx j).trans_le hb).le
  rw [run,MeanRank.rows_eq mode hl hn ha hh x (fun j => (hx j).trans_le hm) hb',
    MeanCells.third_eq mode hl hn' x hb',MeanRoute.fourth_eq mode hl hn' x hb',
    finish_eq mode hl hn' x hb',SparseCheck.correct hl hn' d x hx]

theorem enough (N M : ℕ) : N+1 ≤ 2^bits N M :=
  (le_max_left (N+1) M).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem polynomial [NeZero N] {e : ℕ} (mode : Mode) (he : 0 < e) (hm : M ≤ N^e)
    (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    run mode d M (bits N M) (radix N) (2*e) x i ↔ matchAt d M x i := by
  have h := hm.trans (Nat.pow_le_pow_left (base N).le e)
  rw [← pow_mul] at h
  exact correct mode (parameters N M).1 (enough N M) (Nat.succ_pos _) (by omega)
    h (parameters N M).2.2 d x hx i

theorem cubic [NeZero N] (mode : Mode) (d : Bool) (x : Fin N → ℕ)
    (hx : ∀ i, x i < N^3) (i : Fin N) :
    run mode d (N^3) (bits N (N^3)) (radix N) 6 x i ↔ matchAt d (N^3) x i :=
  polynomial (e:=3) mode (by decide) le_rfl d x hx i

theorem quartic [NeZero N] (mode : Mode) (d : Bool) (x : Fin N → ℕ)
    (hx : ∀ i, x i < N^4) (i : Fin N) :
    run mode d (N^4) (bits N (N^4)) (radix N) 8 x i ↔ matchAt d (N^4) x i :=
  polynomial (e:=4) mode (by decide) le_rfl d x hx i

end MeanFive
