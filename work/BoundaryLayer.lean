import BoundaryBank
import RealHead
import Certificate

/-!
Use exactly the original Q,K,V. Since V routes different heads to disjoint
triples of columns, each output column is the result of its unique owner.
Here softmax and its weighted mean are real, followed by one truncation of
the output coordinate. The local map adds 1/2 to copy fields before flooring.
-/
noncomputable section
namespace BoundaryLayer
open SparseLayer MatrixHeads WireCount Finset Balanced PhaseKernel Grid
open Transformer BoundaryBank

variable {N M C L : ℕ}

def attend (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (i : Fin N) (o : Out C L) : ℝ :=
  RealHead.head ((2:ℝ)^L) (Certificate.logit g L x i o.1)
    (fun j => project (embed g L (x j)) (W o.1 o.2)) +
    if o.1 = none then 1/2 else 0

theorem copy_position (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (hL : 2 ≤ L) (hn : N ≤ 2^L) :
    ⌊attend g L x i (none,0)⌋₊ = i.val := by
  refine Eq.trans ?_ (RealHead.keep_eq hL hn i Fin.val
    (fun j => j.isLt.le.trans hn))
  unfold attend RealHead.keep Certificate.logit
  simp only [score_copy, hp]
  norm_num [W, takeFrame, embed, frame, hp]

theorem copy_token (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (hL : 2 ≤ L) (hn : N ≤ 2^L) (ht : ∀ j, (x j).tok ≤ 2^L) :
    ⌊attend g L x i (none,1)⌋₊ = (x i).tok := by
  refine Eq.trans ?_ (RealHead.keep_eq hL hn i (fun j => (x j).tok) ht)
  unfold attend RealHead.keep Certificate.logit
  simp only [score_copy, hp]
  norm_num [W, takeFrame, embed, frame,
    show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide]

theorem out (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) (k : Fin 3) :
    attend g L x i (some (c,s,h),k) =
    RealHead.head ((2:ℝ)^L)
      (Network.logits (side g s) ((2:ℝ)^L) L h.val ((x i).query c) (fun j => (x j).source c))
      (fun j => value ((x j).val c) (j ∈ side g s) k) := by
  unfold attend Certificate.logit
  simp only [score_bank, W, project_select, embed, hp, mul_one, reduceCtorEq,
    if_false, add_zero]
  rfl

theorem recover {s r : Finset (Fin N)} (hd : Disjoint s r) (hc : s ∪ r = univ)
    (R : ℝ) (L h : ℕ) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℝ) :
    let t := Network.logits s R L h a b
    q R ((#r:ℝ) * RealHead.head R t (fun j => if j ∈ s then v j else 0) /
      RealHead.head R t (fun j => if j ∈ s then 0 else 1)) =
    RealCoord.coord R s (#r) (fun j => Real.exp (FixedScores.score R L a (b j) h)) v := by
  have hr : (fun j => if j ∈ s then (0:ℝ) else 1) = (fun j => if j ∈ r then 1 else 0) := by
    funext j
    have hu : j ∈ s ∪ r := hc.symm ▸ mem_univ j
    rcases mem_union.mp hu with hs | hr
    · simp [hs, disjoint_left.mp hd hs]
    · simp [hr, disjoint_right.mp hd hr]
  dsimp only
  rw [hr, Network.logits_eq]
  unfold RealHead.head
  rw [← hc, SoftmaxSums.softmaxValue_eq_union_sum hd, SoftmaxSums.softmaxRef_eq_union_sum hd]
  rfl

theorem read_side (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) :
    decodeSide g (attend g L x i) c s h =
      halfMoment ((2:ℝ)^L) (side g s) (#(side g (!s)))
      (fun j => Real.exp (FixedScores.score ((2:ℝ)^L) L ((x i).query c) ((x j).source c) h.val))
      (fun j => (x j).val c) := by
  have hd : Disjoint (side g s) (side g (!s)) := by cases s; exact g.disjoint; exact g.disjoint.symm
  have hc : side g s ∪ side g (!s) = univ := by
    cases s
    · exact g.cover
    · rw [union_comm]
      exact g.cover
  simp only [decodeSide, out g x hp, halfMoment]
  simp only [value, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide,
    if_true, if_false]
  rw [recover hd hc _ _ _ _ _ (fun j => ((x j).val c).re),
    recover hd hc _ _ _ _ _ (fun j => ((x j).val c).im)]

theorem read_bank (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) :
    decodeBank g (attend g L x i) c =
    bank g ((2:ℝ)^L) L ((x i).query c)
      (fun j => (x j).source c) (fun j => (x j).val c) := by
  simp only [decodeBank, bank, read_side g x hp]
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

end BoundaryLayer
