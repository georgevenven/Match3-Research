import Count
import Promise

/-! Exact value seen by the final readout on the public target. -/
noncomputable section
namespace Arithmetic.Decoder
open Finset ArithmeticCycle PosFree SparseLayer BucketNet CycleNet Arithmetic.Bucket
open scoped Classical

variable {n l L : ℕ} {P : Primitive}

def tags (l : ℕ) (w : Word n) : Fin (N n l) → ℕ :=
  numericRowLabel (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2)

def value (l : ℕ) (w : Word n) (i : Fin (N n l)) : ℝ :=
  bit (Mixed (table n l) (tags l w) i)

def lastScalar (P : Primitive) (l L : ℕ) (w : Word n) : ℝ :=
  run P (model n l L).blocks ((model n l L).embed ∘ tags l w) (slotEquivFin n l .target) 0

theorem at_target (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hp : Detects P (N n l) (BucketNet.gap L) (cut (N n l))) (w : Word n) :
    lastScalar P l L w = P.eval (fun _ => 0) (value l w) := by
  let g := BucketNet.gap L
  let τ := cut (N n l)
  let x := tags l w
  let t := table n l
  let i := slotEquivFin n l .target
  let m := Mixed t x
  let z := fun j => Seen t x j 2
  have hz : z i := (driver_iff hN hl (fun j => (w j).1) (fun j => (w j).2.1)
    (fun j => (w j).2.2) .target).mpr rfl
  change raw P (last g) (step P (first g τ) (enc t ∘ x)) i 0 = _
  have hg : 0 ≤ g := by unfold g BucketNet.gap; positivity
  rw [first_step P t g τ x hg hp]
  unfold raw
  rw [Fintype.sum_unique]
  change P.eval (fun j => score (last g) () (flags (m i) (z i)) (flags (m j) (z j)))
    (fun j => project (flags (m j) (z j)) ((last g).V () 0)) = _
  have hs : (fun j => score (last g) () (flags (m i) (z i)) (flags (m j) (z j))) =
      (fun _ : Fin (N n l) => 0) := by
    funext j
    exact (last_score _ _ _ _ _).trans (if_pos (Or.inl hz))
  rw [hs]
  congr 1
  funext j
  simp [last,flags,m,t,x,value]

theorem sum_value (hN : 10 ≤ N n l) (hl : l ≤ 2) (w : Word n) :
    (∑ i, value l w i) = ((2 * count w : ℕ) : ℝ) := by
  let X := fun j => (w j).1
  let Y := fun j => (w j).2.1
  let Z := fun j => (w j).2.2
  rw [← (slotEquivFin n l).sum_comp]
  have h : ∀ s : Slot n l, value l w (slotEquivFin n l s) =
      if IsActiveSlot X Y Z s then (1:ℝ) else 0 := by
    intro s
    change bit (Mixed (table n l) (numericRowLabel X Y Z) (slotEquivFin n l s)) = _
    simp only [bit,mixed_iff hN hl X Y Z]
  simp_rw [h]
  rw [sum_boole]
  exact congrArg Nat.cast (card_activeSlots_eq_two_mul_nonunanimousBits (l := l) X Y Z)

theorem at_grid (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (w : Word n) :
    lastScalar (outputGrid ((2:ℝ)^L)) l L w =
      Grid.q ((2:ℝ)^L) (2 * (count w : ℝ) / (N n l : ℝ)) := by
  rw [at_target hN hl (detects_outputGrid hL hn)]
  simp [outputGrid,exactMean,sum_value hN hl]

theorem at_fixed (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (w : Word n) :
    lastScalar (fixed ((2:ℝ)^L)) l L w =
      (2 * Grid.q ((2:ℝ)^L) (1 / (N n l : ℝ))) * (count w : ℝ) := by
  rw [at_target hN hl (detects_fixed hL hn)]
  have hR : ((2:ℝ)^L)^192 = (((2^L)^192 : ℕ) : ℝ) := by push_cast; rfl
  have hSN : 16 * N n l ≤ (2^L)^192 := by
    have h := two_pow_192_ge_sixteen_sq hL hn
    apply le_trans _ h
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have hv : ∀ i, value l w i = 0 ∨ value l w i = 1 := by
    intro i
    unfold value bit
    split <;> simp
  have hb := RowBucket.of_uniform hR hSN (by omega) hv (sum_value hN hl w)
  change FullHead.head _ _ _ = _
  rw [hb.fullHead_eq]
  push_cast
  ring

theorem fixed_degree {b q t : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L)
    (p : Polynomial ℝ) (U G : Word n → ℤ)
    (hq : 1 ≤ q) (ht : 1 ≤ t) (hs : 4^b ≤ n.choose t)
    (hu : ∀ w, (2:ℝ)^b * p.eval (lastScalar (fixed ((2:ℝ)^L)) l L w) = U w)
    (he : (∑ w, gap count b q U G w ^ 2) < (4:ℤ)^b * 2^n) :
    n < t + p.natDegree := by
  apply degree_binomial p (2 * Grid.q ((2:ℝ)^L) (1 / (N n l : ℝ))) 0 U G hq ht hs _ he
  intro w
  rw [add_zero,← at_fixed hN hl hL hn]
  exact hu w

#print axioms Arithmetic.Decoder.at_target
#print axioms Arithmetic.Decoder.sum_value
#print axioms Arithmetic.Decoder.at_grid
#print axioms Arithmetic.Decoder.at_fixed
#print axioms Arithmetic.Decoder.fixed_degree
end Arithmetic.Decoder
