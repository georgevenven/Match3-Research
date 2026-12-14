import JobTotal
import FiniteSlots

noncomputable section
namespace JobCells
open CountJob Finset Multiplicity BlockIndex BlockChain BlockShape SparseCells SparseRank
open SparseAlgorithm
variable {N M L : ℕ} [NeZero N]
local instance : Inhabited Cell := ⟨⟨0,0⟩⟩

def result (d : Bool) (M L : ℕ) (x : Fin N → ℕ) (y : ℕ) (l : Lane) (t : ℕ) :=
  let q := task M x y l
  let A := block L (ranked x)
  work d M #(support x) (rank (support x) y) l q (A q.a) (A q.b) (A q.c) t

theorem live (x : Fin N → ℕ) (M : ℕ) (y : ℕ) (l : Lane) :
    valid (groups #(support x)) (task M x y l) :=
  locate_valid (bounds (pos (BlockIndex.mem x 0))).1 _ _ _

theorem expanded (d : Bool) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (M : ℕ) (i : Fin N) (y : ℕ) (l : Lane)
    (hg : group (support x) (x i) = (task M x y l).a) :
    let S := support x
    let q := task M x y l
    result d M L x y l (off S (x i)) =
      ∑ b ∈ S, if group S b = q.b then
        ∑ c ∈ S, if group S c = q.c then
          pay d M (groups #S) (rank S y) l q (x i) b (mult x b) c (mult x c)
        else 0 else 0 := by
  let S := support x
  let q := task M x y l
  let A := block L (ranked x)
  let f := pay d M (groups #S) (rank S y) l q (x i)
  let g := fun b nb => ∑ v ∈ range (width #S), f b nb (A q.c v).tok (A q.c v).count
  have hz (b) : g b 0 = 0 := sum_eq_zero fun _ _ => pay_zero _ _ _ _ _ _ _ _ _ _ _ (Or.inl rfl)
  have hz' (b nb c) : f b nb c 0 = 0 := pay_zero _ _ _ _ _ _ _ _ _ _ _ (Or.inr rfl)
  have hm : (A q.a (off S (x i))) = ⟨x i,mult x (x i)⟩ := by
    change A (task M x y l).a _ = _
    rw [← hg]
    exact block_eq hl hn x i
  have hc : 0 < mult x (x i) := Multiplicity.positive x _ (BlockIndex.mem x i)
  have hv := live x M y l
  dsimp only [result,work]
  dsimp only [A,q,S] at hm
  rw [hm]
  simp only [Nat.ne_of_gt hc, if_false]
  refine Eq.trans (CellSum.expand hl hn x hv.2.1 g hz) ?_
  refine sum_congr rfl fun b _ => if_congr Iff.rfl ?_ rfl
  exact CellSum.expand hl hn x hv.2.2 (f b _) (hz' b _)

theorem routed (d : Bool) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hx : ∀ i, x i < M) (i : Fin N) (y : ℕ) (l : Lane) :
    (if group (support x) (x i) = (task M x y l).a then
       result d M L x y l (off (support x) (x i)) else 0) = part d M x (x i) y l := by
  have he := shaped d x hx (BlockIndex.mem x i) y l
  dsimp only at he
  rw [← he]
  split
  · exact expanded d hl hn x M i y l (by assumption)
  · rfl

theorem bounded (d : Bool) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hx : ∀ i, x i < M) {y : ℕ} (hy : y ∈ support x) (l : Lane) (t : ℕ) :
    result d M L x y l t ≤ N^2 := by
  by_cases h : 0 < (block L (ranked x) (task M x y l).a t).count
  · obtain ⟨i,hi,rfl,_⟩ := block_hit hl hn x (live x M y l).1 h
    have he := routed d hl hn x hx i y l
    rw [if_pos hi] at he
    exact he.trans_le (JobTotal.bound d x hx i hy l)
  simp only [result,work,Nat.eq_zero_of_not_pos h,if_true,Nat.zero_le]

omit [NeZero N] in
theorem cut (d : Bool) (M D r : ℕ) (l : Lane) (q : Triple) (A B C : ℕ → Cell)
    (hw : width D ≤ limit N) {t : ℕ} (ht : t < limit N) :
    work d M D r l q (FiniteSlots.cut (limit N) A) (FiniteSlots.cut (limit N) B)
      (FiniteSlots.cut (limit N) C) t = work d M D r l q A B C t := by
  unfold work
  have he : FiniteSlots.cut (limit N) A t = A t := if_pos ht
  rw [he]
  refine if_congr Iff.rfl rfl (sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_)
  have hu' : FiniteSlots.cut (limit N) B u = B u := if_pos ((mem_range.mp hu).trans_le hw)
  have hv' : FiniteSlots.cut (limit N) C v = C v := if_pos ((mem_range.mp hv).trans_le hw)
  rw [hu',hv']

end JobCells
