import FiveRank

/-!
Two ordinary binary-radix attention layers return the token, its multiplicity,
its address among distinct values, and the number of distinct values.
The ordinary mass columns of the second layer also retain the multiplicity.
-/
noncomputable section
namespace RankInit
open Finset FiveWire SparseRank FourierLayer Multiplicity
variable {N L : ℕ}

structure Entry where
  value : ℕ
  copies : ℕ
  address : ℕ
  size : ℕ

def first (mode : Mode) (L : ℕ) (x : Fin N → ℕ) (i : Fin N) : Input :=
  FiveRank.one N 2 (layer mode L (FiveRank.enc N 2 L 2) (fun j => ⟨x j,0⟩) i)

def run (mode : Mode) (L : ℕ) (x : Fin N → ℕ) (i : Fin N) : Entry :=
  let y := layer mode L (FiveRank.enc N 2 L 2) (first mode L x) i
  let s := FiveRank.two N 2 y
  ⟨s.tok, (FiveRank.one N 2 y).copies, s.r, s.D⟩

def entry (x : Fin N → ℕ) (a : ℕ) : Entry :=
  ⟨a, mult x a, BlockIndex.rank (support x) a, #(support x)⟩

theorem first_eq (mode : Mode) (L : ℕ) (x : Fin N → ℕ) :
    first mode L x = MeanRank.first mode L 2 L x := by
  funext i
  unfold first FiveRank.one
  rw [FiveRank.tok_eq, FiveRank.down_eq mode L (by decide : 0 < 2) le_rfl _ _ _ L le_rfl]
  rfl

theorem second_eq (mode : Mode) (h : 0 < L) (w : Fin N → Input) (i : Fin N) :
    FiveRank.two N 2 (layer mode L (FiveRank.enc N 2 L 2) w i) =
      MeanRank.second mode L 2 L w i := by
  have ha : 0 < 2 := by decide
  unfold FiveRank.two MeanRank.second
  dsimp only
  rw [FiveRank.tok_eq]
  congr 1
  · exact sum_congr rfl fun u hu => sum_congr rfl fun b hb =>
      FiveRank.hist_eq mode L ha le_rfl w i _ u b
        (mem_range.mp hu) ((mem_range.mp hb).trans (Nat.mod_lt _ ha))
  · exact sum_congr rfl fun b hb =>
      FiveRank.hist_eq mode L ha le_rfl w i _ (L-1) b
        (by omega) (mem_range.mp hb)

theorem correct (mode : Mode) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (x : Fin N → ℕ)
    (hx : ∀ i, x i < 2^L) (i : Fin N) : run mode L x i = entry x (x i) := by
  have ha : 0 < 2 := by decide
  have hh : 0 < L := by omega
  have hb : ∀ i, x i ≤ 2^L := fun j => (hx j).le
  have hw := MeanRank.first_eq mode hl (by omega : N ≤ 2^L) ha x hx hb
  have htwo := congrFun (MeanRank.rows_eq mode hl hn ha hh x hx hb) i
  unfold MeanRank.rows at htwo
  unfold run
  dsimp only
  rw [second_eq mode hh,first_eq,htwo,hw]
  rw [FiveRank.one,FiveRank.tok_eq,FiveRank.down_eq mode L ha le_rfl _ _ _ L le_rfl]
  have he := congrArg Input.copies (congrFun hw i)
  exact congrArg (fun c => Entry.mk (x i) c (BlockIndex.rank (support x) (x i)) #(support x)) he

def index (x : Fin N → ℕ) (i : Fin N) : Fin #(support x) :=
  ⟨BlockIndex.rank (support x) (x i),BlockIndex.rank_lt (BlockIndex.mem x i)⟩

def logical (x : Fin N → ℕ) (r : Fin #(support x)) :=
  entry x (BlockIndex.atRank (support x) r.val)

theorem onto (x : Fin N → ℕ) : Function.Surjective (index x) := by
  intro r
  obtain ⟨i,hi⟩ := BlockIndex.exists_processor x r.isLt
  exact ⟨i,Fin.ext hi⟩

theorem at_index (x : Fin N → ℕ) (i : Fin N) : logical x (index x i) = entry x (x i) := by
  obtain ⟨hm,he⟩ := BlockIndex.point (index x i).isLt
  exact congrArg _ (BlockIndex.inj hm (BlockIndex.mem x i) he)

theorem address (x : Fin N → ℕ) (r : Fin #(support x)) : (logical x r).address = r.val :=
  (BlockIndex.point r.isLt).2

theorem size_le (x : Fin N → ℕ) : #(support x) ≤ N :=
  (card_image_le (s:=univ) (f:=x)).trans_eq (Fintype.card_fin _)

end RankInit
