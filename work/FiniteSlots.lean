import SparseAlgorithm

namespace FiniteSlots
open Finset Multiplicity BlockShape BlockIndex BlockChain SparseRank SparseCells SparseCheck SparseRoute SparseAlgorithm

local instance : Inhabited Cell := ⟨⟨0, 0⟩⟩

def cut {α : Type} [Inhabited α] (W : ℕ) (f : ℕ → α) (t : ℕ) :=
  if t < W then f t else default

theorem job_cut {G W : ℕ} (h : G ≤ W) (M : ℕ) (E : ℕ → ℕ) (r : ℕ) (l : Lane) :
    job G M (cut W E) r l = job G M E r l := by
  have hp : pool G (cut W E) (face l.1 (r / G) (r % G)) (l.2.val * M) =
      pool G E (face l.1 (r / G) (r % G)) (l.2.val * M) := by
    ext t
    rw [pool_iff, pool_iff]
    refine and_congr_right fun _ => and_congr_right fun hv => ?_
    have ha : (advance (face l.1 (r / G) (r % G)) t).a < W := lt_of_lt_of_le hv.1 h
    have hb : (advance (face l.1 (r / G) (r % G)) t).b < W := lt_of_lt_of_le hv.2.1 h
    have hc : (advance (face l.1 (r / G) (r % G)) t).c < W := lt_of_lt_of_le hv.2.2 h
    simp only [total, cut, ha, hb, hc, ↓reduceIte]
  unfold job locate
  dsimp only
  rw [hp]

theorem test_cut {w W t : ℕ} (hw : w ≤ W) (ht : t < W) (d : Bool) (M : ℕ) (f g h : ℕ → Cell) :
    test d M w (cut W f) (cut W g) (cut W h) t ↔ test d M w f g h t := by
  unfold test
  refine exists_congr fun b => and_congr_right fun hb =>
    exists_congr fun c => and_congr_right fun hc => ?_
  have hb' : b < W := lt_of_lt_of_le (mem_range.mp hb) hw
  have hc' : c < W := lt_of_lt_of_le (mem_range.mp hc) hw
  simp only [cut, ht, hb', hc', ↓reduceIte]

theorem off_lt {N : ℕ} [NeZero N] (x : Fin N → ℕ) (i : Fin N) :
    (ranked x i).off < limit N :=
  (in_slot (BlockIndex.mem x i)).trans_le (block_bounds x).2

end FiniteSlots
