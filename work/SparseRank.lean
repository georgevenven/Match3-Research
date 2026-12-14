import ExactGather
import RadixCounts
import IntegerHistogram

/-!
The first two layers of the sparse construction use no index features.
Each equality class is counted in pass one. Each radix prefix is a
separate head in pass two. The values in its digit histogram are scaled
by the inverse of their multiplicity to count distinct values.
-/
noncomputable section
namespace SparseRank
open Finset ExactGather Multiplicity RadixOrder
variable {N L A H : ℕ}

def live (N : ℕ) : Fin N → Bool := fun _ => true

def collect (L a : ℕ) (k v : Fin N → ℕ) :=
  gather L a k (live N) v

theorem active (k : Fin N → ℕ) (i : Fin N) : valid (k i) k (live N) :=
  ⟨i,by simp [selected,live]⟩

theorem collect_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ) (k v : Fin N → ℕ)
    (h : ∃ i, k i = a) : collect L a k v = ∑ j, if a = k j then v j else 0 := by
  obtain ⟨i,rfl⟩ := h
  rw [collect,gather_eq hl hn _ _ _ (active k i)]
  simp [live]

def keep (L : ℕ) (k v : Fin N → ℕ) (i : Fin N) :=
  collect L (k i) k v / size L (k i) k (live N)

theorem keep_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (k v : Fin N → ℕ) (i : Fin N)
    (hv : ∀ j, k i = k j → v j = v i) : keep L k v i = v i := by
  let S := selected (k i) k (live N)
  have hs : 0 < #S := card_pos.mpr (active k i)
  have he : (∑ j, if k i = k j then v j else 0) = #S*v i := by
    rw [← sum_filter]
    have h : S = univ.filter (fun j => k i = k j) := by simp [S,selected,live]
    rw [← h, sum_congr (s₂:=S) rfl (g:=fun _ => v i) (fun j hj =>
      hv j (by rw [h] at hj; exact (mem_filter.mp hj).2)),sum_const,smul_eq_mul]
  rw [keep,collect_eq hl hn _ _ _ ⟨i,rfl⟩,he,size_eq hl hn _ _ _ (active k i)]
  exact Nat.mul_div_cancel_left _ hs

structure Input where
  tok : ℕ
  copies : ℕ

def first (L : ℕ) (x : Fin N → ℕ) (i : Fin N) : Input :=
  ⟨keep L x x i, size L (x i) x (live N)⟩

def counted (x : Fin N → ℕ) (i : Fin N) : Input := ⟨x i,mult x (x i)⟩

theorem first_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ) :
    first L x = counted x := by
  funext i
  unfold first counted
  rw [keep_eq hl hn _ _ i (fun j h => h.symm),size_eq hl hn _ _ _ (active x i)]
  simp [selected,live,mult,eq_comm]

def histogram (L A : ℕ) (w : Fin N → Input) (i : Fin N) (k b : ℕ) :=
  IntegerHistogram.decode (N+1) (collect L (pref A (w i).tok (k+1))
    (fun j => pref A (w j).tok (k+1))
    (fun j => if digit A (w j).tok k = b then (N+1) / (w j).copies else 0))

theorem histogram_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (A : ℕ)
    (x : Fin N → ℕ) (i : Fin N) (k b : ℕ) :
    histogram L A (counted x) i k b = RadixCounts.count (support x) A (x i) k b := by
  unfold histogram
  rw [collect_eq hl hn _ (fun j => pref A (counted x j).tok (k+1)) _ ⟨i,rfl⟩,RadixCounts.count,← IntegerHistogram.exact_card
    (show N < N+1 by omega)]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [counted]
  by_cases h : pref A (x j) (k+1) = pref A (x i) (k+1)
  · simp [h]
  · simp [h,Ne.symm h]

structure State where
  tok : ℕ
  r : ℕ
  D : ℕ

def State.group (s : State) := s.r / BlockShape.width s.D
def State.off (s : State) := s.r % BlockShape.width s.D

def second (L A H : ℕ) (w : Fin N → Input) (i : Fin N) : State :=
  let k := fun j => (w j).tok
  let x := keep L k k i
  let f := histogram L A w i
  ⟨x,∑ j ∈ range H, ∑ b ∈ range (digit A x j), f j b, ∑ b ∈ range A, f (H-1) b⟩

def rows (L A H : ℕ) (x : Fin N → ℕ) := second L A H (first L x)

def ranked (x : Fin N → ℕ) (i : Fin N) : State :=
  ⟨x i, BlockIndex.rank (support x) (x i), #(support x)⟩

theorem rows_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (ha : 0 < A) (hh : 0 < H)
    (x : Fin N → ℕ) (hx : ∀ i, x i < A^H) : rows L A H x = ranked x := by
  have hs : ∀ y ∈ support x, y < A^H := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hx i
  rw [rows,first_eq hl hn]
  funext i
  have he : histogram L A (counted x) i =
      fun j b => RadixCounts.count (support x) A (x i) j b :=
    funext fun j => funext (histogram_eq hl hn A x i j)
  unfold second
  dsimp only
  rw [he,keep_eq hl hn _ _ i (fun _ h => h.symm)]
  simp only [counted, RadixCounts.rank ha (hx i) hs,RadixCounts.size ha hh (hx i) hs]
  rfl

end SparseRank
