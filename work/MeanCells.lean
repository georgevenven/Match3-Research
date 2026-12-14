import MeanRank
import FiniteSlots

/-!
Layer three is a uniform broadcast. It sends the endpoint marker count,
the endpoint sum and the total population per block. One extra copy head
keeps the row state. Layer four can then undo each conditional mean.
-/
noncomputable section
namespace MeanCells
open Finset Multiplicity BlockIndex BlockShape SparseRank SparseCells SparseRoute
open SparseAlgorithm FourierLayer MeanOps
variable {N L : ℕ}

def retain (mode : Mode) (L : ℕ) (w : Fin N → State) (i : Fin N) : State :=
  let k := fun j => (w j).tok
  ⟨copy mode L k k i,copy mode L k (fun j => (w j).r) i,copy mode L k (fun j => (w j).D) i⟩

theorem support_le (x : Fin N → ℕ) : #(support x) ≤ N :=
  card_image_le.trans (by simp)

theorem retain_eq (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hb : ∀ i, x i ≤ 2^L) : retain mode L (ranked x) = ranked x := by
  funext i
  have hd := (support_le x).trans hn
  have hr (j : Fin N) := (rank_lt (BlockIndex.mem x j)).le.trans hd
  unfold retain
  simp only [ranked]
  rw [copy_eq mode hl hn _ _ _ hb (fun _ h => h.symm),
    copy_eq mode hl hn x _ i hr (by intros; congr 1; exact ‹x i = _›.symm),
    copy_eq mode hl hn x (fun _ => #(support x)) i (fun _ => hd) (fun _ _ => rfl)]

def cell (mode : Mode) (L a : ℕ) (k : Fin N → ℕ) (tag : Fin N → Bool)
    (v : Fin N → ℕ) (c : ℕ) : Cell :=
  let n := sumAt mode L a k (fun j => if tag j then 1 else 0) c
  let z := sumAt mode L a k (fun j => if tag j then v j else 0) c
  ⟨z/n,n⟩

theorem cell_eq (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ) (k : Fin N → ℕ)
    (tag : Fin N → Bool) (v : Fin N → ℕ) (ha : ∃ i, k i = a) (hv : ∀ j, v j ≤ 2^L) :
    cell mode L a k tag v (population a k) = payload L a k tag v := by
  have hb : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
  unfold cell payload
  rw [sum_eq mode hl hn _ _ _ ha (by intro j; split <;> omega),
    sum_eq mode hl hn _ _ _ ha (by intro j; split <;> simp [hv])]

structure Work where
  p : Plan
  pop : ℕ → ℕ

def cap (mode : Mode) (L : ℕ) (w : Fin N → State) (g : ℕ) :=
  (cell mode L 0 (fun _ => 0) (fun j => decide ((w j).r = BlockShape.top (w j).D g))
    (fun j => (w j).tok) N).tok

def headcount (mode : Mode) (L : ℕ) (w : Fin N → State) (g : ℕ) :=
  sumAt mode L 0 (fun _ => 0) (fun j => if g = (w j).group then 1 else 0) N

def third (mode : Mode) (L : ℕ) (w : Fin N → State) (i : Fin N) : Work :=
  ⟨⟨retain mode L w i,FiniteSlots.cut (limit N) (cap mode L w)⟩,
    FiniteSlots.cut (limit N) (headcount mode L w)⟩

def planned (x : Fin N → ℕ) (i : Fin N) : Work :=
  ⟨⟨ranked x i,FiniteSlots.cut (limit N) (endpoint (support x))⟩,
    FiniteSlots.cut (limit N) (fun g => population g (fun j => (ranked x j).group))⟩

theorem unif : population 0 (fun _ : Fin N => 0) = N := by
  simp [population,ExactGather.selected,live]

theorem cap_eq [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hb : ∀ i, x i ≤ 2^L) :
    cap mode L (ranked x) = endpoint (support x) := by
  rw [← SparseCells.cap_eq hl hn]
  funext g
  have ha : ∃ _i : Fin N, (0:ℕ) = 0 := ⟨0,rfl⟩
  have he := cell_eq mode hl hn 0 (fun _ => 0)
    (fun j => decide ((ranked x j).r = BlockShape.top (ranked x j).D g))
    (fun j => (ranked x j).tok) ha hb
  rw [unif] at he
  exact congrArg Cell.tok he

theorem headcount_eq [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (w : Fin N → State) (g : ℕ) :
    headcount mode L w g = population g (fun j => (w j).group) := by
  have ha : ∃ _i : Fin N, (0:ℕ) = 0 := ⟨0,rfl⟩
  have hb : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
  have he := sum_eq mode hl hn 0 (fun _ => 0) (fun j => if g = (w j).group then 1 else 0)
    ha (by intro j; dsimp only; split <;> omega)
  rw [unif,collect_eq hl hn _ _ _ ha] at he
  unfold headcount
  rw [he]
  simp [population,ExactGather.selected,live]

theorem third_eq [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hb : ∀ i, x i ≤ 2^L) :
    third mode L (ranked x) = planned x := by
  funext i
  rw [third,retain_eq mode hl hn x hb,cap_eq mode hl hn x hb,funext (headcount_eq mode hl hn (ranked x))]
  rfl

theorem room [NeZero N] (x : Fin N → ℕ) : groups #(support x) ≤ limit N :=
  (block_bounds x).1.trans (by unfold limit; omega)

theorem request_eq [NeZero N] (M : ℕ) (x : Fin N → ℕ) (i : Fin N) (l : BlockChain.Lane) :
    request M (planned x i).p l = SparseCheck.assigned M x i l :=
  FiniteSlots.job_cut (room x) M (endpoint (support x)) _ l

end MeanCells
