import SparseCells
import DistinctSlots

/-!
A local test inspects only cells returned by the three block reads.
The first block is always the one receiving the Boolean flags. An
offset identifies a single value, not a single physical occurrence.
-/
noncomputable section
namespace SparseCheck
open Finset Multiplicity BlockShape BlockIndex BlockChain SparseRank SparseCells
open scoped Classical
variable {N L M : ℕ}

def matchAt (distinct : Bool) (M : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  ∃ j k, (distinct = true → i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ (x i+x j+x k)%M = 0

def ok (distinct : Bool) (M : ℕ) (a b c : Cell) : Prop :=
  0 < a.count ∧ 0 < b.count ∧ 0 < c.count ∧ (a.tok+b.tok+c.tok)%M = 0 ∧
    (distinct = true → DistinctSlots.enough a.tok b.tok c.tok b.count c.count)

def test (distinct : Bool) (M W : ℕ) (f g h : ℕ → Cell) (t : ℕ) : Prop :=
  ∃ b ∈ range W, ∃ c ∈ range W, ok distinct M (f t) (g b) (h c)

def localFlag (distinct : Bool) (M W : ℕ) (data : ℕ → ℕ → Cell) (q : Triple) (t : ℕ) :=
  test distinct M W (data q.a) (data q.b) (data q.c) t

def assigned (M : ℕ) (x : Fin N → ℕ) (p : Fin N) (l : Lane) :=
  job (groups #(support x)) M (endpoint (support x)) (rank (support x) (x p)) l

def accepts (distinct : Bool) (M L : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  ∃ (p : Fin N) (l : Lane), (assigned M x p l).a = group (support x) (x i) ∧
    localFlag distinct M (width #(support x)) (block L (ranked x)) (assigned M x p l)
      (off (support x) (x i))

theorem in_bounds (M : ℕ) (x : Fin N → ℕ) (p : Fin N) (l : Lane) :
    BlockChain.valid (groups #(support x)) (assigned M x p l) :=
  locate_valid (bounds (pos (BlockIndex.mem x p))).1 _ _ _

theorem no_miss (hl : 2 ≤ L) (hn : N ≤ 2^L) (distinct : Bool)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) (h : matchAt distinct M x i) :
    accepts distinct M L x i := by
  obtain ⟨j,k,hd,hs⟩ := h
  obtain ⟨p,l,hp⟩ := schedule x hx i j k hs
  refine ⟨p,l,?_⟩
  unfold assigned
  rw [hp]
  refine ⟨rfl,off (support x) (x j),mem_range.mpr (in_slot (BlockIndex.mem x j)),
    off (support x) (x k),mem_range.mpr (in_slot (BlockIndex.mem x k)),?_⟩
  dsimp only
  rw [block_eq hl hn,block_eq hl hn,block_eq hl hn]
  refine ⟨Multiplicity.positive _ _ (BlockIndex.mem x i),Multiplicity.positive _ _ (BlockIndex.mem x j),
    Multiplicity.positive _ _ (BlockIndex.mem x k),hs,?_⟩
  intro hd'
  obtain ⟨h₁,h₂,h₃⟩ := hd hd'
  exact (DistinctSlots.valid _ _ _ _).mpr ⟨j,k,h₁,h₂,h₃,rfl,rfl⟩

theorem no_false [NeZero N] (hl : 2 ≤ L) (hn : N ≤ 2^L) (distinct : Bool)
    (x : Fin N → ℕ) (i : Fin N) (h : accepts distinct M L x i) :
    matchAt distinct M x i := by
  obtain ⟨p,l,ha,b,_,c,_,hok⟩ := h
  have hv := in_bounds M x p l
  rw [ha,block_eq hl hn] at hok
  obtain ⟨j,_,_,hj⟩ := block_hit hl hn x hv.2.1 hok.2.1
  obtain ⟨k,_,_,hk⟩ := block_hit hl hn x hv.2.2 hok.2.2.1
  rw [hj,hk] at hok
  have hs : (x i+x j+x k)%M = 0 := hok.2.2.2.1
  by_cases hd : distinct = true
  · obtain ⟨j',k',h₁,h₂,h₃,hj',hk'⟩ :=
      (DistinctSlots.valid x i (x j) (x k)).mp (hok.2.2.2.2 hd)
    exact ⟨j',k',fun _ => ⟨h₁,h₂,h₃⟩,by rw [hj',hk']; exact hs⟩
  · exact ⟨j,k,fun h => (hd h).elim,hs⟩

theorem correct [NeZero N] (hl : 2 ≤ L) (hn : N ≤ 2^L) (distinct : Bool)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    accepts distinct M L x i ↔ matchAt distinct M x i :=
  ⟨no_false hl hn distinct x i,no_miss hl hn distinct x hx i⟩

end SparseCheck
