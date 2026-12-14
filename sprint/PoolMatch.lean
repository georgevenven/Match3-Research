import PoolSearch
import PoolSize
import BlockIndex
import Partners

/-!
Instantiate the simultaneous search algorithm on all distinct ranks.
Several physical rows can share a rank. Calling the Boolean oracle on
a pointwise relabeling never changes the number of rows or the modulus.
The representative in the definition of lift only indexes a common
answer: theorem copies proves that every physical copy gets this bit.
-/
noncomputable section
namespace PoolMatch
open Finset Multiplicity SameMask PoolSize
open scoped Classical
variable {N M k D : ℕ}

abbrev size (x : Fin N → ℕ) := #(support x)
def idx (x : Fin N → ℕ) (i : Fin N) : Fin (size x) :=
  ⟨BlockIndex.rank (support x) (x i),BlockIndex.rank_lt (BlockIndex.mem x i)⟩
def rep (x : Fin N → ℕ) (v : Fin (size x)) : Fin N :=
  (BlockIndex.exists_processor x v.isLt).choose
def value (x : Fin N → ℕ) (v : Fin (size x)) := x (rep x v)

theorem idx_rep (x : Fin N → ℕ) (v : Fin (size x)) : idx x (rep x v) = v :=
  Fin.ext (BlockIndex.exists_processor x v.isLt).choose_spec

theorem value_idx (x : Fin N → ℕ) (i : Fin N) : value x (idx x i) = x i :=
  BlockIndex.inj (BlockIndex.mem x _) (BlockIndex.mem x _)
    (congrArg Fin.val (idx_rep x (idx x i)))

def raw (O : Boolean N) (M : ℕ) (x : Fin N → ℕ) (f : Fin (size x) → Bool) (i : Fin N) :=
  read M (x i) (f (idx x i)) (fun q => O (fun j => query M q (x j) (f (idx x j))) i)

def lift (O : Boolean N) (M : ℕ) (x : Fin N → ℕ) : PoolStep.Oracle (size x) :=
  fun f v => raw O M x f (rep x v)

def edges (M : ℕ) (x : Fin N → ℕ) : PoolStep.Relation (size x) :=
  fun i => univ.filter fun v => value x v ∈ Partners.options M x (rep x i)

variable {O : Boolean N} {x : Fin N → ℕ}

theorem copies (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (f : Fin (size x) → Bool) (i : Fin N) :
    raw O M x f i ↔ lift O M x f (idx x i) := by
  have he : x (rep x (idx x i)) = x i := value_idx x i
  unfold lift raw
  change read M (x i) ((f ∘ idx x) i)
      (fun q => O (fun j => query M q (x j) ((f ∘ idx x) j)) i) ↔
    read M _ ((f ∘ idx x) (rep x (idx x i)))
      (fun q => O (fun j => query M q (x j) ((f ∘ idx x) j)) (rep x (idx x i)))
  rw [exact_mask hm _ ho x hx,exact_mask hm _ ho x hx]
  simp only [Mask,Hit,he]

theorem lift_ok (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M) :
    PoolStep.Correct (edges M x) (lift O M x) := by
  intro f i
  have e : lift O M x f i ↔ Mask M x (f ∘ idx x) (rep x i) :=
    exact_mask hm O ho x hx (f ∘ idx x) (rep x i)
  rw [e]
  simp only [Mask,Function.comp_apply,edges,mem_filter,mem_univ,true_and,Partners.mem]
  constructor
  · rintro ⟨j,r,hj,hit⟩
    exact ⟨idx x j,⟨j,r,(value_idx x j).symm,hit⟩,hj⟩
  · rintro ⟨v,⟨j,r,hj,hit⟩,hv⟩
    refine ⟨rep x v,r,by rwa [idx_rep],?_⟩
    unfold Hit at *
    rw [hj] at hit
    exact hit

theorem neighbors (M : ℕ) (x : Fin N → ℕ) (i : Fin N) :
    ((edges M x (idx x i)).image (value x)) = Partners.options M x i := by
  have he : x (rep x (idx x i)) = x i := value_idx x i
  ext z
  simp only [mem_image,edges,mem_filter,mem_univ,true_and,Partners.mem,Hit,he]
  constructor
  · rintro ⟨v,⟨j,r,hj,h⟩,rfl⟩
    exact ⟨j,r,hj,h⟩
  · rintro ⟨j,r,rfl,h⟩
    exact ⟨idx x j,⟨j,r,(value_idx x j).symm,h⟩,value_idx x j⟩

def answer (M z : ℕ) : Option ℕ → ℕ
  | none => 0
  | some v => Partners.pack M v (Partners.mate M z v)

def run (O : Boolean N) (M k D : ℕ) (x : Fin N → ℕ) (i : Fin N) : ℕ :=
  let d := size x
  let ex := exists_good (d:=d) (card_pos.mpr ⟨_,BlockIndex.mem x i⟩) k
  let F := ex.choose
  let P := ex.choose_spec.choose
  answer M (x i) (PoolSearch.go (lift O M x) F P (value x) D (root d k) (1024*bits d)
      k univ (idx x i))

theorem correct (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hD : 0 < D) (hd : M ≤ 2^D) (k : ℕ) (i : Fin N) :
    Partners.Right M x i (run O M k D x i) := by
  let d := size x
  have hn : 0 < d := card_pos.mpr ⟨_,BlockIndex.mem x i⟩
  let ex := exists_good hn k
  let F := ex.choose
  let P := ex.choose_spec.choose
  have words : PoolStep.Words (value x) D := fun j => (hx _).trans_le hd
  have hpos : 0 < bits d := (show 0<1 by decide).trans_le (le_max_left _ _)
  let z := PoolSearch.go (lift O M x) F P (value x) D (root d k) (1024*bits d) k univ (idx x i)
  have hr : PoolSearch.proper ((edges M x (idx x i)).image (value x)) z :=
    PoolSearch.run (lift_ok hm ho hx) hD words ex.choose_spec.choose_spec (by positivity)
      (positive hn k) (enough d k) _
  rw [neighbors] at hr
  change Partners.Right M x i (answer M (x i) z)
  cases e : z with
  | none =>
    rw [e] at hr
    refine .inl ⟨rfl,?_⟩
    rintro ⟨j,r,h⟩
    have bad : x j ∈ Partners.options M x i := Partners.mem.mpr ⟨j,r,rfl,h⟩
    change Partners.options M x i = ∅ at hr
    simp [hr] at bad
  | some v =>
    rw [e] at hr
    exact .inr (Partners.report hx hr)

theorem quartic (hn : 4 ≤ N) (ho : Correct (N^4) O) (hx : ∀ j, x j < N^4)
    (k : ℕ) (i : Fin N) :
    Partners.Right (N^4) x i (run O (N^4) k (4*bits N) x i) := by
  have hm : 90 ≤ N^4 := le_trans (by decide : 90 ≤ 4^4) (Nat.pow_le_pow_left hn _)
  have hp : 0 < bits N := (show 0 < 1 by decide).trans_le (le_max_left _ _)
  apply correct hm ho hx (by positivity)
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.clog_le_iff_le_pow (by decide)).mp (le_max_right _ _)) _

theorem budget (hk : 2 ≤ k) (i : Fin N) :
    masks (size x) k ≤ 2^256 + BuildMasks.count (root N k) (bits N) :=
  PoolSize.budget (card_pos.mpr ⟨_,BlockIndex.mem x i⟩)
    (card_image_le.trans (by simp)) hk

end PoolMatch
