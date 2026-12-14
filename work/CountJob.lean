import CellSum
import Owner
import ValuePairs
import SparseCheck
import CountRemainder

/-!
A worker reads three blocks and evaluates a local count at each target
slot. The owner test rejects all repetitions of the same block job.
The count is over index pairs, implemented with value multiplicities.
-/
noncomputable section
namespace CountJob
open Finset BlockChain BlockIndex BlockShape Multiplicity SparseRank SparseCells ValuePairs
variable {N M L : ℕ}

def pay (d : Bool) (M G r : ℕ) (l : Lane) (q : Triple) (a b nb c nc : ℕ) :=
  if Owner.key G M q (a+b+c) = (r,l) then weight d M a b c nb nc else 0

theorem pay_zero (d : Bool) (M G r : ℕ) (l : Lane) (q : Triple) (a b nb c nc : ℕ)
    (h : nb = 0 ∨ nc = 0) : pay d M G r l q a b nb c nc = 0 := by
  simp [pay,ValuePairs.zero d M a b c nb nc h]

def work (d : Bool) (M D r : ℕ) (l : Lane) (q : Triple)
    (A B C : ℕ → Cell) (t : ℕ) :=
  if (A t).count = 0 then 0 else
  ∑ u ∈ range (width D), ∑ v ∈ range (width D),
    pay d M (groups D) r l q (A t).tok (B u).tok (B u).count (C v).tok (C v).count

def blocks (S : Finset ℕ) (a b c : ℕ) : Triple := ⟨group S a,group S b,group S c⟩

def part (d : Bool) (M : ℕ) (x : Fin N → ℕ) (a y : ℕ) (l : Lane) :=
  let S := support x
  ∑ b ∈ S, ∑ c ∈ S,
    pay d M (groups #S) (rank S y) l (blocks S a b c) a b (mult x b) c (mult x c)

def task (M : ℕ) (x : Fin N → ℕ) (y : ℕ) (l : Lane) :=
  let S := support x
  job (groups #S) M (endpoint S) (rank S y) l

theorem owned (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M)
    {a b c : ℕ} (ha : a ∈ support x) (hb : b ∈ support x) (hc : c ∈ support x)
    (y : ℕ) (l : Lane) :
    let S := support x
    let q := task M x y l
    let p := fun z => pay d M (groups #S) (rank S y) l z a b (mult x b) c (mult x c)
    (if group S a = q.a then if group S b = q.b then if group S c = q.c then
       p q else 0 else 0 else 0) = p (blocks S a b c) := by
  let S := support x
  let q := task M x y l
  let t := blocks S a b c
  have hs (z) (hz : z ∈ S) : z < M := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact hx j
  have hkey (hz : (a+b+c)%M = 0)
      (hk : Owner.key (groups #S) M t (a+b+c) = (rank S y,l)) : q = t := by
    have he := (Owner.identifies ha hb hc (hs _ ha) (hs _ hb) (hs _ hc) hz).2
    change job (groups #S) M (endpoint S) (Owner.key (groups #S) M t (a+b+c)).1
      (Owner.key (groups #S) M t (a+b+c)).2 = t at he
    rw [hk] at he
    exact he
  dsimp only
  by_cases h : q = t
  · change task M x y l = blocks (support x) a b c at h
    rw [h]
    simp [blocks]
  have he : ¬ (group S a = q.a ∧ group S b = q.b ∧ group S c = q.c) := by
    rintro ⟨h₁,h₂,h₃⟩
    exact h (by show q = ⟨_,_,_⟩; rw [h₁,h₂,h₃])
  have hz : pay d M (groups #S) (rank S y) l t a b (mult x b) c (mult x c) = 0 := by
    unfold pay
    split
    · rename_i hk
      exact if_neg (fun h' => h (hkey h' hk))
    · rfl
  rw [← ite_and,← ite_and,if_neg (mt and_assoc.mp he)]
  exact hz.symm

theorem shaped (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M)
    {a : ℕ} (ha : a ∈ support x) (y : ℕ) (l : Lane) :
    let S := support x
    let q := task M x y l
    (if group S a = q.a then
      ∑ b ∈ S, if group S b = q.b then
        ∑ c ∈ S, if group S c = q.c then
          pay d M (groups #S) (rank S y) l q a b (mult x b) c (mult x c)
        else 0 else 0 else 0) = part d M x a y l := by
  dsimp only [part]
  rw [Finset.ite_sum_zero]
  refine sum_congr rfl fun b hb => ?_
  rw [Finset.ite_sum_zero,Finset.ite_sum_zero]
  exact sum_congr rfl fun c hc => owned d x hx ha hb hc y l

end CountJob
