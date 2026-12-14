import SparseRank
import BlockChain

/-!
An entry is transmitted by a marker and an integer sum. At a nonempty
slot all matching tokens have the same value, so dividing by the number
of markers recovers the value even when it is zero.
-/
noncomputable section
namespace SparseCells
open Finset Multiplicity BlockShape BlockIndex SparseRank
variable {N L g t : ℕ}

structure Cell where
  tok : ℕ
  count : ℕ
  deriving DecidableEq

def payload (L a : ℕ) (k : Fin N → ℕ) (tag : Fin N → Bool) (v : Fin N → ℕ) : Cell :=
  let n := collect L a k (fun j => if tag j then 1 else 0)
  let z := collect L a k (fun j => if tag j then v j else 0)
  ⟨z/n,n⟩

theorem payload_eq (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (a : ℕ) (k : Fin N → ℕ) (tag : Fin N → Bool) (x : Fin N → ℕ)
    (ha : ∃ i, k i = a) (y : ℕ) (hy : y ∈ support x)
    (h : ∀ j, a = k j ∧ tag j = true ↔ x j = y) :
    payload L a k tag x = ⟨y,mult x y⟩ := by
  have he (v : Fin N → ℕ) : collect L a k (fun j => if tag j then v j else 0) =
      ∑ j ∈ univ.filter (fun j => x j = y), v j := by
    rw [collect_eq hl hn a k _ ha,sum_filter]
    exact sum_congr rfl fun j _ => by simp only [← h j,ite_and]
  have h₁ := he (fun _ => 1)
  rw [sum_const,smul_eq_mul,mul_one] at h₁
  have h₂ := he x
  rw [sum_congr (s₂:=univ.filter (fun j => x j = y)) rfl (g:=fun _ => y)
    (fun _ hj => (mem_filter.mp hj).2),sum_const,smul_eq_mul] at h₂
  have hp := Multiplicity.positive x y hy
  unfold mult at hp
  unfold payload
  dsimp only
  rw [h₁,h₂,Nat.mul_div_cancel_left _ hp]
  rfl

theorem payload_hit (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (a : ℕ) (k : Fin N → ℕ) (tag : Fin N → Bool) (x : Fin N → ℕ)
    (ha : ∃ i, k i = a) (h : 0 < (payload L a k tag x).count) :
    ∃ j, a = k j ∧ tag j = true := by
  by_contra! he
  have hh (j : Fin N) : (if a = k j then (if tag j then (1:ℕ) else 0) else 0) = 0 := by
    by_cases hj : a = k j
    · simp [hj,he j hj]
    · simp [hj]
  simp only [payload,collect_eq hl hn _ _ _ ha,hh,sum_const_zero] at h
  omega

def capWire (L : ℕ) (w : Fin N → State) (g : ℕ) :=
  (payload L 0 (fun _ => 0) (fun j => decide ((w j).r = BlockShape.top (w j).D g))
    (fun j => (w j).tok)).tok

theorem cap_eq [NeZero N] (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ) :
    capWire L (ranked x) = endpoint (support x) := by
  funext g
  let S := support x
  have hp : 0 < #S := pos (BlockIndex.mem x 0)
  have htop : BlockShape.top #S g < #S := by unfold BlockShape.top; omega
  obtain ⟨hy,hr⟩ := point htop
  let y := atRank S (BlockShape.top #S g)
  have he (j : Fin N) : (0:ℕ) = 0 ∧ decide (rank S (x j) = BlockShape.top #S g) = true ↔
      x j = y := by
    simp only [true_and,decide_eq_true_eq]
    exact ⟨fun h => inj (BlockIndex.mem x j) hy (h.trans hr.symm),fun h => by rw [h]; exact hr⟩
  have hv := payload_eq hl hn 0 (fun _ => 0) _ x ⟨0,rfl⟩ y hy he
  exact congrArg Cell.tok hv

def block (L : ℕ) (w : Fin N → State) (g t : ℕ) : Cell :=
  payload L g (fun j => (w j).group) (fun j => decide ((w j).off = t)) (fun j => (w j).tok)

theorem present [NeZero N] (x : Fin N → ℕ) (hg : g < groups #(support x)) :
    ∃ j, (ranked x j).group = g := by
  have ht := last (pos (BlockIndex.mem x 0)) hg
  obtain ⟨j,h⟩ := exists_processor x ht.1
  refine ⟨j,?_⟩
  change BlockIndex.rank (support x) (x j) / width #(support x) = g
  rw [h]
  exact ht.2

theorem block_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ) (i : Fin N) :
    block L (ranked x) (group (support x) (x i)) (off (support x) (x i)) =
      ⟨x i,mult x (x i)⟩ := by
  unfold block
  apply payload_eq hl hn _ _ _ x ⟨i,rfl⟩ _ (BlockIndex.mem x i)
  intro j
  rw [decide_eq_true_eq]
  change group (support x) (x i) = group (support x) (x j) ∧
    off (support x) (x j) = off (support x) (x i) ↔ x j = x i
  exact ⟨fun ⟨h,h'⟩ => slot_unique (BlockIndex.mem x j) (BlockIndex.mem x i) h.symm h',
    fun h => by rw [h]; simp⟩

theorem block_hit [NeZero N] (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hg : g < groups #(support x)) (h : 0 < (block L (ranked x) g t).count) :
    ∃ j, group (support x) (x j) = g ∧ off (support x) (x j) = t ∧
      block L (ranked x) g t = ⟨x j,mult x (x j)⟩ := by
  obtain ⟨j,hj,h'⟩ := payload_hit hl hn _ _ _ _ (present x hg) h
  rw [decide_eq_true_eq] at h'
  exact ⟨j,hj.symm,h',by rw [hj,← h']; exact block_eq hl hn x j⟩

end SparseCells
