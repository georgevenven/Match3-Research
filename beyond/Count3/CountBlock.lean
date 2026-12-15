import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# CountBlock: Reusable Unordered-Block Sum Identity and Residue Interval Partitions

This module provides:
1. A reusable unordered-block sum identity (`sum_unorderedBlocks_blockScanSum` and
   `sum_indexedBlocks_blockScanSum`) for counting matching pairs `(i, j) ∈ A ×ˢ B` with
   `f i = g j` by partitioning the key/residue space into arbitrary pairwise-disjoint
   blocks, counting keys of `f` inside each block, and scanning `j ∈ B` for matching
   entries.
2. Specialization to additive groups (`f i + g j = target`) and specifically to
   Ewer et al.'s `Count3` problem over ordered pairs `(i, j) ∈ Fin n × Fin n`
   (allowing `i = j` and allowing `i = last` or `j = last`), with target `-x_last mod n`
   and final output modulo `n`.
3. Concrete residue-interval blocks `[s * B, min ((s + 1) * B) n)` for any `B > 0` and
   `n > 0`, lifted to `ZMod n`, together with pairwise disjointness, coverage, and
   block-size bounds `≤ B`.
-/

namespace CountLean

section UnorderedBlockIdentity

variable {α β R ι : Type*} [DecidableEq R]

/-- Block-local frequency table of `f` over `A`: returns the number of `i ∈ A` with
`f i = r` when `r ∈ U`, and `0` otherwise. -/
def blockFreq (A : Finset α) (f : α → R) (U : Finset R) (r : R) : ℕ :=
  if r ∈ U then (A.filter (fun i => f i = r)).card else 0

/-- Scanning `j ∈ B` against the block-local frequency table of `f` on `U` using
lookup key `g j`. -/
def blockScanSum (A : Finset α) (B : Finset β) (f : α → R) (g : β → R) (U : Finset R) : ℕ :=
  ∑ j ∈ B, blockFreq A f U (g j)

/-- Expressing `blockScanSum` as a sum over keys `r ∈ U` of products of fiber sizes. -/
theorem blockScanSum_eq_sum_mul (A : Finset α) (B : Finset β) (f : α → R) (g : β → R)
    (U : Finset R) :
    blockScanSum A B f g U =
      ∑ r ∈ U, (A.filter (fun i => f i = r)).card * (B.filter (fun j => g j = r)).card := by
  classical
  unfold blockScanSum blockFreq
  have h1 :
      ∑ j ∈ B, (if g j ∈ U then (A.filter (fun i => f i = g j)).card else 0) =
        ∑ j ∈ B, ∑ r ∈ U, if g j = r then (A.filter (fun i => f i = r)).card else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hmem : g j ∈ U
    · rw [if_pos hmem]
      symm
      rw [Finset.sum_ite_eq U (g j) (fun r => (A.filter (fun i => f i = r)).card)]
      simp [hmem]
    · rw [if_neg hmem]
      symm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hne : g j ≠ r := fun h => hmem (h ▸ hr)
      simp [hne]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Each single block's scan sum counts exactly the ordered pairs `(i, j) ∈ A ×ˢ B`
with `f i = g j` and `f i ∈ U`. -/
theorem blockScanSum_eq_card_pairs (A : Finset α) (B : Finset β) (f : α → R) (g : β → R)
    (U : Finset R) :
    blockScanSum A B f g U =
      ((A ×ˢ B).filter (fun p => f p.1 = g p.2 ∧ f p.1 ∈ U)).card := by
  classical
  rw [blockScanSum_eq_sum_mul]
  have hpart :
      (A ×ˢ B).filter (fun p => f p.1 = g p.2 ∧ f p.1 ∈ U) =
        U.biUnion (fun r => (A.filter (fun i => f i = r)) ×ˢ (B.filter (fun j => g j = r))) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hi, hj⟩, hfg, hfU⟩
      exact ⟨f i, hfU, ⟨hi, rfl⟩, ⟨hj, hfg.symm⟩⟩
    · rintro ⟨r, hrU, ⟨hi, hfi⟩, ⟨hj, hgj⟩⟩
      exact ⟨⟨hi, hj⟩, hfi.trans hgj.symm, hfi ▸ hrU⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_product]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.2 fun ⟨i, j⟩ h₁ h₂ => ?_
    simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)

/-- Reusable unordered-block sum identity (indexed form): for any finite index set `S`
and pairwise-disjoint family `blk : ι → Finset R` covering `f '' A`, summing
`blockScanSum` over `s ∈ S` yields the exact count of matching ordered pairs in `A ×ˢ B`. -/
theorem sum_indexedBlocks_blockScanSum (A : Finset α) (B : Finset β) (f : α → R) (g : β → R)
    (S : Finset ι) (blk : ι → Finset R)
    (hdisj : (S : Set ι).PairwiseDisjoint blk)
    (hcover : ∀ i ∈ A, f i ∈ S.biUnion blk) :
    ∑ s ∈ S, blockScanSum A B f g (blk s) =
      ((A ×ˢ B).filter (fun p => f p.1 = g p.2)).card := by
  classical
  have hstep :
      ∑ s ∈ S, blockScanSum A B f g (blk s) =
        ∑ s ∈ S, ((A ×ˢ B).filter (fun p => f p.1 = g p.2 ∧ f p.1 ∈ blk s)).card :=
    Finset.sum_congr rfl fun s _ => blockScanSum_eq_card_pairs A B f g (blk s)
  rw [hstep, ← Finset.card_biUnion]
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨s, _, ⟨⟨hi, hj⟩, hfg, _⟩⟩
      exact ⟨⟨hi, hj⟩, hfg⟩
    · rintro ⟨⟨hi, hj⟩, hfg⟩
      have hcov := hcover i hi
      rw [Finset.mem_biUnion] at hcov
      rcases hcov with ⟨s, hs, hfs⟩
      exact ⟨s, hs, ⟨hi, hj⟩, hfg, hfs⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ => ?_
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact Finset.disjoint_left.mp (hdisj hs₁ hs₂ hne) hp₁.2.2 hp₂.2.2

/-- Variant of `sum_indexedBlocks_blockScanSum` where the blocks cover `g '' B` instead of `f '' A`. -/
theorem sum_indexedBlocks_blockScanSum_of_cover_right (A : Finset α) (B : Finset β)
    (f : α → R) (g : β → R) (S : Finset ι) (blk : ι → Finset R)
    (hdisj : (S : Set ι).PairwiseDisjoint blk)
    (hcover : ∀ j ∈ B, g j ∈ S.biUnion blk) :
    ∑ s ∈ S, blockScanSum A B f g (blk s) =
      ((A ×ˢ B).filter (fun p => f p.1 = g p.2)).card := by
  classical
  have hstep :
      ∑ s ∈ S, blockScanSum A B f g (blk s) =
        ∑ s ∈ S, ((A ×ˢ B).filter (fun p => f p.1 = g p.2 ∧ f p.1 ∈ blk s)).card :=
    Finset.sum_congr rfl fun s _ => blockScanSum_eq_card_pairs A B f g (blk s)
  rw [hstep, ← Finset.card_biUnion]
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨s, _, ⟨⟨hi, hj⟩, hfg, _⟩⟩
      exact ⟨⟨hi, hj⟩, hfg⟩
    · rintro ⟨⟨hi, hj⟩, hfg⟩
      have hcov := hcover j hj
      rw [Finset.mem_biUnion] at hcov
      rcases hcov with ⟨s, hs, hgs⟩
      exact ⟨s, hs, ⟨hi, hj⟩, hfg, hfg.symm ▸ hgs⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ => ?_
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact Finset.disjoint_left.mp (hdisj hs₁ hs₂ hne) hp₁.2.2 hp₂.2.2

/-- Reusable unordered-block sum identity (unindexed `Finset (Finset R)` form):
no ordering on the blocks is assumed. -/
theorem sum_unorderedBlocks_blockScanSum (A : Finset α) (B : Finset β) (f : α → R) (g : β → R)
    (blocks : Finset (Finset R))
    (hdisj : (blocks : Set (Finset R)).PairwiseDisjoint id)
    (hcover : ∀ i ∈ A, f i ∈ blocks.biUnion id) :
    ∑ U ∈ blocks, blockScanSum A B f g U =
      ((A ×ˢ B).filter (fun p => f p.1 = g p.2)).card :=
  sum_indexedBlocks_blockScanSum A B f g blocks id hdisj hcover

/-- Additive-group specialization: counting ordered pairs `(i, j) ∈ A ×ˢ B` with
`f i + g j = target` via complementary lookup `j ↦ target - g j`. -/
theorem sum_indexedBlocks_add_eq_target {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset α) (B : Finset β) (f : α → G) (g : β → G) (target : G)
    (S : Finset ι) (blk : ι → Finset G)
    (hdisj : (S : Set ι).PairwiseDisjoint blk)
    (hcover : ∀ i ∈ A, f i ∈ S.biUnion blk) :
    ∑ s ∈ S, blockScanSum A B f (fun j => target - g j) (blk s) =
      ((A ×ˢ B).filter (fun p => f p.1 + g p.2 = target)).card := by
  rw [sum_indexedBlocks_blockScanSum A B f (fun j => target - g j) S blk hdisj hcover]
  congr 1
  ext ⟨i, j⟩
  simp [eq_sub_iff_add_eq]

/-- Unindexed `Finset (Finset G)` additive-group specialization. -/
theorem sum_unorderedBlocks_add_eq_target {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset α) (B : Finset β) (f : α → G) (g : β → G) (target : G)
    (blocks : Finset (Finset G))
    (hdisj : (blocks : Set (Finset G)).PairwiseDisjoint id)
    (hcover : ∀ i ∈ A, f i ∈ blocks.biUnion id) :
    ∑ U ∈ blocks, blockScanSum A B f (fun j => target - g j) U =
      ((A ×ˢ B).filter (fun p => f p.1 + g p.2 = target)).card :=
  sum_indexedBlocks_add_eq_target A B f g target blocks id hdisj hcover

end UnorderedBlockIdentity

section Count3Spec

/-- The last index `n - 1` of `Fin n` for `0 < n`. -/
def lastIdx {n : ℕ} (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

/-- All ordered pairs `(i, j) ∈ Fin n × Fin n` (allowing `i = j` and `i = last` or `j = last`)
such that `x i + x j + x (lastIdx hn) ≡ 0 (mod n)`. -/
def count3Pairs (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => ((x p.1 + x p.2 + x (lastIdx hn) : ℤ) : ZMod n) = 0)

/-- Exact (pre-modulo) count of valid ordered pairs for `Count3`. -/
def count3Raw (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ) : ℕ :=
  (count3Pairs n hn x).card

/-- Ewer et al.'s `Count3(x_0, ..., x_{n-1})`: number of ordered pairs `(i, j) ∈ (Fin n)^2`
with `x_i + x_j + x_{last} ≡ 0 (mod n)`, reduced modulo `n`. -/
def count3Spec (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ) : ℕ :=
  count3Raw n hn x % n

lemma zmod_cast_eq_zero_iff_emod (n : ℕ) (a : ℤ) :
    ((a : ZMod n) = 0) ↔ a % (n : ℤ) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

lemma zmod_triple_eq_zero_iff_add_eq_neg (n : ℕ) (a b c : ℤ) :
    (((a + b + c : ℤ) : ZMod n) = 0) ↔ (a : ZMod n) + (b : ZMod n) = -(c : ZMod n) := by
  push_cast
  constructor
  · intro h
    exact eq_neg_of_add_eq_zero_left h
  · intro h
    rw [h, neg_add_cancel]

lemma count3Pairs_eq_emod_filter (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ) :
    count3Pairs n hn x =
      Finset.univ.filter (fun p : Fin n × Fin n => (x p.1 + x p.2 + x (lastIdx hn)) % (n : ℤ) = 0) := by
  ext p
  simp only [count3Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact zmod_cast_eq_zero_iff_emod n _

/-- Explicit witness that diagonal pairs `(i, i)` are included in `count3Pairs`. -/
theorem mem_count3Pairs_diag (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ) (i : Fin n)
    (h : ((x i + x i + x (lastIdx hn) : ℤ) : ZMod n) = 0) :
    (i, i) ∈ count3Pairs n hn x := by
  simp only [count3Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- Explicit witness that pairs with `i = lastIdx hn` are included in `count3Pairs`. -/
theorem mem_count3Pairs_left_last (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ) (j : Fin n)
    (h : ((x (lastIdx hn) + x j + x (lastIdx hn) : ℤ) : ZMod n) = 0) :
    (lastIdx hn, j) ∈ count3Pairs n hn x := by
  simp only [count3Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- Explicit witness that pairs with `j = lastIdx hn` are included in `count3Pairs`. -/
theorem mem_count3Pairs_right_last (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ) (i : Fin n)
    (h : ((x i + x (lastIdx hn) + x (lastIdx hn) : ℤ) : ZMod n) = 0) :
    (i, lastIdx hn) ∈ count3Pairs n hn x := by
  simp only [count3Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- Explicit witness that `(last, last)` itself is included in `count3Pairs`. -/
theorem mem_count3Pairs_both_last (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ)
    (h : ((x (lastIdx hn) + x (lastIdx hn) + x (lastIdx hn) : ℤ) : ZMod n) = 0) :
    (lastIdx hn, lastIdx hn) ∈ count3Pairs n hn x := by
  simp only [count3Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- Specialization of the unordered-block sum identity to `count3Raw`:
for any pairwise-disjoint cover `blk : ι → Finset (ZMod n)` of `ZMod n` over `S`,
summing block scans with target `-x_last mod n` gives `count3Raw n hn x`. -/
theorem sum_indexedBlocks_count3Raw {ι : Type*} (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ)
    (S : Finset ι) (blk : ι → Finset (ZMod n))
    (hdisj : (S : Set ι).PairwiseDisjoint blk)
    (hcover : ∀ r : ZMod n, r ∈ S.biUnion blk) :
    ∑ s ∈ S,
      blockScanSum (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
        (fun i => (x i : ZMod n))
        (fun j => -(x (lastIdx hn) : ZMod n) - (x j : ZMod n))
        (blk s) = count3Raw n hn x := by
  have h :=
    sum_indexedBlocks_add_eq_target
      (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (fun i => (x i : ZMod n)) (fun j => (x j : ZMod n)) (-(x (lastIdx hn) : ZMod n))
      S blk hdisj (fun i _ => hcover (x i : ZMod n))
  rw [h]
  unfold count3Raw count3Pairs
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  exact (zmod_triple_eq_zero_iff_add_eq_neg n (x i) (x j) (x (lastIdx hn))).symm

/-- Modulo-`n` version for `count3Spec`. -/
theorem sum_indexedBlocks_count3Spec {ι : Type*} (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ)
    (S : Finset ι) (blk : ι → Finset (ZMod n))
    (hdisj : (S : Set ι).PairwiseDisjoint blk)
    (hcover : ∀ r : ZMod n, r ∈ S.biUnion blk) :
    (∑ s ∈ S,
      blockScanSum (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
        (fun i => (x i : ZMod n))
        (fun j => -(x (lastIdx hn) : ZMod n) - (x j : ZMod n))
        (blk s)) % n = count3Spec n hn x := by
  rw [sum_indexedBlocks_count3Raw n hn x S blk hdisj hcover]
  rfl

/-- Unindexed `Finset (Finset (ZMod n))` version for `count3Spec`. -/
theorem sum_unorderedBlocks_count3Spec (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ)
    (blocks : Finset (Finset (ZMod n)))
    (hdisj : (blocks : Set (Finset (ZMod n))).PairwiseDisjoint id)
    (hcover : ∀ r : ZMod n, r ∈ blocks.biUnion id) :
    (∑ U ∈ blocks,
      blockScanSum (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
        (fun i => (x i : ZMod n))
        (fun j => -(x (lastIdx hn) : ZMod n) - (x j : ZMod n))
        U) % n = count3Spec n hn x :=
  sum_indexedBlocks_count3Spec n hn x blocks id hdisj hcover

end Count3Spec

section IntervalBlocks

/-- Number of blocks of width `B` needed to cover `{0, ..., n - 1}`, i.e. `⌈n / B⌉`. -/
def numBlocks (n B : ℕ) : ℕ := (n + B - 1) / B

/-- The `s`-th residue interval block `[s * B, min ((s + 1) * B) n)` as a `Finset ℕ`. -/
def natBlock (n B s : ℕ) : Finset ℕ :=
  Finset.Ico (s * B) (min ((s + 1) * B) n)

theorem numBlocks_pos {n B : ℕ} (hn : 0 < n) (hB : 0 < B) : 0 < numBlocks n B := by
  unfold numBlocks
  exact Nat.div_pos (by omega) hB

theorem le_numBlocks_mul {n B : ℕ} (hB : 0 < B) : n ≤ numBlocks n B * B := by
  unfold numBlocks
  have hmod : (n + B - 1) % B < B := Nat.mod_lt _ hB
  have hdiv := Nat.div_add_mod (n + B - 1) B
  rw [Nat.mul_comm] at hdiv
  omega

theorem numBlocks_mul_lt {n B : ℕ} (hn : 0 < n) (hB : 0 < B) :
    numBlocks n B * B < n + B := by
  unfold numBlocks
  have h1 : (n + B - 1) / B * B ≤ n + B - 1 := Nat.div_mul_le_self (n + B - 1) B
  omega

theorem numBlocks_le_of_le_mul {n B k : ℕ} (hB : 0 < B) (h : n ≤ k * B) :
    numBlocks n B ≤ k := by
  unfold numBlocks
  rw [Nat.div_le_iff_le_mul_add_pred hB, Nat.mul_comm B k]
  omega

theorem div_lt_numBlocks {n B r : ℕ} (hB : 0 < B) (hr : r < n) :
    r / B < numBlocks n B := by
  have h1 : r < numBlocks n B * B := lt_of_lt_of_le hr (le_numBlocks_mul hB)
  exact (Nat.div_lt_iff_lt_mul hB).2 h1

theorem mem_natBlock_iff (n B s r : ℕ) :
    r ∈ natBlock n B s ↔ s * B ≤ r ∧ r < min ((s + 1) * B) n := by
  simp [natBlock]

theorem natBlock_mem_div_eq {n B s r : ℕ} (hB : 0 < B) (hr : r ∈ natBlock n B s) :
    r / B = s := by
  rw [mem_natBlock_iff] at hr
  have hlt : r < (s + 1) * B := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have h1 : s ≤ r / B := (Nat.le_div_iff_mul_le hB).2 hr.1
  have h2 : r / B < s + 1 := (Nat.div_lt_iff_lt_mul hB).2 hlt
  omega

theorem natBlock_pairwiseDisjoint (n B : ℕ) (hB : 0 < B) :
    ((Finset.range (numBlocks n B) : Finset ℕ) : Set ℕ).PairwiseDisjoint (natBlock n B) := by
  intro s₁ _ s₂ _ hne
  refine Finset.disjoint_left.2 fun r hr₁ hr₂ => ?_
  have e1 := natBlock_mem_div_eq hB hr₁
  have e2 := natBlock_mem_div_eq hB hr₂
  exact hne (e1.symm.trans e2)

theorem natBlock_biUnion (n B : ℕ) (hB : 0 < B) :
    (Finset.range (numBlocks n B)).biUnion (natBlock n B) = Finset.range n := by
  ext r
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_natBlock_iff]
  constructor
  · rintro ⟨s, _, _, hr⟩
    exact lt_of_lt_of_le hr (min_le_right _ _)
  · intro hr
    refine ⟨r / B, div_lt_numBlocks hB hr, ?_, ?_⟩
    · exact Nat.div_mul_le_self r B
    · refine lt_min ?_ hr
      have hdiv := Nat.div_add_mod r B
      have hmod := Nat.mod_lt r hB
      have hmul : (r / B + 1) * B = B * (r / B) + B := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega

theorem natBlock_card_le (n B s : ℕ) : (natBlock n B s).card ≤ B := by
  rw [natBlock, Nat.card_Ico]
  have h1 : min ((s + 1) * B) n ≤ (s + 1) * B := min_le_left _ _
  have h2 : (s + 1) * B = s * B + B := by rw [Nat.add_mul, Nat.one_mul]
  omega

theorem natBlock_nonempty {n B s : ℕ} (hB : 0 < B) (hs : s < numBlocks n B) :
    (natBlock n B s).Nonempty := by
  refine ⟨s * B, ?_⟩
  rw [mem_natBlock_iff]
  refine ⟨le_rfl, lt_min ?_ ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · unfold numBlocks at hs
    have hle : (s + 1) * B ≤ (n + B - 1) / B * B := Nat.mul_le_mul_right B hs
    have hle2 : (n + B - 1) / B * B ≤ n + B - 1 := Nat.div_mul_le_self _ B
    have hmul : (s + 1) * B = s * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The `s`-th residue block lifted to `ZMod n` via `ZMod.val`. -/
def zmodBlock (n : ℕ) [NeZero n] (B s : ℕ) : Finset (ZMod n) :=
  Finset.univ.filter (fun r : ZMod n => r.val ∈ natBlock n B s)

theorem zmodBlock_pairwiseDisjoint (n : ℕ) [NeZero n] (B : ℕ) (hB : 0 < B) :
    ((Finset.range (numBlocks n B) : Finset ℕ) : Set ℕ).PairwiseDisjoint (zmodBlock n B) := by
  intro s₁ hs₁ s₂ hs₂ hne
  refine Finset.disjoint_left.2 fun r hr₁ hr₂ => ?_
  simp only [zmodBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
  exact Finset.disjoint_left.mp (natBlock_pairwiseDisjoint n B hB hs₁ hs₂ hne) hr₁ hr₂

theorem zmodBlock_cover (n : ℕ) [NeZero n] (B : ℕ) (hB : 0 < B) (r : ZMod n) :
    r ∈ (Finset.range (numBlocks n B)).biUnion (zmodBlock n B) := by
  have hval : r.val ∈ Finset.range n := Finset.mem_range.2 (ZMod.val_lt r)
  rw [← natBlock_biUnion n B hB, Finset.mem_biUnion] at hval
  rcases hval with ⟨s, hs, hmem⟩
  rw [Finset.mem_biUnion]
  exact ⟨s, hs, by simp only [zmodBlock, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmem⟩

theorem zmodBlock_card_le (n : ℕ) [NeZero n] (B s : ℕ) : (zmodBlock n B s).card ≤ B := by
  calc
    (zmodBlock n B s).card
        = ((zmodBlock n B s).image ZMod.val).card :=
          (Finset.card_image_of_injective _ (ZMod.val_injective n)).symm
    _ ≤ (natBlock n B s).card := by
          refine Finset.card_le_card ?_
          intro m hm
          rcases Finset.mem_image.1 hm with ⟨r, hr, rfl⟩
          simp only [zmodBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact hr
    _ ≤ B := natBlock_card_le n B s

/-- Direct instantiation of the unordered-block identity on the concrete interval blocks
`zmodBlock n B s` for any `n > 0` and `B > 0`. -/
theorem sum_zmodBlocks_count3Spec (n B : ℕ) (hn : 0 < n) (hB : 0 < B) (x : Fin n → ℤ) :
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (∑ s ∈ Finset.range (numBlocks n B),
      blockScanSum (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
        (fun i => (x i : ZMod n))
        (fun j => -(x (lastIdx hn) : ZMod n) - (x j : ZMod n))
        (zmodBlock n B s)) % n = count3Spec n hn x := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact sum_indexedBlocks_count3Spec n hn x
    (Finset.range (numBlocks n B)) (zmodBlock n B)
    (zmodBlock_pairwiseDisjoint n B hB)
    (zmodBlock_cover n B hB)

end IntervalBlocks

end CountLean
