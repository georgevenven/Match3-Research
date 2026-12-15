import CountBlock
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Count3Algo: Executable Array-Backed Count3 Blocking Algorithm and Correctness

This module implements residue blocking for Ewer et al.'s `Count3` using a fixed-size
`Array ℕ` frequency table of length `B` for each residue block
`[s * B, min ((s + 1) * B) n)`, and proves for all `n > 0`, `B > 0`, and `x : Fin n → ℤ`:
- Table size invariant: `(fillBlockTable n B s res).size = B`.
- Table entry invariant & word bound: every table entry equals the exact residue count
  in the block and is `≤ n`.
- Exact block sum correspondence with `CountBlock.blockScanSum` on `natBlock` and `zmodBlock`.
- End-to-end correctness: `count3Blocked n B hn x = count3Spec n hn x` (both raw count
  and modulo `n`), plus equivalence with the direct count (naive double loop)
  and the full histogram (block size `B = n`).
-/

namespace CountLean

section ResidueHelpers

/-- Canonical Euclidean residue of `a : ℤ` modulo `n : ℕ` in `{0, ..., n - 1}` (for `n > 0`). -/
def resMod (n : ℕ) (a : ℤ) : ℕ :=
  (a.emod n).toNat

/-- Complementary residue `(-lastVal - b) mod n` in `{0, ..., n - 1}` (for `n > 0`). -/
def compMod (n : ℕ) (lastVal b : ℤ) : ℕ :=
  ((-lastVal - b).emod n).toNat

theorem resMod_lt {n : ℕ} (hn : 0 < n) (a : ℤ) : resMod n a < n := by
  unfold resMod
  have hn' : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.2 hn
  have hnonneg : 0 ≤ a.emod n := Int.emod_nonneg a (ne_of_gt hn')
  have hlt : a.emod n < (n : ℤ) := Int.emod_lt_of_pos a hn'
  omega

theorem resMod_cast_zmod {n : ℕ} (hn : 0 < n) (a : ℤ) :
    ((resMod n a : ℕ) : ZMod n) = (a : ZMod n) := by
  unfold resMod
  have hn' : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.2 hn
  have hnonneg : 0 ≤ a.emod n := Int.emod_nonneg a (ne_of_gt hn')
  have htoNat : ((a.emod n).toNat : ℤ) = a.emod n := Int.toNat_of_nonneg hnonneg
  calc
    (((a.emod n).toNat : ℕ) : ZMod n)
        = ((((a.emod n).toNat : ℤ) : ZMod n)) := by rw [Int.cast_natCast]
    _ = ((a.emod n : ℤ) : ZMod n) := by rw [htoNat]
    _ = (a : ZMod n) := by
          rw [ZMod.intCast_eq_intCast_iff]
          exact Int.mod_modEq a n

theorem resMod_eq_zmod_val {n : ℕ} [NeZero n] (a : ℤ) :
    resMod n a = (a : ZMod n).val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← resMod_cast_zmod hn a, ZMod.val_natCast_of_lt (resMod_lt hn a)]

theorem compMod_eq_zmod_val {n : ℕ} [NeZero n] (lastVal b : ℤ) :
    compMod n lastVal b = (-(lastVal : ZMod n) - (b : ZMod n)).val := by
  unfold compMod
  change resMod n (-lastVal - b) = (-(lastVal : ZMod n) - (b : ZMod n)).val
  rw [resMod_eq_zmod_val]
  push_cast
  rfl

end ResidueHelpers

section ExecutableBlockingAlgorithm

/-- Single update step of pass 1: if `res i ∈ [lo, hi)`, increment slot `res i - lo`. -/
def fillBlockStep {n : ℕ} (lo hi : ℕ) (res : Fin n → ℕ) (tbl : Array ℕ) (i : Fin n) : Array ℕ :=
  let r := res i
  if lo ≤ r ∧ r < hi then
    tbl.setIfInBounds (r - lo) (tbl.getD (r - lo) 0 + 1)
  else
    tbl

/-- Pass 1 for block `s`: allocate a zero-initialized `Array ℕ` of length `B` and count
all `i : Fin n` whose residue `res i` lies in `[s * B, min ((s + 1) * B) n)`. -/
def fillBlockTable (n B s : ℕ) (res : Fin n → ℕ) : Array ℕ :=
  let lo := s * B
  let hi := min ((s + 1) * B) n
  (List.finRange n).foldl (fillBlockStep lo hi res) (Array.replicate B 0)

/-- Pass 2 for block `s`: scan all `j : Fin n`; whenever the complementary residue `comp j`
lies in `[s * B, min ((s + 1) * B) n)`, add `tbl[comp j - lo]` to the running total. -/
def scanBlockTable (n B s : ℕ) (comp : Fin n → ℕ) (tbl : Array ℕ) : ℕ :=
  let lo := s * B
  let hi := min ((s + 1) * B) n
  (List.finRange n).foldl
    (fun acc j =>
      let c := comp j
      if lo ≤ c ∧ c < hi then
        acc + tbl.getD (c - lo) 0
      else
        acc)
    0

/-- Pre-modulo `Count3` blocking algorithm over all `numBlocks n B` residue blocks. -/
def count3BlockedRaw (n B : ℕ) (hn : 0 < n) (x : Fin n → ℤ) : ℕ :=
  let res (i : Fin n) : ℕ := resMod n (x i)
  let lastVal : ℤ := x (lastIdx hn)
  let comp (j : Fin n) : ℕ := compMod n lastVal (x j)
  (List.range (numBlocks n B)).foldl
    (fun acc s => acc + scanBlockTable n B s comp (fillBlockTable n B s res))
    0

/-- Residue blocking for `Count3` returning the final count modulo `n`. -/
def count3Blocked (n B : ℕ) (hn : 0 < n) (x : Fin n → ℤ) : ℕ :=
  count3BlockedRaw n B hn x % n

/-- Natural-number sequence wrapper for `count3Blocked`. -/
def count3BlockedNat (n B : ℕ) (hn : 0 < n) (x : Fin n → ℕ) : ℕ :=
  count3Blocked n B hn (fun i => (x i : ℤ))

/-- Natural-number sequence wrapper for `count3Spec`. -/
def count3SpecNat (n : ℕ) (hn : 0 < n) (x : Fin n → ℕ) : ℕ :=
  count3Spec n hn (fun i => (x i : ℤ))

/-- The direct count (naive `O(n^2)` time, `O(1)` space double loop). -/
def count3Naive (n : ℕ) (hn : 0 < n) (x : Fin n → ℤ) : ℕ :=
  let lastVal := x (lastIdx hn)
  let raw :=
    (List.finRange n).foldl
      (fun acc i =>
        (List.finRange n).foldl
          (fun acc' j => if (x i + x j + lastVal) % (n : ℤ) = 0 then acc' + 1 else acc')
          acc)
      0
  raw % n

end ExecutableBlockingAlgorithm

section ArrayInvariants

private lemma array_getD_eq_getElem {tbl : Array ℕ} {d : ℕ} (hd : d < tbl.size) :
    tbl.getD d 0 = tbl[d] := by
  simp [Array.getD, hd]

private lemma array_getD_of_ge {tbl : Array ℕ} {d : ℕ} (hd : tbl.size ≤ d) :
    tbl.getD d 0 = 0 := by
  have hnot : ¬ d < tbl.size := Nat.not_lt.2 hd
  simp [Array.getD, hnot]

private lemma fillBlockStep_size {n : ℕ} (lo hi : ℕ) (res : Fin n → ℕ) (tbl : Array ℕ)
    (i : Fin n) :
    (fillBlockStep lo hi res tbl i).size = tbl.size := by
  unfold fillBlockStep
  dsimp only
  split_ifs <;> simp

private lemma foldl_fillBlockStep_size {n : ℕ} (lo hi : ℕ) (res : Fin n → ℕ)
    (l : List (Fin n)) (tbl : Array ℕ) :
    (l.foldl (fillBlockStep lo hi res) tbl).size = tbl.size := by
  induction l generalizing tbl with
  | nil => rfl
  | cons i l ih =>
      simp only [List.foldl_cons]
      rw [ih, fillBlockStep_size]

/-- Exact space invariant: the block frequency table always has length exactly `B`. -/
theorem fillBlockTable_size (n B s : ℕ) (res : Fin n → ℕ) :
    (fillBlockTable n B s res).size = B := by
  unfold fillBlockTable
  rw [foldl_fillBlockStep_size]
  simp

private lemma fillBlockStep_getD {n : ℕ} (lo hi B : ℕ) (hhi : hi ≤ lo + B)
    (res : Fin n → ℕ) (tbl : Array ℕ) (hsz : tbl.size = B) (i : Fin n)
    (d : ℕ) (hd : d < B) :
    (fillBlockStep lo hi res tbl i).getD d 0 =
      tbl.getD d 0 + if lo + d < hi ∧ res i = lo + d then 1 else 0 := by
  unfold fillBlockStep
  by_cases hrange : lo ≤ res i ∧ res i < hi
  · rw [if_pos hrange]
    have hidx : res i - lo < tbl.size := by omega
    have hd' : d < tbl.size := hsz ▸ hd
    have hsz' : (tbl.setIfInBounds (res i - lo) (tbl.getD (res i - lo) 0 + 1)).size = tbl.size := by
      simp
    rw [array_getD_eq_getElem (hsz' ▸ hd'), Array.getElem_setIfInBounds]
    by_cases heq : res i - lo = d
    · have hres : res i = lo + d := by omega
      have hlt : lo + d < hi := by omega
      rw [if_pos heq, if_pos ⟨hlt, hres⟩, heq, array_getD_eq_getElem hd']
    · have hne : ¬ (lo + d < hi ∧ res i = lo + d) := by
        intro h
        exact heq (by omega)
      rw [if_neg heq, if_neg hne, array_getD_eq_getElem hd', add_zero]
  · rw [if_neg hrange]
    have hne : ¬ (lo + d < hi ∧ res i = lo + d) := by
      intro h
      exact hrange ⟨by omega, by omega⟩
    rw [if_neg hne, add_zero]

private lemma foldl_fillBlockStep_getD {n : ℕ} (lo hi B : ℕ) (hhi : hi ≤ lo + B)
    (res : Fin n → ℕ) (l : List (Fin n)) (tbl : Array ℕ) (hsz : tbl.size = B)
    (d : ℕ) (hd : d < B) :
    (l.foldl (fillBlockStep lo hi res) tbl).getD d 0 =
      tbl.getD d 0 +
        if lo + d < hi then (l.filter (fun i => decide (res i = lo + d))).length else 0 := by
  induction l generalizing tbl with
  | nil => simp
  | cons i l ih =>
      simp only [List.foldl_cons]
      have hsz1 : (fillBlockStep lo hi res tbl i).size = B := by
        rw [fillBlockStep_size, hsz]
      rw [ih (fillBlockStep lo hi res tbl i) hsz1]
      rw [fillBlockStep_getD lo hi B hhi res tbl hsz i d hd]
      by_cases hlt : lo + d < hi
      · rw [if_pos hlt, if_pos hlt]
        by_cases hres : res i = lo + d
        · rw [if_pos ⟨hlt, hres⟩]
          simp [hres]
          omega
        · rw [if_neg (by intro h; exact hres h.2)]
          simp [hres]
      · rw [if_neg hlt, if_neg hlt, if_neg (by intro h; exact hlt h.1)]

private lemma list_finRange_filter_length_eq_card {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter (fun i => decide (p i))).length =
      (Finset.univ.filter p).card := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hndf : ((List.finRange n).filter (fun i => decide (p i))).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hndf]
  congr 1
  ext i
  simp

/-- Exact entry invariant: after pass 1, slot `d < B` holds the exact count of `i : Fin n`
with `res i = s * B + d` (when `s * B + d < min ((s + 1) * B) n`), and `0` otherwise. -/
theorem fillBlockTable_getD (n B s : ℕ) (res : Fin n → ℕ) (d : ℕ) (hd : d < B) :
    (fillBlockTable n B s res).getD d 0 =
      if s * B + d < min ((s + 1) * B) n then
        (Finset.univ.filter (fun i : Fin n => res i = s * B + d)).card
      else 0 := by
  unfold fillBlockTable
  have hhi : min ((s + 1) * B) n ≤ s * B + B := by
    calc
      min ((s + 1) * B) n ≤ (s + 1) * B := min_le_left _ _
      _ = s * B + B := by rw [Nat.add_mul, Nat.one_mul]
  have hsz : (Array.replicate B 0).size = B := by simp
  rw [foldl_fillBlockStep_getD (s * B) (min ((s + 1) * B) n) B hhi res (List.finRange n)
        (Array.replicate B 0) hsz d hd]
  have hzero : (Array.replicate B 0).getD d 0 = 0 := by
    rw [array_getD_eq_getElem (by simpa using hd)]
    simp
  rw [hzero, zero_add]
  by_cases hlt : s * B + d < min ((s + 1) * B) n
  · rw [if_pos hlt, if_pos hlt, list_finRange_filter_length_eq_card]
  · rw [if_neg hlt, if_neg hlt]

/-- Counter word-size invariant: every entry of `fillBlockTable` is at most `n`. -/
theorem fillBlockTable_entry_le (n B s : ℕ) (res : Fin n → ℕ) (d : ℕ) :
    (fillBlockTable n B s res).getD d 0 ≤ n := by
  by_cases hd : d < B
  · rw [fillBlockTable_getD n B s res d hd]
    split_ifs
    · calc
        (Finset.univ.filter (fun i : Fin n => res i = s * B + d)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    · exact Nat.zero_le n
  · rw [array_getD_of_ge (by rw [fillBlockTable_size]; omega)]
    exact Nat.zero_le n

private lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, Nat.add_assoc]

private lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (f : α → ℕ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

private lemma list_finRange_map_sum {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [list_map_sum_eq_finset_sum _ (List.nodup_finRange n)]
  congr 1
  ext i
  simp

private lemma list_range_map_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ s ∈ Finset.range m, f s := by
  rw [list_map_sum_eq_finset_sum _ List.nodup_range]
  congr 1
  ext s
  simp

/-- Pass 2 of the array-backed algorithm computes exactly `blockScanSum` on `natBlock n B s`. -/
theorem scanBlockTable_eq_blockScanSum_nat (n B s : ℕ) (res comp : Fin n → ℕ) :
    scanBlockTable n B s comp (fillBlockTable n B s res) =
      blockScanSum (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
        res comp (natBlock n B s) := by
  unfold scanBlockTable
  have hfold :
      (List.finRange n).foldl
        (fun acc j =>
          let c := comp j
          if s * B ≤ c ∧ c < min ((s + 1) * B) n then
            acc + (fillBlockTable n B s res).getD (c - s * B) 0
          else acc)
        0 =
      (List.finRange n).foldl
        (fun acc j =>
          acc + if s * B ≤ comp j ∧ comp j < min ((s + 1) * B) n then
            (fillBlockTable n B s res).getD (comp j - s * B) 0
          else 0)
        0 := by
    congr 1
    funext acc j
    dsimp only
    split_ifs <;> omega
  rw [hfold, foldl_add_eq_sum, zero_add, list_finRange_map_sum]
  unfold blockScanSum blockFreq
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mem_natBlock_iff]
  by_cases hmem : s * B ≤ comp j ∧ comp j < min ((s + 1) * B) n
  · rw [if_pos hmem, if_pos hmem]
    have hd : comp j - s * B < B := by
      have h1 : comp j < (s + 1) * B := lt_of_lt_of_le hmem.2 (min_le_left _ _)
      have h2 : (s + 1) * B = s * B + B := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [fillBlockTable_getD n B s res (comp j - s * B) hd]
    have hadd : s * B + (comp j - s * B) = comp j := by omega
    rw [hadd, if_pos hmem.2]
  · rw [if_neg hmem, if_neg hmem]

/-- Lifting the single-block array scan to `ZMod n` residue blocks `zmodBlock n B s`. -/
theorem scanBlockTable_eq_blockScanSum_zmod (n B s : ℕ) (hn : 0 < n) (x : Fin n → ℤ) :
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    scanBlockTable n B s
        (fun j => compMod n (x (lastIdx hn)) (x j))
        (fillBlockTable n B s (fun i => resMod n (x i))) =
      blockScanSum (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
        (fun i => (x i : ZMod n))
        (fun j => -(x (lastIdx hn) : ZMod n) - (x j : ZMod n))
        (zmodBlock n B s) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [scanBlockTable_eq_blockScanSum_nat]
  unfold blockScanSum blockFreq
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcomp : compMod n (x (lastIdx hn)) (x j) = (-(x (lastIdx hn) : ZMod n) - (x j : ZMod n)).val :=
    compMod_eq_zmod_val (x (lastIdx hn)) (x j)
  have hmem_iff :
      compMod n (x (lastIdx hn)) (x j) ∈ natBlock n B s ↔
        (-(x (lastIdx hn) : ZMod n) - (x j : ZMod n)) ∈ zmodBlock n B s := by
    simp only [zmodBlock, Finset.mem_filter, Finset.mem_univ, true_and, hcomp]
  by_cases hm : compMod n (x (lastIdx hn)) (x j) ∈ natBlock n B s
  · rw [if_pos hm, if_pos (hmem_iff.1 hm)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcomp, resMod_eq_zmod_val]
    exact (ZMod.val_injective n).eq_iff
  · rw [if_neg hm, if_neg (fun h => hm (hmem_iff.2 h))]

end ArrayInvariants

section MainCorrectness

/-- Main pre-modulo correctness theorem: for any `n > 0`, `B > 0`, and `x : Fin n → ℤ`,
the executable array-backed blocking algorithm computes the exact ordered-pair count
`count3Raw n hn x`. -/
theorem count3BlockedRaw_eq_count3Raw {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (x : Fin n → ℤ) :
    count3BlockedRaw n B hn x = count3Raw n hn x := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  unfold count3BlockedRaw
  dsimp only
  rw [foldl_add_eq_sum, zero_add, list_range_map_sum]
  have hsum :
      ∑ s ∈ Finset.range (numBlocks n B),
        scanBlockTable n B s
          (fun j => compMod n (x (lastIdx hn)) (x j))
          (fillBlockTable n B s (fun i => resMod n (x i))) =
      ∑ s ∈ Finset.range (numBlocks n B),
        blockScanSum (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
          (fun i => (x i : ZMod n))
          (fun j => -(x (lastIdx hn) : ZMod n) - (x j : ZMod n))
          (zmodBlock n B s) :=
    Finset.sum_congr rfl fun s _ => scanBlockTable_eq_blockScanSum_zmod n B s hn x
  rw [hsum]
  exact sum_indexedBlocks_count3Raw n hn x
    (Finset.range (numBlocks n B)) (zmodBlock n B)
    (zmodBlock_pairwiseDisjoint n B hB)
    (zmodBlock_cover n B hB)

/-- Main `Count3` correctness theorem: for any `n > 0`, `B > 0`, and `x : Fin n → ℤ`,
`count3Blocked n B hn x = count3Spec n hn x`. -/
theorem count3Blocked_eq_count3Spec {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (x : Fin n → ℤ) :
    count3Blocked n B hn x = count3Spec n hn x := by
  unfold count3Blocked count3Spec
  rw [count3BlockedRaw_eq_count3Raw hn hB x]

/-- Natural-number sequence specialization of `count3Blocked_eq_count3Spec`. -/
theorem count3BlockedNat_eq_count3SpecNat {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (x : Fin n → ℕ) :
    count3BlockedNat n B hn x = count3SpecNat n hn x :=
  count3Blocked_eq_count3Spec hn hB (fun i => (x i : ℤ))

/-- Accumulator upper bound: the raw count never exceeds `n^2`. -/
theorem count3BlockedRaw_le_sq {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (x : Fin n → ℤ) :
    count3BlockedRaw n B hn x ≤ n * n := by
  rw [count3BlockedRaw_eq_count3Raw hn hB x]
  unfold count3Raw count3Pairs
  calc
    (Finset.univ.filter (fun p : Fin n × Fin n =>
        ((x p.1 + x p.2 + x (lastIdx hn) : ℤ) : ZMod n) = 0)).card
        ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp

/-- Output range bound: `count3Blocked` always returns a canonical residue `< n`. -/
theorem count3Blocked_lt {n B : ℕ} (hn : 0 < n) (x : Fin n → ℤ) :
    count3Blocked n B hn x < n :=
  Nat.mod_lt _ hn

/-- the direct count (`count3Naive`) agrees with `count3Spec`. -/
theorem count3Naive_eq_count3Spec {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) :
    count3Naive n hn x = count3Spec n hn x := by
  unfold count3Naive count3Spec count3Raw
  dsimp only
  congr 1
  have hinner :
      ∀ (i : Fin n) (acc : ℕ),
        (List.finRange n).foldl
          (fun acc' j => if (x i + x j + x (lastIdx hn)) % (n : ℤ) = 0 then acc' + 1 else acc')
          acc =
        acc + ((List.finRange n).map
          (fun j => if (x i + x j + x (lastIdx hn)) % (n : ℤ) = 0 then 1 else 0)).sum := by
    intro i acc
    have hf :
        (fun acc' (j : Fin n) =>
            if (x i + x j + x (lastIdx hn)) % (n : ℤ) = 0 then acc' + 1 else acc') =
        (fun acc' (j : Fin n) =>
            acc' + if (x i + x j + x (lastIdx hn)) % (n : ℤ) = 0 then 1 else 0) := by
      funext acc' j
      split_ifs <;> omega
    rw [hf, foldl_add_eq_sum]
  have houter :
      (List.finRange n).foldl
        (fun acc i =>
          (List.finRange n).foldl
            (fun acc' j => if (x i + x j + x (lastIdx hn)) % (n : ℤ) = 0 then acc' + 1 else acc')
            acc)
        0 =
      ∑ i : Fin n, ∑ j : Fin n,
        if (x i + x j + x (lastIdx hn)) % (n : ℤ) = 0 then 1 else 0 := by
    have hstep :
        (fun acc (i : Fin n) =>
          (List.finRange n).foldl
            (fun acc' j => if (x i + x j + x (lastIdx hn)) % (n : ℤ) = 0 then acc' + 1 else acc')
            acc) =
        (fun acc (i : Fin n) =>
          acc + ∑ j : Fin n, if (x i + x j + x (lastIdx hn)) % (n : ℤ) = 0 then 1 else 0) := by
      funext acc i
      rw [hinner, list_finRange_map_sum]
    rw [hstep, foldl_add_eq_sum, zero_add, list_finRange_map_sum]
  rw [houter, count3Pairs_eq_emod_filter]
  rw [Finset.card_filter, ← Fintype.sum_prod_type']

/-- The blocking algorithm agrees with the naive `O(n^2)` algorithm for every `B > 0`. -/
theorem count3Blocked_eq_count3Naive {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (x : Fin n → ℤ) :
    count3Blocked n B hn x = count3Naive n hn x := by
  rw [count3Blocked_eq_count3Spec hn hB x, count3Naive_eq_count3Spec hn x]

/-- The full histogram (`O(n)` full table) is the single-block `B = n` case. -/
theorem numBlocks_self {n : ℕ} (hn : 0 < n) : numBlocks n n = 1 := by
  unfold numBlocks
  have h1 : n + n - 1 = n * 1 + (n - 1) := by omega
  rw [h1, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega : n - 1 < n), add_zero]

theorem count3Blocked_fullTable_eq_spec {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) :
    count3Blocked n n hn x = count3Spec n hn x :=
  count3Blocked_eq_count3Spec hn hn x

end MainCorrectness

section SanityChecks

/-! Kernel-checked concrete examples, exercising `i = j`,
`i = last`, `j = last`, negative inputs, and multiple block sizes `B`. -/

private def sampleX4 : Fin 4 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 2

-- For `n = 4`, `x = [0, 1, -1, 2]`, `x_last = 2`, target `-x_last ≡ 2 (mod 4)`.
-- Valid ordered pairs `(i, j)` with `x_i + x_j ≡ 2 (mod 4)`:
-- `(0, 3)` (0+2), `(3, 0)` (2+0), `(1, 1)` (1+1, diagonal!), `(2, 2)` (-1+-1 ≡ 2, diagonal!).
-- Total raw count = 4, output = 4 % 4 = 0.
example : count3BlockedRaw 4 1 (by decide) sampleX4 = 4 := rfl
example : count3BlockedRaw 4 2 (by decide) sampleX4 = 4 := rfl
example : count3BlockedRaw 4 3 (by decide) sampleX4 = 4 := rfl
example : count3BlockedRaw 4 4 (by decide) sampleX4 = 4 := rfl
example : count3Blocked 4 2 (by decide) sampleX4 = 0 := rfl

-- All-zero sequence of length 3: every one of the `3 * 3 = 9` pairs (including `(last, last)`)
-- satisfies `0 + 0 + 0 ≡ 0 (mod 3)`, so raw count is `9` and output is `0`.
example : count3BlockedRaw 3 2 (by decide) (fun _ => 0) = 9 := rfl
example : count3Blocked 3 2 (by decide) (fun _ => 0) = 0 := rfl

-- Sequence `[0, 1, 0]` of length 3 (`x_last = 0`): pairs `(0,0),(0,2),(2,0),(2,2)` (4 pairs),
-- including diagonal `(0,0)`, `(2,2)` and `i = last` / `j = last`; output `4 % 3 = 1`.
private def sampleX3 : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

example : count3BlockedRaw 3 2 (by decide) sampleX3 = 4 := rfl
example : count3Blocked 3 2 (by decide) sampleX3 = 1 := rfl
example : count3Naive 3 (by decide) sampleX3 = 1 := rfl

end SanityChecks

end CountLean
