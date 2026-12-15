import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NestedHash: Arithmetic of the Nested Hash without Deduplication

Formalizes the nested-hash arithmetic of `tight.md` (Sections 1, 2, and 5) in its
no-deduplication, target-subtracted form:

1. **Target subtraction & strict Match3**:
   raw counts over all `n + 1` positions minus the known contribution of the last target
   equal prefix counts over the first `n` positions, both per label and per hash bin.
   The strict verification test is proved equivalent to strict Match3, and on a NO input
   there are at most two fixed points of `σ`, at most two modular-matching ordered pairs
   (allowing index reuse), and at most one exact-sum ordered pair for each ordinary sum
   `s ∈ {(-t mod M), (-t mod M) + M}`.
2. **Deterministic hashing completeness (carries) and parent-bin nesting**:
   if `y + z ≡ s (mod P)` (in particular `y + z = s`), then `(y, z)` passes the two-partner
   hash test at every resolution `R > 0`. Doubling `R` halves both `h` and `d` and maps
   every allowed partner pair at `2 R` to an allowed partner pair at `R`.
3. **Group nesting and partner cyclic intervals**:
   with `D_ℓ = B * 4^ℓ`, each group at level `ℓ + 1` covers the children of two adjacent
   groups at level `ℓ`; when `D ∣ R`, all allowed partners of an aligned group lie in a
   cyclic interval of length `D + 1` and meet at most two aligned groups.
4. **Multi-level survival and deterministic mass bounds**:
   pruning non-surviving parents never loses any locally surviving bin; every true sum
   pair survives all levels; and at every level, `U_ℓ ≤ F_ℓ`, surviving bin count `≤ F_ℓ`,
   surviving partner mass `≤ F_ℓ`, next-level processed source mass `= U_ℓ ≤ F_ℓ`,
   next-level processed partner mass `≤ 2 F_ℓ`, level-0 prefix mass `≤ 3 n`, and target
   raw-count overhead adds at most `1` source and `2` partner contributions.
5. **Finite false-collision counting estimate over `ZMod P`**:
   passing the hash test forces `a * (y + z - s)` into the near-zero residue interval
   `[-⌊(2P - 1)/R⌋, ⌊(2P - 1)/R⌋] (mod P)` independently of `b`. When `y + z - s` is a
   unit mod `P` (in particular for prime `P` and `y + z ≠ s` with `y + z, s < P`, including
   `y = z`), at most `2 ⌊(2P - 1)/R⌋ + 1` multipliers `a ∈ ZMod P` cause a false collision,
   giving probability `≤ 4/R + 1/P ≤ 4/R + 2/P` and the NO-input expectation bound
   `E[F_ℓ] ≤ 1 + n² (4/R_ℓ + 1/P) ≤ 2 + (n + 1)² (4/R_ℓ + 2/P)`.
-/

namespace NestedHash

open Finset
open scoped BigOperators

/-! ## Section 1: Strict Match3, Target Subtraction, and NO-Input Fixed Points -/

section Match3

/-- The target label is the last position `x_N` of a prompt of length `N = n + 1`. -/
def target {n : ℕ} (x : Fin (n + 1) → ℕ) : ℕ :=
  x (Fin.last n)

/-- Modular partner label `σ(y) = (-t - y) mod M`. -/
def partnerLabel (M t y : ℕ) : ℕ :=
  (2 * M - t % M - y % M) % M

/-- First ordinary sum `s₀ = (-t) mod M ∈ [0, M)`. -/
def sum0 (M t : ℕ) : ℕ :=
  (M - t % M) % M

/-- Second ordinary sum `s₁ = ((-t) mod M) + M ∈ [M, 2M)`. -/
def sum1 (M t : ℕ) : ℕ :=
  sum0 M t + M

theorem partnerLabel_lt {M t y : ℕ} (hM : 0 < M) : partnerLabel M t y < M :=
  Nat.mod_lt _ hM

theorem add_partnerLabel_add_mod {M t y : ℕ} (hM : 0 < M) :
    (y + partnerLabel M t y + t) % M = 0 := by
  unfold partnerLabel
  have ht : t % M < M := Nat.mod_lt t hM
  have hy : y % M < M := Nat.mod_lt y hM
  have h1 : (y + (2 * M - t % M - y % M) % M + t) % M =
      (y % M + (2 * M - t % M - y % M) + t % M) % M := by
    calc
      (y + (2 * M - t % M - y % M) % M + t) % M
          = ((y + (2 * M - t % M - y % M) % M) % M + t % M) % M := Nat.add_mod _ _ M
      _ = ((y + (2 * M - t % M - y % M)) % M + t % M) % M := by
            rw [Nat.add_mod_mod y (2 * M - t % M - y % M) M]
      _ = ((y % M + (2 * M - t % M - y % M)) % M + t % M) % M := by
            rw [← Nat.mod_add_mod y M (2 * M - t % M - y % M)]
      _ = (y % M + (2 * M - t % M - y % M) + t % M) % M := Nat.mod_add_mod _ M _
  rw [h1]
  have h2 : y % M + (2 * M - t % M - y % M) + t % M = 2 * M := by omega
  rw [h2, Nat.mul_mod_left]

theorem add_add_mod_eq_zero_iff {M t y z : ℕ} (hM : 0 < M) (hy : y < M) (hz : z < M) :
    (y + z + t) % M = 0 ↔ z = partnerLabel M t y := by
  constructor
  · intro h
    unfold partnerLabel
    rw [Nat.mod_eq_of_lt hy]
    have ht : t % M < M := Nat.mod_lt t hM
    have h' : (y + z + t % M) % M = 0 := by rwa [Nat.add_mod_mod]
    have hlt : y + z + t % M < 3 * M := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h'
    have hk_le : k ≤ 2 := by nlinarith
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have : y = 0 ∧ z = 0 ∧ t % M = 0 := by omega
      rcases this with ⟨rfl, rfl, ht0⟩
      simp [ht0]
    · have hz_eq : z = M - t % M - y := by omega
      have h2 : 2 * M - t % M - y = M + (M - t % M - y) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hz_eq]
    · have hz_eq : z = 2 * M - t % M - y := by omega
      rw [← hz_eq, Nat.mod_eq_of_lt hz]
  · intro h
    subst h
    exact add_partnerLabel_add_mod hM

theorem partnerLabel_involutive {M t y : ℕ} (hM : 0 < M) (hy : y < M) :
    partnerLabel M t (partnerLabel M t y) = y := by
  symm
  rw [← add_add_mod_eq_zero_iff hM (partnerLabel_lt hM) hy]
  have h := add_partnerLabel_add_mod (M := M) (t := t) (y := y) hM
  rwa [Nat.add_comm y (partnerLabel M t y)] at h

theorem sum0_lt {M t : ℕ} (hM : 0 < M) : sum0 M t < M :=
  Nat.mod_lt _ hM

theorem sum1_lt {M t : ℕ} (hM : 0 < M) : sum1 M t < 2 * M := by
  unfold sum1
  have := sum0_lt (M := M) (t := t) hM
  omega

theorem sum0_add_target_mod {M t : ℕ} (hM : 0 < M) : (sum0 M t + t) % M = 0 := by
  unfold sum0
  have ht : t % M < M := Nat.mod_lt t hM
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
  have hsum : M - t % M + t % M = M := by omega
  rw [hsum, Nat.mod_self]

theorem sum1_add_target_mod {M t : ℕ} (hM : 0 < M) : (sum1 M t + t) % M = 0 := by
  unfold sum1
  rw [Nat.add_right_comm, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  exact sum0_add_target_mod hM

theorem add_add_mod_eq_zero_iff_ordinary {M t y z : ℕ} (hM : 0 < M) (hy : y < M) (hz : z < M) :
    (y + z + t) % M = 0 ↔ y + z = sum0 M t ∨ y + z = sum1 M t := by
  have ht : t % M < M := Nat.mod_lt t hM
  constructor
  · intro h
    have h' : (y + z + t % M) % M = 0 := by rwa [Nat.add_mod_mod]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h'
    have hk_le : k ≤ 2 := by nlinarith
    unfold sum1 sum0
    by_cases ht0 : t % M = 0
    · rw [ht0, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
      have hk_lt : k < 2 := by nlinarith
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, mul_zero] at hk
        omega
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl <;> omega
  · intro h
    rcases h with h0 | h1
    · rw [h0]; exact sum0_add_target_mod hM
    · rw [h1]; exact sum1_add_target_mod hM

/-- Raw multiplicity of label `y` across all `n + 1` positions (including the target). -/
def rawCount {n : ℕ} (x : Fin (n + 1) → ℕ) (y : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n + 1) => x i = y)).card

/-- Prefix multiplicity of label `y` across the first `n` positions (before the target). -/
def prefixCount {n : ℕ} (x : Fin (n + 1) → ℕ) (y : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i.castSucc = y)).card

/-- Target-subtracted label count `c'_y = rawCount x y - 1[y = t]`. -/
def subTargetCount {n : ℕ} (x : Fin (n + 1) → ℕ) (y : ℕ) : ℕ :=
  rawCount x y - if y = target x then 1 else 0

theorem rawCount_eq_prefixCount_add_target {n : ℕ} (x : Fin (n + 1) → ℕ) (y : ℕ) :
    rawCount x y = prefixCount x y + if y = target x then 1 else 0 := by
  unfold rawCount prefixCount target
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  congr 1
  by_cases h : x (Fin.last n) = y
  · simp [h]
  · simp [h, Ne.symm h]

theorem subTargetCount_eq_prefixCount {n : ℕ} (x : Fin (n + 1) → ℕ) (y : ℕ) :
    subTargetCount x y = prefixCount x y := by
  unfold subTargetCount
  rw [rawCount_eq_prefixCount_add_target]
  omega

/-- Raw multiplicity of bin `b` under a hash `h` across all `n + 1` prompt positions. -/
def rawBinCount {n : ℕ} (x : Fin (n + 1) → ℕ) (h : ℕ → ℕ) (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n + 1) => h (x i) = b)).card

/-- Prefix multiplicity of bin `b` under a hash `h` across the first `n` positions. -/
def prefixBinCount {n : ℕ} (x : Fin (n + 1) → ℕ) (h : ℕ → ℕ) (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => h (x i.castSucc) = b)).card

/-- Target-subtracted bin count `rawBinCount - 1[h(t) = b]`. -/
def subTargetBinCount {n : ℕ} (x : Fin (n + 1) → ℕ) (h : ℕ → ℕ) (b : ℕ) : ℕ :=
  rawBinCount x h b - if h (target x) = b then 1 else 0

theorem rawBinCount_eq_prefixBinCount_add_target {n : ℕ} (x : Fin (n + 1) → ℕ)
    (h : ℕ → ℕ) (b : ℕ) :
    rawBinCount x h b = prefixBinCount x h b + if h (target x) = b then 1 else 0 := by
  unfold rawBinCount prefixBinCount target
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]

theorem subTargetBinCount_eq_prefixBinCount {n : ℕ} (x : Fin (n + 1) → ℕ)
    (h : ℕ → ℕ) (b : ℕ) :
    subTargetBinCount x h b = prefixBinCount x h b := by
  unfold subTargetBinCount
  rw [rawBinCount_eq_prefixBinCount_add_target]
  omega

theorem prefixBinCount_pos_iff_rawBinCount_gt_target {n : ℕ} (x : Fin (n + 1) → ℕ)
    (h : ℕ → ℕ) (b : ℕ) :
    0 < prefixBinCount x h b ↔ (if h (target x) = b then 1 else 0) < rawBinCount x h b := by
  rw [rawBinCount_eq_prefixBinCount_add_target]
  omega

/-- Strict Match3: two distinct prefix positions summing with the target to `0 mod M`. -/
def HasStrictMatch3 {n : ℕ} (M : ℕ) (x : Fin (n + 1) → ℕ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ (x i.castSucc + x j.castSucc + target x) % M = 0

/-- Target-subtracted label verification test from Section 1 of `tight.md`. -/
def verifyLabel {n : ℕ} (M : ℕ) (x : Fin (n + 1) → ℕ) (y : ℕ) : Prop :=
  0 < subTargetCount x y ∧
    (if y = partnerLabel M (target x) y then 1 else 0) <
      subTargetCount x (partnerLabel M (target x) y)

theorem verifyLabel_iff_exists_strict_pair {n M : ℕ} {x : Fin (n + 1) → ℕ}
    (hM : 0 < M) (hx : ∀ i, x i < M) (y : ℕ) :
    verifyLabel M x y ↔
      ∃ i j : Fin n, i ≠ j ∧ x i.castSucc = y ∧
        (x i.castSucc + x j.castSucc + target x) % M = 0 := by
  unfold verifyLabel
  rw [subTargetCount_eq_prefixCount, subTargetCount_eq_prefixCount]
  constructor
  · rintro ⟨hy_pos, hσ⟩
    unfold prefixCount at hy_pos hσ
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hy_pos
    have hxi : x i.castSucc = y := (Finset.mem_filter.mp hi).2
    have hy_lt : y < M := hxi ▸ hx i.castSucc
    by_cases hfp : y = partnerLabel M (target x) y
    · rw [if_pos hfp] at hσ
      rw [← hfp] at hσ
      have htwo : 1 < (Finset.univ.filter (fun k : Fin n => x k.castSucc = y)).card := hσ
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
      have hxa : x a.castSucc = y := (Finset.mem_filter.mp ha).2
      have hxb : x b.castSucc = y := (Finset.mem_filter.mp hb).2
      refine ⟨a, b, hab, hxa, ?_⟩
      rw [hxa, hxb, add_add_mod_eq_zero_iff hM hy_lt hy_lt]
      exact hfp
    · rw [if_neg hfp] at hσ
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hσ
      have hxj : x j.castSucc = partnerLabel M (target x) y := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := by
        intro heq
        subst heq
        exact hfp (hxi.symm.trans hxj)
      refine ⟨i, j, hij, hxi, ?_⟩
      rw [hxi, hxj, add_add_mod_eq_zero_iff hM hy_lt (partnerLabel_lt hM)]
  · rintro ⟨i, j, hij, hxi, hmod⟩
    have hy_lt : y < M := hxi ▸ hx i.castSucc
    have hxj : x j.castSucc = partnerLabel M (target x) y := by
      rw [hxi] at hmod
      exact (add_add_mod_eq_zero_iff hM hy_lt (hx j.castSucc)).mp hmod
    unfold prefixCount
    constructor
    · exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
    · by_cases hfp : y = partnerLabel M (target x) y
      · rw [if_pos hfp, ← hfp]
        exact Finset.one_lt_card.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩,
           j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj.trans hfp.symm⟩, hij⟩
      · rw [if_neg hfp]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩⟩

theorem exists_verifyLabel_iff_hasStrictMatch3 {n M : ℕ} {x : Fin (n + 1) → ℕ}
    (hM : 0 < M) (hx : ∀ i, x i < M) :
    (∃ y, verifyLabel M x y) ↔ HasStrictMatch3 M x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨i, j, hij, _, hmod⟩ := (verifyLabel_iff_exists_strict_pair hM hx y).mp hy
    exact ⟨i, j, hij, hmod⟩
  · rintro ⟨i, j, hij, hmod⟩
    exact ⟨x i.castSucc,
      (verifyLabel_iff_exists_strict_pair hM hx (x i.castSucc)).mpr ⟨i, j, hij, rfl, hmod⟩⟩

/-- Fixed points of `σ` in `[0, M)`: labels `y < M` with `(2 y + t) % M = 0`. -/
def fixedPoints (M t : ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun y => (2 * y + t) % M = 0)

theorem card_fixedPoints_le_two (M t : ℕ) : (fixedPoints M t).card ≤ 2 := by
  by_cases hne : (fixedPoints M t).Nonempty
  · set y₀ := (fixedPoints M t).min' hne
    have hy₀_mem : y₀ ∈ fixedPoints M t := Finset.min'_mem _ hne
    have hy₀_lt : y₀ < M := Finset.mem_range.mp (Finset.mem_filter.mp hy₀_mem).1
    have hy₀_mod : (2 * y₀ + t) % M = 0 := (Finset.mem_filter.mp hy₀_mem).2
    have hsub : fixedPoints M t ⊆ {y₀, y₀ + M / 2} := by
      intro y hy
      have hy_lt : y < M := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hy_mod : (2 * y + t) % M = 0 := (Finset.mem_filter.mp hy).2
      have hle : y₀ ≤ y := Finset.min'_le _ y hy
      obtain ⟨q₀, hq₀⟩ := Nat.dvd_of_mod_eq_zero hy₀_mod
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hy_mod
      have hq_le : q₀ ≤ q := by nlinarith
      have hdiff : 2 * (y - y₀) = M * (q - q₀) := by
        have h1 : 2 * y + t = M * q := hq
        have h2 : 2 * y₀ + t = M * q₀ := hq₀
        have h3 : M * (q - q₀) = M * q - M * q₀ := Nat.mul_sub_left_distrib M q q₀
        omega
      have hq_lt : q - q₀ < 2 := by
        by_contra hge
        have h2 : 2 ≤ q - q₀ := by omega
        have hmul : M * 2 ≤ M * (q - q₀) := Nat.mul_le_mul_left M h2
        omega
      have hq_cases : q - q₀ = 0 ∨ q - q₀ = 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hq_cases with h0 | h1
      · left; rw [h0, mul_zero] at hdiff; omega
      · right; rw [h1, mul_one] at hdiff; omega
    calc
      (fixedPoints M t).card ≤ ({y₀, y₀ + M / 2} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- All ordered pairs of prefix positions (allowing index reuse) summing with `t` to `0 mod M`. -/
def modMatchPairs {n : ℕ} (M : ℕ) (x : Fin (n + 1) → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => (x p.1.castSucc + x p.2.castSucc + target x) % M = 0)

/-- All ordered pairs of prefix positions (allowing index reuse) with ordinary sum `s`. -/
def exactSumPairs {n : ℕ} (x : Fin (n + 1) → ℕ) (s : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => x p.1.castSucc + x p.2.castSucc = s)

theorem card_modMatchPairs_le_two_of_no {n M : ℕ} {x : Fin (n + 1) → ℕ}
    (hx : ∀ i, x i < M) (hno : ¬ HasStrictMatch3 M x) :
    (modMatchPairs M x).card ≤ 2 := by
  have hmaps : ∀ p ∈ modMatchPairs M x, x p.1.castSucc ∈ fixedPoints M (target x) := by
    intro p hp
    have hmod : (x p.1.castSucc + x p.2.castSucc + target x) % M = 0 := (Finset.mem_filter.mp hp).2
    have heq : p.1 = p.2 := by
      by_contra hne
      exact hno ⟨p.1, p.2, hne, hmod⟩
    rw [← heq] at hmod
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hx p.1.castSucc), ?_⟩
    simpa [two_mul] using hmod
  have hinj : Set.InjOn (fun p : Fin n × Fin n => x p.1.castSucc) (modMatchPairs M x) := by
    intro p hp q hq hxy
    have hp_mod := (Finset.mem_filter.mp hp).2
    have hq_mod := (Finset.mem_filter.mp hq).2
    have hp_eq : p.1 = p.2 := by
      by_contra hne
      exact hno ⟨p.1, p.2, hne, hp_mod⟩
    have hq_eq : q.1 = q.2 := by
      by_contra hne
      exact hno ⟨q.1, q.2, hne, hq_mod⟩
    have h1 : p.1 = q.1 := by
      by_contra hne
      dsimp only at hxy
      have hmod' : (x p.1.castSucc + x q.1.castSucc + target x) % M = 0 := by
        rw [← hp_eq] at hp_mod
        rw [← hxy]
        exact hp_mod
      exact hno ⟨p.1, q.1, hne, hmod'⟩
    exact Prod.ext h1 (hp_eq.symm.trans (h1.trans hq_eq))
  calc
    (modMatchPairs M x).card ≤ (fixedPoints M (target x)).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ 2 := card_fixedPoints_le_two M (target x)

theorem card_exactSumPairs_le_one_of_no {n M s : ℕ} {x : Fin (n + 1) → ℕ}
    (hs_mod : (s + target x) % M = 0) (hno : ¬ HasStrictMatch3 M x) :
    (exactSumPairs x s).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  have hp_sum : x p.1.castSucc + x p.2.castSucc = s := (Finset.mem_filter.mp hp).2
  have hq_sum : x q.1.castSucc + x q.2.castSucc = s := (Finset.mem_filter.mp hq).2
  have hp_eq : p.1 = p.2 := by
    by_contra hne
    exact hno ⟨p.1, p.2, hne, by rw [hp_sum]; exact hs_mod⟩
  have hq_eq : q.1 = q.2 := by
    by_contra hne
    exact hno ⟨q.1, q.2, hne, by rw [hq_sum]; exact hs_mod⟩
  have hxy : x p.1.castSucc = x q.1.castSucc := by
    rw [← hp_eq] at hp_sum
    rw [← hq_eq] at hq_sum
    omega
  have h1 : p.1 = q.1 := by
    by_contra hne
    have hsum' : x p.1.castSucc + x q.1.castSucc = s := by
      rw [← hp_eq] at hp_sum
      rw [← hxy]
      exact hp_sum
    exact hno ⟨p.1, q.1, hne, by rw [hsum']; exact hs_mod⟩
  exact Prod.ext h1 (hp_eq.symm.trans (h1.trans hq_eq))

end Match3

/-! ## Section 2: Nested Hash Arithmetic — Completeness, Carries, and Parent Nesting -/

section HashArithmetic

/-- Level resolution `R_ℓ = J * 2^ℓ`. -/
def levelRes (J ℓ : ℕ) : ℕ :=
  J * 2 ^ ℓ

/-- Hash bin `h(y) = ⌊R * ((a y + b) mod P) / P⌋`. -/
def hashBin (R P a b y : ℕ) : ℕ :=
  (R * ((a * y + b) % P)) / P

/-- Target bin `d(s) = ⌊R * ((a s + 2 b) mod P) / P⌋`. -/
def targetBin (R P a b s : ℕ) : ℕ :=
  (R * ((a * s + 2 * b) % P)) / P

/-- First allowed partner bin `(d - i) mod R`. -/
def partner0 (R d i : ℕ) : ℕ :=
  (R + d - i) % R

/-- Second allowed partner bin `(d - i - 1) mod R`. -/
def partner1 (R d i : ℕ) : ℕ :=
  (2 * R + d - i - 1) % R

/-- Allowed partner relation: `j ∈ {d - i, d - i - 1} (mod R)`. -/
def isPartner (R d i j : ℕ) : Prop :=
  j = partner0 R d i ∨ j = partner1 R d i

instance (R d i j : ℕ) : Decidable (isPartner R d i j) := by
  unfold isPartner
  infer_instance

/-- Pair `(y, z)` passes the hash test at resolution `R` for ordinary sum `s`. -/
def binTest (R P a b s y z : ℕ) : Prop :=
  isPartner R (targetBin R P a b s) (hashBin R P a b y) (hashBin R P a b z)

instance (R P a b s y z : ℕ) : Decidable (binTest R P a b s y z) := by
  unfold binTest
  infer_instance

theorem levelRes_pos {J ℓ : ℕ} (hJ : 0 < J) : 0 < levelRes J ℓ :=
  Nat.mul_pos hJ (Nat.pow_pos (by omega))

theorem levelRes_succ (J ℓ : ℕ) : levelRes J (ℓ + 1) = 2 * levelRes J ℓ := by
  unfold levelRes
  rw [pow_succ]
  ring

theorem hashBin_lt {R P a b y : ℕ} (hR : 0 < R) (hP : 0 < P) :
    hashBin R P a b y < R := by
  unfold hashBin
  rw [Nat.div_lt_iff_lt_mul hP]
  have hu : (a * y + b) % P < P := Nat.mod_lt _ hP
  nlinarith

theorem targetBin_lt {R P a b s : ℕ} (hR : 0 < R) (hP : 0 < P) :
    targetBin R P a b s < R := by
  unfold targetBin
  rw [Nat.div_lt_iff_lt_mul hP]
  have hw : (a * s + 2 * b) % P < P := Nat.mod_lt _ hP
  nlinarith

theorem partner0_lt {R d i : ℕ} (hR : 0 < R) : partner0 R d i < R :=
  Nat.mod_lt _ hR

theorem partner1_lt {R d i : ℕ} (hR : 0 < R) : partner1 R d i < R :=
  Nat.mod_lt _ hR

/-- Helper: uniqueness of Euclidean quotients. -/
private theorem eq_of_mul_add_eq {P q₁ r₁ q₂ r₂ : ℕ}
    (hr₁ : r₁ < P) (hr₂ : r₂ < P) (heq : P * q₁ + r₁ = P * q₂ + r₂) : q₁ = q₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : P * (q₁ + 1) ≤ P * q₂ := Nat.mul_le_mul_left P hlt
    have hexp : P * (q₁ + 1) = P * q₁ + P := by ring
    omega
  · have hle : P * (q₂ + 1) ≤ P * q₁ := Nat.mul_le_mul_left P hgt
    have hexp : P * (q₂ + 1) = P * q₂ + P := by ring
    omega

/-- Helper: if `a < 2 R` and `a % R = d`, then `a = d` or `a = R + d`. -/
private theorem eq_or_eq_add_of_mod_eq {a R d : ℕ} (hR : 0 < R) (ha : a < 2 * R)
    (hmod : a % R = d) : a = d ∨ a = R + d := by
  have hdiv := Nat.div_add_mod a R
  rw [hmod] at hdiv
  have hq : a / R < 2 := (Nat.div_lt_iff_lt_mul hR).mpr ha
  generalize a / R = q at hdiv hq
  have hcases : q = 0 ∨ q = 1 := by omega
  rcases hcases with rfl | rfl
  · left; simpa using hdiv.symm
  · right; simpa using hdiv.symm

/-- Clean modular characterization of the two-partner relation for `i, j, d < R`. -/
theorem isPartner_iff {R d i j : ℕ} (hR : 0 < R) (hd : d < R) (hi : i < R) (hj : j < R) :
    isPartner R d i j ↔ (i + j) % R = d ∨ (i + j + 1) % R = d := by
  unfold isPartner partner0 partner1
  constructor
  · intro h
    rcases h with rfl | rfl
    · left
      rw [Nat.add_mod_mod]
      have hsum : i + (R + d - i) = R + d := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hd]
    · right
      rw [Nat.add_right_comm, Nat.add_mod_mod]
      have hsum : i + 1 + (2 * R + d - i - 1) = R * 2 + d := by omega
      rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  · intro h
    rcases h with h0 | h1
    · left
      rcases eq_or_eq_add_of_mod_eq hR (by omega) h0 with heq | heq
      · have h2 : R + d - i = R + j := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      · have h2 : R + d - i = j := by omega
        rw [h2, Nat.mod_eq_of_lt hj]
    · right
      rcases eq_or_eq_add_of_mod_eq hR (by omega) h1 with heq | heq
      · have h2 : 2 * R + d - i - 1 = R * 2 + j := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      · have h2 : 2 * R + d - i - 1 = R + j := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hj]

theorem isPartner_symm {R d i j : ℕ} (hR : 0 < R) (hd : d < R) (hi : i < R) (hj : j < R) :
    isPartner R d i j ↔ isPartner R d j i := by
  rw [isPartner_iff hR hd hi hj, isPartner_iff hR hd hj hi, Nat.add_comm i j]

theorem card_partners_le_two (R d i : ℕ) :
    ((Finset.range R).filter (fun j => isPartner R d i j)).card ≤ 2 := by
  have hsub : (Finset.range R).filter (fun j => isPartner R d i j) ⊆
      {partner0 R d i, partner1 R d i} := by
    intro j hj
    have hp := (Finset.mem_filter.mp hj).2
    simpa [isPartner] using hp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem card_sources_of_partner_le_two {R d j : ℕ} (hR : 0 < R) (hd : d < R) (hj : j < R) :
    ((Finset.range R).filter (fun i => isPartner R d i j)).card ≤ 2 := by
  have heq : (Finset.range R).filter (fun i => isPartner R d i j) =
      (Finset.range R).filter (fun i => isPartner R d j i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h⟩; exact ⟨hi, (isPartner_symm hR hd hi hj).mp h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, (isPartner_symm hR hd hi hj).mpr h⟩
  rw [heq]
  exact card_partners_le_two R d j

/-- Deterministic carry lemma: if `u + v ≡ w (mod P)` with `u, v, w < P`, then their
scaled floors `⌊R u / P⌋` and `⌊R v / P⌋` are allowed partners for `⌊R w / P⌋`. -/
theorem floor_add_carry {R P u v w : ℕ} (hR : 0 < R) (hP : 0 < P)
    (hu : u < P) (hv : v < P) (hw : w < P) (hmod : (u + v) % P = w) :
    isPartner R ((R * w) / P) ((R * u) / P) ((R * v) / P) := by
  set i := (R * u) / P
  set j := (R * v) / P
  set d := (R * w) / P
  have hi : i < R := by rw [Nat.div_lt_iff_lt_mul hP]; nlinarith
  have hj : j < R := by rw [Nat.div_lt_iff_lt_mul hP]; nlinarith
  have hd : d < R := by rw [Nat.div_lt_iff_lt_mul hP]; nlinarith
  rw [isPartner_iff hR hd hi hj]
  have hru : P * i + (R * u) % P = R * u := Nat.div_add_mod (R * u) P
  have hrv : P * j + (R * v) % P = R * v := Nat.div_add_mod (R * v) P
  have hrw : P * d + (R * w) % P = R * w := Nat.div_add_mod (R * w) P
  have hru_lt : (R * u) % P < P := Nat.mod_lt _ hP
  have hrv_lt : (R * v) % P < P := Nat.mod_lt _ hP
  have hrw_lt : (R * w) % P < P := Nat.mod_lt _ hP
  have huv_cases : u + v = w ∨ u + v = w + P := by
    rcases eq_or_eq_add_of_mod_eq hP (by omega) hmod with h0 | h1
    · left; exact h0
    · right; omega
  have hsum : R * (u + v) = P * (i + j) + ((R * u) % P + (R * v) % P) := by
    calc
      R * (u + v) = R * u + R * v := Nat.mul_add R u v
      _ = (P * i + (R * u) % P) + (P * j + (R * v) % P) := by rw [hru, hrv]
      _ = P * (i + j) + ((R * u) % P + (R * v) % P) := by ring
  rcases huv_cases with huv0 | huv1
  · rw [huv0] at hsum
    have hcarry : i + j = d ∨ i + j + 1 = d := by
      by_cases hrem : (R * u) % P + (R * v) % P < P
      · left
        exact eq_of_mul_add_eq hrem hrw_lt (by linarith)
      · right
        have hrem' : (R * u) % P + (R * v) % P - P < P := by omega
        have hexp : P * (i + j + 1) = P * (i + j) + P := by ring
        exact eq_of_mul_add_eq hrem' hrw_lt (by omega)
    rcases hcarry with h0 | h1
    · left; rw [h0, Nat.mod_eq_of_lt hd]
    · right; rw [h1, Nat.mod_eq_of_lt hd]
  · rw [huv1, Nat.mul_add] at hsum
    have hcarry : i + j = d + R ∨ i + j + 1 = d + R := by
      have hexpR : P * (d + R) = P * d + R * P := by ring
      by_cases hrem : (R * u) % P + (R * v) % P < P
      · left
        exact eq_of_mul_add_eq hrem hrw_lt (by omega)
      · right
        have hrem' : (R * u) % P + (R * v) % P - P < P := by omega
        have hexp : P * (i + j + 1) = P * (i + j) + P := by ring
        exact eq_of_mul_add_eq hrem' hrw_lt (by omega)
    rcases hcarry with h0 | h1
    · left; rw [h0, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
    · right; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hd]

/-- Hashing completeness (mod `P`): if `y + z ≡ s (mod P)`, then `(y, z)` always passes. -/
theorem binTest_of_modEq {R P a b s y z : ℕ} (hR : 0 < R) (hP : 0 < P)
    (h : (y + z) % P = s % P) :
    binTest R P a b s y z := by
  unfold binTest hashBin targetBin
  refine floor_add_carry hR hP (Nat.mod_lt _ hP) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP) ?_
  calc
    ((a * y + b) % P + (a * z + b) % P) % P
        = (a * y + b + (a * z + b)) % P := (Nat.add_mod _ _ P).symm
    _ = (a * (y + z) + 2 * b) % P := by ring_nf
    _ = (a * s + 2 * b) % P := by
          rw [Nat.add_mod (a * (y + z)), Nat.mul_mod a (y + z), h,
              ← Nat.mul_mod a s, ← Nat.add_mod]

/-- Hashing completeness for ordinary sum `y + z = s`. -/
theorem binTest_of_add_eq {R P a b s y z : ℕ} (hR : 0 < R) (hP : 0 < P) (h : y + z = s) :
    binTest R P a b s y z :=
  binTest_of_modEq hR hP (congrArg (· % P) h)

/-- Doubling resolution halves the hash bin: each bin has two children `{2i, 2i+1}`. -/
theorem hashBin_double_div_two (R P a b y : ℕ) :
    hashBin (2 * R) P a b y / 2 = hashBin R P a b y := by
  unfold hashBin
  rw [Nat.div_div_eq_div_mul, mul_assoc, mul_comm P 2, Nat.mul_div_mul_left _ _ (by omega)]

theorem hashBin_double_cases (R P a b y : ℕ) :
    hashBin (2 * R) P a b y = 2 * hashBin R P a b y ∨
      hashBin (2 * R) P a b y = 2 * hashBin R P a b y + 1 := by
  have h := hashBin_double_div_two R P a b y
  omega

/-- Doubling resolution halves the target bin: `d_{ℓ+1} ∈ {2 d_ℓ, 2 d_ℓ + 1}`. -/
theorem targetBin_double_div_two (R P a b s : ℕ) :
    targetBin (2 * R) P a b s / 2 = targetBin R P a b s := by
  unfold targetBin
  rw [Nat.div_div_eq_div_mul, mul_assoc, mul_comm P 2, Nat.mul_div_mul_left _ _ (by omega)]

theorem targetBin_double_cases (R P a b s : ℕ) :
    targetBin (2 * R) P a b s = 2 * targetBin R P a b s ∨
      targetBin (2 * R) P a b s = 2 * targetBin R P a b s + 1 := by
  have h := targetBin_double_div_two R P a b s
  omega

theorem hashBin_levelRes_succ (J ℓ P a b y : ℕ) :
    hashBin (levelRes J (ℓ + 1)) P a b y / 2 = hashBin (levelRes J ℓ) P a b y := by
  rw [levelRes_succ, hashBin_double_div_two]

theorem targetBin_levelRes_succ (J ℓ P a b s : ℕ) :
    targetBin (levelRes J (ℓ + 1)) P a b s / 2 = targetBin (levelRes J ℓ) P a b s := by
  rw [levelRes_succ, targetBin_double_div_two]

/-- Parent-bin nesting of allowed partners: every allowed partner at resolution `2 R`
has a parent among the two allowed partners of the parent source bin at resolution `R`. -/
theorem isPartner_parent {R d₁ i₁ j₁ : ℕ} (hR : 0 < R)
    (hd₁ : d₁ < 2 * R) (hi₁ : i₁ < 2 * R) (hj₁ : j₁ < 2 * R)
    (h : isPartner (2 * R) d₁ i₁ j₁) :
    isPartner R (d₁ / 2) (i₁ / 2) (j₁ / 2) := by
  have h2R : 0 < 2 * R := by omega
  have hd₀ : d₁ / 2 < R := by omega
  have hi₀ : i₁ / 2 < R := by omega
  have hj₀ : j₁ / 2 < R := by omega
  rw [isPartner_iff h2R hd₁ hi₁ hj₁] at h
  rw [isPartner_iff hR hd₀ hi₀ hj₀]
  have hcases : (i₁ + j₁ = d₁ ∨ i₁ + j₁ = 2 * R + d₁) ∨
      (i₁ + j₁ + 1 = d₁ ∨ i₁ + j₁ + 1 = 2 * R + d₁) := by
    rcases h with h0 | h1
    · left; exact eq_or_eq_add_of_mod_eq h2R (by omega) h0
    · right; exact eq_or_eq_add_of_mod_eq h2R (by omega) h1
  rcases hcases with (h0 | h0) | (h1 | h1)
  · have hpar : i₁ / 2 + j₁ / 2 = d₁ / 2 ∨ i₁ / 2 + j₁ / 2 + 1 = d₁ / 2 := by omega
    rcases hpar with ha | hb
    · left; rw [ha, Nat.mod_eq_of_lt hd₀]
    · right; rw [hb, Nat.mod_eq_of_lt hd₀]
  · have hpar : i₁ / 2 + j₁ / 2 = R + d₁ / 2 ∨ i₁ / 2 + j₁ / 2 + 1 = R + d₁ / 2 := by omega
    rcases hpar with ha | hb
    · left; rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt hd₀]
    · right; rw [hb, Nat.add_mod_left, Nat.mod_eq_of_lt hd₀]
  · have hpar : i₁ / 2 + j₁ / 2 = d₁ / 2 ∨ i₁ / 2 + j₁ / 2 + 1 = d₁ / 2 := by omega
    rcases hpar with ha | hb
    · left; rw [ha, Nat.mod_eq_of_lt hd₀]
    · right; rw [hb, Nat.mod_eq_of_lt hd₀]
  · have hpar : i₁ / 2 + j₁ / 2 = R + d₁ / 2 ∨ i₁ / 2 + j₁ / 2 + 1 = R + d₁ / 2 := by omega
    rcases hpar with ha | hb
    · left; rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt hd₀]
    · right; rw [hb, Nat.add_mod_left, Nat.mod_eq_of_lt hd₀]

/-- Passing the hash test at resolution `2 R` implies passing at resolution `R`. -/
theorem binTest_parent {R P a b s y z : ℕ} (hR : 0 < R) (hP : 0 < P)
    (h : binTest (2 * R) P a b s y z) :
    binTest R P a b s y z := by
  unfold binTest at h ⊢
  have h2R : 0 < 2 * R := by omega
  have hp := isPartner_parent hR
    (targetBin_lt h2R hP) (hashBin_lt h2R hP) (hashBin_lt h2R hP) h
  rwa [targetBin_double_div_two, hashBin_double_div_two, hashBin_double_div_two] at hp

theorem binTest_levelRes_of_succ {J ℓ P a b s y z : ℕ} (hJ : 0 < J) (hP : 0 < P)
    (h : binTest (levelRes J (ℓ + 1)) P a b s y z) :
    binTest (levelRes J ℓ) P a b s y z := by
  rw [levelRes_succ] at h
  exact binTest_parent (levelRes_pos hJ) hP h

end HashArithmetic

/-! ## Section 3: Group Nesting and Partner Cyclic Intervals -/

section Groups

/-- Group size `D_ℓ = B * 4^ℓ`. -/
def groupSize (B ℓ : ℕ) : ℕ :=
  B * 4 ^ ℓ

/-- Aligned group index of bin `i` for group size `D`. -/
def binGroup (D i : ℕ) : ℕ :=
  i / D

theorem groupSize_succ (B ℓ : ℕ) : groupSize B (ℓ + 1) = 4 * groupSize B ℓ := by
  unfold groupSize
  rw [pow_succ]
  ring

/-- A child bin `i₁` belongs to group `(parent / D) / 2` at group size `4 D`. -/
theorem child_group_eq_parent_group_div_two (D i₁ : ℕ) :
    binGroup (4 * D) i₁ = binGroup D (i₁ / 2) / 2 := by
  unfold binGroup
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  congr 1
  ring

/-- Group `g` at level `ℓ + 1` covers precisely the children of groups `2 g` and `2 g + 1`. -/
theorem child_group_iff_parent_groups (D i₁ g : ℕ) :
    binGroup (4 * D) i₁ = g ↔
      binGroup D (i₁ / 2) = 2 * g ∨ binGroup D (i₁ / 2) = 2 * g + 1 := by
  rw [child_group_eq_parent_group_div_two]
  omega

/-- Start of the cyclic partner interval of length `D + 1` for aligned group `g`. -/
def groupPartnerStart (R D d g : ℕ) : ℕ :=
  (R + d - (g + 1) * D) % R

/-- Every allowed partner of every bin in aligned group `g` lies in a cyclic interval
of `D + 1` consecutive bins modulo `R`. -/
theorem partner_mem_cyclic_interval {R D d g i j : ℕ}
    (hD : 0 < D) (hR : 0 < R) (hDR : D ∣ R) (hd : d < R) (hg : g < R / D)
    (hi_lt : i < R) (hi_grp : binGroup D i = g) (hj_lt : j < R)
    (hp : isPartner R d i j) :
    ∃ k ≤ D, j = (groupPartnerStart R D d g + k) % R := by
  have hgD : (g + 1) * D ≤ R := by
    obtain ⟨G, rfl⟩ := hDR
    rw [Nat.mul_div_cancel_left G hD] at hg
    have : g + 1 ≤ G := hg
    calc
      (g + 1) * D ≤ G * D := Nat.mul_le_mul_right D this
      _ = D * G := Nat.mul_comm G D
  have hi_lo : g * D ≤ i := by
    have hdiv := Nat.div_add_mod i D
    unfold binGroup at hi_grp
    rw [hi_grp, Nat.mul_comm] at hdiv
    omega
  have hi_hi : i < (g + 1) * D := by
    have hdiv := Nat.div_add_mod i D
    have hmod := Nat.mod_lt i hD
    unfold binGroup at hi_grp
    rw [hi_grp, Nat.mul_comm] at hdiv
    have hmul : (g + 1) * D = g * D + D := by ring
    omega
  rw [isPartner_iff hR hd hi_lt hj_lt] at hp
  have hex : ∃ δ ≤ 1, (i + j + δ) % R = d := by
    rcases hp with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, h1⟩
  obtain ⟨δ, hδ, hmod⟩ := hex
  have hmul : (g + 1) * D = g * D + D := by ring
  refine ⟨(g + 1) * D - (i + δ), by omega, ?_⟩
  unfold groupPartnerStart
  rw [Nat.mod_add_mod]
  have hsum_eq : R + d - (g + 1) * D + ((g + 1) * D - (i + δ)) = R + d - (i + δ) := by omega
  rw [hsum_eq]
  rcases eq_or_eq_add_of_mod_eq hR (by omega) hmod with heq | heq
  · have h2 : R + d - (i + δ) = R + j := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hj_lt]
  · have h2 : R + d - (i + δ) = j := by omega
    rw [h2, Nat.mod_eq_of_lt hj_lt]

/-- Helper: dividing `n % (G * D)` by `D` equals `(n / D) % G`. -/
private theorem mod_mul_div_self (n G D : ℕ) (hD : 0 < D) :
    (n % (G * D)) / D = (n / D) % G := by
  by_cases hG : G = 0
  · subst hG; simp
  · have hGpos : 0 < G := Nat.pos_of_ne_zero hG
    have hGD : 0 < G * D := Nat.mul_pos hGpos hD
    have h1 := Nat.div_add_mod n (G * D)
    have h3 := Nat.div_add_mod n D
    have hmod_lt : n % (G * D) < G * D := Nat.mod_lt n hGD
    have hq_lt : (n % (G * D)) / D < G := by
      rw [Nat.div_lt_iff_lt_mul hD]
      simpa [Nat.mul_comm] using hmod_lt
    have hrem_lt : (n % (G * D)) % D < D := Nat.mod_lt _ hD
    have hdiv_mod := Nat.div_add_mod (n % (G * D)) D
    have hquot : n / D = G * (n / (G * D)) + (n % (G * D)) / D := by
      set q₁ := n / D
      set q₂ := G * (n / (G * D)) + (n % (G * D)) / D
      have heq : D * q₁ + n % D = D * q₂ + (n % (G * D)) % D := by
        calc
          D * q₁ + n % D = n := h3
          _ = G * D * (n / (G * D)) + n % (G * D) := h1.symm
          _ = G * D * (n / (G * D)) + (D * ((n % (G * D)) / D) + (n % (G * D)) % D) := by
                rw [hdiv_mod]
          _ = D * q₂ + (n % (G * D)) % D := by ring
      have hnD : n % D < D := Nat.mod_lt n hD
      exact eq_of_mul_add_eq hnD hrem_lt heq
    rw [hquot, Nat.mul_add_mod, Nat.mod_eq_of_lt hq_lt]

/-- All allowed partners of an aligned group meet at most two aligned groups of size `D`. -/
theorem partner_groups_subset_pair {R D d g i j : ℕ}
    (hD : 0 < D) (hR : 0 < R) (hDR : D ∣ R) (hd : d < R) (hg : g < R / D)
    (hi_lt : i < R) (hi_grp : binGroup D i = g) (hj_lt : j < R)
    (hp : isPartner R d i j) :
    binGroup D j = (groupPartnerStart R D d g / D) % (R / D) ∨
      binGroup D j = (groupPartnerStart R D d g / D + 1) % (R / D) := by
  obtain ⟨k, hk, rfl⟩ := partner_mem_cyclic_interval hD hR hDR hd hg hi_lt hi_grp hj_lt hp
  set s := groupPartnerStart R D d g
  set G := R / D
  have hR_eq : R = G * D := by
    obtain ⟨m, rfl⟩ := hDR
    simp [G, Nat.mul_div_cancel_left _ hD, Nat.mul_comm]
  unfold binGroup
  rw [hR_eq, mod_mul_div_self _ G D hD]
  have hdiv := Nat.div_add_mod s D
  have hrem : s % D < D := Nat.mod_lt s hD
  have hcases : (s + k) / D = s / D ∨ (s + k) / D = s / D + 1 := by
    have hlo : s / D ≤ (s + k) / D := Nat.div_le_div_right (by omega)
    have hhi : (s + k) / D < s / D + 2 := by
      rw [Nat.div_lt_iff_lt_mul hD]
      nlinarith
    omega
  rcases hcases with h0 | h1
  · left; rw [h0]
  · right; rw [h1]

theorem card_partner_groups_le_two {R D d g : ℕ}
    (hD : 0 < D) (hR : 0 < R) (hDR : D ∣ R) (hd : d < R) (hg : g < R / D) :
    (((Finset.range R).filter (fun j =>
        ∃ i < R, binGroup D i = g ∧ isPartner R d i j)).image (binGroup D)).card ≤ 2 := by
  set g0 := (groupPartnerStart R D d g / D) % (R / D)
  set g1 := (groupPartnerStart R D d g / D + 1) % (R / D)
  have hsub : ((Finset.range R).filter (fun j =>
      ∃ i < R, binGroup D i = g ∧ isPartner R d i j)).image (binGroup D) ⊆ {g0, g1} := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hj_lt, i, hi_lt, hi_grp, hp⟩ := Finset.mem_filter.mp hj
    have hmem := partner_groups_subset_pair hD hR hDR hd hg hi_lt hi_grp
      (Finset.mem_range.mp hj_lt) hp
    simpa [g0, g1] using hmem
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end Groups

/-! ## Section 4: Multi-Level Survival and Deterministic Mass Bounds -/

section MultiLevel

/-- Prefix bin count at level `ℓ`. -/
def prefixBinCountAt {n : ℕ} (J P a b : ℕ) (x : Fin (n + 1) → ℕ) (ℓ i : ℕ) : ℕ :=
  prefixBinCount x (hashBin (levelRes J ℓ) P a b) i

/-- Raw bin count at level `ℓ` (including the target). -/
def rawBinCountAt {n : ℕ} (J P a b : ℕ) (x : Fin (n + 1) → ℕ) (ℓ i : ℕ) : ℕ :=
  rawBinCount x (hashBin (levelRes J ℓ) P a b) i

/-- Occupancy of bin `i` at level `ℓ` in the prefix (equivalently after subtracting target). -/
def binOccupied {n : ℕ} (J P a b : ℕ) (x : Fin (n + 1) → ℕ) (ℓ i : ℕ) : Prop :=
  0 < prefixBinCountAt J P a b x ℓ i

instance {n : ℕ} (J P a b : ℕ) (x : Fin (n + 1) → ℕ) (ℓ i : ℕ) :
    Decidable (binOccupied J P a b x ℓ i) := by
  unfold binOccupied
  infer_instance

theorem binOccupied_iff_raw_gt_target {n : ℕ} (J P a b : ℕ) (x : Fin (n + 1) → ℕ) (ℓ i : ℕ) :
    binOccupied J P a b x ℓ i ↔
      (if hashBin (levelRes J ℓ) P a b (target x) = i then 1 else 0) <
        rawBinCountAt J P a b x ℓ i :=
  prefixBinCount_pos_iff_rawBinCount_gt_target x _ i

theorem binOccupied_parent {n : ℕ} {J P a b ℓ i : ℕ} {x : Fin (n + 1) → ℕ}
    (h : binOccupied J P a b x (ℓ + 1) i) :
    binOccupied J P a b x ℓ (i / 2) := by
  unfold binOccupied prefixBinCountAt prefixBinCount at h ⊢
  obtain ⟨p, hp⟩ := Finset.card_pos.mp h
  have hp_eq : hashBin (levelRes J (ℓ + 1)) P a b (x p.castSucc) = i :=
    (Finset.mem_filter.mp hp).2
  refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩⟩
  rw [← hashBin_levelRes_succ, hp_eq]

/-- Local survival test at level `ℓ` without parental pruning. -/
def localSurviving {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ) (ℓ i : ℕ) : Prop :=
  i < levelRes J ℓ ∧
    binOccupied J P a b x ℓ i ∧
    ∃ j < levelRes J ℓ,
      isPartner (levelRes J ℓ) (targetBin (levelRes J ℓ) P a b s) i j ∧
      binOccupied J P a b x ℓ j

/-- Recursively processed bins: all bins at level `0`, and children of surviving bins at `ℓ + 1`. -/
def processedBin {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ) : ℕ → ℕ → Prop
  | 0, i => i < levelRes J 0
  | ℓ + 1, i =>
      i < levelRes J (ℓ + 1) ∧
        processedBin J P a b s x ℓ (i / 2) ∧
        binOccupied J P a b x ℓ (i / 2) ∧
        ∃ j < levelRes J ℓ,
          isPartner (levelRes J ℓ) (targetBin (levelRes J ℓ) P a b s) (i / 2) j ∧
          binOccupied J P a b x ℓ j

/-- Surviving bins at level `ℓ`: processed, occupied, and having an occupied partner. -/
def survivingBin {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ) (ℓ i : ℕ) : Prop :=
  processedBin J P a b s x ℓ i ∧
    binOccupied J P a b x ℓ i ∧
    ∃ j < levelRes J ℓ,
      isPartner (levelRes J ℓ) (targetBin (levelRes J ℓ) P a b s) i j ∧
      binOccupied J P a b x ℓ j

theorem processedBin_succ_iff {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ) (ℓ i : ℕ) :
    processedBin J P a b s x (ℓ + 1) i ↔
      i < levelRes J (ℓ + 1) ∧ survivingBin J P a b s x ℓ (i / 2) :=
  Iff.rfl

theorem localSurviving_parent {n : ℕ} {J P a b s ℓ i : ℕ} {x : Fin (n + 1) → ℕ}
    (hJ : 0 < J) (hP : 0 < P)
    (h : localSurviving J P a b s x (ℓ + 1) i) :
    localSurviving J P a b s x ℓ (i / 2) := by
  rcases h with ⟨hi, hocc, j, hj, hp, hj_occ⟩
  have hR : 0 < levelRes J ℓ := levelRes_pos hJ
  rw [levelRes_succ] at hi hj hp
  refine ⟨by omega, binOccupied_parent hocc, j / 2, by omega, ?_, binOccupied_parent hj_occ⟩
  have hd : targetBin (2 * levelRes J ℓ) P a b s < 2 * levelRes J ℓ :=
    targetBin_lt (by omega) hP
  have hpar := isPartner_parent hR hd hi hj hp
  rwa [targetBin_double_div_two] at hpar

/-- Pruning non-surviving parents never drops any locally surviving bin. -/
theorem survivingBin_iff_localSurviving {n : ℕ} {J P a b s : ℕ} {x : Fin (n + 1) → ℕ}
    (hJ : 0 < J) (hP : 0 < P) (ℓ i : ℕ) :
    survivingBin J P a b s x ℓ i ↔ localSurviving J P a b s x ℓ i := by
  induction ℓ generalizing i with
  | zero =>
    rfl
  | succ ℓ ih =>
    constructor
    · rintro ⟨⟨hi, _⟩, hocc, hpart⟩
      exact ⟨hi, hocc, hpart⟩
    · intro hloc
      have hpar := localSurviving_parent hJ hP hloc
      have hsurv_par := (ih (i / 2)).mpr hpar
      rcases hloc with ⟨hi, hocc, hpart⟩
      exact ⟨⟨hi, hsurv_par⟩, hocc, hpart⟩

/-- Completeness across all levels: every true ordinary-sum pair survives every level `ℓ`. -/
theorem survivingBin_of_add_eq {n : ℕ} {J P a b s : ℕ} {x : Fin (n + 1) → ℕ}
    (hJ : 0 < J) (hP : 0 < P) {p q : Fin n} (hsum : x p.castSucc + x q.castSucc = s) (ℓ : ℕ) :
    survivingBin J P a b s x ℓ (hashBin (levelRes J ℓ) P a b (x p.castSucc)) := by
  rw [survivingBin_iff_localSurviving hJ hP]
  have hR : 0 < levelRes J ℓ := levelRes_pos hJ
  refine ⟨hashBin_lt hR hP, ?_, hashBin (levelRes J ℓ) P a b (x q.castSucc),
    hashBin_lt hR hP, binTest_of_add_eq hR hP hsum, ?_⟩
  · unfold binOccupied prefixBinCountAt prefixBinCount
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
  · unfold binOccupied prefixBinCountAt prefixBinCount
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩

/-- End-to-end two-sum completeness and soundness at any terminal level `L`,
allowing final enumeration to include the target position `Fin (n + 1)`. -/
theorem two_sum_pipeline_iff_hasStrictMatch3 {n M J P a b L : ℕ} {x : Fin (n + 1) → ℕ}
    (hM : 0 < M) (hJ : 0 < J) (hP : 0 < P) (hx : ∀ i, x i < M) :
    HasStrictMatch3 M x ↔
      ∃ s ∈ ({sum0 M (target x), sum1 M (target x)} : Finset ℕ),
        ∃ p : Fin (n + 1),
          survivingBin J P a b s x L (hashBin (levelRes J L) P a b (x p)) ∧
            verifyLabel M x (x p) := by
  constructor
  · rintro ⟨i, j, hij, hmod⟩
    have hord := (add_add_mod_eq_zero_iff_ordinary hM (hx i.castSucc) (hx j.castSucc)).mp hmod
    have hver : verifyLabel M x (x i.castSucc) :=
      (verifyLabel_iff_exists_strict_pair hM hx (x i.castSucc)).mpr ⟨i, j, hij, rfl, hmod⟩
    rcases hord with h0 | h1
    · exact ⟨sum0 M (target x), by simp, i.castSucc,
        survivingBin_of_add_eq hJ hP h0 L, hver⟩
    · exact ⟨sum1 M (target x), by simp, i.castSucc,
        survivingBin_of_add_eq hJ hP h1 L, hver⟩
  · rintro ⟨_, _, p, _, hver⟩
    exact (exists_verifyLabel_iff_hasStrictMatch3 hM hx).mp ⟨x p, hver⟩

/-- Ordered pairs of prefix positions (allowing index reuse) passing the hash test. -/
def passingPairs {n : ℕ} (R P a b s : ℕ) (x : Fin (n + 1) → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => binTest R P a b s (x p.1.castSucc) (x p.2.castSucc))

/-- `F_ℓ`: total number of ordered prefix pairs passing the hash test at level `ℓ`. -/
def F_level {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ) (ℓ : ℕ) : ℕ :=
  (passingPairs (levelRes J ℓ) P a b s x).card

theorem passingPairs_double_subset {n R P a b s : ℕ} (x : Fin (n + 1) → ℕ)
    (hR : 0 < R) (hP : 0 < P) :
    passingPairs (2 * R) P a b s x ⊆ passingPairs R P a b s x := by
  intro p hp
  simp only [passingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact binTest_parent hR hP hp

theorem F_level_antitone_step {n J P a b s ℓ : ℕ} (x : Fin (n + 1) → ℕ)
    (hJ : 0 < J) (hP : 0 < P) :
    F_level J P a b s x (ℓ + 1) ≤ F_level J P a b s x ℓ := by
  unfold F_level
  rw [levelRes_succ]
  exact Finset.card_le_card (passingPairs_double_subset x (levelRes_pos hJ) hP)

/-- Decidable finset of surviving bins at level `ℓ` (using the equivalent local criterion). -/
noncomputable def survivingBinsFinset {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ)
    (ℓ : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (levelRes J ℓ)).filter (fun i => survivingBin J P a b s x ℓ i)

/-- Finset of processed bins at level `ℓ`. -/
noncomputable def processedBinsFinset {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ)
    (ℓ : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (levelRes J ℓ)).filter (fun i => processedBin J P a b s x ℓ i)

/-- Prefix positions lying in a surviving source bin at level `ℓ`. -/
noncomputable def survivingPositions {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ)
    (ℓ : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p =>
    survivingBin J P a b s x ℓ (hashBin (levelRes J ℓ) P a b (x p.castSucc)))

/-- `U_ℓ`: number of prefix positions in surviving source bins at level `ℓ`. -/
noncomputable def U_level {n : ℕ} (J P a b s : ℕ) (x : Fin (n + 1) → ℕ) (ℓ : ℕ) : ℕ :=
  (survivingPositions J P a b s x ℓ).card

/-- Prefix source mass of a set of bins at resolution `R`. -/
def sourceMass {n : ℕ} (bins : Finset ℕ) (R P a b : ℕ) (x : Fin (n + 1) → ℕ) : ℕ :=
  ∑ i ∈ bins, prefixBinCount x (hashBin R P a b) i

/-- Prefix partner mass of a set of source bins (counted once per source bin allowing `j`). -/
def partnerMass {n : ℕ} (bins : Finset ℕ) (R P a b s : ℕ) (x : Fin (n + 1) → ℕ) : ℕ :=
  ∑ i ∈ bins, ∑ j ∈ (Finset.range R).filter (fun j => isPartner R (targetBin R P a b s) i j),
    prefixBinCount x (hashBin R P a b) j

/-- Raw source mass (including the target) of a set of bins at resolution `R`. -/
def rawSourceMass {n : ℕ} (bins : Finset ℕ) (R P a b : ℕ) (x : Fin (n + 1) → ℕ) : ℕ :=
  ∑ i ∈ bins, rawBinCount x (hashBin R P a b) i

/-- Raw partner mass (including the target) of a set of source bins. -/
def rawPartnerMass {n : ℕ} (bins : Finset ℕ) (R P a b s : ℕ) (x : Fin (n + 1) → ℕ) : ℕ :=
  ∑ i ∈ bins, ∑ j ∈ (Finset.range R).filter (fun j => isPartner R (targetBin R P a b s) i j),
    rawBinCount x (hashBin R P a b) j

/-- `U_ℓ ≤ F_ℓ`: every prefix position in a surviving bin has at least one passing partner. -/
theorem U_level_le_F_level {n J P a b s ℓ : ℕ} (x : Fin (n + 1) → ℕ) :
    U_level J P a b s x ℓ ≤ F_level J P a b s x ℓ := by
  classical
  unfold U_level F_level
  have hsub : survivingPositions J P a b s x ℓ ⊆
      (passingPairs (levelRes J ℓ) P a b s x).image Prod.fst := by
    intro p hp
    have hsurv : survivingBin J P a b s x ℓ (hashBin (levelRes J ℓ) P a b (x p.castSucc)) := by
      simpa [survivingPositions] using hp
    rcases hsurv with ⟨_, _, j, _, hpart, hj_occ⟩
    unfold binOccupied prefixBinCountAt prefixBinCount at hj_occ
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hj_occ
    have hq_eq : hashBin (levelRes J ℓ) P a b (x q.castSucc) = j :=
      (Finset.mem_filter.mp hq).2
    refine Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩
    simp only [passingPairs, binTest, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [hq_eq]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The number of surviving source bins is at most `U_ℓ` (hence at most `F_ℓ`). -/
theorem card_survivingBins_le_U_level {n J P a b s ℓ : ℕ} (x : Fin (n + 1) → ℕ) :
    (survivingBinsFinset J P a b s x ℓ).card ≤ U_level J P a b s x ℓ := by
  classical
  unfold U_level
  have hsub : survivingBinsFinset J P a b s x ℓ ⊆
      (survivingPositions J P a b s x ℓ).image
        (fun p => hashBin (levelRes J ℓ) P a b (x p.castSucc)) := by
    intro i hi
    have hsurv : survivingBin J P a b s x ℓ i := by
      simpa [survivingBinsFinset] using (Finset.mem_filter.mp hi).2
    rcases hsurv with ⟨hproc, hocc, hpart⟩
    have hocc' : 0 < (Finset.univ.filter
        (fun p : Fin n => hashBin (levelRes J ℓ) P a b (x p.castSucc) = i)).card := hocc
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hocc'
    have hp_eq : hashBin (levelRes J ℓ) P a b (x p.castSucc) = i :=
      (Finset.mem_filter.mp hp).2
    refine Finset.mem_image.mpr ⟨p, ?_, hp_eq⟩
    simp only [survivingPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hp_eq]
    exact ⟨hproc, hocc, hpart⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Fiber decomposition of `F_ℓ` over source and partner bins. -/
theorem passingPairs_card_eq_sum_bins {n R P a b s : ℕ} (x : Fin (n + 1) → ℕ)
    (hR : 0 < R) (hP : 0 < P) :
    (passingPairs R P a b s x).card =
      ∑ i ∈ Finset.range R,
        prefixBinCount x (hashBin R P a b) i *
          ∑ j ∈ (Finset.range R).filter (fun j => isPartner R (targetBin R P a b s) i j),
            prefixBinCount x (hashBin R P a b) j := by
  set h := hashBin R P a b
  set d := targetBin R P a b s
  have hfib : (passingPairs R P a b s x).card =
      ∑ i ∈ Finset.range R,
        ((passingPairs R P a b s x).filter (fun pq => h (x pq.1.castSucc) = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext pq
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hpq
        exact ⟨h (x pq.1.castSucc), hashBin_lt hR hP, hpq, rfl⟩
      · rintro ⟨_, _, hpq, _⟩
        exact hpq
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro pq h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hfib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hprod : (passingPairs R P a b s x).filter (fun pq => h (x pq.1.castSucc) = i) =
      (Finset.univ.filter (fun p : Fin n => h (x p.castSucc) = i)) ×ˢ
        (Finset.univ.filter (fun q : Fin n => isPartner R d i (h (x q.castSucc)))) := by
    ext ⟨p, q⟩
    simp only [passingPairs, binTest, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, h, d]
    constructor
    · rintro ⟨hp, hi⟩
      rw [hi] at hp
      exact ⟨hi, hp⟩
    · rintro ⟨hi, hp⟩
      rw [hi]
      exact ⟨hp, rfl⟩
  rw [hprod, Finset.card_product]
  congr 1
  unfold prefixBinCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · intro hp
      exact ⟨h (x q.castSucc), ⟨hashBin_lt hR hP, hp⟩, rfl⟩
    · rintro ⟨j, ⟨_, hp⟩, hj⟩
      rwa [hj]
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro q h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Total partner multiplicity across surviving source bins at level `ℓ` is at most `F_ℓ`. -/
theorem surviving_partnerMass_le_F_level {n J P a b s ℓ : ℕ} (x : Fin (n + 1) → ℕ)
    (hJ : 0 < J) (hP : 0 < P) :
    partnerMass (survivingBinsFinset J P a b s x ℓ) (levelRes J ℓ) P a b s x ≤
      F_level J P a b s x ℓ := by
  classical
  unfold partnerMass F_level
  rw [passingPairs_card_eq_sum_bins x (levelRes_pos hJ) hP]
  have hstep :
      ∑ i ∈ survivingBinsFinset J P a b s x ℓ,
        ∑ j ∈ (Finset.range (levelRes J ℓ)).filter
            (fun j => isPartner (levelRes J ℓ) (targetBin (levelRes J ℓ) P a b s) i j),
          prefixBinCount x (hashBin (levelRes J ℓ) P a b) j ≤
      ∑ i ∈ survivingBinsFinset J P a b s x ℓ,
        prefixBinCount x (hashBin (levelRes J ℓ) P a b) i *
          ∑ j ∈ (Finset.range (levelRes J ℓ)).filter
              (fun j => isPartner (levelRes J ℓ) (targetBin (levelRes J ℓ) P a b s) i j),
            prefixBinCount x (hashBin (levelRes J ℓ) P a b) j := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hsurv : survivingBin J P a b s x ℓ i := by
      simpa [survivingBinsFinset] using (Finset.mem_filter.mp hi).2
    have hpos : 1 ≤ prefixBinCount x (hashBin (levelRes J ℓ) P a b) i := hsurv.2.1
    simpa using Nat.mul_le_mul_right _ hpos
  refine hstep.trans ?_
  refine Finset.sum_le_sum_of_subset ?_
  intro i hi
  exact (Finset.mem_filter.mp hi).1

/-- Source mass of a parent bin equals the sum of source masses of its two children. -/
theorem prefixBinCount_eq_sum_children {n R P a b : ℕ} (x : Fin (n + 1) → ℕ) (i : ℕ) :
    prefixBinCount x (hashBin R P a b) i =
      prefixBinCount x (hashBin (2 * R) P a b) (2 * i) +
        prefixBinCount x (hashBin (2 * R) P a b) (2 * i + 1) := by
  unfold prefixBinCount
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin n => hashBin (2 * R) P a b (x p.castSucc) = 2 * i))
      (Finset.univ.filter (fun p : Fin n => hashBin (2 * R) P a b (x p.castSucc) = 2 * i + 1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro p h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  have hdiv := hashBin_double_div_two R P a b (x p.castSucc)
  omega

/-- At round `ℓ + 1`, the total prefix source mass of processed bins equals `U_ℓ` (hence `≤ F_ℓ`). -/
theorem processed_sourceMass_succ_eq_U_level {n J P a b s ℓ : ℕ} (x : Fin (n + 1) → ℕ)
    (hJ : 0 < J) (hP : 0 < P) :
    sourceMass (processedBinsFinset J P a b s x (ℓ + 1)) (levelRes J (ℓ + 1)) P a b x =
      U_level J P a b s x ℓ := by
  classical
  unfold sourceMass U_level
  have hR : 0 < levelRes J ℓ := levelRes_pos hJ
  have h2R : 0 < levelRes J (ℓ + 1) := levelRes_pos hJ
  -- Express both sides as filtered counts over `Fin n`.
  have hLHS :
      ∑ i ∈ processedBinsFinset J P a b s x (ℓ + 1),
        prefixBinCount x (hashBin (levelRes J (ℓ + 1)) P a b) i =
      (Finset.univ.filter (fun p : Fin n =>
        processedBin J P a b s x (ℓ + 1)
          (hashBin (levelRes J (ℓ + 1)) P a b (x p.castSucc)))).card := by
    unfold prefixBinCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, processedBinsFinset, Finset.mem_filter, Finset.mem_range,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨_, hproc⟩, rfl⟩
        exact hproc
      · intro hproc
        exact ⟨hashBin (levelRes J (ℓ + 1)) P a b (x p.castSucc),
          ⟨hashBin_lt h2R hP, hproc⟩, rfl⟩
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hLHS]
  congr 1
  ext p
  simp only [survivingPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [processedBin_succ_iff, hashBin_levelRes_succ]
  exact and_iff_right (hashBin_lt h2R hP)

theorem processed_sourceMass_succ_le_F_level {n J P a b s ℓ : ℕ} (x : Fin (n + 1) → ℕ)
    (hJ : 0 < J) (hP : 0 < P) :
    sourceMass (processedBinsFinset J P a b s x (ℓ + 1)) (levelRes J (ℓ + 1)) P a b x ≤
      F_level J P a b s x ℓ := by
  rw [processed_sourceMass_succ_eq_U_level x hJ hP]
  exact U_level_le_F_level x

/-- For any child `i₁` of `i₀`, the prefix mass of `i₁`'s allowed partners at resolution `2 R`
is at most the prefix mass of `i₀`'s allowed partners at resolution `R`. -/
theorem child_partnerMass_le_parent {n R P a b s i₀ i₁ : ℕ} (x : Fin (n + 1) → ℕ)
    (hR : 0 < R) (hP : 0 < P) (hi₁ : i₁ < 2 * R) (hpar : i₁ / 2 = i₀) :
    (∑ j₁ ∈ (Finset.range (2 * R)).filter
        (fun j₁ => isPartner (2 * R) (targetBin (2 * R) P a b s) i₁ j₁),
      prefixBinCount x (hashBin (2 * R) P a b) j₁) ≤
    ∑ j₀ ∈ (Finset.range R).filter
        (fun j₀ => isPartner R (targetBin R P a b s) i₀ j₀),
      prefixBinCount x (hashBin R P a b) j₀ := by
  have h2R : 0 < 2 * R := by omega
  set P₁ := (Finset.range (2 * R)).filter
    (fun j₁ => isPartner (2 * R) (targetBin (2 * R) P a b s) i₁ j₁)
  set P₀ := (Finset.range R).filter
    (fun j₀ => isPartner R (targetBin R P a b s) i₀ j₀)
  -- Convert each sum into the cardinality of the corresponding filtered subset of `Fin n`.
  have hLHS :
      (∑ j₁ ∈ P₁, prefixBinCount x (hashBin (2 * R) P a b) j₁) =
      (Finset.univ.filter (fun q : Fin n => hashBin (2 * R) P a b (x q.castSucc) ∈ P₁)).card := by
    unfold prefixBinCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j₁, hj₁, rfl⟩; exact hj₁
      · intro hj₁; exact ⟨_, hj₁, rfl⟩
    · intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hRHS :
      (∑ j₀ ∈ P₀, prefixBinCount x (hashBin R P a b) j₀) =
      (Finset.univ.filter (fun q : Fin n => hashBin R P a b (x q.castSucc) ∈ P₀)).card := by
    unfold prefixBinCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j₀, hj₀, rfl⟩; exact hj₀
      · intro hj₀; exact ⟨_, hj₀, rfl⟩
    · intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hLHS, hRHS]
  refine Finset.card_le_card ?_
  intro q hq
  have hq₁ : hashBin (2 * R) P a b (x q.castSucc) ∈ P₁ := (Finset.mem_filter.mp hq).2
  have ⟨hj₁_lt, hp₁⟩ := Finset.mem_filter.mp hq₁
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₀, Finset.mem_range]
  refine ⟨hashBin_lt hR hP, ?_⟩
  have hgp := isPartner_parent hR (targetBin_lt h2R hP) hi₁ (Finset.mem_range.mp hj₁_lt) hp₁
  rwa [targetBin_double_div_two, hpar, hashBin_double_div_two] at hgp

/-- At round `ℓ + 1`, the total prefix partner mass of processed bins is at most twice
the surviving partner mass at round `ℓ` (hence at most `2 F_ℓ`). -/
theorem processed_partnerMass_succ_le_two_surviving {n J P a b s ℓ : ℕ} (x : Fin (n + 1) → ℕ)
    (hJ : 0 < J) (hP : 0 < P) :
    partnerMass (processedBinsFinset J P a b s x (ℓ + 1)) (levelRes J (ℓ + 1)) P a b s x ≤
      2 * partnerMass (survivingBinsFinset J P a b s x ℓ) (levelRes J ℓ) P a b s x := by
  classical
  have hR : 0 < levelRes J ℓ := levelRes_pos hJ
  set S := survivingBinsFinset J P a b s x ℓ
  set T := processedBinsFinset J P a b s x (ℓ + 1)
  have hT_eq : T = S.biUnion (fun i₀ => ({2 * i₀, 2 * i₀ + 1} : Finset ℕ)) := by
    ext i₁
    simp only [T, S, processedBinsFinset, survivingBinsFinset, Finset.mem_filter,
      Finset.mem_range, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    rw [processedBin_succ_iff, levelRes_succ]
    constructor
    · rintro ⟨hi₁, _, hsurv⟩
      exact ⟨i₁ / 2, ⟨by omega, hsurv⟩, by omega⟩
    · rintro ⟨i₀, ⟨hi₀, hsurv⟩, hcase⟩
      rcases hcase with rfl | rfl
      · refine ⟨by omega, by omega, ?_⟩
        simpa using hsurv
      · refine ⟨by omega, by omega, ?_⟩
        have : (2 * i₀ + 1) / 2 = i₀ := by omega
        rwa [this]
  unfold partnerMass
  rw [hT_eq, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i₀ hi₀
    have hi₀_lt : i₀ < levelRes J ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1
    have hne : 2 * i₀ ≠ 2 * i₀ + 1 := by omega
    rw [Finset.sum_pair hne, levelRes_succ]
    have h0 := child_partnerMass_le_parent (R := levelRes J ℓ) (P := P) (a := a) (b := b)
      (s := s) (i₀ := i₀) (i₁ := 2 * i₀) x hR hP (by omega) (by omega)
    have h1 := child_partnerMass_le_parent (R := levelRes J ℓ) (P := P) (a := a) (b := b)
      (s := s) (i₀ := i₀) (i₁ := 2 * i₀ + 1) x hR hP (by omega) (by omega)
    omega
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
    omega

theorem processed_partnerMass_succ_le_two_F_level {n J P a b s ℓ : ℕ} (x : Fin (n + 1) → ℕ)
    (hJ : 0 < J) (hP : 0 < P) :
    partnerMass (processedBinsFinset J P a b s x (ℓ + 1)) (levelRes J (ℓ + 1)) P a b s x ≤
      2 * F_level J P a b s x ℓ :=
  (processed_partnerMass_succ_le_two_surviving x hJ hP).trans
    (Nat.mul_le_mul_left 2 (surviving_partnerMass_le_F_level x hJ hP))

/-- Level 0 prefix source mass equals `n` (all `n` prefix positions). -/
theorem level0_sourceMass_eq {n J P a b s : ℕ} (x : Fin (n + 1) → ℕ)
    (hJ : 0 < J) (hP : 0 < P) :
    sourceMass (processedBinsFinset J P a b s x 0) (levelRes J 0) P a b x = n := by
  classical
  have hR : 0 < levelRes J 0 := levelRes_pos hJ
  have hP0 : processedBinsFinset J P a b s x 0 = Finset.range (levelRes J 0) := by
    ext i
    simp [processedBinsFinset, processedBin]
  unfold sourceMass
  rw [hP0]
  unfold prefixBinCount
  rw [← Finset.card_biUnion]
  · have huniv :
        (Finset.range (levelRes J 0)).biUnion
          (fun i => Finset.univ.filter (fun p : Fin n =>
            hashBin (levelRes J 0) P a b (x p.castSucc) = i)) = Finset.univ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨_, hashBin_lt hR hP, rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Level 0 prefix partner mass is at most `2 n` (each bin is a partner of at most 2 sources). -/
theorem level0_partnerMass_le {n J P a b s : ℕ} (x : Fin (n + 1) → ℕ)
    (hJ : 0 < J) (hP : 0 < P) :
    partnerMass (processedBinsFinset J P a b s x 0) (levelRes J 0) P a b s x ≤ 2 * n := by
  classical
  set R := levelRes J 0
  have hR : 0 < R := levelRes_pos hJ
  have hd : targetBin R P a b s < R := targetBin_lt hR hP
  have hP0 : processedBinsFinset J P a b s x 0 = Finset.range R := by
    ext i
    simp [processedBinsFinset, processedBin, R]
  unfold partnerMass
  rw [hP0]
  -- Swap the order of summation over `(i, j)`.
  have hswap :
      (∑ i ∈ Finset.range R,
        ∑ j ∈ (Finset.range R).filter (fun j => isPartner R (targetBin R P a b s) i j),
          prefixBinCount x (hashBin R P a b) j) =
      ∑ j ∈ Finset.range R,
        ((Finset.range R).filter (fun i => isPartner R (targetBin R P a b s) i j)).card *
          prefixBinCount x (hashBin R P a b) j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [hswap]
  calc
    ∑ j ∈ Finset.range R,
        ((Finset.range R).filter (fun i => isPartner R (targetBin R P a b s) i j)).card *
          prefixBinCount x (hashBin R P a b) j
      ≤ ∑ j ∈ Finset.range R, 2 * prefixBinCount x (hashBin R P a b) j := by
        refine Finset.sum_le_sum ?_
        intro j hj
        exact Nat.mul_le_mul_right _ (card_sources_of_partner_le_two hR hd (Finset.mem_range.mp hj))
    _ = 2 * ∑ j ∈ Finset.range R, prefixBinCount x (hashBin R P a b) j := by
        rw [Finset.mul_sum]
    _ = 2 * n := by
        have hsrc := level0_sourceMass_eq (J := J) (P := P) (a := a) (b := b) (s := s) x hJ hP
        unfold sourceMass at hsrc
        rw [hP0] at hsrc
        rw [hsrc]

/-- Including the target in raw source mass adds at most `1` for any bin subset `bins`. -/
theorem rawSourceMass_le_sourceMass_add_one {n R P a b : ℕ} (bins : Finset ℕ)
    (x : Fin (n + 1) → ℕ) :
    rawSourceMass bins R P a b x ≤ sourceMass bins R P a b x + 1 := by
  unfold rawSourceMass sourceMass
  simp_rw [rawBinCount_eq_prefixBinCount_add_target]
  rw [Finset.sum_add_distrib]
  refine Nat.add_le_add_left ?_ _
  rw [Finset.sum_ite_eq]
  split_ifs <;> omega

/-- Including the target in raw partner mass adds at most `2` for any subset `bins ⊆ range R`. -/
theorem rawPartnerMass_le_partnerMass_add_two {n R P a b s : ℕ} {bins : Finset ℕ}
    (hbins : bins ⊆ Finset.range R) (hR : 0 < R) (hP : 0 < P) (x : Fin (n + 1) → ℕ) :
    rawPartnerMass bins R P a b s x ≤ partnerMass bins R P a b s x + 2 := by
  unfold rawPartnerMass partnerMass
  simp_rw [rawBinCount_eq_prefixBinCount_add_target, Finset.sum_add_distrib]
  refine Nat.add_le_add_left ?_ _
  set ht := hashBin R P a b (target x)
  have hht : ht < R := hashBin_lt hR hP
  have hd : targetBin R P a b s < R := targetBin_lt hR hP
  have hinner : ∀ i,
      (∑ j ∈ (Finset.range R).filter (fun j => isPartner R (targetBin R P a b s) i j),
        if ht = j then 1 else 0) =
      if isPartner R (targetBin R P a b s) i ht then 1 else 0 := by
    intro i
    rw [Finset.sum_ite_eq]
    simp [hht]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  calc
    (bins.filter (fun i => isPartner R (targetBin R P a b s) i ht)).card
      ≤ ((Finset.range R).filter (fun i => isPartner R (targetBin R P a b s) i ht)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hbins)
    _ ≤ 2 := card_sources_of_partner_le_two hR hd hht

end MultiLevel

/-! ## Section 5: Finite False-Collision Counting Estimate over `ZMod P` -/

section FalseCollision

/-- Radius `K = ⌊(2 P - 1) / R⌋` of integers `m` satisfying `R * |m| < 2 P`. -/
def nearZeroRadius (R P : ℕ) : ℕ :=
  (2 * P - 1) / R

/-- Symmetric integer interval `[-K, K]` of residues near zero. -/
def nearZeroInt (R P : ℕ) : Finset ℤ :=
  Finset.Icc (-(nearZeroRadius R P : ℤ)) (nearZeroRadius R P : ℤ)

/-- Image of `[-K, K]` in `ZMod P`. -/
def nearZeroZMod (R P : ℕ) : Finset (ZMod P) :=
  (nearZeroInt R P).image (Int.cast : ℤ → ZMod P)

theorem card_nearZeroInt (R P : ℕ) :
    (nearZeroInt R P).card = 2 * nearZeroRadius R P + 1 := by
  unfold nearZeroInt
  rw [Int.card_Icc]
  omega

theorem card_nearZeroZMod_le (R P : ℕ) :
    (nearZeroZMod R P).card ≤ 2 * nearZeroRadius R P + 1 :=
  Finset.card_image_le.trans_eq (card_nearZeroInt R P)

theorem mul_two_nearZeroRadius_add_one_le (R P : ℕ) :
    R * (2 * nearZeroRadius R P + 1) ≤ 4 * P + R := by
  have hmul : R * nearZeroRadius R P ≤ 2 * P - 1 := Nat.mul_div_le (2 * P - 1) R
  have h2 : R * (2 * nearZeroRadius R P + 1) = 2 * (R * nearZeroRadius R P) + R := by ring
  omega

theorem nearZero_prob_le_one_over_P {R P : ℕ} (hR : 0 < R) (hP : 0 < P) :
    ((2 * nearZeroRadius R P + 1 : ℕ) : ℚ) / (P : ℚ) ≤ 4 / (R : ℚ) + 1 / (P : ℚ) := by
  have hR_pos : (0 : ℚ) < R := Nat.cast_pos.mpr hR
  have hP_pos : (0 : ℚ) < P := Nat.cast_pos.mpr hP
  have hmul : ((R * (2 * nearZeroRadius R P + 1) : ℕ) : ℚ) ≤ ((4 * P + R : ℕ) : ℚ) :=
    Nat.cast_le.mpr (mul_two_nearZeroRadius_add_one_le R P)
  push_cast at hmul
  rw [div_add_div _ _ (ne_of_gt hR_pos) (ne_of_gt hP_pos)]
  rw [div_le_div_iff₀ hP_pos (mul_pos hR_pos hP_pos)]
  push_cast
  nlinarith

theorem nearZero_prob_le_two_over_P {R P : ℕ} (hR : 0 < R) (hP : 0 < P) :
    ((2 * nearZeroRadius R P + 1 : ℕ) : ℚ) / (P : ℚ) ≤ 4 / (R : ℚ) + 2 / (P : ℚ) := by
  have hP_pos : (0 : ℚ) < P := Nat.cast_pos.mpr hP
  refine (nearZero_prob_le_one_over_P hR hP).trans ?_
  have : (1 : ℚ) / P ≤ 2 / P := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hP_pos)
  linarith

/-- Core residue localization: passing the hash test forces `a * (y + z - s)` into
`nearZeroZMod R P`, completely independent of the shift `b`. -/
theorem binTest_imp_mul_mem_nearZeroZMod {R P : ℕ} [NeZero P] (hR : 0 < R) (hP : 0 < P)
    (a : ZMod P) (b y z s : ℕ) (h : binTest R P a.val b s y z) :
    a * ((y : ZMod P) + (z : ZMod P) - (s : ZMod P)) ∈ nearZeroZMod R P := by
  set u := (a.val * y + b) % P
  set v := (a.val * z + b) % P
  set w := (a.val * s + 2 * b) % P
  set i := (R * u) / P
  set j := (R * v) / P
  set d := (R * w) / P
  have hi : i < R := hashBin_lt hR hP
  have hj : j < R := hashBin_lt hR hP
  have hd : d < R := targetBin_lt hR hP
  have hp : (i + j) % R = d ∨ (i + j + 1) % R = d := (isPartner_iff hR hd hi hj).mp h
  have hru_lo : i * P ≤ R * u := by
    simpa [Nat.mul_comm] using Nat.mul_div_le (R * u) P
  have hru_hi : R * u < (i + 1) * P := by
    have hdm : P * i + (R * u) % P = R * u := Nat.div_add_mod (R * u) P
    have hml : (R * u) % P < P := Nat.mod_lt (R * u) hP
    have hmul : (i + 1) * P = P * i + P := by ring
    omega
  have hrv_lo : j * P ≤ R * v := by
    simpa [Nat.mul_comm] using Nat.mul_div_le (R * v) P
  have hrv_hi : R * v < (j + 1) * P := by
    have hdm : P * j + (R * v) % P = R * v := Nat.div_add_mod (R * v) P
    have hml : (R * v) % P < P := Nat.mod_lt (R * v) hP
    have hmul : (j + 1) * P = P * j + P := by ring
    omega
  have hrw_lo : d * P ≤ R * w := by
    simpa [Nat.mul_comm] using Nat.mul_div_le (R * w) P
  have hrw_hi : R * w < (d + 1) * P := by
    have hdm : P * d + (R * w) % P = R * w := Nat.div_add_mod (R * w) P
    have hml : (R * w) % P < P := Nat.mod_lt (R * w) hP
    have hmul : (d + 1) * P = P * d + P := by ring
    omega
  have hloZ : ((i : ℤ) + (j : ℤ) - (d : ℤ) - 1) * (P : ℤ) <
      (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) := by
    have h1 : (i : ℤ) * (P : ℤ) ≤ (R : ℤ) * (u : ℤ) := by exact_mod_cast hru_lo
    have h2 : (j : ℤ) * (P : ℤ) ≤ (R : ℤ) * (v : ℤ) := by exact_mod_cast hrv_lo
    have h3 : (R : ℤ) * (w : ℤ) < ((d : ℤ) + 1) * (P : ℤ) := by exact_mod_cast hrw_hi
    linarith
  have hhiZ : (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) <
      ((i : ℤ) + (j : ℤ) - (d : ℤ) + 2) * (P : ℤ) := by
    have h1 : (R : ℤ) * (u : ℤ) < ((i : ℤ) + 1) * (P : ℤ) := by exact_mod_cast hru_hi
    have h2 : (R : ℤ) * (v : ℤ) < ((j : ℤ) + 1) * (P : ℤ) := by exact_mod_cast hrv_hi
    have h3 : (d : ℤ) * (P : ℤ) ≤ (R : ℤ) * (w : ℤ) := by exact_mod_cast hrw_lo
    linarith
  have hPZ : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
  -- Extract quotient `q` and bound `R * (u + v - w - q * P)` strictly inside `(-2P, 2P)`.
  have hq_ex : ∃ q : ℕ,
      -(2 * (P : ℤ)) < (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ) - (q : ℤ) * (P : ℤ)) ∧
      (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ) - (q : ℤ) * (P : ℤ)) < 2 * (P : ℤ) := by
    rcases hp with h0 | h1
    · set q := (i + j) / R
      have hdiv : R * q + d = i + j := by rw [← h0]; exact Nat.div_add_mod (i + j) R
      have hdivZ : (i : ℤ) + (j : ℤ) - (d : ℤ) = (R : ℤ) * (q : ℤ) := by
        have : (R : ℤ) * (q : ℤ) + (d : ℤ) = (i : ℤ) + (j : ℤ) := by exact_mod_cast hdiv
        linarith
      refine ⟨q, ?_, ?_⟩
      · have hlo' : ((R : ℤ) * (q : ℤ) - 1) * (P : ℤ) <
            (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) := by rwa [hdivZ] at hloZ
        have halg : (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ) - (q : ℤ) * (P : ℤ)) =
            (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) - (R : ℤ) * (q : ℤ) * (P : ℤ) := by ring
        linarith
      · have hhi' : (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) <
            ((R : ℤ) * (q : ℤ) + 2) * (P : ℤ) := by rwa [hdivZ] at hhiZ
        have halg : (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ) - (q : ℤ) * (P : ℤ)) =
            (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) - (R : ℤ) * (q : ℤ) * (P : ℤ) := by ring
        linarith
    · set q := (i + j + 1) / R
      have hdiv : R * q + d = i + j + 1 := by rw [← h1]; exact Nat.div_add_mod (i + j + 1) R
      have hdivZ : (i : ℤ) + (j : ℤ) - (d : ℤ) = (R : ℤ) * (q : ℤ) - 1 := by
        have : (R : ℤ) * (q : ℤ) + (d : ℤ) = (i : ℤ) + (j : ℤ) + 1 := by exact_mod_cast hdiv
        linarith
      refine ⟨q, ?_, ?_⟩
      · have hlo' : ((R : ℤ) * (q : ℤ) - 2) * (P : ℤ) <
            (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) := by
          have : (i : ℤ) + (j : ℤ) - (d : ℤ) - 1 = (R : ℤ) * (q : ℤ) - 2 := by linarith
          rwa [this] at hloZ
        have halg : (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ) - (q : ℤ) * (P : ℤ)) =
            (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) - (R : ℤ) * (q : ℤ) * (P : ℤ) := by ring
        linarith
      · have hhi' : (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) <
            ((R : ℤ) * (q : ℤ) + 1) * (P : ℤ) := by
          have : (i : ℤ) + (j : ℤ) - (d : ℤ) + 2 = (R : ℤ) * (q : ℤ) + 1 := by linarith
          rwa [this] at hhiZ
        have halg : (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ) - (q : ℤ) * (P : ℤ)) =
            (R : ℤ) * ((u : ℤ) + (v : ℤ) - (w : ℤ)) - (R : ℤ) * (q : ℤ) * (P : ℤ) := by ring
        linarith
  obtain ⟨q, hlo, hhi⟩ := hq_ex
  set m : ℤ := (u : ℤ) + (v : ℤ) - (w : ℤ) - (q : ℤ) * (P : ℤ)
  have hm_abs : R * m.natAbs ≤ 2 * P - 1 := by
    have hmul : (R : ℤ) * (m.natAbs : ℤ) < 2 * (P : ℤ) := by
      rcases Int.natAbs_eq m with hpos | hneg
      · rw [← hpos]; exact hhi
      · have : (m.natAbs : ℤ) = -m := by omega
        rw [this]; linarith
    have hnat : R * m.natAbs < 2 * P := by exact_mod_cast hmul
    omega
  have hm_le : m.natAbs ≤ nearZeroRadius R P := by
    unfold nearZeroRadius
    rw [Nat.le_div_iff_mul_le hR]
    simpa [Nat.mul_comm] using hm_abs
  have hm_mem : m ∈ nearZeroInt R P := by
    unfold nearZeroInt
    rw [Finset.mem_Icc]
    have h1 : -(m.natAbs : ℤ) ≤ m ∧ m ≤ (m.natAbs : ℤ) := by
      rcases Int.natAbs_eq m with hpos | hneg <;> omega
    have h2 : (m.natAbs : ℤ) ≤ (nearZeroRadius R P : ℤ) := by exact_mod_cast hm_le
    omega
  refine Finset.mem_image.mpr ⟨m, hm_mem, ?_⟩
  have hu_cast : ((u : ℕ) : ZMod P) = a * (y : ZMod P) + (b : ZMod P) := by
    simp only [u, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hv_cast : ((v : ℕ) : ZMod P) = a * (z : ZMod P) + (b : ZMod P) := by
    simp only [v, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hw_cast : ((w : ℕ) : ZMod P) = a * (s : ZMod P) + 2 * (b : ZMod P) := by
    simp only [w, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      Nat.cast_ofNat]
  simp only [m, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, sub_zero, hu_cast, hv_cast, hw_cast]
  ring

/-- General finite false-collision count per fixed shift `b` whenever `y + z - s` is a unit
in `ZMod P` (no `y ≠ z` hypothesis needed). -/
theorem card_false_collision_a_le_of_isUnit {R P : ℕ} [NeZero P] (hR : 0 < R) (hP : 0 < P)
    (b y z s : ℕ) (hU : IsUnit ((y : ZMod P) + (z : ZMod P) - (s : ZMod P))) :
    (Finset.univ.filter (fun a : ZMod P => binTest R P a.val b s y z)).card ≤
      2 * nearZeroRadius R P + 1 := by
  set Δ : ZMod P := (y : ZMod P) + (z : ZMod P) - (s : ZMod P)
  have hmaps : ∀ a ∈ Finset.univ.filter (fun a : ZMod P => binTest R P a.val b s y z),
      a * Δ ∈ nearZeroZMod R P := by
    intro a ha
    exact binTest_imp_mul_mem_nearZeroZMod hR hP a b y z s (Finset.mem_filter.mp ha).2
  have hinj : Set.InjOn (fun a : ZMod P => a * Δ)
      (Finset.univ.filter (fun a : ZMod P => binTest R P a.val b s y z)) := by
    intro a₁ _ a₂ _ heq
    exact hU.mul_right_cancel heq
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (card_nearZeroZMod_le R P)

/-- Prime-modulus false-collision count per fixed `b` when `(y + z : ZMod P) ≠ s`. -/
theorem card_false_collision_a_le_of_prime {R P : ℕ} [Fact P.Prime] (hR : 0 < R)
    (b y z s : ℕ) (hneq : (y : ZMod P) + (z : ZMod P) ≠ (s : ZMod P)) :
    (Finset.univ.filter (fun a : ZMod P => binTest R P a.val b s y z)).card ≤
      2 * nearZeroRadius R P + 1 := by
  have hPrime : P.Prime := Fact.out
  have hP : 0 < P := hPrime.pos
  set Δ : ZMod P := (y : ZMod P) + (z : ZMod P) - (s : ZMod P)
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hneq
  have hval_pos : 0 < Δ.val := Nat.pos_of_ne_zero (fun h0 => hΔ ((ZMod.val_eq_zero Δ).mp h0))
  have hcop : Nat.Coprime Δ.val P :=
    (hPrime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hval_pos Δ.val_lt)).symm
  have hU : IsUnit Δ := by
    rw [← ZMod.natCast_zmod_val Δ]
    exact (ZMod.isUnit_iff_coprime Δ.val P).mpr hcop
  exact card_false_collision_a_le_of_isUnit hR hP b y z s hU

/-- Natural-number false-collision count per fixed `b` when `y + z ≠ s` and `y + z, s < P`
(including `y = z`). -/
theorem card_false_collision_a_le {R P : ℕ} [Fact P.Prime] (hR : 0 < R)
    (b y z s : ℕ) (hyz : y + z < P) (hs : s < P) (hne : y + z ≠ s) :
    (Finset.univ.filter (fun a : ZMod P => binTest R P a.val b s y z)).card ≤
      2 * nearZeroRadius R P + 1 := by
  refine card_false_collision_a_le_of_prime hR b y z s ?_
  intro heq
  have heq' : ((y + z : ℕ) : ZMod P) = (s : ZMod P) := by simpa [Nat.cast_add] using heq
  have hval := congrArg ZMod.val heq'
  rw [ZMod.val_natCast_of_lt hyz, ZMod.val_natCast_of_lt hs] at hval
  exact hne hval

/-- Joint `(a, b) ∈ ZMod P × ZMod P` false-collision count. -/
theorem card_false_collision_ab_le {R P : ℕ} [Fact P.Prime] (hR : 0 < R)
    (y z s : ℕ) (hyz : y + z < P) (hs : s < P) (hne : y + z ≠ s) :
    (Finset.univ.filter (fun ab : ZMod P × ZMod P => binTest R P ab.1.val ab.2.val s y z)).card ≤
      P * (2 * nearZeroRadius R P + 1) := by
  have hsum :
      (Finset.univ.filter
        (fun ab : ZMod P × ZMod P => binTest R P ab.1.val ab.2.val s y z)).card =
      ∑ b : ZMod P, (Finset.univ.filter (fun a : ZMod P => binTest R P a.val b.val s y z)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  rw [hsum]
  calc
    ∑ b : ZMod P, (Finset.univ.filter (fun a : ZMod P => binTest R P a.val b.val s y z)).card
      ≤ ∑ _b : ZMod P, (2 * nearZeroRadius R P + 1) :=
        Finset.sum_le_sum (fun b _ => card_false_collision_a_le hR b.val y z s hyz hs hne)
    _ = P * (2 * nearZeroRadius R P + 1) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- Rational false-collision probability bound `≤ 4/R + 1/P` per fixed `b`. -/
theorem false_collision_prob_a_le {R P : ℕ} [Fact P.Prime] (hR : 0 < R)
    (b y z s : ℕ) (hyz : y + z < P) (hs : s < P) (hne : y + z ≠ s) :
    ((Finset.univ.filter (fun a : ZMod P => binTest R P a.val b s y z)).card : ℚ) / (P : ℚ) ≤
      4 / (R : ℚ) + 1 / (P : ℚ) := by
  have hP : 0 < P := (Fact.out : P.Prime).pos
  have hP_pos : (0 : ℚ) < P := Nat.cast_pos.mpr hP
  calc
    ((Finset.univ.filter (fun a : ZMod P => binTest R P a.val b s y z)).card : ℚ) / (P : ℚ)
      ≤ ((2 * nearZeroRadius R P + 1 : ℕ) : ℚ) / (P : ℚ) :=
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (card_false_collision_a_le hR b y z s hyz hs hne))
          (le_of_lt hP_pos)
    _ ≤ 4 / (R : ℚ) + 1 / (P : ℚ) := nearZero_prob_le_one_over_P hR hP

/-- Rational false-collision probability bound `≤ 4/R + 1/P` over uniform `(a, b) ∈ (ZMod P)²`. -/
theorem false_collision_prob_ab_le {R P : ℕ} [Fact P.Prime] (hR : 0 < R)
    (y z s : ℕ) (hyz : y + z < P) (hs : s < P) (hne : y + z ≠ s) :
    ((Finset.univ.filter
        (fun ab : ZMod P × ZMod P => binTest R P ab.1.val ab.2.val s y z)).card : ℚ) /
        ((P : ℚ) * (P : ℚ)) ≤
      4 / (R : ℚ) + 1 / (P : ℚ) := by
  have hP : 0 < P := (Fact.out : P.Prime).pos
  have hP_pos : (0 : ℚ) < P := Nat.cast_pos.mpr hP
  have hcard :
      ((Finset.univ.filter
        (fun ab : ZMod P × ZMod P => binTest R P ab.1.val ab.2.val s y z)).card : ℚ) ≤
      (P : ℚ) * ((2 * nearZeroRadius R P + 1 : ℕ) : ℚ) := by
    exact_mod_cast card_false_collision_ab_le hR y z s hyz hs hne
  calc
    ((Finset.univ.filter
        (fun ab : ZMod P × ZMod P => binTest R P ab.1.val ab.2.val s y z)).card : ℚ) /
        ((P : ℚ) * (P : ℚ))
      ≤ ((P : ℚ) * ((2 * nearZeroRadius R P + 1 : ℕ) : ℚ)) / ((P : ℚ) * (P : ℚ)) :=
        div_le_div_of_nonneg_right hcard (mul_nonneg (le_of_lt hP_pos) (le_of_lt hP_pos))
    _ = ((2 * nearZeroRadius R P + 1 : ℕ) : ℚ) / (P : ℚ) := by
        field_simp [ne_of_gt hP_pos]
    _ ≤ 4 / (R : ℚ) + 1 / (P : ℚ) := nearZero_prob_le_one_over_P hR hP

/-- Exact double-sum bound for `passingPairs` over `a ∈ ZMod P` (for any fixed `b`). -/
theorem sum_passingPairs_a_le {n M R P s : ℕ} [Fact P.Prime] {x : Fin (n + 1) → ℕ}
    (hR : 0 < R) (hP : 2 * M ≤ P) (hx : ∀ i, x i < M) (hs : s < 2 * M) (b : ℕ) :
    (∑ a : ZMod P, (passingPairs R P a.val b s x).card) ≤
      (exactSumPairs x s).card * P +
        (n * n - (exactSumPairs x s).card) * (2 * nearZeroRadius R P + 1) := by
  have hswap :
      (∑ a : ZMod P, (passingPairs R P a.val b s x).card) =
      ∑ p : Fin n × Fin n,
        (Finset.univ.filter (fun a : ZMod P =>
          binTest R P a.val b s (x p.1.castSucc) (x p.2.castSucc))).card := by
    simp only [passingPairs, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  set E := exactSumPairs x s
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
    (p := fun p => x p.1.castSucc + x p.2.castSucc = s)
    (f := fun p => (Finset.univ.filter (fun a : ZMod P =>
      binTest R P a.val b s (x p.1.castSucc) (x p.2.castSucc))).card)).symm
  rw [hsplit]
  refine Nat.add_le_add ?_ ?_
  · calc
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => x p.1.castSucc + x p.2.castSucc = s),
          (Finset.univ.filter (fun a : ZMod P =>
            binTest R P a.val b s (x p.1.castSucc) (x p.2.castSucc))).card
        ≤ ∑ _p ∈ E, P := by
          refine Finset.sum_le_sum ?_
          intro p _
          calc
            (Finset.univ.filter _).card ≤ (Finset.univ : Finset (ZMod P)).card :=
              Finset.card_filter_le _ _
            _ = P := by rw [Finset.card_univ, ZMod.card]
      _ = E.card * P := by rw [Finset.sum_const, smul_eq_mul]
  · have hcompl_card :
        (Finset.univ.filter (fun p : Fin n × Fin n => ¬ x p.1.castSucc + x p.2.castSucc = s)).card =
        n * n - E.card := by
      have htot := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset (Fin n × Fin n)))
        (p := fun p => x p.1.castSucc + x p.2.castSucc = s)
      have huniv : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      change E.card + _ = _ at htot
      omega
    calc
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ x p.1.castSucc + x p.2.castSucc = s),
          (Finset.univ.filter (fun a : ZMod P =>
            binTest R P a.val b s (x p.1.castSucc) (x p.2.castSucc))).card
        ≤ ∑ _p ∈ Finset.univ.filter
              (fun p : Fin n × Fin n => ¬ x p.1.castSucc + x p.2.castSucc = s),
            (2 * nearZeroRadius R P + 1) := by
          refine Finset.sum_le_sum ?_
          intro p hp
          have hne : x p.1.castSucc + x p.2.castSucc ≠ s := (Finset.mem_filter.mp hp).2
          have hyz : x p.1.castSucc + x p.2.castSucc < P := by
            have := hx p.1.castSucc
            have := hx p.2.castSucc
            omega
          exact card_false_collision_a_le hR b _ _ s hyz (by omega) hne
      _ = (n * n - E.card) * (2 * nearZeroRadius R P + 1) := by
          rw [Finset.sum_const, hcompl_card, smul_eq_mul]

/-- Exact double-sum bound for `passingPairs` over `(a, b) ∈ ZMod P × ZMod P`. -/
theorem sum_passingPairs_ab_le {n M R P s : ℕ} [Fact P.Prime] {x : Fin (n + 1) → ℕ}
    (hR : 0 < R) (hP : 2 * M ≤ P) (hx : ∀ i, x i < M) (hs : s < 2 * M) :
    (∑ ab : ZMod P × ZMod P, (passingPairs R P ab.1.val ab.2.val s x).card) ≤
      (exactSumPairs x s).card * (P * P) +
        (n * n - (exactSumPairs x s).card) * (P * (2 * nearZeroRadius R P + 1)) := by
  rw [Fintype.sum_prod_type_right]
  calc
    ∑ b : ZMod P, ∑ a : ZMod P, (passingPairs R P a.val b.val s x).card
      ≤ ∑ _b : ZMod P,
          ((exactSumPairs x s).card * P +
            (n * n - (exactSumPairs x s).card) * (2 * nearZeroRadius R P + 1)) :=
        Finset.sum_le_sum (fun b _ => sum_passingPairs_a_le hR hP hx hs b.val)
    _ = P * ((exactSumPairs x s).card * P +
          (n * n - (exactSumPairs x s).card) * (2 * nearZeroRadius R P + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    _ = (exactSumPairs x s).card * (P * P) +
          (n * n - (exactSumPairs x s).card) * (P * (2 * nearZeroRadius R P + 1)) := by
        ring

/-- Sharp NO-input expectation bound for `passingPairs` over uniform `(a, b) ∈ (ZMod P)²`:
`E[passingPairs] ≤ 1 + n² * (4/R + 1/P)`. -/
theorem expected_passingPairs_no_input_le {n M R P s : ℕ} [Fact P.Prime] {x : Fin (n + 1) → ℕ}
    (hR : 0 < R) (hP : 2 * M ≤ P) (hx : ∀ i, x i < M) (hs_lt : s < 2 * M)
    (hs_mod : (s + target x) % M = 0) (hno : ¬ HasStrictMatch3 M x) :
    ((∑ ab : ZMod P × ZMod P, (passingPairs R P ab.1.val ab.2.val s x).card : ℕ) : ℚ) /
        ((P : ℚ) * (P : ℚ)) ≤
      1 + (n : ℚ) ^ 2 * (4 / (R : ℚ) + 1 / (P : ℚ)) := by
  have hP_pos : 0 < P := (Fact.out : P.Prime).pos
  have hP_q : (0 : ℚ) < P := Nat.cast_pos.mpr hP_pos
  have hE : (exactSumPairs x s).card ≤ 1 := card_exactSumPairs_le_one_of_no hs_mod hno
  have hsum_nat :
      (∑ ab : ZMod P × ZMod P, (passingPairs R P ab.1.val ab.2.val s x).card) ≤
        P * P + n * n * (P * (2 * nearZeroRadius R P + 1)) := by
    refine (sum_passingPairs_ab_le hR hP hx hs_lt).trans ?_
    refine Nat.add_le_add ?_ ?_
    · simpa using Nat.mul_le_mul_right (P * P) hE
    · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsum_q :
      ((∑ ab : ZMod P × ZMod P, (passingPairs R P ab.1.val ab.2.val s x).card : ℕ) : ℚ) ≤
        (P : ℚ) * (P : ℚ) +
          (n : ℚ) ^ 2 * ((P : ℚ) * ((2 * nearZeroRadius R P + 1 : ℕ) : ℚ)) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hsum_nat
    push_cast at h
    simpa [sq] using h
  have hprob := nearZero_prob_le_one_over_P hR hP_pos
  calc
    ((∑ ab : ZMod P × ZMod P, (passingPairs R P ab.1.val ab.2.val s x).card : ℕ) : ℚ) /
        ((P : ℚ) * (P : ℚ))
      ≤ ((P : ℚ) * (P : ℚ) +
          (n : ℚ) ^ 2 * ((P : ℚ) * ((2 * nearZeroRadius R P + 1 : ℕ) : ℚ))) /
          ((P : ℚ) * (P : ℚ)) :=
        div_le_div_of_nonneg_right hsum_q (mul_nonneg (le_of_lt hP_q) (le_of_lt hP_q))
    _ = 1 + (n : ℚ) ^ 2 * (((2 * nearZeroRadius R P + 1 : ℕ) : ℚ) / (P : ℚ)) := by
        field_simp [ne_of_gt hP_q]
    _ ≤ 1 + (n : ℚ) ^ 2 * (4 / (R : ℚ) + 1 / (P : ℚ)) := by
        gcongr

/-- Equation (1) of `tight.md`: on every NO input, for either ordinary sum `s ∈ {s₀, s₁}`
and every level `ℓ`, `E[F_ℓ] ≤ 2 + N² (4 / R_ℓ + 2 / P)` where `N = n + 1`. -/
theorem expected_F_level_no_input_eq1 {n M J P s : ℕ} [Fact P.Prime] {x : Fin (n + 1) → ℕ}
    (hM : 0 < M) (hJ : 0 < J) (hP : 2 * M ≤ P) (hx : ∀ i, x i < M)
    (hs : s = sum0 M (target x) ∨ s = sum1 M (target x))
    (hno : ¬ HasStrictMatch3 M x) (ℓ : ℕ) :
    ((∑ ab : ZMod P × ZMod P, F_level J P ab.1.val ab.2.val s x ℓ : ℕ) : ℚ) /
        ((P : ℚ) * (P : ℚ)) ≤
      2 + ((n + 1 : ℕ) : ℚ) ^ 2 * (4 / (levelRes J ℓ : ℚ) + 2 / (P : ℚ)) := by
  have hs_lt : s < 2 * M := by
    rcases hs with rfl | rfl
    · exact (sum0_lt hM).trans (by omega)
    · exact sum1_lt hM
  have hs_mod : (s + target x) % M = 0 := by
    rcases hs with rfl | rfl
    · exact sum0_add_target_mod hM
    · exact sum1_add_target_mod hM
  have hbase := expected_passingPairs_no_input_le
    (R := levelRes J ℓ) (P := P) (x := x)
    (levelRes_pos hJ) hP hx hs_lt hs_mod hno
  have hP_pos : (0 : ℚ) < P := Nat.cast_pos.mpr (Fact.out : P.Prime).pos
  have hR_pos : (0 : ℚ) < levelRes J ℓ := Nat.cast_pos.mpr (levelRes_pos hJ)
  have hn_le : (n : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ n
  have hterm : 4 / (levelRes J ℓ : ℚ) + 1 / (P : ℚ) ≤
      4 / (levelRes J ℓ : ℚ) + 2 / (P : ℚ) := by
    have : (1 : ℚ) / P ≤ 2 / P := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hP_pos)
    linarith
  have hnonneg : (0 : ℚ) ≤ 4 / (levelRes J ℓ : ℚ) + 1 / (P : ℚ) :=
    add_nonneg (div_nonneg (by norm_num) (le_of_lt hR_pos))
      (div_nonneg (by norm_num) (le_of_lt hP_pos))
  have hsq : (n : ℚ) ^ 2 ≤ ((n + 1 : ℕ) : ℚ) ^ 2 := by nlinarith
  refine hbase.trans ?_
  nlinarith

end FalseCollision

end NestedHash

#print axioms NestedHash.subTargetCount_eq_prefixCount
#print axioms NestedHash.subTargetBinCount_eq_prefixBinCount
#print axioms NestedHash.verifyLabel_iff_exists_strict_pair
#print axioms NestedHash.exists_verifyLabel_iff_hasStrictMatch3
#print axioms NestedHash.card_fixedPoints_le_two
#print axioms NestedHash.card_modMatchPairs_le_two_of_no
#print axioms NestedHash.card_exactSumPairs_le_one_of_no
#print axioms NestedHash.isPartner_iff
#print axioms NestedHash.floor_add_carry
#print axioms NestedHash.binTest_of_modEq
#print axioms NestedHash.binTest_of_add_eq
#print axioms NestedHash.hashBin_double_div_two
#print axioms NestedHash.targetBin_double_div_two
#print axioms NestedHash.isPartner_parent
#print axioms NestedHash.binTest_parent
#print axioms NestedHash.child_group_iff_parent_groups
#print axioms NestedHash.partner_mem_cyclic_interval
#print axioms NestedHash.card_partner_groups_le_two
#print axioms NestedHash.survivingBin_iff_localSurviving
#print axioms NestedHash.survivingBin_of_add_eq
#print axioms NestedHash.two_sum_pipeline_iff_hasStrictMatch3
#print axioms NestedHash.F_level_antitone_step
#print axioms NestedHash.U_level_le_F_level
#print axioms NestedHash.card_survivingBins_le_U_level
#print axioms NestedHash.surviving_partnerMass_le_F_level
#print axioms NestedHash.processed_sourceMass_succ_eq_U_level
#print axioms NestedHash.processed_partnerMass_succ_le_two_F_level
#print axioms NestedHash.level0_sourceMass_eq
#print axioms NestedHash.level0_partnerMass_le
#print axioms NestedHash.rawSourceMass_le_sourceMass_add_one
#print axioms NestedHash.rawPartnerMass_le_partnerMass_add_two
#print axioms NestedHash.binTest_imp_mul_mem_nearZeroZMod
#print axioms NestedHash.card_false_collision_a_le_of_isUnit
#print axioms NestedHash.card_false_collision_a_le
#print axioms NestedHash.card_false_collision_ab_le
#print axioms NestedHash.false_collision_prob_a_le
#print axioms NestedHash.false_collision_prob_ab_le
#print axioms NestedHash.sum_passingPairs_a_le
#print axioms NestedHash.sum_passingPairs_ab_le
#print axioms NestedHash.expected_passingPairs_no_input_le
#print axioms NestedHash.expected_F_level_no_input_eq1
