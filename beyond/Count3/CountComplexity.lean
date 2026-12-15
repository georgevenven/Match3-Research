import CountBlock
import Count3Algo
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CountComplexity: Finite Complexity Inequalities and Asymptotic Witnesses for `B = ⌈√n⌉`

This module formalizes:
1. Exact arithmetic properties of `ceilSqrt n := ⌈√n⌉` and its equality with
   `Nat.ceil (Real.sqrt n)`.
2. Explicit cost metrics tied directly to the loops and table size of `Count3Algo`:
   - `tableSpace B = B` (exact `Array ℕ` length in `fillBlockTable`),
   - `bitWidth n = Nat.log 2 n + 1` and `tableBitSpace n B = B * bitWidth n`
     (exact bit-space bound given every table entry is `≤ n`),
   - `scanSteps n B = numBlocks n B * (2 * n)` (sequence element accesses across both passes),
   - `totalSteps n B = numBlocks n B * (B + 2 * n) + 1` (table zeroing + both passes + final mod).
3. General `n > 0, B > 0` finite space-time inequalities.
4. Explicit finite complexity inequalities for `B = ceilSqrt n` (`n ≥ 1`):
   - `tableSpace (ceilSqrt n) ≤ 2 * n^(1/2)`,
   - `scanSteps n (ceilSqrt n) ≤ 4 * n^(3/2)`,
   - `totalSteps n (ceilSqrt n) ≤ 9 * n^(3/2)`,
   - `tableBitSpace n (ceilSqrt n) ≤ 2 * √n * (log n / log 2 + 1)`.
5. Asymptotic witnesses (`IsBigO` and `IsLittleO` at `Filter.atTop`) showing
   `O(n^(3/2)) = o(n^2)` time and `O(n^(1/2)) = o(n)` word-space (and `o(n)` bit-space),
   refuting the `Ω(n^2)` time / `Ω(n)` space dichotomy of Ewer et al. under the loop and table cost model.
-/

namespace CountLean

section CeilSqrt

/-- Integer ceiling square root `⌈√n⌉`. -/
def ceilSqrt (n : ℕ) : ℕ :=
  let r := Nat.sqrt n
  if r * r = n then r else r + 1

theorem ceilSqrt_zero : ceilSqrt 0 = 0 := rfl

theorem ceilSqrt_pos {n : ℕ} (hn : 0 < n) : 0 < ceilSqrt n := by
  unfold ceilSqrt
  dsimp only
  split_ifs with h
  · by_contra h0
    have hr : Nat.sqrt n = 0 := by omega
    rw [hr] at h
    omega
  · exact Nat.succ_pos _

theorem le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n * ceilSqrt n := by
  unfold ceilSqrt
  dsimp only
  split_ifs with h
  · omega
  · exact Nat.le_of_lt (Nat.lt_succ_sqrt n)

theorem ceilSqrt_sub_one_sq_lt {n : ℕ} (hn : 0 < n) :
    (ceilSqrt n - 1) * (ceilSqrt n - 1) < n := by
  unfold ceilSqrt
  dsimp only
  split_ifs with h
  · have hr : 1 ≤ Nat.sqrt n := by
      by_contra h0
      have hz : Nat.sqrt n = 0 := by omega
      rw [hz] at h
      omega
    have hlt : Nat.sqrt n - 1 < Nat.sqrt n := by omega
    calc
      (Nat.sqrt n - 1) * (Nat.sqrt n - 1) < Nat.sqrt n * Nat.sqrt n :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      _ = n := h
  · simp only [Nat.add_sub_cancel]
    have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    omega

theorem ceilSqrt_le_sqrt_add_one (n : ℕ) : ceilSqrt n ≤ Nat.sqrt n + 1 := by
  unfold ceilSqrt
  dsimp only
  split_ifs <;> omega

theorem ceilSqrt_le_iff {n k : ℕ} : ceilSqrt n ≤ k ↔ n ≤ k * k := by
  constructor
  · intro hk
    exact le_trans (le_ceilSqrt_sq n) (Nat.mul_le_mul hk hk)
  · intro hnk
    unfold ceilSqrt
    dsimp only
    split_ifs with h
    · by_contra hgt
      have hlt : k < Nat.sqrt n := by omega
      have hsq : k * k < Nat.sqrt n * Nat.sqrt n := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hlt_sq : Nat.sqrt n * Nat.sqrt n < k * k := by omega
      by_contra hgt
      have hkle : k ≤ Nat.sqrt n := by omega
      have hk_sq : k * k ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hkle hkle
      omega

/-- Exact agreement between integer `ceilSqrt n` and `⌈Real.sqrt n⌉₊`. -/
theorem ceilSqrt_eq_natCeil_realSqrt (n : ℕ) : ceilSqrt n = Nat.ceil (Real.sqrt n) := by
  apply le_antisymm
  · rw [ceilSqrt_le_iff]
    have hle : Real.sqrt n ≤ (Nat.ceil (Real.sqrt n) : ℝ) := Nat.le_ceil _
    have hsq : (Real.sqrt n) ^ 2 ≤ ((Nat.ceil (Real.sqrt n) : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      nlinarith
    rw [Real.sq_sqrt (Nat.cast_nonneg n), sq] at hsq
    exact_mod_cast hsq
  · rw [Nat.ceil_le]
    rw [Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [sq]
    exact_mod_cast le_ceilSqrt_sq n

theorem realSqrt_le_ceilSqrt (n : ℕ) : Real.sqrt n ≤ (ceilSqrt n : ℝ) := by
  rw [ceilSqrt_eq_natCeil_realSqrt]
  exact Nat.le_ceil _

theorem ceilSqrt_lt_realSqrt_add_one (n : ℕ) : (ceilSqrt n : ℝ) < Real.sqrt n + 1 := by
  rw [ceilSqrt_eq_natCeil_realSqrt]
  exact Nat.ceil_lt_add_one (Real.sqrt_nonneg n)

theorem one_le_realSqrt {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ Real.sqrt n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn'

theorem ceilSqrt_le_two_realSqrt {n : ℕ} (hn : 1 ≤ n) :
    (ceilSqrt n : ℝ) ≤ 2 * Real.sqrt n := by
  have h1 := ceilSqrt_lt_realSqrt_add_one n
  have h2 := one_le_realSqrt hn
  linarith

theorem numBlocks_ceilSqrt_le {n : ℕ} (hn : 1 ≤ n) :
    numBlocks n (ceilSqrt n) ≤ ceilSqrt n :=
  numBlocks_le_of_le_mul (ceilSqrt_pos hn) (le_ceilSqrt_sq n)

theorem ceilSqrt_sq_le_four_mul {n : ℕ} (hn : 1 ≤ n) :
    ceilSqrt n * ceilSqrt n ≤ 4 * n := by
  have h1 : (ceilSqrt n : ℝ) ≤ 2 * Real.sqrt n := ceilSqrt_le_two_realSqrt hn
  have hnn : (0 : ℝ) ≤ (ceilSqrt n : ℝ) := Nat.cast_nonneg _
  have hsq : (ceilSqrt n : ℝ) * (ceilSqrt n : ℝ) ≤ 4 * (n : ℝ) := by
    have hmul : (ceilSqrt n : ℝ) * (ceilSqrt n : ℝ) ≤ (2 * Real.sqrt n) * (2 * Real.sqrt n) := by
      nlinarith
    have h4 : (2 * Real.sqrt n) * (2 * Real.sqrt n) = 4 * (n : ℝ) := by
      calc
        (2 * Real.sqrt n) * (2 * Real.sqrt n) = 4 * (Real.sqrt n * Real.sqrt n) := by ring
        _ = 4 * (n : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    linarith
  exact_mod_cast hsq

end CeilSqrt

section CostModel

/-- Working table space in words (number of `ℕ` entries in `fillBlockTable`). -/
def tableSpace (B : ℕ) : ℕ := B

/-- Bit-width needed to represent any table entry `≤ n`. -/
def bitWidth (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Working table space in bits: `B` entries of `Nat.log 2 n + 1` bits each. -/
def tableBitSpace (n B : ℕ) : ℕ := tableSpace B * bitWidth n

/-- Total sequence element inspections across pass 1 (`n`) and pass 2 (`n`) over all
`numBlocks n B` residue blocks. -/
def scanSteps (n B : ℕ) : ℕ := numBlocks n B * (2 * n)

/-- Total elementary operations: for each of the `numBlocks n B` blocks, zero-initializing
the `B`-entry table plus `n` pass-1 steps and `n` pass-2 steps, plus `1` final modulo. -/
def totalSteps (n B : ℕ) : ℕ := numBlocks n B * (B + 2 * n) + 1

/-- Exact tie between `tableSpace` and the executable `Array ℕ` table size. -/
theorem fillBlockTable_space_eq (n B s : ℕ) (res : Fin n → ℕ) :
    (fillBlockTable n B s res).size = tableSpace B :=
  fillBlockTable_size n B s res

/-- Every table entry fits strictly in `bitWidth n` binary bits. -/
theorem fillBlockTable_entry_lt_two_pow_bitWidth (n B s : ℕ)
    (res : Fin n → ℕ) (d : ℕ) :
    (fillBlockTable n B s res).getD d 0 < 2 ^ bitWidth n := by
  have hle : (fillBlockTable n B s res).getD d 0 ≤ n := fillBlockTable_entry_le n B s res d
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  exact lt_of_le_of_lt hle hlt

/-- Exact tie between `scanSteps` and the executable loop lengths. -/
theorem scanSteps_eq_loop_lengths (n B : ℕ) :
    scanSteps n B =
      (List.range (numBlocks n B)).length * ((List.finRange n).length + (List.finRange n).length) := by
  unfold scanSteps
  simp [two_mul]

/-- Exact tie between `totalSteps` and the executable table-init + loop lengths + final mod. -/
theorem totalSteps_eq_loop_lengths (n B : ℕ) :
    totalSteps n B =
      (List.range (numBlocks n B)).length *
        ((Array.replicate B 0).size + (List.finRange n).length + (List.finRange n).length) + 1 := by
  unfold totalSteps
  simp [two_mul, Nat.add_assoc]

end CostModel

section GeneralTradeoff

/-- General finite upper bound on the number of blocks for any `n > 0, B > 0`. -/
theorem numBlocks_real_lt {n B : ℕ} (hn : 0 < n) (hB : 0 < B) :
    (numBlocks n B : ℝ) < (n : ℝ) / (B : ℝ) + 1 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
  have hlt : ((numBlocks n B * B : ℕ) : ℝ) < ((n + B : ℕ) : ℝ) := by
    exact_mod_cast numBlocks_mul_lt hn hB
  push_cast at hlt
  have hdiv : ((n : ℝ) / (B : ℝ) + 1) * (B : ℝ) = (n : ℝ) + (B : ℝ) := by
    field_simp [ne_of_gt hBpos]
  nlinarith

/-- General space-time product bound in `ℕ`: `B * M < n + B`. -/
theorem tableSpace_mul_numBlocks_lt {n B : ℕ} (hn : 0 < n) (hB : 0 < B) :
    tableSpace B * numBlocks n B < n + B := by
  unfold tableSpace
  rw [Nat.mul_comm]
  exact numBlocks_mul_lt hn hB

/-- General space-time product bound in `ℕ`: `B * scanSteps n B ≤ 2 * n * (n + B - 1)`. -/
theorem tableSpace_mul_scanSteps_le {n B : ℕ} (hn : 0 < n) (hB : 0 < B) :
    tableSpace B * scanSteps n B ≤ 2 * n * (n + B - 1) := by
  unfold tableSpace scanSteps
  have hbm : B * numBlocks n B ≤ n + B - 1 := by
    have := tableSpace_mul_numBlocks_lt hn hB
    unfold tableSpace at this
    omega
  calc
    B * (numBlocks n B * (2 * n)) = (2 * n) * (B * numBlocks n B) := by ring
    _ ≤ (2 * n) * (n + B - 1) := Nat.mul_le_mul_left _ hbm

/-- General finite bound on `scanSteps` for any `n > 0, B > 0`. -/
theorem scanSteps_general_lt {n B : ℕ} (hn : 0 < n) (hB : 0 < B) :
    (scanSteps n B : ℝ) < 2 * (n : ℝ) ^ 2 / (B : ℝ) + 2 * (n : ℝ) := by
  unfold scanSteps
  push_cast
  have hm := numBlocks_real_lt hn hB
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hmul : (numBlocks n B : ℝ) * (2 * (n : ℝ)) < ((n : ℝ) / (B : ℝ) + 1) * (2 * (n : ℝ)) := by
    nlinarith
  have heq : ((n : ℝ) / (B : ℝ) + 1) * (2 * (n : ℝ)) = 2 * (n : ℝ) ^ 2 / (B : ℝ) + 2 * (n : ℝ) := by
    ring
  linarith

/-- General finite bound on `totalSteps` for any `n > 0, B > 0`. -/
theorem totalSteps_general_lt {n B : ℕ} (hn : 0 < n) (hB : 0 < B) :
    (totalSteps n B : ℝ) < 2 * (n : ℝ) ^ 2 / (B : ℝ) + 3 * (n : ℝ) + (B : ℝ) + 1 := by
  unfold totalSteps
  push_cast
  have hbm : (numBlocks n B : ℝ) * (B : ℝ) < (n : ℝ) + (B : ℝ) := by
    have := numBlocks_mul_lt hn hB
    exact_mod_cast this
  have hscan := scanSteps_general_lt hn hB
  unfold scanSteps at hscan
  push_cast at hscan
  nlinarith

end GeneralTradeoff

section SqrtBlockingFiniteBounds

/-- Correctness specialization for `B = ceilSqrt n` (any `n > 0`). -/
theorem count3Blocked_ceilSqrt_correct {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) :
    count3Blocked n (ceilSqrt n) hn x = count3Spec n hn x :=
  count3Blocked_eq_count3Spec hn (ceilSqrt_pos hn) x

/-- Pure `ℕ` finite space bound for `B = ceilSqrt n`. -/
theorem tableSpace_ceilSqrt_le_nat (n : ℕ) :
    tableSpace (ceilSqrt n) ≤ Nat.sqrt n + 1 :=
  ceilSqrt_le_sqrt_add_one n

/-- Pure `ℕ` finite block-count bound for `B = ceilSqrt n` (`n ≥ 1`). -/
theorem numBlocks_ceilSqrt_le_nat {n : ℕ} (hn : 1 ≤ n) :
    numBlocks n (ceilSqrt n) ≤ Nat.sqrt n + 1 :=
  le_trans (numBlocks_ceilSqrt_le hn) (ceilSqrt_le_sqrt_add_one n)

/-- Pure `ℕ` finite scan-step bound for `B = ceilSqrt n` (`n ≥ 1`). -/
theorem scanSteps_ceilSqrt_le_nat {n : ℕ} (hn : 1 ≤ n) :
    scanSteps n (ceilSqrt n) ≤ 2 * n * (Nat.sqrt n + 1) := by
  unfold scanSteps
  have hm := numBlocks_ceilSqrt_le_nat hn
  calc
    numBlocks n (ceilSqrt n) * (2 * n) ≤ (Nat.sqrt n + 1) * (2 * n) := Nat.mul_le_mul_right _ hm
    _ = 2 * n * (Nat.sqrt n + 1) := by ring

/-- Pure `ℕ` finite total-step bound for `B = ceilSqrt n` (`n ≥ 1`). -/
theorem totalSteps_ceilSqrt_le_nat {n : ℕ} (hn : 1 ≤ n) :
    totalSteps n (ceilSqrt n) ≤ 2 * n * (Nat.sqrt n + 1) + 4 * n + 1 := by
  unfold totalSteps
  have hm : numBlocks n (ceilSqrt n) ≤ ceilSqrt n := numBlocks_ceilSqrt_le hn
  have hsq : ceilSqrt n * ceilSqrt n ≤ 4 * n := ceilSqrt_sq_le_four_mul hn
  have hscan : numBlocks n (ceilSqrt n) * (2 * n) ≤ 2 * n * (Nat.sqrt n + 1) :=
    scanSteps_ceilSqrt_le_nat hn
  have hinit : numBlocks n (ceilSqrt n) * ceilSqrt n ≤ 4 * n :=
    le_trans (Nat.mul_le_mul_right _ hm) hsq
  have hdist : numBlocks n (ceilSqrt n) * (ceilSqrt n + 2 * n) =
      numBlocks n (ceilSqrt n) * ceilSqrt n + numBlocks n (ceilSqrt n) * (2 * n) :=
    Nat.mul_add _ _ _
  omega

lemma rpow_half_eq_sqrt (n : ℕ) : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt n := by
  rw [Real.sqrt_eq_rpow]

lemma rpow_three_halves_eq (n : ℕ) : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
  by_cases hn : n = 0
  · subst hn
    norm_num
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hsplit : ((3 : ℝ) / 2) = 1 + ((1 : ℝ) / 2) := by norm_num
    rw [hsplit, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Explicit `ℝ` finite word-space inequality: `tableSpace (ceilSqrt n) ≤ 2 * √n` for all `n ≥ 1`. -/
theorem tableSpace_ceilSqrt_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (tableSpace (ceilSqrt n) : ℝ) ≤ 2 * Real.sqrt n :=
  ceilSqrt_le_two_realSqrt hn

/-- Explicit `ℝ` finite word-space inequality in `rpow` form: `≤ 2 * n^(1/2)` for all `n ≥ 1`. -/
theorem tableSpace_ceilSqrt_le_two_rpow {n : ℕ} (hn : 1 ≤ n) :
    (tableSpace (ceilSqrt n) : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [rpow_half_eq_sqrt]
  exact tableSpace_ceilSqrt_le_two_sqrt hn

/-- Explicit `ℝ` finite scan-step inequality: `scanSteps n (ceilSqrt n) ≤ 4 * n^(3/2)` for all `n ≥ 1`. -/
theorem scanSteps_ceilSqrt_le_four_rpow {n : ℕ} (hn : 1 ≤ n) :
    (scanSteps n (ceilSqrt n) : ℝ) ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [rpow_three_halves_eq]
  unfold scanSteps
  push_cast
  have hm : (numBlocks n (ceilSqrt n) : ℝ) ≤ (ceilSqrt n : ℝ) := by
    exact_mod_cast numBlocks_ceilSqrt_le hn
  have hb : (ceilSqrt n : ℝ) ≤ 2 * Real.sqrt n := ceilSqrt_le_two_realSqrt hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Explicit `ℝ` finite total-step inequality: `totalSteps n (ceilSqrt n) ≤ 9 * n^(3/2)` for all `n ≥ 1`. -/
theorem totalSteps_ceilSqrt_le_nine_rpow {n : ℕ} (hn : 1 ≤ n) :
    (totalSteps n (ceilSqrt n) : ℝ) ≤ 9 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [rpow_three_halves_eq]
  unfold totalSteps
  push_cast
  have hm : (numBlocks n (ceilSqrt n) : ℝ) ≤ (ceilSqrt n : ℝ) := by
    exact_mod_cast numBlocks_ceilSqrt_le hn
  have hb : (ceilSqrt n : ℝ) ≤ 2 * Real.sqrt n := ceilSqrt_le_two_realSqrt hn
  have hsq : (ceilSqrt n : ℝ) * (ceilSqrt n : ℝ) ≤ 4 * (n : ℝ) := by
    exact_mod_cast ceilSqrt_sq_le_four_mul hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := one_le_realSqrt hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinit : (numBlocks n (ceilSqrt n) : ℝ) * (ceilSqrt n : ℝ) ≤ 4 * (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ (ceilSqrt n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hscan : (numBlocks n (ceilSqrt n) : ℝ) * (2 * (n : ℝ)) ≤ 4 * (n : ℝ) * Real.sqrt n := by
    nlinarith
  have h4n : 4 * (n : ℝ) ≤ 4 * (n : ℝ) * Real.sqrt n := by nlinarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) * Real.sqrt n := by nlinarith
  nlinarith

/-- Explicit `ℝ` finite bound on `bitWidth n = Nat.log 2 n + 1` for all `n ≥ 1`. -/
theorem bitWidth_real_le {n : ℕ} (hn : 1 ≤ n) :
    (bitWidth n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  unfold bitWidth
  push_cast
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n := by positivity
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).2 hlog
  linarith

/-- Explicit `ℝ` finite bit-space inequality for `B = ceilSqrt n` (all `n ≥ 1`). -/
theorem tableBitSpace_ceilSqrt_le {n : ℕ} (hn : 1 ≤ n) :
    (tableBitSpace n (ceilSqrt n) : ℝ) ≤
      2 * Real.sqrt n * (Real.log n / Real.log 2 + 1) := by
  unfold tableBitSpace
  push_cast
  have hs := tableSpace_ceilSqrt_le_two_sqrt hn
  have hw := bitWidth_real_le hn
  have hnn1 : (0 : ℝ) ≤ (tableSpace (ceilSqrt n) : ℝ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
    have hlogn : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    positivity
  have hnn3 : (0 : ℝ) ≤ (bitWidth n : ℝ) := Nat.cast_nonneg _
  nlinarith

end SqrtBlockingFiniteBounds

section AsymptoticWitnesses

open Filter Asymptotics

/-- Asymptotic word-space witness: `tableSpace (ceilSqrt n) = O(n^(1/2))`. -/
theorem tableSpace_ceilSqrt_isBigO_rpow_half :
    (fun n : ℕ => (tableSpace (ceilSqrt n) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact tableSpace_ceilSqrt_le_two_rpow hn

/-- Asymptotic scan-step witness: `scanSteps n (ceilSqrt n) = O(n^(3/2))`. -/
theorem scanSteps_ceilSqrt_isBigO_rpow_three_halves :
    (fun n : ℕ => (scanSteps n (ceilSqrt n) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact scanSteps_ceilSqrt_le_four_rpow hn

/-- Asymptotic total-step witness: `totalSteps n (ceilSqrt n) = O(n^(3/2))`. -/
theorem totalSteps_ceilSqrt_isBigO_rpow_three_halves :
    (fun n : ℕ => (totalSteps n (ceilSqrt n) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  refine IsBigO.of_bound 9 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact totalSteps_ceilSqrt_le_nine_rpow hn

/-- Sublinear word-space witness: `tableSpace (ceilSqrt n) = o(n)`. -/
theorem tableSpace_ceilSqrt_isLittleO_id :
    (fun n : ℕ => (tableSpace (ceilSqrt n) : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / c ^ 2)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hgt : 4 / c ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hc2 : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc
  have h4lt : (4 : ℝ) < (n : ℝ) * c ^ 2 := (div_lt_iff₀ hc2).1 hgt
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hsq : (2 * Real.sqrt n) ^ 2 ≤ (c * (n : ℝ)) ^ 2 := by
    have hlhs : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      norm_num
    have hrhs : (c * (n : ℝ)) ^ 2 = (n : ℝ) * c ^ 2 * (n : ℝ) := by ring
    rw [hlhs, hrhs]
    nlinarith
  have h2le : 2 * Real.sqrt n ≤ c * (n : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), mul_pos hc hn0]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact le_trans (tableSpace_ceilSqrt_le_two_sqrt hn1) h2le

/-- Subquadratic time witness: `totalSteps n (ceilSqrt n) = o(n^2)`. -/
theorem totalSteps_ceilSqrt_isLittleO_sq :
    (fun n : ℕ => (totalSteps n (ceilSqrt n) : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (81 / c ^ 2)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hgt : 81 / c ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hc2 : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc
  have h81lt : (81 : ℝ) < (n : ℝ) * c ^ 2 := (div_lt_iff₀ hc2).1 hgt
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have h9le : 9 * Real.sqrt n ≤ c * (n : ℝ) := by
    have hsq : (9 * Real.sqrt n) ^ 2 ≤ (c * (n : ℝ)) ^ 2 := by
      have hlhs : (9 * Real.sqrt n) ^ 2 = 81 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        norm_num
      have hrhs : (c * (n : ℝ)) ^ 2 = (n : ℝ) * c ^ 2 * (n : ℝ) := by ring
      rw [hlhs, hrhs]
      nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ), mul_pos hc hn0]
  have hbound := totalSteps_ceilSqrt_le_nine_rpow hn1
  rw [rpow_three_halves_eq] at hbound
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmul : 9 * ((n : ℝ) * Real.sqrt n) ≤ c * (n : ℝ) ^ 2 := by
    have : 9 * ((n : ℝ) * Real.sqrt n) = (n : ℝ) * (9 * Real.sqrt n) := by ring
    rw [this, sq]
    nlinarith
  exact le_trans hbound hmul

/-- Sublinear bit-space witness: even counting `Nat.log 2 n + 1` bits per table word,
`tableBitSpace n (ceilSqrt n) = o(n)`. -/
theorem tableBitSpace_ceilSqrt_isLittleO_id :
    (fun n : ℕ => (tableBitSpace n (ceilSqrt n) : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlog_o :
      (fun n : ℕ => Real.log (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hone_o :
      (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c ^ 2)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hgt : 1 / c ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    have hc2 : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc
    have h1lt : (1 : ℝ) < (n : ℝ) * c ^ 2 := (div_lt_iff₀ hc2).1 hgt
    rw [rpow_half_eq_sqrt, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : (1 : ℝ) ^ 2 ≤ (c * Real.sqrt n) ^ 2 := by
      rw [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
      linarith
    have hcsnn : (0 : ℝ) ≤ c * Real.sqrt n := mul_nonneg hc.le (Real.sqrt_nonneg _)
    nlinarith
  have hbw_o :
      (fun n : ℕ => Real.log (n : ℝ) / Real.log 2 + 1) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hdiv :
        (fun n : ℕ => Real.log (n : ℝ) / Real.log 2) =o[atTop]
          (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2)) := by
      simpa [div_eq_mul_inv, mul_comm] using hlog_o.const_mul_left (Real.log 2)⁻¹
    exact hdiv.add hone_o
  rw [isLittleO_iff] at hbw_o ⊢
  intro c hc
  have hhalf : (0 : ℝ) < c / 2 := half_pos hc
  filter_upwards [hbw_o hhalf, eventually_ge_atTop 1] with n hbw hn1
  rw [rpow_half_eq_sqrt] at hbw
  have hlogn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbw_nn : (0 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by positivity
  rw [Real.norm_of_nonneg hbw_nn, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hbw
  have hbound := tableBitSpace_ceilSqrt_le hn1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hmul :
      2 * Real.sqrt n * (Real.log (n : ℝ) / Real.log 2 + 1) ≤ c * (n : ℝ) := by
    calc
      2 * Real.sqrt n * (Real.log (n : ℝ) / Real.log 2 + 1)
          ≤ 2 * Real.sqrt n * (c / 2 * Real.sqrt n) := by
            gcongr
      _ = c * (Real.sqrt n * Real.sqrt n) := by ring
      _ = c * (n : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact le_trans hbound hmul

/-- Simultaneous refutation witness of the `Ω(n^2)` time / `Ω(n)` space dichotomy:
for any constant `c > 0`, eventually `totalSteps < c * n^2`, `tableSpace < c * n`,
and even `tableBitSpace < c * n`. -/
theorem count3_blocking_beats_dichotomy (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (totalSteps n (ceilSqrt n) : ℝ) < c * (n : ℝ) ^ 2 ∧
      (tableSpace (ceilSqrt n) : ℝ) < c * (n : ℝ) ∧
      (tableBitSpace n (ceilSqrt n) : ℝ) < c * (n : ℝ) := by
  have h1 := (isLittleO_iff.1 totalSteps_ceilSqrt_isLittleO_sq) (half_pos hc)
  have h2 := (isLittleO_iff.1 tableSpace_ceilSqrt_isLittleO_id) (half_pos hc)
  have h3 := (isLittleO_iff.1 tableBitSpace_ceilSqrt_isLittleO_id) (half_pos hc)
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with n hn1 hn2 hn3 hge
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hge
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn0
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (le_of_lt hn2pos)] at hn1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (le_of_lt hn0)] at hn2 hn3
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

end AsymptoticWitnesses

end CountLean
