import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

/-!
# Elementary Binary Phase Lemma

For natural numbers `L, M, a, b` with `0 < M` and `a < 2 ^ L`, the binary phase sum
`∑ t ∈ Finset.range L, bit a t * ((2 ^ t * b) % M)`
is:
1. equal to the least-significant-digit recursive form `binaryPhaseRec L M a b`,
2. congruent to `a * b` modulo `M`,
3. bounded above by `L * (M - 1) ≤ L * M` (and strictly `< L * M` when `0 < L`), and
4. yields the corresponding identity under the standard additive character `ZMod.stdAddChar`.
-/

namespace BinaryPhase

/-- The `t`-th binary digit (`0` or `1`) of a natural number `a`. -/
def bit (a t : ℕ) : ℕ :=
  (a / 2 ^ t) % 2

/-- Sum of reduced binary phase terms `bit a t * ((2 ^ t * b) % M)` for `t < L`. -/
def binaryPhaseSum (L M a b : ℕ) : ℕ :=
  ∑ t ∈ Finset.range L, bit a t * ((2 ^ t * b) % M)

/-- Equivalent least-significant-digit recursive form using `a % 2`, `a / 2`, and `2 * b`. -/
def binaryPhaseRec : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | L + 1, M, a, b => (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b)

lemma bit_zero (a : ℕ) : bit a 0 = a % 2 := by
  simp [bit]

lemma bit_succ (a t : ℕ) : bit a (t + 1) = bit (a / 2) t := by
  simp [bit, pow_succ', Nat.div_div_eq_div_mul]

lemma bit_le_one (a t : ℕ) : bit a t ≤ 1 := by
  have h : bit a t < 2 := Nat.mod_lt _ (by decide)
  omega

/-- The `Finset.range` binary phase sum agrees with the least-significant-digit recursion. -/
theorem binaryPhaseSum_eq_rec (L M a b : ℕ) :
    binaryPhaseSum L M a b = binaryPhaseRec L M a b := by
  induction L generalizing a b with
  | zero =>
    simp [binaryPhaseSum, binaryPhaseRec]
  | succ L ih =>
    rw [binaryPhaseSum, Finset.sum_range_succ', binaryPhaseRec]
    have hsum :
        (∑ t ∈ Finset.range L, bit a (t + 1) * ((2 ^ (t + 1) * b) % M)) =
          binaryPhaseSum L M (a / 2) (2 * b) := by
      unfold binaryPhaseSum
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [bit_succ]
      have hpow : 2 ^ (t + 1) * b = 2 ^ t * (2 * b) := by ring
      rw [hpow]
    rw [hsum, bit_zero, pow_zero, one_mul, add_comm, ih]

/-- Modular congruence for the recursive binary phase sum. -/
theorem binaryPhaseRec_modEq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseRec L M a b ≡ a * b [MOD M] := by
  induction L generalizing a b with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp [binaryPhaseRec, Nat.ModEq]
  | succ L ih =>
    have ha' : a / 2 < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using ha
    have hrec : binaryPhaseRec L M (a / 2) (2 * b) ≡ (a / 2) * (2 * b) [MOD M] :=
      ih ha'
    have hlsb : (a % 2) * (b % M) ≡ (a % 2) * b [MOD M] :=
      Nat.ModEq.mul_left (a % 2) (Nat.mod_modEq b M)
    have hadd :
        (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b) ≡
          (a % 2) * b + (a / 2) * (2 * b) [MOD M] :=
      hlsb.add hrec
    have hab : (a % 2) * b + (a / 2) * (2 * b) = a * b := by
      have hdiv : a % 2 + 2 * (a / 2) = a := Nat.mod_add_div a 2
      calc
        (a % 2) * b + (a / 2) * (2 * b) = (a % 2 + 2 * (a / 2)) * b := by ring
        _ = a * b := by rw [hdiv]
    simpa [binaryPhaseRec, hab] using hadd

/-- Modular congruence for the `Finset.range` binary phase sum. -/
theorem binaryPhaseSum_modEq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] := by
  rw [binaryPhaseSum_eq_rec]
  exact binaryPhaseRec_modEq ha

/-- Explicit remainder form of the modular congruence. -/
theorem binaryPhaseSum_mod_eq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b % M = (a * b) % M :=
  binaryPhaseSum_modEq ha

/-- Sharp upper bound `≤ L * (M - 1)` for the recursive binary phase sum when `0 < M`. -/
theorem binaryPhaseRec_le_mul_sub_one {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseRec L M a b ≤ L * (M - 1) := by
  induction L generalizing a b with
  | zero =>
    simp [binaryPhaseRec]
  | succ L ih =>
    have hbit : a % 2 ≤ 1 := by
      have h : a % 2 < 2 := Nat.mod_lt a (by decide)
      omega
    have hmod : b % M ≤ M - 1 := by
      have h : b % M < M := Nat.mod_lt b hM
      omega
    have hterm : (a % 2) * (b % M) ≤ M - 1 := by
      calc
        (a % 2) * (b % M) ≤ 1 * (M - 1) := Nat.mul_le_mul hbit hmod
        _ = M - 1 := one_mul _
    have hrec : binaryPhaseRec L M (a / 2) (2 * b) ≤ L * (M - 1) := ih
    calc
      binaryPhaseRec (L + 1) M a b
          = (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b) := rfl
      _ ≤ (M - 1) + L * (M - 1) := Nat.add_le_add hterm hrec
      _ = (L + 1) * (M - 1) := by ring

/-- Sharp upper bound `≤ L * (M - 1)` for the `Finset.range` binary phase sum when `0 < M`. -/
theorem binaryPhaseSum_le_mul_sub_one {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseSum L M a b ≤ L * (M - 1) := by
  rw [binaryPhaseSum_eq_rec]
  exact binaryPhaseRec_le_mul_sub_one hM

/-- Weak upper bound `≤ L * M` for all `L` when `0 < M`. -/
theorem binaryPhaseSum_le {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseSum L M a b ≤ L * M := by
  calc
    binaryPhaseSum L M a b ≤ L * (M - 1) := binaryPhaseSum_le_mul_sub_one hM
    _ ≤ L * M := Nat.mul_le_mul_left L (Nat.sub_le M 1)

/-- Strict upper bound `< L * M` whenever `0 < L` and `0 < M`. -/
theorem binaryPhaseSum_lt {L M a b : ℕ} (hL : 0 < L) (hM : 0 < M) :
    binaryPhaseSum L M a b < L * M := by
  have h1 : binaryPhaseSum L M a b ≤ L * (M - 1) := binaryPhaseSum_le_mul_sub_one hM
  have h2 : M - 1 < M := Nat.sub_lt hM (by decide)
  have h3 : L * (M - 1) < L * M := Nat.mul_lt_mul_of_pos_left h2 hL
  exact lt_of_le_of_lt h1 h3

/-- Combined binary phase lemma (weak bound `≤ L * M`, valid for all `L ≥ 0`). -/
theorem binaryPhaseSum_spec {L M a b : ℕ} (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] ∧ binaryPhaseSum L M a b ≤ L * M :=
  ⟨binaryPhaseSum_modEq ha, binaryPhaseSum_le hM⟩

/-- Combined binary phase lemma (strict bound `< L * M`, for `0 < L`). -/
theorem binaryPhaseSum_spec_strict {L M a b : ℕ} (hL : 0 < L) (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] ∧ binaryPhaseSum L M a b < L * M :=
  ⟨binaryPhaseSum_modEq ha, binaryPhaseSum_lt hL hM⟩

/-- Combined binary phase lemma in recursive least-significant-digit form. -/
theorem binaryPhaseRec_spec {L M a b : ℕ} (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseRec L M a b ≡ a * b [MOD M] ∧ binaryPhaseRec L M a b ≤ L * M := by
  rw [← binaryPhaseSum_eq_rec]
  exact binaryPhaseSum_spec hM ha

/-- Equality in `ZMod M` induced by the binary phase congruence. -/
theorem binaryPhaseSum_natCast_zmod {L M a b : ℕ} (ha : a < 2 ^ L) :
    (binaryPhaseSum L M a b : ZMod M) = (a : ZMod M) * (b : ZMod M) := by
  have hmod : binaryPhaseSum L M a b ≡ a * b [MOD M] := binaryPhaseSum_modEq ha
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ M).2 hmod

/-- The binary phase sum evaluates to the same `ZMod.stdAddChar` phase as `a * b`. -/
theorem stdAddChar_binaryPhaseSum {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    ZMod.stdAddChar (N := M) (binaryPhaseSum L M a b : ZMod M) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [binaryPhaseSum_natCast_zmod ha]

private lemma addChar_map_sum_range {A R : Type*} [AddCommMonoid A] [CommMonoid R]
    (ψ : AddChar A R) (n : ℕ) (f : ℕ → A) :
    ψ (∑ t ∈ Finset.range n, f t) = ∏ t ∈ Finset.range n, ψ (f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, AddChar.map_add_eq_mul, ih]

/-- Product-of-characters form of the binary phase decomposition on `ZMod M`. -/
theorem prod_stdAddChar_binaryPhase {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    (∏ t ∈ Finset.range L,
        ZMod.stdAddChar (N := M) ((bit a t * ((2 ^ t * b) % M) : ℕ) : ZMod M)) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [← addChar_map_sum_range]
  have hcast :
      (∑ t ∈ Finset.range L, ((bit a t * ((2 ^ t * b) % M) : ℕ) : ZMod M)) =
        (binaryPhaseSum L M a b : ZMod M) := by
    simp [binaryPhaseSum]
  rw [hcast, stdAddChar_binaryPhaseSum ha]

/-- Bit-exponentiated product form of the binary phase decomposition on `ZMod M`. -/
theorem prod_stdAddChar_pow_bit {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    (∏ t ∈ Finset.range L,
        (ZMod.stdAddChar (N := M) (((2 ^ t * b) % M : ℕ) : ZMod M)) ^ (bit a t)) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [← prod_stdAddChar_binaryPhase ha]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]

end BinaryPhase
