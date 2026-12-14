import Network

/-!
Elementary finite signed-grid encoding bounding the bit cost of an integer sum.
An integer `x` with `|x| ≤ N * 2^p` is shifted by `2^(p + Nat.clog 2 N + 1)`
into `Fin (2^(p + Nat.clog 2 N + 2))` and recovered exactly by `unpack`.
-/

namespace Message

/-- Offset shifting signed values in `[-N * 2^p, N * 2^p]` into the non-negative range. -/
def offset (N p : ℕ) : ℕ :=
  2 ^ (p + Nat.clog 2 N + 1)

/-- Encode an integer into `p + Nat.clog 2 N + 2` bits via offset and modular reduction. -/
def pack (N p : ℕ) (x : ℤ) : Fin (2 ^ (p + Nat.clog 2 N + 2)) :=
  ⟨(x + (offset N p : ℤ)).toNat % 2 ^ (p + Nat.clog 2 N + 2),
    Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩

/-- Decode a packed `p + Nat.clog 2 N + 2`-bit codeword back to `ℤ`. -/
def unpack (N p : ℕ) (x : Fin (2 ^ (p + Nat.clog 2 N + 2))) : ℤ :=
  (x.val : ℤ) - (offset N p : ℤ)

theorem unpack_small {N p : ℕ} (x : ℤ) (hx : |x| ≤ (N : ℤ) * 2 ^ p) :
    unpack N p (pack N p x) = x := by
  have hN : (N : ℤ) ≤ (2 : ℤ) ^ Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have hpow : (N : ℤ) * (2 : ℤ) ^ p ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    calc
      (N : ℤ) * (2 : ℤ) ^ p ≤ (2 : ℤ) ^ Nat.clog 2 N * (2 : ℤ) ^ p :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (2 : ℤ) ^ (p + Nat.clog 2 N) := by
        rw [mul_comm, pow_add]
  have habs : |x| ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) := hx.trans hpow
  have hle : -(2 : ℤ) ^ (p + Nat.clog 2 N) ≤ x ∧ x ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) :=
    abs_le.mp habs
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (p + Nat.clog 2 N) := by positivity
  have hoff : (offset N p : ℤ) = 2 * (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    unfold offset
    push_cast
    rw [pow_succ, mul_comm]
  have hbound : ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ) = 4 * (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    push_cast
    rw [show p + Nat.clog 2 N + 2 = (p + Nat.clog 2 N) + 2 by omega, pow_add]
    ring
  have hnn : 0 ≤ x + (offset N p : ℤ) := by linarith
  have hlt_int : x + (offset N p : ℤ) < ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ) := by
    linarith
  have hlt : (x + (offset N p : ℤ)).toNat < 2 ^ (p + Nat.clog 2 N + 2) := by
    exact_mod_cast (by rwa [Int.toNat_of_nonneg hnn] :
      ((x + (offset N p : ℤ)).toNat : ℤ) < ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ))
  unfold unpack pack
  simp only [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  ring

theorem unpack_sum {N p : ℕ} (s : Finset (Fin N)) (f : Fin N → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ (2 : ℤ) ^ p) :
    unpack N p (pack N p (∑ i ∈ s, f i)) = ∑ i ∈ s, f i := by
  apply unpack_small
  have hcard : (s.card : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin N))
  calc
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, (2 : ℤ) ^ p := Finset.sum_le_sum hf
    _ = (s.card : ℤ) * (2 : ℤ) ^ p := by
      simp [Finset.sum_const]
    _ ≤ (N : ℤ) * (2 : ℤ) ^ p :=
      mul_le_mul_of_nonneg_right hcard (by positivity)

end Message
