import Overlap

/-!
Reduction from length-`k` bitstring intersection (DISJ) to Match3 modulo `2 * N`
at target index `0`, where `k = (N - 1) / 2`.

Positions `0..half N` depend only on `a` (index `0` is the target sentinel `1`,
and indices `1..half N` encode `a` with low tags `t = i + 2` or padding `1`).
Positions `half N + 1..N - 1` depend only on `b` (indices `half N + 1..2 * half N`
encode `b` with complementary high tags `2 * N - 1 - (i + 2)` or padding `1`,
and any leftover slot when `N` is even has padding `1`).
-/

namespace Encoding

/-- Number of bitstring positions encoded on each side for sequence length `N`. -/
def half (N : ℕ) := (N - 1) / 2

/-- Left-half encoding (target `1` at `0`, low tags `i + 2` for `a i = true`, else `1`). -/
def left (N : ℕ) (a : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if h : 0 < j.val ∧ j.val - 1 < half N then
    if a ⟨j.val - 1, h.2⟩ then j.val + 1 else 1
  else
    1

/-- Right-half encoding (high tags `2 * N - 1 - (i + 2)` for `b i = true`, else `1`). -/
def right (N : ℕ) (b : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if h : half N < j.val ∧ j.val - (half N + 1) < half N then
    if b ⟨j.val - (half N + 1), h.2⟩ then 2 * N - 1 - (j.val - (half N + 1) + 2) else 1
  else
    1

/-- Combined Match3 instance formed from left bitstring `a` and right bitstring `b`. -/
def encode (N : ℕ) (a b : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if j.val ≤ half N then left N a j else right N b j

/-- Target index `0` always carries sentinel value `1`. -/
theorem target {N : ℕ} [NeZero N] (a b : Fin (half N) → Bool) :
    encode N a b 0 = 1 := by
  simp [encode, left]

/-- Every encoded entry is an admissible `Overlap.Valid` token value. -/
theorem encode_valid {N : ℕ} (hN : 3 ≤ N) (a b : Fin (half N) → Bool) (j : Fin N) :
    Overlap.Valid N (encode N a b j) := by
  unfold encode
  split_ifs with hj
  · unfold left
    split_ifs with h1 h2
    · exact Or.inr (Or.inl ⟨j.val + 1, ⟨by omega, by unfold half at h1; omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
  · unfold right
    split_ifs with h1 h2
    · exact Or.inr (Or.inr ⟨j.val - (half N + 1) + 2,
        ⟨by omega, by unfold half at h1 ⊢; omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- Reduction correctness: `encode N a b` has a Match3 match at target index `0`
modulo `2 * N` iff `a` and `b` share a `true` coordinate. -/
theorem correct {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a b : Fin (half N) → Bool) :
    (∃ j k : Fin N,
      (encode N a b 0 : ZMod (2 * N)) +
      (encode N a b j : ZMod (2 * N)) +
      (encode N a b k : ZMod (2 * N)) = 0) ↔
    ∃ i, a i = true ∧ b i = true := by
  rw [Overlap.exists_target_zmod_eq_zero_iff hN (encode N a b) (encode_valid hN a b) 0 (target a b)]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    have hi : t - 2 < half N := by
      unfold half
      omega
    refine ⟨⟨t - 2, hi⟩, ?_, ?_⟩
    · unfold encode at hj
      split_ifs at hj with hle
      · unfold left at hj
        split_ifs at hj with h1 h2
        · have heq : (⟨j.val - 1, h1.2⟩ : Fin (half N)) = ⟨t - 2, hi⟩ := by
            apply Fin.ext
            dsimp
            omega
          rwa [← heq]
        · omega
        · omega
      · unfold right at hj
        split_ifs at hj with h1 h2
        · unfold half at h1 hj
          omega
        · omega
        · omega
    · unfold encode at hk
      split_ifs at hk with hle
      · unfold left at hk
        split_ifs at hk with h1 h2
        · unfold half at h1
          omega
        · omega
        · omega
      · unfold right at hk
        split_ifs at hk with h1 h2
        · have heq : (⟨k.val - (half N + 1), h1.2⟩ : Fin (half N)) = ⟨t - 2, hi⟩ := by
            apply Fin.ext
            dsimp
            unfold half at h1 hk ⊢
            omega
          rwa [← heq]
        · omega
        · omega
  · rintro ⟨i, ha, hb⟩
    have hi := i.isLt
    have hj_lt : i.val + 1 < N := by
      unfold half at hi
      omega
    have hk_lt : half N + 1 + i.val < N := by
      unfold half at hi ⊢
      omega
    refine ⟨i.val + 2, ⟨by omega, by unfold half at hi; omega⟩,
      ⟨⟨i.val + 1, hj_lt⟩, ?_⟩, ⟨⟨half N + 1 + i.val, hk_lt⟩, ?_⟩⟩
    · have hle : i.val + 1 ≤ half N := by omega
      have hcond : 0 < i.val + 1 ∧ i.val + 1 - 1 < half N := by omega
      simp [encode, left, hle, hcond, ha]
    · have hgt : ¬ (half N + 1 + i.val ≤ half N) := by omega
      have hcond : half N < half N + 1 + i.val ∧ half N + 1 + i.val - (half N + 1) < half N := by
        omega
      have hsub : half N + 1 + i.val - (half N + 1) = i.val := by omega
      simp [encode, right, hgt, hcond, hsub, hb]

end Encoding
