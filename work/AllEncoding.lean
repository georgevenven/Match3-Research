import DisjointCounts

/-!
Generalization of `Overlap` and `Encoding` from `M = 2 * N` to arbitrary `M > N` with `N ≥ 5`.

Using `k N := (N - 3) / 2`, index `0` holds the sentinel `1`, indices `1 .. k N` encode `a`
with low tags `i + 2` (or padding `1`), indices `k N + 1 .. 2 * k N` encode `b` with
complementary high tags `M - 1 - (i + 2)` (or padding `1`), and any remaining positions hold
padding `1`.
-/

namespace AllEncoding

open DisjointCounts

/-- Number of bitstring coordinates encoded on each side for sequence length `N`. -/
def k (N : ℕ) := (N - 3) / 2

/-- The low tag interval `[2, k N + 1]`. -/
def InRange (N t : ℕ) : Prop :=
  2 ≤ t ∧ t ≤ k N + 1

/-- Admissible token values for modulus `M`: sentinel `1`, low tag `t`, or complementary
high tag `M - 1 - t` with `t ∈ [2, k N + 1]`. -/
def Valid (N M v : ℕ) : Prop :=
  v = 1 ∨ (∃ t, InRange N t ∧ v = t) ∨ (∃ t, InRange N t ∧ v = M - 1 - t)

/-- A positive integer strictly below `2 * M` is divisible by `M` iff it equals `M`. -/
theorem mod_eq_zero_iff_eq {M s : ℕ} (hpos : 0 < s) (hlt : s < 2 * M) :
    s % M = 0 ↔ s = M := by
  constructor
  · intro hmod
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hdiv⟩
    have hq_ne_zero : q ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hdiv
      omega
    have hq_lt_two : q < 2 := by
      by_contra hge
      have h2 : 2 ≤ q := by omega
      have hmul : M * 2 ≤ M * q := Nat.mul_le_mul_left M h2
      omega
    have hq_eq_one : q = 1 := by omega
    rw [hq_eq_one, mul_one] at hdiv
    exact hdiv
  · intro heq
    rw [heq, Nat.mod_self]

/-- Every admissible value lies in `[1, M - 3]`. -/
theorem valid_bounds {N M v : ℕ} (hN : 5 ≤ N) (hm : N < M) (hv : Valid N M v) :
    1 ≤ v ∧ v ≤ M - 3 := by
  rcases hv with rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩
  · omega
  · unfold k at ht2
    omega
  · unfold k at ht2
    omega

/-- Low tags and high tags are strictly separated, hence disjoint. -/
theorem low_lt_high {N M t₁ t₂ : ℕ} (hN : 5 ≤ N) (hm : N < M)
    (h₁ : InRange N t₁) (h₂ : InRange N t₂) :
    t₁ < M - 1 - t₂ := by
  rcases h₁ with ⟨_, h1b⟩
  rcases h₂ with ⟨_, h2b⟩
  unfold k at h1b h2b
  omega

/-- Exact pair classification: for valid `u, v`, `(1 + u + v) % M = 0` iff
`{u, v} = {t, M - 1 - t}` for some `t ∈ [2, k N + 1]`. -/
theorem pair_sum_mod_eq_zero_iff {N M u v : ℕ} (hN : 5 ≤ N) (hm : N < M)
    (hu : Valid N M u) (hv : Valid N M v) :
    (1 + u + v) % M = 0 ↔
      ∃ t, InRange N t ∧ ((u = t ∧ v = M - 1 - t) ∨ (u = M - 1 - t ∧ v = t)) := by
  have ⟨hu1, hu2⟩ := valid_bounds hN hm hu
  have ⟨hv1, hv2⟩ := valid_bounds hN hm hv
  rw [mod_eq_zero_iff_eq (by omega) (by omega)]
  constructor
  · intro hsum
    rcases hu with hu0 | ⟨t₁, ⟨h1a, h1b⟩, hu0⟩ | ⟨t₁, ⟨h1a, h1b⟩, hu0⟩ <;>
    rcases hv with hv0 | ⟨t₂, ⟨h2a, h2b⟩, hv0⟩ | ⟨t₂, ⟨h2a, h2b⟩, hv0⟩
    · omega
    · unfold k at h2b; omega
    · omega
    · unfold k at h1b; omega
    · unfold k at h1b h2b; omega
    · refine ⟨t₁, ⟨h1a, h1b⟩, Or.inl ⟨hu0, ?_⟩⟩
      unfold k at h1b h2b
      omega
    · omega
    · refine ⟨t₁, ⟨h1a, h1b⟩, Or.inr ⟨hu0, ?_⟩⟩
      unfold k at h1b h2b
      omega
    · unfold k at h1b h2b; omega
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (unfold k at ht2; omega)

/-- `ZMod M` overlap characterization at a target position carrying sentinel `1`. -/
theorem exists_target_zmod_eq_zero_iff {N M : ℕ} (hN : 5 ≤ N) (hm : N < M) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N M (x j)) (i : Fin N) (hi : x i = 1) :
    (∃ j l : Fin N, (x i : ZMod M) + (x j : ZMod M) + (x l : ZMod M) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ l : Fin N, x l = M - 1 - t) := by
  have hmod :
      (∃ j l : Fin N, (x i + x j + x l) % M = 0) ↔
        ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ l : Fin N, x l = M - 1 - t) := by
    rw [hi]
    constructor
    · rintro ⟨j, l, hjl⟩
      rcases (pair_sum_mod_eq_zero_iff hN hm (hx j) (hx l)).mp hjl with
        ⟨t, ht, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩
      · exact ⟨t, ht, ⟨j, hj⟩, ⟨l, hl⟩⟩
      · exact ⟨t, ht, ⟨l, hl⟩, ⟨j, hj⟩⟩
    · rintro ⟨t, ht, ⟨j, hj⟩, ⟨l, hl⟩⟩
      refine ⟨j, l, (pair_sum_mod_eq_zero_iff hN hm (hx j) (hx l)).mpr ?_⟩
      exact ⟨t, ht, Or.inl ⟨hj, hl⟩⟩
  rw [← hmod]
  constructor <;> rintro ⟨j, l, h⟩ <;> refine ⟨j, l, ?_⟩
  · have hcast : ((x i + x j + x l : ℕ) : ZMod M) = 0 := by
      push_cast
      exact h
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  · have hcast : ((x i + x j + x l : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
    simpa [Nat.cast_add] using hcast

/-- Natural-valued left-half encoding: sentinel `1` at `0`, low tags `i + 2` for `a i = true`,
else padding `1`. -/
def leftNat (N : ℕ) (a : Bits (k N)) (j : Fin N) : ℕ :=
  if h : 0 < j.val ∧ j.val - 1 < k N then
    if a ⟨j.val - 1, h.2⟩ then j.val + 1 else 1
  else
    1

/-- Natural-valued right-half encoding: high tags `M - 1 - (i + 2)` for `b i = true`,
else padding `1`. -/
def rightNat (N M : ℕ) (b : Bits (k N)) (j : Fin N) : ℕ :=
  if h : k N < j.val ∧ j.val - (k N + 1) < k N then
    if b ⟨j.val - (k N + 1), h.2⟩ then M - 1 - (j.val - (k N + 1) + 2) else 1
  else
    1

/-- Combined natural-valued encoding. -/
def encode (N M : ℕ) (a b : Bits (k N)) (j : Fin N) : ℕ :=
  if j.val ≤ k N then leftNat N a j else rightNat N M b j

/-- Left-half encoding in `ZMod M`. -/
def left (N M : ℕ) (a : Bits (k N)) (j : Fin N) : ZMod M :=
  (leftNat N a j : ZMod M)

/-- Right-half encoding in `ZMod M`. -/
def right (N M : ℕ) (b : Bits (k N)) (j : Fin N) : ZMod M :=
  (rightNat N M b j : ZMod M)

/-- Combined `ZMod M` instance formed from left bitstring `a` and right bitstring `b`. -/
def xs (N M : ℕ) (a b : Bits (k N)) (j : Fin N) : ZMod M :=
  if j.val ≤ k N then left N M a j else right N M b j

theorem xs_eq_cast (N M : ℕ) (a b : Bits (k N)) (j : Fin N) :
    xs N M a b j = (encode N M a b j : ZMod M) := by
  unfold xs encode left right
  split_ifs <;> rfl

/-- Target index `0` always carries sentinel value `1`. -/
theorem target {N M : ℕ} [NeZero N] [NeZero M] (hN : 5 ≤ N) (hm : N < M) (a b : Bits (k N)) :
    xs N M a b 0 = 1 := by
  have _ := hN
  have _ := hm
  simp [xs, left, leftNat]

/-- Every encoded entry is an admissible `Valid` token value. -/
theorem encode_valid {N M : ℕ} (a b : Bits (k N)) (j : Fin N) :
    Valid N M (encode N M a b j) := by
  unfold encode
  split_ifs with hj
  · unfold leftNat
    split_ifs with h1 h2
    · exact Or.inr (Or.inl ⟨j.val + 1, ⟨by omega, by omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
  · unfold rightNat
    split_ifs with h1 h2
    · exact Or.inr (Or.inr ⟨j.val - (k N + 1) + 2, ⟨by omega, by omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- Reduction correctness: `xs N M a b` has a Match3 match at target index `0` modulo `M`
iff `a` and `b` share a `true` coordinate. -/
theorem correct {N M : ℕ} [NeZero N] [NeZero M] (hN : 5 ≤ N) (hm : N < M) (a b : Bits (k N)) :
    (∃ j l, xs N M a b 0 + xs N M a b j + xs N M a b l = 0) ↔ meets a b := by
  have htargetNat : encode N M a b 0 = 1 := by
    simp [encode, leftNat]
  simp_rw [xs_eq_cast]
  rw [exists_target_zmod_eq_zero_iff hN hm (encode N M a b) (encode_valid a b) 0 htargetNat]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨j, hj⟩, ⟨l, hl⟩⟩
    have hi : t - 2 < k N := by omega
    refine ⟨⟨t - 2, hi⟩, ?_, ?_⟩
    · unfold encode at hj
      split_ifs at hj with hle
      · unfold leftNat at hj
        split_ifs at hj with h1 h2
        · have heq : (⟨j.val - 1, h1.2⟩ : Fin (k N)) = ⟨t - 2, hi⟩ := by
            apply Fin.ext
            dsimp
            omega
          rwa [← heq]
        · omega
        · omega
      · unfold rightNat at hj
        split_ifs at hj with h1 h2
        · have hlt := low_lt_high (t₁ := t) (t₂ := j.val - (k N + 1) + 2)
            hN hm ⟨ht1, ht2⟩ ⟨by omega, by omega⟩
          omega
        · omega
        · omega
    · unfold encode at hl
      split_ifs at hl with hle
      · unfold leftNat at hl
        split_ifs at hl with h1 h2
        · have hlt := low_lt_high (t₁ := l.val + 1) (t₂ := t)
            hN hm ⟨by omega, by omega⟩ ⟨ht1, ht2⟩
          omega
        · unfold k at ht2; omega
        · unfold k at ht2; omega
      · unfold rightNat at hl
        split_ifs at hl with h1 h2
        · have heq : (⟨l.val - (k N + 1), h1.2⟩ : Fin (k N)) = ⟨t - 2, hi⟩ := by
            apply Fin.ext
            dsimp
            unfold k at h1 ht2 hl ⊢
            omega
          rwa [← heq]
        · unfold k at ht2; omega
        · unfold k at ht2; omega
  · rintro ⟨i, ha, hb⟩
    have hi := i.isLt
    have hj_lt : i.val + 1 < N := by
      unfold k at hi
      omega
    have hl_lt : k N + 1 + i.val < N := by
      unfold k at hi ⊢
      omega
    refine ⟨i.val + 2, ⟨by omega, by omega⟩,
      ⟨⟨i.val + 1, hj_lt⟩, ?_⟩, ⟨⟨k N + 1 + i.val, hl_lt⟩, ?_⟩⟩
    · have hle : i.val + 1 ≤ k N := by omega
      have hcond : 0 < i.val + 1 ∧ i.val + 1 - 1 < k N := by omega
      simp [encode, leftNat, hle, hcond, ha]
    · have hgt : ¬ (k N + 1 + i.val ≤ k N) := by omega
      have hcond : k N < k N + 1 + i.val ∧ k N + 1 + i.val - (k N + 1) < k N := by omega
      have hsub : k N + 1 + i.val - (k N + 1) = i.val := by omega
      simp [encode, rightNat, hgt, hcond, hsub, hb]

end AllEncoding
