import Mathlib.Analysis.Fourier.ZMod

/-!
Elementary combinatorial overlap lemma for a DISJ embedding into Match3 mod `2 * N`.

For `N ≥ 3`, every token value lies in `{1} ∪ [2, (N+1)/2] ∪ {2*N - 1 - t | t ∈ [2, (N+1)/2]}`.
At a target position with value `1`, a pair `(j, k)` (possibly with `j = k`) satisfies
`(1 + x j + x k) % (2 * N) = 0` if and only if some tag `t ∈ [2, (N+1)/2]` occurs together
with its complement `2 * N - 1 - t`. In particular, repeated indices (`j = k`) and the
sentinel `1` produce no spurious matches.
-/

namespace Overlap

/-- The tag interval `[2, (N + 1) / 2]`. -/
def InRange (N t : ℕ) : Prop :=
  2 ≤ t ∧ t ≤ (N + 1) / 2

/-- Admissible token values for modulus `M = 2 * N`: the sentinel `1`, a low tag `t`,
or its complementary high tag `2 * N - 1 - t` for `t ∈ [2, (N + 1) / 2]`. -/
def Valid (N v : ℕ) : Prop :=
  v = 1 ∨ (∃ t, InRange N t ∧ v = t) ∨ (∃ t, InRange N t ∧ v = 2 * N - 1 - t)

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

/-- Every admissible value lies in `[1, 2 * N - 3]`. -/
theorem valid_bounds {N v : ℕ} (hN : 3 ≤ N) (hv : Valid N v) :
    1 ≤ v ∧ v ≤ 2 * N - 3 := by
  rcases hv with rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩ <;> omega

/-- Low tags and high tags are strictly separated, hence disjoint. -/
theorem low_lt_high {N t₁ t₂ : ℕ} (h₁ : InRange N t₁) (h₂ : InRange N t₂) :
    t₁ < 2 * N - 1 - t₂ := by
  rcases h₁ with ⟨_, _⟩
  rcases h₂ with ⟨_, _⟩
  omega

/-- Exact pair classification: for valid `a, b`, `(1 + a + b) % (2 * N) = 0` iff
`{a, b} = {t, 2 * N - 1 - t}` for some `t ∈ [2, (N + 1) / 2]`. -/
theorem pair_sum_mod_eq_zero_iff {N a b : ℕ} (hN : 3 ≤ N) (ha : Valid N a) (hb : Valid N b) :
    (1 + a + b) % (2 * N) = 0 ↔
      ∃ t, InRange N t ∧ ((a = t ∧ b = 2 * N - 1 - t) ∨ (a = 2 * N - 1 - t ∧ b = t)) := by
  have ⟨ha1, ha2⟩ := valid_bounds hN ha
  have ⟨hb1, hb2⟩ := valid_bounds hN hb
  rw [mod_eq_zero_iff_eq (by omega) (by omega)]
  constructor
  · intro hsum
    rcases ha with ha0 | ⟨t₁, ⟨h1a, h1b⟩, ha0⟩ | ⟨t₁, ⟨h1a, h1b⟩, ha0⟩ <;>
    rcases hb with hb0 | ⟨t₂, ⟨h2a, h2b⟩, hb0⟩ | ⟨t₂, ⟨h2a, h2b⟩, hb0⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨t₁, ⟨h1a, h1b⟩, Or.inl ⟨ha0, by omega⟩⟩
    · omega
    · exact ⟨t₁, ⟨h1a, h1b⟩, Or.inr ⟨ha0, by omega⟩⟩
    · omega
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega

/-- No valid value matches itself (ruling out spurious matches from repeated indices). -/
theorem pair_sum_self_ne_zero {N a : ℕ} (hN : 3 ≤ N) (ha : Valid N a) :
    (1 + a + a) % (2 * N) ≠ 0 := by
  intro h
  rcases (pair_sum_mod_eq_zero_iff hN ha ha).mp h with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hlt := low_lt_high ht ht
    omega
  · have hlt := low_lt_high ht ht
    omega

/-- Main combinatorial equivalence: there exists a pair `j, k : Fin N` (possibly equal)
with `(1 + x j + x k) % (2 * N) = 0` iff some `t ∈ [2, (N + 1) / 2]` has both `t`
and `2 * N - 1 - t` occurring in `x`. -/
theorem exists_pair_mod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) :
    (∃ j k : Fin N, (1 + x j + x k) % (2 * N) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  constructor
  · rintro ⟨j, k, hjk⟩
    rcases (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mp hjk with
      ⟨t, ht, ⟨hj, hk⟩ | ⟨hj, hk⟩⟩
    · exact ⟨t, ht, ⟨j, hj⟩, ⟨k, hk⟩⟩
    · exact ⟨t, ht, ⟨k, hk⟩, ⟨j, hj⟩⟩
  · rintro ⟨t, ht, ⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨j, k, (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mpr ?_⟩
    exact ⟨t, ht, Or.inl ⟨hj, hk⟩⟩

/-- Target-position form: assuming `x i = 1`, `(x i + x j + x k) % (2 * N) = 0`
characterizes overlap of low and complementary high tags. -/
theorem exists_target_mod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i : Fin N) (hi : x i = 1) :
    (∃ j k : Fin N, (x i + x j + x k) % (2 * N) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  simpa only [hi] using exists_pair_mod_eq_zero_iff hN x hx

/-- `ZMod (2 * N)` form for direct use with `Match3`. -/
theorem exists_target_zmod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i : Fin N) (hi : x i = 1) :
    (∃ j k : Fin N,
        (x i : ZMod (2 * N)) + (x j : ZMod (2 * N)) + (x k : ZMod (2 * N)) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  rw [← exists_target_mod_eq_zero_iff hN x hx i hi]
  constructor <;> rintro ⟨j, k, h⟩ <;> refine ⟨j, k, ?_⟩
  · have hcast : ((x i + x j + x k : ℕ) : ZMod (2 * N)) = 0 := by
      push_cast
      exact h
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  · have hcast : ((x i + x j + x k : ℕ) : ZMod (2 * N)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
    simpa [Nat.cast_add] using hcast

/-- Any matching pair `(j, k)` at a target position `i` with `x i = 1` automatically
has pairwise distinct indices `j ≠ k`, `j ≠ i`, and `k ≠ i`. -/
theorem match_indices_ne {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i j k : Fin N) (hi : x i = 1)
    (h : (x i + x j + x k) % (2 * N) = 0) :
    j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  rw [hi] at h
  rcases (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mp h with
    ⟨t, ht, ⟨hj, hk⟩ | ⟨hj, hk⟩⟩
  · have hlt := low_lt_high ht ht
    rcases ht with ⟨_, _⟩
    refine ⟨fun heq => by rw [heq] at hj; omega,
            fun heq => by rw [heq, hi] at hj; omega,
            fun heq => by rw [heq, hi] at hk; omega⟩
  · have hlt := low_lt_high ht ht
    rcases ht with ⟨_, _⟩
    refine ⟨fun heq => by rw [heq] at hj; omega,
            fun heq => by rw [heq, hi] at hj; omega,
            fun heq => by rw [heq, hi] at hk; omega⟩

end Overlap
