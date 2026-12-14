import Transcript

/-!
Finite Match3 modulo `N ^ 4` embedding with a public target and a `w`-slot public gap
between `k` Alice positions and `k` Bob positions (`2 * k + w + 1 ≤ N`, `4 ≤ N`).

Layout of indices `j : Fin N`:
- `j = 0`: public target sentinel `1`.
- `1 ≤ j ≤ k`: Alice's `k` bit positions (`i + 2` if `a i = true`, else `1`).
- `k < j ≤ k + w`: `w` public gap fillers (`1`).
- `k + w < j ≤ 2 * k + w`: Bob's `k` bit positions (`N ^ 4 - 1 - (i + 2)` if `b i = true`, else `1`).
- `2 * k + w < j < N`: public trailing fillers (`1`).

Main properties proved here:
1. Target `0` has fixed public token `1`, and every gap position `k < j ≤ k + w` has fixed public token `1`.
2. Target Match3 modulo `N ^ 4` detects `Transcript.intersects a b` both for strict Match3
   (pairwise distinct indices) and for reuse Match3 (repeated indices allowed), as well as any
   predicate sandwiched between them.
3. Every sender pair `(j, l)` in the pair-window `|j - l| ≤ w` depends on at most one party,
   with an explicit disjoint partition `windowPairs N w = alicePairs N w k ∪ bobPairs N w k`.
4. Explicit cardinality bounds `#(windowPairs N w) ≤ N * (2 * w + 1)` and `#(windowPairs N w) ≤ N * N`.
-/

namespace Triadic.Embedding

/-- Modulus `N ^ 4` for the finite Match3 instance. -/
abbrev modulus (N : ℕ) : ℕ := N ^ 4

/-- Token alphabet `ZMod (N ^ 4)`. -/
abbrev Token (N : ℕ) := ZMod (modulus N)

/-- Default half-size `k = ⌊(N - w - 1) / 2⌋` leaving a public target and `w` public gap fillers. -/
def halfGap (N w : ℕ) : ℕ := (N - w - 1) / 2

theorem two_mul_halfGap_add_le {N w : ℕ} (hw : w + 1 ≤ N) :
    2 * halfGap N w + w + 1 ≤ N := by
  unfold halfGap
  omega

theorem sub_le_two_mul_halfGap_add_one (N w : ℕ) :
    N - w - 1 ≤ 2 * halfGap N w + 1 := by
  unfold halfGap
  omega

theorem le_add_two_mul_halfGap (N w : ℕ) :
    N ≤ w + 2 + 2 * halfGap N w := by
  unfold halfGap
  omega

/-- Left-party view of position `j` (exact on `j.val ≤ k + w`):
target `1` at `0`, low tags `i + 2` for `a i = true` on `1..k`, and public filler `1` elsewhere. -/
def leftNat {N : ℕ} (k : ℕ) (a : Fin k → Bool) (j : Fin N) : ℕ :=
  if h : 0 < j.val ∧ j.val - 1 < k then
    if a ⟨j.val - 1, h.2⟩ then j.val + 1 else 1
  else
    1

/-- Right-party view of position `j` (exact on `k < j.val`):
public filler `1` on `k + 1 .. k + w` and `> 2 * k + w`,
and complementary high tags `N ^ 4 - 1 - (i + 2)` for `b i = true` on `k + w + 1 .. 2 * k + w`. -/
def rightNat (N w k : ℕ) (b : Fin k → Bool) (j : Fin N) : ℕ :=
  if h : k + w < j.val ∧ j.val - (k + w + 1) < k then
    if b ⟨j.val - (k + w + 1), h.2⟩ then N ^ 4 - 1 - (j.val - (k + w + 1) + 2) else 1
  else
    1

/-- Combined natural-number encoding of `(a, b)` into length `N` with a `w`-slot public gap. -/
def encodeNat (N w k : ℕ) (a b : Fin k → Bool) (j : Fin N) : ℕ :=
  if j.val ≤ k + w then leftNat k a j else rightNat N w k b j

/-- Left-party token view in `ZMod (N ^ 4)`. -/
def leftTok (N k : ℕ) (a : Fin k → Bool) (j : Fin N) : Token N :=
  (leftNat k a j : Token N)

/-- Right-party token view in `ZMod (N ^ 4)`. -/
def rightTok (N w k : ℕ) (b : Fin k → Bool) (j : Fin N) : Token N :=
  (rightNat N w k b j : Token N)

/-- Combined token encoding in `ZMod (N ^ 4)`. -/
def encode (N w k : ℕ) (a b : Fin k → Bool) (j : Fin N) : Token N :=
  (encodeNat N w k a b j : Token N)

theorem encodeNat_target {N w k : ℕ} [NeZero N] (a b : Fin k → Bool) :
    encodeNat N w k a b 0 = 1 := by
  simp [encodeNat, leftNat]

theorem encode_target {N w k : ℕ} [NeZero N] (a b : Fin k → Bool) :
    encode N w k a b 0 = 1 := by
  simp [encode, encodeNat_target]

theorem encodeNat_gap {N w k : ℕ} (a b : Fin k → Bool) (j : Fin N)
    (hlo : k < j.val) (hhi : j.val ≤ k + w) :
    encodeNat N w k a b j = 1 := by
  have hnot : ¬ (0 < j.val ∧ j.val - 1 < k) := by omega
  simp [encodeNat, leftNat, hhi, hnot]

theorem encode_gap {N w k : ℕ} (a b : Fin k → Bool) (j : Fin N)
    (hlo : k < j.val) (hhi : j.val ≤ k + w) :
    encode N w k a b j = 1 := by
  simp [encode, encodeNat_gap a b j hlo hhi]

theorem encodeNat_eq_leftNat {N w k : ℕ} (a b : Fin k → Bool) (j : Fin N)
    (hj : j.val ≤ k + w) :
    encodeNat N w k a b j = leftNat k a j := by
  simp [encodeNat, hj]

theorem encodeNat_eq_rightNat {N w k : ℕ} (a b : Fin k → Bool) (j : Fin N)
    (hj : k < j.val) :
    encodeNat N w k a b j = rightNat N w k b j := by
  unfold encodeNat
  split_ifs with hle
  · have h1 : ¬ (0 < j.val ∧ j.val - 1 < k) := by omega
    have h2 : ¬ (k + w < j.val ∧ j.val - (k + w + 1) < k) := by omega
    simp [leftNat, rightNat, h1, h2]
  · rfl

theorem encode_eq_leftTok {N w k : ℕ} (a b : Fin k → Bool) (j : Fin N)
    (hj : j.val ≤ k + w) :
    encode N w k a b j = leftTok N k a j := by
  simp [encode, leftTok, encodeNat_eq_leftNat a b j hj]

theorem encode_eq_rightTok {N w k : ℕ} (a b : Fin k → Bool) (j : Fin N)
    (hj : k < j.val) :
    encode N w k a b j = rightTok N w k b j := by
  simp [encode, rightTok, encodeNat_eq_rightNat a b j hj]

/-! ### Pair-window geometry and one-party locality -/

/-- Sender-pair window condition `|j - l| ≤ w`. -/
def inWindow {N : ℕ} (w : ℕ) (j l : Fin N) : Prop :=
  Int.natAbs ((j.val : ℤ) - (l.val : ℤ)) ≤ w

instance {N : ℕ} (w : ℕ) (j l : Fin N) : Decidable (inWindow w j l) :=
  inferInstanceAs (Decidable (Int.natAbs ((j.val : ℤ) - (l.val : ℤ)) ≤ w))

theorem inWindow_iff {N w : ℕ} {j l : Fin N} :
    inWindow w j l ↔ j.val ≤ l.val + w ∧ l.val ≤ j.val + w := by
  unfold inWindow
  omega

/-- All sender pairs `(j, l)` within window distance `|j - l| ≤ w`. -/
def windowPairs (N w : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun q => inWindow w q.1 q.2)

theorem mem_windowPairs {N w : ℕ} {q : Fin N × Fin N} :
    q ∈ windowPairs N w ↔ inWindow w q.1 q.2 := by
  simp [windowPairs]

/-- Partition predicate assigning every pair with both endpoints `≤ k + w` to Alice. -/
def isAlicePair {N : ℕ} (k w : ℕ) (q : Fin N × Fin N) : Prop :=
  q.1.val ≤ k + w ∧ q.2.val ≤ k + w

instance {N : ℕ} (k w : ℕ) (q : Fin N × Fin N) : Decidable (isAlicePair k w q) :=
  inferInstanceAs (Decidable (q.1.val ≤ k + w ∧ q.2.val ≤ k + w))

/-- Window pairs depending only on Alice (`a`). -/
def alicePairs (N w k : ℕ) : Finset (Fin N × Fin N) :=
  (windowPairs N w).filter (isAlicePair k w)

/-- Complementary window pairs depending only on Bob (`b`). -/
def bobPairs (N w k : ℕ) : Finset (Fin N × Fin N) :=
  (windowPairs N w).filter (fun q => ¬ isAlicePair k w q)

theorem alicePairs_subset (N w k : ℕ) : alicePairs N w k ⊆ windowPairs N w :=
  Finset.filter_subset _ _

theorem bobPairs_subset (N w k : ℕ) : bobPairs N w k ⊆ windowPairs N w :=
  Finset.filter_subset _ _

theorem card_alicePairs_le (N w k : ℕ) : (alicePairs N w k).card ≤ (windowPairs N w).card :=
  Finset.card_le_card (alicePairs_subset N w k)

theorem card_bobPairs_le (N w k : ℕ) : (bobPairs N w k).card ≤ (windowPairs N w).card :=
  Finset.card_le_card (bobPairs_subset N w k)

theorem sum_windowPairs_split {N w k : ℕ} (f : Fin N × Fin N → ℤ) :
    ∑ q ∈ windowPairs N w, f q =
      (∑ q ∈ alicePairs N w k, f q) + (∑ q ∈ bobPairs N w k, f q) := by
  unfold alicePairs bobPairs
  exact (Finset.sum_filter_add_sum_filter_not (windowPairs N w) (isAlicePair k w) f).symm

theorem alicePairs_bounds {N w k : ℕ} {q : Fin N × Fin N} (hq : q ∈ alicePairs N w k) :
    q.1.val ≤ k + w ∧ q.2.val ≤ k + w :=
  (Finset.mem_filter.mp hq).2

theorem bobPairs_bounds {N w k : ℕ} {q : Fin N × Fin N} (hq : q ∈ bobPairs N w k) :
    k < q.1.val ∧ k < q.2.val := by
  rcases Finset.mem_filter.mp hq with ⟨hwin, hnot⟩
  have hdist := inWindow_iff.mp (mem_windowPairs.mp hwin)
  unfold isAlicePair at hnot
  omega

theorem alicePairs_encode {N w k : ℕ} (a b : Fin k → Bool) {q : Fin N × Fin N}
    (hq : q ∈ alicePairs N w k) :
    encode N w k a b q.1 = leftTok N k a q.1 ∧ encode N w k a b q.2 = leftTok N k a q.2 := by
  have ⟨h1, h2⟩ := alicePairs_bounds hq
  exact ⟨encode_eq_leftTok a b q.1 h1, encode_eq_leftTok a b q.2 h2⟩

theorem bobPairs_encode {N w k : ℕ} (a b : Fin k → Bool) {q : Fin N × Fin N}
    (hq : q ∈ bobPairs N w k) :
    encode N w k a b q.1 = rightTok N w k b q.1 ∧ encode N w k a b q.2 = rightTok N w k b q.2 := by
  have ⟨h1, h2⟩ := bobPairs_bounds hq
  exact ⟨encode_eq_rightTok a b q.1 h1, encode_eq_rightTok a b q.2 h2⟩

/-- Explicit one-party dependence: every sender pair `(j, l)` with `|j - l| ≤ w`
depends on at most one party (`a` alone or `b` alone). -/
theorem window_pair_at_most_one_party {N w k : ℕ} {j l : Fin N} (hwin : inWindow w j l) :
    (∀ a b₁ b₂ : Fin k → Bool,
        encode N w k a b₁ j = encode N w k a b₂ j ∧
        encode N w k a b₁ l = encode N w k a b₂ l) ∨
    (∀ a₁ a₂ b : Fin k → Bool,
        encode N w k a₁ b j = encode N w k a₂ b j ∧
        encode N w k a₁ b l = encode N w k a₂ b l) := by
  by_cases hA : isAlicePair k w (j, l)
  · left
    intro a b₁ b₂
    have hq : (j, l) ∈ alicePairs N w k :=
      Finset.mem_filter.mpr ⟨mem_windowPairs.mpr hwin, hA⟩
    have h1 := alicePairs_encode a b₁ hq
    have h2 := alicePairs_encode a b₂ hq
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  · right
    intro a₁ a₂ b
    have hq : (j, l) ∈ bobPairs N w k :=
      Finset.mem_filter.mpr ⟨mem_windowPairs.mpr hwin, hA⟩
    have h1 := bobPairs_encode a₁ b hq
    have h2 := bobPairs_encode a₂ b hq
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Crude quadratic upper bound `#(windowPairs N w) ≤ N * N`. -/
theorem card_windowPairs_le_sq (N w : ℕ) :
    (windowPairs N w).card ≤ N * N := by
  calc
    (windowPairs N w).card ≤ (Finset.univ : Finset (Fin N × Fin N)).card :=
      Finset.card_le_univ _
    _ = N * N := by
      simp [Fintype.card_prod, Fintype.card_fin]

/-- Window-radius upper bound `#(windowPairs N w) ≤ N * (2 * w + 1)`. -/
theorem card_windowPairs_le_mul (N w : ℕ) :
    (windowPairs N w).card ≤ N * (2 * w + 1) := by
  let φ : {q : Fin N × Fin N // q ∈ windowPairs N w} → Fin N × Fin (2 * w + 1) :=
    fun ⟨q, hq⟩ =>
      (q.1, ⟨q.2.val + w - q.1.val, by
        have hdist := inWindow_iff.mp (mem_windowPairs.mp hq)
        omega⟩)
  have hinj : Function.Injective φ := by
    rintro ⟨⟨j₁, l₁⟩, h₁⟩ ⟨⟨j₂, l₂⟩, h₂⟩ heq
    have hdist₁ := inWindow_iff.mp (mem_windowPairs.mp h₁)
    have hdist₂ := inWindow_iff.mp (mem_windowPairs.mp h₂)
    dsimp only at hdist₁ hdist₂
    have hj : j₁ = j₂ := congrArg Prod.fst heq
    subst hj
    have hlval : l₁.val + w - j₁.val = l₂.val + w - j₁.val :=
      congrArg (fun p => p.2.val) heq
    have hl : l₁ = l₂ := Fin.ext (by omega)
    subst hl
    rfl
  have hcard := Fintype.card_le_of_injective φ hinj
  simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hcard

/-! ### Match3 modulo `N ^ 4` detection (both strict and reuse) -/

/-- Match3 with index reuse allowed at target `i` modulo `N ^ 4`. -/
def ReuseMatch (N : ℕ) (x : Fin N → Token N) (i : Fin N) : Prop :=
  ∃ j l : Fin N, x i + x j + x l = 0

/-- Strict Match3 (all three indices pairwise distinct) at target `i` modulo `N ^ 4`. -/
def StrictMatch (N : ℕ) (x : Fin N → Token N) (i : Fin N) : Prop :=
  ∃ j l : Fin N, j ≠ i ∧ l ≠ i ∧ j ≠ l ∧ x i + x j + x l = 0

theorem strict_imp_reuse {N : ℕ} {x : Fin N → Token N} {i : Fin N}
    (h : StrictMatch N x i) : ReuseMatch N x i := by
  rcases h with ⟨j, l, _, _, _, hsum⟩
  exact ⟨j, l, hsum⟩

private theorem quartic_ge {N : ℕ} (hN : 4 ≤ N) : 64 * N ≤ N ^ 4 := by
  have h2 : 16 ≤ N * N := by nlinarith
  have h3 : 64 ≤ N * N * N := by nlinarith
  have h4 : N ^ 4 = N * (N * N * N) := by ring
  nlinarith

/-- Tag interval `[2, k + 1]`. -/
def InTag (k t : ℕ) : Prop :=
  2 ≤ t ∧ t ≤ k + 1

/-- Admissible token values: sentinel/filler `1`, low tag `t`, or high tag `N ^ 4 - 1 - t`. -/
def Valid (N k v : ℕ) : Prop :=
  v = 1 ∨ (∃ t, InTag k t ∧ v = t) ∨ (∃ t, InTag k t ∧ v = N ^ 4 - 1 - t)

private theorem valid_bounds {N k v : ℕ} (hN : 4 ≤ N) (hk : k + 1 ≤ N) (hv : Valid N k v) :
    1 ≤ v ∧ v ≤ N ^ 4 - 3 := by
  have hq := quartic_ge hN
  rcases hv with rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩ <;> omega

private theorem pair_sum_mod_eq_zero_iff {N k u v : ℕ} (hN : 4 ≤ N) (hk : k + 1 ≤ N)
    (hu : Valid N k u) (hv : Valid N k v) :
    (1 + u + v) % N ^ 4 = 0 ↔
      ∃ t, InTag k t ∧ ((u = t ∧ v = N ^ 4 - 1 - t) ∨ (u = N ^ 4 - 1 - t ∧ v = t)) := by
  have hq := quartic_ge hN
  have ⟨hu1, hu2⟩ := valid_bounds hN hk hu
  have ⟨hv1, hv2⟩ := valid_bounds hN hk hv
  rw [Overlap.mod_eq_zero_iff_eq (by omega) (by omega)]
  constructor
  · intro hsum
    rcases hu with hu0 | ⟨t₁, ⟨h1a, h1b⟩, hu0⟩ | ⟨t₁, ⟨h1a, h1b⟩, hu0⟩ <;>
    rcases hv with hv0 | ⟨t₂, ⟨h2a, h2b⟩, hv0⟩ | ⟨t₂, ⟨h2a, h2b⟩, hv0⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨t₁, ⟨h1a, h1b⟩, Or.inl ⟨hu0, by omega⟩⟩
    · omega
    · exact ⟨t₁, ⟨h1a, h1b⟩, Or.inr ⟨hu0, by omega⟩⟩
    · omega
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega

theorem encodeNat_valid {N w k : ℕ} (a b : Fin k → Bool) (j : Fin N) :
    Valid N k (encodeNat N w k a b j) := by
  unfold encodeNat
  split_ifs with hj
  · unfold leftNat
    split_ifs with h1 h2
    · exact Or.inr (Or.inl ⟨j.val + 1, ⟨by omega, by omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
  · unfold rightNat
    split_ifs with h1 h2
    · exact Or.inr (Or.inr ⟨j.val - (k + w + 1) + 2, ⟨by omega, by omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl

theorem reuse_imp_intersects {N w k : ℕ} [NeZero N] (hN : 4 ≤ N) (hfit : 2 * k + w + 1 ≤ N)
    (a b : Fin k → Bool) (h : ReuseMatch N (encode N w k a b) 0) :
    Transcript.intersects a b := by
  have hq := quartic_ge hN
  have hk : k + 1 ≤ N := by omega
  rcases h with ⟨j, l, hsum⟩
  have hcast : ((encodeNat N w k a b 0 + encodeNat N w k a b j + encodeNat N w k a b l : ℕ) :
      Token N) = 0 := by
    push_cast
    exact hsum
  have hmod : (1 + encodeNat N w k a b j + encodeNat N w k a b l) % N ^ 4 = 0 := by
    rw [← encodeNat_target (N := N) (w := w) (k := k) a b]
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  rcases (pair_sum_mod_eq_zero_iff hN hk (encodeNat_valid a b j) (encodeNat_valid a b l)).mp hmod
    with ⟨t, ⟨ht1, ht2⟩, hpair⟩
  have hlow : ∀ p : Fin N, encodeNat N w k a b p = t → a ⟨t - 2, by omega⟩ = true := by
    intro p hp
    unfold encodeNat at hp
    split_ifs at hp with hle
    · unfold leftNat at hp
      split_ifs at hp with h1 h2
      · have heq : (⟨p.val - 1, h1.2⟩ : Fin k) = ⟨t - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [← heq]
      · omega
      · omega
    · unfold rightNat at hp
      split_ifs at hp with h1 h2
      · omega
      · omega
      · omega
  have hhigh : ∀ p : Fin N, encodeNat N w k a b p = N ^ 4 - 1 - t → b ⟨t - 2, by omega⟩ = true := by
    intro p hp
    unfold encodeNat at hp
    split_ifs at hp with hle
    · unfold leftNat at hp
      split_ifs at hp with h1 h2
      · omega
      · omega
      · omega
    · unfold rightNat at hp
      split_ifs at hp with h1 h2
      · have heq : (⟨p.val - (k + w + 1), h1.2⟩ : Fin k) = ⟨t - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [← heq]
      · omega
      · omega
  rcases hpair with ⟨hj, hl⟩ | ⟨hj, hl⟩
  · exact ⟨⟨t - 2, by omega⟩, hlow j hj, hhigh l hl⟩
  · exact ⟨⟨t - 2, by omega⟩, hlow l hl, hhigh j hj⟩

theorem intersects_imp_strict {N w k : ℕ} [NeZero N] (hN : 4 ≤ N) (hfit : 2 * k + w + 1 ≤ N)
    (a b : Fin k → Bool) (h : Transcript.intersects a b) :
    StrictMatch N (encode N w k a b) 0 := by
  have hq := quartic_ge hN
  rcases h with ⟨i, ha, hb⟩
  have hi := i.isLt
  let j : Fin N := ⟨i.val + 1, by omega⟩
  let l : Fin N := ⟨k + w + 1 + i.val, by omega⟩
  have hj0 : j ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [j] at this
    omega
  have hl0 : l ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [l] at this
    omega
  have hjl : j ≠ l := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [j, l] at this
    omega
  have hj_val : encodeNat N w k a b j = i.val + 2 := by
    have hle : j.val ≤ k + w := by dsimp [j]; omega
    have hcond : 0 < j.val ∧ j.val - 1 < k := by dsimp [j]; omega
    simp [encodeNat, leftNat, hle, hcond, ha, j]
  have hl_val : encodeNat N w k a b l = N ^ 4 - 1 - (i.val + 2) := by
    have hgt : ¬ l.val ≤ k + w := by dsimp [l]; omega
    have hcond : k + w < l.val ∧ l.val - (k + w + 1) < k := by dsimp [l]; omega
    have hsub : l.val - (k + w + 1) = i.val := by dsimp [l]; omega
    simp [encodeNat, rightNat, hgt, hcond, hsub, hb]
  refine ⟨j, l, hj0, hl0, hjl, ?_⟩
  have hnat : encodeNat N w k a b 0 + encodeNat N w k a b j + encodeNat N w k a b l = N ^ 4 := by
    rw [encodeNat_target, hj_val, hl_val]
    omega
  have hcast : ((encodeNat N w k a b 0 + encodeNat N w k a b j + encodeNat N w k a b l : ℕ) :
      Token N) = 0 := by
    rw [hnat]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  simpa [encode, Nat.cast_add] using hcast

/-- Exact detection for strict Match3 modulo `N ^ 4`. -/
theorem strict_iff_intersects {N w k : ℕ} [NeZero N] (hN : 4 ≤ N) (hfit : 2 * k + w + 1 ≤ N)
    (a b : Fin k → Bool) :
    StrictMatch N (encode N w k a b) 0 ↔ Transcript.intersects a b :=
  ⟨fun h => reuse_imp_intersects hN hfit a b (strict_imp_reuse h),
   intersects_imp_strict hN hfit a b⟩

/-- Exact detection for reuse Match3 modulo `N ^ 4`. -/
theorem reuse_iff_intersects {N w k : ℕ} [NeZero N] (hN : 4 ≤ N) (hfit : 2 * k + w + 1 ≤ N)
    (a b : Fin k → Bool) :
    ReuseMatch N (encode N w k a b) 0 ↔ Transcript.intersects a b :=
  ⟨reuse_imp_intersects hN hfit a b,
   fun h => strict_imp_reuse (intersects_imp_strict hN hfit a b h)⟩

/-- Any predicate sandwiched between `StrictMatch` and `ReuseMatch` at target `0`
detects `Transcript.intersects a b`. -/
theorem between_iff_intersects {N w k : ℕ} [NeZero N] (hN : 4 ≤ N) (hfit : 2 * k + w + 1 ≤ N)
    (P : (Fin N → Token N) → Prop)
    (hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → P x)
    (hreuse : ∀ x : Fin N → Token N, x 0 = 1 → P x → ReuseMatch N x 0)
    (a b : Fin k → Bool) :
    P (encode N w k a b) ↔ Transcript.intersects a b := by
  constructor
  · intro hp
    exact reuse_imp_intersects hN hfit a b (hreuse _ (encode_target a b) hp)
  · intro hi
    exact hstrict _ (encode_target a b) (intersects_imp_strict hN hfit a b hi)

end Triadic.Embedding

#print axioms Triadic.Embedding.window_pair_at_most_one_party
#print axioms Triadic.Embedding.card_windowPairs_le_mul
#print axioms Triadic.Embedding.strict_iff_intersects
#print axioms Triadic.Embedding.reuse_iff_intersects
#print axioms Triadic.Embedding.between_iff_intersects
