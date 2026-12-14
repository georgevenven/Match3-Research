import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Elementary Finite Cycle Abstraction for Track A

This file formalizes the three-party finite cycle gadget independently of modular arithmetic,
together with a concrete natural-number tag embedding for downstream composition.

## Main components

1. **Abstract (modulus-independent) layer** (`Label`, `Slot`, `slotLabel`):
   - Labels `A u`, `B u` (`u : Fin (3 * n)`), `T`, and `l` fillers `P r` (`r : Fin l`).
   - Slots: `3 * n` input rows `(i, p)` (`i : Fin n`, `p : Fin 3`), one `target`, and `l` fillers.
   - Party `p ∈ {0, 1, 2}` at bit `i` sends `A (3*i + p)` on `true` and
     `B (3*i + ((p - 1) mod 3))` on `false`.
   - `slotLabel_injective`: all `3 * n + 1 + l` slot labels are pairwise distinct.
   - `hasMixedBucket_iff`, `noMixedBucket_iff_diag`: a mixed bucket (`A u` and `B u` both present)
     exists iff `¬ (X = Y ∧ X = Z)`, so rejection coincides with the three-party diagonal.
   - `existsUnique_mixed_at_nonunanimous`, `card_mixedPartiesAt`, `card_activePartiesAt`:
     each nonunanimous bit has a unique mixed bucket and exactly two active input rows.
   - `card_mixedBuckets_eq_card_nonunanimousBits`, `card_activeSlots_eq_two_mul_mixedBuckets`,
     `card_activeSlots_eq_two_mul_nonunanimousBits`, `card_bucketRows_eq_two_iff`,
     `sum_card_bucketRows`: global and per-bucket count identities.

2. **Concrete numeric tag layer** (`K`, `N`, `M`, `tag`, `numericSlotLabel`, `numericRowLabel`):
   - `K = 40 * n`, `N = 3 * n + 1 + l ≥ 10`, `l ≤ 2`, `M = N ^ 4`.
   - `A u ↦ K + u`, `B u ↦ 3 * K - u`, `T ↦ M - 4 * K`, `P r ↦ 13 * K + r`.
   - `tag_pos`, `tag_lt_M`, `tag_injective`, `numericSlotLabel_injective`,
     `numericRowLabel_injective`.
   - `tag_hit_sum`, `tag_sum_eq_M_iff`, `tag_sum_ne_two_M`, `tag_sum_dvd_M_iff`, and
     the composed three-party diagonal equivalences in `ℕ`.
-/

namespace ArithmeticCycle

/-! ### 1. Parties, Buckets, Labels, and Slots -/

/-- Cyclic predecessor modulo 3: `(p - 1) mod 3`. -/
def prevParty (p : Fin 3) : Fin 3 :=
  ⟨(p.1 + 2) % 3, by omega⟩

/-- Cyclic successor modulo 3: `(p + 1) mod 3`. -/
def nextParty (p : Fin 3) : Fin 3 :=
  ⟨(p.1 + 1) % 3, by omega⟩

theorem prevParty_nextParty (p : Fin 3) : prevParty (nextParty p) = p := by
  apply Fin.ext
  dsimp [prevParty, nextParty]
  omega

theorem nextParty_prevParty (p : Fin 3) : nextParty (prevParty p) = p := by
  apply Fin.ext
  dsimp [prevParty, nextParty]
  omega

theorem prevParty_injective : Function.Injective prevParty := by
  intro p q h
  have := congrArg nextParty h
  simpa [nextParty_prevParty] using this

theorem nextParty_injective : Function.Injective nextParty := by
  intro p q h
  have := congrArg prevParty h
  simpa [prevParty_nextParty] using this

theorem nextParty_ne (p : Fin 3) : nextParty p ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [nextParty] at hv
  omega

theorem prevParty_ne (p : Fin 3) : prevParty p ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [prevParty] at hv
  omega

/-- Bucket index `3 * i + p` in `Fin (3 * n)`. -/
def bucketIdx {n : ℕ} (i : Fin n) (p : Fin 3) : Fin (3 * n) :=
  ⟨3 * i.1 + p.1, by omega⟩

/-- Bit coordinate `u / 3` of a bucket index `u : Fin (3 * n)`. -/
def bucketBit {n : ℕ} (u : Fin (3 * n)) : Fin n :=
  ⟨u.1 / 3, by omega⟩

/-- Party coordinate `u % 3` of a bucket index `u : Fin (3 * n)`. -/
def bucketParty {n : ℕ} (u : Fin (3 * n)) : Fin 3 :=
  ⟨u.1 % 3, by omega⟩

theorem bucketBit_bucketIdx {n : ℕ} (i : Fin n) (p : Fin 3) :
    bucketBit (bucketIdx i p) = i := by
  apply Fin.ext
  dsimp [bucketBit, bucketIdx]
  omega

theorem bucketParty_bucketIdx {n : ℕ} (i : Fin n) (p : Fin 3) :
    bucketParty (bucketIdx i p) = p := by
  apply Fin.ext
  dsimp [bucketParty, bucketIdx]
  omega

theorem bucketIdx_bucketBit_bucketParty {n : ℕ} (u : Fin (3 * n)) :
    bucketIdx (bucketBit u) (bucketParty u) = u := by
  apply Fin.ext
  dsimp [bucketIdx, bucketBit, bucketParty]
  omega

theorem bucketIdx_injective {n : ℕ} :
    Function.Injective (fun ip : Fin n × Fin 3 => bucketIdx ip.1 ip.2) := by
  rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ h
  have hi := congrArg bucketBit h
  have hp := congrArg bucketParty h
  rw [bucketBit_bucketIdx, bucketBit_bucketIdx] at hi
  rw [bucketParty_bucketIdx, bucketParty_bucketIdx] at hp
  exact Prod.ext hi hp

/-- Explicit equivalence between `(Fin n × Fin 3)` and bucket indices `Fin (3 * n)`. -/
def bucketIdxEquiv (n : ℕ) : (Fin n × Fin 3) ≃ Fin (3 * n) where
  toFun ip := bucketIdx ip.1 ip.2
  invFun u := (bucketBit u, bucketParty u)
  left_inv ip := Prod.ext (bucketBit_bucketIdx ip.1 ip.2) (bucketParty_bucketIdx ip.1 ip.2)
  right_inv u := bucketIdx_bucketBit_bucketParty u

/-- Modulus-independent abstract label type: `A u`, `B u` (`u < 3*n`), target `T`, fillers `P r`. -/
inductive Label (n l : ℕ) where
  | A (u : Fin (3 * n))
  | B (u : Fin (3 * n))
  | T
  | P (r : Fin l)
  deriving DecidableEq, Repr

/-- The `3 * n + 1 + l` row slots of an instance. -/
inductive Slot (n l : ℕ) where
  | input (i : Fin n) (p : Fin 3)
  | target
  | filler (r : Fin l)
  deriving DecidableEq, Repr

/-- Total row count `N = 3 * n + 1 + l`. -/
def N (n l : ℕ) : ℕ := 3 * n + 1 + l

/-- Canonical encoding of `Slot n l` into `Fin (N n l)`. -/
def slotToFin (n l : ℕ) : Slot n l → Fin (N n l)
  | .input i p => ⟨3 * i.1 + p.1, by dsimp [N]; omega⟩
  | .target => ⟨3 * n, by dsimp [N]; omega⟩
  | .filler r => ⟨3 * n + 1 + r.1, by dsimp [N]; omega⟩

/-- Canonical decoding of `Fin (N n l)` into `Slot n l`. -/
def finToSlot (n l : ℕ) (k : Fin (N n l)) : Slot n l :=
  if h1 : k.1 < 3 * n then
    .input ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩
  else if h2 : k.1 = 3 * n then
    .target
  else
    .filler ⟨k.1 - (3 * n + 1), by have hk := k.2; dsimp [N] at hk; omega⟩

/-- Explicit equivalence between `Slot n l` and `Fin (N n l)`. -/
def slotEquivFin (n l : ℕ) : Slot n l ≃ Fin (N n l) where
  toFun := slotToFin n l
  invFun := finToSlot n l
  left_inv s := by
    cases s with
    | input i p =>
      have h1 : 3 * i.1 + p.1 < 3 * n := by omega
      simp only [slotToFin, finToSlot, dif_pos h1]
      congr 1 <;> (apply Fin.ext; dsimp; omega)
    | target =>
      simp [slotToFin, finToSlot]
    | filler r =>
      have h1 : ¬ (3 * n + 1 + r.1 < 3 * n) := by omega
      have h2 : 3 * n + 1 + r.1 ≠ 3 * n := by omega
      simp only [slotToFin, finToSlot, dif_neg h1, dif_neg h2]
      congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv k := by
    dsimp [finToSlot]
    split_ifs with h1 h2
    · apply Fin.ext; dsimp [slotToFin]; omega
    · apply Fin.ext; dsimp [slotToFin]; omega
    · apply Fin.ext; dsimp [slotToFin]; omega

instance (n l : ℕ) : Fintype (Slot n l) :=
  Fintype.ofEquiv (Fin (N n l)) (slotEquivFin n l).symm

theorem card_slot (n l : ℕ) : Fintype.card (Slot n l) = N n l := by
  rw [Fintype.card_congr (slotEquivFin n l), Fintype.card_fin]

/-- Input bit owned by party `p ∈ {0, 1, 2}` at coordinate `i`. -/
def partyBit {n : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) : Fin 3 → Bool
  | ⟨0, _⟩ => X i
  | ⟨1, _⟩ => Y i
  | ⟨2, _⟩ => Z i

/-- Owner of a slot (`some p` for input rows, `none` for public/constant target and fillers). -/
def slotOwner {n l : ℕ} : Slot n l → Option (Fin 3)
  | .input _ p => some p
  | .target => none
  | .filler _ => none

/-- Label sent by input row `(i, p)`. -/
def inputLabel {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) (p : Fin 3) : Label n l :=
  if partyBit X Y Z i p then
    .A (bucketIdx i p)
  else
    .B (bucketIdx i (prevParty p))

/-- Label sent by any slot `s : Slot n l`. -/
def slotLabel {n l : ℕ} (X Y Z : Fin n → Bool) : Slot n l → Label n l
  | .input i p => inputLabel X Y Z i p
  | .target => .T
  | .filler r => .P r

theorem slotLabel_indep_X {n l : ℕ} (X Y Z X' : Fin n → Bool) (s : Slot n l)
    (hs : slotOwner s ≠ some ⟨0, by omega⟩) :
    slotLabel (l := l) X Y Z s = slotLabel (l := l) X' Y Z s := by
  cases s with
  | input i p =>
    rcases p with ⟨_ | _ | _ | k, hk⟩
    · exact absurd rfl hs
    · rfl
    · rfl
    · omega
  | target => rfl
  | filler r => rfl

theorem slotLabel_indep_Y {n l : ℕ} (X Y Z Y' : Fin n → Bool) (s : Slot n l)
    (hs : slotOwner s ≠ some ⟨1, by omega⟩) :
    slotLabel (l := l) X Y Z s = slotLabel (l := l) X Y' Z s := by
  cases s with
  | input i p =>
    rcases p with ⟨_ | _ | _ | k, hk⟩
    · rfl
    · exact absurd rfl hs
    · rfl
    · omega
  | target => rfl
  | filler r => rfl

theorem slotLabel_indep_Z {n l : ℕ} (X Y Z Z' : Fin n → Bool) (s : Slot n l)
    (hs : slotOwner s ≠ some ⟨2, by omega⟩) :
    slotLabel (l := l) X Y Z s = slotLabel (l := l) X Y Z' s := by
  cases s with
  | input i p =>
    rcases p with ⟨_ | _ | _ | k, hk⟩
    · rfl
    · rfl
    · exact absurd rfl hs
    · omega
  | target => rfl
  | filler r => rfl

/-! ### 2. Abstract Label Injectivity -/

theorem inputLabel_injective {n l : ℕ} (X Y Z : Fin n → Bool) :
    Function.Injective (fun ip : Fin n × Fin 3 => inputLabel (l := l) X Y Z ip.1 ip.2) := by
  rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ h
  dsimp only at h
  cases hb₁ : partyBit X Y Z i₁ p₁ <;> cases hb₂ : partyBit X Y Z i₂ p₂ <;>
    simp only [inputLabel, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at h
  · injection h with hidx
    have hpair : (i₁, prevParty p₁) = (i₂, prevParty p₂) := bucketIdx_injective hidx
    rcases Prod.mk.inj hpair with ⟨hi, hp⟩
    exact Prod.ext hi (prevParty_injective hp)
  · cases h
  · cases h
  · injection h with hidx
    exact bucketIdx_injective hidx

/-- All `3 * n + 1 + l` slot labels are pairwise distinct for every input triple `(X, Y, Z)`. -/
theorem slotLabel_injective {n l : ℕ} (X Y Z : Fin n → Bool) :
    Function.Injective (slotLabel (l := l) X Y Z) := by
  intro s₁ s₂ h
  cases s₁ with
  | input i₁ p₁ =>
    cases s₂ with
    | input i₂ p₂ =>
      have hp : (i₁, p₁) = (i₂, p₂) := inputLabel_injective (l := l) X Y Z h
      exact congrArg₂ Slot.input (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    | target =>
      cases hb : partyBit X Y Z i₁ p₁ <;> simp [slotLabel, inputLabel, hb] at h
    | filler r₂ =>
      cases hb : partyBit X Y Z i₁ p₁ <;> simp [slotLabel, inputLabel, hb] at h
  | target =>
    cases s₂ with
    | input i₂ p₂ =>
      cases hb : partyBit X Y Z i₂ p₂ <;> simp [slotLabel, inputLabel, hb] at h
    | target => rfl
    | filler r₂ => cases h
  | filler r₁ =>
    cases s₂ with
    | input i₂ p₂ =>
      cases hb : partyBit X Y Z i₂ p₂ <;> simp [slotLabel, inputLabel, hb] at h
    | target => cases h
    | filler r₂ =>
      cases h
      rfl

/-! ### 3. Mixed Buckets and the Three-Party Diagonal -/

/-- A label appears among the emitted slot labels. -/
def HasLabel {n l : ℕ} (X Y Z : Fin n → Bool) (lab : Label n l) : Prop :=
  ∃ s : Slot n l, slotLabel X Y Z s = lab

/-- Bucket `u` is mixed when both `A u` and `B u` appear among the emitted labels. -/
def IsMixed {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) : Prop :=
  HasLabel (l := l) X Y Z (.A u) ∧ HasLabel (l := l) X Y Z (.B u)

/-- Existence of at least one mixed bucket. -/
def HasMixedBucket {n l : ℕ} (X Y Z : Fin n → Bool) : Prop :=
  ∃ u : Fin (3 * n), IsMixed (l := l) X Y Z u

theorem slotLabel_eq_A_iff {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) (u : Fin (3 * n)) :
    slotLabel (l := l) X Y Z s = .A u ↔
      s = .input (bucketBit u) (bucketParty u) ∧
        partyBit X Y Z (bucketBit u) (bucketParty u) = true := by
  constructor
  · intro h
    cases s with
    | input i p =>
      cases hb : partyBit X Y Z i p <;> simp [slotLabel, inputLabel, hb] at h
      subst h
      rw [bucketBit_bucketIdx, bucketParty_bucketIdx]
      exact ⟨rfl, hb⟩
    | target => cases h
    | filler r => cases h
  · rintro ⟨rfl, hb⟩
    simp [slotLabel, inputLabel, hb, bucketIdx_bucketBit_bucketParty]

theorem slotLabel_eq_B_iff {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) (u : Fin (3 * n)) :
    slotLabel (l := l) X Y Z s = .B u ↔
      s = .input (bucketBit u) (nextParty (bucketParty u)) ∧
        partyBit X Y Z (bucketBit u) (nextParty (bucketParty u)) = false := by
  constructor
  · intro h
    cases s with
    | input i p =>
      cases hb : partyBit X Y Z i p <;> simp [slotLabel, inputLabel, hb] at h
      subst h
      rw [bucketBit_bucketIdx, bucketParty_bucketIdx, nextParty_prevParty]
      exact ⟨rfl, hb⟩
    | target => cases h
    | filler r => cases h
  · rintro ⟨rfl, hb⟩
    simp [slotLabel, inputLabel, hb, prevParty_nextParty, bucketIdx_bucketBit_bucketParty]

theorem slotLabel_eq_T_iff {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) :
    slotLabel (l := l) X Y Z s = .T ↔ s = .target := by
  constructor
  · intro h
    cases s with
    | input i p =>
      cases hb : partyBit X Y Z i p <;> simp [slotLabel, inputLabel, hb] at h
    | target => rfl
    | filler r => cases h
  · rintro rfl
    rfl

theorem hasLabel_A_iff {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) :
    HasLabel (l := l) X Y Z (.A u) ↔ partyBit X Y Z (bucketBit u) (bucketParty u) = true := by
  constructor
  · rintro ⟨s, hs⟩
    exact ((slotLabel_eq_A_iff X Y Z s u).mp hs).2
  · intro hb
    exact ⟨.input (bucketBit u) (bucketParty u), (slotLabel_eq_A_iff X Y Z _ u).mpr ⟨rfl, hb⟩⟩

theorem hasLabel_B_iff {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) :
    HasLabel (l := l) X Y Z (.B u) ↔
      partyBit X Y Z (bucketBit u) (nextParty (bucketParty u)) = false := by
  constructor
  · rintro ⟨s, hs⟩
    exact ((slotLabel_eq_B_iff X Y Z s u).mp hs).2
  · intro hb
    exact ⟨.input (bucketBit u) (nextParty (bucketParty u)),
      (slotLabel_eq_B_iff X Y Z _ u).mpr ⟨rfl, hb⟩⟩

theorem isMixed_iff {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) :
    IsMixed (l := l) X Y Z u ↔
      partyBit X Y Z (bucketBit u) (bucketParty u) = true ∧
      partyBit X Y Z (bucketBit u) (nextParty (bucketParty u)) = false := by
  simp only [IsMixed, hasLabel_A_iff, hasLabel_B_iff]

theorem isMixed_bucketIdx_iff {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) (p : Fin 3) :
    IsMixed (l := l) X Y Z (bucketIdx i p) ↔
      partyBit X Y Z i p = true ∧ partyBit X Y Z i (nextParty p) = false := by
  rw [isMixed_iff, bucketBit_bucketIdx, bucketParty_bucketIdx]

theorem not_isMixed_of_unanimous {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n)
    (hun : X i = Y i ∧ X i = Z i) (p : Fin 3) :
    ¬ IsMixed (l := l) X Y Z (bucketIdx i p) := by
  rw [isMixed_bucketIdx_iff]
  rcases p with ⟨_ | _ | _ | k, hk⟩
  · simp [partyBit, nextParty, hun.1]
  · simp [partyBit, nextParty, ← hun.1, hun.2]
  · simp [partyBit, nextParty, hun.2]
  · omega

/-- At every nonunanimous bit `i`, there is a unique mixed bucket `3 * i + p`. -/
theorem existsUnique_mixed_at_nonunanimous {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n)
    (h : ¬ (X i = Y i ∧ X i = Z i)) :
    ∃! p : Fin 3, IsMixed (l := l) X Y Z (bucketIdx i p) := by
  have hall : ∀ q : Fin 3,
      IsMixed (l := l) X Y Z (bucketIdx i q) ↔
        (q = ⟨0, by omega⟩ ∧ X i = true ∧ Y i = false) ∨
        (q = ⟨1, by omega⟩ ∧ Y i = true ∧ Z i = false) ∨
        (q = ⟨2, by omega⟩ ∧ Z i = true ∧ X i = false) := by
    intro q
    rw [isMixed_bucketIdx_iff]
    rcases q with ⟨_ | _ | _ | k, hk⟩
    · simp [partyBit, nextParty]
    · simp [partyBit, nextParty]
    · simp [partyBit, nextParty]
    · omega
  cases hX : X i <;> cases hY : Y i <;> cases hZ : Z i
  · exact absurd (show X i = Y i ∧ X i = Z i by simp [hX, hY, hZ]) h
  · refine ⟨⟨2, by omega⟩, (hall _).mpr (by simp [hX, hY, hZ]), ?_⟩
    intro q hq
    have := (hall q).mp hq
    simp [hX, hY, hZ] at this
    exact this
  · refine ⟨⟨1, by omega⟩, (hall _).mpr (by simp [hX, hY, hZ]), ?_⟩
    intro q hq
    have := (hall q).mp hq
    simp [hX, hY, hZ] at this
    exact this
  · refine ⟨⟨2, by omega⟩, (hall _).mpr (by simp [hX, hY, hZ]), ?_⟩
    intro q hq
    have := (hall q).mp hq
    simp [hX, hY, hZ] at this
    exact this
  · refine ⟨⟨0, by omega⟩, (hall _).mpr (by simp [hX, hY, hZ]), ?_⟩
    intro q hq
    have := (hall q).mp hq
    simp [hX, hY, hZ] at this
    exact this
  · refine ⟨⟨0, by omega⟩, (hall _).mpr (by simp [hX, hY, hZ]), ?_⟩
    intro q hq
    have := (hall q).mp hq
    simp [hX, hY, hZ] at this
    exact this
  · refine ⟨⟨1, by omega⟩, (hall _).mpr (by simp [hX, hY, hZ]), ?_⟩
    intro q hq
    have := (hall q).mp hq
    simp [hX, hY, hZ] at this
    exact this
  · exact absurd (show X i = Y i ∧ X i = Z i by simp [hX, hY, hZ]) h

/-- A mixed bucket exists iff the three input strings are not all equal. -/
theorem hasMixedBucket_iff {n l : ℕ} (X Y Z : Fin n → Bool) :
    HasMixedBucket (l := l) X Y Z ↔ ¬ (X = Y ∧ X = Z) := by
  constructor
  · rintro ⟨u, hu⟩ ⟨rfl, rfl⟩
    have hu' : IsMixed (l := l) X X X (bucketIdx (bucketBit u) (bucketParty u)) := by
      simpa [bucketIdx_bucketBit_bucketParty] using hu
    exact not_isMixed_of_unanimous X X X (bucketBit u) ⟨rfl, rfl⟩ (bucketParty u) hu'
  · intro hneq
    have hex : ∃ i : Fin n, ¬ (X i = Y i ∧ X i = Z i) := by
      by_contra hall
      apply hneq
      constructor
      · funext i
        by_contra hxy
        exact hall ⟨i, fun h => hxy h.1⟩
      · funext i
        by_contra hxz
        exact hall ⟨i, fun h => hxz h.2⟩
    rcases hex with ⟨i, hi⟩
    rcases existsUnique_mixed_at_nonunanimous (l := l) X Y Z i hi with ⟨p, hp, _⟩
    exact ⟨bucketIdx i p, hp⟩

/-- Acceptance (no mixed bucket / rejection of non-diagonal triples) is exactly the three-party diagonal. -/
theorem noMixedBucket_iff_diag {n l : ℕ} (X Y Z : Fin n → Bool) :
    (¬ HasMixedBucket (l := l) X Y Z) ↔ X = Y ∧ X = Z := by
  rw [hasMixedBucket_iff]
  exact Classical.not_not

/-! ### 4. Bucket Membership, Active Rows, and Count Identities -/

/-- Bucket associated to a label (`some u` for `A u` and `B u`, `none` for `T` and `P r`). -/
def labelBucket {n l : ℕ} : Label n l → Option (Fin (3 * n))
  | .A u => some u
  | .B u => some u
  | .T => none
  | .P _ => none

/-- Slots whose emitted label falls in bucket `u`. -/
def bucketRows {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) : Finset (Slot n l) :=
  Finset.univ.filter (fun s => labelBucket (slotLabel X Y Z s) = some u)

/-- A slot is active if its emitted label falls in a mixed bucket. -/
def IsActiveSlot {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) : Prop :=
  ∃ u : Fin (3 * n), IsMixed (l := l) X Y Z u ∧ labelBucket (slotLabel X Y Z s) = some u

instance instDecidableHasLabel {n l : ℕ} (X Y Z : Fin n → Bool) (lab : Label n l) :
    Decidable (HasLabel (l := l) X Y Z lab) := by
  unfold HasLabel
  infer_instance

instance instDecidableIsMixed {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) :
    Decidable (IsMixed (l := l) X Y Z u) :=
  decidable_of_iff' _ (isMixed_iff X Y Z u)

instance instDecidableIsActiveSlot {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) :
    Decidable (IsActiveSlot (l := l) X Y Z s) := by
  unfold IsActiveSlot
  infer_instance

/-- Finset of nonunanimous bit coordinates. -/
def nonunanimousBits {n : ℕ} (X Y Z : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ¬ (X i = Y i ∧ X i = Z i))

/-- Finset of mixed buckets across all coordinates. -/
def mixedBuckets {n l : ℕ} (X Y Z : Fin n → Bool) : Finset (Fin (3 * n)) :=
  Finset.univ.filter (fun u => IsMixed (l := l) X Y Z u)

/-- Finset of mixed party indices at bit `i`. -/
def mixedPartiesAt {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) : Finset (Fin 3) :=
  Finset.univ.filter (fun p => IsMixed (l := l) X Y Z (bucketIdx i p))

/-- Finset of active party indices at bit `i`. -/
def activePartiesAt {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) : Finset (Fin 3) :=
  Finset.univ.filter (fun p => IsActiveSlot (l := l) X Y Z (.input i p))

/-- Finset of all active slots (all input rows participating in mixed buckets). -/
def activeSlots {n l : ℕ} (X Y Z : Fin n → Bool) : Finset (Slot n l) :=
  Finset.univ.filter (fun s => IsActiveSlot (l := l) X Y Z s)

private theorem fin3_univ :
    (Finset.univ : Finset (Fin 3)) = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
  ext p
  rcases p with ⟨_ | _ | _ | k, hk⟩
  · simp
  · simp
  · simp
  · omega

private theorem sum_fin3 (f : Fin 3 → ℕ) :
    ∑ p : Fin 3, f p = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [fin3_univ]
  have h01 : (⟨0, by omega⟩ : Fin 3) ∉ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 3)) := by
    decide
  have h12 : (⟨1, by omega⟩ : Fin 3) ∉ ({⟨2, by omega⟩} : Finset (Fin 3)) := by
    decide
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
  omega

theorem labelBucket_slotLabel_eq_some_iff {n l : ℕ} (X Y Z : Fin n → Bool)
    (s : Slot n l) (u : Fin (3 * n)) :
    labelBucket (slotLabel (l := l) X Y Z s) = some u ↔
      slotLabel (l := l) X Y Z s = .A u ∨ slotLabel (l := l) X Y Z s = .B u := by
  cases h : slotLabel (l := l) X Y Z s <;> simp [labelBucket]

theorem mem_bucketRows_iff {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) (s : Slot n l) :
    s ∈ bucketRows (l := l) X Y Z u ↔
      (s = .input (bucketBit u) (bucketParty u) ∧
        partyBit X Y Z (bucketBit u) (bucketParty u) = true) ∨
      (s = .input (bucketBit u) (nextParty (bucketParty u)) ∧
        partyBit X Y Z (bucketBit u) (nextParty (bucketParty u)) = false) := by
  simp only [bucketRows, Finset.mem_filter, Finset.mem_univ, true_and,
    labelBucket_slotLabel_eq_some_iff, slotLabel_eq_A_iff, slotLabel_eq_B_iff]

theorem bucketRows_eq_pair_of_isMixed {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n))
    (hu : IsMixed (l := l) X Y Z u) :
    bucketRows (l := l) X Y Z u =
      {.input (bucketBit u) (bucketParty u),
       .input (bucketBit u) (nextParty (bucketParty u))} := by
  rcases (isMixed_iff X Y Z u).mp hu with ⟨hA, hB⟩
  ext s
  simp [mem_bucketRows_iff, hA, hB]

theorem card_bucketRows {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) :
    (bucketRows (l := l) X Y Z u).card =
      (if partyBit X Y Z (bucketBit u) (bucketParty u) = true then 1 else 0) +
      (if partyBit X Y Z (bucketBit u) (nextParty (bucketParty u)) = false then 1 else 0) := by
  have hne :
      (Slot.input (l := l) (bucketBit u) (bucketParty u)) ≠
      (Slot.input (l := l) (bucketBit u) (nextParty (bucketParty u))) := by
    intro h
    injection h with _ hp
    exact nextParty_ne (bucketParty u) hp.symm
  cases hA : partyBit X Y Z (bucketBit u) (bucketParty u) <;>
  cases hB : partyBit X Y Z (bucketBit u) (nextParty (bucketParty u))
  · have hset :
        bucketRows (l := l) X Y Z u = {.input (bucketBit u) (nextParty (bucketParty u))} := by
      ext s; simp [mem_bucketRows_iff, hA, hB]
    simp [hset]
  · have hset : bucketRows (l := l) X Y Z u = ∅ := by
      ext s; simp [mem_bucketRows_iff, hA, hB]
    simp [hset]
  · have hset :
        bucketRows (l := l) X Y Z u =
          {.input (bucketBit u) (bucketParty u),
           .input (bucketBit u) (nextParty (bucketParty u))} := by
      ext s; simp [mem_bucketRows_iff, hA, hB]
    rw [hset, Finset.card_pair hne]
    rfl
  · have hset :
        bucketRows (l := l) X Y Z u = {.input (bucketBit u) (bucketParty u)} := by
      ext s; simp [mem_bucketRows_iff, hA, hB]
    simp [hset]

theorem card_bucketRows_le_two {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) :
    (bucketRows (l := l) X Y Z u).card ≤ 2 := by
  rw [card_bucketRows]
  split_ifs <;> omega

/-- A bucket contains two rows iff it is mixed. -/
theorem card_bucketRows_eq_two_iff {n l : ℕ} (X Y Z : Fin n → Bool) (u : Fin (3 * n)) :
    (bucketRows (l := l) X Y Z u).card = 2 ↔ IsMixed (l := l) X Y Z u := by
  rw [card_bucketRows, isMixed_iff]
  split_ifs with hA hB <;> simp_all

theorem isActiveSlot_input_iff {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) (p : Fin 3) :
    IsActiveSlot (l := l) X Y Z (.input i p) ↔
      (partyBit X Y Z i p = true ∧ partyBit X Y Z i (nextParty p) = false) ∨
      (partyBit X Y Z i (prevParty p) = true ∧ partyBit X Y Z i p = false) := by
  unfold IsActiveSlot
  cases hb : partyBit X Y Z i p
  · constructor
    · rintro ⟨u, hu, hbu⟩
      have hlab : labelBucket (slotLabel (l := l) X Y Z (.input i p)) =
          some (bucketIdx i (prevParty p)) := by
        simp [slotLabel, inputLabel, hb, labelBucket]
      rw [hlab] at hbu
      cases hbu
      rw [isMixed_bucketIdx_iff, nextParty_prevParty] at hu
      exact Or.inr (by simpa [hb] using hu)
    · rintro (⟨hT, _⟩ | hF)
      · cases hT
      · refine ⟨bucketIdx i (prevParty p), ?_, ?_⟩
        · rw [isMixed_bucketIdx_iff, nextParty_prevParty]
          simpa [hb] using hF
        · simp [slotLabel, inputLabel, hb, labelBucket]
  · constructor
    · rintro ⟨u, hu, hbu⟩
      have hlab : labelBucket (slotLabel (l := l) X Y Z (.input i p)) =
          some (bucketIdx i p) := by
        simp [slotLabel, inputLabel, hb, labelBucket]
      rw [hlab] at hbu
      cases hbu
      rw [isMixed_bucketIdx_iff] at hu
      exact Or.inl (by simpa [hb] using hu)
    · rintro (hT | ⟨_, hF⟩)
      · refine ⟨bucketIdx i p, ?_, ?_⟩
        · rw [isMixed_bucketIdx_iff]
          simpa [hb] using hT
        · simp [slotLabel, inputLabel, hb, labelBucket]
      · cases hF

theorem not_isActiveSlot_target {n l : ℕ} (X Y Z : Fin n → Bool) :
    ¬ IsActiveSlot (l := l) X Y Z .target := by
  rintro ⟨u, _, h⟩
  simp [slotLabel, labelBucket] at h

theorem not_isActiveSlot_filler {n l : ℕ} (X Y Z : Fin n → Bool) (r : Fin l) :
    ¬ IsActiveSlot (l := l) X Y Z (.filler r) := by
  rintro ⟨u, _, h⟩
  simp [slotLabel, labelBucket] at h

/-- Per-bit mixed bucket count: `0` at unanimous bits, `1` at nonunanimous bits. -/
theorem card_mixedPartiesAt {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) :
    (mixedPartiesAt (l := l) X Y Z i).card = if X i = Y i ∧ X i = Z i then 0 else 1 := by
  rw [mixedPartiesAt, Finset.card_filter, sum_fin3]
  simp only [isMixed_bucketIdx_iff, partyBit, nextParty]
  cases X i <;> cases Y i <;> cases Z i <;> rfl

/-- Per-bit active input row count: `0` at unanimous bits, `2` at nonunanimous bits. -/
theorem card_activePartiesAt {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) :
    (activePartiesAt (l := l) X Y Z i).card = if X i = Y i ∧ X i = Z i then 0 else 2 := by
  rw [activePartiesAt, Finset.card_filter, sum_fin3]
  simp only [isActiveSlot_input_iff, partyBit, nextParty, prevParty]
  cases X i <;> cases Y i <;> cases Z i <;> rfl

theorem card_activePartiesAt_eq_two_mul {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) :
    (activePartiesAt (l := l) X Y Z i).card = 2 * (mixedPartiesAt (l := l) X Y Z i).card := by
  rw [card_activePartiesAt, card_mixedPartiesAt]
  split_ifs <;> rfl

/-- Global mixed bucket count equals the number of nonunanimous bits. -/
theorem card_mixedBuckets_eq_card_nonunanimousBits {n l : ℕ} (X Y Z : Fin n → Bool) :
    (mixedBuckets (l := l) X Y Z).card = (nonunanimousBits X Y Z).card := by
  rw [mixedBuckets, Finset.card_filter]
  rw [← Fintype.sum_equiv (bucketIdxEquiv n)
    (fun ip => if IsMixed (l := l) X Y Z (bucketIdx ip.1 ip.2) then 1 else 0)
    (fun u => if IsMixed (l := l) X Y Z u then 1 else 0)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hstep :
      (∑ i : Fin n, ∑ p : Fin 3, if IsMixed (l := l) X Y Z (bucketIdx i p) then 1 else 0) =
      ∑ i : Fin n, if ¬ (X i = Y i ∧ X i = Z i) then 1 else 0 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.card_filter, ← mixedPartiesAt, card_mixedPartiesAt]
    split_ifs <;> simp_all
  rw [hstep, ← Finset.card_filter, nonunanimousBits]

theorem activeSlots_eq_biUnion_bucketRows {n l : ℕ} (X Y Z : Fin n → Bool) :
    activeSlots (l := l) X Y Z =
      (mixedBuckets (l := l) X Y Z).biUnion (bucketRows (l := l) X Y Z) := by
  ext s
  simp only [activeSlots, IsActiveSlot, mixedBuckets, bucketRows,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]

/-- Global count identity: there are exactly two active input rows per mixed bucket. -/
theorem card_activeSlots_eq_two_mul_mixedBuckets {n l : ℕ} (X Y Z : Fin n → Bool) :
    (activeSlots (l := l) X Y Z).card = 2 * (mixedBuckets (l := l) X Y Z).card := by
  rw [activeSlots_eq_biUnion_bucketRows, Finset.card_biUnion]
  · have hsum :
        (∑ u ∈ mixedBuckets (l := l) X Y Z, (bucketRows (l := l) X Y Z u).card) =
        ∑ _u ∈ mixedBuckets (l := l) X Y Z, 2 := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      exact (card_bucketRows_eq_two_iff X Y Z u).mpr (Finset.mem_filter.mp hu).2
    rw [hsum, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    rw [h1] at h2
    exact hne (Option.some.inj h2)

/-- Global count identity: there are exactly two active input rows per nonunanimous bit. -/
theorem card_activeSlots_eq_two_mul_nonunanimousBits {n l : ℕ} (X Y Z : Fin n → Bool) :
    (activeSlots (l := l) X Y Z).card = 2 * (nonunanimousBits X Y Z).card := by
  rw [card_activeSlots_eq_two_mul_mixedBuckets, card_mixedBuckets_eq_card_nonunanimousBits]

/-- Per-bit bucket occupancy sum: the 3 input rows at bit `i` partition across its 3 buckets. -/
theorem sum_card_bucketRows_at {n l : ℕ} (X Y Z : Fin n → Bool) (i : Fin n) :
    ∑ p : Fin 3, (bucketRows (l := l) X Y Z (bucketIdx i p)).card = 3 := by
  rw [sum_fin3]
  simp only [card_bucketRows, bucketBit_bucketIdx, bucketParty_bucketIdx, partyBit, nextParty]
  cases X i <;> cases Y i <;> cases Z i <;> rfl

/-- Total bucket occupancy sum across all `3 * n` buckets equals `3 * n`. -/
theorem sum_card_bucketRows {n l : ℕ} (X Y Z : Fin n → Bool) :
    ∑ u : Fin (3 * n), (bucketRows (l := l) X Y Z u).card = 3 * n := by
  rw [← Fintype.sum_equiv (bucketIdxEquiv n)
    (fun ip => (bucketRows (l := l) X Y Z (bucketIdx ip.1 ip.2)).card)
    (fun u => (bucketRows (l := l) X Y Z u).card)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp [sum_card_bucketRows_at, mul_comm]

/-! ### 5. Abstract Hit Triples (Modulus-Independent) -/

/-- Three abstract labels form a hit triple iff they are a permutation of `(A u, B u, T)`. -/
def IsHitTriple {n l : ℕ} (x y z : Label n l) : Prop :=
  ∃ u : Fin (3 * n),
    (x = .A u ∧ y = .B u ∧ z = .T) ∨
    (x = .A u ∧ y = .T ∧ z = .B u) ∨
    (x = .B u ∧ y = .A u ∧ z = .T) ∨
    (x = .B u ∧ y = .T ∧ z = .A u) ∨
    (x = .T ∧ y = .A u ∧ z = .B u) ∨
    (x = .T ∧ y = .B u ∧ z = .A u)

/-- Existence of three distinct slots forming an abstract hit triple. -/
def HasHitSlots {n l : ℕ} (X Y Z : Fin n → Bool) : Prop :=
  ∃ s₁ s₂ s₃ : Slot n l,
    s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
    IsHitTriple (slotLabel X Y Z s₁) (slotLabel X Y Z s₂) (slotLabel X Y Z s₃)

/-- A slot participates in some abstract hit triple (includes `.target` when nonunanimous). -/
def InHitTriple {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) : Prop :=
  ∃ s₂ s₃ : Slot n l,
    IsHitTriple (slotLabel X Y Z s) (slotLabel X Y Z s₂) (slotLabel X Y Z s₃)

instance instDecidableIsHitTriple {n l : ℕ} (x y z : Label n l) :
    Decidable (IsHitTriple x y z) := by
  unfold IsHitTriple
  infer_instance

instance instDecidableInHitTriple {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) :
    Decidable (InHitTriple (l := l) X Y Z s) := by
  unfold InHitTriple
  infer_instance

/-- Finset of all slots participating in at least one hit triple (active input rows plus `target`
when a mixed bucket exists). -/
def hitParticipatingSlots {n l : ℕ} (X Y Z : Fin n → Bool) : Finset (Slot n l) :=
  Finset.univ.filter (fun s => InHitTriple (l := l) X Y Z s)

theorem isHitTriple_pairwise_ne {n l : ℕ} {x y z : Label n l} (h : IsHitTriple x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rcases h with ⟨u, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
    (refine ⟨?_, ?_, ?_⟩ <;> intro e <;> cases e)

theorem isHitTriple_slots_pairwise_ne {n l : ℕ} {X Y Z : Fin n → Bool} {s₁ s₂ s₃ : Slot n l}
    (h : IsHitTriple (slotLabel (l := l) X Y Z s₁)
      (slotLabel (l := l) X Y Z s₂) (slotLabel (l := l) X Y Z s₃)) :
    s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ := by
  rcases isHitTriple_pairwise_ne h with ⟨h12, h13, h23⟩
  exact ⟨fun e => h12 (congrArg _ e), fun e => h13 (congrArg _ e), fun e => h23 (congrArg _ e)⟩

theorem hasHitSlots_iff_hasMixedBucket {n l : ℕ} (X Y Z : Fin n → Bool) :
    HasHitSlots (l := l) X Y Z ↔ HasMixedBucket (l := l) X Y Z := by
  constructor
  · rintro ⟨s₁, s₂, s₃, _, _, _, u, h⟩
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
    · exact ⟨u, ⟨s₁, h1⟩, ⟨s₂, h2⟩⟩
    · exact ⟨u, ⟨s₁, h1⟩, ⟨s₃, h3⟩⟩
    · exact ⟨u, ⟨s₂, h2⟩, ⟨s₁, h1⟩⟩
    · exact ⟨u, ⟨s₃, h3⟩, ⟨s₁, h1⟩⟩
    · exact ⟨u, ⟨s₂, h2⟩, ⟨s₃, h3⟩⟩
    · exact ⟨u, ⟨s₃, h3⟩, ⟨s₂, h2⟩⟩
  · rintro ⟨u, ⟨sA, hA⟩, ⟨sB, hB⟩⟩
    have hhit : IsHitTriple (slotLabel (l := l) X Y Z sA)
        (slotLabel (l := l) X Y Z sB) (slotLabel (l := l) X Y Z .target) :=
      ⟨u, Or.inl ⟨hA, hB, rfl⟩⟩
    rcases isHitTriple_slots_pairwise_ne hhit with ⟨h12, h13, h23⟩
    exact ⟨sA, sB, .target, h12, h13, h23, hhit⟩

theorem noHitSlots_iff_diag {n l : ℕ} (X Y Z : Fin n → Bool) :
    (¬ HasHitSlots (l := l) X Y Z) ↔ X = Y ∧ X = Z := by
  rw [hasHitSlots_iff_hasMixedBucket, noMixedBucket_iff_diag]

theorem inHitTriple_iff {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) :
    InHitTriple (l := l) X Y Z s ↔
      IsActiveSlot (l := l) X Y Z s ∨ (s = .target ∧ HasMixedBucket (l := l) X Y Z) := by
  constructor
  · rintro ⟨s₂, s₃, u, h⟩
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, _, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨u, ⟨⟨s, h1⟩, ⟨s₂, h2⟩⟩, by simp [h1, labelBucket]⟩
    · exact Or.inl ⟨u, ⟨⟨s, h1⟩, ⟨s₃, h3⟩⟩, by simp [h1, labelBucket]⟩
    · exact Or.inl ⟨u, ⟨⟨s₂, h2⟩, ⟨s, h1⟩⟩, by simp [h1, labelBucket]⟩
    · exact Or.inl ⟨u, ⟨⟨s₃, h3⟩, ⟨s, h1⟩⟩, by simp [h1, labelBucket]⟩
    · exact Or.inr ⟨(slotLabel_eq_T_iff X Y Z s).mp h1, ⟨u, ⟨s₂, h2⟩, ⟨s₃, h3⟩⟩⟩
    · exact Or.inr ⟨(slotLabel_eq_T_iff X Y Z s).mp h1, ⟨u, ⟨s₃, h3⟩, ⟨s₂, h2⟩⟩⟩
  · rintro (⟨u, ⟨⟨sA, hA⟩, ⟨sB, hB⟩⟩, hbu⟩ | ⟨rfl, u, ⟨sA, hA⟩, ⟨sB, hB⟩⟩)
    · rcases (labelBucket_slotLabel_eq_some_iff X Y Z s u).mp hbu with hsA | hsB
      · exact ⟨sB, .target, u, Or.inl ⟨hsA, hB, rfl⟩⟩
      · exact ⟨sA, .target, u, Or.inr (Or.inr (Or.inl ⟨hsB, hA, rfl⟩))⟩
    · exact ⟨sA, sB, u, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hA, hB⟩))))⟩

theorem card_hitParticipatingSlots_of_diag {n l : ℕ} (X Y Z : Fin n → Bool)
    (h : X = Y ∧ X = Z) :
    (hitParticipatingSlots (l := l) X Y Z).card = 0 := by
  have hno : ¬ HasMixedBucket (l := l) X Y Z := (noMixedBucket_iff_diag X Y Z).mpr h
  have hempty : hitParticipatingSlots (l := l) X Y Z = ∅ := by
    ext s
    simp only [hitParticipatingSlots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, inHitTriple_iff]
    rintro (⟨u, hu, _⟩ | ⟨_, hm⟩)
    · exact hno ⟨u, hu⟩
    · exact hno hm
  simp [hempty]

theorem card_hitParticipatingSlots_of_not_diag {n l : ℕ} (X Y Z : Fin n → Bool)
    (h : ¬ (X = Y ∧ X = Z)) :
    (hitParticipatingSlots (l := l) X Y Z).card = 2 * (nonunanimousBits X Y Z).card + 1 := by
  have hmix : HasMixedBucket (l := l) X Y Z := (hasMixedBucket_iff X Y Z).mpr h
  have hset :
      hitParticipatingSlots (l := l) X Y Z = insert .target (activeSlots (l := l) X Y Z) := by
    ext s
    simp [hitParticipatingSlots, activeSlots, inHitTriple_iff, hmix, or_comm]
  have hnotmem : Slot.target ∉ activeSlots (l := l) X Y Z := by
    simp [activeSlots, not_isActiveSlot_target]
  rw [hset, Finset.card_insert_of_notMem hnotmem, card_activeSlots_eq_two_mul_nonunanimousBits]

/-! ### 6. Concrete Natural-Number Tag Embedding -/

/-- Scale parameter `K = 40 * n`. -/
def K (n : ℕ) : ℕ := 40 * n

/-- Target sum / modulus parameter `M = N ^ 4 = (3 * n + 1 + l) ^ 4`. -/
def M (n l : ℕ) : ℕ := (N n l) ^ 4

/-- Concrete natural-number tag map:
`A u ↦ K + u`, `B u ↦ 3 * K - u`, `T ↦ M - 4 * K`, `P r ↦ 13 * K + r`. -/
def tag (n l : ℕ) : Label n l → ℕ
  | .A u => K n + u.1
  | .B u => 3 * K n - u.1
  | .T => M n l - 4 * K n
  | .P r => 13 * K n + r.1

theorem three_le_n {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) : 3 ≤ n := by
  dsimp [N] at hN
  omega

theorem M_ge_thousand_mul_N {n l : ℕ} (hN : 10 ≤ N n l) :
    1000 * N n l ≤ M n l := by
  have hN3 : 1000 ≤ (N n l) ^ 3 := by
    calc
      1000 = 10 ^ 3 := rfl
      _ ≤ (N n l) ^ 3 := Nat.pow_le_pow_left hN 3
  calc
    1000 * N n l ≤ (N n l) ^ 3 * N n l := Nat.mul_le_mul_right (N n l) hN3
    _ = (N n l) ^ 4 := (Nat.pow_succ (N n l) 3).symm
    _ = M n l := rfl

theorem seventy_five_K_lt_M {n l : ℕ} (hN : 10 ≤ N n l) :
    75 * K n < M n l := by
  have hM := M_ge_thousand_mul_N hN
  dsimp [K, N] at hM ⊢
  omega

theorem tag_A_bounds {n l : ℕ} (u : Fin (3 * n)) :
    K n ≤ tag n l (.A u) ∧ tag n l (.A u) < K n + 3 * n := by
  have hu := u.2
  dsimp [tag, K]
  omega

theorem tag_B_bounds {n l : ℕ} (u : Fin (3 * n)) :
    3 * K n - 3 * n < tag n l (.B u) ∧ tag n l (.B u) ≤ 3 * K n := by
  have hu := u.2
  dsimp [tag, K]
  omega

theorem tag_P_bounds {n l : ℕ} (r : Fin l) :
    13 * K n ≤ tag n l (.P r) ∧ tag n l (.P r) < 13 * K n + l := by
  have hr := r.2
  dsimp [tag, K]
  omega

theorem tag_A_lt_B {n l : ℕ} (u v : Fin (3 * n)) :
    tag n l (.A u) < tag n l (.B v) := by
  have hu := u.2
  have hv := v.2
  dsimp [tag, K]
  omega

theorem tag_B_lt_P {n l : ℕ} (u : Fin (3 * n)) (r : Fin l) :
    tag n l (.B u) < tag n l (.P r) := by
  have hu := u.2
  dsimp [tag, K]
  omega

theorem tag_P_lt_T {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (r : Fin l) :
    tag n l (.P r) < tag n l .T := by
  have hM := seventy_five_K_lt_M hN
  have hn := three_le_n hN hl
  have hr := r.2
  dsimp [tag, K] at hM ⊢
  omega

theorem tag_B_lt_T {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (u : Fin (3 * n)) :
    tag n l (.B u) < tag n l .T := by
  have hM := seventy_five_K_lt_M hN
  have hn := three_le_n hN hl
  have hu := u.2
  dsimp [tag, K] at hM ⊢
  omega

theorem tag_A_lt_T {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (u : Fin (3 * n)) :
    tag n l (.A u) < tag n l .T :=
  lt_trans (tag_A_lt_B u u) (tag_B_lt_T hN hl u)

theorem tag_pos {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (x : Label n l) :
    0 < tag n l x := by
  have hM := seventy_five_K_lt_M hN
  have hn := three_le_n hN hl
  cases x with
  | A u => dsimp [tag, K]; omega
  | B u => have hu := u.2; dsimp [tag, K]; omega
  | T => dsimp [tag, K] at hM ⊢; omega
  | P r => dsimp [tag, K]; omega

theorem tag_lt_M {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (x : Label n l) :
    tag n l x < M n l := by
  have hM := seventy_five_K_lt_M hN
  have hn := three_le_n hN hl
  cases x with
  | A u => have hu := u.2; dsimp [tag, K] at hM ⊢; omega
  | B u => have hu := u.2; dsimp [tag, K] at hM ⊢; omega
  | T => dsimp [tag, K] at hM ⊢; omega
  | P r => have hr := r.2; dsimp [tag, K] at hM ⊢; omega

/-- Concrete numeric tag valued in `Fin (M n l)`. -/
def tagFin {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (x : Label n l) : Fin (M n l) :=
  ⟨tag n l x, tag_lt_M hN hl x⟩

/-- The numeric tag map is injective on all abstract labels. -/
theorem tag_injective {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) :
    Function.Injective (tag n l) := by
  intro x y h
  cases x with
  | A u =>
    cases y with
    | A v =>
      dsimp [tag] at h
      exact congrArg Label.A (Fin.ext (by omega))
    | B v => exact absurd h (Nat.ne_of_lt (tag_A_lt_B u v))
    | T => exact absurd h (Nat.ne_of_lt (tag_A_lt_T hN hl u))
    | P r => exact absurd h (Nat.ne_of_lt (lt_trans (tag_A_lt_B u u) (tag_B_lt_P u r)))
  | B u =>
    cases y with
    | A v => exact absurd h.symm (Nat.ne_of_lt (tag_A_lt_B v u))
    | B v =>
      have hu := u.2
      have hv := v.2
      dsimp [tag, K] at h
      exact congrArg Label.B (Fin.ext (by omega))
    | T => exact absurd h (Nat.ne_of_lt (tag_B_lt_T hN hl u))
    | P r => exact absurd h (Nat.ne_of_lt (tag_B_lt_P u r))
  | T =>
    cases y with
    | A v => exact absurd h.symm (Nat.ne_of_lt (tag_A_lt_T hN hl v))
    | B v => exact absurd h.symm (Nat.ne_of_lt (tag_B_lt_T hN hl v))
    | T => rfl
    | P r => exact absurd h.symm (Nat.ne_of_lt (tag_P_lt_T hN hl r))
  | P r =>
    cases y with
    | A v => exact absurd h.symm (Nat.ne_of_lt (lt_trans (tag_A_lt_B v v) (tag_B_lt_P v r)))
    | B v => exact absurd h.symm (Nat.ne_of_lt (tag_B_lt_P v r))
    | T => exact absurd h (Nat.ne_of_lt (tag_P_lt_T hN hl r))
    | P s =>
      dsimp [tag] at h
      exact congrArg Label.P (Fin.ext (by omega))

theorem tagFin_injective {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) :
    Function.Injective (tagFin hN hl) := by
  intro x y h
  exact tag_injective hN hl (congrArg Fin.val h)

/-- Composed numeric label assigned to each slot `s : Slot n l`. -/
def numericSlotLabel {n l : ℕ} (X Y Z : Fin n → Bool) (s : Slot n l) : ℕ :=
  tag n l (slotLabel X Y Z s)

/-- Composed `Fin (M n l)`-valued label assigned to each slot `s : Slot n l`. -/
def numericSlotLabelFin {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (X Y Z : Fin n → Bool) (s : Slot n l) : Fin (M n l) :=
  tagFin hN hl (slotLabel X Y Z s)

/-- Composed numeric label indexed directly by `Fin (N n l)` via `slotEquivFin`. -/
def numericRowLabel {n l : ℕ} (X Y Z : Fin n → Bool) (idx : Fin (N n l)) : ℕ :=
  numericSlotLabel X Y Z ((slotEquivFin n l).symm idx)

theorem numericSlotLabel_injective {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (X Y Z : Fin n → Bool) :
    Function.Injective (numericSlotLabel (l := l) X Y Z) :=
  (tag_injective hN hl).comp (slotLabel_injective X Y Z)

theorem numericSlotLabelFin_injective {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (X Y Z : Fin n → Bool) :
    Function.Injective (numericSlotLabelFin hN hl X Y Z) :=
  (tagFin_injective hN hl).comp (slotLabel_injective X Y Z)

theorem numericRowLabel_injective {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (X Y Z : Fin n → Bool) :
    Function.Injective (numericRowLabel (l := l) X Y Z) :=
  (numericSlotLabel_injective hN hl X Y Z).comp (slotEquivFin n l).symm.injective

/-! ### 7. Exact `ℕ` Sum Characterization for Downstream Modular Composition -/

theorem tag_hit_sum {n l : ℕ} (hN : 10 ≤ N n l) (u : Fin (3 * n)) :
    tag n l (.A u) + tag n l (.B u) + tag n l .T = M n l := by
  have hM := seventy_five_K_lt_M hN
  have hu := u.2
  dsimp [tag, K] at hM ⊢
  omega

private theorem tag_nonT_bounds {n l : ℕ} (hl : l ≤ 2)
    {x : Label n l} (hx : x ≠ .T) :
    K n ≤ tag n l x ∧ tag n l x ≤ 13 * K n + 2 := by
  cases x with
  | A u => have hu := u.2; dsimp [tag, K]; omega
  | B u => have hu := u.2; dsimp [tag, K]; omega
  | T => exact absurd rfl hx
  | P r => have hr := r.2; dsimp [tag, K]; omega

private theorem tag_add_eq_four_K_iff {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    {x y : Label n l} (hx : x ≠ .T) (hy : y ≠ .T) :
    tag n l x + tag n l y = 4 * K n ↔
      ∃ u : Fin (3 * n), (x = .A u ∧ y = .B u) ∨ (x = .B u ∧ y = .A u) := by
  have hn := three_le_n hN hl
  cases x with
  | T => exact absurd rfl hx
  | A u =>
    have hu := u.2
    cases y with
    | T => exact absurd rfl hy
    | A v =>
      have hv := v.2
      constructor
      · intro h; dsimp [tag, K] at h; omega
      · rintro ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp at h1 h2
    | B v =>
      have hv := v.2
      constructor
      · intro h
        dsimp [tag, K] at h
        have huv : u = v := Fin.ext (by omega)
        exact ⟨u, Or.inl ⟨rfl, congrArg Label.B huv.symm⟩⟩
      · rintro ⟨w, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
        · cases h1; cases h2; dsimp [tag, K]; omega
        · cases h1
    | P r =>
      have hr := r.2
      constructor
      · intro h; dsimp [tag, K] at h; omega
      · rintro ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp at h1 h2
  | B u =>
    have hu := u.2
    cases y with
    | T => exact absurd rfl hy
    | A v =>
      have hv := v.2
      constructor
      · intro h
        dsimp [tag, K] at h
        have huv : u = v := Fin.ext (by omega)
        exact ⟨u, Or.inr ⟨rfl, congrArg Label.A huv.symm⟩⟩
      · rintro ⟨w, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
        · cases h1
        · cases h1; cases h2; dsimp [tag, K]; omega
    | B v =>
      have hv := v.2
      constructor
      · intro h; dsimp [tag, K] at h; omega
      · rintro ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp at h1 h2
    | P r =>
      have hr := r.2
      constructor
      · intro h; dsimp [tag, K] at h; omega
      · rintro ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp at h1 h2
  | P r =>
    have hr := r.2
    cases y with
    | T => exact absurd rfl hy
    | A v =>
      have hv := v.2
      constructor
      · intro h; dsimp [tag, K] at h; omega
      · rintro ⟨w, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1
    | B v =>
      have hv := v.2
      constructor
      · intro h; dsimp [tag, K] at h; omega
      · rintro ⟨w, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1
    | P s =>
      have hs := s.2
      constructor
      · intro h; dsimp [tag, K] at h; omega
      · rintro ⟨w, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1

/-- Exact `ℕ` sum characterization: `tag x + tag y + tag z = M` iff `(x, y, z)` is an abstract hit triple. -/
theorem tag_sum_eq_M_iff {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (x y z : Label n l) :
    tag n l x + tag n l y + tag n l z = M n l ↔ IsHitTriple x y z := by
  have hM := seventy_five_K_lt_M hN
  have hn := three_le_n hN hl
  have hK : 1 ≤ K n := by dsimp [K]; omega
  by_cases hx : x = .T <;> by_cases hy : y = .T <;> by_cases hz : z = .T
  · subst hx hy hz
    constructor
    · intro h; dsimp [tag] at h; omega
    · intro h; exact absurd rfl (isHitTriple_pairwise_ne h).1
  · subst hx hy
    have bz := tag_nonT_bounds hl hz
    constructor
    · intro h; dsimp [tag] at h; omega
    · intro h; exact absurd rfl (isHitTriple_pairwise_ne h).1
  · subst hx hz
    have by' := tag_nonT_bounds hl hy
    constructor
    · intro h; dsimp [tag] at h; omega
    · intro h; exact absurd rfl (isHitTriple_pairwise_ne h).2.1
  · subst hx
    have h4 : tag n l .T + tag n l y + tag n l z = M n l ↔ tag n l y + tag n l z = 4 * K n := by
      dsimp [tag]; omega
    rw [h4, tag_add_eq_four_K_iff hN hl hy hz]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨u, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))))⟩
      · exact ⟨u, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2⟩))))⟩
    · rintro ⟨u, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩⟩
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · exact ⟨u, Or.inl ⟨h2, h3⟩⟩
      · exact ⟨u, Or.inr ⟨h2, h3⟩⟩
  · subst hy hz
    have bx := tag_nonT_bounds hl hx
    constructor
    · intro h; dsimp [tag] at h; omega
    · intro h; exact absurd rfl (isHitTriple_pairwise_ne h).2.2
  · subst hy
    have h4 : tag n l x + tag n l .T + tag n l z = M n l ↔ tag n l x + tag n l z = 4 * K n := by
      dsimp [tag]; omega
    rw [h4, tag_add_eq_four_K_iff hN hl hx hz]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨u, Or.inr (Or.inl ⟨h1, rfl, h2⟩)⟩
      · exact ⟨u, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩)))⟩
    · rintro ⟨u, ⟨_, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩⟩
      · cases h2
      · exact ⟨u, Or.inl ⟨h1, h3⟩⟩
      · cases h2
      · exact ⟨u, Or.inr ⟨h1, h3⟩⟩
      · cases h2
      · cases h2
  · subst hz
    have h4 : tag n l x + tag n l y + tag n l .T = M n l ↔ tag n l x + tag n l y = 4 * K n := by
      dsimp [tag]; omega
    rw [h4, tag_add_eq_four_K_iff hN hl hx hy]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨u, Or.inl ⟨h1, h2, rfl⟩⟩
      · exact ⟨u, Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))⟩
    · rintro ⟨u, ⟨h1, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩⟩
      · exact ⟨u, Or.inl ⟨h1, h2⟩⟩
      · cases h3
      · exact ⟨u, Or.inr ⟨h1, h2⟩⟩
      · cases h3
      · cases h3
      · cases h3
  · have bx := tag_nonT_bounds hl hx
    have by' := tag_nonT_bounds hl hy
    have bz := tag_nonT_bounds hl hz
    constructor
    · intro h; dsimp [K] at hM bx by' bz ⊢; omega
    · rintro ⟨u, ⟨_, _, h3⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩⟩
      · exact absurd h3 hz
      · exact absurd h2 hy
      · exact absurd h3 hz
      · exact absurd h2 hy
      · exact absurd h1 hx
      · exact absurd h1 hx

theorem tag_sum_pos {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (x y z : Label n l) :
    0 < tag n l x + tag n l y + tag n l z := by
  have hx := tag_pos hN hl x
  omega

theorem tag_sum_lt_three_M {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (x y z : Label n l) :
    tag n l x + tag n l y + tag n l z < 3 * M n l := by
  have hx := tag_lt_M hN hl x
  have hy := tag_lt_M hN hl y
  have hz := tag_lt_M hN hl z
  omega

private theorem two_T_add_nonT_ne_two_M {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    {w : Label n l} (hw : w ≠ .T) :
    2 * tag n l .T + tag n l w ≠ 2 * M n l := by
  have hM := seventy_five_K_lt_M hN
  have hn := three_le_n hN hl
  cases w with
  | A u => have hu := u.2; dsimp [tag, K] at hM ⊢; omega
  | B u => have hu := u.2; dsimp [tag, K] at hM ⊢; omega
  | T => exact absurd rfl hw
  | P r => have hr := r.2; dsimp [tag, K] at hM ⊢; omega

/-- No triple of numeric tags sums to `2 * M`. -/
theorem tag_sum_ne_two_M {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (x y z : Label n l) :
    tag n l x + tag n l y + tag n l z ≠ 2 * M n l := by
  have hM := seventy_five_K_lt_M hN
  have hn := three_le_n hN hl
  by_cases hx : x = .T <;> by_cases hy : y = .T <;> by_cases hz : z = .T
  · subst hx hy hz; dsimp [tag, K] at hM ⊢; omega
  · subst hx hy
    have h := two_T_add_nonT_ne_two_M hN hl hz
    omega
  · subst hx hz
    have h := two_T_add_nonT_ne_two_M hN hl hy
    omega
  · subst hx
    have by' := tag_nonT_bounds hl hy
    have bz := tag_nonT_bounds hl hz
    dsimp [tag, K] at hM by' bz ⊢
    omega
  · subst hy hz
    have h := two_T_add_nonT_ne_two_M hN hl hx
    omega
  · subst hy
    have bx := tag_nonT_bounds hl hx
    have bz := tag_nonT_bounds hl hz
    dsimp [tag, K] at hM bx bz ⊢
    omega
  · subst hz
    have bx := tag_nonT_bounds hl hx
    have by' := tag_nonT_bounds hl hy
    dsimp [tag, K] at hM bx by' ⊢
    omega
  · have bx := tag_nonT_bounds hl hx
    have by' := tag_nonT_bounds hl hy
    have bz := tag_nonT_bounds hl hz
    dsimp [K] at hM bx by' bz ⊢
    omega

/-- Divisibility by `M` in `ℕ` characterizes abstract hit triples exactly. -/
theorem tag_sum_dvd_M_iff {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2) (x y z : Label n l) :
    M n l ∣ (tag n l x + tag n l y + tag n l z) ↔ IsHitTriple x y z := by
  constructor
  · rintro ⟨q, hq⟩
    have hpos := tag_sum_pos hN hl x y z
    have hlt := tag_sum_lt_three_M hN hl x y z
    have hne2 := tag_sum_ne_two_M hN hl x y z
    have hq1 : q = 1 := by
      match q with
      | 0 => simp at hq; omega
      | 1 => rfl
      | 2 => exact absurd (by simpa [Nat.mul_comm] using hq) hne2
      | k + 3 =>
        have : 3 * M n l ≤ M n l * (k + 3) := by
          calc
            3 * M n l = M n l * 3 := Nat.mul_comm _ _
            _ ≤ M n l * (k + 3) := Nat.mul_le_mul_left (M n l) (by omega)
        omega
    rw [hq1, Nat.mul_one] at hq
    exact (tag_sum_eq_M_iff hN hl x y z).mp hq
  · intro h
    rw [(tag_sum_eq_M_iff hN hl x y z).mpr h]

/-- Composed numeric-tag diagonal characterization (exact sum `= M`, distinct slots). -/
theorem exists_numericSlot_sum_eq_M_iff {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (X Y Z : Fin n → Bool) :
    (∃ s₁ s₂ s₃ : Slot n l,
      s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
      numericSlotLabel X Y Z s₁ + numericSlotLabel X Y Z s₂ + numericSlotLabel X Y Z s₃ = M n l) ↔
    ¬ (X = Y ∧ X = Z) := by
  rw [← hasMixedBucket_iff (l := l), ← hasHitSlots_iff_hasMixedBucket]
  simp only [HasHitSlots, numericSlotLabel, tag_sum_eq_M_iff hN hl]

/-- Composed numeric-tag diagonal characterization (divisibility by `M`, with or without distinctness). -/
theorem exists_numericSlot_dvd_M_iff {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (X Y Z : Fin n → Bool) :
    (∃ s₁ s₂ s₃ : Slot n l,
      M n l ∣ (numericSlotLabel X Y Z s₁ + numericSlotLabel X Y Z s₂ + numericSlotLabel X Y Z s₃)) ↔
    ¬ (X = Y ∧ X = Z) := by
  rw [← hasMixedBucket_iff (l := l), ← hasHitSlots_iff_hasMixedBucket]
  constructor
  · rintro ⟨s₁, s₂, s₃, hdvd⟩
    have hhit := (tag_sum_dvd_M_iff hN hl _ _ _).mp hdvd
    rcases isHitTriple_slots_pairwise_ne hhit with ⟨h12, h13, h23⟩
    exact ⟨s₁, s₂, s₃, h12, h13, h23, hhit⟩
  · rintro ⟨s₁, s₂, s₃, _, _, _, hhit⟩
    exact ⟨s₁, s₂, s₃, (tag_sum_dvd_M_iff hN hl _ _ _).mpr hhit⟩

/-- Composed numeric-tag diagonal characterization on `Fin (N n l)` rows (exact sum `= M`). -/
theorem exists_numericRow_sum_eq_M_iff {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (X Y Z : Fin n → Bool) :
    (∃ i₁ i₂ i₃ : Fin (N n l),
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      numericRowLabel X Y Z i₁ + numericRowLabel X Y Z i₂ + numericRowLabel X Y Z i₃ = M n l) ↔
    ¬ (X = Y ∧ X = Z) := by
  rw [← exists_numericSlot_sum_eq_M_iff hN hl X Y Z]
  constructor
  · rintro ⟨i₁, i₂, i₃, h12, h13, h23, hsum⟩
    let e := (slotEquivFin n l).symm
    exact ⟨e i₁, e i₂, e i₃,
      fun h => h12 (e.injective h), fun h => h13 (e.injective h), fun h => h23 (e.injective h),
      hsum⟩
  · rintro ⟨s₁, s₂, s₃, h12, h13, h23, hsum⟩
    let e := slotEquivFin n l
    refine ⟨e s₁, e s₂, e s₃,
      fun h => h12 (e.injective h), fun h => h13 (e.injective h), fun h => h23 (e.injective h),
      ?_⟩
    simpa [numericRowLabel, e] using hsum

/-- Composed numeric-tag diagonal characterization on `Fin (N n l)` rows (divisibility by `M`). -/
theorem exists_numericRow_dvd_M_iff {n l : ℕ} (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (X Y Z : Fin n → Bool) :
    (∃ i₁ i₂ i₃ : Fin (N n l),
      M n l ∣ (numericRowLabel X Y Z i₁ + numericRowLabel X Y Z i₂ + numericRowLabel X Y Z i₃)) ↔
    ¬ (X = Y ∧ X = Z) := by
  rw [← exists_numericSlot_dvd_M_iff hN hl X Y Z]
  constructor
  · rintro ⟨i₁, i₂, i₃, hdvd⟩
    exact ⟨(slotEquivFin n l).symm i₁, (slotEquivFin n l).symm i₂, (slotEquivFin n l).symm i₃, hdvd⟩
  · rintro ⟨s₁, s₂, s₃, hdvd⟩
    refine ⟨slotEquivFin n l s₁, slotEquivFin n l s₂, slotEquivFin n l s₃, ?_⟩
    simpa [numericRowLabel] using hdvd

/-! ### 8. Axiom Audit -/

#print axioms slotLabel_injective
#print axioms hasMixedBucket_iff
#print axioms noMixedBucket_iff_diag
#print axioms existsUnique_mixed_at_nonunanimous
#print axioms card_mixedPartiesAt
#print axioms card_activePartiesAt
#print axioms card_mixedBuckets_eq_card_nonunanimousBits
#print axioms card_activeSlots_eq_two_mul_mixedBuckets
#print axioms card_activeSlots_eq_two_mul_nonunanimousBits
#print axioms card_bucketRows_eq_two_iff
#print axioms sum_card_bucketRows
#print axioms noHitSlots_iff_diag
#print axioms tag_injective
#print axioms numericSlotLabel_injective
#print axioms numericRowLabel_injective
#print axioms tag_hit_sum
#print axioms tag_sum_eq_M_iff
#print axioms tag_sum_dvd_M_iff
#print axioms exists_numericSlot_sum_eq_M_iff
#print axioms exists_numericSlot_dvd_M_iff
#print axioms exists_numericRow_sum_eq_M_iff
#print axioms exists_numericRow_dvd_M_iff

end ArithmeticCycle
