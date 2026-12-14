import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Progression-free diagonal restriction on Match3 acceptance

Given a 3-AP-free encoding `a : I → ℕ` with `a i < H` (equivalently, `a` is
injective with 3-AP-free image, so `a i + a j = 2 * a k ↔ i = j ∧ j = k`),
we set `L = 4 * H`, `M > 40 * L`, and `N = 3 + d` rows holding:

* row `0` (`first d`): `L + a i`,
* row `1` (`second d`): `3 * L + a j`,
* row `2` (`third d`, the designated output row): `M - 4 * L - 2 * a k`,
* rows `3, ..., 3 + d - 1` (`padRow p`): constant pad `13 * L`.

Then:
1. Purely from range separation (no 3-AP-free hypothesis needed), the only
   zero-sum partner pair modulo `M` for the designated third row is
   `{first d, second d}` — never a pad row and never a reused row — so
   acceptance at `third d` agrees across all strict/reuse choices and equals
   `(label₁ i + label₂ j + label₃ k) % M = 0 ↔ a i + a j = 2 * a k`.
2. When `a` is 3-AP-free, acceptance at `third d` holds iff `i = j ∧ j = k`,
   giving clean `M = N ^ 4` corollaries (`N = 3 + d`).
3. Tensor entries (over any `[Zero K] [One K]`, and as site-local linear
   restrictions over any `[CommSemiring K]`) satisfy the coordinate pullback
   chain: Match3 acceptance pulls back to the 3-way zero-sum tensor modulo `M`,
   and when `a` is 3-AP-free both pull back to the literal 3-way diagonal
   tensor `triple I K`.
4. Explicit binary-to-ternary Cantor progression-free sets (`Fin m → Bool`
   and `Fin (2 ^ m)` via `base2To3`) plug directly into the `M = N ^ 4` theorem.
-/

namespace Arithmetic.AP

/-! ## Section 1: Progression-free sets and maps -/

/-- A set of natural numbers contains no nontrivial 3-term arithmetic progression. -/
def ThreeAPFree (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y = 2 * z → x = y ∧ y = z

/-- Equivalent characterization: any 3-AP `x + y = 2 * z` in `S` has `x = z`. -/
theorem threeAPFree_iff_eq_mid {S : Set ℕ} :
    ThreeAPFree S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y = 2 * z → x = z := by
  constructor
  · intro h x hx y hy z hz heq
    have ⟨hxy, hyz⟩ := h x hx y hy z hz heq
    exact hxy.trans hyz
  · intro h x hx y hy z hz heq
    have hxz := h x hx y hy z hz heq
    omega

/-- Equivalent characterization: `S` contains no `{x, x + d, x + 2 * d}` with `d > 0`. -/
theorem threeAPFree_iff_no_step {S : Set ℕ} :
    ThreeAPFree S ↔ ∀ x ∈ S, ∀ d : ℕ, 0 < d → x + d ∈ S → x + 2 * d ∉ S := by
  constructor
  · intro h x hx d hd hxd hx2d
    have ⟨hxy, _⟩ := h x hx (x + 2 * d) hx2d (x + d) hxd (by omega)
    omega
  · intro h x hx y hy z hz heq
    by_cases hxy : x = y
    · omega
    · rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
      · exfalso
        have hd : 0 < z - x := by omega
        have h1 : x + (z - x) = z := by omega
        have h2 : x + 2 * (z - x) = y := by omega
        exact h x hx (z - x) hd (by rwa [h1]) (by rwa [h2])
      · exfalso
        have hd : 0 < z - y := by omega
        have h1 : y + (z - y) = z := by omega
        have h2 : y + 2 * (z - y) = x := by omega
        exact h y hy (z - y) hd (by rwa [h1]) (by rwa [h2])

/-- A map `a : I → ℕ` satisfies the 3-AP-free diagonal property iff
`a i + a j = 2 * a k` holds precisely on the literal diagonal `i = j ∧ j = k`. -/
def APFreeMap {I : Type*} (a : I → ℕ) : Prop :=
  ∀ i j k, a i + a j = 2 * a k ↔ i = j ∧ j = k

theorem apFreeMap_of_injective_threeAPFree {I : Type*} {a : I → ℕ}
    (hinj : Function.Injective a) (hfree : ThreeAPFree (Set.range a)) :
    APFreeMap a := by
  intro i j k
  constructor
  · intro heq
    have ⟨hij, hjk⟩ := hfree (a i) ⟨i, rfl⟩ (a j) ⟨j, rfl⟩ (a k) ⟨k, rfl⟩ heq
    exact ⟨hinj hij, hinj hjk⟩
  · rintro ⟨rfl, rfl⟩
    omega

theorem injective_of_apFreeMap {I : Type*} {a : I → ℕ} (h : APFreeMap a) :
    Function.Injective a := by
  intro i j hij
  have heq : a i + a i = 2 * a j := by omega
  exact ((h i i j).mp heq).2

theorem threeAPFree_range_of_apFreeMap {I : Type*} {a : I → ℕ} (h : APFreeMap a) :
    ThreeAPFree (Set.range a) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ heq
  obtain ⟨rfl, rfl⟩ := (h i j k).mp heq
  exact ⟨rfl, rfl⟩

theorem apFreeMap_iff {I : Type*} {a : I → ℕ} :
    APFreeMap a ↔ Function.Injective a ∧ ThreeAPFree (Set.range a) :=
  ⟨fun h => ⟨injective_of_apFreeMap h, threeAPFree_range_of_apFreeMap h⟩,
   fun ⟨hi, hf⟩ => apFreeMap_of_injective_threeAPFree hi hf⟩

/-! ## Section 2: Row layout, token encoding, and range bounds -/

/-- `N = 3 + d` rows: three active label rows plus `d` padding rows. -/
abbrev Rows (d : ℕ) := Fin 3 ⊕ Fin d

/-- First active row (carries `L + a i`). -/
def first (d : ℕ) : Rows d := .inl 0

/-- Second active row (carries `3 * L + a j`). -/
def second (d : ℕ) : Rows d := .inl 1

/-- Designated third output row (carries `M - 4 * L - 2 * a k`). -/
def third (d : ℕ) : Rows d := .inl 2

/-- Padding row `p` (carries `13 * L`). -/
def padRow {d : ℕ} (p : Fin d) : Rows d := .inr p

theorem card_rows (d : ℕ) : Fintype.card (Rows d) = 3 + d := by
  simp only [Rows, Fintype.card_sum, Fintype.card_fin]

/-- Explicit bijection `Rows d ≃ Fin (3 + d)` preserving the first three rows. -/
def rowsEquivFin (d : ℕ) : Rows d ≃ Fin (3 + d) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr p => ⟨3 + p.val, by omega⟩
  invFun r :=
    if h : r.val < 3 then .inl ⟨r.val, h⟩
    else .inr ⟨r.val - 3, by omega⟩
  left_inv r := by
    rcases r with i | p
    · have hi : i.val < 3 := i.isLt
      simp [hi]
    · simp [show ¬(3 + p.val < 3) by omega]
  right_inv r := by
    by_cases h : r.val < 3
    · simp [h]
    · apply Fin.ext
      simp [h]
      omega

/-- Scale parameter `L = 4 * H`. -/
abbrev scale (H : ℕ) : ℕ := 4 * H

/-- First coordinate label `L + a i`. -/
def label₁ {I : Type*} (H : ℕ) (a : I → ℕ) (i : I) : ℕ :=
  scale H + a i

/-- Second coordinate label `3 * L + a j`. -/
def label₂ {I : Type*} (H : ℕ) (a : I → ℕ) (j : I) : ℕ :=
  3 * scale H + a j

/-- Third (designated) coordinate label `M - 4 * L - 2 * a k`. -/
def label₃ {I : Type*} (H M : ℕ) (a : I → ℕ) (k : I) : ℕ :=
  M - 4 * scale H - 2 * a k

/-- Constant padding value `13 * L`. -/
def padVal (H : ℕ) : ℕ :=
  13 * scale H

/-- Row vector on `Rows d` placing `(x, y, z)` on the first three rows and `p` on all pad rows. -/
def rowVec (d p x y z : ℕ) : Rows d → ℕ
  | .inl 0 => x
  | .inl 1 => y
  | .inl 2 => z
  | .inr _ => p

/-- Encoded `3 + d`-row Match3 instance for `(i, j, k)`. -/
def token {I : Type*} (H M d : ℕ) (a : I → ℕ) (i j k : I) : Rows d → ℕ :=
  rowVec d (padVal H) (label₁ H a i) (label₂ H a j) (label₃ H M a k)

@[simp] theorem token_first {I : Type*} (H M d : ℕ) (a : I → ℕ) (i j k : I) :
    token H M d a i j k (first d) = label₁ H a i := rfl

@[simp] theorem token_second {I : Type*} (H M d : ℕ) (a : I → ℕ) (i j k : I) :
    token H M d a i j k (second d) = label₂ H a j := rfl

@[simp] theorem token_third {I : Type*} (H M d : ℕ) (a : I → ℕ) (i j k : I) :
    token H M d a i j k (third d) = label₃ H M a k := rfl

@[simp] theorem token_padRow {I : Type*} (H M d : ℕ) (a : I → ℕ) (i j k : I) (p : Fin d) :
    token H M d a i j k (padRow p) = padVal H := rfl

private lemma fin3_eq (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  rcases r with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

theorem label₁_lt {I : Type*} {H M : ℕ} {a : I → ℕ} {i : I}
    (hi : a i < H) (hm : 40 * scale H < M) : label₁ H a i < M := by
  unfold label₁ scale at *
  omega

theorem label₂_lt {I : Type*} {H M : ℕ} {a : I → ℕ} {j : I}
    (hj : a j < H) (hm : 40 * scale H < M) : label₂ H a j < M := by
  unfold label₂ scale at *
  omega

theorem label₃_lt {I : Type*} {H M : ℕ} {a : I → ℕ} {k : I}
    (hk : a k < H) (hm : 40 * scale H < M) : label₃ H M a k < M := by
  unfold label₃ scale at *
  omega

theorem padVal_lt {H M : ℕ} (hm : 40 * scale H < M) : padVal H < M := by
  unfold padVal scale at *
  omega

theorem token_lt {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (i j k : I) (r : Rows d) :
    token H M d a i j k r < M := by
  rcases r with r | p
  · rcases fin3_eq r with rfl | rfl | rfl
    · exact label₁_lt (ha i) hm
    · exact label₂_lt (ha j) hm
    · exact label₃_lt (ha k) hm
  · exact padVal_lt hm

/-- First coordinate label as a `Fin M`-valued map. -/
def label₁Fin {I : Type*} (H M : ℕ) (a : I → ℕ)
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (i : I) : Fin M :=
  ⟨label₁ H a i, label₁_lt (ha i) hm⟩

/-- Second coordinate label as a `Fin M`-valued map. -/
def label₂Fin {I : Type*} (H M : ℕ) (a : I → ℕ)
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (j : I) : Fin M :=
  ⟨label₂ H a j, label₂_lt (ha j) hm⟩

/-- Third coordinate label as a `Fin M`-valued map. -/
def label₃Fin {I : Type*} (H M : ℕ) (a : I → ℕ)
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (k : I) : Fin M :=
  ⟨label₃ H M a k, label₃_lt (ha k) hm⟩

/-- Padding constant as an element of `Fin M`. -/
def padFin (H M : ℕ) (hm : 40 * scale H < M) : Fin M :=
  ⟨padVal H, padVal_lt hm⟩

/-- Coordinate-local embedding of `I × I × I` into `Fin M`-valued row vectors on `Rows d`.
Row `first d` depends only on `p.1`, `second d` only on `p.2.1`, `third d` only on `p.2.2`,
and every pad row is constant. -/
def embedRows {I : Type*} (H M d : ℕ) (a : I → ℕ)
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (p : I × I × I) : Rows d → Fin M
  | .inl 0 => label₁Fin H M a ha hm p.1
  | .inl 1 => label₂Fin H M a ha hm p.2.1
  | .inl 2 => label₃Fin H M a ha hm p.2.2
  | .inr _ => padFin H M hm

@[simp] theorem embedRows_val {I : Type*} (H M d : ℕ) (a : I → ℕ)
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (p : I × I × I) (r : Rows d) :
    (embedRows H M d a ha hm p r).val = token H M d a p.1 p.2.1 p.2.2 r := by
  rcases r with r | q
  · rcases fin3_eq r with rfl | rfl | rfl <;> rfl
  · rfl

/-! ## Section 3: Match3 acceptance across all strict/reuse choices -/

/-- Match3 acceptance at designated row `t` under an arbitrary partner-index constraint `P`. -/
def AcceptWith (M : ℕ) {J : Type*} (P : J → J → Prop) (w : J → ℕ) (t : J) : Prop :=
  ∃ r s, P r s ∧ (w t + w r + w s) % M = 0

/-- Standard Match3 acceptance at designated row `t` (matching `MatchPrice.Tags.Accept`):
`strict = true` requires three pairwise distinct rows; `strict = false` allows arbitrary reuse. -/
def Accept (M : ℕ) (strict : Bool) {J : Type*} (w : J → ℕ) (t : J) : Prop :=
  ∃ r s, (strict = true → r ≠ t ∧ s ≠ t ∧ r ≠ s) ∧ (w t + w r + w s) % M = 0

theorem accept_eq_acceptWith (M : ℕ) (strict : Bool) {J : Type*} (w : J → ℕ) (t : J) :
    Accept M strict w t ↔
      AcceptWith M (fun r s => strict = true → r ≠ t ∧ s ≠ t ∧ r ≠ s) w t :=
  Iff.rfl

theorem accept_equiv {M : ℕ} {strict : Bool} {J₁ J₂ : Type*}
    (e : J₁ ≃ J₂) (w : J₂ → ℕ) (t : J₁) :
    Accept M strict (w ∘ e) t ↔ Accept M strict w (e t) := by
  constructor
  · rintro ⟨r, s, hst, hmod⟩
    refine ⟨e r, e s, ?_, hmod⟩
    intro hs
    obtain ⟨h1, h2, h3⟩ := hst hs
    exact ⟨fun h => h1 (e.injective h), fun h => h2 (e.injective h), fun h => h3 (e.injective h)⟩
  · rintro ⟨r, s, hst, hmod⟩
    refine ⟨e.symm r, e.symm s, ?_, ?_⟩
    · intro hs
      obtain ⟨h1, h2, h3⟩ := hst hs
      exact ⟨fun h => h1 (by simpa using congrArg e h),
             fun h => h2 (by simpa using congrArg e h),
             fun h => h3 (by simpa using congrArg e h)⟩
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmod

private lemma two_wraps {M Δ x y : ℕ}
    (hΔ0 : 0 < Δ) (hΔM : Δ < M) (hx : x < M) (hy : y < M)
    (h : (M - Δ + x + y) % M = 0) :
    x + y = Δ ∨ x + y = M + Δ := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
  have hq3 : q < 3 := by
    rcases Nat.lt_or_ge q 3 with hlt | hge
    · exact hlt
    · have := Nat.mul_le_mul_left M hge
      omega
  have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases this with rfl | rfl | rfl <;> omega

/-- Pure range-separation lemma: the three encoded labels sum to `0 mod M` iff
`a i + a j = 2 * a k` (no 3-AP-free assumption needed). -/
theorem zeroSum_iff_ap {I : Type*} {H M : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (i j k : I) :
    (label₁ H a i + label₂ H a j + label₃ H M a k) % M = 0 ↔ a i + a j = 2 * a k := by
  have hi := ha i
  have hj := ha j
  have hk := ha k
  unfold label₁ label₂ label₃ scale at *
  constructor
  · intro hmod
    have hmod' : (M - (4 * (4 * H) + 2 * a k) + (4 * H + a i) + (3 * (4 * H) + a j)) % M = 0 := by
      have heq : M - (4 * (4 * H) + 2 * a k) + (4 * H + a i) + (3 * (4 * H) + a j) =
          4 * H + a i + (3 * (4 * H) + a j) + (M - 4 * (4 * H) - 2 * a k) := by omega
      rwa [heq]
    have ht := two_wraps (M := M) (Δ := 4 * (4 * H) + 2 * a k)
      (by omega) (by omega) (by omega) (by omega) hmod'
    omega
  · intro heq
    have hsum : 4 * H + a i + (3 * (4 * H) + a j) + (M - 4 * (4 * H) - 2 * a k) = M := by omega
    rw [hsum, Nat.mod_self]

/-- Exact classification of all zero-sum partner pairs `(r, s)` for the designated
third row (without requiring `a` to be 3-AP-free): no pad row and no reused row
can ever participate. -/
theorem match_pair_iff_ap {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (i j k : I) (r s : Rows d) :
    (token H M d a i j k (third d) + token H M d a i j k r + token H M d a i j k s) % M = 0 ↔
      a i + a j = 2 * a k ∧ ((r = first d ∧ s = second d) ∨ (r = second d ∧ s = first d)) := by
  have hi := ha i
  have hj := ha j
  have hk := ha k
  constructor
  · intro hmod
    have hr_lt := token_lt (d := d) ha hm i j k r
    have hs_lt := token_lt (d := d) ha hm i j k s
    have hmod' : (M - (4 * scale H + 2 * a k) + token H M d a i j k r +
        token H M d a i j k s) % M = 0 := by
      have heq : token H M d a i j k (third d) = M - (4 * scale H + 2 * a k) := by
        simp only [token_third, label₃]
        omega
      rwa [← heq]
    have ht := two_wraps (M := M) (Δ := 4 * scale H + 2 * a k)
      (by unfold scale at *; omega) (by unfold scale at *; omega) hr_lt hs_lt hmod'
    rcases r with r | pr <;> rcases s with s | ps
    · rcases fin3_eq r with rfl | rfl | rfl <;> rcases fin3_eq s with rfl | rfl | rfl <;>
        simp only [token, rowVec, label₁, label₂, label₃, scale] at ht hm ⊢
      · omega
      · exact ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩
      · omega
      · exact ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
      · omega
      · omega
      · omega
      · omega
      · omega
    · rcases fin3_eq r with rfl | rfl | rfl <;>
        simp only [token, rowVec, label₁, label₂, label₃, padVal, scale] at ht hm <;> omega
    · rcases fin3_eq s with rfl | rfl | rfl <;>
        simp only [token, rowVec, label₁, label₂, label₃, padVal, scale] at ht hm <;> omega
    · simp only [token, rowVec, padVal, scale] at ht hm
      omega
  · rintro ⟨heq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp only [token_third, token_first, token_second]
      have hcomm : label₃ H M a k + label₁ H a i + label₂ H a j =
          label₁ H a i + label₂ H a j + label₃ H M a k := by omega
      rw [hcomm]
      exact (zeroSum_iff_ap ha hm i j k).mpr heq
    · simp only [token_third, token_first, token_second]
      have hcomm : label₃ H M a k + label₂ H a j + label₁ H a i =
          label₁ H a i + label₂ H a j + label₃ H M a k := by omega
      rw [hcomm]
      exact (zeroSum_iff_ap ha hm i j k).mpr heq

/-- No pad row can ever participate in an accepting triple for `third d`. -/
theorem no_pad_match {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (i j k : I) (p : Fin d) (r : Rows d) :
    (token H M d a i j k (third d) + token H M d a i j k (padRow p) +
        token H M d a i j k r) % M ≠ 0 ∧
    (token H M d a i j k (third d) + token H M d a i j k r +
        token H M d a i j k (padRow p)) % M ≠ 0 := by
  constructor <;> intro h <;>
    obtain ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (match_pair_iff_ap ha hm i j k _ _).mp h <;>
    cases h1 <;> cases h2

/-- No reused index (`r = third d`, `s = third d`, or `r = s`) can ever accept at `third d`. -/
theorem no_reuse_match {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (i j k : I) {r s : Rows d}
    (hreuse : r = third d ∨ s = third d ∨ r = s) :
    (token H M d a i j k (third d) + token H M d a i j k r + token H M d a i j k s) % M ≠ 0 := by
  intro h
  obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (match_pair_iff_ap ha hm i j k r s).mp h <;>
    rcases hreuse with h1 | h1 | h1 <;> simp [first, second, third] at h1

/-- Under any partner-index admissibility condition `P` allowing `(first d, second d)` or
`(second d, first d)`, acceptance at `third d` is equivalent to `a i + a j = 2 * a k`. -/
theorem acceptWith_iff_ap {I : Type*} {H M d : ℕ} {a : I → ℕ}
    {P : Rows d → Rows d → Prop}
    (hP : P (first d) (second d) ∨ P (second d) (first d))
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (i j k : I) :
    AcceptWith M P (token H M d a i j k) (third d) ↔ a i + a j = 2 * a k := by
  constructor
  · rintro ⟨r, s, _, hmod⟩
    exact ((match_pair_iff_ap ha hm i j k r s).mp hmod).1
  · intro heq
    rcases hP with h12 | h21
    · exact ⟨first d, second d, h12,
        (match_pair_iff_ap ha hm i j k _ _).mpr ⟨heq, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨second d, first d, h21,
        (match_pair_iff_ap ha hm i j k _ _).mpr ⟨heq, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Acceptance at `third d` (for any `strict : Bool`) equals the 3-way zero-sum condition
on the three active labels (no 3-AP-free assumption needed). -/
theorem accept_iff_zeroSum {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (strict : Bool) (i j k : I) :
    Accept M strict (token H M d a i j k) (third d) ↔
      (label₁ H a i + label₂ H a j + label₃ H M a k) % M = 0 := by
  rw [accept_eq_acceptWith, acceptWith_iff_ap _ ha hm i j k, zeroSum_iff_ap ha hm i j k]
  exact Or.inl (fun _ => by simp [first, second, third])

/-- Strict and unrestricted (reuse) Match3 acceptance coincide identically on encoded rows. -/
theorem accept_strict_iff_reuse {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (i j k : I) :
    Accept M true (token H M d a i j k) (third d) ↔
      Accept M false (token H M d a i j k) (third d) := by
  rw [accept_iff_zeroSum ha hm true i j k, accept_iff_zeroSum ha hm false i j k]

/-- Exact match-pair classification with 3-AP-free `a`: only the diagonal `i = j = k`
with partner pair `{first d, second d}` sums to `0 mod M` with `third d`. -/
theorem match_pair_iff {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hm : 40 * scale H < M)
    (i j k : I) (r s : Rows d) :
    (token H M d a i j k (third d) + token H M d a i j k r + token H M d a i j k s) % M = 0 ↔
      (i = j ∧ j = k) ∧ ((r = first d ∧ s = second d) ∨ (r = second d ∧ s = first d)) := by
  rw [match_pair_iff_ap ha hm i j k r s, hap i j k]

/-- Main diagonal restriction theorem for any partner constraint `P` admitting the
distinct witness pair `(first d, second d)` or `(second d, first d)`. -/
theorem acceptWith_iff {I : Type*} {H M d : ℕ} {a : I → ℕ}
    {P : Rows d → Rows d → Prop}
    (hP : P (first d) (second d) ∨ P (second d) (first d))
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hm : 40 * scale H < M) (i j k : I) :
    AcceptWith M P (token H M d a i j k) (third d) ↔ i = j ∧ j = k := by
  rw [acceptWith_iff_ap hP ha hm i j k, hap i j k]

/-- Main diagonal restriction theorem for Match3 acceptance at `third d`,
holding for any `strict : Bool` (strict distinct indices or arbitrary reuse) and any pad count `d`. -/
theorem accept_iff {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hm : 40 * scale H < M)
    (strict : Bool) (i j k : I) :
    Accept M strict (token H M d a i j k) (third d) ↔ i = j ∧ j = k := by
  rw [accept_iff_zeroSum ha hm strict i j k, zeroSum_iff_ap ha hm i j k, hap i j k]

/-- Same diagonal restriction deduced directly from injectivity of `a` and 3-AP-free image. -/
theorem accept_iff_of_injective_threeAPFree {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hinj : Function.Injective a) (hfree : ThreeAPFree (Set.range a))
    (hm : 40 * scale H < M) (strict : Bool) (i j k : I) :
    Accept M strict (token H M d a i j k) (third d) ↔ i = j ∧ j = k :=
  accept_iff ha (apFreeMap_of_injective_threeAPFree hinj hfree) hm strict i j k

/-- The encoded token vector on `Fin (3 + d)` transported along `rowsEquivFin d`. -/
def tokenFin {I : Type*} (H M d : ℕ) (a : I → ℕ) (i j k : I) : Fin (3 + d) → ℕ :=
  token H M d a i j k ∘ (rowsEquivFin d).symm

/-- Designated third row inside `Fin (3 + d)`. -/
def goalFin (d : ℕ) : Fin (3 + d) :=
  ⟨2, by omega⟩

theorem accept_fin_iff {I : Type*} {H M d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hm : 40 * scale H < M)
    (strict : Bool) (i j k : I) :
    Accept M strict (tokenFin H M d a i j k) (goalFin d) ↔ i = j ∧ j = k := by
  have hgoal : (rowsEquivFin d) (third d) = goalFin d := rfl
  rw [← hgoal, ← accept_equiv (rowsEquivFin d) (tokenFin H M d a i j k) (third d)]
  have hcomp : tokenFin H M d a i j k ∘ rowsEquivFin d = token H M d a i j k := by
    funext r
    simp [tokenFin]
  rw [hcomp]
  exact accept_iff ha hap hm strict i j k

/-! ## Section 4: Clean `M = N ^ 4` corollaries (`N = 3 + d`) -/

lemma quartic_of_le_N {H N : ℕ} (hN : 6 ≤ N) (hH : H ≤ N) : 40 * scale H < N ^ 4 := by
  unfold scale
  have h3 : 216 ≤ N ^ 3 := le_trans (by norm_num : 216 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
  have h4 : N ^ 4 = N ^ 3 * N := pow_succ N 3
  have hmul : 160 * N < N ^ 3 * N := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

lemma quartic_of_le_sq {H N : ℕ} (hN : 13 ≤ N) (hH : H ≤ N ^ 2) : 40 * scale H < N ^ 4 := by
  unfold scale
  have h2 : 169 ≤ N ^ 2 := le_trans (by norm_num : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_left hN 2)
  have h4 : N ^ 4 = N ^ 2 * N ^ 2 := by rw [← pow_add]
  have hmul : 160 * N ^ 2 < N ^ 2 * N ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

lemma quartic_of_le_cube {H N : ℕ} (hN : 161 ≤ N) (hH : H ≤ N ^ 3) : 40 * scale H < N ^ 4 := by
  unfold scale
  have h3 : 0 < N ^ 3 := Nat.pow_pos (by omega)
  have h4 : N ^ 4 = N ^ 3 * N := pow_succ N 3
  have hmul : 160 * N ^ 3 < N * N ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) h3
  have hcomm : N * N ^ 3 = N ^ 3 * N := Nat.mul_comm _ _
  omega

theorem token_lt_quartic {I : Type*} {H d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hN : 160 * H < (3 + d) ^ 4) (i j k : I) (r : Rows d) :
    let N := 3 + d
    token H (N ^ 4) d a i j k r < N ^ 4 :=
  token_lt ha (by unfold scale; omega) i j k r

/-- Clean `M = N ^ 4` corollary (`N = 3 + d`) under the exact budget `160 * H < N ^ 4`. -/
theorem accept_quartic {I : Type*} {H d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hN : 160 * H < (3 + d) ^ 4)
    (strict : Bool) (i j k : I) :
    let N := 3 + d
    Accept (N ^ 4) strict (token H (N ^ 4) d a i j k) (third d) ↔ i = j ∧ j = k :=
  accept_iff ha hap (by unfold scale; omega) strict i j k

/-- Clean `M = N ^ 4` corollary for any partner constraint `P` admitting `(first d, second d)`
or `(second d, first d)`. -/
theorem acceptWith_quartic {I : Type*} {H d : ℕ} {a : I → ℕ}
    {P : Rows d → Rows d → Prop}
    (hP : P (first d) (second d) ∨ P (second d) (first d))
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hN : 160 * H < (3 + d) ^ 4)
    (i j k : I) :
    let N := 3 + d
    AcceptWith (N ^ 4) P (token H (N ^ 4) d a i j k) (third d) ↔ i = j ∧ j = k :=
  acceptWith_iff hP ha hap (by unfold scale; omega) i j k

/-- Clean `M = N ^ 4` corollary directly from injectivity and 3-AP-free image. -/
theorem accept_quartic_of_injective_threeAPFree {I : Type*} {H d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hinj : Function.Injective a) (hfree : ThreeAPFree (Set.range a))
    (hN : 160 * H < (3 + d) ^ 4) (strict : Bool) (i j k : I) :
    let N := 3 + d
    Accept (N ^ 4) strict (token H (N ^ 4) d a i j k) (third d) ↔ i = j ∧ j = k :=
  accept_quartic ha (apFreeMap_of_injective_threeAPFree hinj hfree) hN strict i j k

/-- `M = N ^ 4` corollary for `H ≤ N` and `6 ≤ N` (i.e. `3 ≤ d`). -/
theorem accept_quartic_of_le_N {I : Type*} {H d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hd : 3 ≤ d) (hH : H ≤ 3 + d)
    (strict : Bool) (i j k : I) :
    let N := 3 + d
    Accept (N ^ 4) strict (token H (N ^ 4) d a i j k) (third d) ↔ i = j ∧ j = k :=
  accept_iff ha hap (quartic_of_le_N (by omega) hH) strict i j k

/-- `M = N ^ 4` corollary for `H ≤ N ^ 2` and `13 ≤ N` (i.e. `10 ≤ d`). -/
theorem accept_quartic_of_le_sq {I : Type*} {H d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hd : 10 ≤ d) (hH : H ≤ (3 + d) ^ 2)
    (strict : Bool) (i j k : I) :
    let N := 3 + d
    Accept (N ^ 4) strict (token H (N ^ 4) d a i j k) (third d) ↔ i = j ∧ j = k :=
  accept_iff ha hap (quartic_of_le_sq (by omega) hH) strict i j k

/-- `M = N ^ 4` corollary for `H ≤ N ^ 3` and `161 ≤ N` (i.e. `158 ≤ d`). -/
theorem accept_quartic_of_le_cube {I : Type*} {H d : ℕ} {a : I → ℕ}
    (ha : ∀ x, a x < H) (hap : APFreeMap a) (hd : 158 ≤ d) (hH : H ≤ (3 + d) ^ 3)
    (strict : Bool) (i j k : I) :
    let N := 3 + d
    Accept (N ^ 4) strict (token H (N ^ 4) d a i j k) (third d) ↔ i = j ∧ j = k :=
  accept_iff ha hap (quartic_of_le_cube (by omega) hH) strict i j k

/-! ## Section 5: Tensor entries as coordinate pullbacks of zero-sum and literal diagonal -/

section Tensors
noncomputable section
open scoped Classical

/-- Literal 3-way diagonal tensor on `I × I × I`
(matching `OAI.NumberTheory.Transcendence.Tensor.triple`). -/
def triple (I K : Type*) [Zero K] [One K] : I × I × I → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0

/-- 3-way zero-sum tensor modulo `M` on `ℕ × ℕ × ℕ`. -/
def zeroSum (M : ℕ) (K : Type*) [Zero K] [One K] : ℕ × ℕ × ℕ → K :=
  fun p => if (p.1 + p.2.1 + p.2.2) % M = 0 then 1 else 0

/-- 3-way zero-sum tensor modulo `M` on the finite alphabet `Fin M × Fin M × Fin M`. -/
def zeroSumFin (M : ℕ) (K : Type*) [Zero K] [One K] : Fin M × Fin M × Fin M → K :=
  fun p => if (p.1.val + p.2.1.val + p.2.2.val) % M = 0 then 1 else 0

/-- Match3 acceptance 3-tensor on `ℕ × ℕ × ℕ` with `d` pad rows fixed at `p`. -/
def acceptTensor (M d p : ℕ) (strict : Bool) (K : Type*) [Zero K] [One K] :
    ℕ × ℕ × ℕ → K :=
  fun q => if Accept M strict (rowVec d p q.1 q.2.1 q.2.2) (third d) then 1 else 0

/-- Match3 acceptance 3-tensor on `Fin M × Fin M × Fin M` with `d` pad rows fixed at `p`. -/
def acceptTensorFin (M d p : ℕ) (strict : Bool) (K : Type*) [Zero K] [One K] :
    Fin M × Fin M × Fin M → K :=
  fun q => if Accept M strict (rowVec d p q.1.val q.2.1.val q.2.2.val) (third d) then 1 else 0

/-- Full `(3 + d)`-row Match3 acceptance indicator on `Rows d → Fin M` at `third d`. -/
def fullAcceptTensor (M d : ℕ) (strict : Bool) (K : Type*) [Zero K] [One K] :
    (Rows d → Fin M) → K :=
  fun w => if Accept M strict (fun r => (w r).val) (third d) then 1 else 0

/-- Coordinate-wise (site-local) pullback of a 3-tensor along three independent leg maps. -/
def pullback3 {A B C I₁ I₂ I₃ K : Type*}
    (f : I₁ → A) (g : I₂ → B) (h : I₃ → C) (T : A × B × C → K) :
    I₁ × I₂ × I₃ → K :=
  fun p => T (f p.1, g p.2.1, h p.2.2)

/-- Stage 1 (`ℕ`): Match3 acceptance tensor entries pull back identically to the
zero-sum tensor modulo `M` (no 3-AP-free hypothesis needed). -/
theorem pullback_accept_eq_zeroSum {I K : Type*} [Zero K] [One K]
    {H M d : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (strict : Bool) :
    pullback3 (label₁ H a) (label₂ H a) (label₃ H M a)
        (acceptTensor M d (padVal H) strict K) =
      pullback3 (label₁ H a) (label₂ H a) (label₃ H M a) (zeroSum M K) := by
  funext ⟨i, j, k⟩
  simp only [pullback3, acceptTensor, zeroSum]
  exact if_congr (accept_iff_zeroSum ha hm strict i j k) rfl rfl

/-- Stage 1 (`Fin M`): finite-alphabet Match3 acceptance tensor pulls back identically to
`zeroSumFin M K`. -/
theorem pullback_acceptFin_eq_zeroSumFin {I K : Type*} [Zero K] [One K]
    {H M d : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hm : 40 * scale H < M) (strict : Bool) :
    pullback3 (label₁Fin H M a ha hm) (label₂Fin H M a ha hm) (label₃Fin H M a ha hm)
        (acceptTensorFin M d (padVal H) strict K) =
      pullback3 (label₁Fin H M a ha hm) (label₂Fin H M a ha hm) (label₃Fin H M a ha hm)
        (zeroSumFin M K) := by
  funext ⟨i, j, k⟩
  simp only [pullback3, acceptTensorFin, zeroSumFin, label₁Fin, label₂Fin, label₃Fin]
  exact if_congr (accept_iff_zeroSum ha hm strict i j k) rfl rfl

/-- Stage 2 (`ℕ`): for 3-AP-free `a`, the zero-sum tensor modulo `M` pulls back
to the literal 3-way diagonal tensor `triple I K`. -/
theorem pullback_zeroSum_eq_triple {I K : Type*} [Zero K] [One K]
    {H M : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hap : APFreeMap a) (hm : 40 * scale H < M) :
    pullback3 (label₁ H a) (label₂ H a) (label₃ H M a) (zeroSum M K) = triple I K := by
  funext ⟨i, j, k⟩
  simp only [pullback3, zeroSum, triple]
  have hiff : (label₁ H a i + label₂ H a j + label₃ H M a k) % M = 0 ↔ i = j ∧ i = k := by
    rw [zeroSum_iff_ap ha hm i j k, hap i j k]
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  exact if_congr hiff rfl rfl

/-- Stage 2 (`Fin M`): finite-alphabet zero-sum tensor pulls back to `triple I K`. -/
theorem pullback_zeroSumFin_eq_triple {I K : Type*} [Zero K] [One K]
    {H M : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hap : APFreeMap a) (hm : 40 * scale H < M) :
    pullback3 (label₁Fin H M a ha hm) (label₂Fin H M a ha hm) (label₃Fin H M a ha hm)
        (zeroSumFin M K) = triple I K := by
  funext ⟨i, j, k⟩
  simp only [pullback3, zeroSumFin, triple, label₁Fin, label₂Fin, label₃Fin]
  have hiff : (label₁ H a i + label₂ H a j + label₃ H M a k) % M = 0 ↔ i = j ∧ i = k := by
    rw [zeroSum_iff_ap ha hm i j k, hap i j k]
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  exact if_congr hiff rfl rfl

/-- Combined coordinate pullback (`ℕ`): Match3 acceptance pulls back to `triple I K`. -/
theorem pullback_accept_eq_triple {I K : Type*} [Zero K] [One K]
    {H M d : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hap : APFreeMap a)
    (hm : 40 * scale H < M) (strict : Bool) :
    pullback3 (label₁ H a) (label₂ H a) (label₃ H M a)
        (acceptTensor M d (padVal H) strict K) = triple I K :=
  (pullback_accept_eq_zeroSum ha hm strict).trans (pullback_zeroSum_eq_triple ha hap hm)

/-- Combined coordinate pullback (`Fin M`): finite-alphabet Match3 acceptance pulls back
to `triple I K`. -/
theorem pullback_acceptFin_eq_triple {I K : Type*} [Zero K] [One K]
    {H M d : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hap : APFreeMap a)
    (hm : 40 * scale H < M) (strict : Bool) :
    pullback3 (label₁Fin H M a ha hm) (label₂Fin H M a ha hm) (label₃Fin H M a ha hm)
        (acceptTensorFin M d (padVal H) strict K) = triple I K :=
  (pullback_acceptFin_eq_zeroSumFin ha hm strict).trans (pullback_zeroSumFin_eq_triple ha hap hm)

/-- Entrywise pullback on the full `(3 + d)`-row Match3 tensor: evaluating
`fullAcceptTensor` on the locally encoded rows `embedRows` gives the coordinate
pullback of `zeroSumFin M K`. -/
theorem fullAcceptTensor_embedRows_eq_zeroSum {I K : Type*} [Zero K] [One K]
    {H M d : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hm : 40 * scale H < M)
    (strict : Bool) (p : I × I × I) :
    fullAcceptTensor M d strict K (embedRows H M d a ha hm p) =
      pullback3 (label₁Fin H M a ha hm) (label₂Fin H M a ha hm) (label₃Fin H M a ha hm)
        (zeroSumFin M K) p := by
  have hw : (fun r => (embedRows H M d a ha hm p r).val) =
      token H M d a p.1 p.2.1 p.2.2 := by
    funext r
    exact embedRows_val H M d a ha hm p r
  simp only [fullAcceptTensor, hw, pullback3, zeroSumFin, label₁Fin, label₂Fin, label₃Fin]
  exact if_congr (accept_iff_zeroSum ha hm strict p.1 p.2.1 p.2.2) rfl rfl

/-- Entrywise pullback on the full `(3 + d)`-row Match3 tensor: for 3-AP-free `a`,
evaluating `fullAcceptTensor` on `embedRows` produces the literal diagonal `triple I K`. -/
theorem fullAcceptTensor_embedRows_eq_triple {I K : Type*} [Zero K] [One K]
    {H M d : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hap : APFreeMap a)
    (hm : 40 * scale H < M) (strict : Bool) (p : I × I × I) :
    fullAcceptTensor M d strict K (embedRows H M d a ha hm p) = triple I K p := by
  rw [fullAcceptTensor_embedRows_eq_zeroSum ha hm strict p,
      pullback_zeroSumFin_eq_triple ha hap hm]

/-- Every coordinate pullback of a finite 3-tensor is a site-local linear restriction
(contraction against three independent 0-1 coordinate selector matrices, matching
`Layout.Res` in the tensor-price framework). -/
theorem pullback3_eq_sum {A B C I₁ I₂ I₃ K : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (f : I₁ → A) (g : I₂ → B) (h : I₃ → C) (T : A × B × C → K) (p : I₁ × I₂ × I₃) :
    pullback3 f g h T p =
      ∑ q : A × B × C,
        T q * ((if q.1 = f p.1 then (1 : K) else 0) *
               (if q.2.1 = g p.2.1 then (1 : K) else 0) *
               (if q.2.2 = h p.2.2 then (1 : K) else 0)) := by
  let q₀ : A × B × C := (f p.1, g p.2.1, h p.2.2)
  rw [Finset.sum_eq_single q₀]
  · simp [pullback3, q₀]
  · intro q _ hne
    by_cases h1 : q.1 = f p.1
    · by_cases h2 : q.2.1 = g p.2.1
      · by_cases h3 : q.2.2 = h p.2.2
        · exfalso
          apply hne
          exact Prod.ext h1 (Prod.ext h2 h3)
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro hmem
    exact absurd (Finset.mem_univ q₀) hmem

/-- Literal diagonal `triple I K` expressed as a site-local linear restriction of
`zeroSumFin M K`. -/
theorem triple_eq_sum_zeroSumFin {I K : Type*} [CommSemiring K]
    {H M : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hap : APFreeMap a)
    (hm : 40 * scale H < M) (p : I × I × I) :
    triple I K p =
      ∑ q : Fin M × Fin M × Fin M,
        zeroSumFin M K q *
          ((if q.1 = label₁Fin H M a ha hm p.1 then (1 : K) else 0) *
           (if q.2.1 = label₂Fin H M a ha hm p.2.1 then (1 : K) else 0) *
           (if q.2.2 = label₃Fin H M a ha hm p.2.2 then (1 : K) else 0)) := by
  rw [← pullback_zeroSumFin_eq_triple ha hap hm, pullback3_eq_sum]

/-- Literal diagonal `triple I K` expressed as a site-local linear restriction of
`acceptTensorFin M d (padVal H) strict K`. -/
theorem triple_eq_sum_acceptTensorFin {I K : Type*} [CommSemiring K]
    {H M d : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hap : APFreeMap a)
    (hm : 40 * scale H < M) (strict : Bool) (p : I × I × I) :
    triple I K p =
      ∑ q : Fin M × Fin M × Fin M,
        acceptTensorFin M d (padVal H) strict K q *
          ((if q.1 = label₁Fin H M a ha hm p.1 then (1 : K) else 0) *
           (if q.2.1 = label₂Fin H M a ha hm p.2.1 then (1 : K) else 0) *
           (if q.2.2 = label₃Fin H M a ha hm p.2.2 then (1 : K) else 0)) := by
  rw [← pullback_acceptFin_eq_triple ha hap hm strict, pullback3_eq_sum]

/-- `M = N ^ 4` tensor pullback corollary (`N = 3 + d`): Match3 acceptance and
zero-sum mod `N ^ 4` both pull back to `triple I K`. -/
theorem pullback_quartic_eq_triple {I K : Type*} [Zero K] [One K]
    {H d : ℕ} {a : I → ℕ} (ha : ∀ x, a x < H) (hap : APFreeMap a)
    (hN : 160 * H < (3 + d) ^ 4) (strict : Bool) :
    let N := 3 + d
    have hm : 40 * scale H < N ^ 4 := by dsimp only [N]; unfold scale; omega
    pullback3 (label₁Fin H (N ^ 4) a ha hm) (label₂Fin H (N ^ 4) a ha hm)
        (label₃Fin H (N ^ 4) a ha hm) (acceptTensorFin (N ^ 4) d (padVal H) strict K) =
      triple I K ∧
    pullback3 (label₁Fin H (N ^ 4) a ha hm) (label₂Fin H (N ^ 4) a ha hm)
        (label₃Fin H (N ^ 4) a ha hm) (zeroSumFin (N ^ 4) K) =
      triple I K := by
  intro N hm
  exact ⟨pullback_acceptFin_eq_triple ha hap hm strict,
         pullback_zeroSumFin_eq_triple ha hap hm⟩

end
end Tensors

/-! ## Section 6 (Bonus): Explicit binary-ternary Cantor progression-free sets -/

/-- Binary-to-ternary Cantor map on `m`-bit strings: interprets bits in `{0, 1}` as base-3 digits. -/
def cantor : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, x => (if x 0 then 1 else 0) + 3 * cantor (fun r => x r.succ)

theorem card_cantor_domain (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp

theorem cantor_two_mul_lt : ∀ {m : ℕ} (x : Fin m → Bool), 2 * cantor x < 3 ^ m
  | 0, _ => by simp [cantor]
  | m + 1, x => by
    have ih := cantor_two_mul_lt (fun r : Fin m => x r.succ)
    simp only [cantor, pow_succ]
    cases x 0 <;> dsimp <;> omega

theorem cantor_lt {m : ℕ} (x : Fin m → Bool) : cantor x < 3 ^ m := by
  have := cantor_two_mul_lt x
  omega

theorem cantor_lt_half {m : ℕ} (x : Fin m → Bool) : cantor x < (3 ^ m + 1) / 2 := by
  have := cantor_two_mul_lt x
  omega

theorem cantor_apFree : ∀ {m : ℕ}, APFreeMap (cantor (m := m))
  | 0 => fun x y z => by
    constructor
    · intro _
      exact ⟨funext fun r => r.elim0, funext fun r => r.elim0⟩
    · intro _
      rfl
  | m + 1 => fun x y z => by
    constructor
    · intro h
      simp only [cantor] at h
      have h0 : x 0 = y 0 ∧ y 0 = z 0 ∧
          cantor (fun r => x r.succ) + cantor (fun r => y r.succ) =
            2 * cantor (fun r => z r.succ) := by
        cases hx : x 0 <;> cases hy : y 0 <;> cases hz : z 0 <;> simp_all <;> omega
      obtain ⟨hxy0, hyz0, htail⟩ := h0
      obtain ⟨hxy', hyz'⟩ := (cantor_apFree (m := m) _ _ _).mp htail
      refine ⟨funext fun r => ?_, funext fun r => ?_⟩
      · refine Fin.cases hxy0 (fun r => congrFun hxy' r) r
      · refine Fin.cases hyz0 (fun r => congrFun hyz' r) r
    · rintro ⟨rfl, rfl⟩
      omega

theorem cantor_injective (m : ℕ) : Function.Injective (cantor (m := m)) :=
  injective_of_apFreeMap cantor_apFree

theorem cantor_threeAPFree_range (m : ℕ) : ThreeAPFree (Set.range (cantor (m := m))) :=
  threeAPFree_range_of_apFreeMap cantor_apFree

/-- Binary-to-ternary Cantor map on `ℕ` (the infinite Moser-Stanley sequence
`0, 1, 3, 4, 9, 10, 12, 13, ...`). -/
def base2To3 (n : ℕ) : ℕ :=
  if _ : n = 0 then 0 else n % 2 + 3 * base2To3 (n / 2)
termination_by n
decreasing_by omega

@[simp] theorem base2To3_zero : base2To3 0 = 0 := by
  rw [base2To3]
  simp

theorem base2To3_eq (n : ℕ) : base2To3 n = n % 2 + 3 * base2To3 (n / 2) := by
  by_cases h : n = 0
  · subst h
    simp
  · rw [base2To3]
    simp [h]

theorem base2To3_two_mul_lt : ∀ {m n : ℕ}, n < 2 ^ m → 2 * base2To3 n < 3 ^ m
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst h0
    simp
  | m + 1, n, hn => by
    have hdiv : n / 2 < 2 ^ m := by
      rw [pow_succ] at hn
      omega
    have ih := base2To3_two_mul_lt hdiv
    have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
    rw [base2To3_eq n, pow_succ]
    omega

private lemma base2To3_apFree_aux :
    ∀ s x y z, x + y + z ≤ s → base2To3 x + base2To3 y = 2 * base2To3 z → x = y ∧ y = z
  | 0, x, y, z, hle, _ => by omega
  | s + 1, x, y, z, hle, heq => by
    by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
    · omega
    · rw [base2To3_eq x, base2To3_eq y, base2To3_eq z] at heq
      have hx2 : x % 2 < 2 := Nat.mod_lt x (by decide)
      have hy2 : y % 2 < 2 := Nat.mod_lt y (by decide)
      have hz2 : z % 2 < 2 := Nat.mod_lt z (by decide)
      have hmod : x % 2 = y % 2 ∧ y % 2 = z % 2 ∧
          base2To3 (x / 2) + base2To3 (y / 2) = 2 * base2To3 (z / 2) := by omega
      have hdiv_le : x / 2 + y / 2 + z / 2 ≤ s := by omega
      have hdiv := base2To3_apFree_aux s (x / 2) (y / 2) (z / 2) hdiv_le hmod.2.2
      omega

theorem base2To3_apFree : APFreeMap base2To3 := by
  intro x y z
  constructor
  · exact base2To3_apFree_aux (x + y + z) x y z le_rfl
  · rintro ⟨rfl, rfl⟩
    omega

theorem base2To3_injective : Function.Injective base2To3 :=
  injective_of_apFreeMap base2To3_apFree

theorem base2To3_threeAPFree_range : ThreeAPFree (Set.range base2To3) :=
  threeAPFree_range_of_apFreeMap base2To3_apFree

/-- Explicit `2 ^ m`-element 3-AP-free map on `Fin (2 ^ m)` bounded by `3 ^ m`. -/
def cantorFin (m : ℕ) (i : Fin (2 ^ m)) : ℕ :=
  base2To3 i.val

theorem cantorFin_lt (m : ℕ) (i : Fin (2 ^ m)) : cantorFin m i < 3 ^ m := by
  have := base2To3_two_mul_lt i.isLt
  unfold cantorFin
  omega

theorem cantorFin_lt_half (m : ℕ) (i : Fin (2 ^ m)) : cantorFin m i < (3 ^ m + 1) / 2 := by
  have := base2To3_two_mul_lt i.isLt
  unfold cantorFin
  omega

theorem cantorFin_apFree (m : ℕ) : APFreeMap (cantorFin m) := by
  intro i j k
  simp only [cantorFin]
  rw [base2To3_apFree i.val j.val k.val]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Fin.ext h1, Fin.ext h2⟩, fun ⟨h1, h2⟩ => ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩

theorem cantorFin_injective (m : ℕ) : Function.Injective (cantorFin m) :=
  injective_of_apFreeMap (cantorFin_apFree m)

/-- Plug-in `M = N ^ 4` corollary for the explicit `2 ^ m`-element Cantor set (`Fin m → Bool`). -/
theorem accept_cantor_quartic {m d : ℕ} (hN : 160 * 3 ^ m < (3 + d) ^ 4)
    (strict : Bool) (x y z : Fin m → Bool) :
    let N := 3 + d
    Accept (N ^ 4) strict (token (3 ^ m) (N ^ 4) d cantor x y z) (third d) ↔ x = y ∧ y = z :=
  accept_quartic (fun w => cantor_lt w) cantor_apFree hN strict x y z

/-- Plug-in `M = N ^ 4` corollary for the explicit `2 ^ m`-element Cantor set (`Fin (2 ^ m)`). -/
theorem accept_cantorFin_quartic {m d : ℕ} (hN : 160 * 3 ^ m < (3 + d) ^ 4)
    (strict : Bool) (i j k : Fin (2 ^ m)) :
    let N := 3 + d
    Accept (N ^ 4) strict (token (3 ^ m) (N ^ 4) d (cantorFin m) i j k) (third d) ↔ i = j ∧ j = k :=
  accept_quartic (cantorFin_lt m) (cantorFin_apFree m) hN strict i j k

/-- Plug-in `M = N ^ 4` tensor pullback corollary for the explicit `2 ^ m`-element Cantor set. -/
theorem pullback_cantorFin_quartic {K : Type*} [Zero K] [One K]
    {m d : ℕ} (hN : 160 * 3 ^ m < (3 + d) ^ 4) (strict : Bool) :
    let N := 3 + d
    have hm : 40 * scale (3 ^ m) < N ^ 4 := by dsimp only [N]; unfold scale; omega
    pullback3 (label₁Fin (3 ^ m) (N ^ 4) (cantorFin m) (cantorFin_lt m) hm)
        (label₂Fin (3 ^ m) (N ^ 4) (cantorFin m) (cantorFin_lt m) hm)
        (label₃Fin (3 ^ m) (N ^ 4) (cantorFin m) (cantorFin_lt m) hm)
        (acceptTensorFin (N ^ 4) d (padVal (3 ^ m)) strict K) =
      triple (Fin (2 ^ m)) K :=
  (pullback_quartic_eq_triple (cantorFin_lt m) (cantorFin_apFree m) hN strict).1

end Arithmetic.AP

#print axioms Arithmetic.AP.apFreeMap_iff
#print axioms Arithmetic.AP.match_pair_iff
#print axioms Arithmetic.AP.acceptWith_iff
#print axioms Arithmetic.AP.accept_iff
#print axioms Arithmetic.AP.accept_iff_of_injective_threeAPFree
#print axioms Arithmetic.AP.accept_fin_iff
#print axioms Arithmetic.AP.accept_quartic
#print axioms Arithmetic.AP.accept_quartic_of_le_N
#print axioms Arithmetic.AP.accept_quartic_of_le_cube
#print axioms Arithmetic.AP.pullback_acceptFin_eq_zeroSumFin
#print axioms Arithmetic.AP.pullback_zeroSumFin_eq_triple
#print axioms Arithmetic.AP.pullback_acceptFin_eq_triple
#print axioms Arithmetic.AP.fullAcceptTensor_embedRows_eq_triple
#print axioms Arithmetic.AP.triple_eq_sum_zeroSumFin
#print axioms Arithmetic.AP.triple_eq_sum_acceptTensorFin
#print axioms Arithmetic.AP.pullback_quartic_eq_triple
#print axioms Arithmetic.AP.cantor_apFree
#print axioms Arithmetic.AP.base2To3_apFree
#print axioms Arithmetic.AP.accept_cantor_quartic
#print axioms Arithmetic.AP.accept_cantorFin_quartic
#print axioms Arithmetic.AP.pullback_cantorFin_quartic
