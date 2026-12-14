import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
# Three-party exponential DIAGONAL via a single Boolean Match3 rejection

For `n ≥ 1`, padding count `d`, `N = 3*n + 1 + d`, and a sufficiently large modulus `M`
(in particular `M = N^4` for `8 ≤ N`, e.g. `3 ≤ n`), three parties `X, Y, Z : Fin n → Bool`
each emit `n` labels (a `2^n`-element format per party), alongside one designated `target`
label and `d` fixed padding labels, all lying in `(0, M)`.

The single designated `target` row rejects in Match3 — under either reuse (`strict = false`)
or distinct indices (`strict = true`) — if and only if `X = Y ∧ Y = Z`.

Moreover, every zero triple modulo `M` involves `target` (and consists of three distinct rows
with distinct label values), so the Match3 answer bit of every row is completely determined:
- `rowX i` accepts iff `X i ≠ Y i` (comparing `X` to `Y` at the same index),
- `rowZ i` accepts iff `Z i ≠ Y i` (comparing `Z` to `Y` at the same index),
- `rowY i` accepts iff `X i ≠ Y i ∨ Z i ≠ Y i` (any disagreement at index `i`),
- `target` accepts iff `∃ i, X i ≠ Y i ∨ Z i ≠ Y i` (any disagreement),
- `rowPad r` always rejects.
-/

namespace Arithmetic.Reject

abbrev Bits (n : ℕ) := Fin n → Bool

abbrev Rows (n d : ℕ) := Fin n ⊕ (Fin n ⊕ (Fin n ⊕ (Unit ⊕ Fin d)))

def rowX {n d : ℕ} (i : Fin n) : Rows n d := .inl i
def rowY {n d : ℕ} (i : Fin n) : Rows n d := .inr (.inl i)
def rowZ {n d : ℕ} (i : Fin n) : Rows n d := .inr (.inr (.inl i))
def target (n d : ℕ) : Rows n d := .inr (.inr (.inr (.inl ())))
def rowPad {n d : ℕ} (r : Fin d) : Rows n d := .inr (.inr (.inr (.inr r)))

theorem card_rows (n d : ℕ) : Fintype.card (Rows n d) = 3 * n + 1 + d := by
  simp only [Rows, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Bit spacing `h = 4n`. -/
def h (n : ℕ) : ℕ := 4 * n

/-- Base scale `K = 10h = 40n`. -/
def K (n : ℕ) : ℕ := 10 * h n

/-- Party `X` emits `K + i + h * X_i`. -/
def labelX (n : ℕ) (X : Bits n) (i : Fin n) : ℕ :=
  K n + i.val + h n * (X i).toNat

/-- Party `Y` emits `3K - i - h * (1 - Y_i)`. -/
def labelY (n : ℕ) (Y : Bits n) (i : Fin n) : ℕ :=
  3 * K n - i.val - h n * (1 - (Y i).toNat)

/-- Party `Z` emits `K + i + h * Z_i` (may be identical to `X`'s labels). -/
def labelZ (n : ℕ) (Z : Bits n) (i : Fin n) : ℕ :=
  K n + i.val + h n * (Z i).toNat

/-- Full Match3 label assignment on `N = 3n + 1 + d` rows:
`X` and `Z` emit `K + i + h * bit`, `Y` emits `3K - i - h * (1 - Y_i)`,
`target` emits `M - 4K`, and each of the `d` pads emits `13K`. -/
def token {n d : ℕ} (M : ℕ) (X Y Z : Bits n) : Rows n d → ℕ
  | .inl i => labelX n X i
  | .inr (.inl i) => labelY n Y i
  | .inr (.inr (.inl i)) => labelZ n Z i
  | .inr (.inr (.inr (.inl _))) => M - 4 * K n
  | .inr (.inr (.inr (.inr _))) => 13 * K n

@[simp] theorem token_rowX {n d M : ℕ} (X Y Z : Bits n) (i : Fin n) :
    token (d := d) M X Y Z (rowX i) = labelX n X i := rfl

@[simp] theorem token_rowY {n d M : ℕ} (X Y Z : Bits n) (i : Fin n) :
    token (d := d) M X Y Z (rowY i) = labelY n Y i := rfl

@[simp] theorem token_rowZ {n d M : ℕ} (X Y Z : Bits n) (i : Fin n) :
    token (d := d) M X Y Z (rowZ i) = labelZ n Z i := rfl

@[simp] theorem token_target {n d M : ℕ} (X Y Z : Bits n) :
    token M X Y Z (target n d) = M - 4 * K n := rfl

@[simp] theorem token_rowPad {n d M : ℕ} (X Y Z : Bits n) (r : Fin d) :
    token (d := d) M X Y Z (rowPad r) = 13 * K n := rfl

/-! ### Format size `2^n` per party -/

theorem labelX_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (labelX n) := by
  intro X₁ X₂ heq
  funext i
  have hi := congrFun heq i
  simp only [labelX, K, h] at hi
  cases hx₁ : X₁ i <;> cases hx₂ : X₂ i <;> simp_all <;> omega

theorem labelY_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (labelY n) := by
  intro Y₁ Y₂ heq
  funext i
  have hi := congrFun heq i
  have hlt := i.isLt
  simp only [labelY, K, h] at hi
  cases hy₁ : Y₁ i <;> cases hy₂ : Y₂ i <;> simp_all <;> omega

theorem labelZ_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (labelZ n) :=
  labelX_injective hn

theorem card_image_labelX {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.image (labelX n)).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ (labelX_injective hn), Finset.card_univ, card_bits]

theorem card_image_labelY {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.image (labelY n)).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ (labelY_injective hn), Finset.card_univ, card_bits]

theorem card_image_labelZ {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.image (labelZ n)).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ (labelZ_injective hn), Finset.card_univ, card_bits]

theorem token_injective_X {n d M : ℕ} (hn : 1 ≤ n) (Y Z : Bits n) :
    Function.Injective (fun X : Bits n => token (d := d) M X Y Z) := by
  intro X₁ X₂ heq
  apply labelX_injective hn
  funext i
  exact congrFun heq (rowX i)

theorem token_injective_Y {n d M : ℕ} (hn : 1 ≤ n) (X Z : Bits n) :
    Function.Injective (fun Y : Bits n => token (d := d) M X Y Z) := by
  intro Y₁ Y₂ heq
  apply labelY_injective hn
  funext i
  exact congrFun heq (rowY i)

theorem token_injective_Z {n d M : ℕ} (hn : 1 ≤ n) (X Y : Bits n) :
    Function.Injective (fun Z : Bits n => token (d := d) M X Y Z) := by
  intro Z₁ Z₂ heq
  apply labelZ_injective hn
  funext i
  exact congrFun heq (rowZ i)

theorem card_image_token_X {n d M : ℕ} (hn : 1 ≤ n) (Y Z : Bits n) :
    (Finset.univ.image (fun X : Bits n => token (d := d) M X Y Z)).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ (token_injective_X hn Y Z), Finset.card_univ, card_bits]

theorem card_image_token_Y {n d M : ℕ} (hn : 1 ≤ n) (X Z : Bits n) :
    (Finset.univ.image (fun Y : Bits n => token (d := d) M X Y Z)).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ (token_injective_Y hn X Z), Finset.card_univ, card_bits]

theorem card_image_token_Z {n d M : ℕ} (hn : 1 ≤ n) (X Y : Bits n) :
    (Finset.univ.image (fun Z : Bits n => token (d := d) M X Y Z)).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ (token_injective_Z hn X Y), Finset.card_univ, card_bits]

theorem token_injective {n d M : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun p : Bits n × Bits n × Bits n => token (d := d) M p.1 p.2.1 p.2.2) := by
  rintro ⟨X₁, Y₁, Z₁⟩ ⟨X₂, Y₂, Z₂⟩ heq
  have hX : X₁ = X₂ := labelX_injective hn (funext fun i => congrFun heq (rowX i))
  have hY : Y₁ = Y₂ := labelY_injective hn (funext fun i => congrFun heq (rowY i))
  have hZ : Z₁ = Z₂ := labelZ_injective hn (funext fun i => congrFun heq (rowZ i))
  subst hX; subst hY; subst hZ; rfl

/-! ### Value bounds and range `[0, M)` -/

lemma labelX_bounds {n : ℕ} (X : Bits n) (i : Fin n) :
    K n ≤ labelX n X i ∧ labelX n X i < K n + n + h n := by
  have hi := i.isLt
  simp only [labelX, K, h]
  cases X i <;> simp <;> omega

lemma labelZ_bounds {n : ℕ} (Z : Bits n) (i : Fin n) :
    K n ≤ labelZ n Z i ∧ labelZ n Z i < K n + n + h n :=
  labelX_bounds Z i

lemma labelY_bounds {n : ℕ} (Y : Bits n) (i : Fin n) :
    3 * K n - n - h n < labelY n Y i ∧ labelY n Y i ≤ 3 * K n := by
  have hi := i.isLt
  simp only [labelY, K, h]
  cases Y i <;> simp <;> omega

lemma nonTarget_bounds {n d M : ℕ} (X Y Z : Bits n) {u : Rows n d} (hu : u ≠ target n d) :
    K n ≤ token M X Y Z u ∧ (token M X Y Z u ≤ 3 * K n ∨ token M X Y Z u = 13 * K n) := by
  rcases u with i | i | i | u | r
  · have hb := labelX_bounds X i
    simp only [token, K, h] at hb ⊢
    omega
  · have hb := labelY_bounds Y i
    simp only [token, K, h] at hb ⊢
    omega
  · have hb := labelZ_bounds Z i
    simp only [token, K, h] at hb ⊢
    omega
  · cases u
    exact absurd rfl hu
  · exact ⟨by simp only [token, K, h]; omega, .inr rfl⟩

theorem token_pos {n d M : ℕ} (hn : 1 ≤ n) (hm : 13 * K n < M)
    (X Y Z : Bits n) (j : Rows n d) : 0 < token M X Y Z j := by
  by_cases hj : j = target n d
  · subst hj
    simp only [token_target, K, h] at hm ⊢
    omega
  · have hb := nonTarget_bounds (M := M) X Y Z hj
    simp only [K, h] at hb
    omega

theorem range {n d M : ℕ} (hn : 1 ≤ n) (hm : 13 * K n < M)
    (X Y Z : Bits n) (j : Rows n d) : token M X Y Z j < M := by
  by_cases hj : j = target n d
  · subst hj
    simp only [token_target, K, h] at hm ⊢
    omega
  · have hb := nonTarget_bounds (M := M) X Y Z hj
    simp only [K, h] at hb hm
    omega

/-! ### Match3 acceptance and exact classification of zero triples -/

/-- Match3 acceptance for row `t`: exists `j, k` summing with `t` to `0 mod M`,
with distinctness enforced iff `strict = true`. -/
def Accept (M : ℕ) (strict : Bool) {J : Type} (w : J → ℕ) (t : J) : Prop :=
  ∃ j k, (strict = true → j ≠ t ∧ k ≠ t ∧ j ≠ k) ∧ (w t + w j + w k) % M = 0

private lemma mod_eq_zero_cases {M s : ℕ} (hs : s < 3 * M) (he : s % M = 0) :
    s = 0 ∨ s = M ∨ s = 2 * M := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero he
  have hq3 : q < 3 := by
    by_contra hge
    have h3 : 3 ≤ q := Nat.le_of_not_lt hge
    have hmul := Nat.mul_le_mul_left M h3
    omega
  have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases this with rfl | rfl | rfl <;> omega

lemma labelX_add_labelY_eq {n : ℕ} (X Y : Bits n) (i j : Fin n) :
    labelX n X i + labelY n Y j = 4 * K n ↔ i = j ∧ X i ≠ Y i := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · intro heq
    simp only [labelX, labelY, K, h] at heq
    cases hx : X i <;> cases hy : Y j <;> simp_all
    · omega
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      exact ⟨rfl, by simp [hy]⟩
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      exact ⟨rfl, by simp [hy]⟩
    · omega
  · rintro ⟨rfl, hne⟩
    simp only [labelX, labelY, K, h]
    cases hx : X i <;> cases hy : Y i <;> simp_all <;> omega

lemma labelZ_add_labelY_eq {n : ℕ} (Z Y : Bits n) (i j : Fin n) :
    labelZ n Z i + labelY n Y j = 4 * K n ↔ i = j ∧ Z i ≠ Y i :=
  labelX_add_labelY_eq Z Y i j

/-- Non-target pairs `(u, v)` whose labels sum to `4K` (the exact complements of `target`). -/
def ValidPair {n d : ℕ} (X Y Z : Bits n) (u v : Rows n d) : Prop :=
  ∃ i : Fin n,
    (X i ≠ Y i ∧ ((u = rowX i ∧ v = rowY i) ∨ (u = rowY i ∧ v = rowX i))) ∨
    (Z i ≠ Y i ∧ ((u = rowZ i ∧ v = rowY i) ∨ (u = rowY i ∧ v = rowZ i)))

lemma ValidPair.distinct {n d : ℕ} {X Y Z : Bits n} {u v : Rows n d}
    (hp : ValidPair X Y Z u v) :
    u ≠ target n d ∧ v ≠ target n d ∧ u ≠ v := by
  rcases hp with ⟨i, ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ <;>
    simp [rowX, rowY, rowZ, target]

lemma ValidPair.sum_eq {n d M : ℕ} {X Y Z : Bits n} {u v : Rows n d}
    (hp : ValidPair X Y Z u v) :
    token M X Y Z u + token M X Y Z v = 4 * K n := by
  rcases hp with ⟨i, ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
  · exact (labelX_add_labelY_eq X Y i i).2 ⟨rfl, hne⟩
  · rw [Nat.add_comm]; exact (labelX_add_labelY_eq X Y i i).2 ⟨rfl, hne⟩
  · exact (labelZ_add_labelY_eq Z Y i i).2 ⟨rfl, hne⟩
  · rw [Nat.add_comm]; exact (labelZ_add_labelY_eq Z Y i i).2 ⟨rfl, hne⟩

private lemma nonTarget_sum_eq_four_K_iff {n d M : ℕ} (hn : 1 ≤ n)
    (X Y Z : Bits n) {u v : Rows n d} (hu : u ≠ target n d) (hv : v ≠ target n d) :
    token M X Y Z u + token M X Y Z v = 4 * K n ↔ ValidPair X Y Z u v := by
  constructor
  · intro heq
    rcases u with i | i | i | u | r <;> rcases v with j | j | j | v | s
    · have h1 := labelX_bounds X i; have h2 := labelX_bounds X j
      simp only [token, K, h] at heq h1 h2; omega
    · have hxy := (labelX_add_labelY_eq X Y i j).1 heq
      rcases hxy with ⟨rfl, hne⟩
      exact ⟨i, .inl ⟨hne, .inl ⟨rfl, rfl⟩⟩⟩
    · have h1 := labelX_bounds X i; have h2 := labelZ_bounds Z j
      simp only [token, K, h] at heq h1 h2; omega
    · cases v; exact absurd rfl hv
    · have h1 := labelX_bounds X i
      simp only [token, K, h] at heq h1; omega
    · rw [Nat.add_comm] at heq
      have hxy := (labelX_add_labelY_eq X Y j i).1 heq
      rcases hxy with ⟨rfl, hne⟩
      exact ⟨j, .inl ⟨hne, .inr ⟨rfl, rfl⟩⟩⟩
    · have h1 := labelY_bounds Y i; have h2 := labelY_bounds Y j
      simp only [token, K, h] at heq h1 h2; omega
    · rw [Nat.add_comm] at heq
      have hzy := (labelZ_add_labelY_eq Z Y j i).1 heq
      rcases hzy with ⟨rfl, hne⟩
      exact ⟨j, .inr ⟨hne, .inr ⟨rfl, rfl⟩⟩⟩
    · cases v; exact absurd rfl hv
    · have h1 := labelY_bounds Y i
      simp only [token, K, h] at heq h1; omega
    · have h1 := labelZ_bounds Z i; have h2 := labelX_bounds X j
      simp only [token, K, h] at heq h1 h2; omega
    · have hzy := (labelZ_add_labelY_eq Z Y i j).1 heq
      rcases hzy with ⟨rfl, hne⟩
      exact ⟨i, .inr ⟨hne, .inl ⟨rfl, rfl⟩⟩⟩
    · have h1 := labelZ_bounds Z i; have h2 := labelZ_bounds Z j
      simp only [token, K, h] at heq h1 h2; omega
    · cases v; exact absurd rfl hv
    · have h1 := labelZ_bounds Z i
      simp only [token, K, h] at heq h1; omega
    · cases u; exact absurd rfl hu
    · cases u; exact absurd rfl hu
    · cases u; exact absurd rfl hu
    · cases u; exact absurd rfl hu
    · cases u; exact absurd rfl hu
    · have h2 := labelX_bounds X j
      simp only [token, K, h] at heq h2; omega
    · have h2 := labelY_bounds Y j
      simp only [token, K, h] at heq h2; omega
    · have h2 := labelZ_bounds Z j
      simp only [token, K, h] at heq h2; omega
    · cases v; exact absurd rfl hv
    · simp only [token, K, h] at heq; omega
  · exact ValidPair.sum_eq

private lemma two_targets_ne_zero {n d M : ℕ} (hn : 1 ≤ n) (hm : 13 * K n < M)
    (X Y Z : Bits n) (u : Rows n d) :
    (token M X Y Z (target n d) + token M X Y Z (target n d) + token M X Y Z u) % M ≠ 0 := by
  intro he
  have hlt : token M X Y Z (target n d) + token M X Y Z (target n d) + token M X Y Z u < 3 * M := by
    have h1 := range hn hm X Y Z (target n d)
    have h2 := range hn hm X Y Z u
    omega
  have hcases := mod_eq_zero_cases hlt he
  by_cases hu : u = target n d
  · subst hu
    simp only [token_target, K, h] at hcases hm
    omega
  · have hb := nonTarget_bounds (M := M) X Y Z hu
    simp only [token_target, K, h] at hcases hb hm
    omega

theorem target_pair_zero_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 22 * K n < M)
    (X Y Z : Bits n) (u v : Rows n d) :
    (token M X Y Z (target n d) + token M X Y Z u + token M X Y Z v) % M = 0 ↔
      ValidPair X Y Z u v := by
  have hm13 : 13 * K n < M := by omega
  constructor
  · intro he
    by_cases hu : u = target n d
    · subst hu
      exact absurd he (two_targets_ne_zero hn hm13 X Y Z v)
    · by_cases hv : v = target n d
      · subst hv
        have he' : (token M X Y Z (target n d) + token M X Y Z (target n d) +
            token M X Y Z u) % M = 0 := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
        exact absurd he' (two_targets_ne_zero hn hm13 X Y Z u)
      · have hbu := nonTarget_bounds (M := M) X Y Z hu
        have hbv := nonTarget_bounds (M := M) X Y Z hv
        have hlt : token M X Y Z (target n d) + token M X Y Z u + token M X Y Z v < 3 * M := by
          have h1 := range hn hm13 X Y Z (target n d)
          have h2 := range hn hm13 X Y Z u
          have h3 := range hn hm13 X Y Z v
          omega
        have hcases := mod_eq_zero_cases hlt he
        have hsum : token M X Y Z u + token M X Y Z v = 4 * K n := by
          simp only [token_target, K, h] at hcases hbu hbv hm ⊢
          omega
        exact (nonTarget_sum_eq_four_K_iff hn X Y Z hu hv).1 hsum
  · intro hp
    have hsum := hp.sum_eq (M := M)
    simp only [token_target]
    rw [show M - 4 * K n + token M X Y Z u + token M X Y Z v = M by
      simp only [K, h] at hm hsum ⊢; omega, Nat.mod_self]

/-- Every zero triple modulo `M` involves the designated `target` row. -/
theorem zero_triple_involves_target {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (X Y Z : Bits n) (a b c : Rows n d)
    (he : (token M X Y Z a + token M X Y Z b + token M X Y Z c) % M = 0) :
    a = target n d ∨ b = target n d ∨ c = target n d := by
  by_contra hnone
  have ha : a ≠ target n d := fun h' => hnone (.inl h')
  have hb : b ≠ target n d := fun h' => hnone (.inr (.inl h'))
  have hc : c ≠ target n d := fun h' => hnone (.inr (.inr h'))
  have hba := nonTarget_bounds (M := M) X Y Z ha
  have hbb := nonTarget_bounds (M := M) X Y Z hb
  have hbc := nonTarget_bounds (M := M) X Y Z hc
  have hpos : 0 < token M X Y Z a + token M X Y Z b + token M X Y Z c := by
    simp only [K, h] at hba hbb hbc; omega
  have hlt : token M X Y Z a + token M X Y Z b + token M X Y Z c < M := by
    simp only [K, h] at hba hbb hbc hm; omega
  rw [Nat.mod_eq_of_lt hlt] at he
  omega

/-- Exact characterization of all zero triples modulo `M`. -/
theorem zero_triple_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (X Y Z : Bits n) (a b c : Rows n d) :
    (token M X Y Z a + token M X Y Z b + token M X Y Z c) % M = 0 ↔
      (a = target n d ∧ ValidPair X Y Z b c) ∨
      (b = target n d ∧ ValidPair X Y Z a c) ∨
      (c = target n d ∧ ValidPair X Y Z a b) := by
  have hm22 : 22 * K n < M := by omega
  constructor
  · intro he
    rcases zero_triple_involves_target hn hm X Y Z a b c he with rfl | rfl | rfl
    · exact .inl ⟨rfl, (target_pair_zero_iff hn hm22 X Y Z b c).1 he⟩
    · have he' : (token M X Y Z (target n d) + token M X Y Z a + token M X Y Z c) % M = 0 := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
      exact .inr (.inl ⟨rfl, (target_pair_zero_iff hn hm22 X Y Z a c).1 he'⟩)
    · have he' : (token M X Y Z (target n d) + token M X Y Z a + token M X Y Z b) % M = 0 := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
      exact .inr (.inr ⟨rfl, (target_pair_zero_iff hn hm22 X Y Z a b).1 he'⟩)
  · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩)
    · exact (target_pair_zero_iff hn hm22 X Y Z b c).2 hp
    · have he := (target_pair_zero_iff hn hm22 X Y Z a c).2 hp
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
    · have he := (target_pair_zero_iff hn hm22 X Y Z a b).2 hp
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

/-- Every zero triple automatically consists of three pairwise distinct rows. -/
theorem zero_triple_distinct {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (X Y Z : Bits n) (a b c : Rows n d)
    (he : (token M X Y Z a + token M X Y Z b + token M X Y Z c) % M = 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases (zero_triple_iff hn hm X Y Z a b c).1 he with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · rcases hp.distinct with ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h2.symm, h3⟩
  · rcases hp.distinct with ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2.symm⟩
  · rcases hp.distinct with ⟨h1, h2, h3⟩
    exact ⟨h3, h1, h2⟩

private lemma validPair_values_distinct {n d M : ℕ} (hn : 1 ≤ n) (hm : 13 * K n < M)
    {X Y Z : Bits n} {u v : Rows n d} (hp : ValidPair X Y Z u v) :
    token M X Y Z (target n d) ≠ token M X Y Z u ∧
    token M X Y Z (target n d) ≠ token M X Y Z v ∧
    token M X Y Z u ≠ token M X Y Z v := by
  rcases hp with ⟨i, ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
  · have hx := labelX_bounds X i; have hy := labelY_bounds Y i
    simp only [token_target, token_rowX, token_rowY, K, h] at hx hy hm ⊢; omega
  · have hx := labelX_bounds X i; have hy := labelY_bounds Y i
    simp only [token_target, token_rowX, token_rowY, K, h] at hx hy hm ⊢; omega
  · have hz := labelZ_bounds Z i; have hy := labelY_bounds Y i
    simp only [token_target, token_rowZ, token_rowY, K, h] at hz hy hm ⊢; omega
  · have hz := labelZ_bounds Z i; have hy := labelY_bounds Y i
    simp only [token_target, token_rowZ, token_rowY, K, h] at hz hy hm ⊢; omega

/-- Every zero triple also has three pairwise distinct label values. -/
theorem zero_triple_values_distinct {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (X Y Z : Bits n) (a b c : Rows n d)
    (he : (token M X Y Z a + token M X Y Z b + token M X Y Z c) % M = 0) :
    token M X Y Z a ≠ token M X Y Z b ∧
    token M X Y Z a ≠ token M X Y Z c ∧
    token M X Y Z b ≠ token M X Y Z c := by
  have hm13 : 13 * K n < M := by omega
  rcases (zero_triple_iff hn hm X Y Z a b c).1 he with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · exact validPair_values_distinct hn hm13 hp
  · rcases validPair_values_distinct hn hm13 hp with ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h3, h2⟩
  · rcases validPair_values_distinct hn hm13 hp with ⟨h1, h2, h3⟩
    exact ⟨h3, h1.symm, h2.symm⟩

/-! ### Target rejection = three-party DIAGONAL (`X = Y ∧ Y = Z`) -/

theorem accept_target_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 22 * K n < M)
    (strict : Bool) (X Y Z : Bits n) :
    Accept M strict (token (d := d) M X Y Z) (target n d) ↔
      ∃ i : Fin n, X i ≠ Y i ∨ Z i ≠ Y i := by
  constructor
  · rintro ⟨j, k, _, he⟩
    rcases (target_pair_zero_iff hn hm X Y Z j k).1 he with ⟨i, ⟨hne, _⟩ | ⟨hne, _⟩⟩
    · exact ⟨i, .inl hne⟩
    · exact ⟨i, .inr hne⟩
  · rintro ⟨i, hne | hne⟩
    · refine ⟨rowX i, rowY i, fun _ => by simp [rowX, rowY, target], ?_⟩
      exact (target_pair_zero_iff hn hm X Y Z (rowX i) (rowY i)).2
        ⟨i, .inl ⟨hne, .inl ⟨rfl, rfl⟩⟩⟩
    · refine ⟨rowZ i, rowY i, fun _ => by simp [rowZ, rowY, target], ?_⟩
      exact (target_pair_zero_iff hn hm X Y Z (rowZ i) (rowY i)).2
        ⟨i, .inr ⟨hne, .inl ⟨rfl, rfl⟩⟩⟩

/-- Main theorem: the designated `target` rejects iff `X = Y ∧ Y = Z`,
equivalently for either reuse (`strict = false`) or strict distinctness (`strict = true`). -/
theorem reject_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 22 * K n < M)
    (strict : Bool) (X Y Z : Bits n) :
    ¬ Accept M strict (token (d := d) M X Y Z) (target n d) ↔ X = Y ∧ Y = Z := by
  rw [accept_target_iff hn hm strict X Y Z]
  constructor
  · intro hno
    constructor
    · funext i
      by_contra hne
      exact hno ⟨i, .inl hne⟩
    · funext i
      by_contra hne
      exact hno ⟨i, .inr (Ne.symm hne)⟩
  · rintro ⟨rfl, rfl⟩ ⟨i, hne | hne⟩ <;> exact hne rfl

/-- Globally, no zero triple exists anywhere in the table iff `X = Y ∧ Y = Z`. -/
theorem no_zero_triple_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (X Y Z : Bits n) :
    (¬ ∃ a b c : Rows n d,
        (token M X Y Z a + token M X Y Z b + token M X Y Z c) % M = 0) ↔
      X = Y ∧ Y = Z := by
  have hm22 : 22 * K n < M := by omega
  rw [← reject_iff (d := d) hn hm22 false X Y Z]
  constructor
  · rintro hno ⟨j, k, _, he⟩
    exact hno ⟨target n d, j, k, he⟩
  · rintro hno ⟨a, b, c, he⟩
    rcases (zero_triple_iff hn hm X Y Z a b c).1 he with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · exact hno ⟨b, c, (fun h' => by cases h'), (target_pair_zero_iff hn hm22 X Y Z b c).2 hp⟩
    · exact hno ⟨a, c, (fun h' => by cases h'), (target_pair_zero_iff hn hm22 X Y Z a c).2 hp⟩
    · exact hno ⟨a, b, (fun h' => by cases h'), (target_pair_zero_iff hn hm22 X Y Z a b).2 hp⟩

/-! ### Exact Match3 answer bit for every row -/

/-- Strict and reuse Match3 acceptance agree on every row. -/
theorem accept_strict_iff_reuse {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (X Y Z : Bits n) (t : Rows n d) :
    Accept M true (token M X Y Z) t ↔ Accept M false (token M X Y Z) t := by
  constructor
  · rintro ⟨j, k, _, he⟩
    exact ⟨j, k, (fun h' => by cases h'), he⟩
  · rintro ⟨j, k, _, he⟩
    rcases zero_triple_distinct hn hm X Y Z t j k he with ⟨h1, h2, h3⟩
    exact ⟨j, k, fun _ => ⟨h1.symm, h2.symm, h3⟩, he⟩

/-- Each `X`-row accepts iff `X i` disagrees with `Y i` at the same index `i`. -/
theorem accept_rowX_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (strict : Bool) (X Y Z : Bits n) (i : Fin n) :
    Accept M strict (token (d := d) M X Y Z) (rowX i) ↔ X i ≠ Y i := by
  constructor
  · rintro ⟨j, k, _, he⟩
    rcases (zero_triple_iff hn hm X Y Z (rowX i) j k).1 he with ⟨h0, _⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · simp [rowX, target] at h0
    · rcases hp with ⟨l, ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
      · cases h1; exact hne
      · simp [rowX, rowY] at h1
      · simp [rowX, rowZ] at h1
      · simp [rowX, rowY] at h1
    · rcases hp with ⟨l, ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
      · cases h1; exact hne
      · simp [rowX, rowY] at h1
      · simp [rowX, rowZ] at h1
      · simp [rowX, rowY] at h1
  · intro hne
    refine ⟨rowY i, target n d, fun _ => by simp [rowX, rowY, target], ?_⟩
    exact (zero_triple_iff hn hm X Y Z (rowX i) (rowY i) (target n d)).2
      (.inr (.inr ⟨rfl, ⟨i, .inl ⟨hne, .inl ⟨rfl, rfl⟩⟩⟩⟩))

/-- Each `Z`-row accepts iff `Z i` disagrees with `Y i` at the same index `i`. -/
theorem accept_rowZ_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (strict : Bool) (X Y Z : Bits n) (i : Fin n) :
    Accept M strict (token (d := d) M X Y Z) (rowZ i) ↔ Z i ≠ Y i := by
  constructor
  · rintro ⟨j, k, _, he⟩
    rcases (zero_triple_iff hn hm X Y Z (rowZ i) j k).1 he with ⟨h0, _⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · simp [rowZ, target] at h0
    · rcases hp with ⟨l, ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
      · simp [rowZ, rowX] at h1
      · simp [rowZ, rowY] at h1
      · cases h1; exact hne
      · simp [rowZ, rowY] at h1
    · rcases hp with ⟨l, ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
      · simp [rowZ, rowX] at h1
      · simp [rowZ, rowY] at h1
      · cases h1; exact hne
      · simp [rowZ, rowY] at h1
  · intro hne
    refine ⟨rowY i, target n d, fun _ => by simp [rowZ, rowY, target], ?_⟩
    exact (zero_triple_iff hn hm X Y Z (rowZ i) (rowY i) (target n d)).2
      (.inr (.inr ⟨rfl, ⟨i, .inr ⟨hne, .inl ⟨rfl, rfl⟩⟩⟩⟩))

/-- Each `Y`-row accepts iff either `X i` or `Z i` disagrees with `Y i` at index `i`. -/
theorem accept_rowY_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (strict : Bool) (X Y Z : Bits n) (i : Fin n) :
    Accept M strict (token (d := d) M X Y Z) (rowY i) ↔ X i ≠ Y i ∨ Z i ≠ Y i := by
  constructor
  · rintro ⟨j, k, _, he⟩
    rcases (zero_triple_iff hn hm X Y Z (rowY i) j k).1 he with ⟨h0, _⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · simp [rowY, target] at h0
    · rcases hp with ⟨l, ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
      · simp [rowY, rowX] at h1
      · cases h1; exact .inl hne
      · simp [rowY, rowZ] at h1
      · cases h1; exact .inr hne
    · rcases hp with ⟨l, ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨hne, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
      · simp [rowY, rowX] at h1
      · cases h1; exact .inl hne
      · simp [rowY, rowZ] at h1
      · cases h1; exact .inr hne
  · rintro (hne | hne)
    · refine ⟨rowX i, target n d, fun _ => by simp [rowX, rowY, target], ?_⟩
      exact (zero_triple_iff hn hm X Y Z (rowY i) (rowX i) (target n d)).2
        (.inr (.inr ⟨rfl, ⟨i, .inl ⟨hne, .inr ⟨rfl, rfl⟩⟩⟩⟩))
    · refine ⟨rowZ i, target n d, fun _ => by simp [rowZ, rowY, target], ?_⟩
      exact (zero_triple_iff hn hm X Y Z (rowY i) (rowZ i) (target n d)).2
        (.inr (.inr ⟨rfl, ⟨i, .inr ⟨hne, .inr ⟨rfl, rfl⟩⟩⟩⟩))

theorem reject_rowY_iff {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (strict : Bool) (X Y Z : Bits n) (i : Fin n) :
    ¬ Accept M strict (token (d := d) M X Y Z) (rowY i) ↔ X i = Y i ∧ Y i = Z i := by
  rw [accept_rowY_iff hn hm strict X Y Z i]
  cases X i <;> cases Y i <;> cases Z i <;> simp

/-- Every padding row always rejects. -/
theorem reject_rowPad {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (strict : Bool) (X Y Z : Bits n) (r : Fin d) :
    ¬ Accept M strict (token (d := d) M X Y Z) (rowPad r) := by
  rintro ⟨j, k, _, he⟩
  rcases (zero_triple_iff hn hm X Y Z (rowPad r) j k).1 he with ⟨h0, _⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · simp [rowPad, target] at h0
  · rcases hp with ⟨l, ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩ <;>
      simp [rowPad, rowX, rowY, rowZ] at h1
  · rcases hp with ⟨l, ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩ <;>
      simp [rowPad, rowX, rowY, rowZ] at h1

/-- Each `X`-row's bit is determined by comparing `X i` to `Y i` at the same index. -/
theorem rowX_bit_determined {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (strict : Bool) (X Y Z : Bits n) (i : Fin n) (ans : Bool)
    (hans : ans = true ↔ Accept M strict (token (d := d) M X Y Z) (rowX i)) :
    X i = xor (Y i) ans := by
  rw [accept_rowX_iff hn hm strict X Y Z i] at hans
  cases hx : X i <;> cases hy : Y i <;> cases hans' : ans <;> simp_all

/-- Each `Z`-row's bit is determined by comparing `Z i` to `Y i` at the same index. -/
theorem rowZ_bit_determined {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (strict : Bool) (X Y Z : Bits n) (i : Fin n) (ans : Bool)
    (hans : ans = true ↔ Accept M strict (token (d := d) M X Y Z) (rowZ i)) :
    Z i = xor (Y i) ans := by
  rw [accept_rowZ_iff hn hm strict X Y Z i] at hans
  cases hz : Z i <;> cases hy : Y i <;> cases hans' : ans <;> simp_all

/-- Computable Boolean specification of the Match3 answer bit on every row. -/
def expectedBit {n d : ℕ} (X Y Z : Bits n) : Rows n d → Bool
  | .inl i => X i != Y i
  | .inr (.inl i) => (X i != Y i) || (Z i != Y i)
  | .inr (.inr (.inl i)) => Z i != Y i
  | .inr (.inr (.inr (.inl _))) => decide (∃ i : Fin n, X i ≠ Y i ∨ Z i ≠ Y i)
  | .inr (.inr (.inr (.inr _))) => false

@[simp] theorem expectedBit_rowX {n d : ℕ} (X Y Z : Bits n) (i : Fin n) :
    expectedBit (d := d) X Y Z (rowX i) = (X i != Y i) := rfl

@[simp] theorem expectedBit_rowY {n d : ℕ} (X Y Z : Bits n) (i : Fin n) :
    expectedBit (d := d) X Y Z (rowY i) = ((X i != Y i) || (Z i != Y i)) := rfl

@[simp] theorem expectedBit_rowZ {n d : ℕ} (X Y Z : Bits n) (i : Fin n) :
    expectedBit (d := d) X Y Z (rowZ i) = (Z i != Y i) := rfl

@[simp] theorem expectedBit_target {n d : ℕ} (X Y Z : Bits n) :
    expectedBit X Y Z (target n d) = decide (∃ i : Fin n, X i ≠ Y i ∨ Z i ≠ Y i) := rfl

@[simp] theorem expectedBit_rowPad {n d : ℕ} (X Y Z : Bits n) (r : Fin d) :
    expectedBit (d := d) X Y Z (rowPad r) = false := rfl

theorem accept_iff_expectedBit {n d M : ℕ} (hn : 1 ≤ n) (hm : 39 * K n < M)
    (strict : Bool) (X Y Z : Bits n) (t : Rows n d) :
    Accept M strict (token M X Y Z) t ↔ expectedBit X Y Z t = true := by
  have hm22 : 22 * K n < M := by omega
  rcases t with i | i | i | u | r
  · rw [show (Sum.inl i : Rows n d) = rowX i from rfl, accept_rowX_iff hn hm strict X Y Z i]
    simp
  · rw [show (Sum.inr (.inl i) : Rows n d) = rowY i from rfl, accept_rowY_iff hn hm strict X Y Z i]
    simp
  · rw [show (Sum.inr (.inr (.inl i)) : Rows n d) = rowZ i from rfl,
      accept_rowZ_iff hn hm strict X Y Z i]
    simp
  · cases u
    rw [show (Sum.inr (.inr (.inr (.inl ()))) : Rows n d) = target n d from rfl,
      accept_target_iff hn hm22 strict X Y Z]
    simp
  · rw [show (Sum.inr (.inr (.inr (.inr r))) : Rows n d) = rowPad r from rfl]
    simp [reject_rowPad hn hm strict X Y Z r]

/-! ### Quartic modulus `M = N^4` (`N = 3n + 1 + d`) -/

lemma quartic {n d : ℕ} (hN : 8 ≤ 3 * n + 1 + d) :
    39 * K n < (3 * n + 1 + d) ^ 4 := by
  set N := 3 * n + 1 + d
  have hK : 39 * K n = 1560 * n := by simp only [K, h]; omega
  rw [hK]
  by_cases h8 : N = 8
  · rw [h8]
    have : n ≤ 2 := by omega
    omega
  · have h9 : 9 ≤ N := by omega
    have hcube : 729 ≤ N ^ 3 :=
      le_trans (by decide : 729 ≤ 9 ^ 3) (Nat.pow_le_pow_left h9 3)
    have hpow : N ^ 4 = N ^ 3 * N := Nat.pow_succ N 3
    have hmul : 520 * N < N ^ 3 * N :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

lemma quartic_of_three_le {n d : ℕ} (hn : 3 ≤ n) :
    39 * K n < (3 * n + 1 + d) ^ 4 :=
  quartic (by omega)

theorem range_quartic {n d : ℕ} (hn : 1 ≤ n) (hN : 8 ≤ 3 * n + 1 + d)
    (X Y Z : Bits n) (j : Rows n d) :
    let N := 3 * n + 1 + d
    token (N ^ 4) X Y Z j < N ^ 4 :=
  range hn (lt_of_le_of_lt (by omega) (quartic hN)) X Y Z j

theorem reject_quartic {n d : ℕ} (hn : 1 ≤ n) (hN : 8 ≤ 3 * n + 1 + d)
    (strict : Bool) (X Y Z : Bits n) :
    let N := 3 * n + 1 + d
    ¬ Accept (N ^ 4) strict (token (N ^ 4) X Y Z) (target n d) ↔ X = Y ∧ Y = Z :=
  reject_iff hn (lt_of_le_of_lt (by omega) (quartic hN)) strict X Y Z

theorem zero_triple_involves_target_quartic {n d : ℕ} (hn : 1 ≤ n) (hN : 8 ≤ 3 * n + 1 + d)
    (X Y Z : Bits n) (a b c : Rows n d) :
    let N := 3 * n + 1 + d
    (token (N ^ 4) X Y Z a + token (N ^ 4) X Y Z b + token (N ^ 4) X Y Z c) % N ^ 4 = 0 →
      a = target n d ∨ b = target n d ∨ c = target n d :=
  zero_triple_involves_target hn (quartic hN) X Y Z a b c

theorem accept_iff_expectedBit_quartic {n d : ℕ} (hn : 1 ≤ n) (hN : 8 ≤ 3 * n + 1 + d)
    (strict : Bool) (X Y Z : Bits n) (t : Rows n d) :
    let N := 3 * n + 1 + d
    Accept (N ^ 4) strict (token (N ^ 4) X Y Z) t ↔ expectedBit X Y Z t = true :=
  accept_iff_expectedBit hn (quartic hN) strict X Y Z t

end Arithmetic.Reject
