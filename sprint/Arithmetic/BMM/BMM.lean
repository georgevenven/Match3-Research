import Mathlib.Data.Fintype.Card

/-!
# Unpadded Boolean Matrix Multiplication Embedding into Match3

For `t ≥ 2` (and in particular `t ≥ 4`), set:
- `N = 3 * t ^ 2` (no padding rows),
- `M = N ^ 4 = 81 * t ^ 8`,
- `K = 4 * t ^ 3`.

Given Boolean `t × t` matrices `X, Y : Fin t × Fin t → Bool`, the `N = 3 * t ^ 2` rows are:
- `Row.left (a, i)`: `K + 2 * t * a + i` if `X (a, i) = true`, else `7 * K + 2 * t * a + i`;
- `Row.right (j, b)`: `3 * K + 2 * t ^ 2 * b - j` if `Y (j, b) = true`, else `10 * K + 2 * t ^ 2 * b - j`;
- `Row.target (r, s)` (public, independent of `X, Y`): `M - 4 * K - (2 * t * r + 2 * t ^ 2 * s)`.

## Main results

1. **Nat subtraction safety & range**: Every subtraction is non-truncating (`right_sub_safe`,
   `target_sub_safe`), and every row label lies strictly in `(0, M)` (`label_range`,
   `labelFin_range`).
2. **Injectivity**: For fixed `X, Y`, all `3 * t ^ 2` row labels are pairwise distinct
   (`label_injective`, `labelFin_injective`), and the encoding is also injective in `(X, Y)`
   (`label_injective_matrices`).
3. **Exact zero-triple classification**: Under `32 * K t < M` (in particular `M = (3 * t ^ 2) ^ 4`
   for all `2 ≤ t`), `(w u + w v + w r) % M = 0` holds iff `(u, v, w)` is a permutation of
   `(.left (a, i), .right (i, b), .target (a, b))` with `X (a, i) = true ∧ Y (i, b) = true`
   (`zero_triple_iff`). Every zero-sum triple sums literally to `M` and has pairwise distinct
   rows, so strict and reuse Match3 coincide on every row (`accept_strict_iff_reuse`).
4. **Target and all-row Match3 characterizations**:
   - `accept_target_iff`: target `(a, b)` accepts (under either `strict = true` or `strict = false`)
     iff `∃ i : Fin t, X (a, i) = true ∧ Y (i, b) = true`.
   - `accept_left_iff`, `accept_right_iff`, `accept_all_rows_iff`: exact characterization on all
     `3 * t ^ 2` rows.
5. **Singleton specialization**:
   - `accept_target_singleton_iff`: for `X = singleton x`, `Y = singleton y`, target `z` accepts
     iff `x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2` (with `Fin (N t)` and `4 ≤ t` corollaries).
-/

namespace Arithmetic.BMM

/-! ### 1. Parameters, matrices, rows, and cardinalities -/

/-- Number of rows in the unpadded BMM embedding: `N(t) = 3 * t ^ 2`. -/
def N (t : ℕ) : ℕ := 3 * t ^ 2

/-- Quartic Match3 modulus: `M(t) = N(t) ^ 4 = 81 * t ^ 8`. -/
def M (t : ℕ) : ℕ := (N t) ^ 4

/-- Band scale parameter: `K(t) = 4 * t ^ 3`. -/
def K (t : ℕ) : ℕ := 4 * t ^ 3

/-- Boolean `t × t` matrix as a function on product pairs `Fin t × Fin t`. -/
abbrev BoolMatrix (t : ℕ) := Fin t × Fin t → Bool

/-- Boolean matrix product predicate at entry `z = (a, b)`. -/
def BoolProd {t : ℕ} (X Y : BoolMatrix t) (z : Fin t × Fin t) : Prop :=
  ∃ i : Fin t, X (z.1, i) = true ∧ Y (i, z.2) = true

/-- Singleton Boolean matrix equal to `true` solely at position `x`. -/
def singleton {t : ℕ} (x : Fin t × Fin t) : BoolMatrix t :=
  fun p => decide (p = x)

theorem singleton_apply {t : ℕ} (x p : Fin t × Fin t) :
    singleton x p = true ↔ p = x := by
  simp [singleton]

theorem boolProd_singleton_iff {t : ℕ} (x y z : Fin t × Fin t) :
    BoolProd (singleton x) (singleton y) z ↔ x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 := by
  constructor
  · rintro ⟨i, hx, hy⟩
    rw [singleton_apply] at hx hy
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    rcases z with ⟨z1, z2⟩
    cases hx
    cases hy
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x.2, ?_, ?_⟩
    · rw [singleton_apply]
      exact Prod.ext h1.symm rfl
    · rw [singleton_apply]
      exact Prod.ext h2 h3.symm

/-- The `3 * t ^ 2` unpadded rows: `t ^ 2` left, `t ^ 2` right, and `t ^ 2` public target rows. -/
inductive Row (t : ℕ)
  | left (p : Fin t × Fin t)
  | right (p : Fin t × Fin t)
  | target (p : Fin t × Fin t)
  deriving DecidableEq

private lemma nat_sq (t : ℕ) : t ^ 2 = t * t := by
  rw [Nat.pow_succ, Nat.pow_one]

private lemma factor_offset (t a b : ℕ) :
    2 * t * a + 2 * t ^ 2 * b = (2 * t) * (a + t * b) := by
  rw [Nat.mul_add, nat_sq, ← Nat.mul_assoc 2 t t, Nat.mul_assoc (2 * t) t b]

private lemma pairIdx_lt {t : ℕ} (p : Fin t × Fin t) :
    p.1.val * t + p.2.val < t ^ 2 := by
  have h1 : p.1.val + 1 ≤ t := p.1.isLt
  have h2 : p.2.val < t := p.2.isLt
  have hmul : (p.1.val + 1) * t ≤ t * t := Nat.mul_le_mul_right t h1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [nat_sq]
  omega

private lemma pos_of_lt_sq {t k : ℕ} (hk : k < t ^ 2) : 0 < t := by
  cases t with
  | zero => simp at hk
  | succ t => exact Nat.succ_pos t

private lemma div_lt_of_lt_sq {t k : ℕ} (hk : k < t ^ 2) : k / t < t := by
  have ht : 0 < t := pos_of_lt_sq hk
  rw [Nat.div_lt_iff_lt_mul ht, ← nat_sq]
  exact hk

/-- Explicit constructive bijection between `Row t` and `Fin (N t)`. -/
def rowEquivFin (t : ℕ) : Row t ≃ Fin (N t) where
  toFun
    | .left p => ⟨p.1.val * t + p.2.val, by
        have := pairIdx_lt p; dsimp [N]; omega⟩
    | .right p => ⟨t ^ 2 + (p.1.val * t + p.2.val), by
        have := pairIdx_lt p; dsimp [N]; omega⟩
    | .target p => ⟨2 * t ^ 2 + (p.1.val * t + p.2.val), by
        have := pairIdx_lt p; dsimp [N]; omega⟩
  invFun u :=
    if h1 : u.val < t ^ 2 then
      .left (⟨u.val / t, div_lt_of_lt_sq h1⟩, ⟨u.val % t, Nat.mod_lt _ (pos_of_lt_sq h1)⟩)
    else if h2 : u.val < 2 * t ^ 2 then
      let r := u.val - t ^ 2
      have hr : r < t ^ 2 := by omega
      .right (⟨r / t, div_lt_of_lt_sq hr⟩, ⟨r % t, Nat.mod_lt _ (pos_of_lt_sq hr)⟩)
    else
      let r := u.val - 2 * t ^ 2
      have hr : r < t ^ 2 := by have := u.isLt; dsimp [N] at this; omega
      .target (⟨r / t, div_lt_of_lt_sq hr⟩, ⟨r % t, Nat.mod_lt _ (pos_of_lt_sq hr)⟩)
  left_inv := by
    intro r
    rcases r with ⟨a, i⟩ | ⟨j, b⟩ | ⟨x, y⟩
    · have hp := pairIdx_lt (a, i)
      have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
      simp only [dif_pos hp]
      congr 1
      apply Prod.ext <;> apply Fin.ext
      · dsimp
        rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      · dsimp
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    · have hp : j.val * t + b.val < t ^ 2 := pairIdx_lt (j, b)
      have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have h1 : ¬ (t ^ 2 + (j.val * t + b.val) < t ^ 2) := by omega
      have h2 : t ^ 2 + (j.val * t + b.val) < 2 * t ^ 2 := by omega
      simp only [dif_neg h1, dif_pos h2, Nat.add_sub_cancel_left]
      congr 1
      apply Prod.ext <;> apply Fin.ext
      · dsimp
        rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      · dsimp
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    · have hp : x.val * t + y.val < t ^ 2 := pairIdx_lt (x, y)
      have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
      have h1 : ¬ (2 * t ^ 2 + (x.val * t + y.val) < t ^ 2) := by omega
      have h2 : ¬ (2 * t ^ 2 + (x.val * t + y.val) < 2 * t ^ 2) := by omega
      simp only [dif_neg h1, dif_neg h2, Nat.add_sub_cancel_left]
      congr 1
      apply Prod.ext <;> apply Fin.ext
      · dsimp
        rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
      · dsimp
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
  right_inv := by
    intro u
    by_cases h1 : u.val < t ^ 2
    · simp only [dif_pos h1]
      apply Fin.ext
      dsimp
      rw [Nat.mul_comm, Nat.div_add_mod]
    · by_cases h2 : u.val < 2 * t ^ 2
      · simp only [dif_neg h1, dif_pos h2]
        apply Fin.ext
        dsimp
        have hd : (u.val - t ^ 2) / t * t + (u.val - t ^ 2) % t = u.val - t ^ 2 := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        omega
      · simp only [dif_neg h1, dif_neg h2]
        apply Fin.ext
        dsimp
        have hd : (u.val - 2 * t ^ 2) / t * t + (u.val - 2 * t ^ 2) % t = u.val - 2 * t ^ 2 := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        omega

instance instFintypeRow (t : ℕ) : Fintype (Row t) :=
  Fintype.ofEquiv (Fin (N t)) (rowEquivFin t).symm

theorem card_row (t : ℕ) : Fintype.card (Row t) = N t := by
  rw [Fintype.card_congr (rowEquivFin t), Fintype.card_fin]

/-! ### 2. Row labels, modulus scale, and Nat subtraction safety -/

/-- Left label for `(a, i)`: `K + 2*t*a + i` when `X (a, i) = true`, else `7*K + 2*t*a + i`. -/
def leftLabel (t : ℕ) (X : BoolMatrix t) (p : Fin t × Fin t) : ℕ :=
  if X p then
    K t + 2 * t * p.1.val + p.2.val
  else
    7 * K t + 2 * t * p.1.val + p.2.val

/-- Right label for `(j, b)`: `3*K + 2*t^2*b - j` when `Y (j, b) = true`, else `10*K + 2*t^2*b - j`. -/
def rightLabel (t : ℕ) (Y : BoolMatrix t) (p : Fin t × Fin t) : ℕ :=
  if Y p then
    3 * K t + 2 * t ^ 2 * p.2.val - p.1.val
  else
    10 * K t + 2 * t ^ 2 * p.2.val - p.1.val

/-- Public target label for `(r, s)` at modulus `M`: `M - 4*K - (2*t*r + 2*t^2*s)`. -/
def targetLabelWith (t M : ℕ) (p : Fin t × Fin t) : ℕ :=
  M - 4 * K t - (2 * t * p.1.val + 2 * t ^ 2 * p.2.val)

/-- Public target label for `(r, s)` at the quartic modulus `M(t) = (3 * t ^ 2) ^ 4`. -/
def targetLabel (t : ℕ) (p : Fin t × Fin t) : ℕ :=
  targetLabelWith t (M t) p

/-- Full row labeling at an arbitrary modulus `M`. -/
def labelWith (t M : ℕ) (X Y : BoolMatrix t) : Row t → ℕ
  | .left p   => leftLabel t X p
  | .right p  => rightLabel t Y p
  | .target p => targetLabelWith t M p

/-- Full row labeling at the quartic modulus `M(t) = (3 * t ^ 2) ^ 4`. -/
def label (t : ℕ) (X Y : BoolMatrix t) : Row t → ℕ :=
  labelWith t (M t) X Y

/-- `Fin (N t)`-indexed view of the quartic labeling via `rowEquivFin`. -/
def labelFin (t : ℕ) (X Y : BoolMatrix t) : Fin (N t) → ℕ :=
  fun u => label t X Y ((rowEquivFin t).symm u)

theorem label_left_indep_Y (t : ℕ) (X Y Y' : BoolMatrix t) (p : Fin t × Fin t) :
    label t X Y (.left p) = label t X Y' (.left p) := rfl

theorem label_right_indep_X (t : ℕ) (X X' Y : BoolMatrix t) (p : Fin t × Fin t) :
    label t X Y (.right p) = label t X' Y (.right p) := rfl

theorem label_target_public (t : ℕ) (X Y : BoolMatrix t) (p : Fin t × Fin t) :
    label t X Y (.target p) = targetLabel t p := rfl

theorem M_eq (t : ℕ) : M t = 81 * t ^ 8 := by
  simp only [M, N]
  rw [Nat.mul_pow, ← Nat.pow_mul]

theorem thirtyTwo_K_lt_M {t : ℕ} (ht : 2 ≤ t) : 32 * K t < M t := by
  rw [M_eq, K]
  have h5 : 32 ≤ t ^ 5 := Nat.pow_le_pow_left ht 5
  have hpos : 0 < t ^ 3 := Nat.pow_pos (by omega)
  have hmul : 81 * 32 * t ^ 3 ≤ 81 * t ^ 5 * t ^ 3 :=
    Nat.mul_le_mul_right (t ^ 3) (Nat.mul_le_mul_left 81 h5)
  have hpow : 81 * t ^ 5 * t ^ 3 = 81 * t ^ 8 := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
  omega

private lemma t_le_t_sq {t : ℕ} (ht : 0 < t) : t ≤ t ^ 2 := by
  rw [nat_sq]
  simpa using Nat.mul_le_mul_right t ht

private lemma t_sq_le_t_cube {t : ℕ} (ht : 0 < t) : t ^ 2 ≤ t ^ 3 := by
  rw [Nat.pow_succ t 2]
  simpa using Nat.mul_le_mul_left (t ^ 2) ht

private lemma coord_lt_t_cube {t : ℕ} (j : Fin t) : j.val < t ^ 3 := by
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h1 := t_le_t_sq ht
  have h2 := t_sq_le_t_cube ht
  have hj := j.isLt
  omega

private lemma leftOffset_lt {t : ℕ} (p : Fin t × Fin t) :
    2 * t * p.1.val + p.2.val < 2 * t ^ 3 := by
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have h1 : 2 * t * (p.1.val + 1) ≤ 2 * t * t := Nat.mul_le_mul_left (2 * t) p.1.isLt
  rw [Nat.mul_add, Nat.mul_one] at h1
  have h2 : 2 * t * t = 2 * t ^ 2 := by rw [nat_sq, Nat.mul_assoc]
  have h3 : t ^ 2 ≤ t ^ 3 := t_sq_le_t_cube ht
  have hp2 : p.2.val < t := p.2.isLt
  omega

private lemma rightOffset_lt {t : ℕ} (b : Fin t) :
    2 * t ^ 2 * b.val < 2 * t ^ 3 := by
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have h1 : 2 * t ^ 2 * (b.val + 1) ≤ 2 * t ^ 2 * t := Nat.mul_le_mul_left (2 * t ^ 2) b.isLt
  rw [Nat.mul_add, Nat.mul_one] at h1
  have h2 : 2 * t ^ 2 * t = 2 * t ^ 3 := by rw [Nat.pow_succ t 2, Nat.mul_assoc]
  have hpos : 0 < t ^ 2 := Nat.pow_pos ht
  omega

private lemma targetOffset_lt {t : ℕ} (p : Fin t × Fin t) :
    2 * t * p.1.val + 2 * t ^ 2 * p.2.val < 2 * t ^ 3 := by
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have h1 : 2 * t * (p.1.val + 1) ≤ 2 * t * t := Nat.mul_le_mul_left (2 * t) p.1.isLt
  rw [Nat.mul_add, Nat.mul_one] at h1
  have h1' : 2 * t * t = 2 * t ^ 2 := by rw [nat_sq, Nat.mul_assoc]
  have h2 : 2 * t ^ 2 * (p.2.val + 1) ≤ 2 * t ^ 2 * t := Nat.mul_le_mul_left (2 * t ^ 2) p.2.isLt
  rw [Nat.mul_add, Nat.mul_one] at h2
  have h2' : 2 * t ^ 2 * t = 2 * t ^ 3 := by rw [Nat.pow_succ t 2, Nat.mul_assoc]
  omega

/-- Nat subtraction safety for right labels: `j < 3 * K + 2 * t^2 * b` (and `< 10 * K + 2 * t^2 * b`). -/
theorem right_sub_safe {t : ℕ} (p : Fin t × Fin t) :
    p.1.val < 3 * K t + 2 * t ^ 2 * p.2.val ∧ p.1.val < 10 * K t + 2 * t ^ 2 * p.2.val := by
  have hj := coord_lt_t_cube p.1
  dsimp [K]
  omega

theorem rightLabel_true_add {t : ℕ} {Y : BoolMatrix t} {p : Fin t × Fin t}
    (hY : Y p = true) :
    rightLabel t Y p + p.1.val = 3 * K t + 2 * t ^ 2 * p.2.val := by
  have hs := (right_sub_safe p).1
  simp only [rightLabel, hY, ↓reduceIte]
  omega

theorem rightLabel_false_add {t : ℕ} {Y : BoolMatrix t} {p : Fin t × Fin t}
    (hY : Y p = false) :
    rightLabel t Y p + p.1.val = 10 * K t + 2 * t ^ 2 * p.2.val := by
  have hs := (right_sub_safe p).2
  simp only [rightLabel, hY, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Nat subtraction safety for target labels at general modulus `M > 32 * K t`. -/
theorem target_sub_safeWith {t M : ℕ} (hm : 32 * K t < M) (p : Fin t × Fin t) :
    4 * K t + (2 * t * p.1.val + 2 * t ^ 2 * p.2.val) < M := by
  have ho := targetOffset_lt p
  dsimp [K] at hm ⊢
  omega

/-- Nat subtraction safety for target labels at `M(t) = (3 * t ^ 2) ^ 4` (`2 ≤ t`). -/
theorem target_sub_safe {t : ℕ} (ht : 2 ≤ t) (p : Fin t × Fin t) :
    4 * K t + (2 * t * p.1.val + 2 * t ^ 2 * p.2.val) < M t :=
  target_sub_safeWith (thirtyTwo_K_lt_M ht) p

theorem targetLabelWith_add {t M : ℕ} (hm : 32 * K t < M) (p : Fin t × Fin t) :
    targetLabelWith t M p + 4 * K t + (2 * t * p.1.val + 2 * t ^ 2 * p.2.val) = M := by
  have hs := target_sub_safeWith hm p
  dsimp [targetLabelWith]
  omega

theorem targetLabel_add {t : ℕ} (ht : 2 ≤ t) (p : Fin t × Fin t) :
    targetLabel t p + 4 * K t + (2 * t * p.1.val + 2 * t ^ 2 * p.2.val) = M t :=
  targetLabelWith_add (thirtyTwo_K_lt_M ht) p

/-! ### 3. Band bounds, range, and injectivity -/

theorem leftLabel_true_bounds {t : ℕ} {X : BoolMatrix t} {p : Fin t × Fin t}
    (hX : X p = true) :
    4 * t ^ 3 ≤ leftLabel t X p ∧ leftLabel t X p < 6 * t ^ 3 := by
  have ho := leftOffset_lt p
  simp only [leftLabel, hX, ↓reduceIte, K]
  omega

theorem leftLabel_false_bounds {t : ℕ} {X : BoolMatrix t} {p : Fin t × Fin t}
    (hX : X p = false) :
    28 * t ^ 3 ≤ leftLabel t X p ∧ leftLabel t X p < 30 * t ^ 3 := by
  have ho := leftOffset_lt p
  simp only [leftLabel, hX, Bool.false_eq_true, ↓reduceIte, K]
  omega

theorem rightLabel_true_bounds {t : ℕ} {Y : BoolMatrix t} {p : Fin t × Fin t}
    (hY : Y p = true) :
    11 * t ^ 3 < rightLabel t Y p ∧ rightLabel t Y p < 14 * t ^ 3 := by
  have ha := rightLabel_true_add hY
  have hj := coord_lt_t_cube p.1
  have hb := rightOffset_lt p.2
  dsimp [K] at ha
  omega

theorem rightLabel_false_bounds {t : ℕ} {Y : BoolMatrix t} {p : Fin t × Fin t}
    (hY : Y p = false) :
    39 * t ^ 3 < rightLabel t Y p ∧ rightLabel t Y p < 42 * t ^ 3 := by
  have ha := rightLabel_false_add hY
  have hj := coord_lt_t_cube p.1
  have hb := rightOffset_lt p.2
  dsimp [K] at ha
  omega

theorem targetLabelWith_bounds {t M : ℕ} (hm : 32 * K t < M) (p : Fin t × Fin t) :
    M - 18 * t ^ 3 < targetLabelWith t M p ∧ targetLabelWith t M p ≤ M - 16 * t ^ 3 := by
  have ha := targetLabelWith_add hm p
  have ho := targetOffset_lt p
  dsimp [K] at hm ha
  omega

private lemma row_pos_t {t : ℕ} (u : Row t) : 0 < t := by
  rcases u with p | p | p <;> exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt

theorem labelWith_range {t M : ℕ} (hm : 32 * K t < M) (X Y : BoolMatrix t) (u : Row t) :
    0 < labelWith t M X Y u ∧ labelWith t M X Y u < M := by
  have hq : 0 < t ^ 3 := Nat.pow_pos (row_pos_t u)
  dsimp [K] at hm
  rcases u with p | p | p
  · cases hX : X p
    · have hb := leftLabel_false_bounds hX; dsimp [labelWith]; omega
    · have hb := leftLabel_true_bounds hX; dsimp [labelWith]; omega
  · cases hY : Y p
    · have hb := rightLabel_false_bounds hY; dsimp [labelWith]; omega
    · have hb := rightLabel_true_bounds hY; dsimp [labelWith]; omega
  · have hb := targetLabelWith_bounds (M := M) (by dsimp [K]; omega) p
    dsimp [labelWith]
    omega

theorem label_range {t : ℕ} (ht : 2 ≤ t) (X Y : BoolMatrix t) (u : Row t) :
    0 < label t X Y u ∧ label t X Y u < M t :=
  labelWith_range (thirtyTwo_K_lt_M ht) X Y u

theorem labelFin_range {t : ℕ} (ht : 2 ≤ t) (X Y : BoolMatrix t) (u : Fin (N t)) :
    0 < labelFin t X Y u ∧ labelFin t X Y u < M t :=
  label_range ht X Y _

private lemma base_unique {B x₁ x₂ y₁ y₂ : ℕ} (hx₁ : x₁ < B) (hx₂ : x₂ < B)
    (h : x₁ + B * y₁ = x₂ + B * y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hy : y₁ = y₂ := by
    rcases Nat.lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · have : B * (y₁ + 1) ≤ B * y₂ := Nat.mul_le_mul_left B hlt
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · rfl
    · have : B * (y₂ + 1) ≤ B * y₁ := Nat.mul_le_mul_left B hgt
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  subst hy
  exact ⟨by omega, rfl⟩

private lemma leftLabel_injective {t : ℕ} (X : BoolMatrix t) :
    Function.Injective (leftLabel t X) := by
  intro p q h
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have hq : 0 < t ^ 3 := Nat.pow_pos ht
  have heq : p.2.val + (2 * t) * p.1.val = q.2.val + (2 * t) * q.1.val := by
    cases hXp : X p <;> cases hXq : X q
    · simp only [leftLabel, hXp, hXq, Bool.false_eq_true, ↓reduceIte] at h; omega
    · have bp := leftLabel_false_bounds hXp
      have bq := leftLabel_true_bounds hXq
      omega
    · have bp := leftLabel_true_bounds hXp
      have bq := leftLabel_false_bounds hXq
      omega
    · simp only [leftLabel, hXp, hXq, ↓reduceIte] at h; omega
  have ⟨h2, h1⟩ := base_unique (B := 2 * t) (by have := p.2.isLt; omega)
    (by have := q.2.isLt; omega) heq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma rightLabel_injective {t : ℕ} (Y : BoolMatrix t) :
    Function.Injective (rightLabel t Y) := by
  intro p q h
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have hq : 0 < t ^ 3 := Nat.pow_pos ht
  have ht2 : t ≤ 2 * t ^ 2 := by have := t_le_t_sq ht; omega
  have heq : q.1.val + (2 * t ^ 2) * p.2.val = p.1.val + (2 * t ^ 2) * q.2.val := by
    cases hYp : Y p <;> cases hYq : Y q
    · have hp := rightLabel_false_add hYp
      have hq' := rightLabel_false_add hYq
      omega
    · have bp := rightLabel_false_bounds hYp
      have bq := rightLabel_true_bounds hYq
      omega
    · have bp := rightLabel_true_bounds hYp
      have bq := rightLabel_false_bounds hYq
      omega
    · have hp := rightLabel_true_add hYp
      have hq' := rightLabel_true_add hYq
      omega
  have ⟨h1, h2⟩ := base_unique (B := 2 * t ^ 2) (by have := q.1.isLt; omega)
    (by have := p.1.isLt; omega) heq
  exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2)

private lemma targetLabelWith_injective {t M : ℕ} (hm : 32 * K t < M) :
    Function.Injective (targetLabelWith t M) := by
  intro p q h
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have hp := targetLabelWith_add hm p
  have hq := targetLabelWith_add hm q
  have h2t : 2 * t * (p.1.val + t * p.2.val) = 2 * t * (q.1.val + t * q.2.val) := by
    have hf1 := factor_offset t p.1.val p.2.val
    have hf2 := factor_offset t q.1.val q.2.val
    omega
  have heq : p.1.val + t * p.2.val = q.1.val + t * q.2.val :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * t) h2t
  have ⟨h1, h2⟩ := base_unique p.1.isLt q.1.isLt heq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- For fixed `X, Y`, all `3 * t ^ 2` row labels are pairwise distinct at general `M > 32 * K t`. -/
theorem labelWith_injective {t M : ℕ} (hm : 32 * K t < M) (X Y : BoolMatrix t) :
    Function.Injective (labelWith t M X Y) := by
  intro u v h
  have hq : 0 < t ^ 3 := Nat.pow_pos (row_pos_t u)
  rcases u with p | p | p <;> rcases v with q | q | q
  · exact congrArg Row.left (leftLabel_injective X h)
  · dsimp [labelWith] at h
    cases hXp : X p <;> cases hYq : Y q
    · have bp := leftLabel_false_bounds hXp; have bq := rightLabel_false_bounds hYq; omega
    · have bp := leftLabel_false_bounds hXp; have bq := rightLabel_true_bounds hYq; omega
    · have bp := leftLabel_true_bounds hXp; have bq := rightLabel_false_bounds hYq; omega
    · have bp := leftLabel_true_bounds hXp; have bq := rightLabel_true_bounds hYq; omega
  · dsimp [labelWith] at h
    have bt := targetLabelWith_bounds hm q
    dsimp [K] at hm
    cases hXp : X p
    · have bp := leftLabel_false_bounds hXp; omega
    · have bp := leftLabel_true_bounds hXp; omega
  · dsimp [labelWith] at h
    cases hYp : Y p <;> cases hXq : X q
    · have bp := rightLabel_false_bounds hYp; have bq := leftLabel_false_bounds hXq; omega
    · have bp := rightLabel_false_bounds hYp; have bq := leftLabel_true_bounds hXq; omega
    · have bp := rightLabel_true_bounds hYp; have bq := leftLabel_false_bounds hXq; omega
    · have bp := rightLabel_true_bounds hYp; have bq := leftLabel_true_bounds hXq; omega
  · exact congrArg Row.right (rightLabel_injective Y h)
  · dsimp [labelWith] at h
    have bt := targetLabelWith_bounds hm q
    dsimp [K] at hm
    cases hYp : Y p
    · have bp := rightLabel_false_bounds hYp; omega
    · have bp := rightLabel_true_bounds hYp; omega
  · dsimp [labelWith] at h
    have bt := targetLabelWith_bounds hm p
    dsimp [K] at hm
    cases hXq : X q
    · have bq := leftLabel_false_bounds hXq; omega
    · have bq := leftLabel_true_bounds hXq; omega
  · dsimp [labelWith] at h
    have bt := targetLabelWith_bounds hm p
    dsimp [K] at hm
    cases hYq : Y q
    · have bq := rightLabel_false_bounds hYq; omega
    · have bq := rightLabel_true_bounds hYq; omega
  · exact congrArg Row.target (targetLabelWith_injective hm h)

/-- All `3 * t ^ 2` row labels are pairwise distinct at `M(t) = (3 * t ^ 2) ^ 4` (`2 ≤ t`). -/
theorem label_injective {t : ℕ} (ht : 2 ≤ t) (X Y : BoolMatrix t) :
    Function.Injective (label t X Y) :=
  labelWith_injective (thirtyTwo_K_lt_M ht) X Y

/-- All `N(t)` entries of `labelFin` are pairwise distinct (`2 ≤ t`). -/
theorem labelFin_injective {t : ℕ} (ht : 2 ≤ t) (X Y : BoolMatrix t) :
    Function.Injective (labelFin t X Y) :=
  (label_injective ht X Y).comp (rowEquivFin t).symm.injective

/-- The left block determines `X` uniquely. -/
theorem leftLabel_injective_matrix {t : ℕ} :
    Function.Injective (leftLabel t) := by
  intro X₁ X₂ h
  funext p
  have hp : leftLabel t X₁ p = leftLabel t X₂ p := congrFun h p
  have hq : 0 < t ^ 3 := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt)
  cases h1 : X₁ p <;> cases h2 : X₂ p
  · rfl
  · have b1 := leftLabel_false_bounds h1; have b2 := leftLabel_true_bounds h2; omega
  · have b1 := leftLabel_true_bounds h1; have b2 := leftLabel_false_bounds h2; omega
  · rfl

/-- The right block determines `Y` uniquely. -/
theorem rightLabel_injective_matrix {t : ℕ} :
    Function.Injective (rightLabel t) := by
  intro Y₁ Y₂ h
  funext p
  have hp : rightLabel t Y₁ p = rightLabel t Y₂ p := congrFun h p
  have hq : 0 < t ^ 3 := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt)
  cases h1 : Y₁ p <;> cases h2 : Y₂ p
  · rfl
  · have b1 := rightLabel_false_bounds h1; have b2 := rightLabel_true_bounds h2; omega
  · have b1 := rightLabel_true_bounds h1; have b2 := rightLabel_false_bounds h2; omega
  · rfl

/-- The full row labeling determines the matrix pair `(X, Y)` uniquely. -/
theorem label_injective_matrices {t : ℕ} :
    Function.Injective (fun P : BoolMatrix t × BoolMatrix t => label t P.1 P.2) := by
  rintro ⟨X₁, Y₁⟩ ⟨X₂, Y₂⟩ h
  have hX : X₁ = X₂ := leftLabel_injective_matrix (funext fun p => congrFun h (.left p))
  have hY : Y₁ = Y₂ := rightLabel_injective_matrix (funext fun p => congrFun h (.right p))
  exact Prod.ext hX hY

/-! ### 4. Match3 acceptance and exact classification of zero-sum triples -/

/-- Match3 acceptance at row `u` modulo `M`: there exist partner rows `v, r` with
`(w u + w v + w r) % M = 0`, enforcing pairwise distinctness iff `strict = true`. -/
def Accept (M : ℕ) (strict : Bool) {J : Type*} (w : J → ℕ) (u : J) : Prop :=
  ∃ v r, (strict = true → v ≠ u ∧ r ≠ u ∧ v ≠ r) ∧ (w u + w v + w r) % M = 0

theorem accept_equiv {M : ℕ} {strict : Bool} {J₁ J₂ : Type*}
    (e : J₁ ≃ J₂) (w : J₁ → ℕ) (u : J₁) :
    Accept M strict (fun j => w (e.symm j)) (e u) ↔ Accept M strict w u := by
  constructor
  · rintro ⟨v, r, hst, hmod⟩
    refine ⟨e.symm v, e.symm r, ?_, ?_⟩
    · intro hs
      obtain ⟨hvu, hru, hvr⟩ := hst hs
      refine ⟨fun h => hvu ?_, fun h => hru ?_, fun h => hvr ?_⟩
      · simpa using congrArg e h
      · simpa using congrArg e h
      · simpa using congrArg e h
    · simpa using hmod
  · rintro ⟨v, r, hst, hmod⟩
    refine ⟨e v, e r, ?_, ?_⟩
    · intro hs
      obtain ⟨hvu, hru, hvr⟩ := hst hs
      exact ⟨fun h => hvu (e.injective h), fun h => hru (e.injective h),
        fun h => hvr (e.injective h)⟩
    · simpa using hmod

/-- An ordered triple `(u, v, w)` is a hit triple for `(X, Y)` if it is a permutation of
`(.left (a, i), .right (i, b), .target (a, b))` with `X (a, i) = true` and `Y (i, b) = true`. -/
def IsHitTriple {t : ℕ} (X Y : BoolMatrix t) (u v w : Row t) : Prop :=
  ∃ a i b : Fin t,
    X (a, i) = true ∧ Y (i, b) = true ∧
    ((u = .left (a, i) ∧ v = .right (i, b) ∧ w = .target (a, b)) ∨
     (u = .left (a, i) ∧ v = .target (a, b) ∧ w = .right (i, b)) ∨
     (u = .right (i, b) ∧ v = .left (a, i) ∧ w = .target (a, b)) ∨
     (u = .right (i, b) ∧ v = .target (a, b) ∧ w = .left (a, i)) ∨
     (u = .target (a, b) ∧ v = .left (a, i) ∧ w = .right (i, b)) ∨
     (u = .target (a, b) ∧ v = .right (i, b) ∧ w = .left (a, i)))

theorem isHitTriple_distinct {t : ℕ} {X Y : BoolMatrix t} {u v w : Row t}
    (h : IsHitTriple X Y u v w) : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  rcases h with ⟨a, i, b, _, _,
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
    exact ⟨(by rintro ⟨⟩), (by rintro ⟨⟩), (by rintro ⟨⟩)⟩

private lemma mod_eq_zero_of_eq {M s : ℕ} (h : s = M) : s % M = 0 :=
  h ▸ Nat.mod_self M

private lemma mod_eq_zero_cases {M s : ℕ} (hs : s < 3 * M) (he : s % M = 0) :
    s = 0 ∨ s = M ∨ s = 2 * M := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero he
  have hq3 : q < 3 := by
    by_contra hge
    have h3 : 3 ≤ q := Nat.le_of_not_lt hge
    have : M * 3 ≤ M * q := Nat.mul_le_mul_left M h3
    omega
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;> omega

private lemma nonTarget_bounds {t M : ℕ} (X Y : BoolMatrix t) {u : Row t}
    (hu : ∀ p, u ≠ .target p) :
    4 * t ^ 3 ≤ labelWith t M X Y u ∧
    labelWith t M X Y u < 42 * t ^ 3 ∧
    (labelWith t M X Y u < 32 * t ^ 3 ∨ 36 * t ^ 3 ≤ labelWith t M X Y u) := by
  have hq : 0 < t ^ 3 := Nat.pow_pos (row_pos_t u)
  rcases u with p | p | p
  · dsimp [labelWith]
    cases hX : X p
    · have hb := leftLabel_false_bounds hX; omega
    · have hb := leftLabel_true_bounds hX; omega
  · dsimp [labelWith]
    cases hY : Y p
    · have hb := rightLabel_false_bounds hY; omega
    · have hb := rightLabel_true_bounds hY; omega
  · exact absurd rfl (hu p)

private lemma hit_sum_eq_M {t M : ℕ} (hm : 32 * K t < M) (X Y : BoolMatrix t)
    {a i b : Fin t} (hX : X (a, i) = true) (hY : Y (i, b) = true) :
    labelWith t M X Y (.target (a, b)) +
      labelWith t M X Y (.left (a, i)) +
      labelWith t M X Y (.right (i, b)) = M := by
  have ht := targetLabelWith_add hm (a, b)
  have hr := rightLabel_true_add hY
  simp only [labelWith, leftLabel, hX, ↓reduceIte]
  dsimp at ht hr ⊢
  omega

private lemma left_right_target_eq_M {t M : ℕ} (hm : 32 * K t < M)
    {X Y : BoolMatrix t} {p q z : Fin t × Fin t}
    (hX : X p = true) (hY : Y q = true)
    (hsum : targetLabelWith t M z + leftLabel t X p + rightLabel t Y q = M) :
    p.1 = z.1 ∧ p.2 = q.1 ∧ q.2 = z.2 := by
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have hta := targetLabelWith_add hm z
  have hra := rightLabel_true_add hY
  simp only [leftLabel, hX, ↓reduceIte] at hsum
  have hlin :
      p.2.val + (2 * t * p.1.val + 2 * t ^ 2 * q.2.val) =
        q.1.val + (2 * t * z.1.val + 2 * t ^ 2 * z.2.val) := by
    omega
  rw [factor_offset, factor_offset] at hlin
  have ⟨hi, hrest⟩ := base_unique (B := 2 * t) (by have := p.2.isLt; omega)
    (by have := q.1.isLt; omega) hlin
  have ⟨ha, hb⟩ := base_unique p.1.isLt z.1.isLt hrest
  exact ⟨Fin.ext ha, Fin.ext hi, Fin.ext hb⟩

private lemma target_two_nonTarget_sum_eq_M {t M : ℕ} (hm : 32 * K t < M)
    (X Y : BoolMatrix t) (z : Fin t × Fin t) {v w : Row t}
    (hv : ∀ p, v ≠ .target p) (hw : ∀ p, w ≠ .target p)
    (hsum : targetLabelWith t M z + labelWith t M X Y v + labelWith t M X Y w = M) :
    ∃ i : Fin t, X (z.1, i) = true ∧ Y (i, z.2) = true ∧
      ((v = .left (z.1, i) ∧ w = .right (i, z.2)) ∨
       (v = .right (i, z.2) ∧ w = .left (z.1, i))) := by
  have hq : 0 < t ^ 3 := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) z.1.isLt)
  have bt := targetLabelWith_bounds hm z
  have hsum_range : 16 * t ^ 3 ≤ labelWith t M X Y v + labelWith t M X Y w ∧
      labelWith t M X Y v + labelWith t M X Y w < 18 * t ^ 3 := by
    dsimp [K] at hm; omega
  have hbv := (nonTarget_bounds (M := M) X Y hv).1
  have hbw := (nonTarget_bounds (M := M) X Y hw).1
  rcases v with p | p | p
  · cases hXp : X p
    · have bp := leftLabel_false_bounds hXp; dsimp [labelWith] at hsum_range; omega
    · have bp := leftLabel_true_bounds hXp
      rcases w with q | q | q
      · cases hXq : X q
        · have bq := leftLabel_false_bounds hXq; dsimp [labelWith] at hsum_range; omega
        · have bq := leftLabel_true_bounds hXq; dsimp [labelWith] at hsum_range; omega
      · cases hYq : Y q
        · have bq := rightLabel_false_bounds hYq; dsimp [labelWith] at hsum_range; omega
        · have ⟨h1, h2, h3⟩ := left_right_target_eq_M hm hXp hYq hsum
          refine ⟨p.2, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
          · rw [← h1]; exact hXp
          · rw [h2, ← h3]; exact hYq
          · exact congrArg Row.left (Prod.ext h1 rfl)
          · exact congrArg Row.right (Prod.ext h2.symm h3)
      · exact absurd rfl (hw q)
  · cases hYp : Y p
    · have bp := rightLabel_false_bounds hYp; dsimp [labelWith] at hsum_range; omega
    · have bp := rightLabel_true_bounds hYp
      rcases w with q | q | q
      · cases hXq : X q
        · have bq := leftLabel_false_bounds hXq; dsimp [labelWith] at hsum_range; omega
        · have hsum' : targetLabelWith t M z + leftLabel t X q + rightLabel t Y p = M := by
            dsimp [labelWith] at hsum; omega
          have ⟨h1, h2, h3⟩ := left_right_target_eq_M hm hXq hYp hsum'
          refine ⟨q.2, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
          · rw [← h1]; exact hXq
          · rw [h2, ← h3]; exact hYp
          · exact congrArg Row.right (Prod.ext h2.symm h3)
          · exact congrArg Row.left (Prod.ext h1 rfl)
      · cases hYq : Y q
        · have bq := rightLabel_false_bounds hYq; dsimp [labelWith] at hsum_range; omega
        · have bq := rightLabel_true_bounds hYq; dsimp [labelWith] at hsum_range; omega
      · exact absurd rfl (hw q)
  · exact absurd rfl (hv p)

private lemma target_pair_zero_iff {t M : ℕ} (hm : 32 * K t < M)
    (X Y : BoolMatrix t) (z : Fin t × Fin t) (v w : Row t) :
    (labelWith t M X Y (.target z) + labelWith t M X Y v + labelWith t M X Y w) % M = 0 ↔
      ∃ i : Fin t, X (z.1, i) = true ∧ Y (i, z.2) = true ∧
        ((v = .left (z.1, i) ∧ w = .right (i, z.2)) ∨
         (v = .right (i, z.2) ∧ w = .left (z.1, i))) := by
  constructor
  · intro hmod
    have hq : 0 < t ^ 3 := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) z.1.isLt)
    have hr0 := (labelWith_range hm X Y (.target z)).2
    have hrv := (labelWith_range hm X Y v).2
    have hrw := (labelWith_range hm X Y w).2
    have hcases := mod_eq_zero_cases (by omega :
      labelWith t M X Y (.target z) + labelWith t M X Y v + labelWith t M X Y w < 3 * M) hmod
    have bz : M - 18 * t ^ 3 < labelWith t M X Y (.target z) ∧
        labelWith t M X Y (.target z) ≤ M - 16 * t ^ 3 := targetLabelWith_bounds hm z
    have hmK : 128 * t ^ 3 < M := by dsimp [K] at hm; omega
    by_cases hv : ∃ p, v = .target p
    · rcases hv with ⟨p, rfl⟩
      have bp : M - 18 * t ^ 3 < labelWith t M X Y (.target p) ∧
          labelWith t M X Y (.target p) ≤ M - 16 * t ^ 3 := targetLabelWith_bounds hm p
      by_cases hw : ∃ q, w = .target q
      · rcases hw with ⟨q, rfl⟩
        have bq : M - 18 * t ^ 3 < labelWith t M X Y (.target q) ∧
            labelWith t M X Y (.target q) ≤ M - 16 * t ^ 3 := targetLabelWith_bounds hm q
        omega
      · have hnw : ∀ q, w ≠ .target q := fun q h => hw ⟨q, h⟩
        have bw := nonTarget_bounds (M := M) X Y hnw
        omega
    · have hnv : ∀ p, v ≠ .target p := fun p h => hv ⟨p, h⟩
      have bv := nonTarget_bounds (M := M) X Y hnv
      by_cases hw : ∃ q, w = .target q
      · rcases hw with ⟨q, rfl⟩
        have bq : M - 18 * t ^ 3 < labelWith t M X Y (.target q) ∧
            labelWith t M X Y (.target q) ≤ M - 16 * t ^ 3 := targetLabelWith_bounds hm q
        omega
      · have hnw : ∀ q, w ≠ .target q := fun q h => hw ⟨q, h⟩
        have bw := nonTarget_bounds (M := M) X Y hnw
        have hsum : targetLabelWith t M z + labelWith t M X Y v + labelWith t M X Y w = M := by
          change labelWith t M X Y (.target z) + labelWith t M X Y v + labelWith t M X Y w = M
          omega
        exact target_two_nonTarget_sum_eq_M hm X Y z hnv hnw hsum
  · rcases z with ⟨a, b⟩
    rintro ⟨i, hX, hY, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> dsimp at hX hY ⊢
    · exact mod_eq_zero_of_eq (hit_sum_eq_M hm X Y hX hY)
    · exact mod_eq_zero_of_eq (by have hs := hit_sum_eq_M hm X Y hX hY; omega)

/-- Exact classification of all zero-sum triples modulo `M` (for general `M > 32 * K t`). -/
theorem zero_triple_iffWith {t M : ℕ} (hm : 32 * K t < M)
    (X Y : BoolMatrix t) (u v w : Row t) :
    (labelWith t M X Y u + labelWith t M X Y v + labelWith t M X Y w) % M = 0 ↔
      IsHitTriple X Y u v w := by
  constructor
  · intro hmod
    have hmK : 128 * t ^ 3 < M := by dsimp [K] at hm; omega
    have hq : 0 < t ^ 3 := Nat.pow_pos (row_pos_t u)
    by_cases hu : ∃ z, u = .target z
    · rcases hu with ⟨z, rfl⟩
      rcases (target_pair_zero_iff hm X Y z v w).mp hmod with ⟨i, hX, hY, hvw⟩
      refine ⟨z.1, i, z.2, hX, hY, ?_⟩
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    · by_cases hv : ∃ z, v = .target z
      · rcases hv with ⟨z, rfl⟩
        have hmod' : (labelWith t M X Y (.target z) + labelWith t M X Y u +
            labelWith t M X Y w) % M = 0 := by
          have : labelWith t M X Y (.target z) + labelWith t M X Y u + labelWith t M X Y w =
              labelWith t M X Y u + labelWith t M X Y (.target z) + labelWith t M X Y w := by omega
          rw [this]; exact hmod
        rcases (target_pair_zero_iff hm X Y z u w).mp hmod' with ⟨i, hX, hY, huw⟩
        refine ⟨z.1, i, z.2, hX, hY, ?_⟩
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      · by_cases hw : ∃ z, w = .target z
        · rcases hw with ⟨z, rfl⟩
          have hmod' : (labelWith t M X Y (.target z) + labelWith t M X Y u +
              labelWith t M X Y v) % M = 0 := by
            have : labelWith t M X Y (.target z) + labelWith t M X Y u + labelWith t M X Y v =
                labelWith t M X Y u + labelWith t M X Y v + labelWith t M X Y (.target z) := by omega
            rw [this]; exact hmod
          rcases (target_pair_zero_iff hm X Y z u v).mp hmod' with ⟨i, hX, hY, huv⟩
          refine ⟨z.1, i, z.2, hX, hY, ?_⟩
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · have bu := nonTarget_bounds (M := M) X Y (fun z h => hu ⟨z, h⟩)
          have bv := nonTarget_bounds (M := M) X Y (fun z h => hv ⟨z, h⟩)
          have bw := nonTarget_bounds (M := M) X Y (fun z h => hw ⟨z, h⟩)
          have hlt : labelWith t M X Y u + labelWith t M X Y v + labelWith t M X Y w < M := by omega
          have hpos : 0 < labelWith t M X Y u + labelWith t M X Y v + labelWith t M X Y w := by omega
          rw [Nat.mod_eq_of_lt hlt] at hmod
          omega
  · rintro ⟨a, i, b, hX, hY,
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
    exact mod_eq_zero_of_eq (by have hs := hit_sum_eq_M hm X Y hX hY; omega)

/-- Every zero-sum triple modulo `M` sums literally to `M` (never `0` or `2 * M`). -/
theorem zero_triple_sum_eq_MWith {t M : ℕ} (hm : 32 * K t < M)
    (X Y : BoolMatrix t) {u v w : Row t}
    (hmod : (labelWith t M X Y u + labelWith t M X Y v + labelWith t M X Y w) % M = 0) :
    labelWith t M X Y u + labelWith t M X Y v + labelWith t M X Y w = M := by
  rcases (zero_triple_iffWith hm X Y u v w).mp hmod with ⟨a, i, b, hX, hY,
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
  · have hs := hit_sum_eq_M hm X Y hX hY
    omega

/-- Every zero-sum triple modulo `M` consists of three pairwise distinct rows. -/
theorem zero_triple_distinctWith {t M : ℕ} (hm : 32 * K t < M)
    (X Y : BoolMatrix t) {u v w : Row t}
    (hmod : (labelWith t M X Y u + labelWith t M X Y v + labelWith t M X Y w) % M = 0) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w :=
  isHitTriple_distinct ((zero_triple_iffWith hm X Y u v w).mp hmod)

/-- Strict and reuse Match3 agree on every row (general modulus `M > 32 * K t`). -/
theorem acceptWith_strict_iff_reuse {t M : ℕ} (hm : 32 * K t < M)
    (X Y : BoolMatrix t) (u : Row t) :
    Accept M true (labelWith t M X Y) u ↔ Accept M false (labelWith t M X Y) u := by
  constructor
  · rintro ⟨v, r, _, hmod⟩
    exact ⟨v, r, (fun h => by cases h), hmod⟩
  · rintro ⟨v, r, _, hmod⟩
    obtain ⟨huv, hur, hvr⟩ := zero_triple_distinctWith hm X Y hmod
    exact ⟨v, r, fun _ => ⟨huv.symm, hur.symm, hvr⟩, hmod⟩

/-! ### 5. Target and all-row Match3 characterizations -/

/-- Expected Match3 acceptance predicate on each of the `3 * t ^ 2` rows. -/
def ExpectedAccept {t : ℕ} (X Y : BoolMatrix t) : Row t → Prop
  | .left (a, i)   => X (a, i) = true ∧ ∃ b : Fin t, Y (i, b) = true
  | .right (j, b)  => Y (j, b) = true ∧ ∃ a : Fin t, X (a, j) = true
  | .target (a, b) => ∃ i : Fin t, X (a, i) = true ∧ Y (i, b) = true

theorem acceptWith_target_iff {t M : ℕ} (hm : 32 * K t < M) (strict : Bool)
    (X Y : BoolMatrix t) (a b : Fin t) :
    Accept M strict (labelWith t M X Y) (.target (a, b)) ↔
      ∃ i : Fin t, X (a, i) = true ∧ Y (i, b) = true := by
  constructor
  · rintro ⟨v, r, _, hmod⟩
    rcases (target_pair_zero_iff hm X Y (a, b) v r).mp hmod with ⟨i, hX, hY, _⟩
    exact ⟨i, hX, hY⟩
  · rintro ⟨i, hX, hY⟩
    refine ⟨.left (a, i), .right (i, b),
      fun _ => ⟨(by rintro ⟨⟩), (by rintro ⟨⟩), (by rintro ⟨⟩)⟩, ?_⟩
    rw [hit_sum_eq_M hm X Y hX hY, Nat.mod_self]

theorem acceptWith_left_iff {t M : ℕ} (hm : 32 * K t < M) (strict : Bool)
    (X Y : BoolMatrix t) (a i : Fin t) :
    Accept M strict (labelWith t M X Y) (.left (a, i)) ↔
      X (a, i) = true ∧ ∃ b : Fin t, Y (i, b) = true := by
  constructor
  · rintro ⟨v, r, _, hmod⟩
    rcases (zero_triple_iffWith hm X Y (.left (a, i)) v r).mp hmod with
      ⟨a', i', b, hX, hY,
        ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
        ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩⟩
    · cases h1; exact ⟨hX, b, hY⟩
    · cases h1; exact ⟨hX, b, hY⟩
    · cases h1
    · cases h1
    · cases h1
    · cases h1
  · rintro ⟨hX, b, hY⟩
    refine ⟨.right (i, b), .target (a, b),
      fun _ => ⟨(by rintro ⟨⟩), (by rintro ⟨⟩), (by rintro ⟨⟩)⟩, ?_⟩
    exact mod_eq_zero_of_eq (by have hs := hit_sum_eq_M hm X Y hX hY; omega)

theorem acceptWith_right_iff {t M : ℕ} (hm : 32 * K t < M) (strict : Bool)
    (X Y : BoolMatrix t) (j b : Fin t) :
    Accept M strict (labelWith t M X Y) (.right (j, b)) ↔
      Y (j, b) = true ∧ ∃ a : Fin t, X (a, j) = true := by
  constructor
  · rintro ⟨v, r, _, hmod⟩
    rcases (zero_triple_iffWith hm X Y (.right (j, b)) v r).mp hmod with
      ⟨a, i', b', hX, hY,
        ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
        ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩⟩
    · cases h1
    · cases h1
    · cases h1; exact ⟨hY, a, hX⟩
    · cases h1; exact ⟨hY, a, hX⟩
    · cases h1
    · cases h1
  · rintro ⟨hY, a, hX⟩
    refine ⟨.left (a, j), .target (a, b),
      fun _ => ⟨(by rintro ⟨⟩), (by rintro ⟨⟩), (by rintro ⟨⟩)⟩, ?_⟩
    exact mod_eq_zero_of_eq (by have hs := hit_sum_eq_M hm X Y hX hY; omega)

theorem acceptWith_all_rows_iff {t M : ℕ} (hm : 32 * K t < M) (strict : Bool)
    (X Y : BoolMatrix t) (u : Row t) :
    Accept M strict (labelWith t M X Y) u ↔ ExpectedAccept X Y u := by
  rcases u with ⟨a, i⟩ | ⟨j, b⟩ | ⟨a, b⟩
  · exact acceptWith_left_iff hm strict X Y a i
  · exact acceptWith_right_iff hm strict X Y j b
  · exact acceptWith_target_iff hm strict X Y a b

/-! ### 6. Quartic modulus `M(t) = (3 * t ^ 2) ^ 4` theorems (`t ≥ 2`, including `t ≥ 4`) -/

theorem zero_triple_iff {t : ℕ} (ht : 2 ≤ t) (X Y : BoolMatrix t) (u v w : Row t) :
    (label t X Y u + label t X Y v + label t X Y w) % M t = 0 ↔ IsHitTriple X Y u v w :=
  zero_triple_iffWith (thirtyTwo_K_lt_M ht) X Y u v w

theorem zero_triple_sum_eq_M {t : ℕ} (ht : 2 ≤ t) (X Y : BoolMatrix t) {u v w : Row t}
    (hmod : (label t X Y u + label t X Y v + label t X Y w) % M t = 0) :
    label t X Y u + label t X Y v + label t X Y w = M t :=
  zero_triple_sum_eq_MWith (thirtyTwo_K_lt_M ht) X Y hmod

theorem zero_triple_distinct {t : ℕ} (ht : 2 ≤ t) (X Y : BoolMatrix t) {u v w : Row t}
    (hmod : (label t X Y u + label t X Y v + label t X Y w) % M t = 0) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w :=
  zero_triple_distinctWith (thirtyTwo_K_lt_M ht) X Y hmod

theorem accept_strict_iff_reuse {t : ℕ} (ht : 2 ≤ t) (X Y : BoolMatrix t) (u : Row t) :
    Accept (M t) true (label t X Y) u ↔ Accept (M t) false (label t X Y) u :=
  acceptWith_strict_iff_reuse (thirtyTwo_K_lt_M ht) X Y u

/-- Main target theorem (`t ≥ 2`, including `t ≥ 4`): public target `(a, b)` accepts in Match3
under either strict or reuse iff `∃ i, X (a, i) = true ∧ Y (i, b) = true`. -/
theorem accept_target_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (X Y : BoolMatrix t) (a b : Fin t) :
    Accept (M t) strict (label t X Y) (.target (a, b)) ↔
      ∃ i : Fin t, X (a, i) = true ∧ Y (i, b) = true :=
  acceptWith_target_iff (thirtyTwo_K_lt_M ht) strict X Y a b

theorem accept_target_pair_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (X Y : BoolMatrix t) (z : Fin t × Fin t) :
    Accept (M t) strict (label t X Y) (.target z) ↔ BoolProd X Y z :=
  accept_target_iff ht strict X Y z.1 z.2

theorem accept_left_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (X Y : BoolMatrix t) (a i : Fin t) :
    Accept (M t) strict (label t X Y) (.left (a, i)) ↔
      X (a, i) = true ∧ ∃ b : Fin t, Y (i, b) = true :=
  acceptWith_left_iff (thirtyTwo_K_lt_M ht) strict X Y a i

theorem accept_right_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (X Y : BoolMatrix t) (j b : Fin t) :
    Accept (M t) strict (label t X Y) (.right (j, b)) ↔
      Y (j, b) = true ∧ ∃ a : Fin t, X (a, j) = true :=
  acceptWith_right_iff (thirtyTwo_K_lt_M ht) strict X Y j b

theorem accept_all_rows_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (X Y : BoolMatrix t) (u : Row t) :
    Accept (M t) strict (label t X Y) u ↔ ExpectedAccept X Y u :=
  acceptWith_all_rows_iff (thirtyTwo_K_lt_M ht) strict X Y u

theorem accept_labelFin_target_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (X Y : BoolMatrix t) (z : Fin t × Fin t) :
    Accept (M t) strict (labelFin t X Y) (rowEquivFin t (.target z)) ↔ BoolProd X Y z := by
  unfold labelFin
  exact (accept_equiv (rowEquivFin t) (label t X Y) (.target z)).trans
    (accept_target_pair_iff ht strict X Y z)

/-! ### 7. Specialization to singleton matrices -/

/-- Singleton matrix specialization (`t ≥ 2`, including `t ≥ 4`): for singleton matrices at positions
`x, y`, public target `z` accepts under either strict or reuse iff `x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2`. -/
theorem accept_target_singleton_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (x y z : Fin t × Fin t) :
    Accept (M t) strict (label t (singleton x) (singleton y)) (.target z) ↔
      x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 :=
  (accept_target_pair_iff ht strict (singleton x) (singleton y) z).trans
    (boolProd_singleton_iff x y z)

theorem accept_labelFin_target_singleton_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (x y z : Fin t × Fin t) :
    Accept (M t) strict (labelFin t (singleton x) (singleton y)) (rowEquivFin t (.target z)) ↔
      x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 :=
  (accept_labelFin_target_iff ht strict (singleton x) (singleton y) z).trans
    (boolProd_singleton_iff x y z)

theorem accept_left_singleton_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (x y p : Fin t × Fin t) :
    Accept (M t) strict (label t (singleton x) (singleton y)) (.left p) ↔
      p = x ∧ x.2 = y.1 := by
  rw [accept_left_iff ht strict (singleton x) (singleton y) p.1 p.2]
  constructor
  · rintro ⟨hx, b, hy⟩
    rw [singleton_apply] at hx hy
    have hpx : p = x := by rcases p with ⟨a, i⟩; exact hx
    subst hpx
    have : (p.2, b) = y := hy
    exact ⟨rfl, congrArg Prod.fst this⟩
  · rintro ⟨rfl, hxy⟩
    refine ⟨(singleton_apply p p).mpr rfl, y.2, (singleton_apply y _).mpr ?_⟩
    exact Prod.ext hxy rfl

theorem accept_right_singleton_iff {t : ℕ} (ht : 2 ≤ t) (strict : Bool)
    (x y p : Fin t × Fin t) :
    Accept (M t) strict (label t (singleton x) (singleton y)) (.right p) ↔
      p = y ∧ x.2 = y.1 := by
  rw [accept_right_iff ht strict (singleton x) (singleton y) p.1 p.2]
  constructor
  · rintro ⟨hy, a, hx⟩
    rw [singleton_apply] at hx hy
    have hpy : p = y := by rcases p with ⟨j, b⟩; exact hy
    subst hpy
    have : (a, p.1) = x := hx
    exact ⟨rfl, (congrArg Prod.snd this).symm⟩
  · rintro ⟨rfl, hxy⟩
    refine ⟨(singleton_apply p p).mpr rfl, x.1, (singleton_apply x _).mpr ?_⟩
    exact Prod.ext rfl hxy.symm

/-! ### 8. Explicit `t ≥ 4` corollaries -/

theorem label_range_ge4 {t : ℕ} (ht : 4 ≤ t) (X Y : BoolMatrix t) (u : Row t) :
    0 < label t X Y u ∧ label t X Y u < M t :=
  label_range (by omega) X Y u

theorem label_injective_ge4 {t : ℕ} (ht : 4 ≤ t) (X Y : BoolMatrix t) :
    Function.Injective (label t X Y) :=
  label_injective (by omega) X Y

theorem accept_target_iff_ge4 {t : ℕ} (ht : 4 ≤ t) (strict : Bool)
    (X Y : BoolMatrix t) (a b : Fin t) :
    Accept (M t) strict (label t X Y) (.target (a, b)) ↔
      ∃ i : Fin t, X (a, i) = true ∧ Y (i, b) = true :=
  accept_target_iff (by omega) strict X Y a b

theorem accept_target_singleton_iff_ge4 {t : ℕ} (ht : 4 ≤ t) (strict : Bool)
    (x y z : Fin t × Fin t) :
    Accept (M t) strict (label t (singleton x) (singleton y)) (.target z) ↔
      x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 :=
  accept_target_singleton_iff (by omega) strict x y z

/-! ### 9. Axiom audit -/

#print axioms card_row
#print axioms right_sub_safe
#print axioms target_sub_safe
#print axioms label_range
#print axioms labelFin_range
#print axioms label_injective
#print axioms labelFin_injective
#print axioms label_injective_matrices
#print axioms zero_triple_iff
#print axioms zero_triple_sum_eq_M
#print axioms zero_triple_distinct
#print axioms accept_strict_iff_reuse
#print axioms accept_target_iff
#print axioms accept_target_pair_iff
#print axioms accept_left_iff
#print axioms accept_right_iff
#print axioms accept_all_rows_iff
#print axioms accept_labelFin_target_iff
#print axioms accept_target_singleton_iff
#print axioms accept_labelFin_target_singleton_iff
#print axioms accept_left_singleton_iff
#print axioms accept_right_singleton_iff
#print axioms label_range_ge4
#print axioms label_injective_ge4
#print axioms accept_target_iff_ge4
#print axioms accept_target_singleton_iff_ge4

end Arithmetic.BMM
