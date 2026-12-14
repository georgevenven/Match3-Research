import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant bounds from thin columns and scaled-integer change of basis

This standalone module formalizes the finite determinant step for thin-column perturbations:

1. If an `n × n` real matrix `B` has entries bounded in absolute value by `ε` on columns `j ∈ J`
   and by `M` on complement columns `j ∉ J`, then
   `|B.det| ≤ n! * ε ^ J.card * M ^ (n - J.card)`.
2. For an `n × n` real matrix `A` and change-of-basis matrix `U` with `L ≤ |U.det|`, entry bounds
   `|(A * U) i j| ≤ ε` on `j ∈ J` and `|(A * U) i j| ≤ M` on `j ∉ J` give
   `|A.det| * L ≤ n! * ε ^ J.card * M ^ (n - J.card)` (with `(A * U) i j = A i j` for `j ∉ J`
   whenever the complement columns of `U` are identity columns). When `0 ≤ ε ≤ M` and
   `n! * ε ^ k * M ^ (n - k) < |A.det| * L`, it follows that `J.card < k`.
3. If columns `j ∈ J` of `U` are row-scaled integer columns `U i j = w i * (c i j : ℝ)` and
   complement columns `j ∉ J` are identity columns, then
   `U.det = (∏ i ∈ J, w i) * ((c.submatrix Subtype.val Subtype.val).det : ℝ)` (and identically for
   any relabeling `Fin J.card ≃ J`), hence `∏ i ∈ J, |w i| ≤ |U.det|` whenever `U.det ≠ 0`
   (or whenever the `J × J` integer minor has nonzero determinant).
-/

noncomputable section

namespace ThinColumns

open Matrix Finset

/-- If a matrix `B` has entries bounded by `ε` on columns `J` and by `M` on complement columns
`Jᶜ`, then `|B.det| ≤ n! * ε ^ J.card * M ^ (n - J.card)`. Handles `0 ^ 0 = 1`, empty `J`,
full `J`, and `n = 0` without requiring extra sign hypotheses on `ε` or `M`. -/
theorem abs_det_le_of_col_bounds {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    {ε M : ℝ}
    (hJ : ∀ i, ∀ j ∈ J, |B i j| ≤ ε)
    (hJc : ∀ i, ∀ j ∉ J, |B i j| ≤ M) :
    |B.det| ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |Equiv.Perm.sign σ • ∏ j : Fin n, B (σ j) j| ≤
        ε ^ J.card * M ^ (n - J.card) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    rw [← Finset.prod_mul_prod_compl J (fun j => |B (σ j) j|)]
    have h1 : (∏ j ∈ J, |B (σ j) j|) ≤ ε ^ J.card := by
      calc
        (∏ j ∈ J, |B (σ j) j|) ≤ ∏ _j ∈ J, ε :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j hj => hJ (σ j) j hj
        _ = ε ^ J.card := by simp
    have h1_nonneg : 0 ≤ ε ^ J.card :=
      le_trans (Finset.prod_nonneg fun _ _ => abs_nonneg _) h1
    have h2 : (∏ j ∈ Jᶜ, |B (σ j) j|) ≤ M ^ (n - J.card) := by
      have hcard : Jᶜ.card = n - J.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      calc
        (∏ j ∈ Jᶜ, |B (σ j) j|) ≤ ∏ _j ∈ Jᶜ, M :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j hj =>
            hJc (σ j) j (Finset.mem_compl.mp hj)
        _ = M ^ Jᶜ.card := by simp
        _ = M ^ (n - J.card) := by rw [hcard]
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) h1_nonneg
  calc
    (∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ j : Fin n, B (σ j) j|)
        ≤ ∑ _σ : Equiv.Perm (Fin n), (ε ^ J.card * M ^ (n - J.card)) :=
          Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (ε ^ J.card * M ^ (n - J.card)) := by
          simp
    _ = (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) := by
          rw [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Change-of-basis determinant bound: if `L ≤ |U.det|`, `|(A * U) i j| ≤ ε` for `j ∈ J`, and
`|(A * U) i j| ≤ M` for `j ∉ J`, then `|A.det| * L ≤ n! * ε ^ J.card * M ^ (n - J.card)`. -/
theorem abs_det_mul_le_of_mul_col_bounds {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) {L ε M : ℝ}
    (hU : L ≤ |U.det|)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hAU_Jc : ∀ i, ∀ j ∉ J, |(A * U) i j| ≤ M) :
    |A.det| * L ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) := by
  calc
    |A.det| * L ≤ |A.det| * |U.det| := mul_le_mul_of_nonneg_left hU (abs_nonneg _)
    _ = |(A * U).det| := by rw [← abs_mul, ← Matrix.det_mul]
    _ ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) :=
      abs_det_le_of_col_bounds (A * U) J hAU_J hAU_Jc

/-- Divided form of `abs_det_mul_le_of_mul_col_bounds` when `0 < L`. -/
theorem abs_det_le_div_of_mul_col_bounds {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) {L ε M : ℝ}
    (hL : 0 < L) (hU : L ≤ |U.det|)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hAU_Jc : ∀ i, ∀ j ∉ J, |(A * U) i j| ≤ M) :
    |A.det| ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) / L :=
  (le_div_iff₀ hL).2 (abs_det_mul_le_of_mul_col_bounds A U J hU hAU_J hAU_Jc)

/-- If the complement columns (`j ∉ J`) of `U` agree with the identity matrix, then `A * U` agrees
with `A` on those complement columns. -/
theorem mul_apply_eq_of_compl_eq_one {n : ℕ} {R : Type*} [Semiring R]
    (A U : Matrix (Fin n) (Fin n) R) (J : Finset (Fin n))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) R) i j)
    (i : Fin n) {j : Fin n} (hj : j ∉ J) :
    (A * U) i j = A i j := by
  simp only [Matrix.mul_apply]
  calc
    (∑ k : Fin n, A i k * U k j)
        = ∑ k : Fin n, A i k * (if k = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hU_compl k j hj, Matrix.one_apply]
    _ = A i j := by simp

/-- Change-of-basis determinant bound when complement columns of `U` are identity columns:
the entry bound `M` is needed only on `A` itself outside `J`. -/
theorem abs_det_mul_le_of_compl_eq_one {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) {L ε M : ℝ}
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hU : L ≤ |U.det|)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hA_Jc : ∀ i, ∀ j ∉ J, |A i j| ≤ M) :
    |A.det| * L ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) := by
  refine abs_det_mul_le_of_mul_col_bounds A U J hU hAU_J fun i j hj => ?_
  rw [mul_apply_eq_of_compl_eq_one A U J hU_compl i hj]
  exact hA_Jc i j hj

/-- Monotonicity of `ε ^ m * M ^ (n - m)` in `m` when `0 ≤ ε ≤ M` and `k ≤ m ≤ n`,
valid including `ε = 0`, `M = 0`, and zero exponents. -/
theorem pow_mul_pow_sub_le_of_le {ε M : ℝ} (hε : 0 ≤ ε) (hεM : ε ≤ M)
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    ε ^ m * M ^ (n - m) ≤ ε ^ k * M ^ (n - k) := by
  have hM : 0 ≤ M := le_trans hε hεM
  have hm : ε ^ m = ε ^ k * ε ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  have hsub : M ^ (n - k) = M ^ (n - m) * M ^ (m - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow : ε ^ (m - k) ≤ M ^ (m - k) := pow_le_pow_left₀ hε hεM (m - k)
  calc
    ε ^ m * M ^ (n - m)
        = ε ^ k * ε ^ (m - k) * M ^ (n - m) := by rw [hm]
    _ ≤ ε ^ k * M ^ (m - k) * M ^ (n - m) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (pow_nonneg hε k)) (pow_nonneg hM _)
    _ = ε ^ k * (M ^ (n - m) * M ^ (m - k)) := by ring
    _ = ε ^ k * M ^ (n - k) := by rw [← hsub]

/-- Impossibility of `k` or more thin columns once `n! * ε ^ k * M ^ (n - k) < |A.det| * L`. -/
theorem card_lt_of_bound_lt {n k : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) {L ε M : ℝ}
    (hε : 0 ≤ ε) (hεM : ε ≤ M)
    (hU : L ≤ |U.det|)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hAU_Jc : ∀ i, ∀ j ∉ J, |(A * U) i j| ≤ M)
    (hsmall : (Nat.factorial n : ℝ) * ε ^ k * M ^ (n - k) < |A.det| * L) :
    J.card < k := by
  by_contra hnot
  have hkJ : k ≤ J.card := Nat.le_of_not_lt hnot
  have hJn : J.card ≤ n := by simpa using J.card_le_univ
  have hle1 : |A.det| * L ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) :=
    abs_det_mul_le_of_mul_col_bounds A U J hU hAU_J hAU_Jc
  have hmono : ε ^ J.card * M ^ (n - J.card) ≤ ε ^ k * M ^ (n - k) :=
    pow_mul_pow_sub_le_of_le hε hεM hkJ hJn
  have hle2 :
      (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) ≤
        (Nat.factorial n : ℝ) * ε ^ k * M ^ (n - k) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  exact not_lt_of_ge (hle1.trans hle2) hsmall

/-- Block-triangular reduction: if complement columns (`j ∉ J`) of `U` are identity columns, then
`U.det` equals the determinant of the `J × J` principal submatrix of `U`. -/
theorem det_eq_submatrix_det_of_compl_eq_one {n : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin n) (Fin n) R) (J : Finset (Fin n))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) R) i j) :
    U.det = (U.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det := by
  classical
  let e : {i // i ∈ J} ⊕ {i // i ∉ J} ≃ Fin n := Equiv.sumCompl (· ∈ J)
  have hreindex : (U.submatrix e e).det = U.det :=
    Matrix.det_submatrix_equiv_self e U
  have hblock :
      U.submatrix e e =
        Matrix.fromBlocks
          (U.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val)
          0
          (U.submatrix (Subtype.val : {i // i ∉ J} → Fin n) Subtype.val)
          1 := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp [e]
      | inr j =>
        have hne : i.1 ≠ j.1 := fun h => j.2 (h ▸ i.2)
        simp [e, hU_compl i.1 j.1 j.2, hne]
    | inr i =>
      cases b with
      | inl j =>
        simp [e]
      | inr j =>
        have hiff : (i.1 = j.1) ↔ (i = j) := Subtype.ext_iff.symm
        simp [e, hU_compl i.1 j.1 j.2, Matrix.one_apply, hiff]
  rw [← hreindex, hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Scaled-integer selected columns determinant formula: if columns `j ∈ J` satisfy
`U i j = w i * (c i j : ℝ)` with integer `c i j` and complement columns `j ∉ J` are identity
columns, then `U.det = (∏ i ∈ J, w i) * ((c.submatrix Subtype.val Subtype.val).det : ℝ)`. -/
theorem det_eq_prod_mul_int_submatrix_det {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ)
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    U.det =
      (∏ i ∈ J, w i) *
        ((c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det : ℝ) := by
  rw [det_eq_submatrix_det_of_compl_eq_one U J hU_compl]
  have hsub :
      U.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val =
        Matrix.diagonal (fun i : {i // i ∈ J} => w i.1) *
          (Int.castRingHom ℝ).mapMatrix
            (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val) := by
    ext i j
    simp [Matrix.diagonal_mul, hU_J i.1 j.1 j.2]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
  have hprod : (∏ i : {i // i ∈ J}, w i.1) = ∏ i ∈ J, w i :=
    Finset.prod_coe_sort J w
  rw [hprod]
  rfl

/-- Coordinate-relabeled form of `det_eq_prod_mul_int_submatrix_det` indexed by `Fin J.card` via
any bijection `e : Fin J.card ≃ {i // i ∈ J}`. -/
theorem det_eq_prod_mul_reindex_int_det {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin J.card ≃ {i // i ∈ J})
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    U.det =
      (∏ i ∈ J, w i) *
        ((c.submatrix (fun a => (e a).1) (fun b => (e b).1)).det : ℝ) := by
  rw [det_eq_prod_mul_int_submatrix_det U J w c hU_J hU_compl]
  have hdet :
      (c.submatrix (fun a => (e a).1) (fun b => (e b).1)).det =
        (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det := by
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using
      Matrix.det_reindex_self e.symm
        (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val)
  rw [hdet]

/-- Lower bound `∏ i ∈ J, |w i| ≤ |U.det|` when the `J × J` integer minor is nonzero. -/
theorem prod_abs_le_abs_det_of_int_minor_ne_zero {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ)
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hminor : (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det ≠ 0) :
    (∏ i ∈ J, |w i|) ≤ |U.det| := by
  rw [det_eq_prod_mul_int_submatrix_det U J w c hU_J hU_compl, abs_mul, Finset.abs_prod]
  have h1_int : (1 : ℤ) ≤ |(c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det| :=
    Int.one_le_abs hminor
  have h1 : (1 : ℝ) ≤ |((c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det : ℝ)| := by
    exact_mod_cast h1_int
  calc
    (∏ i ∈ J, |w i|) = (∏ i ∈ J, |w i|) * 1 := (mul_one _).symm
    _ ≤ (∏ i ∈ J, |w i|) *
          |((c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det : ℝ)| :=
        mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ => abs_nonneg _)

/-- Lower bound `∏ i ∈ J, |w i| ≤ |U.det|` whenever `U.det ≠ 0` (signs of `w` and the integer
minor handled without extra positivity hypotheses). -/
theorem prod_abs_le_abs_det_of_det_ne_zero {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ)
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hdet : U.det ≠ 0) :
    (∏ i ∈ J, |w i|) ≤ |U.det| := by
  have hminor : (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det ≠ 0 := by
    intro h0
    apply hdet
    rw [det_eq_prod_mul_int_submatrix_det U J w c hU_J hU_compl, h0, Int.cast_zero, mul_zero]
  exact prod_abs_le_abs_det_of_int_minor_ne_zero U J w c hU_J hU_compl hminor

/-- Combined determinant inequality for scaled-integer selected columns and identity complement
columns: `|A.det| * (∏ i ∈ J, |w i|) ≤ n! * ε ^ J.card * M ^ (n - J.card)`. -/
theorem abs_det_mul_prod_abs_le_of_scaled_int_cols {n : ℕ}
    (A U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ) {ε M : ℝ}
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hdet : U.det ≠ 0)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hA_Jc : ∀ i, ∀ j ∉ J, |A i j| ≤ M) :
    |A.det| * (∏ i ∈ J, |w i|) ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) :=
  abs_det_mul_le_of_compl_eq_one A U J hU_compl
    (prod_abs_le_abs_det_of_det_ne_zero U J w c hU_J hU_compl hdet) hAU_J hA_Jc

/-- Combined impossibility bound for scaled-integer selected columns: if `0 ≤ ε ≤ M` and
`n! * ε ^ k * M ^ (n - k) < |A.det| * (∏ i ∈ J, |w i|)`, then `J.card < k`. -/
theorem card_lt_of_scaled_int_cols_bound_lt {n k : ℕ}
    (A U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ) {ε M : ℝ}
    (hε : 0 ≤ ε) (hεM : ε ≤ M)
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hdet : U.det ≠ 0)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hA_Jc : ∀ i, ∀ j ∉ J, |A i j| ≤ M)
    (hsmall : (Nat.factorial n : ℝ) * ε ^ k * M ^ (n - k) < |A.det| * (∏ i ∈ J, |w i|)) :
    J.card < k := by
  refine card_lt_of_bound_lt A U J hε hεM
    (prod_abs_le_abs_det_of_det_ne_zero U J w c hU_J hU_compl hdet) hAU_J ?_ hsmall
  intro i j hj
  rw [mul_apply_eq_of_compl_eq_one A U J hU_compl i hj]
  exact hA_Jc i j hj

end ThinColumns
