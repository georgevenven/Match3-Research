import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Determinant vanishing for low-rank-approximated matrices with small row denominators

This standalone module formalizes the finite determinant step from `sprint/vector_depth.md` §1:
an `n × n` real matrix `A + E`, where `A` has rank at most `r` with entries bounded by `B ≥ 1`
and `E` has entries bounded by `ε ≤ 1`, satisfies
`|(A + E).det| ≤ 2 ^ n * n! * B ^ (min r n) * ε ^ (n - r)` (and hence with `B ^ n` or `B ^ r`).
When clearing row denominators turns `A + E` into an integer matrix `Z` and the product of
denominator magnitudes with this bound is strictly less than `1`, the determinant vanishes and
`A + E` admits a nonzero integer right-kernel vector.
-/

noncomputable section

namespace RankCover

open Matrix Finset

/-- Row-wise selection matrix taking row `i` from `A` when `i ∈ S` and from `E` otherwise. -/
def rowSelect {n : ℕ} {R : Type*} (S : Finset (Fin n)) (A E : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i ∈ S then A i j else E i j

/-- Expansion of `det (A + E)` by choosing each row from either `A` or `E`. -/
theorem det_add_eq_sum_rowSelect {n : ℕ} {R : Type*} [CommRing R]
    (A E : Matrix (Fin n) (Fin n) R) :
    (A + E).det = ∑ S : Finset (Fin n), (rowSelect S A E).det := by
  classical
  rw [← Matrix.det_transpose (A + E)]
  simp_rw [← Matrix.det_transpose (rowSelect _ A E)]
  simp only [Matrix.det_apply, Matrix.transpose_apply, Matrix.add_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (A i (σ i) + E i (σ i))) =
        ∑ S : Finset (Fin n), ∏ i : Fin n, rowSelect S A E i (σ i) := by
    intro σ
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext S
      simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_mul_prod_compl S (fun i => rowSelect S A E i (σ i))]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [rowSelect, hi]
    · have hcompl : (Finset.univ : Finset (Fin n)) \ S = Sᶜ := by
        ext i
        simp
      rw [hcompl]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [rowSelect, hni]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Any row-selection matrix taking strictly more than `A.rank` rows from `A` has zero determinant. -/
theorem det_rowSelect_eq_zero_of_rank_lt {n : ℕ} {K : Type*} [Field K]
    (A E : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) (hS : A.rank < S.card) :
    (rowSelect S A E).det = 0 := by
  classical
  by_contra hdet
  set M := rowSelect S A E
  have hunit : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  let extMap : (S → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun c j => if h : j ∈ S then c ⟨j, h⟩ else 0
      map_add' := fun c₁ c₂ => by
        ext j
        by_cases h : j ∈ S <;> simp [h]
      map_smul' := fun a c => by
        ext j
        by_cases h : j ∈ S <;> simp [h] }
  have hext_inj : Function.Injective extMap := by
    intro c₁ c₂ hc
    ext ⟨j, hj⟩
    have hval := congr_fun hc j
    simpa [extMap, hj] using hval
  have hM_inj : Function.Injective Mᵀ.mulVecLin := by
    intro v₁ v₂ hv
    have hv' : Mᵀ *ᵥ v₁ = Mᵀ *ᵥ v₂ := hv
    have hinv := congr_arg (Mᵀ⁻¹ *ᵥ ·) hv'
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hinv
  let g : (S → K) →ₗ[K] (Fin n → K) := Mᵀ.mulVecLin.comp extMap
  have hg_inj : Function.Injective g := hM_inj.comp hext_inj
  have hrange_le : LinearMap.range g ≤ LinearMap.range Aᵀ.mulVecLin := by
    rintro y ⟨c, rfl⟩
    refine ⟨extMap c, ?_⟩
    ext k
    simp only [g, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [M, rowSelect, hj]
    · simp [extMap, hj]
  have hle : S.card ≤ A.rank := by
    have h1 : Module.finrank K (LinearMap.range g) = S.card := by
      rw [LinearMap.finrank_range_of_inj hg_inj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
    have h2 : Module.finrank K (LinearMap.range g) ≤
        Module.finrank K (LinearMap.range Aᵀ.mulVecLin) :=
      Submodule.finrank_mono hrange_le
    have h3 : Module.finrank K (LinearMap.range Aᵀ.mulVecLin) = A.rank := by
      rw [← Matrix.rank, Matrix.rank_transpose]
    omega
  omega

/-- Entrywise bound on the determinant of a single row-selection matrix. -/
theorem abs_det_rowSelect_le {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    {B ε : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(rowSelect S A E).det| ≤ (Nat.factorial n : ℝ) * B ^ S.card * ε ^ (n - S.card) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |Equiv.Perm.sign σ • ∏ i : Fin n, (rowSelect S A E)ᵀ (σ i) i| ≤
        B ^ S.card * ε ^ (n - S.card) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    simp only [Matrix.transpose_apply]
    rw [← Finset.prod_mul_prod_compl S (fun i => |rowSelect S A E i (σ i)|)]
    have h1 : (∏ i ∈ S, |rowSelect S A E i (σ i)|) ≤ B ^ S.card := by
      calc
        (∏ i ∈ S, |rowSelect S A E i (σ i)|)
            ≤ ∏ _i ∈ S, B := by
              refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i hi => ?_
              simp [rowSelect, hi, hA]
        _ = B ^ S.card := by simp
    have h2 : (∏ i ∈ Sᶜ, |rowSelect S A E i (σ i)|) ≤ ε ^ (n - S.card) := by
      have hcard : Sᶜ.card = n - S.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      calc
        (∏ i ∈ Sᶜ, |rowSelect S A E i (σ i)|)
            ≤ ∏ _i ∈ Sᶜ, ε := by
              refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i hi => ?_
              have hni : i ∉ S := Finset.mem_compl.mp hi
              simp [rowSelect, hni, hE]
        _ = ε ^ Sᶜ.card := by simp
        _ = ε ^ (n - S.card) := by rw [hcard]
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hB _)
  calc
    (∑ σ : Equiv.Perm (Fin n),
        |Equiv.Perm.sign σ • ∏ i : Fin n, (rowSelect S A E)ᵀ (σ i) i|)
        ≤ ∑ _σ : Equiv.Perm (Fin n), (B ^ S.card * ε ^ (n - S.card)) :=
          Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (B ^ S.card * ε ^ (n - S.card)) := by
          simp
    _ = (Nat.factorial n : ℝ) * B ^ S.card * ε ^ (n - S.card) := by
          rw [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Quantitative determinant bound for `A + E` with `rank A ≤ r`, using `B ^ (min r n)`. -/
theorem abs_det_add_le_min {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) {B ε : ℝ}
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(A + E).det| ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ (min r n) * ε ^ (n - r) := by
  classical
  cases n with
  | zero =>
    simp
  | succ m =>
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg (E 0 0)) (hE 0 0)
    rw [det_add_eq_sum_rowSelect]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ S : Finset (Fin (m + 1)),
        |(rowSelect S A E).det| ≤
          (Nat.factorial (m + 1) : ℝ) * B ^ (min r (m + 1)) * ε ^ ((m + 1) - r) := by
      intro S
      by_cases hcard : S.card ≤ r
      · refine (abs_det_rowSelect_le A E S hB0 hA hE).trans ?_
        have hSn : S.card ≤ m + 1 := by
          simpa using S.card_le_univ
        have hBpow : B ^ S.card ≤ B ^ (min r (m + 1)) :=
          pow_le_pow_right₀ hB (le_min hcard hSn)
        have hεpow : ε ^ ((m + 1) - S.card) ≤ ε ^ ((m + 1) - r) :=
          pow_le_pow_of_le_one hε0 hε (Nat.sub_le_sub_left hcard (m + 1))
        have hmul1 :
            (Nat.factorial (m + 1) : ℝ) * B ^ S.card ≤
              (Nat.factorial (m + 1) : ℝ) * B ^ (min r (m + 1)) :=
          mul_le_mul_of_nonneg_left hBpow (Nat.cast_nonneg _)
        exact mul_le_mul hmul1 hεpow (pow_nonneg hε0 _)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _))
      · have hlt : A.rank < S.card := lt_of_le_of_lt hr (Nat.lt_of_not_ge hcard)
        rw [det_rowSelect_eq_zero_of_rank_lt A E S hlt, abs_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _)) (pow_nonneg hε0 _)
    calc
      (∑ S : Finset (Fin (m + 1)), |(rowSelect S A E).det|)
          ≤ ∑ _S : Finset (Fin (m + 1)),
              ((Nat.factorial (m + 1) : ℝ) * B ^ (min r (m + 1)) * ε ^ ((m + 1) - r)) :=
            Finset.sum_le_sum fun S _ => hterm S
      _ = (Fintype.card (Finset (Fin (m + 1))) : ℝ) *
            ((Nat.factorial (m + 1) : ℝ) * B ^ (min r (m + 1)) * ε ^ ((m + 1) - r)) := by
            simp
      _ = (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) *
            B ^ (min r (m + 1)) * ε ^ ((m + 1) - r) := by
            rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
            ring

/-- Quantitative determinant bound `|(A + E).det| ≤ 2 ^ n * n! * B ^ n * ε ^ (n - r)`. -/
theorem abs_det_add_le {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) {B ε : ℝ}
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(A + E).det| ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r) := by
  cases n with
  | zero =>
    simp
  | succ m =>
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg (E 0 0)) (hE 0 0)
    refine (abs_det_add_le_min A E hr hB hε hA hE).trans ?_
    have hBpow : B ^ (min r (m + 1)) ≤ B ^ (m + 1) :=
      pow_le_pow_right₀ hB (min_le_right r (m + 1))
    have hcoeff : 0 ≤ (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) :=
      mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBpow hcoeff) (pow_nonneg hε0 _)

/-- Quantitative determinant bound using `B ^ r` in place of `B ^ n`. -/
theorem abs_det_add_le_rank_pow {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) {B ε : ℝ}
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(A + E).det| ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ r * ε ^ (n - r) := by
  cases n with
  | zero =>
    have h1 : (1 : ℝ) ≤ B ^ r := one_le_pow₀ hB
    simpa using h1
  | succ m =>
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg (E 0 0)) (hE 0 0)
    refine (abs_det_add_le_min A E hr hB hε hA hE).trans ?_
    have hBpow : B ^ (min r (m + 1)) ≤ B ^ r :=
      pow_le_pow_right₀ hB (min_le_left r (m + 1))
    have hcoeff : 0 ≤ (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) :=
      mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBpow hcoeff) (pow_nonneg hε0 _)

/-- Specialization of `abs_det_add_le` to an explicitly factored rank-`≤ r` matrix `U * V`. -/
theorem abs_det_add_le_of_mul {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) {B ε : ℝ}
    (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hUV : ∀ i j, |(U * V) i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(U * V + E).det| ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r) :=
  abs_det_add_le (U * V) E ((Matrix.rank_mul_le_left U V).trans U.rank_le_width) hB hε hUV hE

/-- Clearing row denominators relates `det M` to the integer determinant `det Z`. -/
theorem prod_mul_det_eq_int_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hZ : ∀ i j, d i * M i j = (Z i j : ℝ)) :
    (∏ i, d i) * M.det = (Z.det : ℝ) := by
  have hmat : Matrix.diagonal d * M = (Int.castRingHom ℝ).mapMatrix Z := by
    ext i j
    simp [Matrix.diagonal_mul, hZ]
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det] at hdet
  simpa using hdet

/-- Any nonzero real determinant whose rows clear to an integer matrix satisfies the lower bound
`1 ≤ (∏ i, |d i|) * |M.det|`. -/
theorem one_le_prod_abs_mul_abs_det_of_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hd : ∀ i, d i ≠ 0) (hZ : ∀ i j, d i * M i j = (Z i j : ℝ)) (hne : M.det ≠ 0) :
    1 ≤ (∏ i, |d i|) * |M.det| := by
  have hEq := prod_mul_det_eq_int_det M d Z hZ
  have hprod_ne : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hZne : Z.det ≠ 0 := by
    intro h0
    have hmul0 : (∏ i, d i) * M.det = 0 := by
      rw [hEq, h0, Int.cast_zero]
    exact (mul_ne_zero hprod_ne hne) hmul0
  have habs_int : (1 : ℤ) ≤ |Z.det| := Int.one_le_abs hZne
  have habs_real : (1 : ℝ) ≤ |(Z.det : ℝ)| := by
    exact_mod_cast habs_int
  rw [← hEq, abs_mul, Finset.abs_prod] at habs_real
  exact habs_real

/-- If clearing row denominators produces an integer matrix and `(∏ i, |d i|) * |M.det| < 1`,
then `M.det = 0`. -/
theorem det_eq_zero_of_row_int_clear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hd : ∀ i, d i ≠ 0) (hZ : ∀ i j, d i * M i j = (Z i j : ℝ))
    (hsmall : (∏ i, |d i|) * |M.det| < 1) :
    M.det = 0 := by
  by_contra hne
  exact not_le_of_gt hsmall (one_le_prod_abs_mul_abs_det_of_ne_zero M d Z hd hZ hne)

/-- Main determinant vanishing criterion: if `A` has rank `≤ r`, `|A i j| ≤ B` (`1 ≤ B`),
`|E i j| ≤ ε` (`ε ≤ 1`), clearing row denominators `d i ≠ 0` turns `A + E` into an integer matrix
`Z`, and `(∏ i, |d i|) * (2 ^ n * n! * B ^ n * ε ^ (n - r)) < 1`, then `(A + E).det = 0`. -/
theorem det_add_eq_zero_of_rank_le {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ)
    {B ε : ℝ} (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε)
    (hd : ∀ i, d i ≠ 0) (hZ : ∀ i j, d i * (A + E) i j = (Z i j : ℝ))
    (hsmall : (∏ i, |d i|) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r)) < 1) :
    (A + E).det = 0 := by
  have hdet_le := abs_det_add_le A E hr hB hε hA hE
  have hprod_nonneg : 0 ≤ ∏ i, |d i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hlt : (∏ i, |d i|) * |(A + E).det| < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdet_le hprod_nonneg) hsmall
  exact det_eq_zero_of_row_int_clear (A + E) d Z hd hZ hlt

/-- Uniform row-denominator variant of `det_add_eq_zero_of_rank_le`. -/
theorem det_add_eq_zero_of_rank_le_uniform {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ)
    {B ε D : ℝ} (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε)
    (hd : ∀ i, d i ≠ 0) (hdD : ∀ i, |d i| ≤ D)
    (hZ : ∀ i j, d i * (A + E) i j = (Z i j : ℝ))
    (hsmall : D ^ n * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r)) < 1) :
    (A + E).det = 0 := by
  cases n with
  | zero =>
    simp at hsmall
  | succ m =>
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg (E 0 0)) (hE 0 0)
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    have hprod_le : (∏ i : Fin (m + 1), |d i|) ≤ D ^ (m + 1) := by
      calc
        (∏ i : Fin (m + 1), |d i|) ≤ ∏ _i : Fin (m + 1), D :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hdD i
        _ = D ^ (m + 1) := by simp
    have hbound_nonneg :
        0 ≤ (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) * ε ^ ((m + 1) - r) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
          (pow_nonneg hB0 _))
        (pow_nonneg hε0 _)
    have hsmall' :
        (∏ i : Fin (m + 1), |d i|) *
          ((2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) * ε ^ ((m + 1) - r)) <
          1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hprod_le hbound_nonneg) hsmall
    exact det_add_eq_zero_of_rank_le A E d Z hr hB hε hA hE hd hZ hsmall'

/-- Under the hypotheses of `det_add_eq_zero_of_rank_le`, the cleared integer matrix `Z` and `A + E`
share a nonzero integer right-kernel vector. -/
theorem exists_int_mulVec_eq_zero_of_rank_le {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ)
    {B ε : ℝ} (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε)
    (hd : ∀ i, d i ≠ 0) (hZ : ∀ i j, d i * (A + E) i j = (Z i j : ℝ))
    (hsmall : (∏ i, |d i|) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r)) < 1) :
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ Z *ᵥ c = 0 ∧ (A + E) *ᵥ (fun j => (c j : ℝ)) = 0 := by
  have hdet0 : (A + E).det = 0 :=
    det_add_eq_zero_of_rank_le A E d Z hr hB hε hA hE hd hZ hsmall
  have hZdet : Z.det = 0 := by
    have hEq := prod_mul_det_eq_int_det (A + E) d Z hZ
    rw [hdet0, mul_zero] at hEq
    exact_mod_cast hEq.symm
  obtain ⟨c, hc0, hZc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hZdet
  refine ⟨c, hc0, hZc, ?_⟩
  ext i
  have hi : d i * ((A + E) *ᵥ (fun j => (c j : ℝ))) i = 0 := by
    calc
      d i * ((A + E) *ᵥ (fun j => (c j : ℝ))) i
          = ∑ j : Fin n, d i * ((A + E) i j * (c j : ℝ)) := by
              simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j : Fin n, (Z i j : ℝ) * (c j : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, hZ i j]
      _ = ((Z *ᵥ c) i : ℝ) := by
            simp [Matrix.mulVec, dotProduct]
      _ = 0 := by
            rw [hZc]
            simp
  exact (mul_eq_zero.mp hi).resolve_left (hd i)

end RankCover
