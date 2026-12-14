import Grid
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Log

/-!
# Explicit Obstructions to Naive Wire Compilation under Floor and Grid Quantization

This file establishes unconditional obstructions to naively compiling entrywise `floor` or
fixed-grid truncation (`Grid.q` / `gridFloor S`) into low-rank wire products across a bipartite
cut.

## Main results

1. **Cut-flattening & wire-restriction rank bounds** (`Section 1`):
   - Matrix rank is subadditive (`rank_add_le`, `rank_sum_le`), so a sum of `r` rank-1 matrices
     has rank `≤ r` (`rank_sum_vecMulVec_le`, `rank_of_fin_sum_mul_le`).
   - Taking any submatrix cannot increase rank (`rank_submatrix_any_le`).
   - A bipartite tensor restriction `U(yL, yR) = ∑ xL, ∑ xR, T(xL, xR) * fL(xL, yL) * fR(xR, yR)`
     satisfies `U.rank ≤ T.rank` (`rank_bipartiteRes_le`), so a sum of bipartite restrictions of
     wires of capacities `w k` has cut-flattening rank `≤ ∑ k, w k` (`rank_sum_bipartiteRes_wire_le`).

2. **Unit lower-triangular rank & arbitrary-tie lower bound** (`Section 2`):
   - `unitLower d` (`1[j ≤ i]`) has exact rank `d` (`rank_unitLower`), as do `c • unitLower d`
     (`rank_smul_unitLower`) and `c • (K·J + unitLower d)` for `K + 1 ≠ 0` (`rank_offset_unitLower`).
   - Any matrix agreeing with `c • unitLower d` off the diagonal (`j < i → c`, `i < j → 0`) with
     **arbitrary** diagonal entries (modeling deterministic, adversarial, or any realization of
     random tie-breaking at `i = j`) has rank `≥ d / 2` (`rank_ge_half_of_strictTri`), and this
     bound `d / 2` is sharp (`exists_tie_matrix_rank_eq_half`).

3. **Exact dyadic floor obstruction** (`Section 3`):
   - For `d ≥ 2`, `linMat d D i j = 1 + (i - j) / D` has exact rank `2` (`rank_linMat_eq_two`),
     and for `D ≥ d` (in particular `D = 2 * d` or the dyadic power of two `D = 2 ^ dyadicExp d`
     with `2 * d ≤ 2 ^ dyadicExp d ≤ 4 * d`) its entrywise `floor` equals `unitLower d` of rank `d`
     (`floorMat_linMat`, `dyadic_floor_obstruction`).

4. **Arbitrary scale `1 / S`, exact `Grid.q R`, strict entrywise error `< 1 / S`, perturbation
   robustness, and small relative error** (`Section 4`):
   - For any `S > 0`, `gridFloor S x = ⌊S * x⌋ / S` (which specializes to `Grid.q R` at
     `S = R ^ 192`) maps the rank-2 matrix `scaledLinMat d D S = (1 / S) • linMat d D` to
     `(1 / S) • unitLower d` of rank `d`, with strict entrywise error `< 1 / S`
     (`gridFloorMat_scaledLinMat`, `scaledLinMat_entrywise_err_lt`, `grid_q_obstruction`).
   - A centered rank-2 matrix `centeredLinMat d D S` approximates `(1 / S) • unitLower d` to
     strict entrywise error `< 1 / (2 * S)` (`centeredLinMat_entrywise_err_lt`).
   - A half-step shifted rank-2 matrix `shiftedLinMat d D S` avoids all grid boundaries, so
     even after ANY pre-quantization perturbation `|E i j| < 1 / (2 * D * S)`, `gridFloor S`
     still produces `(1 / S) • unitLower d` of rank `d` (`gridFloorMat_shiftedLinMat_add`).
   - Adding `(K : ℝ) / S` preserves pre-quantization rank `≤ 2`, post-quantization rank `d`,
     and entrywise error `< 1 / S`, while driving relative error below `1 / K` (`offsetLinMat_*`).

5. **Normalized low-rank numerators, rank-2 logits, and arbitrary/random ties** (`Section 5`):
   - A normalized ratio `num i j / Z i` with row-only positive denominator `Z i` (realized by a
     2-token uniform-logit softmax head or 3-token anchored head) has pre-floor rank `≤ 2` and
     post-`gridFloor S` rank `d`.
   - A 2-token softmax head with rank-2 logits `α i - α j` (`StrictMono α`), rank-1 unnormalized
     numerator, and rank-2 denominator drops under `gridFloor S` / `Grid.q R` to
     `(1 / S) • unitLower d` of rank `d` (`rank_gridFloorMat_logitSoftmax`).
   - Under ANY rounding/tie-breaking operator on the `1 / S` boundary (including any realization
     of random ties at `i = j`), both the linear dyadic and rank-2 logit constructions retain
     rank `≥ d / 2` (`rank_any_rounding_scaledLinMat`, `rank_any_rounding_logitSoftmax`).

6. **Packaged wire-compilation obstructions** (`Section 6`).
-/

noncomputable section

namespace Arithmetic.Floors

open Finset Matrix

/-! ## Section 1: Cut-flattening and wire-restriction rank bounds -/

section RankBounds

/-- Matrix rank is subadditive over a field. -/
theorem rank_add_le {m n R : Type*} [Fintype m] [Fintype n] [Field R]
    (A B : Matrix m n R) : (A + B).rank ≤ A.rank + B.rank := by
  have hle :
      LinearMap.range (A + B).mulVecLin ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp
    rw [hadd]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have h1 :
      (A + B).rank ≤
        Module.finrank R (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule R (m → R)) :=
    Submodule.finrank_mono hle
  have h2 :=
    Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change (A + B).rank ≤
    Module.finrank R (LinearMap.range A.mulVecLin) +
      Module.finrank R (LinearMap.range B.mulVecLin)
  omega

/-- Matrix rank of a finite sum is at most the sum of ranks. -/
theorem rank_sum_le {ι m n R : Type*} [DecidableEq ι] [Fintype m] [Fintype n] [Field R]
    (s : Finset ι) (F : ι → Matrix m n R) :
    (∑ k ∈ s, F k).rank ≤ ∑ k ∈ s, (F k).rank := by
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (rank_add_le (F a) (∑ k ∈ s, F k)).trans (Nat.add_le_add_left ih _)

/-- A sum of `s.card` rank-1 matrices over a field has rank at most `s.card`. -/
theorem rank_sum_vecMulVec_le {ι m n R : Type*} [DecidableEq ι] [Fintype m] [Fintype n] [Field R]
    (s : Finset ι) (u : ι → m → R) (v : ι → n → R) :
    (∑ k ∈ s, Matrix.vecMulVec (u k) (v k)).rank ≤ s.card := by
  calc
    (∑ k ∈ s, Matrix.vecMulVec (u k) (v k)).rank
        ≤ ∑ k ∈ s, (Matrix.vecMulVec (u k) (v k)).rank := rank_sum_le s _
    _ ≤ ∑ _k ∈ s, 1 := Finset.sum_le_sum fun k _ => Matrix.rank_vecMulVec_le (u k) (v k)
    _ = s.card := by simp

/-- Entrywise form of `rank_sum_vecMulVec_le`. -/
theorem rank_of_sum_mul_le {ι m n R : Type*} [DecidableEq ι] [Fintype m] [Fintype n] [Field R]
    (s : Finset ι) (u : ι → m → R) (v : ι → n → R) :
    (Matrix.of fun i j => ∑ k ∈ s, u k i * v k j).rank ≤ s.card := by
  have heq :
      (Matrix.of fun i j => ∑ k ∈ s, u k i * v k j) =
        ∑ k ∈ s, Matrix.vecMulVec (u k) (v k) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [heq]
  exact rank_sum_vecMulVec_le s u v

/-- A sum of `r` rank-1 terms factors as an `m × r` times `r × n` product and has rank `≤ r`,
over any nontrivial commutative ring. -/
theorem rank_of_fin_sum_mul_le {m n R : Type*} {r : ℕ} [Fintype n] [CommRing R] [Nontrivial R]
    (u : Fin r → m → R) (v : Fin r → n → R) :
    (Matrix.of fun i j => ∑ k : Fin r, u k i * v k j).rank ≤ r := by
  let U : Matrix m (Fin r) R := Matrix.of fun i k => u k i
  let V : Matrix (Fin r) n R := Matrix.of fun k j => v k j
  have hmul : (Matrix.of fun i j => ∑ k : Fin r, u k i * v k j) = U * V := by
    ext i j
    simp [U, V, Matrix.mul_apply]
  rw [hmul]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U |>.trans (by simp))

/-- Passing to an arbitrary submatrix cannot increase rank. -/
theorem rank_submatrix_any_le {m m₀ n n₀ R : Type*}
    [Fintype m] [Fintype n] [Fintype n₀] [DecidableEq m] [DecidableEq n]
    [CommRing R] (A : Matrix m n R) (r : m₀ → m) (c : n₀ → n) :
    (A.submatrix r c).rank ≤ A.rank := by
  let P : Matrix m₀ m R := Matrix.of fun i k => if k = r i then 1 else 0
  let Q : Matrix n n₀ R := Matrix.of fun l j => if l = c j then 1 else 0
  have hmul : A.submatrix r c = P * A * Q := by
    ext i j
    simp [P, Q, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hmul]
  exact (Matrix.rank_mul_le_left (P * A) Q).trans (Matrix.rank_mul_le_right P A)

/-- Flatten a tensor `T : X → R` across a bipartite cut `e : A × B ≃ X`. -/
def flattenCut {X A B R : Type*} (e : A × B ≃ X) (T : X → R) : Matrix A B R :=
  Matrix.of fun a b => T (e (a, b))

/-- A bipartite tensor restriction (applying independent linear maps `fL` on the left side and `fR`
on the right side), corresponding to `Layout.Res` specialized across a two-sided cut. -/
def bipartiteRes {XL XR YL YR R : Type*} [Fintype XL] [Fintype XR] [CommSemiring R]
    (T : Matrix XL XR R) (fL : XL → YL → R) (fR : XR → YR → R) : Matrix YL YR R :=
  Matrix.of fun yL yR => ∑ xL, ∑ xR, T xL xR * fL xL yL * fR xR yR

theorem bipartiteRes_eq_mul {XL XR YL YR R : Type*} [Fintype XL] [Fintype XR] [CommSemiring R]
    (T : Matrix XL XR R) (fL : XL → YL → R) (fR : XR → YR → R) :
    bipartiteRes T fL fR = (Matrix.of fL)ᵀ * T * Matrix.of fR := by
  ext yL yR
  simp only [bipartiteRes, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xL _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun xR _ => ?_
  ring

/-- A bipartite tensor restriction cannot increase matrix rank across the cut. -/
theorem rank_bipartiteRes_le {XL XR YL YR R : Type*} [Fintype XL] [Fintype XR] [Fintype YR]
    [CommRing R] (T : Matrix XL XR R) (fL : XL → YL → R) (fR : XR → YR → R) :
    (bipartiteRes T fL fR).rank ≤ T.rank := by
  rw [bipartiteRes_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A wire of capacity (dimension) `w` across a bipartite cut: the `w × w` identity matrix. -/
def wireMatrix (w : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin w) (Fin w) R :=
  (1 : Matrix (Fin w) (Fin w) R)

theorem rank_wireMatrix (w : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (wireMatrix w R).rank = w := by
  simp [wireMatrix, Matrix.rank_one]

/-- A tensor flattened across a cut `e : A × B ≃ X` that decomposes as a sum of `s.card`
cut-pure (rank-1) tensors has rank at most `s.card`. -/
theorem rank_flattenCut_sum_pure_le {ι X A B R : Type*} [DecidableEq ι]
    [Fintype A] [Fintype B] [Field R] (e : A × B ≃ X) (T : X → R)
    (s : Finset ι) (u : ι → A → R) (v : ι → B → R)
    (hT : ∀ a b, T (e (a, b)) = ∑ k ∈ s, u k a * v k b) :
    (flattenCut e T).rank ≤ s.card := by
  have heq : flattenCut e T = Matrix.of fun a b => ∑ k ∈ s, u k a * v k b := by
    ext a b
    exact hT a b
  rw [heq]
  exact rank_of_sum_mul_le s u v

/-- A sum of bipartite restrictions of wires of capacities `w k` has cut rank at most `∑ k, w k`. -/
theorem rank_sum_bipartiteRes_wire_le {ι A B R : Type*} [DecidableEq ι]
    [Fintype A] [Fintype B] [Field R] (s : Finset ι) (w : ι → ℕ)
    (fL : ∀ k, Fin (w k) → A → R) (fR : ∀ k, Fin (w k) → B → R) :
    (∑ k ∈ s, bipartiteRes (wireMatrix (w k) R) (fL k) (fR k)).rank ≤ ∑ k ∈ s, w k := by
  calc
    (∑ k ∈ s, bipartiteRes (wireMatrix (w k) R) (fL k) (fR k)).rank
        ≤ ∑ k ∈ s, (bipartiteRes (wireMatrix (w k) R) (fL k) (fR k)).rank := rank_sum_le s _
    _ ≤ ∑ k ∈ s, (wireMatrix (w k) R).rank :=
        Finset.sum_le_sum fun k _ => rank_bipartiteRes_le _ _ _
    _ = ∑ k ∈ s, w k := Finset.sum_congr rfl fun k _ => rank_wireMatrix (w k) R

/-- Cut-flattened version of `rank_sum_bipartiteRes_wire_le`. -/
theorem rank_flattenCut_sum_wireRes_le {ι X A B R : Type*} [DecidableEq ι]
    [Fintype A] [Fintype B] [Field R] (e : A × B ≃ X) (T : X → R)
    (s : Finset ι) (w : ι → ℕ)
    (fL : ∀ k, Fin (w k) → A → R) (fR : ∀ k, Fin (w k) → B → R)
    (hT : flattenCut e T = ∑ k ∈ s, bipartiteRes (wireMatrix (w k) R) (fL k) (fR k)) :
    (flattenCut e T).rank ≤ ∑ k ∈ s, w k := by
  rw [hT]
  exact rank_sum_bipartiteRes_wire_le s w fL fR

end RankBounds

/-! ## Section 2: Unit lower-triangular matrix, exact rank `d`, and arbitrary-tie lower bound `d / 2` -/

section Triangular

/-- The `d × d` unit lower-triangular matrix `1[i ≥ j]`. -/
def unitLower (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if j.val ≤ i.val then 1 else 0

/-- Explicit lower-bidiagonal left inverse of `unitLower d`. -/
def diffMat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if j.val = i.val then 1 else if j.val + 1 = i.val then -1 else 0

theorem diffMat_mul_unitLower (d : ℕ) : diffMat d * unitLower d = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val = 0
  · have hsum :
        (∑ k : Fin d, diffMat d i k * unitLower d k j) =
          ∑ k : Fin d, if k = i then unitLower d k j else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [diffMat, Matrix.of_apply]
      have hne : k.val + 1 ≠ i.val := by omega
      by_cases hki : k = i
      · subst hki; simp
      · have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
        simp [hki, hval, hne]
    rw [hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, unitLower, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hgt : ¬ j.val ≤ i.val := by
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      simp [hij, hgt]
  · let i' : Fin d := ⟨i.val - 1, by omega⟩
    have hsum :
        (∑ k : Fin d, diffMat d i k * unitLower d k j) =
          (∑ k : Fin d, if k = i then unitLower d k j else 0) +
            (∑ k : Fin d, if k = i' then -unitLower d k j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [diffMat, Matrix.of_apply]
      by_cases hki : k = i
      · subst hki
        have hki' : k ≠ i' := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega
        simp [hki']
      · by_cases hki' : k = i'
        · subst hki'
          have hval : i'.val ≠ i.val := by dsimp [i']; omega
          have hsucc : i'.val + 1 = i.val := by dsimp [i']; omega
          simp [hki, hval, hsucc]
        · have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
          have hsucc : k.val + 1 ≠ i.val := by
            intro h; apply hki'; exact Fin.ext (by dsimp [i']; omega)
          simp [hki, hki', hval, hsucc]
    rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, unitLower, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ i.val ≤ i'.val := by dsimp [i']; omega
      simp [hnot]
    · by_cases hji : j.val ≤ i.val
      · have hji' : j.val ≤ i'.val := by
          have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
          dsimp [i']; omega
        simp [hij, hji, hji']
      · have hji' : ¬ j.val ≤ i'.val := by dsimp [i']; omega
        simp [hij, hji, hji']

/-- `unitLower d` has full rank `d`. -/
theorem rank_unitLower (d : ℕ) : (unitLower d).rank = d := by
  apply le_antisymm (Matrix.rank_le_width (unitLower d))
  have h1 : (diffMat d * unitLower d).rank ≤ (unitLower d).rank :=
    Matrix.rank_mul_le_right (diffMat d) (unitLower d)
  rw [diffMat_mul_unitLower, Matrix.rank_one, Fintype.card_fin] at h1
  exact h1

/-- Any nonzero scalar multiple of `unitLower d` has full rank `d`. -/
theorem rank_smul_unitLower (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (c • unitLower d).rank = d := by
  apply le_antisymm (Matrix.rank_le_width (c • unitLower d))
  have hmul : (c⁻¹ • diffMat d) * (c • unitLower d) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      diffMat_mul_unitLower]
  have h1 : ((c⁻¹ • diffMat d) * (c • unitLower d)).rank ≤ (c • unitLower d).rank :=
    Matrix.rank_mul_le_right _ _
  rw [hmul, Matrix.rank_one, Fintype.card_fin] at h1
  exact h1

/-- Adding a constant all-`K` matrix (with `K + 1 ≠ 0`, e.g. any `K ≥ 0`) to `unitLower d`
still leaves exact full rank `d`. -/
theorem rank_const_add_unitLower (d : ℕ) {K : ℝ} (hK : K + 1 ≠ 0) :
    (Matrix.of (fun _ _ : Fin d => K) + unitLower d).rank = d := by
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun _ _ => K) + unitLower d
  let M : Matrix (Fin d) (Fin d) ℝ := diffMat d * A
  let E : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j =>
      if i.val = 0 then
        if j.val = 0 then (K + 1)⁻¹ else -K * (K + 1)⁻¹
      else
        if i = j then 1 else 0
  have hM :
      ∀ i j : Fin d,
        M i j =
          if i.val = 0 then
            if j.val = 0 then K + 1 else K
          else
            if i = j then 1 else 0 := by
    intro i j
    have hmul :
        M i j =
          (diffMat d * Matrix.of (fun _ _ : Fin d => K)) i j +
            (diffMat d * unitLower d) i j := by
      dsimp [M, A]
      rw [Matrix.mul_add, Matrix.add_apply]
    rw [hmul, diffMat_mul_unitLower, Matrix.one_apply]
    by_cases hi : i.val = 0
    · have hconst : (diffMat d * Matrix.of (fun _ _ : Fin d => K)) i j = K := by
        rw [Matrix.mul_apply]
        have hsum :
            (∑ k : Fin d, diffMat d i k * K) = ∑ k : Fin d, if k = i then K else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [diffMat, Matrix.of_apply]
          have hne : k.val + 1 ≠ i.val := by omega
          by_cases hki : k = i
          · subst hki; simp
          · have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
            simp [hki, hval, hne]
        simpa [Matrix.of_apply] using hsum.trans (by simp)
      rw [hconst]
      by_cases hj : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        simp [hj, hij]
      · have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi)
        simp [hi, hj, hij]
    · have hconst : (diffMat d * Matrix.of (fun _ _ : Fin d => K)) i j = 0 := by
        let i' : Fin d := ⟨i.val - 1, by omega⟩
        rw [Matrix.mul_apply]
        have hsum :
            (∑ k : Fin d, diffMat d i k * K) =
              (∑ k : Fin d, if k = i then K else 0) +
                (∑ k : Fin d, if k = i' then -K else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [diffMat, Matrix.of_apply]
          by_cases hki : k = i
          · subst hki
            have hki' : k ≠ i' := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega
            simp [hki']
          · by_cases hki' : k = i'
            · subst hki'
              have hval : i'.val ≠ i.val := by dsimp [i']; omega
              have hsucc : i'.val + 1 = i.val := by dsimp [i']; omega
              simp [hki, hval, hsucc]
            · have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
              have hsucc : k.val + 1 ≠ i.val := by
                intro h; apply hki'; exact Fin.ext (by dsimp [i']; omega)
              simp [hki, hki', hval, hsucc]
        simpa [Matrix.of_apply] using hsum.trans (by simp)
      rw [hconst, zero_add]
      simp [hi]
  have hEM : E * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        have hsum :
            (∑ k : Fin d, E i k * M k j) = ∑ k : Fin d, if k = i then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hM k j]
          by_cases hki : k = i
          · subst hki
            simp only [E, Matrix.of_apply, hi, hj, ↓reduceIte]
            exact inv_mul_cancel₀ hK
          · have hk0 : k.val ≠ 0 := fun h => hki (Fin.ext (by omega))
            have hkj : k ≠ j := fun h => hki (h.trans hij.symm)
            simp [hki, hk0, hkj]
        rw [hsum, Finset.sum_ite_eq']
        simp [hij]
      · have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi)
        have hsum :
            (∑ k : Fin d, E i k * M k j) =
              (∑ k : Fin d, if k = i then (K + 1)⁻¹ * K else 0) +
                (∑ k : Fin d, if k = j then -K * (K + 1)⁻¹ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hM k j]
          by_cases hki : k = i
          · subst hki
            simp [E, hi, hj, hij]
          · by_cases hkj : k = j
            · subst hkj
              simp [E, hi, hj, hki]
            · have hk0 : k.val ≠ 0 := fun h => hki (Fin.ext (by omega))
              simp [hki, hkj, hk0]
        rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, hij]
        ring
    · have hsum :
          (∑ k : Fin d, E i k * M k j) = ∑ k : Fin d, if k = i then M k j else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [E, hi]
        · have hik : i ≠ k := fun h => hki h.symm
          simp [E, hi, hki, hik]
      rw [hsum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [hM i j]
      simp [hi]
  apply le_antisymm (Matrix.rank_le_width A)
  have h1 : ((E * diffMat d) * A).rank ≤ A.rank := Matrix.rank_mul_le_right _ _
  rw [Matrix.mul_assoc, hEM, Matrix.rank_one, Fintype.card_fin] at h1
  exact h1

/-- Nonzero scalar multiple of `K·J + unitLower d` has full rank `d` whenever `K + 1 ≠ 0`. -/
theorem rank_smul_const_add_unitLower (d : ℕ) {K c : ℝ} (hK : K + 1 ≠ 0) (hc : c ≠ 0) :
    (c • (Matrix.of (fun _ _ : Fin d => K) + unitLower d)).rank = d := by
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun _ _ => K) + unitLower d
  have hscale : B = c⁻¹ • (c • B) := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  apply le_antisymm (Matrix.rank_le_width (c • B))
  calc
    d = B.rank := (rank_const_add_unitLower d hK).symm
    _ = (c⁻¹ • (c • B)).rank := by rw [← hscale]
    _ = ((c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) * (c • B)).rank := by
        rw [Matrix.smul_mul, Matrix.one_mul]
    _ ≤ (c • B).rank := Matrix.rank_mul_le_right _ _

/-- **Arbitrary / random diagonal tie-breaking lower bound**:
any matrix with `M i j = c ≠ 0` strictly below the diagonal (`j < i`) and `M i j = 0`
strictly above the diagonal (`i < j`), with **completely arbitrary** diagonal entries `M i i`,
has rank at least `d / 2`. -/
theorem rank_ge_half_of_strictTri {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hlo : ∀ i j : Fin d, j.val < i.val → M i j = c)
    (hhi : ∀ i j : Fin d, i.val < j.val → M i j = 0) :
    d / 2 ≤ M.rank := by
  let m : ℕ := d / 2
  let oddIdx : Fin m → Fin d := fun k => ⟨2 * k.val + 1, by omega⟩
  let evenIdx : Fin m → Fin d := fun l => ⟨2 * l.val, by omega⟩
  have hsub : M.submatrix oddIdx evenIdx = c • unitLower m := by
    ext k l
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, unitLower, Matrix.of_apply, smul_eq_mul]
    by_cases hlk : l.val ≤ k.val
    · have hlt : (evenIdx l).val < (oddIdx k).val := by dsimp [oddIdx, evenIdx]; omega
      rw [hlo _ _ hlt, if_pos hlk, mul_one]
    · have hlt : (oddIdx k).val < (evenIdx l).val := by dsimp [oddIdx, evenIdx]; omega
      rw [hhi _ _ hlt, if_neg hlk, mul_zero]
  calc
    d / 2 = m := rfl
    _ = (c • unitLower m).rank := (rank_smul_unitLower m hc).symm
    _ = (M.submatrix oddIdx evenIdx).rank := by rw [hsub]
    _ ≤ M.rank := rank_submatrix_any_le M oddIdx evenIdx

/-- Replace the diagonal of `M` by an arbitrary tie-breaking vector `τ : Fin d → ℝ`. -/
def tieBroken {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (τ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i = j then τ i else M i j

/-- Sharpness of `rank_ge_half_of_strictTri`: alternating diagonal ties `0, 1, 0, 1, ...`
achieve rank exactly `d / 2`. -/
theorem exists_tie_matrix_rank_eq_half (d : ℕ) :
    ∃ τ : Fin d → ℝ,
      (∀ i, τ i = 0 ∨ τ i = 1) ∧
        (tieBroken (unitLower d) τ).rank = d / 2 := by
  let τ : Fin d → ℝ := fun i => if i.val % 2 = 1 then 1 else 0
  refine ⟨τ, fun i => by dsimp [τ]; split_ifs <;> simp, ?_⟩
  let M := tieBroken (unitLower d) τ
  have hge : d / 2 ≤ M.rank := by
    refine rank_ge_half_of_strictTri (c := 1) one_ne_zero M ?_ ?_
    · intro i j hlt
      have hij : i ≠ j := fun h => by subst h; omega
      simp only [M, tieBroken, unitLower, Matrix.of_apply, hij, ↓reduceIte, hlt.le]
    · intro i j hlt
      have hij : i ≠ j := fun h => by subst h; omega
      have hnot : ¬ j.val ≤ i.val := by omega
      simp only [M, tieBroken, unitLower, Matrix.of_apply, hij, ↓reduceIte, hnot]
  let u : Fin (d / 2) → Fin d → ℝ := fun k i => if 2 * k.val + 1 ≤ i.val then 1 else 0
  let v : Fin (d / 2) → Fin d → ℝ :=
    fun k j => if j.val = 2 * k.val ∨ j.val = 2 * k.val + 1 then 1 else 0
  have hfac : M = Matrix.of fun i j => ∑ k : Fin (d / 2), u k i * v k j := by
    ext i j
    simp only [Matrix.of_apply]
    by_cases hjb : j.val / 2 < d / 2
    · let k₀ : Fin (d / 2) := ⟨j.val / 2, hjb⟩
      have hsum :
          (∑ k : Fin (d / 2), u k i * v k j) =
            ∑ k : Fin (d / 2), if k = k₀ then u k i else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = k₀
        · subst hk
          have hv : v k₀ j = 1 := by
            dsimp [v, k₀]
            rw [if_pos (by omega)]
          simp [hv]
        · have hv : v k j = 0 := by
            dsimp [v]
            rw [if_neg]
            intro h
            apply hk
            exact Fin.ext (by dsimp [k₀]; omega)
          simp [hk, hv]
      rw [hsum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, u, k₀, M, tieBroken, unitLower, τ, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hodd : i.val % 2 = 1
        · have hle : 2 * (i.val / 2) + 1 ≤ i.val := by omega
          simp [hodd, hle]
        · have hnot : ¬ 2 * (i.val / 2) + 1 ≤ i.val := by omega
          simp [hodd, hnot]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hji : j.val ≤ i.val
        · have hle : 2 * (j.val / 2) + 1 ≤ i.val := by omega
          simp [hij, hji, hle]
        · have hnot : ¬ 2 * (j.val / 2) + 1 ≤ i.val := by omega
          simp [hij, hji, hnot]
    · have hsum : (∑ k : Fin (d / 2), u k i * v k j) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hv : v k j = 0 := by
          dsimp [v]
          rw [if_neg]
          omega
        simp [hv]
      rw [hsum]
      have hjlast : j.val = d - 1 ∧ d % 2 = 1 := by omega
      simp only [M, tieBroken, unitLower, τ, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        have heven : i.val % 2 ≠ 1 := by omega
        simp [heven]
      · have hnot : ¬ j.val ≤ i.val := by
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        simp [hij, hnot]
  have hle : M.rank ≤ d / 2 := by
    rw [hfac]
    exact rank_of_fin_sum_mul_le u v
  exact le_antisymm hle hge

end Triangular

/-! ## Section 3: Explicit dyadic rank-2 matrix dropping under `floor` to `unitLower d` -/

section FloorObstruction

/-- The rank-`≤ 2` linear ramp matrix `1 + (i - j) / D`. -/
def linMat (d : ℕ) (D : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => 1 + ((i.val : ℝ) - (j.val : ℝ)) / D

/-- Entrywise integer floor of a real matrix. -/
def floorMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (⌊A i j⌋ : ℝ)

/-- Dyadic membership: `x ∈ 2^(-b) ℤ`. -/
def isDyadic (b : ℕ) (x : ℝ) : Prop :=
  ∃ z : ℤ, x = (z : ℝ) / (2 : ℝ) ^ b

/-- Explicit power-of-two exponent `b = ⌊log₂(2d)⌋ + 1` satisfying `2d < 2^b ≤ 4d`. -/
def dyadicExp (d : ℕ) : ℕ :=
  Nat.log 2 (2 * d) + 1

theorem two_mul_lt_pow_dyadicExp (d : ℕ) : 2 * d < 2 ^ dyadicExp d :=
  Nat.lt_pow_succ_log_self (by norm_num) (2 * d)

theorem two_mul_le_pow_dyadicExp (d : ℕ) : 2 * d ≤ 2 ^ dyadicExp d :=
  (two_mul_lt_pow_dyadicExp d).le

theorem pow_dyadicExp_le_four_mul {d : ℕ} (hd : 1 ≤ d) : 2 ^ dyadicExp d ≤ 4 * d := by
  have hlog : 2 ^ Nat.log 2 (2 * d) ≤ 2 * d :=
    Nat.pow_log_le_self 2 (by omega)
  have hpow : 2 ^ dyadicExp d = 2 ^ Nat.log 2 (2 * d) * 2 := by
    simp [dyadicExp, pow_succ]
  omega

theorem linMat_pow_two_dyadic (d b : ℕ) (i j : Fin d) :
    isDyadic b (linMat d ((2 : ℝ) ^ b) i j) := by
  refine ⟨(2 ^ b : ℤ) + (i.val : ℤ) - (j.val : ℤ), ?_⟩
  simp only [linMat, Matrix.of_apply]
  have hpow : ((2 : ℝ) ^ b) ≠ 0 := by positivity
  push_cast
  field_simp [hpow]
  ring

theorem rank_linMat_le_two (d : ℕ) (D : ℝ) : (linMat d D).rank ≤ 2 := by
  let u : Fin 2 → Fin d → ℝ := fun k i =>
    if k.val = 0 then 1 + (i.val : ℝ) / D else -(1 / D)
  let v : Fin 2 → Fin d → ℝ := fun k j =>
    if k.val = 0 then 1 else (j.val : ℝ)
  have hfac : linMat d D = Matrix.of fun i j => ∑ k : Fin 2, u k i * v k j := by
    ext i j
    simp only [linMat, Matrix.of_apply, Fin.sum_univ_two, u, v, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero]
    ring
  rw [hfac]
  exact rank_of_fin_sum_mul_le u v

theorem rank_linMat_eq_two {d : ℕ} (hd : 2 ≤ d) {D : ℝ} (hD : D ≠ 0) :
    (linMat d D).rank = 2 := by
  apply le_antisymm (rank_linMat_le_two d D)
  let idx : Fin 2 → Fin d := fun k => ⟨k.val, by omega⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := (linMat d D).submatrix idx idx
  let Binv : Matrix (Fin 2) (Fin 2) ℝ :=
    !![D ^ 2, -(D ^ 2 - D); -(D ^ 2 + D), D ^ 2]
  have hmul : Binv * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Binv, B, idx, linMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hD] <;>
      ring
  have h2 : 2 ≤ B.rank := by
    have h1 := Matrix.rank_mul_le_right Binv B
    rw [hmul, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  exact h2.trans (rank_submatrix_any_le (linMat d D) idx idx)

theorem linMat_bounds {d : ℕ} {D : ℝ} (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (i j : Fin d) :
    (j.val ≤ i.val → 1 ≤ linMat d D i j ∧ linMat d D i j < 2) ∧
      (j.val < i.val → 1 < linMat d D i j ∧ linMat d D i j < 2) ∧
      (i.val < j.val → 0 < linMat d D i j ∧ linMat d D i j < 1) := by
  have hi_lt : (i.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr i.isLt
  have hj_lt : (j.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr j.isLt
  have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  refine ⟨fun hji => ?_, fun hji => ?_, fun hij => ?_⟩
  · have hdiff_nn : 0 ≤ (i.val : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji
      linarith
    have hdiff_lt : (i.val : ℝ) - (j.val : ℝ) < D := by linarith
    simp only [linMat, Matrix.of_apply]
    constructor
    · linarith [div_nonneg hdiff_nn hDpos.le]
    · have : ((i.val : ℝ) - (j.val : ℝ)) / D < 1 := (div_lt_one hDpos).mpr hdiff_lt
      linarith
  · have hdiff_pos : 0 < (i.val : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) < (i.val : ℝ) := Nat.cast_lt.mpr hji
      linarith
    have hdiff_lt : (i.val : ℝ) - (j.val : ℝ) < D := by linarith
    simp only [linMat, Matrix.of_apply]
    constructor
    · linarith [div_pos hdiff_pos hDpos]
    · have : ((i.val : ℝ) - (j.val : ℝ)) / D < 1 := (div_lt_one hDpos).mpr hdiff_lt
      linarith
  · have hdiff_neg : (i.val : ℝ) - (j.val : ℝ) < 0 := by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      linarith
    have hdiff_gt : -D < (i.val : ℝ) - (j.val : ℝ) := by linarith
    simp only [linMat, Matrix.of_apply]
    constructor
    · have : -1 < ((i.val : ℝ) - (j.val : ℝ)) / D := by
        rw [lt_div_iff₀ hDpos]; linarith
      linarith
    · have : ((i.val : ℝ) - (j.val : ℝ)) / D < 0 := div_neg_of_neg_of_pos hdiff_neg hDpos
      linarith

/-- Entrywise floor of `1 + (i - j) / D` (for any `D ≥ d > 0`) equals `unitLower d`. -/
theorem floorMat_linMat {d : ℕ} {D : ℝ} (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) :
    floorMat (linMat d D) = unitLower d := by
  ext i j
  simp only [floorMat, unitLower, Matrix.of_apply]
  have hb := linMat_bounds hDpos hD i j
  by_cases hji : j.val ≤ i.val
  · have ⟨hlo, hhi⟩ := hb.1 hji
    have hfl : ⌊linMat d D i j⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; exact hlo, by norm_num; exact hhi⟩
    simp [hji, hfl]
  · have hij : i.val < j.val := by omega
    have ⟨hlo, hhi⟩ := hb.2.2 hij
    have hfl : ⌊linMat d D i j⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; exact hlo.le, by norm_num; exact hhi⟩
    simp [hji, hfl]

/-- Direct instantiation at denominator `2 * d`: rank `2` drops under `floor` to rank `d`. -/
theorem floor_obstruction_two_mul {d : ℕ} (hd : 2 ≤ d) :
    (linMat d (2 * (d : ℝ))).rank = 2 ∧
      floorMat (linMat d (2 * (d : ℝ))) = unitLower d ∧
      (floorMat (linMat d (2 * (d : ℝ)))).rank = d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℝ) < 2 * (d : ℝ) := by linarith
  have hD : (d : ℝ) ≤ 2 * (d : ℝ) := by linarith
  have hfl := floorMat_linMat hDpos hD
  refine ⟨rank_linMat_eq_two hd hDpos.ne', hfl, ?_⟩
  rw [hfl, rank_unitLower]

/-- Dyadic power-of-two floor obstruction with denominator `2 ^ dyadicExp d ∈ [2d, 4d]`. -/
theorem dyadic_floor_obstruction {d : ℕ} (hd : 2 ≤ d) :
    let b := dyadicExp d
    let A := linMat d ((2 : ℝ) ^ b)
    2 * d ≤ 2 ^ b ∧
      2 ^ b ≤ 4 * d ∧
      (∀ i j : Fin d, isDyadic b (A i j)) ∧
      A.rank = 2 ∧
      floorMat A = unitLower d ∧
      (floorMat A).rank = d := by
  intro b A
  have hge : 2 * d ≤ 2 ^ b := two_mul_le_pow_dyadicExp d
  have hle : 2 ^ b ≤ 4 * d := pow_dyadicExp_le_four_mul (by omega)
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hD : (d : ℝ) ≤ (2 : ℝ) ^ b := by
    have : (d : ℕ) ≤ 2 ^ b := by omega
    exact_mod_cast this
  have hfl : floorMat A = unitLower d := floorMat_linMat hDpos hD
  refine ⟨hge, hle, fun i j => linMat_pow_two_dyadic d b i j,
    rank_linMat_eq_two hd hDpos.ne', hfl, ?_⟩
  rw [hfl, rank_unitLower]

end FloorObstruction

/-! ## Section 4: Arbitrary scale `1 / S`, exact `Grid.q R`, and entrywise error `< 1 / S` -/

section GridScale

/-- Fixed-grid floor truncation at arbitrary scale `1 / S`: `q_S(x) = ⌊S * x⌋ / S`. -/
def gridFloor (S x : ℝ) : ℝ := (⌊S * x⌋ : ℝ) / S

/-- Entrywise fixed-grid truncation of a matrix at scale `1 / S`. -/
def gridFloorMat (S : ℝ) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => gridFloor S (A i j)

theorem gridFloor_one (x : ℝ) : gridFloor 1 x = (⌊x⌋ : ℝ) := by
  simp [gridFloor]

/-- `gridFloor (R ^ 192)` agrees identically with `Grid.q R` from `work/Grid.lean`. -/
theorem gridFloor_eq_grid_q (R x : ℝ) : gridFloor (R ^ 192) x = Grid.q R x := by
  simp [gridFloor, Grid.q, mul_comm]

/-- Universal strict truncation error bound `0 ≤ x - gridFloor S x < 1 / S`. -/
theorem gridFloor_sub_bounds {S : ℝ} (hS : 0 < S) (x : ℝ) :
    0 ≤ x - gridFloor S x ∧ x - gridFloor S x < 1 / S := by
  unfold gridFloor
  constructor
  · have hle : (⌊S * x⌋ : ℝ) / S ≤ x := (div_le_iff₀ hS).mpr (by
      simpa [mul_comm] using Int.floor_le (S * x))
    linarith
  · have hlt : S * x - 1 < (⌊S * x⌋ : ℝ) := Int.sub_one_lt_floor (S * x)
    have hdiv : (S * x - 1) / S < (⌊S * x⌋ : ℝ) / S := div_lt_div_of_pos_right hlt hS
    have hsimp : (S * x - 1) / S = x - 1 / S := by field_simp [hS.ne']
    linarith

theorem abs_gridFloor_sub_lt {S : ℝ} (hS : 0 < S) (x : ℝ) :
    |gridFloor S x - x| < 1 / S := by
  have ⟨h1, h2⟩ := gridFloor_sub_bounds hS x
  rw [abs_sub_comm, abs_of_nonneg h1]
  exact h2

/-- Scale-`1 / S` rank-2 linear ramp matrix `(1 / S) * (1 + (i - j) / D)`. -/
def scaledLinMat (d : ℕ) (D S : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / S) • linMat d D

theorem rank_scaledLinMat_le_two (d : ℕ) (D S : ℝ) :
    (scaledLinMat d D S).rank ≤ 2 := by
  have hmul :
      scaledLinMat d D S = ((1 / S) • (1 : Matrix (Fin d) (Fin d) ℝ)) * linMat d D := by
    rw [Matrix.smul_mul, Matrix.one_mul]; rfl
  rw [hmul]
  exact (Matrix.rank_mul_le_right _ _).trans (rank_linMat_le_two d D)

theorem rank_scaledLinMat_eq_two {d : ℕ} (hd : 2 ≤ d) {D S : ℝ} (hD : D ≠ 0) (hS : S ≠ 0) :
    (scaledLinMat d D S).rank = 2 := by
  apply le_antisymm (rank_scaledLinMat_le_two d D S)
  have hinv : linMat d D = (S • (1 : Matrix (Fin d) (Fin d) ℝ)) * scaledLinMat d D S := by
    rw [Matrix.smul_mul, Matrix.one_mul, scaledLinMat, smul_smul, mul_one_div_cancel hS, one_smul]
  calc
    2 = (linMat d D).rank := (rank_linMat_eq_two hd hD).symm
    _ = ((S • (1 : Matrix (Fin d) (Fin d) ℝ)) * scaledLinMat d D S).rank := by rw [← hinv]
    _ ≤ (scaledLinMat d D S).rank := Matrix.rank_mul_le_right _ _

theorem scaledLinMat_pow_two_dyadic (d b s : ℕ) (i j : Fin d) :
    isDyadic (s + b) (scaledLinMat d ((2 : ℝ) ^ b) ((2 : ℝ) ^ s) i j) := by
  obtain ⟨z, hz⟩ := linMat_pow_two_dyadic d b i j
  refine ⟨z, ?_⟩
  simp only [scaledLinMat, Matrix.smul_apply, smul_eq_mul, hz]
  rw [pow_add]
  ring

theorem gridFloorMat_scaledLinMat {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S) :
    gridFloorMat S (scaledLinMat d D S) = (1 / S) • unitLower d := by
  have hfl := floorMat_linMat hDpos hD
  ext i j
  have hij := congrFun (congrFun hfl i) j
  simp only [gridFloorMat, gridFloor, scaledLinMat, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hcancel : S * (1 / S * linMat d D i j) = linMat d D i j := by
    field_simp [hS.ne']
  rw [hcancel]
  simp only [floorMat, Matrix.of_apply] at hij
  rw [hij]
  ring

theorem rank_gridFloorMat_scaledLinMat {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S) :
    (gridFloorMat S (scaledLinMat d D S)).rank = d := by
  rw [gridFloorMat_scaledLinMat hDpos hD hS]
  exact rank_smul_unitLower d (one_div_ne_zero hS.ne')

theorem scaledLinMat_entrywise_err_lt {d : ℕ} {D S : ℝ}
    (hS : 0 < S) (i j : Fin d) :
    |gridFloorMat S (scaledLinMat d D S) i j - scaledLinMat d D S i j| < 1 / S :=
  abs_gridFloor_sub_lt hS (scaledLinMat d D S i j)

/-- Exact `Grid.q R` obstruction at arbitrary `R > 0` (scale `1 / R ^ 192`).
When `R = 2 ^ L`, the pre-quantization matrix is also exact dyadic (`isDyadic (192 * L + b)`). -/
theorem grid_q_obstruction {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    let b := dyadicExp d
    let S := R ^ 192
    let A := scaledLinMat d ((2 : ℝ) ^ b) S
    let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => Grid.q R (A i j)
    A.rank = 2 ∧
      Q = (1 / S) • unitLower d ∧
      Q.rank = d ∧
      (∀ i j : Fin d, |Q i j - A i j| < 1 / S) := by
  intro b S A Q
  have hS : 0 < S := pow_pos hR 192
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hD : (d : ℝ) ≤ (2 : ℝ) ^ b := by
    have : d ≤ 2 ^ b := (two_mul_le_pow_dyadicExp d).trans' (by omega)
    exact_mod_cast this
  have hQeq : Q = gridFloorMat S A := by
    ext i j
    simp [Q, gridFloorMat, S, gridFloor_eq_grid_q]
  refine ⟨rank_scaledLinMat_eq_two hd hDpos.ne' hS.ne', ?_, ?_, ?_⟩
  · rw [hQeq]
    exact gridFloorMat_scaledLinMat hDpos hD hS
  · rw [hQeq]
    exact rank_gridFloorMat_scaledLinMat hDpos hD hS
  · intro i j
    rw [hQeq]
    exact scaledLinMat_entrywise_err_lt hS i j

/-- Dyadic specialization of `grid_q_obstruction` when `R = 2 ^ L`. -/
theorem grid_q_pow_two_dyadic (d L : ℕ) (i j : Fin d) :
    isDyadic (192 * L + dyadicExp d)
      (scaledLinMat d ((2 : ℝ) ^ dyadicExp d) (((2 : ℝ) ^ L) ^ 192) i j) := by
  have hpow : (((2 : ℝ) ^ L) ^ 192) = (2 : ℝ) ^ (192 * L) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpow]
  exact scaledLinMat_pow_two_dyadic d (dyadicExp d) (192 * L) i j

/-- Centered rank-2 matrix approximating `(1 / S) • unitLower d` to strict entrywise error
`< 1 / (2 * S)` (half a grid step!). -/
def centeredLinMat (d : ℕ) (D S : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    (1 / S) * (1 / 2 + (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D))

theorem rank_centeredLinMat_le_two (d : ℕ) (D S : ℝ) :
    (centeredLinMat d D S).rank ≤ 2 := by
  let u : Fin 2 → Fin d → ℝ := fun k i =>
    if k.val = 0 then (1 / S) * (1 / 2 + (2 * (i.val : ℝ) + 1) / (2 * D))
    else -(1 / (S * D))
  let v : Fin 2 → Fin d → ℝ := fun k j =>
    if k.val = 0 then 1 else (j.val : ℝ)
  have hfac : centeredLinMat d D S = Matrix.of fun i j => ∑ k : Fin 2, u k i * v k j := by
    ext i j
    simp only [centeredLinMat, Matrix.of_apply, Fin.sum_univ_two, u, v, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero]
    ring
  rw [hfac]
  exact rank_of_fin_sum_mul_le u v

theorem centeredLinMat_pow_two_dyadic (d b s : ℕ) (i j : Fin d) :
    isDyadic (s + b + 1) (centeredLinMat d ((2 : ℝ) ^ b) ((2 : ℝ) ^ s) i j) := by
  refine ⟨(2 ^ b : ℤ) + 2 * ((i.val : ℤ) - (j.val : ℤ)) + 1, ?_⟩
  simp only [centeredLinMat, Matrix.of_apply]
  have h2s : ((2 : ℝ) ^ s) ≠ 0 := by positivity
  have h2b : ((2 : ℝ) ^ b) ≠ 0 := by positivity
  push_cast
  rw [pow_add, pow_add, pow_one]
  field_simp [h2s, h2b]
  ring

/-- Even strict half-grid entrywise error `< 1 / (2 * S)` bridges rank `≤ 2` and rank `d`. -/
theorem centeredLinMat_entrywise_err_lt {d : ℕ} {D S : ℝ}
    (hD : (2 * d : ℝ) ≤ D) (hS : 0 < S) (i j : Fin d) :
    |centeredLinMat d D S i j - ((1 / S) • unitLower d) i j| < 1 / (2 * S) := by
  have hi_lt : (i.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr i.isLt
  have hj_lt : (j.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr j.isLt
  have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have h2Dpos : (0 : ℝ) < 2 * D := by linarith
  simp only [centeredLinMat, unitLower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte, mul_one]
    have hnum_pos : 0 < 2 * ((i.val : ℝ) - (j.val : ℝ)) + 1 := by
      have : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji
      linarith
    have hnum_lt : 2 * ((i.val : ℝ) - (j.val : ℝ)) + 1 < D := by
      have hnat : 2 * i.val + 1 < 2 * d := by omega
      have hcast : (2 * (i.val : ℝ) + 1) < (2 * d : ℝ) := by exact_mod_cast hnat
      linarith
    have hq_pos : 0 < (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) :=
      div_pos hnum_pos h2Dpos
    have hq_lt : (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) < 1 / 2 := by
      rw [div_lt_div_iff₀ h2Dpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hdiff :
        1 / S * (1 / 2 + (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D)) - 1 / S =
          -((1 / S) * (1 / 2 - (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D))) := by ring
    rw [hdiff, abs_neg, abs_of_pos (mul_pos (one_div_pos.mpr hS) (by linarith))]
    have hlt : 1 / 2 - (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) < 1 / 2 := by linarith
    calc
      1 / S * (1 / 2 - (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D))
          < 1 / S * (1 / 2) := mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hS)
      _ = 1 / (2 * S) := by ring
  · simp only [hji, ↓reduceIte, mul_zero, sub_zero]
    have hij : i.val < j.val := by omega
    have hnum_neg : 2 * ((i.val : ℝ) - (j.val : ℝ)) + 1 < 0 := by
      have hnat : i.val + 1 ≤ j.val := hij
      have hcast : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hnat
      linarith
    have hnum_gt : -D < 2 * ((i.val : ℝ) - (j.val : ℝ)) + 1 := by
      have hnat : 2 * j.val < 2 * d := by omega
      have hcast : (2 * (j.val : ℝ)) < (2 * d : ℝ) := by exact_mod_cast hnat
      linarith
    have hq_neg : (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) < 0 :=
      div_neg_of_neg_of_pos hnum_neg h2Dpos
    have hq_gt : -(1 / 2) < (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) := by
      rw [lt_div_iff₀ h2Dpos]
      linarith
    rw [abs_of_pos (mul_pos (one_div_pos.mpr hS) (by linarith))]
    calc
      1 / S * (1 / 2 + (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D))
          < 1 / S * (1 / 2) := mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hS)
      _ = 1 / (2 * S) := by ring

/-- Half-step shifted rank-2 matrix avoiding all grid boundaries (`|S * A i j - k| ≥ 1 / (2 * D)`). -/
def shiftedLinMat (d : ℕ) (D S : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    (1 / S) * (1 + (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D))

theorem rank_shiftedLinMat_le_two (d : ℕ) (D S : ℝ) :
    (shiftedLinMat d D S).rank ≤ 2 := by
  let u : Fin 2 → Fin d → ℝ := fun k i =>
    if k.val = 0 then (1 / S) * (1 + (2 * (i.val : ℝ) + 1) / (2 * D))
    else -(1 / (S * D))
  let v : Fin 2 → Fin d → ℝ := fun k j =>
    if k.val = 0 then 1 else (j.val : ℝ)
  have hfac : shiftedLinMat d D S = Matrix.of fun i j => ∑ k : Fin 2, u k i * v k j := by
    ext i j
    simp only [shiftedLinMat, Matrix.of_apply, Fin.sum_univ_two, u, v, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero]
    ring
  rw [hfac]
  exact rank_of_fin_sum_mul_le u v

theorem shiftedLinMat_pow_two_dyadic (d b s : ℕ) (i j : Fin d) :
    isDyadic (s + b + 1) (shiftedLinMat d ((2 : ℝ) ^ b) ((2 : ℝ) ^ s) i j) := by
  refine ⟨(2 ^ (b + 1) : ℤ) + 2 * ((i.val : ℤ) - (j.val : ℤ)) + 1, ?_⟩
  simp only [shiftedLinMat, Matrix.of_apply]
  have h2s : ((2 : ℝ) ^ s) ≠ 0 := by positivity
  have h2b : ((2 : ℝ) ^ b) ≠ 0 := by positivity
  push_cast
  rw [pow_add, pow_add, pow_succ]
  field_simp [h2s, h2b]
  ring

/-- **Pre-quantization perturbation stability**: for ANY error matrix `E` with
`|E i j| < 1 / (2 * D * S)`, `gridFloor S (shiftedLinMat d D S + E)` STILL equals
`(1 / S) • unitLower d` and has exact rank `d`. -/
theorem gridFloorMat_shiftedLinMat_add {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (2 * d : ℝ) ≤ D) (hS : 0 < S)
    (E : Matrix (Fin d) (Fin d) ℝ)
    (hE : ∀ i j : Fin d, |E i j| < 1 / (2 * D * S)) :
    gridFloorMat S (shiftedLinMat d D S + E) = (1 / S) • unitLower d := by
  have h2Dpos : (0 : ℝ) < 2 * D := by linarith
  have h2DSpos : (0 : ℝ) < 2 * D * S := by positivity
  ext i j
  simp only [gridFloorMat, gridFloor, shiftedLinMat, unitLower, Matrix.add_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hEij := abs_lt.mp (hE i j)
  have hSE_lo : -(1 / (2 * D)) < S * E i j := by
    have h1 : S * -(1 / (2 * D * S)) < S * E i j := mul_lt_mul_of_pos_left hEij.1 hS
    have h2 : S * -(1 / (2 * D * S)) = -(1 / (2 * D)) := by field_simp [hS.ne', hDpos.ne']
    linarith
  have hSE_hi : S * E i j < 1 / (2 * D) := by
    have h1 : S * E i j < S * (1 / (2 * D * S)) := mul_lt_mul_of_pos_left hEij.2 hS
    have h2 : S * (1 / (2 * D * S)) = 1 / (2 * D) := by field_simp [hS.ne', hDpos.ne']
    linarith
  have hscale :
      S * (1 / S * (1 + (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D)) + E i j) =
        1 + (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) + S * E i j := by
    field_simp [hS.ne']
  rw [hscale]
  by_cases hji : j.val ≤ i.val
  · have hnum_ge : (1 : ℝ) ≤ 2 * ((i.val : ℝ) - (j.val : ℝ)) + 1 := by
      have : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji
      linarith
    have hnum_le : 2 * ((i.val : ℝ) - (j.val : ℝ)) + 1 ≤ D - 1 := by
      have hnat : 2 * i.val + 1 ≤ 2 * d - 1 := by omega
      have hd1 : (1 : ℝ) ≤ (2 * d : ℝ) := by
        have : 1 ≤ 2 * d := by omega
        exact_mod_cast this
      have hcast : 2 * (i.val : ℝ) + 1 ≤ (2 * d : ℝ) - 1 := by
        have h1 : (2 * i.val + 1 : ℕ) + 1 ≤ 2 * d := by omega
        have h2 : (2 * (i.val : ℝ) + 1) + 1 ≤ (2 * d : ℝ) := by exact_mod_cast h1
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) j.val]
    have hq_ge : 1 / (2 * D) ≤ (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) :=
      div_le_div_of_nonneg_right hnum_ge h2Dpos.le
    have hq_le : (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) ≤ (D - 1) / (2 * D) :=
      div_le_div_of_nonneg_right hnum_le h2Dpos.le
    have hhalf : (D - 1) / (2 * D) + 1 / (2 * D) = 1 / 2 := by field_simp [hDpos.ne']; ring
    have hfl :
        ⌊1 + (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) + S * E i j⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]
    simp [hji]
  · have hij : i.val < j.val := by omega
    have hnum_le : 2 * ((i.val : ℝ) - (j.val : ℝ)) + 1 ≤ -1 := by
      have hnat : i.val + 1 ≤ j.val := hij
      have hcast : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hnat
      linarith
    have hnum_ge : -(D - 1) ≤ 2 * ((i.val : ℝ) - (j.val : ℝ)) + 1 := by
      have hnat : 2 * j.val + 1 ≤ 2 * d - 1 := by omega
      have h1 : (2 * j.val + 1 : ℕ) + 1 ≤ 2 * d := by omega
      have h2 : (2 * (j.val : ℝ) + 1) + 1 ≤ (2 * d : ℝ) := by exact_mod_cast h1
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have hq_le : (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) ≤ -(1 / (2 * D)) := by
      rw [div_le_iff₀ h2Dpos]
      have : -(1 / (2 * D)) * (2 * D) = -1 := by field_simp [hDpos.ne']
      linarith
    have hq_ge : -(D - 1) / (2 * D) ≤ (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) :=
      div_le_div_of_nonneg_right hnum_ge h2Dpos.le
    have hhalf : -(D - 1) / (2 * D) - 1 / (2 * D) = -(1 / 2) := by field_simp [hDpos.ne']; ring
    have hfl :
        ⌊1 + (2 * ((i.val : ℝ) - (j.val : ℝ)) + 1) / (2 * D) + S * E i j⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]
    simp [hji]

theorem rank_gridFloorMat_shiftedLinMat_add {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (2 * d : ℝ) ≤ D) (hS : 0 < S)
    (E : Matrix (Fin d) (Fin d) ℝ)
    (hE : ∀ i j : Fin d, |E i j| < 1 / (2 * D * S)) :
    (gridFloorMat S (shiftedLinMat d D S + E)).rank = d := by
  rw [gridFloorMat_shiftedLinMat_add hDpos hD hS E hE]
  exact rank_smul_unitLower d (one_div_ne_zero hS.ne')

/-- Offset rank-2 matrix `(K / S) + (1 / S) * (1 + (i - j) / D)`: keeps rank `≤ 2`, post-floor
rank `d`, and entrywise error `< 1 / S`, while driving relative entrywise error below `1 / K`. -/
def offsetLinMat (d : ℕ) (D S : ℝ) (K : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun _ _ => (K : ℝ) / S) + scaledLinMat d D S

theorem rank_offsetLinMat_le_two (d : ℕ) (D S : ℝ) (K : ℕ) :
    (offsetLinMat d D S K).rank ≤ 2 := by
  let u : Fin 2 → Fin d → ℝ := fun k i =>
    if k.val = 0 then ((K : ℝ) + 1 + (i.val : ℝ) / D) / S else -(1 / (D * S))
  let v : Fin 2 → Fin d → ℝ := fun k j =>
    if k.val = 0 then 1 else (j.val : ℝ)
  have hfac : offsetLinMat d D S K = Matrix.of fun i j => ∑ k : Fin 2, u k i * v k j := by
    ext i j
    simp only [offsetLinMat, scaledLinMat, linMat, Matrix.add_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, u, v, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero]
    ring
  rw [hfac]
  exact rank_of_fin_sum_mul_le u v

theorem gridFloorMat_offsetLinMat {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S) (K : ℕ) :
    gridFloorMat S (offsetLinMat d D S K) =
      (1 / S) • (Matrix.of (fun _ _ : Fin d => (K : ℝ)) + unitLower d) := by
  have hfl := floorMat_linMat hDpos hD
  ext i j
  have hij := congrFun (congrFun hfl i) j
  simp only [gridFloorMat, gridFloor, offsetLinMat, scaledLinMat, Matrix.add_apply,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have harg : S * ((K : ℝ) / S + 1 / S * linMat d D i j) = (K : ℝ) + linMat d D i j := by
    field_simp [hS.ne']
  rw [harg, Int.floor_natCast_add, Int.cast_add, Int.cast_natCast]
  simp only [floorMat, Matrix.of_apply] at hij
  rw [hij]
  ring

theorem rank_gridFloorMat_offsetLinMat {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S) (K : ℕ) :
    (gridFloorMat S (offsetLinMat d D S K)).rank = d := by
  rw [gridFloorMat_offsetLinMat hDpos hD hS K]
  have hK : ((K : ℝ) + 1) ≠ 0 := by positivity
  exact rank_smul_const_add_unitLower d hK (one_div_ne_zero hS.ne')

theorem offsetLinMat_rel_err_lt {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S) {K : ℕ} (hK : 1 ≤ K) (i j : Fin d) :
    |gridFloorMat S (offsetLinMat d D S K) i j - offsetLinMat d D S K i j| /
        gridFloorMat S (offsetLinMat d D S K) i j < 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hval_ge : (K : ℝ) / S ≤ gridFloorMat S (offsetLinMat d D S K) i j := by
    rw [gridFloorMat_offsetLinMat hDpos hD hS K]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, unitLower, smul_eq_mul]
    have h01 : (0 : ℝ) ≤ if j.val ≤ i.val then 1 else 0 := by split_ifs <;> norm_num
    have h1 : (K : ℝ) ≤ (K : ℝ) + if j.val ≤ i.val then 1 else 0 := by linarith
    calc
      (K : ℝ) / S = 1 / S * (K : ℝ) := by ring
      _ ≤ 1 / S * ((K : ℝ) + if j.val ≤ i.val then 1 else 0) :=
          mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hS.le)
  have hval_pos : 0 < gridFloorMat S (offsetLinMat d D S K) i j :=
    lt_of_lt_of_le (div_pos hKpos hS) hval_ge
  have herr : |gridFloorMat S (offsetLinMat d D S K) i j - offsetLinMat d D S K i j| < 1 / S :=
    abs_gridFloor_sub_lt hS _
  calc
    |gridFloorMat S (offsetLinMat d D S K) i j - offsetLinMat d D S K i j| /
        gridFloorMat S (offsetLinMat d D S K) i j
        < (1 / S) / gridFloorMat S (offsetLinMat d D S K) i j :=
          div_lt_div_of_pos_right herr hval_pos
    _ ≤ (1 / S) / ((K : ℝ) / S) :=
          div_le_div_of_nonneg_left (one_div_nonneg.mpr hS.le) (div_pos hKpos hS) hval_ge
    _ = 1 / (K : ℝ) := by field_simp [hS.ne', hKpos.ne']

end GridScale

/-! ## Section 5: Normalized low-rank numerators, rank-2 logits, and arbitrary/random ties -/

section AttentionAndTies

/-- Exact 2-token normalized softmax weighted mean (matching `RealHead.head` / `PosFree.outputGrid`
on 2 tokens before applying `gridFloor`). -/
def softmaxMean2 (t₀ t₁ v₀ v₁ : ℝ) : ℝ :=
  (Real.exp t₀ * v₀ + Real.exp t₁ * v₁) / (Real.exp t₀ + Real.exp t₁)

/-- Exact 3-token normalized softmax weighted mean. -/
def softmaxMean3 (t₀ t₁ t₂ v₀ v₁ v₂ : ℝ) : ℝ :=
  (Real.exp t₀ * v₀ + Real.exp t₁ * v₁ + Real.exp t₂ * v₂) /
    (Real.exp t₀ + Real.exp t₁ + Real.exp t₂)

/-! ### 5A. Normalized low-rank numerator (pre-floor rank `≤ 2`, post-floor rank `d`) -/

/-- A low-rank numerator `num i j = Z i * scaledLinMat d D S i j` with arbitrary positive
row denominator `Z i > 0` has rank `≤ 2`, normalizes to `scaledLinMat d D S` (rank `≤ 2`),
and drops under `gridFloor S` to `(1 / S) • unitLower d` (rank `d`). -/
theorem normalized_row_denom_obstruction {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S)
    (Z : Fin d → ℝ) (hZ : ∀ i, 0 < Z i) :
    let num : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => Z i * scaledLinMat d D S i j
    let normMat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => num i j / Z i
    num.rank ≤ 2 ∧
      normMat.rank ≤ 2 ∧
      gridFloorMat S normMat = (1 / S) • unitLower d ∧
      (gridFloorMat S normMat).rank = d := by
  intro num normMat
  have hnum_mul : num = Matrix.diagonal Z * scaledLinMat d D S := by
    ext i j
    simp [num, Matrix.diagonal_mul]
  have hnum_rank : num.rank ≤ 2 := by
    rw [hnum_mul]
    exact (Matrix.rank_mul_le_right _ _).trans (rank_scaledLinMat_le_two d D S)
  have hnorm_eq : normMat = scaledLinMat d D S := by
    ext i j
    simp only [normMat, num, Matrix.of_apply]
    exact mul_div_cancel_left₀ _ (hZ i).ne'
  refine ⟨hnum_rank, ?_, ?_, ?_⟩
  · rw [hnorm_eq]; exact rank_scaledLinMat_le_two d D S
  · rw [hnorm_eq]; exact gridFloorMat_scaledLinMat hDpos hD hS
  · rw [hnorm_eq]; exact rank_gridFloorMat_scaledLinMat hDpos hD hS

/-- Direct 2-token softmax realization of `scaledLinMat d D S` with zero logits and
side-local dyadic values `v₀(i)` (Alice) and `v₁(j)` (Bob). -/
theorem softmaxMean2_uniform_eq_scaledLinMat (d : ℕ) (D S : ℝ) (i j : Fin d) :
    softmaxMean2 0 0
      ((1 / S) * (1 + 2 * (i.val : ℝ) / D))
      ((1 / S) * (1 - 2 * (j.val : ℝ) / D)) =
      scaledLinMat d D S i j := by
  simp only [softmaxMean2, Real.exp_zero, one_mul, scaledLinMat, linMat, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  ring

/-- 3-token anchored softmax realization with arbitrary row-dependent anchor logit `a i`:
the unquantized normalized output STILL has rank `≤ 2`, and `gridFloor S` STILL yields
`(1 / S) • unitLower d` of exact rank `d`. -/
theorem softmaxMean3_anchored_obstruction {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S) (a : Fin d → ℝ) :
    let M : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j =>
        softmaxMean3 0 0 (a i)
          ((1 / S) * (1 + 2 * (i.val : ℝ) / D))
          ((1 / S) * (1 - 2 * (j.val : ℝ) / D))
          (1 / S)
    M.rank ≤ 2 ∧
      gridFloorMat S M = (1 / S) • unitLower d ∧
      (gridFloorMat S M).rank = d := by
  intro M
  let Z : Fin d → ℝ := fun i => 2 + Real.exp (a i)
  have hZ2 : ∀ i, 2 < Z i := fun i => by dsimp [Z]; linarith [Real.exp_pos (a i)]
  have hZpos : ∀ i, 0 < Z i := fun i => by linarith [hZ2 i]
  have hM_eq : ∀ i j : Fin d,
      M i j = (1 / S) * (1 + (2 * ((i.val : ℝ) - (j.val : ℝ))) / (D * Z i)) := by
    intro i j
    simp only [M, softmaxMean3, Real.exp_zero, one_mul, Matrix.of_apply, Z]
    have hZne : (2 + Real.exp (a i)) ≠ 0 := (hZpos i).ne'
    have hDne : D ≠ 0 := hDpos.ne'
    field_simp [hZne, hDne]
    ring
  have hrank : M.rank ≤ 2 := by
    let u : Fin 2 → Fin d → ℝ := fun k i =>
      if k.val = 0 then (1 / S) * (1 + (2 * (i.val : ℝ)) / (D * Z i))
      else -(2 / (S * D * Z i))
    let v : Fin 2 → Fin d → ℝ := fun k j =>
      if k.val = 0 then 1 else (j.val : ℝ)
    have hfac : M = Matrix.of fun i j => ∑ k : Fin 2, u k i * v k j := by
      ext i j
      rw [hM_eq i j]
      simp only [Matrix.of_apply, Fin.sum_univ_two, u, v, Fin.val_zero, Fin.val_one, ↓reduceIte,
        one_ne_zero]
      ring
    rw [hfac]
    exact rank_of_fin_sum_mul_le u v
  have hgrid : gridFloorMat S M = (1 / S) • unitLower d := by
    ext i j
    simp only [gridFloorMat, gridFloor, unitLower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hM_eq i j]
    have hcancel :
        S * (1 / S * (1 + 2 * ((i.val : ℝ) - (j.val : ℝ)) / (D * Z i))) =
          1 + 2 * ((i.val : ℝ) - (j.val : ℝ)) / (D * Z i) := by
      field_simp [hS.ne']
    rw [hcancel]
    have hDZpos : 0 < D * Z i := mul_pos hDpos (hZpos i)
    have h2d_le : 2 * (d : ℝ) ≤ D * Z i := by nlinarith [hZ2 i]
    have hi_lt : (i.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr i.isLt
    have hj_lt : (j.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr j.isLt
    have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    by_cases hji : j.val ≤ i.val
    · have hnum_nn : 0 ≤ 2 * ((i.val : ℝ) - (j.val : ℝ)) := by
        have : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji
        linarith
      have hnum_lt : 2 * ((i.val : ℝ) - (j.val : ℝ)) < D * Z i := by linarith
      have hfl : ⌊1 + 2 * ((i.val : ℝ) - (j.val : ℝ)) / (D * Z i)⌋ = 1 :=
        Int.floor_eq_iff.mpr
          ⟨by norm_num; linarith [div_nonneg hnum_nn hDZpos.le],
           by norm_num; linarith [(div_lt_one hDZpos).mpr hnum_lt]⟩
      rw [hfl]
      simp [hji]
    · have hij : i.val < j.val := by omega
      have hnum_neg : 2 * ((i.val : ℝ) - (j.val : ℝ)) < 0 := by
        have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
        linarith
      have hnum_gt : -(D * Z i) < 2 * ((i.val : ℝ) - (j.val : ℝ)) := by linarith
      have hq_gt : -1 < 2 * ((i.val : ℝ) - (j.val : ℝ)) / (D * Z i) := by
        rw [lt_div_iff₀ hDZpos]; linarith
      have hq_neg : 2 * ((i.val : ℝ) - (j.val : ℝ)) / (D * Z i) < 0 :=
        div_neg_of_neg_of_pos hnum_neg hDZpos
      have hfl : ⌊1 + 2 * ((i.val : ℝ) - (j.val : ℝ)) / (D * Z i)⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hfl]
      simp [hji]
  refine ⟨hrank, hgrid, ?_⟩
  rw [hgrid]
  exact rank_smul_unitLower d (one_div_ne_zero hS.ne')

/-! ### 5B. Rank-2 logits softmax head (`RealHead` / `PosFree.outputGrid` 2-token form) -/

/-- Rank-2 logit difference matrix `α i - α j`. -/
def logitDiffMat {d : ℕ} (α : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => α i - α j

/-- Unnormalized softmax numerator `e^(α i - α j) * (2 / S)` (rank `≤ 1`). -/
def expNumMat {d : ℕ} (α : Fin d → ℝ) (S : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Real.exp (α i - α j) * (2 / S)

/-- Unnormalized softmax partition function `e^(α i - α j) + 1` (rank `≤ 2`). -/
def expDenMat {d : ℕ} (α : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Real.exp (α i - α j) + 1

/-- 2-token normalized softmax output with logits `(α i, α j)` and constant values `(2 / S, 0)`. -/
def logitSoftmaxMat {d : ℕ} (α : Fin d → ℝ) (S : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => softmaxMean2 (α i) (α j) (2 / S) 0

theorem rank_logitDiffMat_le_two {d : ℕ} (α : Fin d → ℝ) :
    (logitDiffMat α).rank ≤ 2 := by
  let u : Fin 2 → Fin d → ℝ := fun k i => if k.val = 0 then α i else -1
  let v : Fin 2 → Fin d → ℝ := fun k j => if k.val = 0 then 1 else α j
  have hfac : logitDiffMat α = Matrix.of fun i j => ∑ k : Fin 2, u k i * v k j := by
    ext i j
    simp only [logitDiffMat, Matrix.of_apply, Fin.sum_univ_two, u, v, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero]
    ring
  rw [hfac]
  exact rank_of_fin_sum_mul_le u v

theorem rank_logitDiffMat_eq_two {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ} (hα : StrictMono α) :
    (logitDiffMat α).rank = 2 := by
  apply le_antisymm (rank_logitDiffMat_le_two α)
  let idx : Fin 2 → Fin d := fun k => ⟨k.val, by omega⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := (logitDiffMat α).submatrix idx idx
  have hlt : α (idx 0) < α (idx 1) := hα (by simp [idx, Fin.lt_def])
  have hδ : α (idx 1) - α (idx 0) ≠ 0 := by linarith
  let Binv : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, (α (idx 1) - α (idx 0))⁻¹; -(α (idx 1) - α (idx 0))⁻¹, 0]
  have hmul : Binv * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Binv, B, logitDiffMat, Matrix.mul_apply, Fin.sum_univ_two]
    · exact inv_mul_cancel₀ hδ
    · rw [show α (idx 0) - α (idx 1) = -(α (idx 1) - α (idx 0)) by ring,
        mul_neg, neg_neg, inv_mul_cancel₀ hδ]
  have h2 : 2 ≤ B.rank := by
    have h1 := Matrix.rank_mul_le_right Binv B
    rw [hmul, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  exact h2.trans (rank_submatrix_any_le (logitDiffMat α) idx idx)

theorem rank_expNumMat_le_one {d : ℕ} (α : Fin d → ℝ) (S : ℝ) :
    (expNumMat α S).rank ≤ 1 := by
  have heq :
      expNumMat α S =
        Matrix.vecMulVec (fun i => Real.exp (α i) * (2 / S)) (fun j => Real.exp (-α j)) := by
    ext i j
    simp only [expNumMat, Matrix.of_apply, Matrix.vecMulVec_apply, sub_eq_add_neg, Real.exp_add]
    ring
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

theorem rank_expDenMat_le_two {d : ℕ} (α : Fin d → ℝ) :
    (expDenMat α).rank ≤ 2 := by
  let u : Fin 2 → Fin d → ℝ := fun k i => if k.val = 0 then Real.exp (α i) else 1
  let v : Fin 2 → Fin d → ℝ := fun k j => if k.val = 0 then Real.exp (-α j) else 1
  have hfac : expDenMat α = Matrix.of fun i j => ∑ k : Fin 2, u k i * v k j := by
    ext i j
    simp only [expDenMat, Matrix.of_apply, Fin.sum_univ_two, u, v, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hfac]
  exact rank_of_fin_sum_mul_le u v

theorem logitSoftmaxMat_eq_div {d : ℕ} (α : Fin d → ℝ) (S : ℝ) (i j : Fin d) :
    logitSoftmaxMat α S i j = expNumMat α S i j / expDenMat α i j := by
  simp only [logitSoftmaxMat, softmaxMean2, expNumMat, expDenMat, Matrix.of_apply, mul_zero,
    add_zero, Real.exp_sub]
  have hej : Real.exp (α j) ≠ 0 := (Real.exp_pos _).ne'
  have hden : Real.exp (α i) + Real.exp (α j) ≠ 0 := by linarith [Real.exp_pos (α i), Real.exp_pos (α j)]
  have hden2 : Real.exp (α i) / Real.exp (α j) + 1 ≠ 0 := by
    have : 0 < Real.exp (α i) / Real.exp (α j) := div_pos (Real.exp_pos _) (Real.exp_pos _)
    linarith
  field_simp [hej, hden, hden2]

theorem logitSoftmaxMat_bounds {d : ℕ} {α : Fin d → ℝ} (hα : StrictMono α)
    {S : ℝ} (hS : 0 < S) (i j : Fin d) :
    (j.val ≤ i.val → 1 / S ≤ logitSoftmaxMat α S i j ∧ logitSoftmaxMat α S i j < 2 / S) ∧
      (j.val < i.val → 1 / S < logitSoftmaxMat α S i j ∧ logitSoftmaxMat α S i j < 2 / S) ∧
      (i.val < j.val → 0 < logitSoftmaxMat α S i j ∧ logitSoftmaxMat α S i j < 1 / S) ∧
      (i = j → logitSoftmaxMat α S i j = 1 / S) := by
  have hei : 0 < Real.exp (α i) := Real.exp_pos _
  have hej : 0 < Real.exp (α j) := Real.exp_pos _
  have hsum : 0 < Real.exp (α i) + Real.exp (α j) := by linarith
  have hval : logitSoftmaxMat α S i j = (Real.exp (α i) * (2 / S)) / (Real.exp (α i) + Real.exp (α j)) := by
    simp [logitSoftmaxMat, softmaxMean2]
  have hSinv : 0 < 1 / S := one_div_pos.mpr hS
  have h2S : (2 : ℝ) / S = 2 * (1 / S) := by ring
  refine ⟨fun hji => ?_, fun hji => ?_, fun hij => ?_, fun hij => ?_⟩
  · have hle : Real.exp (α j) ≤ Real.exp (α i) := Real.exp_le_exp.mpr (hα.monotone hji)
    rw [hval, h2S]
    constructor
    · rw [le_div_iff₀ hsum]
      nlinarith
    · rw [div_lt_iff₀ hsum]
      nlinarith
  · have hlt : Real.exp (α j) < Real.exp (α i) := Real.exp_lt_exp.mpr (hα hji)
    rw [hval, h2S]
    constructor
    · rw [lt_div_iff₀ hsum]
      nlinarith
    · rw [div_lt_iff₀ hsum]
      nlinarith
  · have hlt : Real.exp (α i) < Real.exp (α j) := Real.exp_lt_exp.mpr (hα hij)
    rw [hval, h2S]
    constructor
    · exact div_pos (mul_pos hei (by positivity)) hsum
    · rw [div_lt_iff₀ hsum]
      nlinarith
  · subst hij
    rw [hval]
    have h2 : Real.exp (α i) + Real.exp (α i) = 2 * Real.exp (α i) := by ring
    rw [h2]
    field_simp [hei.ne', hS.ne']

/-- Under `gridFloor S`, the 2-token softmax head with rank-2 logits `α i - α j` drops to
`(1 / S) • unitLower d` of exact full rank `d`. -/
theorem gridFloorMat_logitSoftmax {d : ℕ} {α : Fin d → ℝ} (hα : StrictMono α)
    {S : ℝ} (hS : 0 < S) :
    gridFloorMat S (logitSoftmaxMat α S) = (1 / S) • unitLower d := by
  ext i j
  simp only [gridFloorMat, gridFloor, unitLower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hb := logitSoftmaxMat_bounds hα hS i j
  by_cases hji : j.val ≤ i.val
  · have ⟨hlo, hhi⟩ := hb.1 hji
    have h1 : (1 : ℝ) ≤ S * logitSoftmaxMat α S i j := by
      have := mul_le_mul_of_nonneg_left hlo hS.le
      rwa [mul_one_div_cancel hS.ne'] at this
    have h2 : S * logitSoftmaxMat α S i j < 2 := by
      have := mul_lt_mul_of_pos_left hhi hS
      have hsimp : S * (2 / S) = 2 := by field_simp [hS.ne']
      linarith
    have hfl : ⌊S * logitSoftmaxMat α S i j⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; exact h1, by norm_num; exact h2⟩
    rw [hfl]
    simp [hji]
  · have hij : i.val < j.val := by omega
    have ⟨hlo, hhi⟩ := hb.2.2.1 hij
    have h0 : 0 ≤ S * logitSoftmaxMat α S i j := (mul_pos hS hlo).le
    have h1 : S * logitSoftmaxMat α S i j < 1 := by
      have := mul_lt_mul_of_pos_left hhi hS
      rwa [mul_one_div_cancel hS.ne'] at this
    have hfl : ⌊S * logitSoftmaxMat α S i j⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; exact h0, by norm_num; exact h1⟩
    rw [hfl]
    simp [hji]

theorem rank_gridFloorMat_logitSoftmax {d : ℕ} {α : Fin d → ℝ} (hα : StrictMono α)
    {S : ℝ} (hS : 0 < S) :
    (gridFloorMat S (logitSoftmaxMat α S)).rank = d := by
  rw [gridFloorMat_logitSoftmax hα hS]
  exact rank_smul_unitLower d (one_div_ne_zero hS.ne')

/-- Exact `Grid.q R` rank-2 logits obstruction (with canonical linear logits `α i = i`). -/
theorem grid_q_logitSoftmax_obstruction {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    let α : Fin d → ℝ := fun i => (i.val : ℝ)
    let S := R ^ 192
    let Q : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j => Grid.q R (logitSoftmaxMat α S i j)
    (logitDiffMat α).rank = 2 ∧
      (expNumMat α S).rank ≤ 1 ∧
      (expDenMat α).rank ≤ 2 ∧
      Q = (1 / S) • unitLower d ∧
      Q.rank = d := by
  intro α S Q
  have hS : 0 < S := pow_pos hR 192
  have hα : StrictMono α := fun i j hij => Nat.cast_lt.mpr hij
  have hQeq : Q = gridFloorMat S (logitSoftmaxMat α S) := by
    ext i j; simp [Q, gridFloorMat, S, gridFloor_eq_grid_q]
  refine ⟨rank_logitDiffMat_eq_two hd hα, rank_expNumMat_le_one α S, rank_expDenMat_le_two α, ?_, ?_⟩
  · rw [hQeq]; exact gridFloorMat_logitSoftmax hα hS
  · rw [hQeq]; exact rank_gridFloorMat_logitSoftmax hα hS

/-! ### 5C. Arbitrary / random tie-breaking on the boundary `1 / S` -/

/-- **Universal tie-invariant obstruction for any rounding operator `r`** that maps
`(0, 1 / S) → 0` and `(1 / S, 2 / S) → 1 / S` (with arbitrary behavior at the tie `1 / S`):
applied to the dyadic rank-2 matrix `scaledLinMat d D S`, the output STILL has rank `≥ d / 2`. -/
theorem rank_any_rounding_scaledLinMat {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S)
    (r : ℝ → ℝ)
    (hr0 : ∀ x, 0 < x → x < 1 / S → r x = 0)
    (hr1 : ∀ x, 1 / S < x → x < 2 / S → r x = 1 / S) :
    d / 2 ≤ (Matrix.of fun i j : Fin d => r (scaledLinMat d D S i j)).rank := by
  refine rank_ge_half_of_strictTri (c := 1 / S) (one_div_ne_zero hS.ne') _ ?_ ?_
  · intro i j hlt
    have ⟨hlo, hhi⟩ := (linMat_bounds hDpos hD i j).2.1 hlt
    simp only [Matrix.of_apply, scaledLinMat, Matrix.smul_apply, smul_eq_mul]
    have hSinv : 0 < 1 / S := one_div_pos.mpr hS
    refine hr1 _ ?_ ?_
    · calc 1 / S = 1 / S * 1 := by ring
        _ < 1 / S * linMat d D i j := mul_lt_mul_of_pos_left hlo hSinv
    · calc 1 / S * linMat d D i j < 1 / S * 2 := mul_lt_mul_of_pos_left hhi hSinv
        _ = 2 / S := by ring
  · intro i j hlt
    have ⟨hlo, hhi⟩ := (linMat_bounds hDpos hD i j).2.2 hlt
    simp only [Matrix.of_apply, scaledLinMat, Matrix.smul_apply, smul_eq_mul]
    have hSinv : 0 < 1 / S := one_div_pos.mpr hS
    refine hr0 _ (mul_pos hSinv hlo) ?_
    calc 1 / S * linMat d D i j < 1 / S * 1 := mul_lt_mul_of_pos_left hhi hSinv
      _ = 1 / S := by ring

/-- **Universal tie-invariant obstruction for rank-2 logits**: under ANY rounding operator `r`
mapping `(0, 1 / S) → 0` and `(1 / S, 2 / S) → 1 / S` (arbitrary at the 50/50 tie `1 / S`),
the rank-2 logit softmax matrix STILL has rank `≥ d / 2`. -/
theorem rank_any_rounding_logitSoftmax {d : ℕ} {α : Fin d → ℝ} (hα : StrictMono α)
    {S : ℝ} (hS : 0 < S)
    (r : ℝ → ℝ)
    (hr0 : ∀ x, 0 < x → x < 1 / S → r x = 0)
    (hr1 : ∀ x, 1 / S < x → x < 2 / S → r x = 1 / S) :
    d / 2 ≤ (Matrix.of fun i j : Fin d => r (logitSoftmaxMat α S i j)).rank := by
  refine rank_ge_half_of_strictTri (c := 1 / S) (one_div_ne_zero hS.ne') _ ?_ ?_
  · intro i j hlt
    have ⟨hlo, hhi⟩ := (logitSoftmaxMat_bounds hα hS i j).2.1 hlt
    exact hr1 _ hlo hhi
  · intro i j hlt
    have ⟨hlo, hhi⟩ := (logitSoftmaxMat_bounds hα hS i j).2.2.1 hlt
    exact hr0 _ hlo hhi

/-- Explicit per-diagonal tie-breaking (modeling any realization `τ : Fin d → ℝ` of random ties
at the `i = j` boundary) still leaves rank `≥ d / 2` for both `scaledLinMat` and `logitSoftmaxMat`. -/
theorem rank_tieBroken_obstructions {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S)
    {α : Fin d → ℝ} (hα : StrictMono α) (τ : Fin d → ℝ) :
    d / 2 ≤ (tieBroken (gridFloorMat S (scaledLinMat d D S)) τ).rank ∧
      d / 2 ≤ (tieBroken (gridFloorMat S (logitSoftmaxMat α S)) τ).rank := by
  have h1 : gridFloorMat S (scaledLinMat d D S) = (1 / S) • unitLower d :=
    gridFloorMat_scaledLinMat hDpos hD hS
  have h2 : gridFloorMat S (logitSoftmaxMat α S) = (1 / S) • unitLower d :=
    gridFloorMat_logitSoftmax hα hS
  rw [h1, h2]
  have hge : d / 2 ≤ (tieBroken ((1 / S) • unitLower d) τ).rank := by
    refine rank_ge_half_of_strictTri (c := 1 / S) (one_div_ne_zero hS.ne') _ ?_ ?_
    · intro i j hlt
      have hij : i ≠ j := fun h => by subst h; omega
      simp only [tieBroken, unitLower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hij,
        ↓reduceIte, hlt.le, mul_one]
    · intro i j hlt
      have hij : i ≠ j := fun h => by subst h; omega
      have hnot : ¬ j.val ≤ i.val := by omega
      simp only [tieBroken, unitLower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hij,
        ↓reduceIte, hnot, mul_zero]
  exact ⟨hge, hge⟩

/-- Tie-free shifted rank-2 logits `t₀(i) = 2*i + 1`, `t₁(j) = 2*j`: every entry stays strictly
away from the boundary `1 / S`, so ANY rounding operator `r` mapping `(0, 1 / S) → 0` and
`(1 / S, 2 / S) → 1 / S` produces `(1 / S) • unitLower d` of **exact rank `d`**. -/
theorem rank_any_rounding_shifted_logitSoftmax {d : ℕ} {S : ℝ} (hS : 0 < S)
    (r : ℝ → ℝ)
    (hr0 : ∀ x, 0 < x → x < 1 / S → r x = 0)
    (hr1 : ∀ x, 1 / S < x → x < 2 / S → r x = 1 / S) :
    let M : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j =>
        r (softmaxMean2 (2 * (i.val : ℝ) + 1) (2 * (j.val : ℝ)) (2 / S) 0)
    M = (1 / S) • unitLower d ∧ M.rank = d := by
  intro M
  have hSinv : 0 < 1 / S := one_div_pos.mpr hS
  have h2S : (2 : ℝ) / S = 2 * (1 / S) := by ring
  have hMeq : M = (1 / S) • unitLower d := by
    ext i j
    simp only [M, softmaxMean2, unitLower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_zero, add_zero]
    have hei : 0 < Real.exp (2 * (i.val : ℝ) + 1) := Real.exp_pos _
    have hej : 0 < Real.exp (2 * (j.val : ℝ)) := Real.exp_pos _
    have hsum : 0 < Real.exp (2 * (i.val : ℝ) + 1) + Real.exp (2 * (j.val : ℝ)) := by linarith
    by_cases hji : j.val ≤ i.val
    · have hlt : Real.exp (2 * (j.val : ℝ)) < Real.exp (2 * (i.val : ℝ) + 1) := by
        apply Real.exp_lt_exp.mpr
        have : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji
        linarith
      have hlo : 1 / S <
          (Real.exp (2 * (i.val : ℝ) + 1) * (2 / S)) /
            (Real.exp (2 * (i.val : ℝ) + 1) + Real.exp (2 * (j.val : ℝ))) := by
        rw [h2S, lt_div_iff₀ hsum]; nlinarith
      have hhi :
          (Real.exp (2 * (i.val : ℝ) + 1) * (2 / S)) /
            (Real.exp (2 * (i.val : ℝ) + 1) + Real.exp (2 * (j.val : ℝ))) < 2 / S := by
        rw [h2S, div_lt_iff₀ hsum]; nlinarith
      rw [hr1 _ hlo hhi, if_pos hji, mul_one]
    · have hij : i.val < j.val := by omega
      have hlt : Real.exp (2 * (i.val : ℝ) + 1) < Real.exp (2 * (j.val : ℝ)) := by
        apply Real.exp_lt_exp.mpr
        have h1 : i.val + 1 ≤ j.val := hij
        have h2 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h1
        linarith
      have hlo : 0 <
          (Real.exp (2 * (i.val : ℝ) + 1) * (2 / S)) /
            (Real.exp (2 * (i.val : ℝ) + 1) + Real.exp (2 * (j.val : ℝ))) :=
        div_pos (mul_pos hei (by positivity)) hsum
      have hhi :
          (Real.exp (2 * (i.val : ℝ) + 1) * (2 / S)) /
            (Real.exp (2 * (i.val : ℝ) + 1) + Real.exp (2 * (j.val : ℝ))) < 1 / S := by
        rw [h2S, div_lt_iff₀ hsum]; nlinarith
      rw [hr0 _ hlo hhi, if_neg hji, mul_zero]
  refine ⟨hMeq, ?_⟩
  rw [hMeq]
  exact rank_smul_unitLower d (one_div_ne_zero hS.ne')

end AttentionAndTies

/-! ## Section 6: Packaged wire-compilation obstructions -/

section WireObstruction

/-- **Obstruction to naive wire compilation under `floor`**:
for every `d ≥ 2`, the dyadic rank-2 matrix `A = linMat d (2 ^ dyadicExp d)` (`2d ≤ 2^b ≤ 4d`)
maps under entrywise `floor` to `unitLower d`, which cannot be realized as a sum of bipartite
wire restrictions of total wire capacity `< d`. -/
theorem no_low_wire_compilation_floor {d : ℕ} (hd : 2 ≤ d)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ)
    (fL : ∀ k, Fin (w k) → Fin d → ℝ) (fR : ∀ k, Fin (w k) → Fin d → ℝ)
    (hrep :
      floorMat (linMat d ((2 : ℝ) ^ dyadicExp d)) =
        ∑ k ∈ s, bipartiteRes (wireMatrix (w k) ℝ) (fL k) (fR k)) :
    d ≤ ∑ k ∈ s, w k := by
  have hobs := dyadic_floor_obstruction hd
  have hrank : (floorMat (linMat d ((2 : ℝ) ^ dyadicExp d))).rank = d := hobs.2.2.2.2.2
  rw [← hrank, hrep]
  exact rank_sum_bipartiteRes_wire_le s w fL fR

/-- **Obstruction to naive wire compilation under `Grid.q R`** (at any `R > 0`):
the rank-2 matrix `A = scaledLinMat d (2 ^ dyadicExp d) (R ^ 192)` sits within strict
entrywise error `< 1 / R ^ 192` of `Q = Grid.q R ∘ A`, yet `Q` requires total bipartite
wire capacity at least `d`. -/
theorem no_low_wire_compilation_grid_q {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ)
    (fL : ∀ k, Fin (w k) → Fin d → ℝ) (fR : ∀ k, Fin (w k) → Fin d → ℝ)
    (hrep :
      (Matrix.of fun i j : Fin d =>
          Grid.q R (scaledLinMat d ((2 : ℝ) ^ dyadicExp d) (R ^ 192) i j)) =
        ∑ k ∈ s, bipartiteRes (wireMatrix (w k) ℝ) (fL k) (fR k)) :
    d ≤ ∑ k ∈ s, w k := by
  have hobs := grid_q_obstruction hd hR
  have hrank :
      (Matrix.of fun i j : Fin d =>
        Grid.q R (scaledLinMat d ((2 : ℝ) ^ dyadicExp d) (R ^ 192) i j)).rank = d :=
    hobs.2.2.1
  rw [← hrank, hrep]
  exact rank_sum_bipartiteRes_wire_le s w fL fR

/-- **Obstruction to naive wire compilation with arbitrary/random ties (dyadic ramp)**:
under any per-row tie-breaking `τ : Fin d → ℝ` at `i = j`, the quantized dyadic ramp
still requires total bipartite wire capacity at least `d / 2`. -/
theorem no_low_wire_compilation_scaled_ties {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S) (τ : Fin d → ℝ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ)
    (fL : ∀ k, Fin (w k) → Fin d → ℝ) (fR : ∀ k, Fin (w k) → Fin d → ℝ)
    (hrep :
      tieBroken (gridFloorMat S (scaledLinMat d D S)) τ =
        ∑ k ∈ s, bipartiteRes (wireMatrix (w k) ℝ) (fL k) (fR k)) :
    d / 2 ≤ ∑ k ∈ s, w k := by
  have hα : StrictMono (fun i : Fin d => (i.val : ℝ)) := fun _ _ h => Nat.cast_lt.mpr h
  have hge := (rank_tieBroken_obstructions hDpos hD hS hα τ).1
  rw [hrep] at hge
  exact hge.trans (rank_sum_bipartiteRes_wire_le s w fL fR)

/-- **Obstruction to naive wire compilation with arbitrary/random ties (rank-2 logits)**:
even under any per-row tie-breaking `τ : Fin d → ℝ` at `i = j`, the rank-2 logit softmax head
requires total bipartite wire capacity at least `d / 2`. -/
theorem no_low_wire_compilation_ties {d : ℕ} {D S : ℝ}
    (hDpos : 0 < D) (hD : (d : ℝ) ≤ D) (hS : 0 < S)
    {α : Fin d → ℝ} (hα : StrictMono α) (τ : Fin d → ℝ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ)
    (fL : ∀ k, Fin (w k) → Fin d → ℝ) (fR : ∀ k, Fin (w k) → Fin d → ℝ)
    (hrep :
      tieBroken (gridFloorMat S (logitSoftmaxMat α S)) τ =
        ∑ k ∈ s, bipartiteRes (wireMatrix (w k) ℝ) (fL k) (fR k)) :
    d / 2 ≤ ∑ k ∈ s, w k := by
  have hge := (rank_tieBroken_obstructions hDpos hD hS hα τ).2
  rw [hrep] at hge
  exact hge.trans (rank_sum_bipartiteRes_wire_le s w fL fR)

end WireObstruction

end Arithmetic.Floors

#print axioms Arithmetic.Floors.rank_flattenCut_sum_wireRes_le
#print axioms Arithmetic.Floors.rank_unitLower
#print axioms Arithmetic.Floors.rank_ge_half_of_strictTri
#print axioms Arithmetic.Floors.exists_tie_matrix_rank_eq_half
#print axioms Arithmetic.Floors.floor_obstruction_two_mul
#print axioms Arithmetic.Floors.dyadic_floor_obstruction
#print axioms Arithmetic.Floors.grid_q_obstruction
#print axioms Arithmetic.Floors.centeredLinMat_entrywise_err_lt
#print axioms Arithmetic.Floors.rank_gridFloorMat_shiftedLinMat_add
#print axioms Arithmetic.Floors.offsetLinMat_rel_err_lt
#print axioms Arithmetic.Floors.rank_gridFloorMat_offsetLinMat
#print axioms Arithmetic.Floors.normalized_row_denom_obstruction
#print axioms Arithmetic.Floors.softmaxMean3_anchored_obstruction
#print axioms Arithmetic.Floors.grid_q_logitSoftmax_obstruction
#print axioms Arithmetic.Floors.rank_any_rounding_scaledLinMat
#print axioms Arithmetic.Floors.rank_any_rounding_logitSoftmax
#print axioms Arithmetic.Floors.rank_any_rounding_shifted_logitSoftmax
#print axioms Arithmetic.Floors.no_low_wire_compilation_floor
#print axioms Arithmetic.Floors.no_low_wire_compilation_grid_q
#print axioms Arithmetic.Floors.no_low_wire_compilation_scaled_ties
#print axioms Arithmetic.Floors.no_low_wire_compilation_ties
#print axioms Arithmetic.Floors.centeredLinMat_pow_two_dyadic
