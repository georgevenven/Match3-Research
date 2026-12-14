import Grid
import FullHead
import RealHead

/-!
# Arithmetic Bridge for Compact 2-Layer Row-Bucket Promise Solvers

Given a finite-precision grid `Grid.q R` with integer scale `S = R ^ 192 ≥ 16 * N`,
a nonempty selected sender bucket `A ⊆ Fin N` of size `c = A.card ≥ 1`, scores
`t j = 0` on `A` and `t j ≤ -G` off `A` with `Real.exp (-G) < 1 / S`, and binary
`0/1` values `v : Fin N → ℝ` having `l` ones on `A`:

1. Both `FullHead.head R t v` and `RealHead.head R t v` lie strictly within
   `N / S` (hence within `2 * N / S` and `1 / 8`, in fact `< 1 / 16`) of `l / c`.
2. At `c = 3`, this recovers `l` exactly as the unique nearest multiple of `1 / 3`
   via `decodeThird y = ⌊3 * y + 1 / 2⌋₊` and via rational cutoffs `1 / 6, 1 / 2, 5 / 6`.
3. At arbitrary `1 ≤ c ≤ N`:
   - Homogeneous `0/1` values on `A` decode uniformly via threshold `1 / 2` and `⌊y + 1 / 2⌋₊`.
   - `FullHead.head` decodes OR uniformly across all `c` (`> 0` and `≥ 1 / (2 * N)`).
   - `RealHead.head` decodes OR via `1 / (2 * c)` under `16 * N ≤ S`, uniformly via
     `1 / (2 * N)` when `2 * N ^ 2 ≤ S` (automatic for `R = 2 ^ L`, `2 ≤ L`, `N ≤ 2 ^ L`),
     and uniformly via `> 0` / `≥ 1 / (2 * N)` when `v` vanishes outside `A` (including
     second-layer uniform OR with `t ≡ 0`).
4. Explicit power-of-two (`R = 2 ^ L`, `G = 192 * L`) and quadratic key-matching
   bucket variants leverage `FullHead.grid_one` and `Grid.q_exp_indicator`.
5. Layer-1 triple-mean flag arithmetic for `AC1/AC0, B0/B1` composes directly with
   second-layer uniform OR for both `FullHead.head` and `RealHead.head`.
-/

noncomputable section

open Finset Grid

namespace Arithmetic.Bucket

/-! ### 1. Integer-scale grid helpers -/

section GridHelpers

variable {R : ℝ} {S : ℕ}

lemma q_eq_floor_div (hRS : R ^ 192 = (S : ℝ)) (x : ℝ) :
    Grid.q R x = (⌊x * (S : ℝ)⌋ : ℝ) / (S : ℝ) := by
  unfold Grid.q
  rw [hRS]

lemma q_zero_eq (R : ℝ) : Grid.q R 0 = 0 := by
  simp [Grid.q]

lemma q_one_eq (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) : Grid.q R 1 = 1 := by
  rw [q_eq_floor_div hRS, one_mul, Int.floor_natCast, Int.cast_natCast]
  exact div_self (by positivity)

lemma q_idem (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) (x : ℝ) :
    Grid.q R (Grid.q R x) = Grid.q R x := by
  have hS0 : (S : ℝ) ≠ 0 := by positivity
  rw [q_eq_floor_div hRS, q_eq_floor_div hRS, div_mul_cancel₀ _ hS0, Int.floor_intCast]

lemma q_le_self (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) (x : ℝ) :
    Grid.q R x ≤ x := by
  rw [q_eq_floor_div hRS, div_le_iff₀ (by positivity : (0 : ℝ) < (S : ℝ))]
  exact Int.floor_le (x * (S : ℝ))

lemma sub_inv_lt_q (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) (x : ℝ) :
    x - 1 / (S : ℝ) < Grid.q R x := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hlow : x * (S : ℝ) - 1 < (⌊x * (S : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor (x * (S : ℝ))
  have hdiv : (x * (S : ℝ) - 1) / (S : ℝ) < (⌊x * (S : ℝ)⌋ : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right hlow hSpos
  have hsimp : (x * (S : ℝ) - 1) / (S : ℝ) = x - 1 / (S : ℝ) := by
    field_simp [hSpos.ne']
  rw [q_eq_floor_div hRS]
  linarith

lemma q_err_lt (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) (x : ℝ) :
    |Grid.q R x - x| < 1 / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hle := q_le_self hRS hS x
  have hlt := sub_inv_lt_q hRS hS x
  rw [abs_lt]
  constructor <;> linarith

lemma q_err_le (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) (x : ℝ) :
    |Grid.q R x - x| ≤ 1 / (S : ℝ) :=
  le_of_lt (q_err_lt hRS hS x)

lemma q_nonneg_of_scale (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Grid.q R x := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  rw [q_eq_floor_div hRS]
  refine div_nonneg ?_ hSpos.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hx hSpos.le)

lemma q_eq_zero_of_lt_inv (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1 / (S : ℝ)) : Grid.q R x = 0 := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hprod0 : 0 ≤ x * (S : ℝ) := mul_nonneg hx0 hSpos.le
  have hprod1 : x * (S : ℝ) < 1 := (lt_div_iff₀ hSpos).mp hx1
  rw [q_eq_floor_div hRS, Int.floor_eq_zero_iff.mpr ⟨hprod0, hprod1⟩]
  simp

lemma q_mono (hRS : R ^ 192 = (S : ℝ)) (hS : 0 < S) {x y : ℝ} (hxy : x ≤ y) :
    Grid.q R x ≤ Grid.q R y := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  rw [q_eq_floor_div hRS, q_eq_floor_div hRS]
  refine div_le_div_of_nonneg_right ?_ hSpos.le
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right hxy hSpos.le)

end GridHelpers

/-! ### 2. Row-bucket specification -/

/-- Specification of a row bucket of `c ≥ 1` selected senders in `A ⊆ Fin N` with
`0/1` values summing to `l` on `A`, attention score `0` on `A` and `≤ -G` off `A`,
on a fixed-point grid `Grid.q R` of integer scale `S = R ^ 192 ≥ 16 * N` with
`Real.exp (-G) < 1 / S`. -/
structure RowBucket (N S c l : ℕ) (R G : ℝ) (A : Finset (Fin N))
    (t v : Fin N → ℝ) : Prop where
  grid_eq : R ^ 192 = (S : ℝ)
  grid_ge : 16 * N ≤ S
  gap_lt : Real.exp (-G) < 1 / (S : ℝ)
  card_eq : A.card = c
  card_pos : 0 < c
  score_sel : ∀ j ∈ A, t j = 0
  score_off : ∀ j, j ∉ A → t j ≤ -G
  val_bin : ∀ j, v j = 0 ∨ v j = 1
  ones_eq : ∑ j ∈ A, v j = (l : ℝ)

namespace RowBucket

variable {N S c l : ℕ} {R G : ℝ} {A : Finset (Fin N)} {t v : Fin N → ℝ}

lemma card_le_len (h : RowBucket N S c l R G A t v) : c ≤ N := by
  rw [← h.card_eq]
  simpa [Fintype.card_fin] using Finset.card_le_univ A

lemma len_pos (h : RowBucket N S c l R G A t v) : 0 < N :=
  lt_of_lt_of_le h.card_pos h.card_le_len

lemma grid_pos (h : RowBucket N S c l R G A t v) : 0 < S := by
  have := h.len_pos
  have := h.grid_ge
  omega

lemma val_nonneg (h : RowBucket N S c l R G A t v) (j : Fin N) : 0 ≤ v j := by
  rcases h.val_bin j with h0 | h1 <;> linarith

lemma val_le_one (h : RowBucket N S c l R G A t v) (j : Fin N) : v j ≤ 1 := by
  rcases h.val_bin j with h0 | h1 <;> linarith

lemma ones_le_card (h : RowBucket N S c l R G A t v) : l ≤ c := by
  have hle : (l : ℝ) ≤ (c : ℝ) := by
    calc (l : ℝ) = ∑ j ∈ A, v j := h.ones_eq.symm
      _ ≤ ∑ _j ∈ A, (1 : ℝ) := Finset.sum_le_sum fun j _ => h.val_le_one j
      _ = (A.card : ℝ) := by simp
      _ = (c : ℝ) := by rw [h.card_eq]
  exact_mod_cast hle

lemma ones_le_len (h : RowBucket N S c l R G A t v) : l ≤ N :=
  le_trans h.ones_le_card h.card_le_len

lemma exp_off_lt (h : RowBucket N S c l R G A t v) {j : Fin N} (hj : j ∉ A) :
    Real.exp (t j) < 1 / (S : ℝ) :=
  lt_of_le_of_lt (Real.exp_le_exp.mpr (h.score_off j hj)) h.gap_lt

lemma q_exp_eq (h : RowBucket N S c l R G A t v) (j : Fin N) :
    Grid.q R (Real.exp (t j)) = if j ∈ A then 1 else 0 := by
  by_cases hj : j ∈ A
  · rw [if_pos hj, h.score_sel j hj, Real.exp_zero, q_one_eq h.grid_eq h.grid_pos]
  · rw [if_neg hj]
    exact q_eq_zero_of_lt_inv h.grid_eq h.grid_pos (Real.exp_pos _).le (h.exp_off_lt hj)

lemma len_div_grid_le (h : RowBucket N S c l R G A t v) :
    (N : ℝ) / (S : ℝ) ≤ 1 / 16 := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast h.grid_pos
  have hge : (16 : ℝ) * (N : ℝ) ≤ (S : ℝ) := by exact_mod_cast h.grid_ge
  rw [div_le_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 16)]
  linarith

lemma two_len_div_grid_le (h : RowBucket N S c l R G A t v) :
    2 * (N : ℝ) / (S : ℝ) ≤ 1 / 8 := by
  have := h.len_div_grid_le
  rw [mul_div_assoc]
  linarith

lemma of_filter {P : Fin N → Prop} [DecidablePred P]
    (hRS : R ^ 192 = (S : ℝ)) (hSN : 16 * N ≤ S) (hG : Real.exp (-G) < 1 / (S : ℝ))
    (hcard : A.card = c) (hc : 0 < c)
    (ht0 : ∀ j ∈ A, t j = 0) (htG : ∀ j, j ∉ A → t j ≤ -G)
    (hv : ∀ j, v j = if P j then 1 else 0)
    (hl : (A.filter P).card = l) :
    RowBucket N S c l R G A t v where
  grid_eq := hRS
  grid_ge := hSN
  gap_lt := hG
  card_eq := hcard
  card_pos := hc
  score_sel := ht0
  score_off := htG
  val_bin j := by by_cases hP : P j <;> simp [hv j, hP]
  ones_eq := by
    calc ∑ j ∈ A, v j = ∑ j ∈ A, (if P j then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ => hv j
      _ = ((A.filter P).card : ℝ) := by simp
      _ = (l : ℝ) := by rw [hl]

lemma of_bool (b : Fin N → Bool)
    (hRS : R ^ 192 = (S : ℝ)) (hSN : 16 * N ≤ S) (hG : Real.exp (-G) < 1 / (S : ℝ))
    (hcard : A.card = c) (hc : 0 < c)
    (ht0 : ∀ j ∈ A, t j = 0) (htG : ∀ j, j ∉ A → t j ≤ -G)
    (hl : (A.filter fun j => b j = true).card = l) :
    RowBucket N S c l R G A t (fun j => (b j).toNat) := by
  refine of_filter (P := fun j => b j = true) hRS hSN hG hcard hc ht0 htG ?_ hl
  intro j
  dsimp only
  cases b j <;> simp

lemma of_uniform
    (hRS : R ^ 192 = (S : ℝ)) (hSN : 16 * N ≤ S) (hN : 0 < N)
    (hv : ∀ j : Fin N, v j = 0 ∨ v j = 1)
    (hl : ∑ j : Fin N, v j = (l : ℝ)) :
    RowBucket N S N l R (S : ℝ) Finset.univ (fun _ => 0) v where
  grid_eq := hRS
  grid_ge := hSN
  gap_lt := by
    have hS : 0 < S := by omega
    have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hlt : (S : ℝ) < Real.exp (S : ℝ) := by
      have h1 := Real.add_one_lt_exp hSpos.ne'
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ hSpos hlt
  card_eq := by simp
  card_pos := hN
  score_sel := fun _ _ => rfl
  score_off := fun j hj => False.elim (hj (Finset.mem_univ j))
  val_bin := hv
  ones_eq := hl

/-! ### 3. `FullHead.head` arithmetic bridge -/

/-- Exact closed form of `FullHead.head` on a row bucket: off-bucket terms quantize to `0`,
leaving `l` identical copies of `Grid.q R (1 / c)`. -/
theorem fullHead_eq (h : RowBucket N S c l R G A t v) :
    FullHead.head R t v = (l : ℝ) * Grid.q R (1 / (c : ℝ)) := by
  unfold FullHead.head
  dsimp only
  have he : ∀ j : Fin N, Grid.q R (Real.exp (t j)) = if j ∈ A then 1 else 0 := h.q_exp_eq
  have hZ : (∑ j : Fin N, Grid.q R (Real.exp (t j))) = (c : ℝ) := by
    calc (∑ j : Fin N, Grid.q R (Real.exp (t j)))
        = ∑ j : Fin N, (if j ∈ A then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ => he j
      _ = (A.card : ℝ) := by simp
      _ = (c : ℝ) := by rw [h.card_eq]
  simp_rw [hZ]
  rw [← Finset.sum_add_sum_compl A]
  have hsel :
      ∑ j ∈ A, Grid.q R (Grid.q R (Grid.q R (Real.exp (t j)) / (c : ℝ)) * v j) =
        (l : ℝ) * Grid.q R (1 / (c : ℝ)) := by
    have hterm :
        ∀ j ∈ A, Grid.q R (Grid.q R (Grid.q R (Real.exp (t j)) / (c : ℝ)) * v j) =
          Grid.q R (1 / (c : ℝ)) * v j := by
      intro j hj
      rw [he j, if_pos hj]
      rcases h.val_bin j with hv0 | hv1
      · rw [hv0, mul_zero, q_zero_eq]
      · rw [hv1, mul_one, q_idem h.grid_eq h.grid_pos]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, h.ones_eq, mul_comm]
  have hoff :
      ∑ j ∈ Aᶜ, Grid.q R (Grid.q R (Grid.q R (Real.exp (t j)) / (c : ℝ)) * v j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjA : j ∉ A := Finset.mem_compl.mp hj
    rw [he j, if_neg hjA, zero_div, q_zero_eq, zero_mul, q_zero_eq]
  rw [hsel, hoff, add_zero]

theorem fullHead_nonneg (h : RowBucket N S c l R G A t v) :
    0 ≤ FullHead.head R t v := by
  rw [h.fullHead_eq]
  refine mul_nonneg (Nat.cast_nonneg l) ?_
  exact q_nonneg_of_scale h.grid_eq h.grid_pos (by positivity)

theorem fullHead_le (h : RowBucket N S c l R G A t v) :
    FullHead.head R t v ≤ (l : ℝ) / (c : ℝ) := by
  rw [h.fullHead_eq]
  calc (l : ℝ) * Grid.q R (1 / (c : ℝ))
      ≤ (l : ℝ) * (1 / (c : ℝ)) :=
        mul_le_mul_of_nonneg_left (q_le_self h.grid_eq h.grid_pos _) (Nat.cast_nonneg l)
    _ = (l : ℝ) / (c : ℝ) := by ring

theorem fullHead_eq_zero_of_ones_zero (h : RowBucket N S c l R G A t v) (hl0 : l = 0) :
    FullHead.head R t v = 0 := by
  rw [h.fullHead_eq, hl0]
  simp

theorem fullHead_err_le_ones_div (h : RowBucket N S c l R G A t v) :
    |FullHead.head R t v - (l : ℝ) / (c : ℝ)| ≤ (l : ℝ) / (S : ℝ) := by
  rw [h.fullHead_eq]
  have hfac : (l : ℝ) * Grid.q R (1 / (c : ℝ)) - (l : ℝ) / (c : ℝ) =
      (l : ℝ) * (Grid.q R (1 / (c : ℝ)) - 1 / (c : ℝ)) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
  calc (l : ℝ) * |Grid.q R (1 / (c : ℝ)) - 1 / (c : ℝ)|
      ≤ (l : ℝ) * (1 / (S : ℝ)) :=
        mul_le_mul_of_nonneg_left (q_err_le h.grid_eq h.grid_pos _) (Nat.cast_nonneg l)
    _ = (l : ℝ) / (S : ℝ) := by ring

theorem fullHead_err_lt_len_div (h : RowBucket N S c l R G A t v) :
    |FullHead.head R t v - (l : ℝ) / (c : ℝ)| < (N : ℝ) / (S : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast h.len_pos
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast h.grid_pos
  by_cases hl0 : l = 0
  · rw [h.fullHead_eq_zero_of_ones_zero hl0, hl0]
    simp [div_pos hNpos hSpos]
  · have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl0
    have hlN : (l : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.ones_le_len
    rw [h.fullHead_eq]
    have hfac : (l : ℝ) * Grid.q R (1 / (c : ℝ)) - (l : ℝ) / (c : ℝ) =
        (l : ℝ) * (Grid.q R (1 / (c : ℝ)) - 1 / (c : ℝ)) := by ring
    rw [hfac, abs_mul, abs_of_pos hlpos]
    calc (l : ℝ) * |Grid.q R (1 / (c : ℝ)) - 1 / (c : ℝ)|
        < (l : ℝ) * (1 / (S : ℝ)) :=
          mul_lt_mul_of_pos_left (q_err_lt h.grid_eq h.grid_pos _) hlpos
      _ = (l : ℝ) / (S : ℝ) := by ring
      _ ≤ (N : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hlN hSpos.le

theorem fullHead_err_le_two_len_div (h : RowBucket N S c l R G A t v) :
    |FullHead.head R t v - (l : ℝ) / (c : ℝ)| ≤ 2 * (N : ℝ) / (S : ℝ) := by
  have hlt := h.fullHead_err_lt_len_div
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) / (S : ℝ) := by positivity
  rw [mul_div_assoc]
  linarith

theorem fullHead_err_lt_one_sixteenth (h : RowBucket N S c l R G A t v) :
    |FullHead.head R t v - (l : ℝ) / (c : ℝ)| < 1 / 16 :=
  lt_of_lt_of_le h.fullHead_err_lt_len_div h.len_div_grid_le

theorem fullHead_err_le_one_eighth (h : RowBucket N S c l R G A t v) :
    |FullHead.head R t v - (l : ℝ) / (c : ℝ)| ≤ 1 / 8 := by
  linarith [h.fullHead_err_lt_one_sixteenth]

theorem fullHead_gt_of_ones_pos (h : RowBucket N S c l R G A t v) (hl : 0 < l) :
    (15 : ℝ) / (16 * (c : ℝ)) < FullHead.head R t v := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast h.grid_pos
  have h1l : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h16c : (16 : ℝ) * (c : ℝ) ≤ (S : ℝ) := by
    have : 16 * c ≤ S := le_trans (Nat.mul_le_mul_left 16 h.card_le_len) h.grid_ge
    exact_mod_cast this
  have hinv : 1 / (S : ℝ) ≤ 1 / (16 * (c : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) h16c
  have hq : 1 / (c : ℝ) - 1 / (S : ℝ) < Grid.q R (1 / (c : ℝ)) :=
    sub_inv_lt_q h.grid_eq h.grid_pos (1 / (c : ℝ))
  have hqpos : 0 ≤ Grid.q R (1 / (c : ℝ)) :=
    q_nonneg_of_scale h.grid_eq h.grid_pos (by positivity)
  have h15 : (15 : ℝ) / (16 * (c : ℝ)) = 1 / (c : ℝ) - 1 / (16 * (c : ℝ)) := by
    field_simp [hcpos.ne']
    ring
  rw [h.fullHead_eq]
  have hmul : Grid.q R (1 / (c : ℝ)) ≤ (l : ℝ) * Grid.q R (1 / (c : ℝ)) := by
    simpa using mul_le_mul_of_nonneg_right h1l hqpos
  linarith

/-- Exact uniform OR decoding for `FullHead.head` at arbitrary `1 ≤ c ≤ N`:
positive output iff at least one selected sender has value `1`. -/
theorem fullHead_or_pos_iff (h : RowBucket N S c l R G A t v) :
    0 < FullHead.head R t v ↔ 0 < l := by
  constructor
  · intro hpos
    by_contra h0
    have hl0 : l = 0 := by omega
    linarith [h.fullHead_eq_zero_of_ones_zero hl0]
  · intro hl
    have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
    exact lt_trans (by positivity) (h.fullHead_gt_of_ones_pos hl)

/-- Exact uniform OR decoding for `FullHead.head` at arbitrary `1 ≤ c ≤ N`
using the `c`-independent threshold `1 / (2 * N)`. -/
theorem fullHead_or_uniform_iff (h : RowBucket N S c l R G A t v) :
    1 / (2 * (N : ℝ)) ≤ FullHead.head R t v ↔ 0 < l := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast h.len_pos
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  have hcN : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.card_le_len
  constructor
  · intro hge
    by_contra h0
    have hl0 : l = 0 := by omega
    have hzero := h.fullHead_eq_zero_of_ones_zero hl0
    have hpos : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
    linarith
  · intro hl
    have hgt := h.fullHead_gt_of_ones_pos hl
    have h1 : 1 / (2 * (N : ℝ)) ≤ (15 : ℝ) / (16 * (c : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

/-- Exact OR decoding for `FullHead.head` with bucket-size threshold `1 / (2 * c)`. -/
theorem fullHead_or_bucket_iff (h : RowBucket N S c l R G A t v) :
    1 / (2 * (c : ℝ)) ≤ FullHead.head R t v ↔ 0 < l := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  constructor
  · intro hge
    by_contra h0
    have hl0 : l = 0 := by omega
    have hzero := h.fullHead_eq_zero_of_ones_zero hl0
    have hpos : (0 : ℝ) < 1 / (2 * (c : ℝ)) := by positivity
    linarith
  · intro hl
    have hgt := h.fullHead_gt_of_ones_pos hl
    have h1 : 1 / (2 * (c : ℝ)) ≤ (15 : ℝ) / (16 * (c : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

/-! ### 4. `RealHead.head` arithmetic bridge -/

private lemma realHead_split (h : RowBucket N S c l R G A t v) :
    let α := ∑ j ∈ Aᶜ, Real.exp (t j) * v j
    let β := ∑ j ∈ Aᶜ, Real.exp (t j)
    (∑ j : Fin N, Real.exp (t j) * v j) = (l : ℝ) + α ∧
    (∑ j : Fin N, Real.exp (t j)) = (c : ℝ) + β ∧
    0 ≤ α ∧ α ≤ β ∧ 0 ≤ β ∧ β ≤ ((N - c : ℕ) : ℝ) / (S : ℝ) := by
  intro α β
  have hnum : (∑ j : Fin N, Real.exp (t j) * v j) = (l : ℝ) + α := by
    rw [← Finset.sum_add_sum_compl A]
    have hsel : ∑ j ∈ A, Real.exp (t j) * v j = (l : ℝ) := by
      calc ∑ j ∈ A, Real.exp (t j) * v j
          = ∑ j ∈ A, v j := Finset.sum_congr rfl fun j hj => by
              rw [h.score_sel j hj, Real.exp_zero, one_mul]
        _ = (l : ℝ) := h.ones_eq
    rw [hsel]
  have hden : (∑ j : Fin N, Real.exp (t j)) = (c : ℝ) + β := by
    rw [← Finset.sum_add_sum_compl A]
    have hsel : ∑ j ∈ A, Real.exp (t j) = (c : ℝ) := by
      calc ∑ j ∈ A, Real.exp (t j)
          = ∑ _j ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun j hj => by
              rw [h.score_sel j hj, Real.exp_zero]
        _ = (A.card : ℝ) := by simp
        _ = (c : ℝ) := by rw [h.card_eq]
    rw [hsel]
  have hα0 : 0 ≤ α :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (h.val_nonneg j)
  have hαβ : α ≤ β := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc Real.exp (t j) * v j ≤ Real.exp (t j) * 1 :=
          mul_le_mul_of_nonneg_left (h.val_le_one j) (Real.exp_pos _).le
      _ = Real.exp (t j) := mul_one _
  have hβ0 : 0 ≤ β :=
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hβle : β ≤ ((N - c : ℕ) : ℝ) / (S : ℝ) := by
    have hcard : Aᶜ.card = N - c := by
      rw [Finset.card_compl, Fintype.card_fin, h.card_eq]
    calc β = ∑ j ∈ Aᶜ, Real.exp (t j) := rfl
      _ ≤ ∑ _j ∈ Aᶜ, (1 / (S : ℝ)) :=
          Finset.sum_le_sum fun j hj => (h.exp_off_lt (Finset.mem_compl.mp hj)).le
      _ = (Aᶜ.card : ℝ) * (1 / (S : ℝ)) := by simp
      _ = ((N - c : ℕ) : ℝ) / (S : ℝ) := by rw [hcard]; ring
  exact ⟨hnum, hden, hα0, hαβ, hβ0, hβle⟩

/-- Exact unquantized softmax mean error before the final `Grid.q R` truncation. -/
theorem realHead_unquantized_err (h : RowBucket N S c l R G A t v) :
    |(∑ j : Fin N, Real.exp (t j) * v j) / (∑ j : Fin N, Real.exp (t j)) -
      (l : ℝ) / (c : ℝ)| ≤ ((N - c : ℕ) : ℝ) / ((c : ℝ) * (S : ℝ)) := by
  obtain ⟨hnum, hden, hα0, hαβ, hβ0, hβle⟩ := h.realHead_split
  set α := ∑ j ∈ Aᶜ, Real.exp (t j) * v j
  set β := ∑ j ∈ Aᶜ, Real.exp (t j)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast h.grid_pos
  have hZpos : (0 : ℝ) < (c : ℝ) + β := by linarith
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hlc : (l : ℝ) ≤ (c : ℝ) := by exact_mod_cast h.ones_le_card
  rw [hnum, hden]
  have hdiff : ((l : ℝ) + α) / ((c : ℝ) + β) - (l : ℝ) / (c : ℝ) =
      ((c : ℝ) * α - (l : ℝ) * β) / ((c : ℝ) * ((c : ℝ) + β)) := by
    field_simp [hcpos.ne', hZpos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hcpos hZpos)]
  have habs : |(c : ℝ) * α - (l : ℝ) * β| ≤ (c : ℝ) * β := by
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  calc |(c : ℝ) * α - (l : ℝ) * β| / ((c : ℝ) * ((c : ℝ) + β))
      ≤ ((c : ℝ) * β) / ((c : ℝ) * ((c : ℝ) + β)) :=
        div_le_div_of_nonneg_right habs (mul_pos hcpos hZpos).le
    _ = β / ((c : ℝ) + β) := by field_simp [hcpos.ne', hZpos.ne']
    _ ≤ β / (c : ℝ) := div_le_div_of_nonneg_left hβ0 hcpos (by linarith)
    _ ≤ (((N - c : ℕ) : ℝ) / (S : ℝ)) / (c : ℝ) :=
        div_le_div_of_nonneg_right hβle hcpos.le
    _ = ((N - c : ℕ) : ℝ) / ((c : ℝ) * (S : ℝ)) := by
        field_simp [hcpos.ne', hSpos.ne']

theorem realHead_nonneg (h : RowBucket N S c l R G A t v) :
    0 ≤ RealHead.head R t v := by
  unfold RealHead.head
  refine q_nonneg_of_scale h.grid_eq h.grid_pos ?_
  refine div_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (h.val_nonneg j)
  · exact Finset.sum_nonneg fun j _ => (Real.exp_pos _).le

theorem realHead_err_lt_len_div (h : RowBucket N S c l R G A t v) :
    |RealHead.head R t v - (l : ℝ) / (c : ℝ)| < (N : ℝ) / (S : ℝ) := by
  unfold RealHead.head
  set u := (∑ j : Fin N, Real.exp (t j) * v j) / (∑ j : Fin N, Real.exp (t j))
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast h.grid_pos
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h.card_pos
  have htri : |Grid.q R u - (l : ℝ) / (c : ℝ)| ≤
      |Grid.q R u - u| + |u - (l : ℝ) / (c : ℝ)| := by
    have : Grid.q R u - (l : ℝ) / (c : ℝ) = (Grid.q R u - u) + (u - (l : ℝ) / (c : ℝ)) := by ring
    rw [this]
    exact abs_add_le _ _
  have hq : |Grid.q R u - u| < 1 / (S : ℝ) := q_err_lt h.grid_eq h.grid_pos u
  have hu : |u - (l : ℝ) / (c : ℝ)| ≤ ((N - c : ℕ) : ℝ) / (S : ℝ) := by
    have hu0 := h.realHead_unquantized_err
    have hle : ((N - c : ℕ) : ℝ) / ((c : ℝ) * (S : ℝ)) ≤ ((N - c : ℕ) : ℝ) / (S : ℝ) := by
      have hsub : (0 : ℝ) ≤ ((N - c : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul : (S : ℝ) ≤ (c : ℝ) * (S : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_left hsub hSpos hmul
    exact le_trans hu0 hle
  have hnat : (1 : ℝ) + ((N - c : ℕ) : ℝ) ≤ (N : ℝ) := by
    have : 1 + (N - c) ≤ N := by
      have := h.card_pos
      have := h.card_le_len
      omega
    exact_mod_cast this
  have hsum : 1 / (S : ℝ) + ((N - c : ℕ) : ℝ) / (S : ℝ) ≤ (N : ℝ) / (S : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnat hSpos.le
  linarith

theorem realHead_err_le_two_len_div (h : RowBucket N S c l R G A t v) :
    |RealHead.head R t v - (l : ℝ) / (c : ℝ)| ≤ 2 * (N : ℝ) / (S : ℝ) := by
  have hlt := h.realHead_err_lt_len_div
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) / (S : ℝ) := by positivity
  rw [mul_div_assoc]
  linarith

theorem realHead_err_lt_one_sixteenth (h : RowBucket N S c l R G A t v) :
    |RealHead.head R t v - (l : ℝ) / (c : ℝ)| < 1 / 16 :=
  lt_of_lt_of_le h.realHead_err_lt_len_div h.len_div_grid_le

theorem realHead_err_le_one_eighth (h : RowBucket N S c l R G A t v) :
    |RealHead.head R t v - (l : ℝ) / (c : ℝ)| ≤ 1 / 8 := by
  linarith [h.realHead_err_lt_one_sixteenth]

theorem realHead_lt_of_ones_zero (h : RowBucket N S c l R G A t v) (hl0 : l = 0) :
    RealHead.head R t v < 1 / (16 * (c : ℝ)) := by
  unfold RealHead.head
  set u := (∑ j : Fin N, Real.exp (t j) * v j) / (∑ j : Fin N, Real.exp (t j))
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast h.grid_pos
  have hqle : Grid.q R u ≤ u := q_le_self h.grid_eq h.grid_pos u
  have hu0 : |u - 0| ≤ ((N - c : ℕ) : ℝ) / ((c : ℝ) * (S : ℝ)) := by
    simpa [hl0] using h.realHead_unquantized_err
  have hule : u ≤ ((N - c : ℕ) : ℝ) / ((c : ℝ) * (S : ℝ)) := by
    linarith [(abs_le.mp hu0).2]
  have hsub_lt : ((N - c : ℕ) : ℝ) < (N : ℝ) := by
    have : N - c < N := by
      have := h.card_pos
      have := h.card_le_len
      omega
    exact_mod_cast this
  have hlt1 : ((N - c : ℕ) : ℝ) / ((c : ℝ) * (S : ℝ)) < (N : ℝ) / ((c : ℝ) * (S : ℝ)) :=
    div_lt_div_of_pos_right hsub_lt (mul_pos hcpos hSpos)
  have h16N : (16 : ℝ) * (N : ℝ) ≤ (S : ℝ) := by exact_mod_cast h.grid_ge
  have hle2 : (N : ℝ) / ((c : ℝ) * (S : ℝ)) ≤ 1 / (16 * (c : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos hcpos hSpos) (by positivity)]
    nlinarith
  linarith

theorem realHead_gt_of_ones_pos (h : RowBucket N S c l R G A t v) (hl : 0 < l) :
    1 / (2 * (c : ℝ)) < RealHead.head R t v := by
  unfold RealHead.head
  obtain ⟨hnum, hden, hα0, _, hβ0, hβle⟩ := h.realHead_split
  set α := ∑ j ∈ Aᶜ, Real.exp (t j) * v j
  set β := ∑ j ∈ Aᶜ, Real.exp (t j)
  set u := (∑ j : Fin N, Real.exp (t j) * v j) / (∑ j : Fin N, Real.exp (t j))
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h.card_pos
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast h.grid_pos
  have hZpos : (0 : ℝ) < (c : ℝ) + β := by linarith
  have h1l : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hβ_small : β ≤ 1 / 16 := by
    have hsubN : ((N - c : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.sub_le N c
    calc β ≤ ((N - c : ℕ) : ℝ) / (S : ℝ) := hβle
      _ ≤ (N : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hsubN hSpos.le
      _ ≤ 1 / 16 := h.len_div_grid_le
  have hZ_upper : (c : ℝ) + β ≤ (17 : ℝ) / 16 * (c : ℝ) := by nlinarith
  have hu_ge : (16 : ℝ) / (17 * (c : ℝ)) ≤ u := by
    change (16 : ℝ) / (17 * (c : ℝ)) ≤
      (∑ j : Fin N, Real.exp (t j) * v j) / (∑ j : Fin N, Real.exp (t j))
    rw [hnum, hden, div_le_div_iff₀ (by positivity) hZpos]
    nlinarith
  have h16c : (16 : ℝ) * (c : ℝ) ≤ (S : ℝ) := by
    have : 16 * c ≤ S := le_trans (Nat.mul_le_mul_left 16 h.card_le_len) h.grid_ge
    exact_mod_cast this
  have hinv : 1 / (S : ℝ) ≤ 1 / (16 * (c : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) h16c
  have hq : u - 1 / (S : ℝ) < Grid.q R u := sub_inv_lt_q h.grid_eq h.grid_pos u
  have hgap : 1 / (2 * (c : ℝ)) ≤ (16 : ℝ) / (17 * (c : ℝ)) - 1 / (16 * (c : ℝ)) := by
    have hEq : (16 : ℝ) / (17 * (c : ℝ)) - 1 / (16 * (c : ℝ)) = 239 / (272 * (c : ℝ)) := by
      field_simp [hcpos.ne']
      ring
    rw [hEq, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- Exact OR decoding for `RealHead.head` at arbitrary `1 ≤ c ≤ N` with bucket-size
threshold `1 / (2 * c)` under `16 * N ≤ S`. -/
theorem realHead_or_bucket_iff (h : RowBucket N S c l R G A t v) :
    1 / (2 * (c : ℝ)) ≤ RealHead.head R t v ↔ 0 < l := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  constructor
  · intro hge
    by_contra h0
    have hl0 : l = 0 := by omega
    have hlt := h.realHead_lt_of_ones_zero hl0
    have hcmp : 1 / (16 * (c : ℝ)) ≤ 1 / (2 * (c : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · intro hl
    exact le_of_lt (h.realHead_gt_of_ones_pos hl)

/-- Exact uniform OR decoding for `RealHead.head` at arbitrary `1 ≤ c ≤ N` with
the `c`-independent threshold `1 / (2 * N)`, whenever `2 * N ^ 2 ≤ S`. -/
theorem realHead_or_uniform_iff_of_sq (h : RowBucket N S c l R G A t v)
    (hsq : 2 * N ^ 2 ≤ S) :
    1 / (2 * (N : ℝ)) ≤ RealHead.head R t v ↔ 0 < l := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast h.len_pos
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  have hcN : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.card_le_len
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast h.grid_pos
  have hNS : (N : ℝ) / (S : ℝ) ≤ 1 / (2 * (N : ℝ)) := by
    have hsqR : (2 : ℝ) * (N : ℝ) ^ 2 ≤ (S : ℝ) := by exact_mod_cast hsq
    rw [div_le_div_iff₀ hSpos (by positivity)]
    nlinarith
  have herr := h.realHead_err_lt_len_div
  constructor
  · intro hge
    by_contra h0
    have hl0 : l = 0 := by omega
    rw [hl0, Nat.cast_zero, zero_div, sub_zero] at herr
    have hlt := (abs_lt.mp herr).2
    linarith
  · intro hl
    have h1l : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hlc : 1 / (N : ℝ) ≤ (l : ℝ) / (c : ℝ) := by
      rw [div_le_div_iff₀ hNpos hcpos]
      nlinarith
    have hlo := (abs_lt.mp herr).1
    have hhalf : 1 / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
      field_simp [hNpos.ne']
      ring
    linarith

/-- When `v` vanishes off `A` (in particular for uniform attention `A = univ`),
`RealHead.head` vanishes identically at `l = 0`. -/
theorem realHead_eq_zero_of_support (h : RowBucket N S c l R G A t v)
    (hsupp : ∀ j, j ∉ A → v j = 0) (hl0 : l = 0) :
    RealHead.head R t v = 0 := by
  unfold RealHead.head
  obtain ⟨hnum, _, _, _, _, _⟩ := h.realHead_split
  have hα : ∑ j ∈ Aᶜ, Real.exp (t j) * v j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hsupp j (Finset.mem_compl.mp hj), mul_zero]
  rw [hnum, hl0, hα]
  simp [q_zero_eq]

/-- Exact uniform OR decoding (`> 0`) for `RealHead.head` under `16 * N ≤ S` when `v`
vanishes off `A`. -/
theorem realHead_or_pos_iff_of_support (h : RowBucket N S c l R G A t v)
    (hsupp : ∀ j, j ∉ A → v j = 0) :
    0 < RealHead.head R t v ↔ 0 < l := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  constructor
  · intro hpos
    by_contra h0
    have hl0 : l = 0 := by omega
    linarith [h.realHead_eq_zero_of_support hsupp hl0]
  · intro hl
    exact lt_trans (by positivity) (h.realHead_gt_of_ones_pos hl)

/-- Exact uniform OR decoding (`≥ 1 / (2 * N)`) for `RealHead.head` under `16 * N ≤ S`
when `v` vanishes off `A`. -/
theorem realHead_or_uniform_iff_of_support (h : RowBucket N S c l R G A t v)
    (hsupp : ∀ j, j ∉ A → v j = 0) :
    1 / (2 * (N : ℝ)) ≤ RealHead.head R t v ↔ 0 < l := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast h.len_pos
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  have hcN : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.card_le_len
  constructor
  · intro hge
    by_contra h0
    have hl0 : l = 0 := by omega
    have hzero := h.realHead_eq_zero_of_support hsupp hl0
    have hpos : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
    linarith
  · intro hl
    have hgt := h.realHead_gt_of_ones_pos hl
    have h1 : 1 / (2 * (N : ℝ)) ≤ 1 / (2 * (c : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

end RowBucket

/-! ### 5. Nearest multiple of `1/3` (`c = 3`) and uniform homogeneous `0/1` copy -/

/-- Round a real number to the nearest integer multiple of `1 / 3` (returning its numerator). -/
def decodeThird (y : ℝ) : ℕ := ⌊3 * y + 1 / 2⌋₊

/-- Round a real number near `{0, 1}` to its bit value `{0, 1}`. -/
def decodeBitNat (y : ℝ) : ℕ := ⌊y + 1 / 2⌋₊

theorem decodeThird_eq_of_err {y : ℝ} {l : ℕ} (h : |y - (l : ℝ) / 3| ≤ 1 / 8) :
    decodeThird y = l := by
  unfold decodeThird
  have habs := abs_le.mp h
  rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) l])]
  constructor <;> linarith

theorem nearest_third_unique_of_err {y : ℝ} {l : ℕ} (h : |y - (l : ℝ) / 3| ≤ 1 / 8)
    {k : ℤ} (hk : k ≠ (l : ℤ)) :
    |y - (l : ℝ) / 3| < |y - (k : ℝ) / 3| := by
  have habs : (1 : ℤ) ≤ |(l : ℤ) - k| := Int.one_le_abs (sub_ne_zero.mpr hk.symm)
  have hdiff : (1 : ℝ) / 3 ≤ |(l : ℝ) / 3 - (k : ℝ) / 3| := by
    have hR : (1 : ℝ) ≤ |(l : ℝ) - (k : ℝ)| := by exact_mod_cast habs
    have hEq : (l : ℝ) / 3 - (k : ℝ) / 3 = ((l : ℝ) - (k : ℝ)) / 3 := by ring
    rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have htri : |(l : ℝ) / 3 - (k : ℝ) / 3| ≤ |y - (l : ℝ) / 3| + |y - (k : ℝ) / 3| := by
    have hEq : (l : ℝ) / 3 - (k : ℝ) / 3 = -(y - (l : ℝ) / 3) + (y - (k : ℝ) / 3) := by ring
    rw [hEq]
    have hadd := abs_add_le (-(y - (l : ℝ) / 3)) (y - (k : ℝ) / 3)
    rwa [abs_neg] at hadd
  linarith

theorem third_zero_iff_of_err {y : ℝ} {l : ℕ} (hl : l ≤ 3) (h : |y - (l : ℝ) / 3| ≤ 1 / 8) :
    y < 1 / 6 ↔ l = 0 := by
  have habs := abs_le.mp h
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at habs ⊢ <;> linarith

theorem third_one_iff_of_err {y : ℝ} {l : ℕ} (hl : l ≤ 3) (h : |y - (l : ℝ) / 3| ≤ 1 / 8) :
    (1 / 6 < y ∧ y < 1 / 2) ↔ l = 1 := by
  have habs := abs_le.mp h
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at habs ⊢
  · intro; linarith
  · constructor <;> linarith
  · intro; linarith
  · intro; linarith

theorem third_two_iff_of_err {y : ℝ} {l : ℕ} (hl : l ≤ 3) (h : |y - (l : ℝ) / 3| ≤ 1 / 8) :
    (1 / 2 < y ∧ y < 5 / 6) ↔ l = 2 := by
  have habs := abs_le.mp h
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at habs ⊢
  · intro; linarith
  · intro; linarith
  · constructor <;> linarith
  · intro; linarith

theorem third_three_iff_of_err {y : ℝ} {l : ℕ} (hl : l ≤ 3) (h : |y - (l : ℝ) / 3| ≤ 1 / 8) :
    5 / 6 < y ↔ l = 3 := by
  have habs := abs_le.mp h
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at habs ⊢ <;> linarith

theorem copy_threshold_of_err {y : ℝ} {b : Bool}
    (h : |y - (b.toNat : ℝ)| ≤ 1 / 8) :
    (1 / 2 ≤ y ↔ b = true) := by
  have habs := abs_le.mp h
  cases b <;> simp at habs ⊢ <;> linarith

theorem copy_floor_of_err {y : ℝ} {b : Bool}
    (h : |y - (b.toNat : ℝ)| ≤ 1 / 8) :
    decodeBitNat y = b.toNat := by
  unfold decodeBitNat
  have habs := abs_le.mp h
  cases b
  · simp only [Bool.toNat_false, Nat.cast_zero, sub_zero] at habs ⊢
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> linarith
  · simp only [Bool.toNat_true, Nat.cast_one] at habs ⊢
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> linarith

namespace RowBucket

variable {N S c l : ℕ} {R G : ℝ} {A : Finset (Fin N)} {t v : Fin N → ℝ}

theorem fullHead_decodeThird (h : RowBucket N S 3 l R G A t v) :
    decodeThird (FullHead.head R t v) = l :=
  decodeThird_eq_of_err (by simpa using h.fullHead_err_le_one_eighth)

theorem realHead_decodeThird (h : RowBucket N S 3 l R G A t v) :
    decodeThird (RealHead.head R t v) = l :=
  decodeThird_eq_of_err (by simpa using h.realHead_err_le_one_eighth)

theorem fullHead_nearest_third (h : RowBucket N S 3 l R G A t v)
    {k : ℤ} (hk : k ≠ (l : ℤ)) :
    |FullHead.head R t v - (l : ℝ) / 3| < |FullHead.head R t v - (k : ℝ) / 3| :=
  nearest_third_unique_of_err (by simpa using h.fullHead_err_le_one_eighth) hk

theorem realHead_nearest_third (h : RowBucket N S 3 l R G A t v)
    {k : ℤ} (hk : k ≠ (l : ℤ)) :
    |RealHead.head R t v - (l : ℝ) / 3| < |RealHead.head R t v - (k : ℝ) / 3| :=
  nearest_third_unique_of_err (by simpa using h.realHead_err_le_one_eighth) hk

lemma ones_div_card_of_const (h : RowBucket N S c l R G A t v) {b : Bool}
    (hconst : ∀ j ∈ A, v j = (b.toNat : ℝ)) :
    (l : ℝ) / (c : ℝ) = (b.toNat : ℝ) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.card_pos
  have hl : (l : ℝ) = (c : ℝ) * (b.toNat : ℝ) := by
    calc (l : ℝ) = ∑ j ∈ A, v j := h.ones_eq.symm
      _ = ∑ _j ∈ A, (b.toNat : ℝ) := Finset.sum_congr rfl hconst
      _ = (A.card : ℝ) * (b.toNat : ℝ) := by simp
      _ = (c : ℝ) * (b.toNat : ℝ) := by rw [h.card_eq]
  rw [hl, mul_div_cancel_left₀ _ hcpos.ne']

/-- Exact uniform copy of a homogeneous `0/1` bucket at arbitrary `c ≥ 1` via `FullHead.head`. -/
theorem fullHead_copy_threshold (h : RowBucket N S c l R G A t v) {b : Bool}
    (hconst : ∀ j ∈ A, v j = (b.toNat : ℝ)) :
    (1 / 2 ≤ FullHead.head R t v ↔ b = true) := by
  refine copy_threshold_of_err ?_
  rw [← h.ones_div_card_of_const hconst]
  exact h.fullHead_err_le_one_eighth

theorem fullHead_copy_floor (h : RowBucket N S c l R G A t v) {b : Bool}
    (hconst : ∀ j ∈ A, v j = (b.toNat : ℝ)) :
    decodeBitNat (FullHead.head R t v) = b.toNat := by
  refine copy_floor_of_err ?_
  rw [← h.ones_div_card_of_const hconst]
  exact h.fullHead_err_le_one_eighth

/-- Exact uniform copy of a homogeneous `0/1` bucket at arbitrary `c ≥ 1` via `RealHead.head`. -/
theorem realHead_copy_threshold (h : RowBucket N S c l R G A t v) {b : Bool}
    (hconst : ∀ j ∈ A, v j = (b.toNat : ℝ)) :
    (1 / 2 ≤ RealHead.head R t v ↔ b = true) := by
  refine copy_threshold_of_err ?_
  rw [← h.ones_div_card_of_const hconst]
  exact h.realHead_err_le_one_eighth

theorem realHead_copy_floor (h : RowBucket N S c l R G A t v) {b : Bool}
    (hconst : ∀ j ∈ A, v j = (b.toNat : ℝ)) :
    decodeBitNat (RealHead.head R t v) = b.toNat := by
  refine copy_floor_of_err ?_
  rw [← h.ones_div_card_of_const hconst]
  exact h.realHead_err_le_one_eighth

end RowBucket

/-! ### 6. Explicit power-of-two and quadratic key-matching variants -/

lemma two_pow_192_ge_sixteen_sq {N L : ℕ} (hL : 2 ≤ L) (hN : N ≤ 2 ^ L) :
    16 * N ^ 2 ≤ (2 ^ L) ^ 192 := by
  have h4 : 4 ≤ 2 ^ L := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have h16 : 16 ≤ (2 ^ L) ^ 2 := by nlinarith
  have hsq : N ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hN 2
  have h4le : (2 ^ L) ^ 4 ≤ (2 ^ L) ^ 192 :=
    Nat.pow_le_pow_right (by positivity) (by norm_num)
  calc 16 * N ^ 2 ≤ (2 ^ L) ^ 2 * (2 ^ L) ^ 2 := Nat.mul_le_mul h16 hsq
    _ = (2 ^ L) ^ 4 := by ring
    _ ≤ (2 ^ L) ^ 192 := h4le

lemma two_pow_192_ge_sixteen {N L : ℕ} (hL : 2 ≤ L) (hN : N ≤ 2 ^ L) :
    16 * N ≤ (2 ^ L) ^ 192 := by
  have hNsq : N ≤ N ^ 2 := by
    cases N with
    | zero => simp
    | succ k => nlinarith
  exact le_trans (Nat.mul_le_mul_left 16 hNsq) (two_pow_192_ge_sixteen_sq hL hN)

lemma two_pow_192_ge_two_sq {N L : ℕ} (hL : 2 ≤ L) (hN : N ≤ 2 ^ L) :
    2 * N ^ 2 ≤ (2 ^ L) ^ 192 := by
  have := two_pow_192_ge_sixteen_sq hL hN
  omega

lemma exp_neg_192_lt {L : ℕ} (hL : 1 ≤ L) :
    Real.exp (-(192 * (L : ℝ))) < 1 / (((2 ^ L) ^ 192 : ℕ) : ℝ) := by
  have h2lt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hn : 0 < 192 * L := by omega
  have hpow : (2 : ℝ) ^ (192 * L) < (Real.exp 1) ^ (192 * L) :=
    pow_lt_pow_left₀ h2lt (by norm_num) hn.ne'
  have hcast : (((2 ^ L) ^ 192 : ℕ) : ℝ) = (2 : ℝ) ^ (192 * L) := by
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  have hexp : (Real.exp 1) ^ (192 * L) = Real.exp (192 * (L : ℝ)) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hlt : (((2 ^ L) ^ 192 : ℕ) : ℝ) < Real.exp (192 * (L : ℝ)) := by linarith
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by positivity) hlt

/-- Explicit quadratic key-matching score matching `Grid.q_exp_indicator` and `RealHead.keep`. -/
def quadScore {N : ℕ} (L k : ℕ) (key : Fin N → ℕ) (j : Fin N) : ℝ :=
  -192 * (L : ℝ) * ((k : ℝ) - (key j : ℝ)) ^ 2

lemma q_exp_quadScore {N L : ℕ} (hL : 2 ≤ L) (k : ℕ) (key : Fin N → ℕ) (j : Fin N) :
    Grid.q ((2 : ℝ) ^ L) (Real.exp (quadScore L k key j)) = if k = key j then 1 else 0 :=
  Grid.q_exp_indicator hL rfl k (key j)

lemma RowBucket.of_pow2 {N c l L : ℕ} {A : Finset (Fin N)} {t v : Fin N → ℝ}
    (hL : 2 ≤ L) (hN : N ≤ 2 ^ L)
    (hcard : A.card = c) (hc : 0 < c)
    (ht0 : ∀ j ∈ A, t j = 0) (htG : ∀ j, j ∉ A → t j ≤ -(192 * (L : ℝ)))
    (hv : ∀ j, v j = 0 ∨ v j = 1) (hl : ∑ j ∈ A, v j = (l : ℝ)) :
    RowBucket N ((2 ^ L) ^ 192) c l ((2 : ℝ) ^ L) (192 * (L : ℝ)) A t v where
  grid_eq := by push_cast; rfl
  grid_ge := two_pow_192_ge_sixteen hL hN
  gap_lt := exp_neg_192_lt (by omega)
  card_eq := hcard
  card_pos := hc
  score_sel := ht0
  score_off := htG
  val_bin := hv
  ones_eq := hl

lemma RowBucket.of_quadKey {N c l L : ℕ} (k : ℕ) (key : Fin N → ℕ) {v : Fin N → ℝ}
    (hL : 2 ≤ L) (hN : N ≤ 2 ^ L)
    (hcard : (Finset.univ.filter fun j : Fin N => key j = k).card = c)
    (hc : 0 < c)
    (hv : ∀ j, v j = 0 ∨ v j = 1)
    (hl : ∑ j ∈ Finset.univ.filter (fun j : Fin N => key j = k), v j = (l : ℝ)) :
    RowBucket N ((2 ^ L) ^ 192) c l ((2 : ℝ) ^ L) (192 * (L : ℝ))
      (Finset.univ.filter fun j : Fin N => key j = k) (quadScore L k key) v := by
  refine RowBucket.of_pow2 hL hN hcard hc ?_ ?_ hv hl
  · intro j hj
    have hjk : key j = k := (Finset.mem_filter.mp hj).2
    simp [quadScore, hjk]
  · intro j hj
    have hne : key j ≠ k := by
      intro hEq
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq⟩)
    have hsq : (1 : ℝ) ≤ ((k : ℝ) - (key j : ℝ)) ^ 2 := by
      have hz : (k : ℤ) - (key j : ℤ) ≠ 0 := by omega
      have habs : (1 : ℤ) ≤ |(k : ℤ) - (key j : ℤ)| := Int.one_le_abs hz
      have hsqz : (1 : ℤ) ≤ ((k : ℤ) - (key j : ℤ)) ^ 2 := by
        nlinarith [sq_abs ((k : ℤ) - (key j : ℤ))]
      exact_mod_cast hsqz
    unfold quadScore
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith

/-- Explicit quadratic-key bucket summary for both `FullHead.head` and `RealHead.head`
on the `R = 2 ^ L` grid (`2 ≤ L`, `N ≤ 2 ^ L`): error `< N / S ≤ 1 / 16 < 1 / 8`,
and uniform (`c`-independent) OR decoding at threshold `1 / (2 * N)`. -/
theorem quadKey_bridge {N c l L : ℕ} (k : ℕ) (key : Fin N → ℕ) {v : Fin N → ℝ}
    (hL : 2 ≤ L) (hN : N ≤ 2 ^ L)
    (hcard : (Finset.univ.filter fun j : Fin N => key j = k).card = c)
    (hc : 0 < c)
    (hv : ∀ j, v j = 0 ∨ v j = 1)
    (hl : ∑ j ∈ Finset.univ.filter (fun j : Fin N => key j = k), v j = (l : ℝ)) :
    let R : ℝ := (2 : ℝ) ^ L
    let S : ℕ := (2 ^ L) ^ 192
    let t := quadScore L k key
    |FullHead.head R t v - (l : ℝ) / (c : ℝ)| < (N : ℝ) / (S : ℝ) ∧
    |RealHead.head R t v - (l : ℝ) / (c : ℝ)| < (N : ℝ) / (S : ℝ) ∧
    (1 / (2 * (N : ℝ)) ≤ FullHead.head R t v ↔ 0 < l) ∧
    (1 / (2 * (N : ℝ)) ≤ RealHead.head R t v ↔ 0 < l) := by
  have hb := RowBucket.of_quadKey k key hL hN hcard hc hv hl
  exact ⟨hb.fullHead_err_lt_len_div,
    hb.realHead_err_lt_len_div,
    hb.fullHead_or_uniform_iff,
    hb.realHead_or_uniform_iff_of_sq (two_pow_192_ge_two_sq hL hN)⟩

/-- Explicit `FullHead.grid_one` check for the power-of-two grid `R = 2 ^ L`. -/
lemma pow2_grid_one (L : ℕ) : Grid.q ((2 : ℝ) ^ L) 1 = 1 :=
  FullHead.grid_one L

/-! ### 7. Second-layer uniform OR and Layer-1 triple-mean flag arithmetic (`AC1/AC0, B0/B1`) -/

section UniformOR

variable {N S : ℕ} {R : ℝ} {v : Fin N → ℝ}

private lemma sum_eq_filter_card {v : Fin N → ℝ} (hv : ∀ j, v j = 0 ∨ v j = 1) :
    letI := Classical.propDecidable
    ∑ j : Fin N, v j = ((Finset.univ.filter fun j : Fin N => v j = 1).card : ℝ) := by
  classical
  calc ∑ j : Fin N, v j
      = ∑ j : Fin N, (if v j = 1 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases hv j with h0 | h1
        · simp [h0]
        · simp [h1]
    _ = ((Finset.univ.filter fun j : Fin N => v j = 1).card : ℝ) := by simp

private lemma exists_one_iff_filter_pos {v : Fin N → ℝ} :
    letI := Classical.propDecidable
    (∃ j : Fin N, v j = 1) ↔ 0 < (Finset.univ.filter fun j : Fin N => v j = 1).card := by
  classical
  rw [Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- Second-layer uniform OR (`t ≡ 0`) for `FullHead.head`: positive iff some sender holds `1`. -/
theorem uniformOR_fullHead_pos_iff
    (hRS : R ^ 192 = (S : ℝ)) (hSN : 16 * N ≤ S) (hN : 0 < N)
    (hv : ∀ j : Fin N, v j = 0 ∨ v j = 1) :
    0 < FullHead.head R (fun _ => 0) v ↔ ∃ j : Fin N, v j = 1 := by
  classical
  have hb := RowBucket.of_uniform hRS hSN hN hv (sum_eq_filter_card hv)
  rw [hb.fullHead_or_pos_iff, ← exists_one_iff_filter_pos]

/-- Second-layer uniform OR (`t ≡ 0`) for `FullHead.head` at threshold `1 / (2 * N)`. -/
theorem uniformOR_fullHead_threshold_iff
    (hRS : R ^ 192 = (S : ℝ)) (hSN : 16 * N ≤ S) (hN : 0 < N)
    (hv : ∀ j : Fin N, v j = 0 ∨ v j = 1) :
    1 / (2 * (N : ℝ)) ≤ FullHead.head R (fun _ => 0) v ↔ ∃ j : Fin N, v j = 1 := by
  classical
  have hb := RowBucket.of_uniform hRS hSN hN hv (sum_eq_filter_card hv)
  rw [hb.fullHead_or_uniform_iff, ← exists_one_iff_filter_pos]

/-- Second-layer uniform OR (`t ≡ 0`) for `RealHead.head`: positive iff some sender holds `1`. -/
theorem uniformOR_realHead_pos_iff
    (hRS : R ^ 192 = (S : ℝ)) (hSN : 16 * N ≤ S) (hN : 0 < N)
    (hv : ∀ j : Fin N, v j = 0 ∨ v j = 1) :
    0 < RealHead.head R (fun _ => 0) v ↔ ∃ j : Fin N, v j = 1 := by
  classical
  have hb := RowBucket.of_uniform hRS hSN hN hv (sum_eq_filter_card hv)
  have hsupp : ∀ j : Fin N, j ∉ (Finset.univ : Finset (Fin N)) → v j = 0 :=
    fun j hj => False.elim (hj (Finset.mem_univ j))
  rw [hb.realHead_or_pos_iff_of_support hsupp, ← exists_one_iff_filter_pos]

/-- Second-layer uniform OR (`t ≡ 0`) for `RealHead.head` at threshold `1 / (2 * N)`. -/
theorem uniformOR_realHead_threshold_iff
    (hRS : R ^ 192 = (S : ℝ)) (hSN : 16 * N ≤ S) (hN : 0 < N)
    (hv : ∀ j : Fin N, v j = 0 ∨ v j = 1) :
    1 / (2 * (N : ℝ)) ≤ RealHead.head R (fun _ => 0) v ↔ ∃ j : Fin N, v j = 1 := by
  classical
  have hb := RowBucket.of_uniform hRS hSN hN hv (sum_eq_filter_card hv)
  have hsupp : ∀ j : Fin N, j ∉ (Finset.univ : Finset (Fin N)) → v j = 0 :=
    fun j hj => False.elim (hj (Finset.mem_univ j))
  rw [hb.realHead_or_uniform_iff_of_support hsupp, ← exists_one_iff_filter_pos]

end UniformOR

section TripleFlags

/-- Count of `true` bits among a triple `(a, b, c)` in a size-3 Layer-1 bucket. -/
def tripleCount (a b c : Bool) : ℕ := a.toNat + b.toNat + c.toNat

lemma tripleCount_le_three (a b c : Bool) : tripleCount a b c ≤ 3 := by
  cases a <;> cases b <;> cases c <;> decide

lemma triple_card_eq {N : ℕ} {iA iB iC : Fin N}
    (hAB : iA ≠ iB) (hAC : iA ≠ iC) (hBC : iB ≠ iC) :
    ({iA, iB, iC} : Finset (Fin N)).card = 3 := by
  simp [hAB, hAC, hBC]

lemma triple_sum_eq {N : ℕ} {iA iB iC : Fin N} {v : Fin N → ℝ} {a b c : Bool}
    (hAB : iA ≠ iB) (hAC : iA ≠ iC) (hBC : iB ≠ iC)
    (hvA : v iA = (a.toNat : ℝ)) (hvB : v iB = (b.toNat : ℝ)) (hvC : v iC = (c.toNat : ℝ)) :
    ∑ j ∈ ({iA, iB, iC} : Finset (Fin N)), v j = (tripleCount a b c : ℝ) := by
  simp [Finset.sum_insert, hAB, hAC, hBC, hvA, hvB, hvC, tripleCount]
  ring

/-! Local `B`-row flag arithmetic from `(b, tripleCount a b c)` for arbitrary `(a, b, c)` -/

theorem flag_AC0_B0_iff (a b c : Bool) :
    (b = false ∧ tripleCount a b c = 0) ↔ (a = false ∧ c = false ∧ b = false) := by
  cases a <;> cases b <;> cases c <;> decide

theorem flag_AC0_B1_iff (a b c : Bool) :
    (b = true ∧ tripleCount a b c = 1) ↔ (a = false ∧ c = false ∧ b = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem flag_AC1_B0_iff (a b c : Bool) :
    (b = false ∧ tripleCount a b c = 2) ↔ (a = true ∧ c = true ∧ b = false) := by
  cases a <;> cases b <;> cases c <;> decide

theorem flag_AC1_B1_iff (a b c : Bool) :
    (b = true ∧ tripleCount a b c = 3) ↔ (a = true ∧ c = true ∧ b = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem flag_AC1_of_b_iff (a b c : Bool) :
    tripleCount a b c = b.toNat + 2 ↔ (a = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem flag_AC0_of_b_iff (a b c : Bool) :
    tripleCount a b c = b.toNat ↔ (a = false ∧ c = false) := by
  cases a <;> cases b <;> cases c <;> decide

theorem flag_triple_eq_iff (a b c : Bool) :
    (tripleCount a b c = 0 ∨ tripleCount a b c = 3) ↔ (a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem flag_AC_eq_ne_B_iff (a b c : Bool) :
    ((b = false ∧ tripleCount a b c = 2) ∨ (b = true ∧ tripleCount a b c = 1)) ↔
      (a = c ∧ b ≠ a) := by
  cases a <;> cases b <;> cases c <;> decide

/-! Under the `A = C` promise (`a = c`), `tripleCount a b c = 2 * a.toNat + b.toNat`
uniquely decodes both `(AC1/AC0)` and `(B0/B1)` from the single triple mean alone. -/

theorem promise_AC_eq_count {a b c : Bool} (hac : a = c) :
    tripleCount a b c = 2 * a.toNat + b.toNat := by
  subst hac
  cases a <;> cases b <;> decide

theorem promise_AC1_iff {a b c : Bool} (hac : a = c) :
    2 ≤ tripleCount a b c ↔ (a = true ∧ c = true) := by
  subst hac
  cases a <;> cases b <;> decide

theorem promise_AC0_iff {a b c : Bool} (hac : a = c) :
    tripleCount a b c ≤ 1 ↔ (a = false ∧ c = false) := by
  subst hac
  cases a <;> cases b <;> decide

theorem promise_B1_iff {a b c : Bool} (hac : a = c) :
    tripleCount a b c % 2 = 1 ↔ b = true := by
  subst hac
  cases a <;> cases b <;> decide

theorem promise_B0_iff {a b c : Bool} (hac : a = c) :
    tripleCount a b c % 2 = 0 ↔ b = false := by
  subst hac
  cases a <;> cases b <;> decide

/-! Split-channel triple-mean flags (`v_AC = (a, 0, c)` and `v_B = (0, b, 0)` on size-3 bucket). -/

theorem split_AC1_iff (a c : Bool) :
    tripleCount a false c = 2 ↔ (a = true ∧ c = true) := by
  cases a <;> cases c <;> decide

theorem split_AC0_iff (a c : Bool) :
    tripleCount a false c = 0 ↔ (a = false ∧ c = false) := by
  cases a <;> cases c <;> decide

theorem split_B1_iff (b : Bool) :
    tripleCount false b false = 1 ↔ b = true := by
  cases b <;> decide

theorem split_B0_iff (b : Bool) :
    tripleCount false b false = 0 ↔ b = false := by
  cases b <;> decide

/-! End-to-end 2-layer composition: Layer-1 size-3 bucket means decoded via `decodeThird`
into per-row binary flags, followed by Layer-2 uniform OR (`FullHead` and `RealHead`). -/

theorem twoLayer_fullHead_or_iff {N S : ℕ} {R G : ℝ}
    {A : Fin N → Finset (Fin N)} {t1 v1 : Fin N → Fin N → ℝ} {l : Fin N → ℕ}
    (hN : 0 < N)
    (h1 : ∀ i : Fin N, RowBucket N S 3 (l i) R G (A i) (t1 i) (v1 i))
    (flag : Fin N → ℕ → Bool) :
    let v2 : Fin N → ℝ := fun i => (flag i (decodeThird (FullHead.head R (t1 i) (v1 i)))).toNat
    (0 < FullHead.head R (fun _ => 0) v2 ↔ ∃ i : Fin N, flag i (l i) = true) ∧
    (1 / (2 * (N : ℝ)) ≤ FullHead.head R (fun _ => 0) v2 ↔ ∃ i : Fin N, flag i (l i) = true) := by
  intro v2
  have i0 : Fin N := ⟨0, hN⟩
  have hRS := (h1 i0).grid_eq
  have hSN := (h1 i0).grid_ge
  have hv2_eq : ∀ i : Fin N, v2 i = ((flag i (l i)).toNat : ℝ) := by
    intro i
    dsimp [v2]
    rw [(h1 i).fullHead_decodeThird]
  have hv2_bin : ∀ i : Fin N, v2 i = 0 ∨ v2 i = 1 := by
    intro i
    rw [hv2_eq i]
    cases flag i (l i) <;> simp
  have hex : (∃ i : Fin N, v2 i = 1) ↔ (∃ i : Fin N, flag i (l i) = true) := by
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · rw [hv2_eq i] at hi
      cases hf : flag i (l i) <;> simp [hf] at hi ⊢
    · rw [hv2_eq i, hi]
      simp
  exact ⟨(uniformOR_fullHead_pos_iff hRS hSN hN hv2_bin).trans hex,
    (uniformOR_fullHead_threshold_iff hRS hSN hN hv2_bin).trans hex⟩

theorem twoLayer_realHead_or_iff {N S : ℕ} {R G : ℝ}
    {A : Fin N → Finset (Fin N)} {t1 v1 : Fin N → Fin N → ℝ} {l : Fin N → ℕ}
    (hN : 0 < N)
    (h1 : ∀ i : Fin N, RowBucket N S 3 (l i) R G (A i) (t1 i) (v1 i))
    (flag : Fin N → ℕ → Bool) :
    let v2 : Fin N → ℝ := fun i => (flag i (decodeThird (RealHead.head R (t1 i) (v1 i)))).toNat
    (0 < RealHead.head R (fun _ => 0) v2 ↔ ∃ i : Fin N, flag i (l i) = true) ∧
    (1 / (2 * (N : ℝ)) ≤ RealHead.head R (fun _ => 0) v2 ↔ ∃ i : Fin N, flag i (l i) = true) := by
  intro v2
  have i0 : Fin N := ⟨0, hN⟩
  have hRS := (h1 i0).grid_eq
  have hSN := (h1 i0).grid_ge
  have hv2_eq : ∀ i : Fin N, v2 i = ((flag i (l i)).toNat : ℝ) := by
    intro i
    dsimp [v2]
    rw [(h1 i).realHead_decodeThird]
  have hv2_bin : ∀ i : Fin N, v2 i = 0 ∨ v2 i = 1 := by
    intro i
    rw [hv2_eq i]
    cases flag i (l i) <;> simp
  have hex : (∃ i : Fin N, v2 i = 1) ↔ (∃ i : Fin N, flag i (l i) = true) := by
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · rw [hv2_eq i] at hi
      cases hf : flag i (l i) <;> simp [hf] at hi ⊢
    · rw [hv2_eq i, hi]
      simp
  exact ⟨(uniformOR_realHead_pos_iff hRS hSN hN hv2_bin).trans hex,
    (uniformOR_realHead_threshold_iff hRS hSN hN hv2_bin).trans hex⟩

end TripleFlags

end Arithmetic.Bucket

#print axioms Arithmetic.Bucket.RowBucket.fullHead_eq
#print axioms Arithmetic.Bucket.RowBucket.fullHead_err_lt_len_div
#print axioms Arithmetic.Bucket.RowBucket.fullHead_err_le_two_len_div
#print axioms Arithmetic.Bucket.RowBucket.fullHead_err_le_one_eighth
#print axioms Arithmetic.Bucket.RowBucket.fullHead_or_pos_iff
#print axioms Arithmetic.Bucket.RowBucket.fullHead_or_uniform_iff
#print axioms Arithmetic.Bucket.RowBucket.fullHead_decodeThird
#print axioms Arithmetic.Bucket.RowBucket.fullHead_nearest_third
#print axioms Arithmetic.Bucket.RowBucket.fullHead_copy_threshold
#print axioms Arithmetic.Bucket.RowBucket.fullHead_copy_floor
#print axioms Arithmetic.Bucket.RowBucket.realHead_err_lt_len_div
#print axioms Arithmetic.Bucket.RowBucket.realHead_err_le_two_len_div
#print axioms Arithmetic.Bucket.RowBucket.realHead_err_le_one_eighth
#print axioms Arithmetic.Bucket.RowBucket.realHead_or_bucket_iff
#print axioms Arithmetic.Bucket.RowBucket.realHead_or_uniform_iff_of_sq
#print axioms Arithmetic.Bucket.RowBucket.realHead_or_uniform_iff_of_support
#print axioms Arithmetic.Bucket.RowBucket.realHead_decodeThird
#print axioms Arithmetic.Bucket.RowBucket.realHead_nearest_third
#print axioms Arithmetic.Bucket.RowBucket.realHead_copy_threshold
#print axioms Arithmetic.Bucket.RowBucket.realHead_copy_floor
#print axioms Arithmetic.Bucket.quadKey_bridge
#print axioms Arithmetic.Bucket.flag_AC0_B0_iff
#print axioms Arithmetic.Bucket.flag_AC0_B1_iff
#print axioms Arithmetic.Bucket.flag_AC1_B0_iff
#print axioms Arithmetic.Bucket.flag_AC1_B1_iff
#print axioms Arithmetic.Bucket.flag_AC1_of_b_iff
#print axioms Arithmetic.Bucket.flag_AC0_of_b_iff
#print axioms Arithmetic.Bucket.promise_AC_eq_count
#print axioms Arithmetic.Bucket.uniformOR_fullHead_threshold_iff
#print axioms Arithmetic.Bucket.uniformOR_realHead_threshold_iff
#print axioms Arithmetic.Bucket.twoLayer_fullHead_or_iff
#print axioms Arithmetic.Bucket.twoLayer_realHead_or_iff
