import InverseGrid
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Int.Interval

/-!
# Integer-Line Divisor Rigidity and Count-Preserving Swaps

Formalizes the integer-line lemma in Section 5 of `README.md` and its
application to count-preserving swaps (general swap lines, near receivers, far receivers,
and the count-square line decomposition), reusing `InverseGrid`, `NearMobius`, and
`MobiusDivisors`.

Unlike `InverseGrid` (which uses an upper bound `|b₀ - b₁ k| ≤ 2 U` to translate an inverse
error `|j - J(k)| ≤ λ` into a bilinear residual bound), here there is **no upper bound on
`|c₀ - k|`**, and no height bounds on `a₀, a₁, c₀`. The proof uses these three hypotheses.
1. the bilinear residual bound `|Q(k, l)| ≤ λ`, where `Q(k, l) = a₀ + a₁ k + l (c₀ - k)`;
2. the slope lower bound `|c₀ - k| ≥ 1 / 2` away from at most one exceptional integer cut
   `k = round c₀`;
3. the normalized denominator lower bound `|a₁ - l| ≥ 1`.

## Main results
1. **Uniqueness of the exceptional integer cut** (`unique_exceptional_cut`,
   `eq_round_of_abs_sub_lt_half`, `half_le_abs_sub_of_ne_round`,
   `card_exceptional_cuts_le_one`): at most one integer `k` satisfies `|c₀ - k| < 1 / 2`,
   namely `round c₀`, fixed solely by `c₀`.
2. **Coordinate uniqueness** (`unique_l_of_affine_slope`, `unique_l_of_evalQ_slope`,
   `unique_l_of_evalQ`, `unique_k_of_evalQ`): for `4 λ < 1`, each non-exceptional `k`
   determines at most one integer `l`, and each `l` with `|a₁ - l| ≥ 1` determines at most
   one integer `k`.
3. **Noncollinearity and determinant negation** (`abs_line_slope_le_two_mul_of_evalQ`,
   `noncollinear_of_small_evalQ`, `realEvalQMatrix_det_eq`,
   `hitMatrix_det_eq_zero_of_small_evalQ`): direct specializations of `InverseGrid` at
   `b₁ = 1`, `ρ = λ`, requiring `24 U B λ < 1` and no bound on `|c₀ - k|`.
4. **General integer-line disjunction** (`integer_line_hit_bound_signed`,
   `integer_line_hit_bound`, `integer_line_split_exceptional`): on `[0, U] × [0, B]` with
   `24 U B λ < 1`, either the non-exceptional hit set has size `≤ 2`, or cofactor extraction
   yields an exact integer bilinear relation `(c k + d) l = e k + f` with `c ≠ 0`, nonzero
   discriminant `D = c f - e d`, `D.natAbs ≤ U³ B³`, polynomial Cramer bounds, and
   `H.card ≤ 2 * (Nat.divisors D.natAbs).card`.
5. **Count-preserving swap specializations** (`count_swap_line_bound`,
   `count_swap_line_split_exceptional`, `near_swap_line_bound`,
   `near_exceptional_cut_unique_l`, `far_swap_line_bound`, `far_exceptional_cut_unique_l`,
   `far_swap_line_all_cuts_bound`, `card_square_hits_le_of_line_bound`): exchanging copies
   between two slots at constant sum `c_i + c_j = S` reduces directly to `Q(k, l)` with
   `c₀ = (W_i v_i - W_j v_j) / (W_i - W_j)` independent of counts, and handles the single
   exceptional integer cut via direct signed-slope uniqueness (even when weights coincide).
-/

namespace SwapLine

/-! ### 1. Integer-line bilinear form `Q(k, l)` and exceptional cut uniqueness -/

/-- Integer-line bilinear form `Q(k, l) = a₀ + a₁ k + l (c₀ - k)` from Section 5 of
`README.md`. -/
def evalQ (a₀ a₁ c₀ k l : ℝ) : ℝ :=
  a₀ + a₁ * k + l * (c₀ - k)

/-- `evalQ a₀ a₁ c₀ k l` is the `b₁ = 1` specialization of `InverseGrid.evalF`. -/
theorem evalQ_eq_evalF (a₀ a₁ c₀ k l : ℝ) :
    evalQ a₀ a₁ c₀ k l = InverseGrid.evalF a₀ a₁ c₀ 1 k l := by
  unfold evalQ InverseGrid.evalF
  ring

/-- Difference of `evalQ` in `l` for a fixed cut `k`. -/
theorem evalQ_sub_evalQ_l (a₀ a₁ c₀ k l₁ l₂ : ℝ) :
    evalQ a₀ a₁ c₀ k l₁ - evalQ a₀ a₁ c₀ k l₂ = (l₁ - l₂) * (c₀ - k) := by
  unfold evalQ
  ring

/-- Difference of `evalQ` in `k` for a fixed line parameter `l`. -/
theorem evalQ_sub_evalQ_k (a₀ a₁ c₀ k₁ k₂ l : ℝ) :
    evalQ a₀ a₁ c₀ k₁ l - evalQ a₀ a₁ c₀ k₂ l = (a₁ - l) * (k₁ - k₂) := by
  unfold evalQ
  ring

/-- Uniqueness of the exceptional integer cut: at most one integer `k` satisfies
`|c₀ - k| < 1 / 2`. -/
theorem unique_exceptional_cut {c₀ : ℝ} {k₁ k₂ : ℤ}
    (h₁ : |c₀ - (k₁ : ℝ)| < 1 / 2) (h₂ : |c₀ - (k₂ : ℝ)| < 1 / 2) :
    k₁ = k₂ := by
  have hlt : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by
    have hsplit : ((k₁ - k₂ : ℤ) : ℝ) = (c₀ - (k₂ : ℝ)) - (c₀ - (k₁ : ℝ)) := by
      push_cast; ring
    rw [hsplit]
    calc
      |(c₀ - (k₂ : ℝ)) - (c₀ - (k₁ : ℝ))|
          ≤ |c₀ - (k₂ : ℝ)| + |c₀ - (k₁ : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h₂ h₁
      _ = 1 := by norm_num
  exact sub_eq_zero.mp (NearMobius.int_eq_zero_of_abs_cast_lt_one hlt)

/-- Any integer cut `k` with `|c₀ - k| < 1 / 2` must equal the canonical integer `round c₀`. -/
theorem eq_round_of_abs_sub_lt_half {c₀ : ℝ} {k : ℤ}
    (hk : |c₀ - (k : ℝ)| < 1 / 2) :
    k = round c₀ := by
  have hlt : |((k - round c₀ : ℤ) : ℝ)| < 1 := by
    have hsplit : ((k - round c₀ : ℤ) : ℝ) = (c₀ - (round c₀ : ℝ)) - (c₀ - (k : ℝ)) := by
      push_cast; ring
    have hr : |c₀ - (round c₀ : ℝ)| ≤ 1 / 2 := abs_sub_round c₀
    rw [hsplit]
    calc
      |(c₀ - (round c₀ : ℝ)) - (c₀ - (k : ℝ))|
          ≤ |c₀ - (round c₀ : ℝ)| + |c₀ - (k : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt hr hk
      _ = 1 := by norm_num
  exact sub_eq_zero.mp (NearMobius.int_eq_zero_of_abs_cast_lt_one hlt)

/-- Every integer cut `k ≠ round c₀` satisfies the slope lower bound `1 / 2 ≤ |c₀ - k|`. -/
theorem half_le_abs_sub_of_ne_round {c₀ : ℝ} {k : ℤ} (hne : k ≠ round c₀) :
    1 / 2 ≤ |c₀ - (k : ℝ)| := by
  by_contra hlt
  push_neg at hlt
  exact hne (eq_round_of_abs_sub_lt_half hlt)

/-- Every finite set of integer cuts satisfying `|c₀ - k| < 1 / 2` has cardinality at most `1`. -/
theorem card_exceptional_cuts_le_one (c₀ : ℝ) (S : Finset ℤ)
    (hexc : ∀ k ∈ S, |c₀ - (k : ℝ)| < 1 / 2) :
    S.card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro k₁ hk₁ k₂ hk₂
  exact unique_exceptional_cut (hexc k₁ hk₁) (hexc k₂ hk₂)

/-- Every finite set of hit pairs whose cuts satisfy `|c₀ - k| < 1 / 2` projects to at most
one integer cut. -/
theorem exceptional_cut_fst_card_le_one (c₀ : ℝ) (H : Finset (ℤ × ℤ))
    (hexc : ∀ p ∈ H, |c₀ - (p.1 : ℝ)| < 1 / 2) :
    (H.image Prod.fst).card ≤ 1 := by
  refine card_exceptional_cuts_le_one c₀ (H.image Prod.fst) ?_
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
  exact hexc p hp

/-! ### 2. Coordinate uniqueness without upper bounds on `|c₀ - k|` -/

/-- General affine-slope uniqueness of an integer count `l`: if `|A + S * lᵢ| ≤ η` for two
integers `l₁, l₂` and `2 * η < |S|`, then `l₁ = l₂`. Used both for non-exceptional cuts and
for the exceptional cut (including equal-weight swaps). -/
theorem unique_l_of_affine_slope {A S η : ℝ} {l₁ l₂ : ℤ}
    (h₁ : |A + S * (l₁ : ℝ)| ≤ η) (h₂ : |A + S * (l₂ : ℝ)| ≤ η)
    (hsmall : 2 * η < |S|) :
    l₁ = l₂ := by
  have hη : 0 ≤ η := le_trans (abs_nonneg _) h₁
  have hSpos : 0 < |S| := by linarith
  have hprod : |S| * |((l₁ - l₂ : ℤ) : ℝ)| ≤ 2 * η := by
    have heq : S * ((l₁ - l₂ : ℤ) : ℝ) = (A + S * (l₁ : ℝ)) - (A + S * (l₂ : ℝ)) := by
      push_cast; ring
    rw [← abs_mul, heq]
    calc
      |(A + S * (l₁ : ℝ)) - (A + S * (l₂ : ℝ))|
          ≤ |A + S * (l₁ : ℝ)| + |A + S * (l₂ : ℝ)| := abs_sub _ _
      _ ≤ η + η := add_le_add h₁ h₂
      _ = 2 * η := by ring
  have hlt : |((l₁ - l₂ : ℤ) : ℝ)| < 1 := by
    by_contra hge
    push_neg at hge
    have h1 : |S| ≤ |S| * |((l₁ - l₂ : ℤ) : ℝ)| := by
      calc
        |S| = |S| * 1 := (mul_one |S|).symm
        _ ≤ |S| * |((l₁ - l₂ : ℤ) : ℝ)| :=
          mul_le_mul_of_nonneg_left hge (le_of_lt hSpos)
    linarith
  exact sub_eq_zero.mp (NearMobius.int_eq_zero_of_abs_cast_lt_one hlt)

/-- Uniqueness of integer `l` for a fixed cut `k` with slope lower bound `|c₀ - k| ≥ s > 0`
and `2 * λ < s`, reusing `InverseGrid.unique_j_of_evalF`. -/
theorem unique_l_of_evalQ_slope {a₀ a₁ c₀ k s lam : ℝ} {l₁ l₂ : ℤ}
    (hs : 0 < s) (hslope : s ≤ |c₀ - k|)
    (h₁ : |evalQ a₀ a₁ c₀ k (l₁ : ℝ)| ≤ lam)
    (h₂ : |evalQ a₀ a₁ c₀ k (l₂ : ℝ)| ≤ lam)
    (hsmall : 2 * lam < s) :
    l₁ = l₂ := by
  have hden_pos : 0 < |c₀ - 1 * k| := by
    rw [one_mul]; exact lt_of_lt_of_le hs hslope
  have hden : c₀ - 1 * k ≠ 0 := abs_pos.mp hden_pos
  have hlam0 : 0 ≤ lam := le_trans (abs_nonneg _) h₁
  have hlam_s : 2 * (lam / s) < 1 := by
    have : 2 * (lam / s) = (2 * lam) / s := by ring
    rw [this, div_lt_one hs]
    exact hsmall
  have hbound : lam ≤ |c₀ - 1 * k| * (lam / s) := by
    rw [one_mul]
    calc
      lam = s * (lam / s) := (mul_div_cancel₀ lam (ne_of_gt hs)).symm
      _ ≤ |c₀ - k| * (lam / s) :=
        mul_le_mul_of_nonneg_right hslope (div_nonneg hlam0 (le_of_lt hs))
  refine InverseGrid.unique_j_of_evalF (a₀ := a₀) (a₁ := a₁) (b₀ := c₀) (b₁ := 1)
    (k := k) (lam := lam / s) hden ?_ ?_ hlam_s
  · rw [← evalQ_eq_evalF]; exact le_trans h₁ hbound
  · rw [← evalQ_eq_evalF]; exact le_trans h₂ hbound

/-- Uniqueness of integer `l` for any non-exceptional cut `k` (`|c₀ - k| ≥ 1 / 2`) when
`4 * λ < 1`. -/
theorem unique_l_of_evalQ {a₀ a₁ c₀ k lam : ℝ} {l₁ l₂ : ℤ}
    (hslope : 1 / 2 ≤ |c₀ - k|)
    (h₁ : |evalQ a₀ a₁ c₀ k (l₁ : ℝ)| ≤ lam)
    (h₂ : |evalQ a₀ a₁ c₀ k (l₂ : ℝ)| ≤ lam)
    (hlam : 4 * lam < 1) :
    l₁ = l₂ :=
  unique_l_of_evalQ_slope (by norm_num : (0 : ℝ) < 1 / 2) hslope h₁ h₂ (by linarith)

/-- Uniqueness of integer cut `k` for a fixed `l` with `|a₁ - l| ≥ 1` when `2 * λ < 1`,
reusing `InverseGrid.unique_k_of_evalF`. -/
theorem unique_k_of_evalQ {a₀ a₁ c₀ l lam : ℝ} {k₁ k₂ : ℤ}
    (hZ : 1 ≤ |a₁ - l|)
    (h₁ : |evalQ a₀ a₁ c₀ (k₁ : ℝ) l| ≤ lam)
    (h₂ : |evalQ a₀ a₁ c₀ (k₂ : ℝ) l| ≤ lam)
    (hlam : 2 * lam < 1) :
    k₁ = k₂ := by
  refine InverseGrid.unique_k_of_evalF (a₀ := a₀) (a₁ := a₁) (b₀ := c₀) (b₁ := 1)
    (j := l) (Z_min := 1) (η := lam) ?_ ?_ ?_ hlam
  · simpa using hZ
  · rw [← evalQ_eq_evalF]; exact h₁
  · rw [← evalQ_eq_evalF]; exact h₂

/-! ### 3. Noncollinearity and column-replacement determinant rigidity -/

/-- Exact quadratic expansion of `Q(k, α k + β)` along a line `l = α k + β`, with leading
coefficient `-α`. -/
theorem evalQ_on_line (a₀ a₁ c₀ α β k : ℝ) :
    evalQ a₀ a₁ c₀ k (α * k + β) = (-α) * k ^ 2 + (a₁ + α * c₀ - β) * k + (a₀ + β * c₀) := by
  unfold evalQ
  ring

/-- Three-point quadratic interpolation along a line `l = α k + β` bounds `|α| ≤ 2 * λ`
(hence `≤ 3 * λ`, matching Section 5 of `README.md`), reusing
`InverseGrid.abs_quad_lead_le_two_mul`. -/
theorem abs_line_slope_le_two_mul_of_evalQ {a₀ a₁ c₀ α β lam : ℝ} {k₀ k₁ k₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hQ₀ : |evalQ a₀ a₁ c₀ (k₀ : ℝ) (α * (k₀ : ℝ) + β)| ≤ lam)
    (hQ₁ : |evalQ a₀ a₁ c₀ (k₁ : ℝ) (α * (k₁ : ℝ) + β)| ≤ lam)
    (hQ₂ : |evalQ a₀ a₁ c₀ (k₂ : ℝ) (α * (k₂ : ℝ) + β)| ≤ lam) :
    |α| ≤ 2 * lam := by
  rw [evalQ_on_line] at hQ₀ hQ₁ hQ₂
  have h := InverseGrid.abs_quad_lead_le_two_mul h01 h02 h12 hQ₀ hQ₁ hQ₂
  simpa [abs_neg] using h

/-- Section 5's `|α| ≤ 3 * λ` bound along a line `l = α k + β`. -/
theorem abs_line_slope_le_three_mul_of_evalQ {a₀ a₁ c₀ α β lam : ℝ} {k₀ k₁ k₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hQ₀ : |evalQ a₀ a₁ c₀ (k₀ : ℝ) (α * (k₀ : ℝ) + β)| ≤ lam)
    (hQ₁ : |evalQ a₀ a₁ c₀ (k₁ : ℝ) (α * (k₁ : ℝ) + β)| ≤ lam)
    (hQ₂ : |evalQ a₀ a₁ c₀ (k₂ : ℝ) (α * (k₂ : ℝ) + β)| ≤ lam) :
    |α| ≤ 3 * lam := by
  have hlam : 0 ≤ lam := le_trans (abs_nonneg _) hQ₀
  have h2 := abs_line_slope_le_two_mul_of_evalQ h01 h02 h12 hQ₀ hQ₁ hQ₂
  linarith

/-- Noncollinearity of three integer hits `(kᵢ, lᵢ)` passing `|Q(kᵢ, lᵢ)| ≤ λ` with
`|k₁ - k₀| ≤ K`, `l₀ ≠ l₁`, and `2 * K * λ < 1` (no bound on `|c₀ - k|`), reusing
`InverseGrid.noncollinear_of_small_evalF`. -/
theorem noncollinear_of_small_evalQ {a₀ a₁ c₀ K lam : ℝ}
    {k₀ l₀ k₁ l₁ k₂ l₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hl01 : l₀ ≠ l₁)
    (hK : |(k₁ : ℝ) - k₀| ≤ K)
    (hQ₀ : |evalQ a₀ a₁ c₀ (k₀ : ℝ) (l₀ : ℝ)| ≤ lam)
    (hQ₁ : |evalQ a₀ a₁ c₀ (k₁ : ℝ) (l₁ : ℝ)| ≤ lam)
    (hQ₂ : |evalQ a₀ a₁ c₀ (k₂ : ℝ) (l₂ : ℝ)| ≤ lam)
    (hsmall : 2 * K * lam < 1) :
    (k₁ - k₀) * (l₂ - l₀) ≠ (k₂ - k₀) * (l₁ - l₀) := by
  refine InverseGrid.noncollinear_of_small_evalF
    (a₀ := a₀) (a₁ := a₁) (b₀ := c₀) (b₁ := 1) (K := K) (ρ := lam)
    h01 h02 h12 hl01 hK ?_ ?_ ?_ ?_
  · rw [← evalQ_eq_evalF]; exact hQ₀
  · rw [← evalQ_eq_evalF]; exact hQ₁
  · rw [← evalQ_eq_evalF]; exact hQ₂
  · simpa using hsmall

/-- Noncollinearity on `[0, U]` under Section 5's `3 * U * λ < 1` threshold. -/
theorem noncollinear_of_small_evalQ_unitInterval {a₀ a₁ c₀ U lam : ℝ}
    {k₀ l₀ k₁ l₁ k₂ l₂ : ℤ}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hl01 : l₀ ≠ l₁)
    (hk₀0 : (0 : ℤ) ≤ k₀) (hk₀U : (k₀ : ℝ) ≤ U)
    (hk₁0 : (0 : ℤ) ≤ k₁) (hk₁U : (k₁ : ℝ) ≤ U)
    (hQ₀ : |evalQ a₀ a₁ c₀ (k₀ : ℝ) (l₀ : ℝ)| ≤ lam)
    (hQ₁ : |evalQ a₀ a₁ c₀ (k₁ : ℝ) (l₁ : ℝ)| ≤ lam)
    (hQ₂ : |evalQ a₀ a₁ c₀ (k₂ : ℝ) (l₂ : ℝ)| ≤ lam)
    (hsmall : 3 * U * lam < 1) :
    (k₁ - k₀) * (l₂ - l₀) ≠ (k₂ - k₀) * (l₁ - l₀) := by
  have hk₀0' : (0 : ℝ) ≤ k₀ := Int.cast_nonneg.mpr hk₀0
  have hk₁0' : (0 : ℝ) ≤ k₁ := Int.cast_nonneg.mpr hk₁0
  have hK : |(k₁ : ℝ) - k₀| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlam : 0 ≤ lam := le_trans (abs_nonneg _) hQ₀
  have hU : 0 ≤ U := le_trans hk₀0' hk₀U
  exact noncollinear_of_small_evalQ h01 h02 h12 hl01 hK hQ₀ hQ₁ hQ₂ (by nlinarith)

/-- Replacing the last column `k * l` of `[1, k, l, k * l]` by `Q(k, l)` negates the
determinant, reusing `InverseGrid.realEvalMatrix_det_eq`. -/
theorem realEvalQMatrix_det_eq (a₀ a₁ c₀ : ℝ) (k l : Fin 4 → ℝ) :
    (InverseGrid.realEvalMatrix a₀ a₁ c₀ 1 k l).det =
      -(NearMobius.realHitMatrix k l).det := by
  rw [InverseGrid.realEvalMatrix_det_eq]
  ring

/-- Leibniz bound: `|det [1, k, l, k * l]| ≤ 24 * U * B * λ` whenever `|k r| ≤ U`,
`|l r| ≤ B`, and `|Q(k r, l r)| ≤ λ`, with no bound on `|c₀ - k|`. -/
theorem abs_realHitMatrix_det_le_of_evalQ {a₀ a₁ c₀ U B lam : ℝ} (k l : Fin 4 → ℝ)
    (hk : ∀ r : Fin 4, |k r| ≤ U)
    (hl : ∀ r : Fin 4, |l r| ≤ B)
    (hQ : ∀ r : Fin 4, |evalQ a₀ a₁ c₀ (k r) (l r)| ≤ lam) :
    |(NearMobius.realHitMatrix k l).det| ≤ 24 * U * B * lam := by
  have h := InverseGrid.abs_mul_realHitMatrix_det_le
    (a₀ := a₀) (a₁ := a₁) (b₀ := c₀) (b₁ := 1) (U := U) (B := B) (ρ := lam)
    k l hk hl (fun r => by rw [← evalQ_eq_evalF]; exact hQ r)
  simpa using h

/-- Integer determinant vanishing for four hits `(k r, l r)` under `24 * U * B * λ < 1`
(no bound on `|c₀ - k|`), reusing `InverseGrid.hitMatrix_det_eq_zero_of_small_evalF`. -/
theorem hitMatrix_det_eq_zero_of_small_evalQ {a₀ a₁ c₀ U B lam : ℝ}
    (k l : Fin 4 → ℤ)
    (hk : ∀ r : Fin 4, |(k r : ℝ)| ≤ U)
    (hl : ∀ r : Fin 4, |(l r : ℝ)| ≤ B)
    (hQ : ∀ r : Fin 4, |evalQ a₀ a₁ c₀ (k r : ℝ) (l r : ℝ)| ≤ lam)
    (hsmall : 24 * U * B * lam < 1) :
    (MobiusDivisors.hitMatrix k l).det = 0 := by
  refine InverseGrid.hitMatrix_det_eq_zero_of_small_evalF
    (a₀ := a₀) (a₁ := a₁) (b₀ := c₀) (b₁ := 1) (U := U) (B := B) (ρ := lam)
    k l hk hl ?_ ?_
  · intro r; rw [← evalQ_eq_evalF]; exact hQ r
  · simpa using hsmall

/-! ### 4. General integer-line disjunction and divisor certificates -/

/-- Helper: extracting three pairwise distinct elements from any `Finset` of cardinality `≥ 3`. -/
private lemma exists_three_distinct_of_card_ge_three {α : Type*} [DecidableEq α]
    {S : Finset α} (hcard : 3 ≤ S.card) :
    ∃ x₀ ∈ S, ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ := by
  have hpos0 : 0 < S.card := by omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos0
  have hcard1 : (S.erase x₀).card = S.card - 1 := Finset.card_erase_of_mem hx₀
  have hpos1 : 0 < (S.erase x₀).card := by omega
  obtain ⟨x₁, hx₁'⟩ := Finset.card_pos.mp hpos1
  have ⟨hx₁₀, hx₁⟩ := Finset.mem_erase.mp hx₁'
  have hcard2 : ((S.erase x₀).erase x₁).card = (S.erase x₀).card - 1 :=
    Finset.card_erase_of_mem hx₁'
  have hpos2 : 0 < ((S.erase x₀).erase x₁).card := by omega
  obtain ⟨x₂, hx₂''⟩ := Finset.card_pos.mp hpos2
  have ⟨hx₂₁, hx₂'⟩ := Finset.mem_erase.mp hx₂''
  have ⟨hx₂₀, hx₂⟩ := Finset.mem_erase.mp hx₂'
  exact ⟨x₀, hx₀, x₁, hx₁, x₂, hx₂, hx₁₀.symm, hx₂₀.symm, hx₂₁.symm⟩

/-- Polynomial magnitude bound `≤ 64 U³ B³` on the Cramer discriminant when `|kᵢ| ≤ U`
and `|lᵢ| ≤ B` (signed box). -/
theorem abs_discriminant_le_signed {k₀ k₁ k₂ l₀ l₁ l₂ : ℤ} {U B : ℝ}
    (hk₀ : |(k₀ : ℝ)| ≤ U) (hk₁ : |(k₁ : ℝ)| ≤ U) (hk₂ : |(k₂ : ℝ)| ≤ U)
    (hl₀ : |(l₀ : ℝ)| ≤ B) (hl₁ : |(l₁ : ℝ)| ≤ B) (hl₂ : |(l₂ : ℝ)| ≤ B) :
    ((((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
      (l₁ - l₀) * (l₂ - l₀) * (l₂ - l₁)).natAbs : ℕ) : ℝ) ≤ 64 * U ^ 3 * B ^ 3 := by
  have hU : 0 ≤ U := le_trans (abs_nonneg _) hk₀
  have hB : 0 ≤ B := le_trans (abs_nonneg _) hl₀
  have dk10 : |(k₁ : ℝ) - k₀| ≤ 2 * U :=
    le_trans (abs_sub _ _) (by linarith)
  have dk20 : |(k₂ : ℝ) - k₀| ≤ 2 * U :=
    le_trans (abs_sub _ _) (by linarith)
  have dk21 : |(k₂ : ℝ) - k₁| ≤ 2 * U :=
    le_trans (abs_sub _ _) (by linarith)
  have dl10 : |(l₁ : ℝ) - l₀| ≤ 2 * B :=
    le_trans (abs_sub _ _) (by linarith)
  have dl20 : |(l₂ : ℝ) - l₀| ≤ 2 * B :=
    le_trans (abs_sub _ _) (by linarith)
  have dl21 : |(l₂ : ℝ) - l₁| ≤ 2 * B :=
    le_trans (abs_sub _ _) (by linarith)
  have hcast :
      ((((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
        (l₁ - l₀) * (l₂ - l₀) * (l₂ - l₁)).natAbs : ℕ) : ℝ) =
      |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| *
        |(l₁ : ℝ) - l₀| * |(l₂ : ℝ) - l₀| * |(l₂ : ℝ) - l₁| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    push_cast
    simp only [abs_mul]
  rw [hcast]
  have hkprod : |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| ≤ 8 * U ^ 3 := by
    have h12 : |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| ≤ (2 * U) * (2 * U) :=
      mul_le_mul dk10 dk20 (abs_nonneg _) (by linarith)
    calc
      |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|
          ≤ ((2 * U) * (2 * U)) * (2 * U) :=
            mul_le_mul h12 dk21 (abs_nonneg _) (by positivity)
      _ = 8 * U ^ 3 := by ring
  have hlprod : |(l₁ : ℝ) - l₀| * |(l₂ : ℝ) - l₀| * |(l₂ : ℝ) - l₁| ≤ 8 * B ^ 3 := by
    have h12 : |(l₁ : ℝ) - l₀| * |(l₂ : ℝ) - l₀| ≤ (2 * B) * (2 * B) :=
      mul_le_mul dl10 dl20 (abs_nonneg _) (by linarith)
    calc
      |(l₁ : ℝ) - l₀| * |(l₂ : ℝ) - l₀| * |(l₂ : ℝ) - l₁|
          ≤ ((2 * B) * (2 * B)) * (2 * B) :=
            mul_le_mul h12 dl21 (abs_nonneg _) (by positivity)
      _ = 8 * B ^ 3 := by ring
  calc
    |(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁| *
        |(l₁ : ℝ) - l₀| * |(l₂ : ℝ) - l₀| * |(l₂ : ℝ) - l₁|
        = (|(k₁ : ℝ) - k₀| * |(k₂ : ℝ) - k₀| * |(k₂ : ℝ) - k₁|) *
          (|(l₁ : ℝ) - l₀| * |(l₂ : ℝ) - l₀| * |(l₂ : ℝ) - l₁|) := by ring
    _ ≤ (8 * U ^ 3) * (8 * B ^ 3) :=
        mul_le_mul hkprod hlprod (by positivity) (by positivity)
    _ = 64 * U ^ 3 * B ^ 3 := by ring

/-- Divisor bound for a set `S : Finset ℤ` of cuts with associated integer counts `l : ℤ → ℤ`
satisfying `|Q(k, l k)| ≤ λ` and `24 * U * B * λ < 1` (no bound on `|c₀ - k|`), given three
anchor hits with pairwise distinct `k` and pairwise distinct `l`. -/
theorem card_le_two_mul_divisors_of_evalQ
    {a₀ a₁ c₀ U B lam : ℝ}
    (S : Finset ℤ) (l : ℤ → ℤ)
    (hB : 1 ≤ B)
    (hk : ∀ k ∈ S, |(k : ℝ)| ≤ U)
    (hl : ∀ k ∈ S, |(l k : ℝ)| ≤ B)
    (hQ : ∀ k ∈ S, |evalQ a₀ a₁ c₀ (k : ℝ) (l k : ℝ)| ≤ lam)
    (hsmall : 24 * U * B * lam < 1)
    {k₀ k₁ k₂ : ℤ} (h0 : k₀ ∈ S) (h1 : k₁ ∈ S) (h2 : k₂ ∈ S)
    (hk01 : k₀ ≠ k₁) (hk02 : k₀ ≠ k₂) (hk12 : k₁ ≠ k₂)
    (hl01 : l k₀ ≠ l k₁) (hl02 : l k₀ ≠ l k₂) (hl12 : l k₁ ≠ l k₂) :
    S.card ≤ 2 * (Nat.divisors
      ((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
        (l k₁ - l k₀) * (l k₂ - l k₀) * (l k₂ - l k₁)).natAbs).card := by
  have hU : 0 ≤ U := le_trans (abs_nonneg _) (hk k₀ h0)
  have hlam : 0 ≤ lam := le_trans (abs_nonneg _) (hQ k₀ h0)
  have hK : |(k₁ : ℝ) - k₀| ≤ 2 * U :=
    le_trans (abs_sub _ _) (by linarith [hk k₁ h1, hk k₀ h0])
  have h4Ulam : 2 * (2 * U) * lam < 1 := by
    have hUl : 0 ≤ U * lam := mul_nonneg hU hlam
    have h1 : 4 * U * lam ≤ 24 * U * B * lam := by nlinarith
    linarith
  have hnc : (k₁ - k₀) * (l k₂ - l k₀) ≠ (k₂ - k₀) * (l k₁ - l k₀) :=
    noncollinear_of_small_evalQ hk01 hk02 hk12 hl01 hK
      (hQ k₀ h0) (hQ k₁ h1) (hQ k₂ h2) h4Ulam
  refine MobiusDivisors.card_le_two_mul_divisors_of_det_zero S l
    hk01 hk02 hk12 hl01 hl02 hl12 hnc ?_
  intro k hkS
  rw [MobiusDivisors.hitMatrix4_eq_hitMatrix]
  refine hitMatrix_det_eq_zero_of_small_evalQ (a₀ := a₀) (a₁ := a₁) (c₀ := c₀)
    (U := U) (B := B) (lam := lam) ![k₀, k₁, k₂, k] ![l k₀, l k₁, l k₂, l k] ?_ ?_ ?_ hsmall
  · intro r; fin_cases r <;> simp [hk k₀ h0, hk k₁ h1, hk k₂ h2, hk k hkS]
  · intro r; fin_cases r <;> simp [hl k₀ h0, hl k₁ h1, hl k₂ h2, hl k hkS]
  · intro r; fin_cases r <;> simp [hQ k₀ h0, hQ k₁ h1, hQ k₂ h2, hQ k hkS]

/-- **General integer-line lemma (signed box `[-U, U] × [-B, B]`)**:
With **no upper bound on `|c₀ - k|`** and **no height bounds on `a₀, a₁, c₀`**, for any finite
set `H : Finset (ℤ × ℤ)` of hits `(k, l)` satisfying `|k| ≤ U`, `|l| ≤ B`, `|c₀ - k| ≥ 1 / 2`,
`|a₁ - l| ≥ 1`, `|Q(k, l)| ≤ λ`, `1 ≤ U`, `1 ≤ B`, `0 ≤ λ`, and `24 U B λ < 1`:
1. Each `k` determines at most one `l`.
2. Each `l` determines at most one `k`.
3. No three distinct hits in `H` are collinear.
4. Either `H.card ≤ 2`, or there exist integer cofactor coefficients `(c, d, e, f)` of
   polynomial height with `c ≠ 0`, `D = c f - e d ≠ 0`, `D.natAbs ≤ 64 U³ B³`,
   `(c k + d) l = e k + f` for all `(k, l) ∈ H`, and
   `H.card ≤ 2 * (Nat.divisors D.natAbs).card`. -/
theorem integer_line_hit_bound_signed
    {a₀ a₁ c₀ U B lam : ℝ}
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hlam : 0 ≤ lam)
    (H : Finset (ℤ × ℤ))
    (hk : ∀ p ∈ H, |(p.1 : ℝ)| ≤ U)
    (hl : ∀ p ∈ H, |(p.2 : ℝ)| ≤ B)
    (hslope : ∀ p ∈ H, 1 / 2 ≤ |c₀ - (p.1 : ℝ)|)
    (hZ : ∀ p ∈ H, 1 ≤ |a₁ - (p.2 : ℝ)|)
    (hQ : ∀ p ∈ H, |evalQ a₀ a₁ c₀ (p.1 : ℝ) (p.2 : ℝ)| ≤ lam)
    (hsmall : 24 * U * B * lam < 1) :
    (∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H, ∀ q ∈ H, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H, ∀ p₁ ∈ H, ∀ p₂ ∈ H,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H.card ≤ 2 ∨
      ∃ c d e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d ≠ 0 ∧
        ((c * f - e * d).natAbs : ℝ) ≤ 64 * U ^ 3 * B ^ 3 ∧
        |(c : ℝ)| ≤ 6 * U * B ∧
        |(d : ℝ)| ≤ 6 * U ^ 2 * B ∧
        |(e : ℝ)| ≤ 6 * U * B ^ 2 ∧
        |(f : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 ∧
        (∀ p ∈ H, (c * p.1 + d) * p.2 = e * p.1 + f) ∧
        H.card ≤ 2 * (Nat.divisors (c * f - e * d).natAbs).card) := by
  have hUB : 1 ≤ U * B := by nlinarith
  have h4lam : 4 * lam < 1 := by nlinarith
  have h2lam : 2 * lam < 1 := by linarith
  have h4Ulam : 2 * (2 * U) * lam < 1 := by nlinarith
  have hinj_fst : ∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 → p = q := by
    intro p hp q hq hk_eq
    have hl_eq : p.2 = q.2 := by
      have hQp := hQ p hp
      have hQq := hQ q hq
      rw [← hk_eq] at hQq
      exact unique_l_of_evalQ (hslope p hp) hQp hQq h4lam
    exact Prod.ext hk_eq hl_eq
  have hinj_snd : ∀ p ∈ H, ∀ q ∈ H, p.2 = q.2 → p = q := by
    intro p hp q hq hl_eq
    have hk_eq : p.1 = q.1 := by
      have hQp := hQ p hp
      have hQq := hQ q hq
      rw [← hl_eq] at hQq
      exact unique_k_of_evalQ (hZ p hp) hQp hQq h2lam
    exact Prod.ext hk_eq hl_eq
  have hnoncol : ∀ p₀ ∈ H, ∀ p₁ ∈ H, ∀ p₂ ∈ H,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2) := by
    intro p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
    have hk01 : p₀.1 ≠ p₁.1 := fun h => h01 (hinj_fst p₀ hp₀ p₁ hp₁ h)
    have hk02 : p₀.1 ≠ p₂.1 := fun h => h02 (hinj_fst p₀ hp₀ p₂ hp₂ h)
    have hk12 : p₁.1 ≠ p₂.1 := fun h => h12 (hinj_fst p₁ hp₁ p₂ hp₂ h)
    have hl01 : p₀.2 ≠ p₁.2 := fun h => h01 (hinj_snd p₀ hp₀ p₁ hp₁ h)
    have hK : |(p₁.1 : ℝ) - p₀.1| ≤ 2 * U :=
      le_trans (abs_sub _ _) (by linarith [hk p₁ hp₁, hk p₀ hp₀])
    exact noncollinear_of_small_evalQ hk01 hk02 hk12 hl01 hK
      (hQ p₀ hp₀) (hQ p₁ hp₁) (hQ p₂ hp₂) h4Ulam
  refine ⟨hinj_fst, hinj_snd, hnoncol, ?_⟩
  by_cases hcard : H.card ≤ 2
  · exact Or.inl hcard
  · right
    classical
    have hge3 : 3 ≤ H.card := by omega
    let S : Finset ℤ := H.image Prod.fst
    have hcardS : S.card = H.card :=
      Finset.card_image_of_injOn (fun p hp q hq h => hinj_fst p hp q hq h)
    let lFn : ℤ → ℤ := fun k =>
      if h : ∃ l, (k, l) ∈ H then Classical.choose h else 0
    have hmem_pair : ∀ k ∈ S, (k, lFn k) ∈ H := by
      intro k hkS
      rcases Finset.mem_image.mp hkS with ⟨p, hpH, rfl⟩
      have hex : ∃ l, (p.1, l) ∈ H := ⟨p.2, hpH⟩
      have hspec : (p.1, Classical.choose hex) ∈ H := Classical.choose_spec hex
      simpa [lFn, hex] using hspec
    have hlFn_eq : ∀ p ∈ H, lFn p.1 = p.2 := by
      intro p hpH
      have hkS : p.1 ∈ S := Finset.mem_image_of_mem Prod.fst hpH
      have hmem := hmem_pair p.1 hkS
      have hpeq := hinj_fst (p.1, lFn p.1) hmem p hpH rfl
      exact congrArg Prod.snd hpeq
    obtain ⟨k₀, hk₀S, k₁, hk₁S, k₂, hk₂S, hk01, hk02, hk12⟩ :=
      exists_three_distinct_of_card_ge_three (by omega : 3 ≤ S.card)
    have hp₀ : (k₀, lFn k₀) ∈ H := hmem_pair k₀ hk₀S
    have hp₁ : (k₁, lFn k₁) ∈ H := hmem_pair k₁ hk₁S
    have hp₂ : (k₂, lFn k₂) ∈ H := hmem_pair k₂ hk₂S
    have hl01 : lFn k₀ ≠ lFn k₁ := fun h => hk01 (congrArg Prod.fst (hinj_snd _ hp₀ _ hp₁ h))
    have hl02 : lFn k₀ ≠ lFn k₂ := fun h => hk02 (congrArg Prod.fst (hinj_snd _ hp₀ _ hp₂ h))
    have hl12 : lFn k₁ ≠ lFn k₂ := fun h => hk12 (congrArg Prod.fst (hinj_snd _ hp₁ _ hp₂ h))
    have hnc : (k₁ - k₀) * (lFn k₂ - lFn k₀) ≠ (k₂ - k₀) * (lFn k₁ - lFn k₀) :=
      hnoncol _ hp₀ _ hp₁ _ hp₂
        (fun h => hk01 (congrArg Prod.fst h))
        (fun h => hk02 (congrArg Prod.fst h))
        (fun h => hk12 (congrArg Prod.fst h))
    have hdivS : S.card ≤ 2 * (Nat.divisors
        ((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
          (lFn k₁ - lFn k₀) * (lFn k₂ - lFn k₀) * (lFn k₂ - lFn k₁)).natAbs).card :=
      card_le_two_mul_divisors_of_evalQ (a₀ := a₀) (a₁ := a₁) (c₀ := c₀)
        S lFn hB
        (fun k hkS => hk _ (hmem_pair k hkS))
        (fun k hkS => hl _ (hmem_pair k hkS))
        (fun k hkS => hQ _ (hmem_pair k hkS))
        hsmall hk₀S hk₁S hk₂S hk01 hk02 hk12 hl01 hl02 hl12
    have hdet : ∀ k ∈ S,
        (MobiusDivisors.hitMatrix4 k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂) k (lFn k)).det = 0 := by
      intro k hkS
      rw [MobiusDivisors.hitMatrix4_eq_hitMatrix]
      refine hitMatrix_det_eq_zero_of_small_evalQ (a₀ := a₀) (a₁ := a₁) (c₀ := c₀)
        (U := U) (B := B) (lam := lam)
        ![k₀, k₁, k₂, k] ![lFn k₀, lFn k₁, lFn k₂, lFn k] ?_ ?_ ?_ hsmall
      · intro r; fin_cases r <;> simp [hk _ hp₀, hk _ hp₁, hk _ hp₂, hk _ (hmem_pair k hkS)]
      · intro r; fin_cases r <;> simp [hl _ hp₀, hl _ hp₁, hl _ hp₂, hl _ (hmem_pair k hkS)]
      · intro r; fin_cases r <;> simp [hQ _ hp₀, hQ _ hp₁, hQ _ hp₂, hQ _ (hmem_pair k hkS)]
    have hcoeffs := InverseGrid.abs_cramer_coeffs_le
      (hk _ hp₀) (hk _ hp₁) (hk _ hp₂)
      (hl _ hp₀) (hl _ hp₁) (hl _ hp₂)
    refine ⟨MobiusDivisors.cramerGamma k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂),
      MobiusDivisors.cramerDelta k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂),
      MobiusDivisors.cramerAlpha k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂),
      MobiusDivisors.cramerBeta k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂),
      ?_, ?_, ?_, hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2.1, hcoeffs.2.2.2, ?_, ?_⟩
    · rw [MobiusDivisors.cramerGamma_eq]; exact sub_ne_zero.mpr hnc
    · exact MobiusDivisors.cramer_discriminant_ne_zero hk01 hk02 hk12 hl01 hl02 hl12
    · rw [MobiusDivisors.cramer_discriminant_eq, Int.natAbs_neg]
      exact abs_discriminant_le_signed
        (hk _ hp₀) (hk _ hp₁) (hk _ hp₂)
        (hl _ hp₀) (hl _ hp₁) (hl _ hp₂)
    · intro p hpH
      have hkS : p.1 ∈ S := Finset.mem_image_of_mem Prod.fst hpH
      rw [← hlFn_eq p hpH]
      exact (MobiusDivisors.hitMatrix4_det_eq_zero_iff
        k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂) p.1 (lFn p.1)).mp (hdet p.1 hkS)
    · rw [MobiusDivisors.cramer_discriminant_eq, Int.natAbs_neg, ← hcardS]
      exact hdivS

/-- **General integer-line lemma on `[0, U] × [0, B]`** (sharper `D.natAbs ≤ U³ B³`
discriminant bound matching Section 5 of `README.md`). -/
theorem integer_line_hit_bound
    {a₀ a₁ c₀ U B lam : ℝ}
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hlam : 0 ≤ lam)
    (H : Finset (ℤ × ℤ))
    (hk0 : ∀ p ∈ H, (0 : ℤ) ≤ p.1)
    (hkU : ∀ p ∈ H, (p.1 : ℝ) ≤ U)
    (hl0 : ∀ p ∈ H, (0 : ℤ) ≤ p.2)
    (hlB : ∀ p ∈ H, (p.2 : ℝ) ≤ B)
    (hslope : ∀ p ∈ H, 1 / 2 ≤ |c₀ - (p.1 : ℝ)|)
    (hZ : ∀ p ∈ H, 1 ≤ |a₁ - (p.2 : ℝ)|)
    (hQ : ∀ p ∈ H, |evalQ a₀ a₁ c₀ (p.1 : ℝ) (p.2 : ℝ)| ≤ lam)
    (hsmall : 24 * U * B * lam < 1) :
    (∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H, ∀ q ∈ H, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H, ∀ p₁ ∈ H, ∀ p₂ ∈ H,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H.card ≤ 2 ∨
      ∃ c d e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d ≠ 0 ∧
        ((c * f - e * d).natAbs : ℝ) ≤ U ^ 3 * B ^ 3 ∧
        |(c : ℝ)| ≤ 6 * U * B ∧
        |(d : ℝ)| ≤ 6 * U ^ 2 * B ∧
        |(e : ℝ)| ≤ 6 * U * B ^ 2 ∧
        |(f : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 ∧
        (∀ p ∈ H, (c * p.1 + d) * p.2 = e * p.1 + f) ∧
        H.card ≤ 2 * (Nat.divisors (c * f - e * d).natAbs).card) := by
  have hk_abs : ∀ p ∈ H, |(p.1 : ℝ)| ≤ U := fun p hp => by
    have hp0 : (0 : ℝ) ≤ (p.1 : ℝ) := Int.cast_nonneg.mpr (hk0 p hp)
    exact abs_le.mpr ⟨by linarith, hkU p hp⟩
  have hl_abs : ∀ p ∈ H, |(p.2 : ℝ)| ≤ B := fun p hp => by
    have hp0 : (0 : ℝ) ≤ (p.2 : ℝ) := Int.cast_nonneg.mpr (hl0 p hp)
    exact abs_le.mpr ⟨by linarith, hlB p hp⟩
  have hbase := integer_line_hit_bound_signed hU hB hlam H hk_abs hl_abs hslope hZ hQ hsmall
  rcases hbase with ⟨hinj_fst, hinj_snd, hnoncol, _⟩
  refine ⟨hinj_fst, hinj_snd, hnoncol, ?_⟩
  by_cases hcard : H.card ≤ 2
  · exact Or.inl hcard
  · right
    classical
    have hge3 : 3 ≤ H.card := by omega
    let S : Finset ℤ := H.image Prod.fst
    have hcardS : S.card = H.card :=
      Finset.card_image_of_injOn (fun p hp q hq h => hinj_fst p hp q hq h)
    let lFn : ℤ → ℤ := fun k =>
      if h : ∃ l, (k, l) ∈ H then Classical.choose h else 0
    have hmem_pair : ∀ k ∈ S, (k, lFn k) ∈ H := by
      intro k hkS
      rcases Finset.mem_image.mp hkS with ⟨p, hpH, rfl⟩
      have hex : ∃ l, (p.1, l) ∈ H := ⟨p.2, hpH⟩
      have hspec : (p.1, Classical.choose hex) ∈ H := Classical.choose_spec hex
      simpa [lFn, hex] using hspec
    have hlFn_eq : ∀ p ∈ H, lFn p.1 = p.2 := by
      intro p hpH
      have hkS : p.1 ∈ S := Finset.mem_image_of_mem Prod.fst hpH
      have hmem := hmem_pair p.1 hkS
      have hpeq := hinj_fst (p.1, lFn p.1) hmem p hpH rfl
      exact congrArg Prod.snd hpeq
    obtain ⟨k₀, hk₀S, k₁, hk₁S, k₂, hk₂S, hk01, hk02, hk12⟩ :=
      exists_three_distinct_of_card_ge_three (by omega : 3 ≤ S.card)
    have hp₀ : (k₀, lFn k₀) ∈ H := hmem_pair k₀ hk₀S
    have hp₁ : (k₁, lFn k₁) ∈ H := hmem_pair k₁ hk₁S
    have hp₂ : (k₂, lFn k₂) ∈ H := hmem_pair k₂ hk₂S
    have hl01 : lFn k₀ ≠ lFn k₁ := fun h => hk01 (congrArg Prod.fst (hinj_snd _ hp₀ _ hp₁ h))
    have hl02 : lFn k₀ ≠ lFn k₂ := fun h => hk02 (congrArg Prod.fst (hinj_snd _ hp₀ _ hp₂ h))
    have hl12 : lFn k₁ ≠ lFn k₂ := fun h => hk12 (congrArg Prod.fst (hinj_snd _ hp₁ _ hp₂ h))
    have hnc : (k₁ - k₀) * (lFn k₂ - lFn k₀) ≠ (k₂ - k₀) * (lFn k₁ - lFn k₀) :=
      hnoncol _ hp₀ _ hp₁ _ hp₂
        (fun h => hk01 (congrArg Prod.fst h))
        (fun h => hk02 (congrArg Prod.fst h))
        (fun h => hk12 (congrArg Prod.fst h))
    have hdivS : S.card ≤ 2 * (Nat.divisors
        ((k₁ - k₀) * (k₂ - k₀) * (k₂ - k₁) *
          (lFn k₁ - lFn k₀) * (lFn k₂ - lFn k₀) * (lFn k₂ - lFn k₁)).natAbs).card :=
      card_le_two_mul_divisors_of_evalQ (a₀ := a₀) (a₁ := a₁) (c₀ := c₀)
        S lFn hB
        (fun k hkS => hk_abs _ (hmem_pair k hkS))
        (fun k hkS => hl_abs _ (hmem_pair k hkS))
        (fun k hkS => hQ _ (hmem_pair k hkS))
        hsmall hk₀S hk₁S hk₂S hk01 hk02 hk12 hl01 hl02 hl12
    have hdet : ∀ k ∈ S,
        (MobiusDivisors.hitMatrix4 k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂) k (lFn k)).det = 0 := by
      intro k hkS
      rw [MobiusDivisors.hitMatrix4_eq_hitMatrix]
      refine hitMatrix_det_eq_zero_of_small_evalQ (a₀ := a₀) (a₁ := a₁) (c₀ := c₀)
        (U := U) (B := B) (lam := lam)
        ![k₀, k₁, k₂, k] ![lFn k₀, lFn k₁, lFn k₂, lFn k] ?_ ?_ ?_ hsmall
      · intro r; fin_cases r <;> simp [hk_abs _ hp₀, hk_abs _ hp₁, hk_abs _ hp₂, hk_abs _ (hmem_pair k hkS)]
      · intro r; fin_cases r <;> simp [hl_abs _ hp₀, hl_abs _ hp₁, hl_abs _ hp₂, hl_abs _ (hmem_pair k hkS)]
      · intro r; fin_cases r <;> simp [hQ _ hp₀, hQ _ hp₁, hQ _ hp₂, hQ _ (hmem_pair k hkS)]
    have hcoeffs := InverseGrid.abs_cramer_coeffs_le
      (hk_abs _ hp₀) (hk_abs _ hp₁) (hk_abs _ hp₂)
      (hl_abs _ hp₀) (hl_abs _ hp₁) (hl_abs _ hp₂)
    refine ⟨MobiusDivisors.cramerGamma k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂),
      MobiusDivisors.cramerDelta k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂),
      MobiusDivisors.cramerAlpha k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂),
      MobiusDivisors.cramerBeta k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂),
      ?_, ?_, ?_, hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2.1, hcoeffs.2.2.2, ?_, ?_⟩
    · rw [MobiusDivisors.cramerGamma_eq]; exact sub_ne_zero.mpr hnc
    · exact MobiusDivisors.cramer_discriminant_ne_zero hk01 hk02 hk12 hl01 hl02 hl12
    · rw [MobiusDivisors.cramer_discriminant_eq, Int.natAbs_neg]
      exact InverseGrid.abs_discriminant_le_cube
        (hk0 _ hp₀) (hkU _ hp₀) (hk0 _ hp₁) (hkU _ hp₁) (hk0 _ hp₂) (hkU _ hp₂)
        (hl0 _ hp₀) (hlB _ hp₀) (hl0 _ hp₁) (hlB _ hp₁) (hl0 _ hp₂) (hlB _ hp₂)
    · intro p hpH
      have hkS : p.1 ∈ S := Finset.mem_image_of_mem Prod.fst hpH
      rw [← hlFn_eq p hpH]
      exact (MobiusDivisors.hitMatrix4_det_eq_zero_iff
        k₀ (lFn k₀) k₁ (lFn k₁) k₂ (lFn k₂) p.1 (lFn p.1)).mp (hdet p.1 hkS)
    · rw [MobiusDivisors.cramer_discriminant_eq, Int.natAbs_neg, ← hcardS]
      exact hdivS

/-- **Full integer-line split at the canonical exceptional cut `k_exc = round c₀`**:
Without assuming `|c₀ - k| ≥ 1 / 2` on `H`, splitting `H` into
`H_reg = H.filter (fun p => p.1 ≠ round c₀)` and `H_exc = H.filter (fun p => p.1 = round c₀)`
partitions `H` into:
- `H_exc`, all lying on the single fixed integer cut `round c₀` (which depends only on `c₀`),
- `H_reg`, on which `|c₀ - k| ≥ 1 / 2` holds automatically, yielding coordinate uniqueness,
  noncollinearity, and the `≤ 2` or bounded nonzero divisor certificate disjunction. -/
theorem integer_line_split_exceptional
    {a₀ a₁ c₀ U B lam : ℝ}
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hlam : 0 ≤ lam)
    (H : Finset (ℤ × ℤ))
    (hk0 : ∀ p ∈ H, (0 : ℤ) ≤ p.1)
    (hkU : ∀ p ∈ H, (p.1 : ℝ) ≤ U)
    (hl0 : ∀ p ∈ H, (0 : ℤ) ≤ p.2)
    (hlB : ∀ p ∈ H, (p.2 : ℝ) ≤ B)
    (hZ : ∀ p ∈ H, 1 ≤ |a₁ - (p.2 : ℝ)|)
    (hQ : ∀ p ∈ H, |evalQ a₀ a₁ c₀ (p.1 : ℝ) (p.2 : ℝ)| ≤ lam)
    (hsmall : 24 * U * B * lam < 1) :
    let H_reg := H.filter (fun p => p.1 ≠ round c₀)
    let H_exc := H.filter (fun p => p.1 = round c₀)
    H.card = H_reg.card + H_exc.card ∧
    (∀ p ∈ H_exc, p.1 = round c₀) ∧
    (∀ p ∈ H_reg, ∀ q ∈ H_reg, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H_reg, ∀ q ∈ H_reg, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H_reg, ∀ p₁ ∈ H_reg, ∀ p₂ ∈ H_reg,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H_reg.card ≤ 2 ∨
      ∃ c d e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d ≠ 0 ∧
        ((c * f - e * d).natAbs : ℝ) ≤ U ^ 3 * B ^ 3 ∧
        |(c : ℝ)| ≤ 6 * U * B ∧
        |(d : ℝ)| ≤ 6 * U ^ 2 * B ∧
        |(e : ℝ)| ≤ 6 * U * B ^ 2 ∧
        |(f : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 ∧
        (∀ p ∈ H_reg, (c * p.1 + d) * p.2 = e * p.1 + f) ∧
        H_reg.card ≤ 2 * (Nat.divisors (c * f - e * d).natAbs).card) := by
  intro H_reg H_exc
  have hpart : H.card = H_reg.card + H_exc.card := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := H) (p := fun p : ℤ × ℤ => p.1 = round c₀)
    simpa [H_reg, H_exc, add_comm] using h.symm
  have hexc : ∀ p ∈ H_exc, p.1 = round c₀ := fun p hp => (Finset.mem_filter.mp hp).2
  have hreg := integer_line_hit_bound hU hB hlam H_reg
    (fun p hp => hk0 p (Finset.mem_filter.mp hp).1)
    (fun p hp => hkU p (Finset.mem_filter.mp hp).1)
    (fun p hp => hl0 p (Finset.mem_filter.mp hp).1)
    (fun p hp => hlB p (Finset.mem_filter.mp hp).1)
    (fun p hp => half_le_abs_sub_of_ne_round (Finset.mem_filter.mp hp).2)
    (fun p hp => hZ p (Finset.mem_filter.mp hp).1)
    (fun p hp => hQ p (Finset.mem_filter.mp hp).1)
    hsmall
  exact ⟨hpart, hexc, hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2⟩

/-! ### 5. Count-preserving swap lines: algebra and general theorem -/

/-- Full signed cut sum along a count-preserving swap line between slot `i` (weight `W_i`,
value `v_i`, count `l`) and slot `j` (weight `W_j`, value `v_j`, count `S - l`) at fixed
count sum `S` and fixed background `(P_rest, Z_rest)`. -/
def swapEval (P_rest Z_rest S W_i W_j v_i v_j k l : ℝ) : ℝ :=
  (P_rest - Z_rest * k) + l * W_i * (v_i - k) + (S - l) * W_j * (v_j - k)

/-- Divided integer-line coefficients `(a₀, a₁, c₀)` for a count-preserving swap line with
`W_i > W_j`. Note `swapC0` depends only on `(W_i, W_j, v_i, v_j)`, not on `P_rest`,
`Z_rest`, or the count sum `S`. -/
noncomputable def swapA0 (P_rest S W_i W_j v_j : ℝ) : ℝ :=
  (P_rest + S * W_j * v_j) / (W_i - W_j)

noncomputable def swapA1 (Z_rest S W_i W_j : ℝ) : ℝ :=
  -(Z_rest + S * W_j) / (W_i - W_j)

noncomputable def swapC0 (W_i W_j v_i v_j : ℝ) : ℝ :=
  (W_i * v_i - W_j * v_j) / (W_i - W_j)

/-- Exact reduction of a count-preserving swap line (divided by `W_i - W_j ≠ 0`) to
`evalQ (swapA0 ...) (swapA1 ...) (swapC0 ...) k l`. -/
theorem swapEval_div_eq_evalQ {P_rest Z_rest S W_i W_j v_i v_j k l : ℝ}
    (hW : W_i - W_j ≠ 0) :
    swapEval P_rest Z_rest S W_i W_j v_i v_j k l / (W_i - W_j) =
      evalQ (swapA0 P_rest S W_i W_j v_j)
            (swapA1 Z_rest S W_i W_j)
            (swapC0 W_i W_j v_i v_j) k l := by
  unfold swapEval evalQ swapA0 swapA1 swapC0
  field_simp [hW]
  ring

/-- Affine representation of `swapEval` in the count parameter `l` (valid even when
`W_i = W_j`). -/
theorem swapEval_eq_affine_l (P_rest Z_rest S W_i W_j v_i v_j k l : ℝ) :
    swapEval P_rest Z_rest S W_i W_j v_i v_j k l =
      ((P_rest - Z_rest * k) + S * W_j * (v_j - k)) +
        (W_i * (v_i - k) - W_j * (v_j - k)) * l := by
  unfold swapEval
  ring

/-- Exact signed slope of `swapEval` in `l` (valid even when `W_i = W_j`). -/
theorem swapEval_sub_l (P_rest Z_rest S W_i W_j v_i v_j k l₁ l₂ : ℝ) :
    swapEval P_rest Z_rest S W_i W_j v_i v_j k l₁ -
      swapEval P_rest Z_rest S W_i W_j v_i v_j k l₂ =
        (l₁ - l₂) * (W_i * (v_i - k) - W_j * (v_j - k)) := by
  unfold swapEval
  ring

/-- The negative `k`-slope `-(a₁ - l)` equals the total database weight at counts `(l, S - l)`
divided by `W_i - W_j`. -/
theorem swap_neg_k_slope_eq {Z_rest S W_i W_j l : ℝ} (hW : W_i - W_j ≠ 0) :
    -(swapA1 Z_rest S W_i W_j - l) =
      (Z_rest + l * W_i + (S - l) * W_j) / (W_i - W_j) := by
  unfold swapA1
  field_simp [hW]
  ring

/-- Whenever `Z_rest ≥ 0`, `0 ≤ W_j < W_i`, `1 ≤ l`, and `l ≤ S`, the normalized total
denominator `-(a₁ - l)` is at least `1`, hence `1 ≤ |a₁ - l|`. -/
theorem swap_abs_k_slope_ge_one {Z_rest S W_i W_j l : ℝ}
    (hZ : 0 ≤ Z_rest) (hWj : 0 ≤ W_j) (hWlt : W_j < W_i)
    (hl1 : 1 ≤ l) (hlS : l ≤ S) :
    1 ≤ |swapA1 Z_rest S W_i W_j - l| := by
  have hWpos : 0 < W_i - W_j := sub_pos.mpr hWlt
  have hWi : 0 ≤ W_i := by linarith
  have hnum : W_i - W_j ≤ Z_rest + l * W_i + (S - l) * W_j := by
    have h1 : W_i ≤ l * W_i := by nlinarith
    have h2 : 0 ≤ (S - l) * W_j := mul_nonneg (by linarith) hWj
    linarith
  have hge1 : 1 ≤ -(swapA1 Z_rest S W_i W_j - l) := by
    rw [swap_neg_k_slope_eq (ne_of_gt hWpos), one_le_div hWpos]
    exact hnum
  calc
    (1 : ℝ) ≤ -(swapA1 Z_rest S W_i W_j - l) := hge1
    _ ≤ |-(swapA1 Z_rest S W_i W_j - l)| := le_abs_self _
    _ = |swapA1 Z_rest S W_i W_j - l| := abs_neg _

/-- Direct count uniqueness on a count-preserving swap line at a single cut `k` (valid even
when `W_i = W_j`): if `|swapEval ... k lᵢ| ≤ η` and `2 * η < |W_i (v_i - k) - W_j (v_j - k)|`,
then `l₁ = l₂`. -/
theorem swap_unique_l_at_cut {P_rest Z_rest S W_i W_j v_i v_j k η : ℝ} {l₁ l₂ : ℤ}
    (h₁ : |swapEval P_rest Z_rest S W_i W_j v_i v_j k (l₁ : ℝ)| ≤ η)
    (h₂ : |swapEval P_rest Z_rest S W_i W_j v_i v_j k (l₂ : ℝ)| ≤ η)
    (hsmall : 2 * η < |W_i * (v_i - k) - W_j * (v_j - k)|) :
    l₁ = l₂ := by
  rw [swapEval_eq_affine_l] at h₁ h₂
  exact unique_l_of_affine_slope h₁ h₂ hsmall

/-- **Count-preserving swap line theorem**:
On a fixed count-preserving swap line `c_i + c_j = S` with `0 ≤ W_j < W_i` and `0 ≤ Z_rest`,
every finite set `H` of hits `(k, l)` in `[0, U] × [1, B]` with `l ≤ S`,
`k ≠ round (swapC0 W_i W_j v_i v_j)` (equivalently `|c₀ - k| ≥ 1 / 2`), and
`|swapEval ... k l| ≤ λ * (W_i - W_j)` under `24 * U * B * λ < 1` satisfies coordinate
uniqueness, noncollinearity, and the `≤ 2` or bounded nonzero divisor certificate disjunction. -/
theorem count_swap_line_bound
    {P_rest Z_rest S W_i W_j v_i v_j U B lam : ℝ}
    (hZrest : 0 ≤ Z_rest) (hWj : 0 ≤ W_j) (hWlt : W_j < W_i)
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hlam : 0 ≤ lam)
    (H : Finset (ℤ × ℤ))
    (hk0 : ∀ p ∈ H, (0 : ℤ) ≤ p.1)
    (hkU : ∀ p ∈ H, (p.1 : ℝ) ≤ U)
    (hl1 : ∀ p ∈ H, (1 : ℤ) ≤ p.2)
    (hlB : ∀ p ∈ H, (p.2 : ℝ) ≤ B)
    (hlS : ∀ p ∈ H, (p.2 : ℝ) ≤ S)
    (hslope : ∀ p ∈ H, 1 / 2 ≤ |swapC0 W_i W_j v_i v_j - (p.1 : ℝ)|)
    (hF : ∀ p ∈ H,
      |swapEval P_rest Z_rest S W_i W_j v_i v_j (p.1 : ℝ) (p.2 : ℝ)| ≤ lam * (W_i - W_j))
    (hsmall : 24 * U * B * lam < 1) :
    (∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H, ∀ q ∈ H, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H, ∀ p₁ ∈ H, ∀ p₂ ∈ H,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H.card ≤ 2 ∨
      ∃ c d e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d ≠ 0 ∧
        ((c * f - e * d).natAbs : ℝ) ≤ U ^ 3 * B ^ 3 ∧
        |(c : ℝ)| ≤ 6 * U * B ∧
        |(d : ℝ)| ≤ 6 * U ^ 2 * B ∧
        |(e : ℝ)| ≤ 6 * U * B ^ 2 ∧
        |(f : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 ∧
        (∀ p ∈ H, (c * p.1 + d) * p.2 = e * p.1 + f) ∧
        H.card ≤ 2 * (Nat.divisors (c * f - e * d).natAbs).card) := by
  have hWpos : 0 < W_i - W_j := sub_pos.mpr hWlt
  have hWne : W_i - W_j ≠ 0 := ne_of_gt hWpos
  refine integer_line_hit_bound
    (a₀ := swapA0 P_rest S W_i W_j v_j)
    (a₁ := swapA1 Z_rest S W_i W_j)
    (c₀ := swapC0 W_i W_j v_i v_j)
    hU hB hlam H hk0 hkU
    (fun p hp => le_trans (by omega : (0 : ℤ) ≤ 1) (hl1 p hp))
    hlB hslope
    (fun p hp =>
      swap_abs_k_slope_ge_one hZrest hWj hWlt
        (by exact_mod_cast hl1 p hp) (hlS p hp))
    (fun p hp => by
      rw [← swapEval_div_eq_evalQ hWne, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
      exact hF p hp)
    hsmall

/-- **Count-preserving swap line split at the fixed exceptional cut `round (swapC0 ...)`**:
Partitions all hits `H` on a swap line into `H_reg` (off the fixed cut
`round (swapC0 W_i W_j v_i v_j)`) and `H_exc` (all on that single fixed cut), applying
`count_swap_line_bound` to `H_reg`. -/
theorem count_swap_line_split_exceptional
    {P_rest Z_rest S W_i W_j v_i v_j U B lam : ℝ}
    (hZrest : 0 ≤ Z_rest) (hWj : 0 ≤ W_j) (hWlt : W_j < W_i)
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hlam : 0 ≤ lam)
    (H : Finset (ℤ × ℤ))
    (hk0 : ∀ p ∈ H, (0 : ℤ) ≤ p.1)
    (hkU : ∀ p ∈ H, (p.1 : ℝ) ≤ U)
    (hl1 : ∀ p ∈ H, (1 : ℤ) ≤ p.2)
    (hlB : ∀ p ∈ H, (p.2 : ℝ) ≤ B)
    (hlS : ∀ p ∈ H, (p.2 : ℝ) ≤ S)
    (hF : ∀ p ∈ H,
      |swapEval P_rest Z_rest S W_i W_j v_i v_j (p.1 : ℝ) (p.2 : ℝ)| ≤ lam * (W_i - W_j))
    (hsmall : 24 * U * B * lam < 1) :
    let k_exc := round (swapC0 W_i W_j v_i v_j)
    let H_reg := H.filter (fun p => p.1 ≠ k_exc)
    let H_exc := H.filter (fun p => p.1 = k_exc)
    H.card = H_reg.card + H_exc.card ∧
    (∀ p ∈ H_exc, p.1 = k_exc) ∧
    (∀ p ∈ H_reg, ∀ q ∈ H_reg, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H_reg, ∀ q ∈ H_reg, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H_reg, ∀ p₁ ∈ H_reg, ∀ p₂ ∈ H_reg,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H_reg.card ≤ 2 ∨
      ∃ c d e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d ≠ 0 ∧
        ((c * f - e * d).natAbs : ℝ) ≤ U ^ 3 * B ^ 3 ∧
        |(c : ℝ)| ≤ 6 * U * B ∧
        |(d : ℝ)| ≤ 6 * U ^ 2 * B ∧
        |(e : ℝ)| ≤ 6 * U * B ^ 2 ∧
        |(f : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 ∧
        (∀ p ∈ H_reg, (c * p.1 + d) * p.2 = e * p.1 + f) ∧
        H_reg.card ≤ 2 * (Nat.divisors (c * f - e * d).natAbs).card) := by
  intro k_exc H_reg H_exc
  have hWpos : 0 < W_i - W_j := sub_pos.mpr hWlt
  have hWne : W_i - W_j ≠ 0 := ne_of_gt hWpos
  exact integer_line_split_exceptional
    (a₀ := swapA0 P_rest S W_i W_j v_j)
    (a₁ := swapA1 Z_rest S W_i W_j)
    (c₀ := swapC0 W_i W_j v_i v_j)
    hU hB hlam H hk0 hkU
    (fun p hp => le_trans (by omega : (0 : ℤ) ≤ 1) (hl1 p hp))
    hlB
    (fun p hp =>
      swap_abs_k_slope_ge_one hZrest hWj hWlt
        (by exact_mod_cast hl1 p hp) (hlS p hp))
    (fun p hp => by
      rw [← swapEval_div_eq_evalQ hWne, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
      exact hF p hp)
    hsmall

/-! ### 6. Near-receiver and far-receiver specializations from Section 5 -/

/-- Exact identity for the near-receiver `G_y` function in `W_1` units:
`G_y = (w_y (v_y - k) - (v_1 - k)) - (v_y - v_1) = (w_y - 1) (v_y - k)`. -/
theorem near_G_eq (w_y v_y v_1 k : ℝ) :
    (w_y * (v_y - k) - (v_1 - k)) - (v_y - v_1) = (w_y - 1) * (v_y - k) := by
  ring

/-- Near-receiver bound `|G_y| ≤ b * U` whenever `0 ≤ 1 - w_y ≤ b` and `|v_y - k| ≤ U`. -/
theorem near_abs_G_le {w_y v_y v_1 k b U : ℝ}
    (hw1 : w_y ≤ 1) (hb : 1 - w_y ≤ b) (hv : |v_y - k| ≤ U) :
    |(w_y * (v_y - k) - (v_1 - k)) - (v_y - v_1)| ≤ b * U := by
  rw [near_G_eq, abs_mul]
  have h1 : |w_y - 1| = 1 - w_y := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [h1]
  exact mul_le_mul hb hv (abs_nonneg _) (by linarith)

/-- **Near-receiver swap line theorem** (Section 5, "Near receivers"):
In `W_1` units, exchange reference `z_1` (weight `1`, value `v_1`) with a pivot `j` of weight
`w_j ∈ [0, 1)` attaining `b = 1 - w_j > 0`. Since `D_G ≤ b U` and an unresolved cut satisfies
`|F_k| ≤ 2 ε D_G ≤ 2 ε U (1 - w_j)`, every hit off the single fixed exceptional cut
`round (swapC0 1 w_j v_1 v_j)` satisfies the integer-line theorem with `λ = 2 ε U` under
`48 U² B ε < 1`. -/
theorem near_swap_line_bound
    {P_rest Z_rest S w_j v_1 v_j U B ε : ℝ}
    (hZrest : 0 ≤ Z_rest) (hw0 : 0 ≤ w_j) (hw1 : w_j < 1)
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (D_G : ℤ → ℝ)
    (H : Finset (ℤ × ℤ))
    (hk0 : ∀ p ∈ H, (0 : ℤ) ≤ p.1)
    (hkU : ∀ p ∈ H, (p.1 : ℝ) ≤ U)
    (hl1 : ∀ p ∈ H, (1 : ℤ) ≤ p.2)
    (hlB : ∀ p ∈ H, (p.2 : ℝ) ≤ B)
    (hlS : ∀ p ∈ H, (p.2 : ℝ) ≤ S)
    (hDG : ∀ p ∈ H, D_G p.1 ≤ (1 - w_j) * U)
    (hF : ∀ p ∈ H,
      |swapEval P_rest Z_rest S 1 w_j v_1 v_j (p.1 : ℝ) (p.2 : ℝ)| ≤ 2 * ε * D_G p.1)
    (hsmall : 48 * U ^ 2 * B * ε < 1) :
    let k_exc := round (swapC0 1 w_j v_1 v_j)
    let H_reg := H.filter (fun p => p.1 ≠ k_exc)
    let H_exc := H.filter (fun p => p.1 = k_exc)
    H.card = H_reg.card + H_exc.card ∧
    (∀ p ∈ H_exc, p.1 = k_exc) ∧
    (∀ p ∈ H_reg, ∀ q ∈ H_reg, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H_reg, ∀ q ∈ H_reg, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H_reg, ∀ p₁ ∈ H_reg, ∀ p₂ ∈ H_reg,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H_reg.card ≤ 2 ∨
      ∃ c d e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d ≠ 0 ∧
        ((c * f - e * d).natAbs : ℝ) ≤ U ^ 3 * B ^ 3 ∧
        |(c : ℝ)| ≤ 6 * U * B ∧
        |(d : ℝ)| ≤ 6 * U ^ 2 * B ∧
        |(e : ℝ)| ≤ 6 * U * B ^ 2 ∧
        |(f : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 ∧
        (∀ p ∈ H_reg, (c * p.1 + d) * p.2 = e * p.1 + f) ∧
        H_reg.card ≤ 2 * (Nat.divisors (c * f - e * d).natAbs).card) := by
  refine count_swap_line_split_exceptional
    (P_rest := P_rest) (Z_rest := Z_rest) (S := S)
    (W_i := 1) (W_j := w_j) (v_i := v_1) (v_j := v_j)
    (U := U) (B := B) (lam := 2 * ε * U)
    hZrest hw0 hw1 hU hB (by positivity) H hk0 hkU hl1 hlB hlS ?_ ?_
  · intro p hp
    have h1 := hF p hp
    have h2 : 2 * ε * D_G p.1 ≤ 2 * ε * ((1 - w_j) * U) :=
      mul_le_mul_of_nonneg_left (hDG p hp) (by linarith)
    linarith
  · have heq : 24 * U * B * (2 * ε * U) = 48 * U ^ 2 * B * ε := by ring
    linarith

/-- **Near-receiver exceptional cut uniqueness** (Section 5, "Near receivers"):
At the single exceptional cut `k`, exchanging `z_1` (weight `1`, value `v_1`) with a pivot `p`
(weight `w_p`, value `v_p`, even when `w_p = 1`) attaining `D_H = |w_p (v_p - k) - (v_1 - k)| > 0`
has signed slope magnitude exactly `D_H`, so when `4 * ε < 1`, at most one integer count `l`
per swap line can satisfy `|F_k(l)| ≤ 2 ε D_H`. -/
theorem near_exceptional_cut_unique_l
    {P_rest Z_rest S w_p v_1 v_p k D_H ε : ℝ} {l₁ l₂ : ℤ}
    (hDH_pos : 0 < D_H)
    (hDH_eq : |w_p * (v_p - k) - (v_1 - k)| = D_H)
    (h₁ : |swapEval P_rest Z_rest S 1 w_p v_1 v_p k (l₁ : ℝ)| ≤ 2 * ε * D_H)
    (h₂ : |swapEval P_rest Z_rest S 1 w_p v_1 v_p k (l₂ : ℝ)| ≤ 2 * ε * D_H)
    (hε : 4 * ε < 1) :
    l₁ = l₂ := by
  refine swap_unique_l_at_cut h₁ h₂ ?_
  have hslope : |1 * (v_1 - k) - w_p * (v_p - k)| = D_H := by
    rw [one_mul, abs_sub_comm]
    exact hDH_eq
  rw [hslope]
  nlinarith

/-- Far-receiver algebraic inequalities (Section 5, "Far receivers"):
For a maximizing reference `i` (`A_k = W_i |v_i - k| > 0`, `|v_i - k| ≤ U`) and active private
label `j` with `0 ≤ W_j ≤ W_i / 2` and `W_j |v_j - k| ≤ A_k / 2`:
1. `0 < W_i - W_j` and `W_i / 2 ≤ W_i - W_j`;
2. signed slope magnitude `|W_i (v_i - k) - W_j (v_j - k)| ≥ A_k / 2`;
3. `2 * ε * A_k ≤ (4 * ε * U) * (W_i - W_j)` (so after division `|Q| ≤ 4 * ε * U`). -/
theorem far_swap_bounds {W_i W_j v_i v_j k A_k U ε : ℝ}
    (hWi : 0 < W_i) (hWj0 : 0 ≤ W_j) (hWj : W_j ≤ W_i / 2)
    (hA_eq : A_k = W_i * |v_i - k|)
    (hWj_term : W_j * |v_j - k| ≤ A_k / 2)
    (hv_i : |v_i - k| ≤ U) (hε : 0 ≤ ε) :
    0 < W_i - W_j ∧
    W_i / 2 ≤ W_i - W_j ∧
    A_k / 2 ≤ |W_i * (v_i - k) - W_j * (v_j - k)| ∧
    2 * ε * A_k ≤ (4 * ε * U) * (W_i - W_j) := by
  have hWdiff_ge : W_i / 2 ≤ W_i - W_j := by linarith
  have hWdiff_pos : 0 < W_i - W_j := by linarith
  have hslope : A_k / 2 ≤ |W_i * (v_i - k) - W_j * (v_j - k)| := by
    have htri : |W_i * (v_i - k)| - |W_j * (v_j - k)| ≤ |W_i * (v_i - k) - W_j * (v_j - k)| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_mul, abs_of_pos hWi, abs_of_nonneg hWj0] at htri
    linarith
  have hAU : A_k ≤ W_i * U := by
    rw [hA_eq]
    exact mul_le_mul_of_nonneg_left hv_i (le_of_lt hWi)
  have hres : 2 * ε * A_k ≤ (4 * ε * U) * (W_i - W_j) := by
    have hU : 0 ≤ U := le_trans (abs_nonneg _) hv_i
    have h1 : 2 * ε * A_k ≤ 2 * ε * (W_i * U) :=
      mul_le_mul_of_nonneg_left hAU (by linarith)
    have h2 : 2 * ε * (W_i * U) ≤ (4 * ε * U) * (W_i - W_j) := by
      have hdiff_eq : (4 * ε * U) * (W_i - W_j) - 2 * ε * (W_i * U) =
          (4 * ε * U) * ((W_i - W_j) - W_i / 2) := by ring
      have h4eU : 0 ≤ 4 * ε * U := by positivity
      have hprod : 0 ≤ (4 * ε * U) * ((W_i - W_j) - W_i / 2) :=
        mul_nonneg h4eU (by linarith)
      linarith
    linarith
  exact ⟨hWdiff_pos, hWdiff_ge, hslope, hres⟩

/-- **Far-receiver exceptional cut uniqueness** (Section 5, "Far receivers"):
At the exceptional cut `k`, the slope lower bound `|W_i (v_i - k) - W_j (v_j - k)| ≥ A_k / 2`
forces at most one integer count `l` per swap line whenever `8 * ε < 1`. -/
theorem far_exceptional_cut_unique_l
    {P_rest Z_rest S W_i W_j v_i v_j k A_k ε : ℝ} {l₁ l₂ : ℤ}
    (hA_pos : 0 < A_k)
    (hslope : A_k / 2 ≤ |W_i * (v_i - k) - W_j * (v_j - k)|)
    (h₁ : |swapEval P_rest Z_rest S W_i W_j v_i v_j k (l₁ : ℝ)| ≤ 2 * ε * A_k)
    (h₂ : |swapEval P_rest Z_rest S W_i W_j v_i v_j k (l₂ : ℝ)| ≤ 2 * ε * A_k)
    (hε : 8 * ε < 1) :
    l₁ = l₂ := by
  refine swap_unique_l_at_cut h₁ h₂ ?_
  nlinarith

/-- **Far-receiver complete swap line theorem (all cuts, including the exceptional cut)**
(Section 5, "Far receivers"):
Fix one reference `i` (`W_i > 0`) and active private label `j` (`0 ≤ W_j ≤ W_i / 2`) along a
count-preserving swap line `c_i + c_j = S`. For every finite set `H` of hits `(k, l)` assigned
to direction `i` (where `A_k = W_i |v_i - k| > 0`, `W_j |v_j - k| ≤ A_k / 2`, `|v_i - k| ≤ U`,
and `|F_k(l)| ≤ 2 ε A_k`) under `96 U² B ε < 1`:
- `H` splits into `H_reg` (off `round (swapC0 W_i W_j v_i v_j)`) and `H_exc` (at that cut);
- `H_exc.card ≤ 1` (at most one unresolved count on the line at the exceptional cut);
- `H_reg` satisfies coordinate uniqueness, noncollinearity, and either `H_reg.card ≤ 2` or a
  bounded nonzero divisor certificate with `D.natAbs ≤ U³ B³`. -/
theorem far_swap_line_all_cuts_bound
    {P_rest Z_rest S W_i W_j v_i v_j U B ε : ℝ}
    (hZrest : 0 ≤ Z_rest) (hWi : 0 < W_i) (hWj0 : 0 ≤ W_j) (hWj : W_j ≤ W_i / 2)
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (A : ℤ → ℝ)
    (H : Finset (ℤ × ℤ))
    (hk0 : ∀ p ∈ H, (0 : ℤ) ≤ p.1)
    (hkU : ∀ p ∈ H, (p.1 : ℝ) ≤ U)
    (hl1 : ∀ p ∈ H, (1 : ℤ) ≤ p.2)
    (hlB : ∀ p ∈ H, (p.2 : ℝ) ≤ B)
    (hlS : ∀ p ∈ H, (p.2 : ℝ) ≤ S)
    (hA_pos : ∀ p ∈ H, 0 < A p.1)
    (hA_eq : ∀ p ∈ H, A p.1 = W_i * |v_i - (p.1 : ℝ)|)
    (hWj_term : ∀ p ∈ H, W_j * |v_j - (p.1 : ℝ)| ≤ A p.1 / 2)
    (hv_i : ∀ p ∈ H, |v_i - (p.1 : ℝ)| ≤ U)
    (hF : ∀ p ∈ H,
      |swapEval P_rest Z_rest S W_i W_j v_i v_j (p.1 : ℝ) (p.2 : ℝ)| ≤ 2 * ε * A p.1)
    (hsmall : 96 * U ^ 2 * B * ε < 1) :
    let k_exc := round (swapC0 W_i W_j v_i v_j)
    let H_reg := H.filter (fun p => p.1 ≠ k_exc)
    let H_exc := H.filter (fun p => p.1 = k_exc)
    H.card = H_reg.card + H_exc.card ∧
    H_exc.card ≤ 1 ∧
    (∀ p ∈ H_reg, ∀ q ∈ H_reg, p.1 = q.1 → p = q) ∧
    (∀ p ∈ H_reg, ∀ q ∈ H_reg, p.2 = q.2 → p = q) ∧
    (∀ p₀ ∈ H_reg, ∀ p₁ ∈ H_reg, ∀ p₂ ∈ H_reg,
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (p₁.1 - p₀.1) * (p₂.2 - p₀.2) ≠ (p₂.1 - p₀.1) * (p₁.2 - p₀.2)) ∧
    (H_reg.card ≤ 2 ∨
      ∃ c d e f : ℤ,
        c ≠ 0 ∧
        c * f - e * d ≠ 0 ∧
        ((c * f - e * d).natAbs : ℝ) ≤ U ^ 3 * B ^ 3 ∧
        |(c : ℝ)| ≤ 6 * U * B ∧
        |(d : ℝ)| ≤ 6 * U ^ 2 * B ∧
        |(e : ℝ)| ≤ 6 * U * B ^ 2 ∧
        |(f : ℝ)| ≤ 6 * U ^ 2 * B ^ 2 ∧
        (∀ p ∈ H_reg, (c * p.1 + d) * p.2 = e * p.1 + f) ∧
        H_reg.card ≤ 2 * (Nat.divisors (c * f - e * d).natAbs).card) := by
  intro k_exc H_reg H_exc
  have hWlt : W_j < W_i := by linarith
  have hU2B : 1 ≤ U ^ 2 * B := by nlinarith
  have h8ε : 8 * ε < 1 := by nlinarith
  have hsplit := count_swap_line_split_exceptional
    (P_rest := P_rest) (Z_rest := Z_rest) (S := S)
    (W_i := W_i) (W_j := W_j) (v_i := v_i) (v_j := v_j)
    (U := U) (B := B) (lam := 4 * ε * U)
    hZrest hWj0 hWlt hU hB (by positivity) H hk0 hkU hl1 hlB hlS
    (fun p hp => by
      have hb := far_swap_bounds hWi hWj0 hWj (hA_eq p hp) (hWj_term p hp) (hv_i p hp) hε
      exact le_trans (hF p hp) hb.2.2.2)
    (by
      have heq : 24 * U * B * (4 * ε * U) = 96 * U ^ 2 * B * ε := by ring
      linarith)
  have hexc_card : H_exc.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro p hp q hq
    have hpH : p ∈ H := (Finset.mem_filter.mp hp).1
    have hqH : q ∈ H := (Finset.mem_filter.mp hq).1
    have hpk : p.1 = k_exc := (Finset.mem_filter.mp hp).2
    have hqk : q.1 = k_exc := (Finset.mem_filter.mp hq).2
    have hk_eq : p.1 = q.1 := hpk.trans hqk.symm
    have hb := far_swap_bounds hWi hWj0 hWj (hA_eq p hpH) (hWj_term p hpH) (hv_i p hpH) hε
    have hFp := hF p hpH
    have hFq := hF q hqH
    rw [← hk_eq] at hFq
    have hl_eq : p.2 = q.2 :=
      far_exceptional_cut_unique_l (hA_pos p hpH) hb.2.2.1 hFp hFq h8ε
    exact Prod.ext hk_eq hl_eq
  exact ⟨hsplit.1, hexc_card, hsplit.2.2.1, hsplit.2.2.2.1, hsplit.2.2.2.2.1, hsplit.2.2.2.2.2⟩

/-! ### 7. Count-square line decomposition (`< 2 B` lines) -/

/-- The `B × B` square of counts `{1, ..., B}²` decomposes into `2 * B - 1 < 2 * B` constant-sum
swap lines `c_i + c_j = S` (`2 ≤ S ≤ 2 B`): if each line contains at most `M` hits in `E`,
then `E.card ≤ (2 * B - 1) * M`. -/
theorem card_square_hits_le_of_line_bound {B M : ℕ} (hB : 1 ≤ B)
    (E : Finset (ℤ × ℤ × ℤ))
    (hci : ∀ t ∈ E, (1 : ℤ) ≤ t.2.1 ∧ t.2.1 ≤ B)
    (hcj : ∀ t ∈ E, (1 : ℤ) ≤ t.2.2 ∧ t.2.2 ≤ B)
    (hline : ∀ S ∈ Finset.Icc (2 : ℤ) (2 * (B : ℤ)),
      (E.filter (fun t => t.2.1 + t.2.2 = S)).card ≤ M) :
    E.card ≤ (2 * B - 1) * M := by
  have hsub : E ⊆ (Finset.Icc (2 : ℤ) (2 * (B : ℤ))).biUnion
      (fun S => E.filter (fun t => t.2.1 + t.2.2 = S)) := by
    intro t ht
    refine Finset.mem_biUnion.mpr ⟨t.2.1 + t.2.2, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · linarith [(hci t ht).1, (hcj t ht).1]
      · linarith [(hci t ht).2, (hcj t ht).2]
    · exact Finset.mem_filter.mpr ⟨ht, rfl⟩
  have hcard_Icc : (Finset.Icc (2 : ℤ) (2 * (B : ℤ))).card = 2 * B - 1 := by
    rw [Int.card_Icc]
    omega
  calc
    E.card ≤ ((Finset.Icc (2 : ℤ) (2 * (B : ℤ))).biUnion
        (fun S => E.filter (fun t => t.2.1 + t.2.2 = S))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ S ∈ Finset.Icc (2 : ℤ) (2 * (B : ℤ)),
        (E.filter (fun t => t.2.1 + t.2.2 = S)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ Finset.Icc (2 : ℤ) (2 * (B : ℤ)), M :=
      Finset.sum_le_sum hline
    _ = (Finset.Icc (2 : ℤ) (2 * (B : ℤ))).card * M := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * B - 1) * M := by
      rw [hcard_Icc]

end SwapLine

#print axioms SwapLine.unique_exceptional_cut
#print axioms SwapLine.eq_round_of_abs_sub_lt_half
#print axioms SwapLine.half_le_abs_sub_of_ne_round
#print axioms SwapLine.card_exceptional_cuts_le_one
#print axioms SwapLine.unique_l_of_affine_slope
#print axioms SwapLine.unique_l_of_evalQ
#print axioms SwapLine.unique_k_of_evalQ
#print axioms SwapLine.abs_line_slope_le_two_mul_of_evalQ
#print axioms SwapLine.noncollinear_of_small_evalQ
#print axioms SwapLine.realEvalQMatrix_det_eq
#print axioms SwapLine.hitMatrix_det_eq_zero_of_small_evalQ
#print axioms SwapLine.card_le_two_mul_divisors_of_evalQ
#print axioms SwapLine.integer_line_hit_bound_signed
#print axioms SwapLine.integer_line_hit_bound
#print axioms SwapLine.integer_line_split_exceptional
#print axioms SwapLine.swapEval_div_eq_evalQ
#print axioms SwapLine.swap_abs_k_slope_ge_one
#print axioms SwapLine.count_swap_line_bound
#print axioms SwapLine.count_swap_line_split_exceptional
#print axioms SwapLine.near_swap_line_bound
#print axioms SwapLine.near_exceptional_cut_unique_l
#print axioms SwapLine.far_swap_bounds
#print axioms SwapLine.far_exceptional_cut_unique_l
#print axioms SwapLine.far_swap_line_all_cuts_bound
#print axioms SwapLine.card_square_hits_le_of_line_bound
