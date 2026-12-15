import Signs

/-! From bounded signed rectangles to a dimension-free fourth-power estimate. -/

noncomputable section
namespace Simultaneous
open Finset
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A finite four-factor Hölder inequality in a form that also handles zeros. -/
lemma fourth_sum (a b c d f : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hf : ∀ i, f i ^ 4 = (a i * b i) * (c i * d i)) :
    (∑ i, f i) ^ 4 ≤ ((∑ i, a i) * ∑ i, b i) * ((∑ i, c i) * ∑ i, d i) := by
  let u := fun i => Real.sqrt (a i * b i)
  let v := fun i => Real.sqrt (c i * d i)
  have hu (i : I) : u i ^ 2 = a i * b i := Real.sq_sqrt (mul_nonneg (ha i) (hb i))
  have hv (i : I) : v i ^ 2 = c i * d i := Real.sq_sqrt (mul_nonneg (hc i) (hd i))
  have ht (i : I) : f i ^ 2 = u i * v i := by
    dsimp [u,v]
    rw [← Real.sqrt_mul (mul_nonneg (ha i) (hb i)),← hf,
      show f i ^ 4 = (f i ^ 2) ^ 2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (fun i _ => show 0 ≤ u i from Real.sqrt_nonneg _)
    (fun i _ => show 0 ≤ v i from Real.sqrt_nonneg _) (fun i _ => ht i)
  have hu' := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (fun i _ => ha i) (fun i _ => hb i) (fun i _ => hu i)
  have hv' := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (fun i _ => hc i) (fun i _ => hd i) (fun i _ => hv i)
  have h' := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul,mul_pow] at h'
  exact h'.trans (mul_le_mul hu' hv' (sq_nonneg _) ((sq_nonneg _).trans hu'))

def rowSize (B : I × J → ℝ) (i : I) := Real.sqrt (∑ j, B (i,j) ^ 2)

def SignedBound (B : I × J → ℝ) (δ : ℝ) :=
  ∀ s : I → Bool, ∀ t : J → Bool, |∑ i, ∑ j, B (i,j) * (sg s i * sg t j)| ≤ δ

lemma SignedBound.transpose {B : I × J → ℝ} {δ : ℝ} (h : SignedBound B δ) :
    SignedBound (B ∘ Prod.swap) δ := by
  intro s t
  rw [sum_comm]
  simpa only [Function.comp_apply,Prod.swap_prod_mk,mul_comm (sg s _)] using h t s

lemma rowsum_div (B : I × J → ℝ) :
    (∑ p : I × J, B p ^ 2 / rowSize B p.1) = ∑ i, rowSize B i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [div_eq_mul_inv,← sum_mul]
  have h : rowSize B i ^ 2 = ∑ j, B (i,j) ^ 2 :=
    Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  rw [← h,← div_eq_mul_inv]
  by_cases h0 : rowSize B i = 0
  · simp [h0]
  · rw [sq,mul_div_cancel_right₀ _ h0]

omit [Fintype I] in
lemma entry_nonzero_row {B : I × J → ℝ} {p : I × J} (h : B p ≠ 0) :
    rowSize B p.1 ≠ 0 := by
  have hs : 0 < ∑ j, B (p.1,j) ^ 2 := by
    apply sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨p.2, mem_univ _, sq_pos_of_ne_zero h⟩
  exact (Real.sqrt_pos.mpr hs).ne'

lemma mixed_fourth (B V : I × J → ℝ) :
    (∑ p, B p * V p) ^ 4 ≤
    ((∑ i, rowSize B i) * ∑ j, rowSize (B ∘ Prod.swap) j) ^ 2 * ∑ p, V p ^ 4 := by
  let R := rowSize B
  let C := rowSize (B ∘ Prod.swap)
  have hR (i) : 0 ≤ R i := Real.sqrt_nonneg _
  have hC (j) : 0 ≤ C j := Real.sqrt_nonneg _
  have h2 : (∑ p : I × J, B p ^ 2 / C p.2) = ∑ j, C j := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa [Fintype.sum_prod_type,C] using rowsum_div (B ∘ Prod.swap)
  have h3 : (∑ p : I × J, R p.1 * C p.2) = (∑ i, R i) * ∑ j, C j := by
    rw [Fintype.sum_prod_type,sum_mul]
    simp only [mul_sum]
  have h := fourth_sum (fun p : I × J => B p ^ 2 / R p.1) (fun p => B p ^ 2 / C p.2)
      (fun p => R p.1 * C p.2) (fun p => V p ^ 4) (fun p => B p * V p)
      (fun p => div_nonneg (sq_nonneg _) (hR _))
      (fun p => div_nonneg (sq_nonneg _) (hC _))
      (fun p => mul_nonneg (hR _) (hC _)) (fun p => by positivity) (by
        intro p
        by_cases hn : B p = 0
        · simp [hn]
        have hr : R p.1 ≠ 0 := entry_nonzero_row hn
        have hc : C p.2 ≠ 0 := entry_nonzero_row (B := B ∘ Prod.swap) (p := p.swap) hn
        field_simp)
  have h1 : (∑ p : I × J, B p ^ 2 / R p.1) = ∑ i, R i := rowsum_div B
  rw [h1,h2,h3,← mul_assoc,← sq] at h
  exact h

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
theorem SignedBound.rows {B : I × J → ℝ} {δ : ℝ} (h : SignedBound B δ) :
    ∑ i, rowSize B i ≤ 2 * δ := by
  classical
  have h1 (t : J → Bool) : ∑ i, |lin (fun j => B (i,j)) t| ≤ δ := by
    let s := fun i => decide (0 ≤ lin (fun j => B (i,j)) t)
    have he (i) : |lin (fun j => B (i,j)) t| =
        ∑ j, B (i,j) * (sg s i * sg t j) := by
      calc
        _ = sg s i * lin (fun j => B (i,j)) t := by
          simp only [sg,s,decide_eq_true_eq]
          split
          · rename_i hp
            rw [one_mul,abs_of_nonneg hp]
          · rename_i hn
            rw [neg_one_mul,abs_of_neg (lt_of_not_ge hn)]
        _ = _ := by
          rw [lin,mul_sum]
          exact sum_congr rfl (fun _ _ => by ring)
    simp_rw [he]
    exact (le_abs_self _).trans (h s t)
  calc
    _ ≤ ∑ i, 2 * 𝔼 t, |lin (fun j => B (i,j)) t| :=
      sum_le_sum (fun i _ => sign_lower _)
    _ ≤ _ := by
      rw [← mul_sum,← expect_sum_comm]
      exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty (fun t _ => h1 t)) (by norm_num)

theorem SignedBound.dual {B : I × J → ℝ} {δ : ℝ} (h : SignedBound B δ) (V : I × J → ℝ) :
    (∑ p, B p * V p) ^ 4 ≤ (2 * δ)^4 * ∑ p, V p ^ 4 := by
  have hr : 0 ≤ ∑ i, rowSize B i := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hc : 0 ≤ ∑ j, rowSize (B ∘ Prod.swap) j := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have h2 := mul_le_mul h.rows h.transpose.rows hc (hr.trans h.rows)
  have h4 := pow_le_pow_left₀ (mul_nonneg hr hc) h2 2
  rw [← sq,← pow_mul] at h4
  exact (mixed_fourth B V).trans
    (mul_le_mul_of_nonneg_right h4 (sum_nonneg (fun p _ => by positivity)))

#print axioms fourth_sum
#print axioms mixed_fourth
#print axioms SignedBound.rows
#print axioms SignedBound.dual

end Simultaneous
