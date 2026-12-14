import Newton
import RoundedPower

/-!
A stable finite-precision Newton recursion. Each step divides by the
number of terms being added. This lets us propagate the largest summand
error, without paying another factorial in the word length.
-/
noncomputable section
namespace NewtonError
open Finset Newton Elementary Grid

variable {N d : ℕ} {R : ℝ}

theorem mean (u : Fin (d+1) → ℂ) (X : ℝ) (hu : ∀ t, ‖u t‖ ≤ X) :
    ‖(∑ t, u t) / ((d:ℂ)+1)‖ ≤ X := by
  have hnorm : ‖(d:ℂ)+1‖ = (d:ℝ)+1 := by
    simpa using Complex.norm_natCast (d+1)
  rw [norm_div, hnorm, div_le_iff₀ (by positivity), mul_comm]
  refine (norm_sum_le_of_le _ (fun t _ => hu t)).trans ?_
  simp

theorem step_size (P E : ℕ → ℂ) (X : ℝ) (h : ∀ t : Fin (d+1), ‖E (d-t.val) * P t.val‖ ≤ X) :
    ‖step P E d‖ ≤ X := by
  apply mean
  intro t
  simpa only [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
    (show ‖E (d-t.val)‖ * ‖P t.val‖ ≤ X by simpa only [norm_mul] using h t)

theorem step_err (P E P' E' : ℕ → ℂ) (X : ℝ) (h : ∀ t : Fin (d+1),
    ‖E (d-t.val) * P t.val - E' (d-t.val) * P' t.val‖ ≤ X) :
    ‖step P E d - step P' E' d‖ ≤ X := by
  unfold step
  rw [← sub_div, ← sum_sub_distrib]
  apply mean
  intro t
  rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h t

theorem p_le (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (t : ℕ) :
    ‖p univ z t‖ ≤ (N:ℝ) := by
  refine (norm_sum_le_of_le _ (f:=fun i => z i ^ (t+1)) (n:=fun _ => 1) ?_).trans ?_
  · intro i _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz i)
  · simp

theorem propagate (hr : 4 ≤ R) (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (P : ℕ → ℂ)
    (d : ℕ) (hp : ∀ t < d, ‖P t - p univ z t‖ ≤ 1/R^8) :
    ‖compute R P d‖ ≤ ((N:ℝ)+3)^d ∧
    ‖compute R P d - e univ z d‖ ≤ ((N:ℝ)+3)^d * (1/R^8) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      rw [compute, zero, pow_zero, norm_one, sub_self, norm_zero]
      exact ⟨le_rfl,by positivity⟩
    | succ d =>
      let B := (N:ℝ)+3
      let δ := 1/R^8
      have hB : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) N]
      have hpow : 1 ≤ B^d := one_le_pow₀ hB
      have hδ : 0 ≤ δ := by unfold δ; positivity
      have hδ' : δ ≤ 1 := RoundedPower.inv_small hr _
      have hi (t : Fin (d+1)) :
          ‖compute R P (d-t.val)‖ ≤ B^d ∧
          ‖compute R P (d-t.val) - e univ z (d-t.val)‖ ≤ B^d * δ := by
        have hle : d-t.val < d+1 := by omega
        have hh := ih _ hle (fun j hj => hp j (hj.trans hle))
        have hl := pow_le_pow_right₀ hB (Nat.sub_le d t.val)
        exact ⟨hh.1.trans hl, hh.2.trans (mul_le_mul_of_nonneg_right hl hδ)⟩
      have hq := (qc_err hr (step P (compute R P) d)).trans
        (FixedRow.eps hr (show 8 ≤ 190 by decide))
      rw [Newton.succ, identity, pow_succ]
      constructor
      · have hs : ‖step P (compute R P) d‖ ≤ B^d * ((N:ℝ)+1) := by
          apply step_size
          intro t
          have ht : ‖P t.val‖ ≤ (N:ℝ)+1 := by
            have hpp := hp t.val t.isLt
            unfold δ at hδ'
            linarith [norm_sub_norm_le (P t.val) (p univ z t.val), p_le z hz t.val]
          rw [norm_mul]
          exact mul_le_mul (hi t).1 ht (norm_nonneg _) (by linarith)
        have hh := norm_sub_norm_le (qc R (step P (compute R P) d)) (step P (compute R P) d)
        change _ ≤ B^d * ((N:ℝ)+3)
        change _ ≤ δ at hq
        linarith only [hh,hq,hs,hpow,hδ']
      · have hs : ‖step P (compute R P) d - step (p univ z) (e univ z) d‖ ≤
            B^d * δ + B^d * δ * N := by
          apply step_err
          intro t
          refine (norm_sub_le_norm_sub_add_norm_sub _ (compute R P (d-t.val)*p univ z t.val) _).trans ?_
          rw [← mul_sub, ← sub_mul, norm_mul, norm_mul]
          exact add_le_add (mul_le_mul (hi t).1 (hp t.val t.isLt) (norm_nonneg _) (by linarith))
            (mul_le_mul (hi t).2 (p_le z hz t.val) (norm_nonneg _) (by positivity))
        refine (norm_sub_le_norm_sub_add_norm_sub _ (step P (compute R P) d) _).trans ?_
        refine (add_le_add hq hs).trans ?_
        change δ + _ ≤ B^d * ((N:ℝ)+3) * δ
        linarith only [mul_le_mul_of_nonneg_right hpow hδ, hδ]

theorem stable (hr : 4 ≤ R) (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (P : ℕ → ℂ)
    (hd : ((N:ℝ)+3)^d ≤ R) (hp : ∀ t < d, ‖P t - p univ z t‖ ≤ 1/R^8)
    {j : ℕ} (hj : j ≤ d) :
    ‖compute R P j‖ ≤ R ∧ ‖compute R P j - e univ z j‖ ≤ 1/R^7 := by
  have hj' := (pow_le_pow_right₀
    (show 1 ≤ (N:ℝ)+3 by linarith [Nat.cast_nonneg (α:=ℝ) N]) hj).trans hd
  have hh := propagate hr z hz P j (fun t ht => hp t (ht.trans_le hj))
  refine ⟨hh.1.trans hj',hh.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right hj' (show 0 ≤ 1/R^8 by positivity)).trans_eq ?_
  have hR : 0 < R := by linarith
  field_simp

end NewtonError
