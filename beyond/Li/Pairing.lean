import Lemmas.Assembly

/-!
# Pairing a damped dual witness with a certificate matrix

Only the dual mass at the zero string matters on the accepting inputs.
The matrix can be arbitrarily nonuniform there, subject to the global cap.
-/

namespace SpreadProduct

/-- The rescaled signal at zero pays for the entire negative part of the dual. -/
theorem pair {m : ℕ} (ψ : SBCube m → ℝ) (S : Matrix (SBRow m) (SBCol m) ℝ)
    (hn : (∑ x, |ψ x|) = 1) (hp : 0 ≤ ψ (fun _ => false))
    (hs : ∀ u v, 0 ≤ S u v)
    (hy : ∀ u v, sbBits u v = (fun _ => false) → 1 ≤ S u v * ψ (fun _ => false))
    (hno : ∀ u v, sbBits u v ≠ (fun _ => false) → S u v ≤ 1/4) :
    3/4 ≤ ∑ u, ∑ v, S u v * sbLift ψ u v := by
  classical
  let z : SBCube m := fun _ => false
  let f (x : SBCube m) := (if x = z then (1:ℝ) else 0) - |ψ x|/4
  have hsum : (∑ x, f x) = 3/4 := by
    simp [f, Finset.sum_sub_distrib, ← Finset.sum_div, hn]
    norm_num
  have lower (u : SBRow m) (v : SBCol m) :
      f (sbBits u v) ≤ S u v * ψ (sbBits u v) := by
    by_cases hz : sbBits u v = z
    · rw [hz]
      simp only [f, ite_true, abs_of_nonneg (show 0 ≤ ψ z from hp)]
      exact (sub_le_self _ (by exact div_nonneg hp (by norm_num))).trans (hy u v hz)
    · simp only [f, ite_eq_right hz, zero_sub]
      rcases le_total 0 (ψ (sbBits u v)) with ha | ha
      · exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg (hs u v) ha)
      · rw [abs_of_nonpos ha]
        linarith only [mul_le_mul_of_nonpos_right (hno u v hz) ha]
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) fun v _ => lower u v
  rw [sb_fibers, hsum, mul_comm] at h
  simp only [sbLift, ← mul_div_assoc, ← Finset.sum_div]
  exact (le_div_iff₀ (by positivity : 0 < (12:ℝ)^m)).mpr h

/-- Give the rank lower bound directly in terms of the pure high degree D. -/
theorem highRank {m k q D : ℕ} (ψ : SBCube m → ℝ)
    (hn : (∑ x, |ψ x|) = 1) (hp : (1/4:ℝ)^q ≤ ψ (fun _ => false))
    (hz : ∀ I : Finset (Fin m), I.card < D → sbCoeff ψ I = 0)
    (S : Matrix (SBRow m) (SBCol m) ℝ)
    (hcap : ∀ u v, 0 ≤ S u v ∧ S u v ≤ (36:ℝ)^k/4)
    (hy : ∀ u v, sbBits u v = (fun _ => false) → (4:ℝ)^q ≤ S u v)
    (hno : ∀ u v, sbBits u v ≠ (fun _ => false) → S u v ≤ 1/4) :
    (3:ℝ)^D ≤ (S.rank:ℝ) * ((36:ℝ)^k)^2 := by
  have hpos : 0 ≤ ψ (fun _ => false) := le_trans (by positivity) hp
  have hc := pair ψ S hn hpos (fun u v => (hcap u v).1) (by
    intro u v huv
    refine le_trans ?_ (mul_le_mul (hy u v huv) hp (by positivity) (hcap u v).1)
    rw [← mul_pow]
    norm_num) hno
  have henergy :
      (∑ u, ∑ v, (S u v)^2) ≤ (24:ℝ)^m * ((36:ℝ)^k/4)^2 := by
    calc
      _ ≤ ∑ _u : SBRow m, ∑ _v : SBCol m, ((36:ℝ)^k/4)^2 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          pow_le_pow_left₀ (hcap u v).1 (hcap u v).2 2
      _ = _ := by norm_num [SBRow, SBCol, ← mul_assoc, ← mul_pow]
  have htrace := sb_rank_trace S (sbLift ψ) (by positivity) (sb_lift_op ψ hn hz)
  have hhalf : (1:ℝ)/4 ≤ ∑ u, ∑ v, S u v * sbLift ψ u v := by linarith only [hc]
  have hbefore := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hhalf 2)
    (by positivity : 0 ≤ (3:ℝ)^D * 24^m)
  have hafter := hbefore.trans (htrace.trans (mul_le_mul_of_nonneg_left henergy (by positivity)))
  apply le_of_mul_le_mul_right (a := (24:ℝ)^m) _ (by positivity)
  linarith only [hafter]

end SpreadProduct
