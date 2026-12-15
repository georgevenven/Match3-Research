import Lemmas.Assembly

/-!
# Spending more degree than the number of copies requires

All upstream declarations use the namespace and conventions of the
Hermes spread barrier. The polynomial is built for p + 2q bits of
amplification, but the sum still runs over the original 2^p certificates.
-/

namespace SpreadProduct

open PostSethAttentionSpreadBarrier

/-- The factor 4^q cancels the loss in a q-fold witness at the origin. -/
theorem amplify {m p d : ℕ} {Δ W : ℝ} (q : ℕ) (hm : 1 ≤ m)
    (E : SpreadBoundedGapEmbedding m p d Δ W) :
    ∃ (k : ℕ) (S : Matrix (SBRow m) (SBCol m) ℝ),
      let X := Real.sqrt (W/Δ) * (((p+2*q:ℕ):ℝ)+1)
      X ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*X ∧
      S.rank ≤ 2^p * (d+1+2*k).choose (2*k) ∧
      (∀ u v, 0 ≤ S u v ∧ S u v ≤ (36:ℝ)^k/4) ∧
      (∀ u v, sbBits u v = (fun _ => false) → (4:ℝ)^q ≤ S u v) ∧
      (∀ u v, sbBits u v ≠ (fun _ => false) → S u v ≤ 1/4) := by
  classical
  obtain ⟨A,B,hRange,hGood,hBad⟩ := sb_row_clamp hm E
  obtain ⟨k,Q,hk,hu,hdeg,hall,hsmall,hlarge⟩ :=
    sb_amplifier (p+2*q) ((one_le_div E.hΔ).2 E.hW)
  let Y := fun μ u v => ∑ i, A μ u i * B μ v i
  let V : Matrix (SBRow m) (SBCol m) ℝ := fun u v => ∑ μ, Q.eval (Y μ u v)
  have hc : Fintype.card (SBCube p) = 2^p := by simp [SBCube]
  have hg (μ u v) := hall (Y μ u v) (hRange μ u v).1 (hRange μ u v).2
  have hpos (u v) : 0 ≤ V u v :=
    Finset.sum_nonneg fun μ _ => (hg μ u v).1
  have cap (u v) (a : ℝ)
      (ha : ∀ μ, Q.eval (Y μ u v) ≤ a / (4*2^(p+2*q))) :
      (4:ℝ)^q * V u v ≤ a / 4 := by
    have hx : V u v ≤ ∑ _μ : SBCube p, a / (4*2^(p+2*q)) :=
      Finset.sum_le_sum fun μ _ => ha μ
    refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (4:ℝ)^q)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact le_of_eq (by field_simp)
  refine ⟨k, (4:ℝ)^q • V, hk, hu, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors V
      (mem_nonZeroDivisors_of_ne_zero (by positivity : (4:ℝ)^q ≠ 0))]
    simpa only [hc] using sb_polynomial_rank A B Q hdeg
  · exact fun u v => ⟨mul_nonneg (by positivity) (hpos u v),
      cap u v _ fun μ => (hg μ u v).2⟩
  · intro u v huv
    obtain ⟨μ,hμ⟩ := hGood u v huv
    have hv : 1 ≤ V u v := (hlarge _ hμ (hRange μ u v).2).trans
      (Finset.single_le_sum (f := fun ν => Q.eval (Y ν u v))
        (fun ν _ => (hg ν u v).1) (Finset.mem_univ μ))
    exact le_mul_of_one_le_right (by positivity) hv
  · intro u v huv
    exact cap u v 1 fun μ => hsmall _ (hRange μ u v).1 (hBad μ u v huv)

end SpreadProduct
