import TensorWitness
import Amplified
import Pairing
import Prices

/-!
# A lower bound for the number of certificates

The input type is the original definition in the pinned Hermes project.
The quantitative theorem applies even for spread exactly equal to the gap.
-/

namespace SpreadProduct

open PostSethAttentionSpreadBarrier

theorem barrier {m p d : ℕ} {Δ W : ℝ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (E : SpreadBoundedGapEmbedding m p d Δ W) :
    (m:ℝ) ≤ 460800 * (W/Δ) * (p+1:ℝ) *
      Real.log (2 + d / (3 * Real.sqrt (W/Δ) * (p+1:ℝ))) ^ 2 := by
  have hR : 1 ≤ W/Δ := (one_le_div E.hΔ).2 E.hW
  rcases le_total m (p+1) with h | h
  · exact overfull hR h
  obtain ⟨hb,hfit,_⟩ := roundDown (by omega : 1 ≤ p+1) h
  obtain ⟨ψ,hn,hp,hz⟩ := tensor_cube_witness hb hfit
  obtain ⟨k,S,hlo,hhi,hr,hcap,hy,hno⟩ := amplify (p+1) hm E
  have hr' : (S.rank:ℝ) ≤ (2:ℝ)^p * ((d+1+2*k).choose (2*k):ℝ) := by
    exact_mod_cast hr
  apply price hd hR h hlo hhi
  exact (highRank ψ hn hp hz S hcap hy hno).trans
    (mul_le_mul_of_nonneg_right hr' (by positivity))

/-- The more elementary bound suffices when the dimension is polynomial in log n. -/
theorem coarse {m p d : ℕ} {Δ W : ℝ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (E : SpreadBoundedGapEmbedding m p d Δ W) :
    (m:ℝ) ≤ 460800 * (W/Δ) * (p+1:ℝ) * Real.log (2 + d:ℝ) ^ 2 := by
  have hr := Real.one_le_sqrt.mpr ((one_le_div E.hΔ).2 E.hW)
  have hx : (1:ℝ) ≤ 3 * Real.sqrt (W/Δ) * (p+1:ℝ) := by
    exact one_le_mul_of_one_le_of_one_le (by linarith)
      (le_add_of_nonneg_left (Nat.cast_nonneg p))
  have hk : 0 ≤ (W/Δ) := (show (0:ℝ) ≤ 1 by norm_num).trans ((one_le_div E.hΔ).2 E.hW)
  refine (barrier hm hd E).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hy : (0:ℝ) ≤ d / (3 * Real.sqrt (W/Δ) * (p+1:ℝ)) := by positivity
  have hl : (1:ℝ) ≤ 2 + d / (3 * Real.sqrt (W/Δ) * (p+1:ℝ)) := by linarith
  refine pow_le_pow_left₀ (Real.log_nonneg hl) ?_ 2
  exact Real.log_le_log (by positivity) (by linarith [div_le_self (Nat.cast_nonneg d) hx])

/-- A finite cutoff. L may be real, and L² ≤ 2m allows integer rounding.
Here p+1 ≤ A L, d ≤ L^D, and W/Δ ≤ C. -/
theorem polynomialCutoff {m p d D : ℕ} {Δ W A C L : ℝ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (E : SpreadBoundedGapEmbedding m p d Δ W)
    (hL : 2 ≤ L) (hmL : L^2 ≤ 2 * (m:ℝ)) (hdL : (d:ℝ) ≤ L^D)
    (hpL : (p:ℝ)+1 ≤ A*L) (hC : W/Δ ≤ C) :
    L ≤ (921600 * C * A * (4*((D:ℝ)+2))^2)^2 := by
  have hpos : 0 < L := by linarith
  have hR : 1 ≤ W/Δ := (one_le_div E.hΔ).2 E.hW
  have hC' : 0 < C := by linarith
  have hp : 0 ≤ A*L := (by positivity : (0:ℝ) ≤ p+1).trans hpL
  have hpow : (2:ℝ)+d ≤ L^(D+2) := by
    rw [pow_add]
    have ha : (1:ℝ) ≤ L^D := one_le_pow₀ (by linarith)
    have hb : (4:ℝ) ≤ L^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ L^D by positivity)]
  have hlog : Real.log L ≤ 4*Real.sqrt (Real.sqrt L) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.sqrt L) by positivity)
    rw [Real.log_sqrt (Real.sqrt_nonneg L), Real.log_sqrt hpos.le] at h
    linarith
  have hlog' : Real.log (2+d:ℝ) ≤ 4*((D:ℝ)+2)*Real.sqrt (Real.sqrt L) := by
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ D+2 by positivity)]
  have hsq := pow_le_pow_left₀
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) d] : (1:ℝ) ≤ 2 + d)) hlog' 2
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg L)] at hsq
  have hcoeff := mul_le_mul
    (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 460800))
    hpL (by positivity) (by positivity)
  have hc := (coarse hm hd E).trans (mul_le_mul hcoeff hsq (by positivity)
    (mul_nonneg (by positivity) hp))
  have hs : Real.sqrt L ≤ 921600 * C * A * (4*((D:ℝ)+2))^2 := by
    apply le_of_mul_le_mul_right (a := L * Real.sqrt L) _ (by positivity)
    calc
      _ = L^2 := by rw [← mul_assoc, mul_comm (Real.sqrt L) L, mul_assoc,
          ← sq, Real.sq_sqrt hpos.le, sq]
      _ ≤ 2 * (m:ℝ) := hmL
      _ ≤ _ := by linarith only [hc]
  simpa only [Real.sq_sqrt hpos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg L) hs 2

/-- Li's parameters are impossible beyond a finite L for each fixed choice
of the polynomial exponents and the constant spread bound. -/
theorem noEmbedding {m p d D : ℕ} {Δ W A C L : ℝ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hL : 2 ≤ L) (hmL : L^2 ≤ 2 * (m:ℝ))
    (hdL : (d:ℝ) ≤ L^D) (hpL : (p:ℝ)+1 ≤ A*L) (hC : W/Δ ≤ C)
    (hbig : (921600 * C * A * (4*((D:ℝ)+2))^2)^2 < L) :
    ¬ Nonempty (SpreadBoundedGapEmbedding m p d Δ W) := by
  rintro ⟨E⟩
  exact hbig.not_ge (polynomialCutoff hm hd E hL hmL hdL hpL hC)

end SpreadProduct

#print axioms SpreadProduct.barrier
#print axioms SpreadProduct.coarse
#print axioms SpreadProduct.polynomialCutoff
#print axioms SpreadProduct.noEmbedding
