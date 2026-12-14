import Triangle

/-!
Compression obstruction at squared relative error at most one half.
All statements concern the final sum of local triangle restrictions.
-/
noncomputable section
namespace Arithmetic.ModSlice
open Finset
variable {I K J : Type*} [DecidableEq I] [Field K] [CharZero K]

theorem half_bounds {d v h b : ℕ} (hv : v ≤ d)
    (he : 2 * ((4 : ℤ)^b * (↑d - ↑v) + ↑h) ≤ (4 : ℤ)^b * ↑d) :
    d ≤ 2*v ∧ v + 2*h ≤ 2*4^b*v := by
  have hc : 1 ≤ (4 : ℤ)^b := one_le_pow₀ (by decide)
  have hv' : (v : ℤ) ≤ d := by exact_mod_cast hv
  have h1 : (d : ℤ) ≤ 2*v := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℤ) < 4^b)
    linarith [Int.natCast_nonneg h]
  have h2 : (v : ℤ) + 2*h ≤ 2*4^b*v := by
    nlinarith [mul_le_mul_of_nonneg_left hv' (by positivity : (0 : ℤ) ≤ 4^b)]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem half_cost {d v h b s V : ℕ} (hd : d ≤ 2*v) (hh : v + 2*h ≤ 2*4^b*v)
    (hr : v^6 ≤ s^3 * V^2 * (v + 2*h)^3) :
    d^3 ≤ s^3 * V^2 * (4*4^b)^3 := by
  by_cases hz : v = 0
  · have : d = 0 := by omega
    simp [this]
  have hv : 0 < v := Nat.pos_of_ne_zero hz
  apply le_of_mul_le_mul_right _ (by positivity : 0 < v^3)
  calc
    d^3 * v^3 ≤ (2*v)^3 * v^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)
    _ = 8 * v^6 := by ring
    _ ≤ 8 * (s^3 * V^2 * (2*4^b*v)^3) :=
      Nat.mul_le_mul_left _ (hr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)))
    _ = _ := by ring

theorem half_wire {U : Finset I} {S : Finset J} {P : J → Triangle I K}
    {V b q : ℕ} (hq : 1 ≤ q) (A G : Cube I ℤ) (hv : ∀ t ∈ S, (P t).volume ≤ V)
    (hA : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U,
      (2 : K)^b * restrictSum S P i j k = (A i j k : K))
    (hE : 2 * energy U b q A G ≤ (4 : ℤ)^b * ↑U.card) :
    U.card^3 ≤ S.card^3 * V^2 * (4*4^b)^3 := by
  obtain ⟨v,h,hd,he,hr⟩ := triangle_two_error hq A G hv hA
  obtain ⟨h1,h2⟩ := half_bounds hd ((mul_le_mul_of_nonneg_left he (by decide : (0 : ℤ) ≤ 2)).trans hE)
  exact half_cost h1 h2 hr

theorem half_bits {U : Finset I} {S : Finset J} {P : J → Triangle I K}
    {p r n b q : ℕ} (hq : 1 ≤ q) (A G : Cube I ℤ)
    (hu : U.card = 2^n) (hs : S.card ≤ 2^r) (hv : ∀ t ∈ S, (P t).volume ≤ 2^p)
    (hA : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U,
      (2 : K)^b * restrictSum S P i j k = (A i j k : K))
    (hE : 2 * energy U b q A G ≤ (4 : ℤ)^b * ↑U.card) :
    3*n ≤ 3*r + 2*p + 6*b + 6 := by
  have hc := half_wire hq A G hv hA hE
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2 : ℕ)^(3*n) = U.card^3 := by rw [hu, Nat.mul_comm 3 n, pow_mul]
    _ ≤ _ := hc
    _ ≤ (2^r)^3 * (2^p)^2 * (4*4^b)^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _))
    _ = (2 : ℕ)^(3*r + 2*p + 6*b + 6) := by
      rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_mul, ← pow_add]
      congr 1
      omega

#print axioms Arithmetic.ModSlice.half_bounds
#print axioms Arithmetic.ModSlice.half_wire
#print axioms Arithmetic.ModSlice.half_bits
end Arithmetic.ModSlice
