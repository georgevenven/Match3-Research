import ModSlice
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
Remove the valuation-ring parameter for fields of characteristic zero.
The tensors have a dyadic denominator. Only the supplied **sum** is
arithmetic. No valuation or rationality conditions are imposed on a slice.
-/
noncomputable section

namespace Arithmetic.ModSlice

variable {I K : Type*} [Field K]

/-- A valuation ring in which 2 is a nonunit. No completeness is needed. -/
theorem over_two (K : Type*) [Field K] [CharZero K] :
    ∃ V : ValuationSubring K, ¬ IsUnit (2 : V) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  haveI hp : P.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).2 Int.prime_two
  let R := Localization.AtPrime P
  letI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  have hm : ∀ y : P.primeCompl, IsUnit ((Int.castRingHom K) y.1) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    apply Int.cast_ne_zero.mpr
    intro he
    exact y.2 (he ▸ P.zero_mem)
  let f : R →+* K := IsLocalization.lift hm
  have hn : ¬ IsUnit (2 : R) := by
    intro hu
    have h : IsUnit ((algebraMap ℤ R) 2) := by simpa using hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff R P 2).mp h
      (Ideal.mem_span_singleton_self (2 : ℤ))
  obtain ⟨V,hV,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : R →+* V := f.codRestrict V.toSubring hV
  letI : IsLocalHom g := hf
  refine ⟨V,fun h => hn ?_⟩
  exact IsUnit.of_map g 2 (by rw [map_ofNat]; exact h)

variable [DecidableEq I]

theorem congruent_lower [CharZero K] {S : Finset I} {T : Cube I K} {r : ℕ}
    (ht : Slices T r)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∃ z : ℤ, T i j k = delta i j k + 2 * (z : K)) :
    S.card ≤ r := by
  obtain ⟨V,hV⟩ := over_two K
  apply lower_of_valuation hV ht
  intro i hi j hj k hk
  obtain ⟨z,hz⟩ := h i hi j hj k hk
  exact ⟨z,by simpa using hz⟩

/-- Isolate the power of two of a nonzero residue, keeping an integral
multiple for every entry divisible by the modulus. -/
theorem split_two {q : ℕ} {v : ℤ} (h : ¬ (2 : ℤ)^q ∣ v) :
    ∃ d : ℤ, d ≠ 0 ∧ (∃ z : ℤ, v = d * (1 + 2*z)) ∧ (2*d ∣ (2 : ℤ)^q) := by
  induction q generalizing v with
  | zero => simp at h
  | succ q ih =>
    by_cases he : (2 : ℤ) ∣ v
    · obtain ⟨u,rfl⟩ := he
      have hn : ¬ (2 : ℤ)^q ∣ u := by
        intro hd
        exact h (by rw [pow_succ']; exact mul_dvd_mul_left 2 hd)
      obtain ⟨d,hd,⟨z,hz⟩,hm⟩ := ih hn
      refine ⟨2*d,mul_ne_zero (by decide) hd,⟨z,by rw [hz,mul_assoc]⟩,?_⟩
      rw [pow_succ']
      exact mul_dvd_mul_left 2 hm
    · refine ⟨1,by decide,⟨v/2,?_⟩,?_⟩
      · omega
      · rw [mul_one,pow_succ']
        exact dvd_mul_right _ _

/-- The selected subtensor has nonzero diagonal residues and vanishing
off-diagonal residues. Different diagonal entries may have different valuations. -/
theorem clean_lower [CharZero K] {S : Finset I} {T : Cube I K} {r q b : ℕ}
    (A : Cube I ℤ) (ht : Slices T r)
    (hA : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (2 : K)^b * T i j k = (A i j k : K))
    (hd : ∀ i ∈ S, ¬ (2 : ℤ)^q ∣ A i i i)
    (ho : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ¬ (i = j ∧ j = k) → (2 : ℤ)^q ∣ A i j k) :
    S.card ≤ r := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨p,_⟩ := hs
    have hd' (i : I) : ∃ d : ℤ, i ∈ S →
        d ≠ 0 ∧ (∃ z : ℤ, A i i i = d * (1 + 2*z)) ∧ 2*d ∣ (2 : ℤ)^q := by
      by_cases hi : i ∈ S
      · obtain ⟨d,h⟩ := split_two (hd i hi)
        exact ⟨d,fun _ => h⟩
      · exact ⟨1,fun h => False.elim (hi h)⟩
    choose d hdv using hd'
    apply congruent_lower (ht.rows p (fun i => (d i : K)⁻¹ * 2^b) (fun _ => 0))
    intro i hi j hj k hk
    obtain ⟨hne,⟨z,hz⟩,he⟩ := hdv i hi
    have hn : (d i : K) ≠ 0 := Int.cast_ne_zero.mpr hne
    dsimp only [rows]
    rw [mul_assoc,hA i hi j hj k hk, zero_mul, add_zero]
    by_cases hdiag : i = j ∧ j = k
    · obtain ⟨rfl,rfl⟩ := hdiag
      refine ⟨z,?_⟩
      rw [hz,Int.cast_mul,inv_mul_cancel_left₀ hn]
      simp [delta]
    · obtain ⟨u,hu⟩ := dvd_trans he (ho i hi j hj k hk hdiag)
      refine ⟨u,?_⟩
      have hu' : A i j k = d i * (2 * u) := by rw [hu]; ring
      rw [hu',Int.cast_mul,inv_mul_cancel_left₀ hn]
      simp [delta,hdiag]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

#print axioms Arithmetic.ModSlice.over_two
#print axioms Arithmetic.ModSlice.congruent_lower
#print axioms Arithmetic.ModSlice.split_two
#print axioms Arithmetic.ModSlice.clean_lower

end Arithmetic.ModSlice
