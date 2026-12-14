import HashReduction

/-!
No short input-independent list derandomizes this particular Boolean
intersection. Different witnesses can certify the same incorrect target
in different rounds. The construction is negative at every position.
-/
noncomputable section
namespace FixedSeeds
open Carry HashReduction HashCollision
variable {M B K N r : ℕ} [NeZero M] [NeZero B]

def trap (N : ℕ) (U : Fin r → ZMod M) (i : Fin N) : ZMod M :=
  if hi : 2 ≤ i.val ∧ i.val-2 < r then (mult (U ⟨i.val-2,hi.2⟩))⁻¹ - 2 else 1

theorem odd (hm : ∃ a, M = 2^a) (h2 : 2 ∣ M) (U : Fin r → ZMod M) (i : Fin N) :
    ZMod.castHom h2 (ZMod 2) (trap N U i) = 1 := by
  let f := ZMod.castHom h2 (ZMod 2)
  have htwo : (2:ZMod 2) = 0 := by decide
  have hi (j : Fin r) : f ((mult (U j))⁻¹) = 1 := by
    have he := congrArg f (ZMod.inv_mul_of_unit (mult (U j)) (DyadicShift.unit hm (U j)))
    rw [map_mul,map_one] at he
    have ho : f (mult (U j)) = 1 := by rw [mult,map_add,map_mul,map_ofNat,map_one,htwo,zero_mul,zero_add]
    simpa only [ho,mul_one] using he
  change f _ = _
  unfold trap
  split
  · rw [map_sub,hi,map_ofNat,htwo,sub_zero]
  · exact map_one _

theorem negative (hm : ∃ a, M = 2^a) (h2 : 2 ∣ M)
    (U : Fin r → ZMod M) (P : Policy N) (i : Fin N) :
    ¬ oracle P (trap N U) i := by
  rintro ⟨p,_,h⟩
  have he := congrArg (ZMod.castHom h2 (ZMod 2)) h
  rw [map_add,map_add,map_zero,odd hm,odd hm,odd hm] at he
  exact (by decide : (1:ZMod 2)+1+1 ≠ 0) he

theorem false_hit [NeZero N] (s : Size M B K) (hk : 2 ≤ K) (hr : r+2 ≤ N)
    (U : Fin r → ZMod M) :
    result (strict N) B K (trap N U) U 0 ∧ result (reuse N) B K (trap N U) U 0 := by
  let i : Fin N := ⟨1,by omega⟩
  have h₀ : trap N U 0 = 1 := by simp [trap]
  have hi : trap N U i = 1 := by simp [trap,i]
  have hit (t : Fin r) : ∃ j : Fin N, i < j ∧
      test B K (U t) (trap N U 0) (trap N U i) (trap N U j) := by
    let j : Fin N := ⟨t.val+2,by omega⟩
    refine ⟨j,show 1 < t.val+2 by omega,?_⟩
    have hj : trap N U j = (mult (U t))⁻¹-2 := by simp [trap,j,t.isLt]
    apply survives s.base s.product (U t) _ _ _ (show 1 < K by omega)
    rw [h₀,hi,hj,show (1:ZMod M)+1+((mult (U t))⁻¹-2) = (mult (U t))⁻¹ by ring,
      ZMod.mul_inv_of_unit _ (show IsUnit (mult (U t)) from DyadicShift.unit s.modulus _),
      Nat.cast_one]
  have hi' : (0:Fin N) < i := show (0:ℕ) < 1 by decide
  constructor
  · intro t
    obtain ⟨j,hij,h⟩ := hit t
    exact (trial_iff _ _ _ _).mpr ⟨(i,j),by
      simp [strict,WitnessPairs.strict,hi'.ne,(hi'.trans hij).ne,hij],h⟩
  · intro t
    obtain ⟨j,hij,h⟩ := hit t
    exact (trial_iff _ _ _ _).mpr ⟨(i,j),by simp [reuse,WitnessPairs.pairs,hij.le],h⟩

theorem obstruction [NeZero N] (s : Size M B K) (hk : 2 ≤ K) (hr : r+2 ≤ N)
    (U : Fin r → ZMod M) :
    ∃ x : Fin N → ZMod M,
      (∀ i, ¬ oracle (reuse N) x i ∧ ¬ oracle (strict N) x i) ∧
      result (strict N) B K x U 0 ∧ result (reuse N) B K x U 0 := by
  have h2 : 2 ∣ M := by
    obtain ⟨a,ha⟩ := s.radix
    have hp : 1 ≤ a := by
      by_contra! hl
      rw [show a = 0 by omega,pow_zero] at ha
      omega
    exact dvd_trans (show 2 ∣ K by rw [ha]; exact Nat.pow_dvd_pow 2 hp) ⟨B,s.product⟩
  exact ⟨trap N U,fun i => ⟨negative s.modulus h2 _ _ i,negative s.modulus h2 _ _ i⟩,
    false_hit s hk hr U⟩

end FixedSeeds
