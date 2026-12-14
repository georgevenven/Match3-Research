import DyadicShift

noncomputable section
namespace DyadicSplit

/-- For powers of two `M` and `K` and any residue `z : ZMod M`, either `2 * z` has a multiple
congruent to `K` modulo `M`, or `K` divides `z.val`. -/
theorem split {M K : ℕ} [NeZero M] (hm : ∃ m : ℕ, M = 2^m) (hk : ∃ k : ℕ, K = 2^k)
    (z : ZMod M) : (∃ a : ZMod M, 2*z*a = (K:ZMod M)) ∨ K ∣ z.val := by
  rcases hm with ⟨m, rfl⟩
  rcases hk with ⟨k, rfl⟩
  let g := Nat.gcd z.val (2 ^ m)
  have hgdvdz : g ∣ z.val := Nat.gcd_dvd_left z.val (2 ^ m)
  have hgdvdM : g ∣ 2 ^ m := Nat.gcd_dvd_right z.val (2 ^ m)
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hgdvdM with ⟨j, _, hj⟩
  by_cases hkj : k ≤ j
  · right
    have hKdvdg : 2 ^ k ∣ g := by
      rw [hj]
      exact Nat.pow_dvd_pow 2 hkj
    exact dvd_trans hKdvdg hgdvdz
  · left
    have h2gdvdK : 2 * g ∣ 2 ^ k := by
      have h1 : 2 * g = 2 ^ (j + 1) := by
        rw [hj, pow_succ, mul_comm]
      rw [h1]
      exact Nat.pow_dvd_pow 2 (by omega)
    rcases h2gdvdK with ⟨q, hq⟩
    have hbez : (g : ℤ) = (z.val : ℕ) * Nat.gcdA z.val (2 ^ m) +
        (2 ^ m : ℕ) * Nat.gcdB z.val (2 ^ m) :=
      Nat.gcd_eq_gcd_ab z.val (2 ^ m)
    have hcast : ((g : ℕ) : ZMod (2 ^ m)) =
        z * (Nat.gcdA z.val (2 ^ m) : ZMod (2 ^ m)) := by
      have h := congrArg (Int.cast : ℤ → ZMod (2 ^ m)) hbez
      push_cast at h
      rw [ZMod.natCast_zmod_val,
        show ((2 : ZMod (2 ^ m)) ^ m) = ((2 ^ m : ℕ) : ZMod (2 ^ m)) by push_cast; rfl,
        ZMod.natCast_self, zero_mul, add_zero] at h
      exact h
    refine ⟨(Nat.gcdA z.val (2 ^ m) : ZMod (2 ^ m)) * (q : ZMod (2 ^ m)), ?_⟩
    rw [hq]
    push_cast
    rw [hcast]
    ring

end DyadicSplit
