import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

namespace DyadicShift

/-- Any positive integer at most a power of two `K` has a multiple congruent to `K`
modulo any power of two `M`. -/
theorem exists_mul {M K y : ℕ} [NeZero M] (hm : ∃ a : ℕ, M = 2^a) (hk : ∃ b : ℕ, K = 2^b)
    (hy : 0 < y) (hs : y ≤ K) : ∃ a : ZMod M, (y : ZMod M)*a = (K : ZMod M) := by
  rcases hm with ⟨m, rfl⟩
  rcases hk with ⟨k, rfl⟩
  let g := Nat.gcd (2 ^ m) y
  have hgdvdM : g ∣ 2 ^ m := Nat.gcd_dvd_left (2 ^ m) y
  have hgdvdy : g ∣ y := Nat.gcd_dvd_right (2 ^ m) y
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hgdvdM with ⟨j, _, hj⟩
  have hgle : g ≤ y := Nat.le_of_dvd hy hgdvdy
  have hjk : j ≤ k := by
    have hpow : 2 ^ j ≤ 2 ^ k := by omega
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hgdvdK : g ∣ 2 ^ k := by
    rw [hj]
    exact Nat.pow_dvd_pow 2 hjk
  rcases hgdvdK with ⟨q, hq⟩
  have hbez : (g : ℤ) = (2 ^ m : ℕ) * Nat.gcdA (2 ^ m) y + y * Nat.gcdB (2 ^ m) y :=
    Nat.gcd_eq_gcd_ab (2 ^ m) y
  have hcast : ((g : ℕ) : ZMod (2 ^ m)) =
      (y : ZMod (2 ^ m)) * (Nat.gcdB (2 ^ m) y : ZMod (2 ^ m)) := by
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ m)) hbez
    push_cast at h
    rw [show ((2 : ZMod (2 ^ m)) ^ m) = ((2 ^ m : ℕ) : ZMod (2 ^ m)) by push_cast; rfl,
      ZMod.natCast_self, zero_mul, zero_add] at h
    exact h
  refine ⟨(Nat.gcdB (2 ^ m) y : ZMod (2 ^ m)) * (q : ZMod (2 ^ m)), ?_⟩
  rw [← mul_assoc, ← hcast, ← Nat.cast_mul, ← hq]

/-- Every odd residue modulo a power of two is a unit. -/
theorem unit {M : ℕ} [NeZero M] (hm : ∃ a : ℕ, M = 2^a) (u : ZMod M) : IsUnit (2*u+1) := by
  rcases hm with ⟨a, rfl⟩
  have hnil : IsNilpotent ((2 : ZMod (2 ^ a)) * u) := by
    refine ⟨a, ?_⟩
    rw [mul_pow, show ((2 : ZMod (2 ^ a)) ^ a) = ((2 ^ a : ℕ) : ZMod (2 ^ a)) by push_cast; rfl,
      ZMod.natCast_self, zero_mul]
  exact hnil.isUnit_add_one

/-- `3` is a unit modulo any power of two. -/
theorem unitThree {M : ℕ} [NeZero M] (hm : ∃ a : ℕ, M = 2^a) : IsUnit (3 : ZMod M) := by
  have h := unit hm (1 : ZMod M)
  have h3 : (2 : ZMod M) * 1 + 1 = 3 := by ring
  rwa [h3] at h

end DyadicShift
