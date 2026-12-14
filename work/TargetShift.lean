import CountOracle

/-!
Shifting each input by a target multiple of `M` reduces exact sum-to-target
matching into divisibility modulo a larger modulus `B ≥ 9*M`. Summing the
resulting oracle counts over the three possible wrap multiples recovers the
exact modulo-`M` count.
-/
namespace TargetShift
open CountOracle

def shift (B t x : ℕ) := (3*x+B-t)%B

theorem iff_target {M B : ℕ} (hB : 9*M ≤ B) (w : Fin 3) {x y z : ℕ}
    (hx : x < M) (hy : y < M) (hz : z < M) :
    (shift B (w.val*M) x + shift B (w.val*M) y + shift B (w.val*M) z) % B = 0 ↔
      x+y+z = w.val*M := by
  have hw : w.val ≤ 2 := Nat.le_of_lt_succ w.isLt
  have ht : w.val * M ≤ 2 * M := Nat.mul_le_mul_right M hw
  have hmod :
      (shift B (w.val*M) x + shift B (w.val*M) y + shift B (w.val*M) z) % B =
        (3*(x+y+z) + 3*B - 3*(w.val*M)) % B := by
    unfold shift
    have h1 :
        ((3*x + B - w.val*M) % B + (3*y + B - w.val*M) % B + (3*z + B - w.val*M) % B) % B =
          ((3*x + B - w.val*M) + (3*y + B - w.val*M) + (3*z + B - w.val*M)) % B := by
      simp [Nat.add_mod]
    rw [h1]
    congr 1
    omega
  rw [hmod]
  have hlo : 2*B < 3*(x+y+z) + 3*B - 3*(w.val*M) := by omega
  have hhi : 3*(x+y+z) + 3*B - 3*(w.val*M) < 4*B := by omega
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have hk3 : k = 3 := by
      rcases Nat.lt_or_ge k 3 with hklt | hkge
      · have : B * k ≤ B * 2 := Nat.mul_le_mul_left B (by omega)
        omega
      · rcases Nat.lt_or_ge k 4 with hkl4 | hk4
        · omega
        · have : B * 4 ≤ B * k := Nat.mul_le_mul_left B hk4
          omega
    subst hk3
    omega
  · intro h
    have heq : 3*(x+y+z) + 3*B - 3*(w.val*M) = 3*B := by omega
    rw [heq, Nat.mul_mod_left]

theorem transfer {N M B : ℕ} (hB : 9*M ≤ B) (r : Rule N) (x : Fin N → ℕ)
    (hx : ∀ i, x i < M) (i : Fin N) :
    (∑ w : Fin 3, spec r B (fun j => shift B (w.val*M) (x j)) i) = spec r M x i := by
  rw [← wraps r x hx i]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold spec exactAt qty add
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hiff := iff_target hB w (hx i) (hx j) (hx k)
  by_cases h : r i j k ∧ x i + x j + x k = w.val * M
  · rw [if_pos ⟨h.1, hiff.mpr h.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, hiff.mp h'.2⟩), if_neg h]

end TargetShift
