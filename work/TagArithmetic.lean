import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TagArithmetic

/-- Separation by at most one modulus in either direction forces equality. -/
theorem lift_eq {a b M : ℕ} (h : (a:ZMod M) = b) (ha : a < M+b) (hb : b < M+a) :
    a = b := by
  have hmod := (ZMod.natCast_eq_natCast_iff a b M).mp h
  rcases lt_trichotomy a b with hl | he | hg
  · have := Nat.le_of_dvd (by omega : 0 < b-a) ((Nat.modEq_iff_dvd' hl.le).mp hmod)
    omega
  · exact he
  · have := Nat.le_of_dvd (by omega : 0 < a-b) ((Nat.modEq_iff_dvd' hg.le).mp hmod.symm)
    omega

/-- The sharp uniform modulus condition for the chosen tag family. -/
theorem force {d n M : ℕ} (hd : 2 ≤ d) (hm : 2*d*d*n ≤ M)
    (l h v : ℕ) (hl : l+d ≤ d*(2*n)) (hh : h+d ≤ d*(2*n)) (hv : v ≤ d)
    (he : ((d:ZMod M)+1) + (d:ZMod M)*l - (d:ZMod M)*h - ((d:ZMod M)+1)*v = 0) :
    v = 1 ∧ l = h := by
  have hcast : (((d + 1) + d * l : ℕ) : ZMod M) = ((d * h + (d + 1) * v : ℕ) : ZMod M) := by
    push_cast
    linear_combination he
  have hvd := Nat.mul_le_mul_left (d + 1) hv
  have hdd : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have hdl := Nat.mul_le_mul_left d hl
  have hdh := Nat.mul_le_mul_left d hh
  have hmodM := lift_eq hcast (by nlinarith) (by nlinarith)
  have hmodd : ((d + 1) + d * l) % d = (d * h + (d + 1) * v) % d :=
    congrArg (· % d) hmodM
  have h1 : ((d + 1) + d * l) % d = 1 := by
    have hrw : (d + 1) + d * l = 1 + d * (1 + l) := by ring
    rw [hrw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (d * h + (d + 1) * v) % d = v % d := by
    have hrw : d * h + (d + 1) * v = v + d * (h + v) := by ring
    rw [hrw, Nat.add_mul_mod_self_left]
  rw [h1, h2] at hmodd
  have hvlt : v < d := by
    rcases lt_or_eq_of_le hv with hlt | rfl
    · exact hlt
    · rw [Nat.mod_self] at hmodd
      omega
  rw [Nat.mod_eq_of_lt hvlt] at hmodd
  have hv1 : v = 1 := hmodd.symm
  subst hv1
  have hmul : d * l = d * h := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) hmul⟩

end TagArithmetic
