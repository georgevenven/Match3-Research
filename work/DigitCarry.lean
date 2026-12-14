import Mathlib.Analysis.Fourier.ZMod

namespace DigitCarry

def ok (N Q a b c s w : ℕ) := (a+b+c+w)%Q=0 ∧ s=w*N

theorem exists_iff {N Q a b c s : ℕ} (hn : 0<N) (hq : 0<Q) (hs : s<3*N) :
    ((a*N+b*N+c*N+s)%(N*Q)=0) ↔ ∃ w : Fin 3, ok N Q a b c s w.val := by
  have _ := hq
  constructor
  · intro h
    have hdvd : N * Q ∣ a * N + b * N + c * N + s := Nat.dvd_of_mod_eq_zero h
    have hNdvd : N ∣ a * N + b * N + c * N + s := dvd_trans (dvd_mul_right N Q) hdvd
    have hsum : a * N + b * N + c * N = (a + b + c) * N := by
      rw [Nat.add_mul, Nat.add_mul]
    rw [hsum] at hdvd hNdvd
    have hNs : N ∣ s := (Nat.dvd_add_right (dvd_mul_left N (a + b + c))).mp hNdvd
    obtain ⟨w, hw⟩ := hNs
    have hs_eq : s = w * N := by rw [hw, Nat.mul_comm]
    have hw_lt : w < 3 := by
      have : w * N < 3 * N := hs_eq ▸ hs
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨⟨w, hw_lt⟩, ?_, hs_eq⟩
    have hmul : (a + b + c) * N + s = N * (a + b + c + w) := by
      rw [hs_eq, ← Nat.add_mul, Nat.mul_comm]
    rw [hmul] at hdvd
    have hQdvd : Q ∣ a + b + c + w := (Nat.mul_dvd_mul_iff_left hn).mp hdvd
    exact Nat.mod_eq_zero_of_dvd hQdvd
  · rintro ⟨w, hmod, hs_eq⟩
    have hQdvd : Q ∣ a + b + c + w.val := Nat.dvd_of_mod_eq_zero hmod
    have hmul : a * N + b * N + c * N + s = N * (a + b + c + w.val) := by
      rw [hs_eq, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm]
    rw [hmul]
    exact Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_left N hQdvd)

theorem unique {N s : ℕ} {u v : Fin 3} (hn : 0<N) (hu:s=u.val*N) (hv:s=v.val*N) : u=v :=
  Fin.ext (Nat.eq_of_mul_eq_mul_right hn (hu.symm.trans hv))

theorem phase_iff {N s : ℕ} [NeZero (3*N)] (w : Fin 3) (hs : s<3*N) :
    ((s : ZMod (3*N)) - ((w.val*N:ℕ):ZMod (3*N))=0) ↔ s=w.val*N := by
  have hn : 0 < N := by
    by_contra h
    have h0 : N = 0 := Nat.eq_zero_of_not_pos h
    exact NeZero.ne (3 * N) (by rw [h0, Nat.mul_zero])
  have hw : w.val * N < 3 * N := Nat.mul_lt_mul_of_pos_right w.isLt hn
  rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hw]

end DigitCarry
