import MomentSplit

/-! Truncated polynomial arithmetic over a prime field. The branching
factor is free. At arity two, raise is the usual Newton update. -/
noncomputable section
namespace SeriesInverse
open Finset Polynomial
variable {p : ℕ}

abbrev Poly (p : ℕ) := (ZMod p)[X]

def cut (t : ℕ) (a : Poly p) : Poly p :=
  ∑ j ∈ range t, C (a.coeff j) * X^j

theorem coeff_cut (t : ℕ) (a : Poly p) (i : ℕ) :
    (cut t a).coeff i = if i < t then a.coeff i else 0 := by
  simp [cut,finset_sum_coeff]

theorem trim (t : ℕ) (a : Poly p) : X^t ∣ (a - cut t a) := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub,coeff_cut,if_pos hi,sub_self]

def raise (r : ℕ) (a u : Poly p) : Poly p :=
  u * ∑ i ∈ range r, (1 - a * u)^i

theorem improve (r : ℕ) (a u : Poly p) :
    1 - a * raise r a u = (1 - a * u)^r := by
  have h := mul_geom_sum (1-a*u) r
  rw [show (1:Poly p) - a*u - 1 = -(a*u) by ring,neg_mul] at h
  rw [raise,← mul_assoc]
  linear_combination h

def inv (r : ℕ) (a : Poly p) : ℕ → Poly p
  | 0 => 1
  | h+1 => cut (r^(h+1)) (raise r (cut (r^(h+1)) a) (inv r a h))

theorem correct (r : ℕ) (a : Poly p) (ha : a.coeff 0 = 1) (h : ℕ) :
    X^(r^h) ∣ 1 - a * inv r a h := by
  induction h with
  | zero =>
    rw [inv,pow_zero,mul_one,X_pow_dvd_iff]
    intro i hi
    rw [show i = 0 by omega,coeff_sub,ha,coeff_one,if_pos rfl,sub_self]
  | succ h ih =>
    let t := r^(h+1)
    let b := cut t a
    let u := inv r a h
    have hsmall : X^(r^h) ∣ 1 - b * u ∨ r = 0 := by
      by_cases hr : r = 0
      · exact Or.inr hr
      left
      have hl : r^h ≤ t := by dsimp [t]; rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr)
      have hh := (pow_dvd_pow (X : Poly p) hl).trans (trim t a)
      rw [show 1-b*u = (1-a*u) + (a-b)*u by ring]
      exact dvd_add ih (dvd_mul_of_dvd_left hh _)
    have hv : X^t ∣ (1 - b*u)^r := by
      rcases hsmall with hh | rfl
      · dsimp [t]
        rw [pow_succ,pow_mul]
        exact pow_dvd_pow_of_dvd hh _
      · simp [t]
    rw [← improve] at hv
    let v := raise r b u
    change X^t ∣ 1 - a * cut t v
    rw [show 1 - a * cut t v = (1 - b*v) - (a-b)*v + a*(v-cut t v) by ring]
    exact dvd_add (dvd_sub hv (dvd_mul_of_dvd_left (trim t a) _))
      (dvd_mul_of_dvd_right (trim t v) _)

theorem quotient (r h : ℕ) (a b g : Poly p) (ha : a.coeff 0 = 1)
    (hg : X^(r^h) ∣ a*g - b) {i : ℕ} (hi : i < r^h) :
    (b*inv r a h).coeff i = g.coeff i := by
  have hv : X^(r^h) ∣ g - b*inv r a h := by
    rw [show g-b*inv r a h = g*(1-a*inv r a h) + (a*g-b)*inv r a h by ring]
    exact dvd_add (dvd_mul_of_dvd_right (correct _ _ ha _) _) (dvd_mul_of_dvd_left hg _)
  have := X_pow_dvd_iff.mp hv i hi
  exact (sub_eq_zero.mp (by rwa [coeff_sub] at this)).symm

end SeriesInverse
