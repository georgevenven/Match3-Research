import Explicit

/-!
A stricter slice cutoff and a rational approximation to sqrt 5 improve the
uniform constants. The ternary argument needs only the original plane premise.
The binary statement can use either the odd-field theorem or an independently
supplied all-characteristic binary price bound.
-/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical

variable {F V I L : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {n m a b r l d k s : ℕ}

namespace Face

lemma triple_choose (h : 4 * (k+1) ≤ n) :
    3 * n.choose k ≤ n.choose (k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
  rw [Nat.choose_succ_right_eq, mul_comm 3, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma triple_amplify (h : 4*(k+d) ≤ n) :
    3^d * n.choose k ≤ n.choose (k+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (triple_choose h)

lemma admissible_three (hn : 4*m ≤ n) (hd : d ≤ m) (hr : r ≤ 3^d) :
    (∑ i ∈ range (m-d), n.choose i) * r < n.choose m := by
  let k := m-d
  have he : k+d = m := by unfold k; omega
  calc
    _ ≤ (∑ i ∈ range k, n.choose i) * 3^d := Nat.mul_le_mul_left _ hr
    _ < n.choose k * 3^d := Nat.mul_lt_mul_of_pos_right
      (lower_tail (by omega)) (by positivity)
    _ = 3^d * n.choose k := mul_comm _ _
    _ ≤ n.choose (k+d) := triple_amplify (by omega)
    _ = _ := by rw [he]

lemma scaled_tail (hs : 1 ≤ s) (d : ℕ) :
    (s^(s-1))^d * (∑ i ∈ range (d+1), (s*d).choose i) ≤ ((s+1)^s)^d := by
  rw [← pow_mul, ← pow_mul, Nat.sub_mul, one_mul, Nat.add_comm s 1, add_pow, mul_sum]
  simp only [one_pow,one_mul,Nat.cast_id]
  have hd : d ≤ s*d := Nat.le_mul_of_pos_left _ hs
  refine le_trans (b := ∑ i ∈ range (d+1), s^(s*d-i) * (s*d).choose i) ?_
    (sum_le_sum_of_subset (range_mono (by omega)))
  apply sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (by
    have := mem_range.mp hi
    omega))

lemma fourth_power {x u : ℕ} (hx : 1 ≤ x)
    (h : (x:ℝ) ^ (Real.sqrt 5 - 2) ≤ 4 * (u:ℝ)^2) :
    x^4 ≤ (2*u)^34 := by
  have hb : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hexp : (↑(4:ℕ):ℝ) ≤ (Real.sqrt 5 - 2) * ↑(17:ℕ) := by
    have h1 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have h2 := Real.sqrt_nonneg 5
    push_cast
    nlinarith
  have hh : (x:ℝ)^4 ≤ (2*(u:ℝ))^34 := by
    calc
      _ = (x:ℝ) ^ (↑(4:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (x:ℝ) ^ ((Real.sqrt 5 - 2) * ↑(17:ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le hb hexp
      _ = ((x:ℝ) ^ (Real.sqrt 5 - 2)) ^ (17:ℕ) :=
        Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ (4*(u:ℝ)^2)^17 := by gcongr
      _ = _ := by ring
  exact_mod_cast hh

lemma charge {x w : ℕ} (hs : 1 ≤ s)
    (hc : (3 * (s+1)^s)^34 ≤ (s^(s-1))^34 * x^4)
    (hp : (x^d)^4 ≤ ((∑ i ∈ range (d+1), (s*d).choose i) * w)^34) :
    3^d ≤ w := by
  let q := ∑ i ∈ range (d+1), (s*d).choose i
  let A := s^(s-1)
  let B := (s+1)^s
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hq : A^d * q ≤ B^d := scaled_tail hs d
  by_contra! hw
  have he : (A^34*x^4)^d < ((3*B)^34)^d := by
    calc
      (A^34*x^4)^d = (A^d)^34 * (x^d)^4 := by
        rw [mul_pow, ← pow_mul A 34 d, ← pow_mul x 4 d, ← pow_mul A d 34, ← pow_mul x d 4,
          mul_comm 34 d, mul_comm 4 d]
      _ ≤ (A^d)^34 * (q*w)^34 := Nat.mul_le_mul_left _ hp
      _ = (A^d*q*w)^34 := by rw [mul_assoc, mul_pow (A^d) (q*w)]
      _ ≤ (B^d*w)^34 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hq) _
      _ < (B^d*3^d)^34 := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left hw (by positivity)) (by decide)
      _ = _ := by
        rw [mul_comm (B^d), ← mul_pow, ← pow_mul (3*B) d 34, ← pow_mul (3*B) 34 d, mul_comm d 34]
  exact not_lt_of_ge (Nat.pow_le_pow_left hc d) he

end Face
private theorem face_charge {x : ℕ} (hs : 1 ≤ s) (hx : 1 ≤ x)
    (hsz : (3 * (s+1)^s)^34 ≤ (s^(s-1))^34 * x^4) (hn : 4*(s*d) ≤ n)
    (degree : ∀ {a' b' : ℕ}, Factors (R F (s*d)) a' b' →
      ((x:ℝ)^d)^(Real.sqrt 5 - 2) ≤ 4 * ((a':ℝ)*b')^2)
    (u : Bits n → V) (v : Bits n → V →ₗ[F] F)
    (hr : Module.finrank F V ≤ r)
    (hne : ∀ x y, compatible safe x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => R F n x y * v y (u x)) a b) :
    3^d ≤ 2*r*a*b := by
  have he : R F n (fun _ => false) (fun _ => false) *
      v (fun _ => false) (u (fun _ => false)) ≠ 0 := by
    have hh : compatible safe (fun _ : Fin n => false) (fun _ => false) := fun _ => Or.inl rfl
    rw [R,bit_true _ hh,one_mul]
    exact hne _ _ hh
  have ha : 0 < a := pos_left h (x := fun _ => false) (y := fun _ => false) he
  have hb : 0 < b := pos_left h.swap (x := fun _ => false) (y := fun _ => false) he
  by_cases hr' : r ≤ 3^d
  · have hd : d ≤ s*d := Nat.le_mul_of_pos_left _ hs
    have hsmall := Face.remove u v hr hd (by omega)
      (Face.admissible_three hn hd hr') hne h
    have hspec := degree hsmall
    rw [← Nat.cast_mul, ← Nat.cast_pow] at hspec
    apply Face.charge hs hsz
    have hcost := Face.fourth_power (one_le_pow₀ hx) hspec
    convert hcost using 2
    ring
  · calc
      3^d ≤ r := by omega
      _ ≤ 2*r := by omega
      _ ≤ 2*r*a := Nat.le_mul_of_pos_right _ ha
      _ ≤ _ := Nat.le_mul_of_pos_right _ hb

/-- Ternary price available over every field under the original premise. -/
theorem all_fields_charge (hp : PlaneExists (AlgebraicClosure F))
    (u : Bits n → V) (v : Bits n → V →ₗ[F] F)
    (hr : Module.finrank F V ≤ r)
    (hne : ∀ x y, compatible safe x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => R F n x y * v y (u x)) a b) :
    3^(n/424) ≤ 2*r*a*b := by
  refine face_charge (s := 106) (x := 3^53) (by decide) (by decide) (by decide)
    (by omega) ?_ u v hr hne h
  intro a' b' ht
  have H := degree_bound (.ofExists hp) ht
  rw [show 106*(n/424)/2 = 53*(n/424) by omega, pow_mul] at H
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using H

/-- With a binary price bound on ordinary disjointness the same extraction
saves the cost of passing to pairs of bits. -/
theorem binary_charge
    (degree : ∀ {m a' b' : ℕ}, Factors (R F m) a' b' →
      ((2:ℝ)^m)^(Real.sqrt 5 - 2) ≤ 4 * ((a':ℝ)*b')^2)
    (u : Bits n → V) (v : Bits n → V →ₗ[F] F)
    (hr : Module.finrank F V ≤ r)
    (hne : ∀ x y, compatible safe x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => R F n x y * v y (u x)) a b) :
    3^(n/320) ≤ 2*r*a*b := by
  refine face_charge (s := 80) (x := 2^80) (by decide) (by decide) (by decide)
    (by omega) ?_ u v hr hne h
  intro a' b' ht
  have H := degree ht
  rw [pow_mul] at H
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using H

/-- In odd characteristic (or characteristic zero) the plane supplies
the binary price without a further assumption. -/
theorem odd_charge (P : PlaneData F) (h2 : (2:F) ≠ 0)
    (u : Bits n → V) (v : Bits n → V →ₗ[F] F)
    (hr : Module.finrank F V ≤ r)
    (hne : ∀ x y, compatible safe x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => R F n x y * v y (u x)) a b) :
    3^(n/320) ≤ 2*r*a*b :=
  binary_charge (fun hprice => odd_bound P h2 hprice) u v hr hne h

namespace Attention
variable [LinearOrder L] [Fintype I] {U : Finset L}
  (A : Attention (Tags.Rows n l) I L)

theorem quartic_all_fields (hp : PlaneExists (AlgebraicClosure F))
    (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} {f g : Pay (Tags.Rows n l) I L F} (he : A.ComputesRatio strict f g)
    {u : Bits n → V} {v : Bits n → V →ₗ[F] F}
    (hz : A.Completes g u v) (hr : Module.finrank F V ≤ r) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    3^(n/424) ≤ 2*r*B^4 := by
  obtain ⟨hne,hw⟩ := A.ratio_weighted hn h he hz
  simpa only [mul_assoc,← pow_add] using all_fields_charge hp u v hr hne hw

theorem quartic_odd (P : PlaneData F) (h2 : (2:F) ≠ 0)
    (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} {f g : Pay (Tags.Rows n l) I L F} (he : A.ComputesRatio strict f g)
    {u : Bits n → V} {v : Bits n → V →ₗ[F] F}
    (hz : A.Completes g u v) (hr : Module.finrank F V ≤ r) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    3^(n/320) ≤ 2*r*B^4 := by
  obtain ⟨hne,hw⟩ := A.ratio_weighted hn h he hz
  simpa only [mul_assoc,← pow_add] using odd_charge P h2 u v hr hne hw

end Attention
end MatchPrice
#print axioms MatchPrice.Face.charge
#print axioms MatchPrice.all_fields_charge
#print axioms MatchPrice.binary_charge
#print axioms MatchPrice.odd_charge
#print axioms MatchPrice.Attention.quartic_all_fields
#print axioms MatchPrice.Attention.quartic_odd
