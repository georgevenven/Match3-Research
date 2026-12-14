import Bound
import Tails

/-! An explicit uniform exponential penalty for rank times local degrees. -/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical
variable {F V I L : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {n m a b r l k : ℕ}

theorem integer_price_bound {t u : ℕ}
    (h : ((3:ℝ)^t) ^ (Real.sqrt 5 - 2) ≤ 4 * (u:ℝ)^2) :
    3^t ≤ (2*u)^10 := by
  have hb : 1 ≤ (3:ℝ)^t := one_le_pow₀ (by norm_num)
  have hexp : 1 ≤ (Real.sqrt 5 - 2) * ↑(5:ℕ) := by
    have h1 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have h2 := Real.sqrt_nonneg 5
    push_cast
    nlinarith
  have hh : (3:ℝ)^t ≤ (2*(u:ℝ))^10 := by
    calc
      _ = ((3:ℝ)^t) ^ (1:ℝ) := by rw [Real.rpow_one]
      _ ≤ ((3:ℝ)^t) ^ ((Real.sqrt 5 - 2) * ↑(5:ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le hb hexp
      _ = (((3:ℝ)^t) ^ (Real.sqrt 5 - 2)) ^ (5:ℕ) :=
        Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ (4*(u:ℝ)^2)^5 := by gcongr
      _ = _ := by ring
  exact_mod_cast hh

theorem Factors.swap {X Y : Type} {M : X → Y → F} (h : Factors M a b) :
    Factors (fun y x => M x y) b a := by
  obtain ⟨J,inst,u,v,hu,hv,he⟩ := h
  exact ⟨J,inst,v,u,hv,hu,fun y x => (he x y).trans (sum_congr rfl (fun _ _ => mul_comm _ _))⟩

/-- A finite lower bound with a uniform absolute constant. In particular
a rank as large as 2^(n/768) still leaves exponential sparse degree. -/
theorem exponential_penalty (hp : PlaneExists (AlgebraicClosure F))
    (u : Bits n → V) (v : Bits n → V →ₗ[F] F)
    (hr : Module.finrank F V ≤ r)
    (hne : ∀ x y, compatible safe x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => R F n x y * v y (u x)) a b) :
    2^(n/384) ≤ 2*r*a*b := by
  let d := n/384
  have hd : 384*d ≤ n := by unfold d; omega
  have he : R F n (fun _ => false) (fun _ => false) *
      v (fun _ => false) (u (fun _ => false)) ≠ 0 := by
    have hh : compatible safe (fun _ : Fin n => false) (fun _ => false) := fun _ => Or.inl rfl
    rw [R,bit_true _ hh,one_mul]
    exact hne _ _ hh
  have ha : 0 < a := pos_left h (x := fun _ => false) (y := fun _ => false) he
  have hb : 0 < b := pos_left h.swap (x := fun _ => false) (y := fun _ => false) he
  by_contra! hl
  have hr' : r ≤ 2^d :=
    le_trans (show r ≤ 2*r*a*b by
      calc
        _ ≤ 2*r := by omega
        _ ≤ 2*r*a := Nat.le_mul_of_pos_right _ ha
        _ ≤ 2*r*a*b := Nat.le_mul_of_pos_right _ hb) hl.le
  let Q := ∑ i ∈ range (d+1), (128*d).choose i
  have hspec := completion_bound hp u v hr (d := d) (m := 128*d) (by omega)
    (by omega) (Face.admissible hd hr') hne h
  have heq : 128*d/2 = 64*d := by omega
  change ((3:ℝ)^(128*d/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((↑(Q*(r*a)):ℝ) * b)^2 at hspec
  rw [heq, ← Nat.cast_mul] at hspec
  have hi := integer_price_bound hspec
  have hlt : 2 * (Q * (r*a) * b) < 2^(10*d) := by
    calc
      _ = Q * (2*r*a*b) := by ring
      _ ≤ 2^(9*d) * (2*r*a*b) := Nat.mul_le_mul_right _ (Face.short_tail d)
      _ < 2^(9*d) * 2^d := Nat.mul_lt_mul_of_pos_left hl (Nat.two_pow_pos _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hbad : (2 * (Q * (r*a) * b))^10 < 3^(64*d) := by
    calc
      _ < (2^(10*d))^10 := Nat.pow_lt_pow_left hlt (by decide)
      _ = (2^100)^d := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (3^64)^d := Nat.pow_le_pow_left (by decide) d
      _ = _ := (pow_mul _ _ _).symm
  exact not_lt_of_ge hi hbad

namespace Attention
variable [LinearOrder L] [Fintype I] {U : Finset L}
  (A : Attention (Tags.Rows n l) I L)

theorem quartic_explicit (hp : PlaneExists (AlgebraicClosure F))
    (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} {f g : Pay (Tags.Rows n l) I L F} (he : A.ComputesRatio strict f g)
    {u : Bits n → V} {v : Bits n → V →ₗ[F] F}
    (hz : A.Completes g u v) (hr : Module.finrank F V ≤ r) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    2^(n/384) ≤ 2*r*B^4 := by
  obtain ⟨hne,hw⟩ := A.ratio_weighted hn h he hz
  simpa only [mul_assoc,← pow_add] using exponential_penalty hp u v hr hne hw

end Attention
end MatchPrice

#print axioms MatchPrice.exponential_penalty
#print axioms MatchPrice.Attention.quartic_explicit
