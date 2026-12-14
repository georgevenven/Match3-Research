import Pencil
/-!
A fractional linear function on a lattice square. If the two changes to the
numerator and denominator are linearly independent, there are many distinct
outputs. No predicate, threshold or decision margin occurs in the hypothesis.
-/
noncomputable section
namespace MultiTarget.FiberCount
open Finset
open scoped Classical
variable {m : ℕ} {f : Box m → ℝ}

structure Fraction (f : Box m → ℝ) where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  s : ℝ
  eq : ∀ p, f p * (b + r*p.1.val + s*p.2.val) = a + u*p.1.val + v*p.2.val

namespace Fraction
variable (P : Fraction f)
def det := P.u*P.s - P.v*P.r
def main (x : ℝ) := P.u - x*P.r
def side (x : ℝ) := P.v - x*P.s

lemma independent (hd : P.det ≠ 0) (x : ℝ) : P.main x ≠ 0 ∨ P.side x ≠ 0 := by
  by_contra! hh
  apply hd
  unfold det
  unfold main side at hh
  linear_combination P.s * hh.1 - P.r * hh.2

lemma step (x : ℝ) (p q : Box m) (e : f p = x) (e' : f q = x) :
    P.main x * delta true p q + P.side x * delta false p q = 0 := by
  have h := P.eq p
  have h' := P.eq q
  rw [e] at h
  rw [e'] at h'
  simp only [main,side,delta,coord,ite_true,Bool.false_eq_true,ite_false,Int.cast_sub,Int.cast_natCast]
  linear_combination h - h'

lemma no_kernel (hd : P.det ≠ 0) (p q : Box m) (hne : p ≠ q)
    (h₁ : P.u * delta true p q + P.v * delta false p q = 0)
    (h₂ : P.r * delta true p q + P.s * delta false p q = 0) : False := by
  have hx : P.det * delta true p q = 0 := by
    unfold det; linear_combination P.s * h₁ - P.v * h₂
  have hy : P.det * delta false p q = 0 := by
    unfold det; linear_combination P.u * h₂ - P.r * h₁
  have hx' : delta true p q = 0 := by exact_mod_cast (mul_eq_zero.mp hx).resolve_left hd
  have hy' : delta false p q = 0 := by exact_mod_cast (mul_eq_zero.mp hy).resolve_left hd
  simp [delta,coord] at hx' hy'
  exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

def lines (hd : P.det ≠ 0) : Lines f where
  along x := decide (|P.main x| ≤ |P.side x|)
  slope x p q e e' := by
    have h := P.step x p q e e'
    have hne := P.independent hd x
    by_cases hs : |P.main x| ≤ |P.side x|
    · have hv : P.side x ≠ 0 := by
        intro e
        rw [e,abs_zero] at hs
        exact hne.elim (fun hh => (abs_pos.mpr hh).not_ge hs) (fun hh => hh e)
      simp only [decide_eq_true hs,Bool.not_true]
      exact Pencil.dominant hs hv h
    · have hu : P.main x ≠ 0 := by
        intro e
        rw [e,abs_zero] at hs
        exact hs (abs_nonneg _)
      simp only [decide_eq_false hs,Bool.not_false]
      rw [add_comm] at h
      exact Pencil.dominant (le_of_not_ge hs) hu h
  unique p q r s hne he hf hx hy := by
    have h₁ := P.step (f p) p q rfl he.symm
    have h₂ := P.step (f r) r s rfl hf.symm
    rw [← hx,← hy] at h₂
    unfold main side at h₁ h₂
    by_contra hh
    have hz : (f p-f r) * (P.r * delta true p q + P.s * delta false p q) = 0 := by
      linear_combination h₂ - h₁
    have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hh)
    apply P.no_kernel hd p q hne _ hz'
    linear_combination h₁ + f p * hz'

theorem singular (V : Finset ℝ) (small : 50*V.card < m^2) (hall : ∀ p, f p ∈ V) :
    P.det = 0 := by
  by_contra hd
  exact (not_lt_of_ge ((P.lines hd).colors V hall)) small

def den (p : Box m) := P.b + P.r*p.1.val + P.s*p.2.val

/-- In the singular case equality of ratios depends only on displacement. -/
theorem cross (h : P.det = 0) (p q : Box m) :
    (f q - f p) * (P.den p * P.den q) =
    (P.b*P.u-P.a*P.r) * delta true p q + (P.b*P.v-P.a*P.s) * delta false p q := by
  simp only [den,delta,coord,ite_true,Bool.false_eq_true,ite_false,Int.cast_sub,Int.cast_natCast]
  unfold det at h
  linear_combination
    (P.b+P.r*p.1.val+P.s*p.2.val) * P.eq q -
    (P.b+P.r*q.1.val+P.s*q.2.val) * P.eq p +
    ((q.1.val:ℝ) * p.2.val - p.1.val * (q.2.val:ℝ)) * h

theorem translate (h : P.det = 0) (hd : ∀ p, P.den p ≠ 0)
    (p q r s : Box m) (he : f p = f q)
    (hx : delta true p q = delta true r s) (hy : delta false p q = delta false r s) :
    f r = f s := by
  have hh := P.cross h p q
  rw [he,sub_self,zero_mul,hx,hy,← P.cross h r s] at hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right (mul_ne_zero (hd r) (hd s)))).symm

end Fraction
end MultiTarget.FiberCount
#print axioms MultiTarget.FiberCount.Fraction.singular
#print axioms MultiTarget.FiberCount.Fraction.translate
