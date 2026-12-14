import ManyColors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-!
A two-variable real fractional linear function with a strict threshold that
separates one axis from every other column has many values whenever the
second column has any effect on its numerator or denominator.
-/
noncomputable section
namespace MultiTarget.FiberCount
open Finset
open scoped Classical
variable {m : ℕ} {f : Box m → ℝ}

structure Pencil (f : Box m → ℝ) where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  s : ℝ
  at_zero : a ≤ 0
  positive : 0 < b
  at_one : 0 < a+u
  denom : 0 < b+r
  separate : ((m:ℝ)-1) * |v| < u
  effect : v ≠ 0 ∨ s ≠ 0
  eq : ∀ p, f p * (b + r * p.1.val + s * p.2.val) = a + u * p.1.val + v * p.2.val

namespace Pencil
variable (P : Pencil f)

def first (x : ℝ) := P.u - x*P.r
def second (x : ℝ) := P.v - x*P.s

lemma equation (x : ℝ) (p : Box m) (e : f p = x) :
    P.a - x*P.b + P.first x * p.1.val + P.second x * p.2.val = 0 := by
  have h := P.eq p
  rw [e] at h
  unfold first second
  linear_combination -h

lemma nonzero (x : ℝ) (p : Box m) (e : f p = x) :
    P.first x ≠ 0 ∨ P.second x ≠ 0 := by
  by_contra! he
  have h := P.equation x p e
  rw [he.1,he.2,zero_mul,zero_mul,add_zero,add_zero] at h
  have hx : x ≤ 0 := nonpos_of_mul_nonpos_left (by linarith only [h,P.at_zero]) P.positive
  have ht := mul_nonpos_of_nonpos_of_nonneg hx P.denom.le
  have h₁ := he.1
  unfold first at h₁
  linarith only [ht,h₁,h,P.at_one]

lemma step (x : ℝ) (p q : Box m) (e : f p = x) (e' : f q = x) :
    P.first x * delta true p q + P.second x * delta false p q = 0 := by
  simp only [delta,coord,ite_true,Bool.false_eq_true,ite_false,Int.cast_sub,Int.cast_natCast]
  linear_combination P.equation x q e' - P.equation x p e

lemma cast_abs (v : ℤ) : (v.natAbs:ℝ) = |(v:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]

lemma dominant {u v : ℝ} {i j : ℤ} (h : |u| ≤ |v|) (hv : v ≠ 0)
    (he : u*(i:ℝ) + v*(j:ℝ) = 0) : j.natAbs ≤ i.natAbs := by
  have h₁ : v*(j:ℝ) = -(u*(i:ℝ)) := by linarith only [he]
  have h₂ : |v| * |(j:ℝ)| ≤ |v| * |(i:ℝ)| := by
    rw [← abs_mul,h₁,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have h₃ := le_of_mul_le_mul_left h₂ (abs_pos.mpr hv)
  rw [← cast_abs,← cast_abs] at h₃
  exact_mod_cast h₃

lemma no_kernel (p q : Box m) (hne : p ≠ q)
    (h₁ : P.u * delta true p q + P.v * delta false p q = 0)
    (h₂ : P.r * delta true p q + P.s * delta false p q = 0) : False := by
  by_cases hx : delta true p q = 0
  · have hy : (delta false p q : ℝ) ≠ 0 := by
      intro he
      have e : delta false p q = 0 := by exact_mod_cast he
      simp [delta,coord] at hx e
      exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    rw [hx,Int.cast_zero,mul_zero,zero_add] at h₁ h₂
    rcases P.effect with h|h
    · exact (mul_ne_zero h hy) h₁
    · exact (mul_ne_zero h hy) h₂
  · have h₃ : (1:ℝ) ≤ |(delta true p q:ℝ)| := by exact_mod_cast Int.one_le_abs hx
    have h₄ : |(delta false p q:ℝ)| ≤ (m:ℝ)-1 := by
      have hd : |delta false p q| ≤ (m:ℤ)-1 := by rw [abs_le]; simp [delta,coord]; omega
      exact_mod_cast hd
    have hm : (0:ℝ) ≤ (m:ℝ)-1 := (abs_nonneg _).trans h₄
    have hu : 0 < P.u := (mul_nonneg hm (abs_nonneg P.v)).trans_lt P.separate
    have he : P.u * delta true p q = -(P.v * delta false p q) := by linarith only [h₁]
    apply not_lt_of_ge _ P.separate
    calc
      P.u ≤ P.u * |(delta true p q:ℝ)| := le_mul_of_one_le_right hu.le h₃
      _ = |P.v| * |(delta false p q:ℝ)| := by
        rw [← abs_of_pos hu,← abs_mul,he,abs_neg,abs_mul]
      _ ≤ |P.v| * ((m:ℝ)-1) := mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
      _ = _ := mul_comm _ _

def lines : Lines f where
  along x := decide (|P.first x| ≤ |P.second x|)
  slope x p q e e' := by
    have h := P.step x p q e e'
    have hne := P.nonzero x p e
    by_cases hs : |P.first x| ≤ |P.second x|
    · have hv : P.second x ≠ 0 := by
        intro e
        rw [e,abs_zero] at hs
        exact hne.elim (fun hh => (abs_pos.mpr hh).not_ge hs) (fun hh => hh e)
      simp only [decide_eq_true hs,Bool.not_true]
      exact dominant hs hv h
    · have hu : P.first x ≠ 0 := by
        intro e
        rw [e,abs_zero] at hs
        exact hs (abs_nonneg _)
      simp only [decide_eq_false hs,Bool.not_false]
      rw [add_comm] at h
      exact dominant (le_of_not_ge hs) hu h
  unique p q r s hne he hf hx hy := by
    have h₁ := P.step (f p) p q rfl he.symm
    have h₂ := P.step (f r) r s rfl hf.symm
    rw [← hx,← hy] at h₂
    unfold first second at h₁ h₂
    by_contra hh
    have hz : (f p-f r) * (P.r * delta true p q + P.s * delta false p q) = 0 := by
      linear_combination h₂ - h₁
    have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hh)
    apply P.no_kernel p q hne _ hz'
    linear_combination h₁ + f p * hz'

include P in
theorem range_bound (V : Finset ℝ) (hall : ∀ p, f p ∈ V) : m^2 ≤ 50*V.card :=
  P.lines.colors V hall

end Pencil
end MultiTarget.FiberCount
#print axioms MultiTarget.FiberCount.Pencil.range_bound
