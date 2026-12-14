import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
A univariate polynomial on the number of disagreements. An interval of
consecutive divisible values propagates backwards even over a composite
modulus. Only the attained values, not the coefficients, need a common grid.
-/
noncomputable section
namespace Arithmetic.Decoder
open Finset Polynomial

/-- Discrete degree at most `k` on the nonnegative integers. -/
def Low : ℕ → (ℕ → ℝ) → Prop
  | 0, f => ∀ j, f (j+1) = f j
  | k+1, f => Low k (fun j => f (j+1) - f j)

variable {k n j t b q : ℕ} {f g : ℕ → ℝ}

theorem low_const (k : ℕ) (a : ℝ) : Low k (fun _ => a) := by
  induction k generalizing a with
  | zero => exact fun _ => rfl
  | succ k ih => exact ih (a-a)

theorem low_add (hf : Low k f) (hg : Low k g) : Low k (fun j => f j + g j) := by
  induction k generalizing f g with
  | zero => exact fun j => congrArg₂ (· + ·) (hf j) (hg j)
  | succ k ih =>
    rw [Low] at hf hg ⊢
    convert ih hf hg using 1
    funext j
    ring

theorem low_shift (hf : Low k f) : Low k (fun j => f (j+1)) := by
  induction k generalizing f with
  | zero => exact fun j => hf (j+1)
  | succ k ih =>
    rw [Low] at hf ⊢
    exact ih hf

theorem low_linear (hf : Low k f) (a c : ℝ) :
    Low (k+1) (fun j => (a * j + c) * f j) := by
  induction k generalizing f with
  | zero =>
    rw [Low]
    convert low_const 0 (a * f 0) using 1
    funext j
    have eq : ∀ i, f i = f 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i hi => exact (hf i).trans hi
    rw [eq (j+1),eq j]
    push_cast
    ring
  | succ k ih =>
    have hg := low_shift hf
    have scale : ∀ {r : ℕ} (z : ℕ → ℝ), Low r z → Low r (fun j => a * z j) := by
      intro r
      induction r with
      | zero => exact fun z hz j => congrArg (a * ·) (hz j)
      | succ r ir =>
        intro z hz
        rw [Low] at hz ⊢
        simpa only [mul_sub] using ir _ hz
    rw [Low] at hf ⊢
    convert low_add (scale _ hg) (ih hf) using 1
    funext j
    push_cast
    ring

theorem low_monomial (a c u : ℝ) {r : ℕ} (hr : r ≤ k) :
    Low k (fun i => u * (a * i + c)^r) := by
  induction r generalizing k with
  | zero => simpa only [pow_zero,mul_one] using low_const k u
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      convert low_linear (ih (k := k) (by omega)) a c using 1
      funext i
      ring

theorem low_eval (P : ℝ[X]) (a c : ℝ) :
    Low P.natDegree (fun j => P.eval (a * j + c)) := by
  let d := P.natDegree
  have aux : ∀ S : Finset ℕ, (∀ i ∈ S, i ≤ d) →
      Low d (fun j => ∑ i ∈ S, P.coeff i * (a * j + c)^i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using low_const d 0
    | @insert i S hi ih =>
      intro h
      simp only [sum_insert hi]
      exact low_add (low_monomial a c (P.coeff i) (h i (mem_insert_self _ _)))
        (ih (fun j hj => h j (mem_insert_of_mem hj)))
  simp only [eval_eq_sum_range]
  exact aux (range (d+1)) fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)

def Multiple (q : ℕ) (x : ℝ) : Prop := ∃ u : ℤ, x = (2:ℝ)^q * u

theorem sub_multiple {x y : ℝ} (hx : Multiple q x) (hy : Multiple q y) :
    Multiple q (x-y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u-v,by push_cast; ring⟩

theorem previous (hf : Low k f)
    (h : ∀ i, j < i → i ≤ j+k+1 → Multiple q (f i)) :
    Multiple q (f j) := by
  induction k generalizing j f with
  | zero =>
    have he : f (j+1) = f j := hf j
    rw [← he]
    exact h _ (by omega) (by omega)
  | succ k ih =>
    rw [Low] at hf
    have hh := ih (j := j) hf (fun i hi hi' =>
      sub_multiple (h (i+1) (by omega) (by omega)) (h i hi (by omega)))
    simpa only [sub_sub_cancel] using
      sub_multiple (h (j+1) (by omega) (by omega)) hh

theorem backward (hf : Low k f)
    (h : ∀ i, t ≤ i → i ≤ t+k → Multiple q (f i)) :
    Multiple q (f 0) := by
  induction t with
  | zero => exact h 0 le_rfl (by omega)
  | succ t ih =>
    apply ih
    intro i hi hj
    by_cases he : t = i
    · subst i
      exact previous hf (fun i hi hj => h i (by omega) (by omega))
    · exact h i (by omega) (by omega)

#print axioms Arithmetic.Decoder.low_eval
#print axioms Arithmetic.Decoder.backward
end Arithmetic.Decoder
